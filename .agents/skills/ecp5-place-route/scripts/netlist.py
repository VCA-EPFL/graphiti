"""netlist.py PLACED.json ROUTED.json SDF OUT: a placed netlist for place.cc and route.cc.  ROUTED is any routed version with the same pads: from it come the
connections of the pads that have no choice.  The delays of the cells are the ones that nextpnr writes into an SDF file."""
import json,os,re,sys,collections,pickle
import chipdb
from chipdb import split,read,DB
un=lambda s:s.replace('\\','')
P=re.compile(r"X(\d+)/Y(\d+)/(-?\d+)_(-?\d+)_(.*)->(-?\d+)_(-?\d+)_(.*)")
kind={'TRELLIS_COMB':0,'TRELLIS_FF':1,'TRELLIS_RAMW':2,'DP16KD':3}
def belof(c):
    x,y,b=re.fullmatch(r"X(\d+)/Y(\d+)/(.*)",c['attributes']['NEXTPNR_BEL']).groups(); k=kind.get(c['type'],4)
    z=2*'ABCD'.index(b[5])+int(b[-1]) if k<2 else 4 if k==2 else int(b[-1]) if k==3 else 0
    return int(x),int(y),z,b
class Netlist:
    def __init__(s,placed,sdf,routed):
        s.doc=json.load(open(placed)); s.m=m=next(iter(s.doc['modules'].values())); s.cells=m['cells']; s.names=list(s.cells); s.ids={n:i for i,n in enumerate(s.names)}
        s.drv={}; s.snk=collections.defaultdict(list)
        for n,c in s.cells.items():
            for p,bs in c['connections'].items():
                for b in bs:
                    if c['port_directions'][p]=='output': s.drv[b]=(n,p)
                    else: s.snk[b].append((n,p))
        s.sdf={}; s.arcs=collections.defaultdict(list); s.launch={}; s.setup={}; cur=None
        for l in open(sdf):
            w=l.split()
            if not w: continue
            if w[0]=='(INTERCONNECT': s.sdf[un(w[2])]=(un(w[1]),float(re.search(r':([\d.]+)\)',l)[1]))
            if w[0]=='(INSTANCE': cur=un(w[1].rstrip(')'))
            elif w[0]=='(IOPATH':
                d=int(re.search(r":(\d+)\)",l)[1])
                if w[1] in('CLK','CLKA','CLKB','WCK'): s.launch[cur,w[2]]=d
                elif w[1]=='(posedge': s.launch[cur,w[3]]=d
                # nextpnr counts the carry of a slice twice in a design that it reads again (with the first table and with the second); once is right
                else: s.arcs[cur].append((w[1],w[2],0 if (w[1],w[2])==('FCI','FCO') and cur.endswith('1') else d))
            elif w[0]=='(SETUPHOLD':
                q=re.search(r"edge (\S+)\) \(posedge \S+\) \((\d+):(\d+):(\d+)\)",l); s.setup[cur,q[1]]=max(int(q[4]),s.setup.get((cur,q[1]),0))
        s.multipliers()
        # pads: the switches without choice, from a routed version
        r=next(iter(json.load(open(routed))['modules'].values())); s.padin={}; s.padout={}
        io={}
        for n,c in r['cells'].items():
            if c['type']=='TRELLIS_IO':
                for p,b in c['connections'].items():
                    if b: io.setdefault(b[0],[]).append((n,p,c['port_directions'][p]))
        for v in r['netnames'].values():
            b=v['bits'][0]
            if b not in io or not v['attributes'].get('ROUTING'): continue
            w=v['attributes']['ROUTING'].split(';'); up={}
            for k in range(0,len(w)-2,3): up[w[k]]=w[k+1]
            for n,p,d in io[b]:
                x,y,_,bel=belof(r['cells'][n])
                if p=='B': continue
                if d=='input':
                    pads=[k for k in up if k==f"X{x}/Y{y}/{'PADDT' if p=='T' else 'PADDO'}{bel[-1]}_PIO"]
                    if not pads: continue
                    k=pads[0]; tail=[]
                    while True:
                        q=P.fullmatch(up[k]); tail.append((k,up[k])); src=(int(q[1])+int(q[3]),int(q[2])+int(q[4]),q[5]); k=f"X{src[0]}/Y{src[1]}/{src[2]}"
                        if re.fullmatch(r"J[ABCD]\d",src[2]): break
                    s.padin[n,p]=(src,tail)
                else:
                    k=f"X{x}/Y{y}/JPADDI{bel[-1]}_PIO"; tail=[(k,'')]; down={}
                    for a,q in up.items():
                        if q: q_=P.fullmatch(q); down.setdefault(f"X{int(q_[1])+int(q_[3])}/Y{int(q_[2])+int(q_[4])}/{q_[5]}",[]).append((a,q))
                    while not re.fullmatch(r".*/J[FQ]\d",k):
                        assert len(down[k])==1,(k,down[k]); a,q=down[k][0]; tail.append((a,q)); k=a
                    x_,y_,nm=re.fullmatch(r"X(\d+)/Y(\d+)/(.*)",k).groups(); s.padout[n,p]=((int(x_),int(y_),nm),tail)
        # block memories: fixed connections
        s.ebr={}
        for i in range(9):
            for a,b,f in read(f'MIB_EBR{i}'):
                if f: s.ebr[i,split(a)]=split(b); s.ebr[i,'to',split(b)]=split(a)
        s.nets=[b for b in s.drv if s.snk[b]]
    def multipliers(s):
        """MULT18X18D: nextpnr knows no block that uses only the middle register (it times it as if it had none), so the delays come from the database; the way from
        each pin to the ordinary wires is always the same, for each of the four places in a group: multiplier_pins.json, read off a small design that nextpnr has routed"""
        s.mult={}
        for n,c in s.cells.items():
            if c['type']!='MULT18X18D': continue
            on=[w for w in('INPUTA','PIPELINE','OUTPUT') if c['parameters'].get(f'REG_{w}_CLK','NONE')!='NONE']; mode={(): 'NONE',('INPUTA',):'INPUT',('PIPELINE',):'PIPELINE',('OUTPUT',):'OUTPUT',('INPUTA','PIPELINE','OUTPUT'):'ALL'}[tuple(on)]
            if not s.mult: DELAYS=json.load(open(f"{DB}/timing/speed_8/cells.json")); PINS=json.load(open(os.path.join(os.path.dirname(os.path.abspath(chipdb.__file__)),'multiplier_pins.json')))
            for k in [k for k in s.launch if k[0]==n]: del s.launch[k]
            for k in [k for k in s.setup if k[0]==n]: del s.setup[k]
            s.arcs[n]=[]; s.mult[n]=PINS[belof(c)[3]]; con={p for p,b in c['connections'].items() if b}; bus=lambda p: [q for q in con if q==p or q.rstrip('0123456789')==p]
            for e in DELAYS['MULT18X18D:REGS='+mode]:
                if e['type']=='SetupHold': s.setup.update({(n,q):e['setup'][2] for q in bus(e['pin'])})
                elif e['from_pin'][:3]=='CLK': s.launch.update({(n,q):max(e['rising'][2],e['falling'][2]) for q in bus(e['to_pin'])})
                else: s.arcs[n]+=[(a,b,max(e['rising'][2],e['falling'][2])) for a in bus(e['from_pin']) for b in bus(e['to_pin'])]
    def hops(s,n,p):
        """the ordinary wire of a pin of a multiplier, and the wires and switches between them"""
        x,y,_,_=belof(s.cells[n]); (a,b,w),l=s.mult[n][p]; at=lambda q: f"X{x+q[0]}/Y{y+q[1]}/"+'/'.join(q[2:])
        return (x+a,y+b,w),[(at(u),at(v) if v else '') for u,v in l]
    def inside(s,n,p):
        "the time of these switches, for the router, which starts and ends at the ordinary wire (audit.py counts them itself)"
        if n not in s.mult or p not in s.mult[n]: return 0
        side=lambda q: (int(q[0]),int(q[1]),q[2]); return sum(chipdb.delay(*(side(q.split('_',2)) for q in v[2].split('->')))[1] for _,v in s.mult[n][p][1] if v)
    def dedicated(s,n,p):
        t=s.cells[n]['type']; mode=s.cells[n]['parameters'].get('MODE')
        return t=='DCCA' or p in('FCO','FCI','F1','WCK','CLK','CLKA','CLKB','LSR','CLKI','CLKO') or p[:3] in('WAD','WDO') or p=='CLK0' or p=='WD' or p[:4]=='WADO'
    def source(s,n,p):
        """the wire where a net starts, for route.cc, and what comes before"""
        c=s.cells[n]; x,y,z,b=belof(c); k=kind.get(c['type'],4)
        if s.dedicated(n,p): return None
        if k==0: return (x,y,f"F{z}_SLICE" if p=='F' else f"F{'5X'[z%2]}{'ABCD'[z//2]}_SLICE"),None
        if k==1: return (x,y,f"Q{z}_SLICE"),None
        if k==3:
            a=(0,0,f"J{p}_EBR"); d=s.ebr[2*z,'from',a] if (2*z,'from',a) in s.ebr else s.ebr[2*z,'to',a] if (2*z,'to',a) in s.ebr else s.ebr[2*z,a]
            return (x+d[0],y+d[1],d[2]),[(f"X{x}/Y{y}/{a[2]}",''),(f"X{x+d[0]}/Y{y+d[1]}/{d[2]}",f"X{x}/Y{y}/0_0_{a[2]}->{d[0]}_{d[1]}_{d[2]}")]
        if n in s.mult: return s.hops(n,p)
        return s.padout.get((n,p))
    def target(s,n,p):
        """the wire where a connection ends, the table of best.cc, whether the inputs of the table may be exchanged, and what comes after"""
        c=s.cells[n]; x,y,z,b=belof(c); k=kind.get(c['type'],4); mode=c['parameters'].get('MODE','LOGIC')
        if s.dedicated(n,p): return None
        if k==0:
            if p in 'ABCD' and len(p)==1: return (x,y,f"{p}{z}_SLICE"),(f"L{z}" if mode=='LOGIC' else f"{p}{z}"),mode=='LOGIC',[]
            if p=='M': return (x,y,f"M{z}_SLICE"),f"M{z}",False,[]
            if p in('FXA','FXB'): return (x,y,f"{p}{'ABCD'[z//2]}_SLICE"),'-',False,[]
            if p=='WRE': return (x,y,f"WRE{z//2}_SLICE"),'-',False,[]
        if k==1: return (x,y,f"DI{z}_SLICE" if p=='DI' else f"M{z}_SLICE" if p=='M' else f"CE{z//2}_SLICE"),{'DI':'-','M':f"M{z}",'CE':f"E{z//2}"}[p],False,[]
        if k==2: return (x,y,f"{p[0]}{4+int(p[1])}_SLICE"),f"{p[0]}{4+int(p[1])}",False,[]
        if k==3:
            a=(0,0,f"J{p}_EBR"); d=s.ebr[2*z,'to',a] if (2*z,'to',a) in s.ebr else s.ebr[2*z,a]
            return (x+d[0],y+d[1],d[2]),'-',False,[(f"X{x}/Y{y}/{a[2]}",f"X{x}/Y{y}/{d[0]}_{d[1]}_{d[2]}->0_0_{a[2]}")]
        if n in s.mult: w,l=s.hops(n,p); return w,'-',False,l
        r=s.padin.get((n,p)); return r and (r[0],'-',False,r[1])
if __name__=='__main__':
    placed,routed,sdf,out=sys.argv[1:5]; N=Netlist(placed,sdf,routed); f=open(out,'w'); W=lambda *a:print(*a,file=f)
    grid=json.load(open(f"{DB}/LFE5U-85F/tilegrid.json")); ebr=[]
    for k,v in grid.items():
        if v['type']=='MIB_EBR0':
            r=re.search(r'R(\d+)C(\d+)',k); ebr+=[(int(r[2])+2*i,int(r[1]),i) for i in range(4)]
    W('R',len(ebr)); [W(*e) for e in sorted(ebr)]
    W('C',len(N.cells))
    for n,c in N.cells.items():
        x,y,z,b=belof(c); k=kind.get(c['type'],4); con=c['connections']; pr=c['parameters']
        W(k,x,y,z,((con.get('CE') or [-1])[0] if pr.get('CEMUX')!='1 ' else -2) if k==1 else 0,1 if con.get('M') else 0,{'CCU2':1,'DPRAM':2,'RAMW_BLOCK':3}.get(pr.get('MODE'),0) if k==0 else 0)
    opin={};O=[];ipin={};I=[]
    for b in N.nets:
        n,p=N.drv[b]; t=N.source(n,p); opin[n,p]=len(O); O.append((N.ids[n],N.launch[n,p]+N.inside(n,p) if (n,p) in N.launch else -1,*(t[0] if t else (-1,-1,'-'))))
        for q,r in N.snk[b]:
            if r in('CLK','CLKA','CLKB','WCK','LSR','CLKI','CLK0'): continue
            t=N.target(q,r); d=N.dedicated(q,r)
            ipin[q,r]=len(I); I.append((N.ids[q],opin[n,p],N.setup[q,r]+N.inside(q,r) if (q,r) in N.setup else 0 if N.cells[q]['type']=='TRELLIS_FF' else -1,1 if d or t is None else 0,*(t[0] if t and not d else (-1,-1,'-')),t[1] if t and not d else '-',int(t[2]) if t and not d else 0))
    W('O',len(O)); [W(*o) for o in O]; W('I',len(I)); [W(*i) for i in I]
    A=[(ipin[n,a],opin[n,b],d) for n,l in N.arcs.items() for a,b,d in l if (n,a) in ipin and (n,b) in opin]
    W('A',len(A)); [W(*a) for a in A]
    par=list(range(len(N.cells)))
    def g(a):
        while par[a]!=a: par[a]=par[par[a]]; a=par[a]
        return a
    for b in N.nets:
        n,p=N.drv[b]
        for q,r in N.snk[b]:
            if r in('FXA','FXB','F1','FCI','DI','WD','WAD0'): par[g(N.ids[n])]=g(N.ids[q])
    at={(c['type'],)+belof(c)[:3]:N.ids[n] for n,c in N.cells.items()}
    for n,c in N.cells.items():
        x,y,z,_=belof(c)
        if c['type']=='TRELLIS_RAMW':
            for z2 in range(6): par[g(at['TRELLIS_COMB',x,y,z2])]=g(N.ids[n])
        if c['type']=='TRELLIS_COMB' and c['parameters'].get('MODE')=='CCU2': par[g(at['TRELLIS_COMB',x,y,z^1])]=g(N.ids[n])
    W('G'); W(*[g(i) for i in range(len(N.cells))])
    print(len(N.cells),'cells',len(O),'nets',len(I),'connections, without a target',sum(1 for i in I if i[5]==-1 or i[4]==-1),'pads',len(N.padin),len(N.padout))
