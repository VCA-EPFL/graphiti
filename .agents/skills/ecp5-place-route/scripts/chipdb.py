"""chipdb.py OUT: the wires and switches of a logic tile and of an interconnect tile, with the delay of each switch, from the database of Project Trellis.
As a program it writes the wires, switches and tiles of an LFE5U-85F for best.cc, place.cc and route.cc."""
import importlib.util, json, os, re, sys
def database():
    if 'ECP5_DB' in os.environ: return os.environ['ECP5_DB']
    s = importlib.util.find_spec('yowasp_nextpnr_ecp5')
    if not s: raise SystemExit('set ECP5_DB to the folder ECP5 of the database of Project Trellis, or use the Python that has yowasp-nextpnr-ecp5')
    return os.path.join(os.path.dirname(s.origin), 'share/trellis/database/ECP5')
DB=database()
ic=json.load(open(f"{DB}/timing/speed_8/interconnect.json"))
def split(name):
    m=re.match(r"((?:[NS]\d+)?)((?:[EW]\d+)?)_(.*)",name)
    if not m or not (m[1] or m[2]): return 0,0,name
    y=int(m[1][1:])*(1 if m[1][0]=="S" else -1) if m[1] else 0
    x=int(m[2][1:])*(1 if m[2][0]=="E" else -1) if m[2] else 0
    return x,y,m[3]
def read(kind):
    r=[];cur=None
    for l in open(f"{DB}/tiledata/{kind}/bits.db"):
        w=l.split()
        if not w: cur=None
        elif w[0]=='.mux': cur=w[1]
        elif w[0]=='.fixed_conn': r.append((w[2],w[1],1)); cur=None
        elif w[0][0]=='.': cur=None
        elif cur: r.append((w[0],cur,0))
    return r
def wc(n):
    m=re.fullmatch(r"([HV])0([0126])([NSEWLRTB])\d\d\d\d",n)
    if m: return f"span{m[2]}{m[1].lower()}{m[3].lower()}"
    if n.endswith('_SLICE'): return 'slice'
    m=re.fullmatch(r"(J?[ABCDMFQ])\d",n)
    if m: return m[1].lower()
    m=re.fullmatch(r"(J?(CE|LSR|CLK))\d",n)
    if m: return m[1].lower()
    m=re.fullmatch(r"(MUX(CLK|LSR))\d",n)
    if m: return m[1].lower()
    return n.lower()
missing={}
AS_NEXTPNR=False  # nextpnr takes F5 for an output of a multiplexer inside the slice, and gives no delay to what starts there
def delay(s,d):
    """largest delay and its increase for each switch behind the same wire, as nextpnr computes them"""
    (sx,sy,sn),(dx,dy,dn)=s,d; a,b=wc(sn),wc(dn); x,y=dx-sx,dy-sy
    if AS_NEXTPNR and (dn=='F5' or sn=='F5') and b!='slice': return 'f5',0,0
    if b=='slice': return 'slice',0 if dn[:2] in('FX','FC') else 34,0
    if a=='slice': return 'slice',34 if re.fullmatch(r"[FQ]\d_SLICE|W.*",sn) else 0,0
    if sn.endswith('_EBR') or dn.endswith('_EBR'): return 'ebr_internal',int(1.1*ic['ebr_internal']['delay'][2]),int(1.1*ic['ebr_internal']['fanout'][2])      # between the pins of a block memory and the wires
    if dn[:2]=='FX' or 'FCO' in sn or 'FCI' in dn: return 'inside',0,0
    suf=(('n%d'%-y if y<0 else 's%d'%y if y>0 else '')+('w%d'%-x if x<0 else 'e%d'%x if x>0 else ''))
    c=f"{a}_to_{b}"+('_'+suf if suf else '')
    if c not in ic: missing[c]=missing.get(c,0)+1; return c,50,0
    return c,int(1.1*ic[c]['delay'][2]),int(1.1*ic[c]['fanout'][2])
def lutperm():
    return [((0,0,f"{a}{i}"),(0,0,f"{b}{i}_SLICE")) for i in range(8) for a in 'ABCD' for b in 'ABCD' if a!=b]
if __name__=='__main__':
    names={}
    def nid(n): return names.setdefault(n,len(names))
    out=[]
    for t,kind in ((1,'PLC2'),(2,'CIB_EBR')):
        for a,b,f in read(kind):
            s,d=split(a),split(b)
            if any(re.search(r"CIBTEST|HPBX|BOUNCE|^(MUX)?J?CLK|JQ\d_|JF\d_",w[2]) for w in(s,d)): continue
            c,x,fo=delay(s,d)
            out.append((t,nid(s[2]),s[0],s[1],nid(d[2]),d[0],d[1],x,fo))
    for s,d in lutperm(): out.append((3,nid(s[2]),0,0,nid(d[2]),0,0,34,0))
    grid=json.load(open(f"{DB}/LFE5U-85F/tilegrid.json"))
    cib=sorted(map(str,read('CIB_EBR')))
    like={k for k in os.listdir(f"{DB}/tiledata") if 'CIB' in k and [x for x in sorted(map(str,read(k)))]and set(map(str,read('CIB')))<=set(map(str,read(k)))}
    T=[]
    for k,v in grid.items():
        r=re.search(r"R(\d+)C(\d+)",k)
        if v['type']=='PLC2': T.append((int(r[2]),int(r[1]),1))
        elif v['type'] in like: T.append((int(r[2]),int(r[1]),2))
    f=open(sys.argv[1],'w')
    print(len(names),*sorted(names,key=names.get),file=f); print(len(out),file=f)
    for o in out: print(*o,file=f)
    print(len(T),file=f)
    for t in T: print(*t,file=f)
    print(len(names),'names',len(out),'switches',len(T),'tiles',sorted(like))
