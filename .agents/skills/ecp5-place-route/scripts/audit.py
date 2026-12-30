"""audit.py ROUTED.json SDF: the clock of a routed design, with the delay that nextpnr omits for the wires F5."""
import sys,collections,re
import chipdb
from netlist import Netlist,P
def honest(js,sdf,as_np=False,show=False,full=False):
    chipdb.AS_NEXTPNR=as_np; N=Netlist(js,sdf,js); d={}
    for v in N.m['netnames'].values():
        r=v['attributes'].get('ROUTING'); b=v['bits'][0]
        if not r or b not in N.drv or N.drv[b][1]=='CLKO': continue
        r=r.split(';'); up={}
        for k in range(0,len(r)-2,3): up[r[k]]=r[k+1]
        src={}
        for w,p in up.items():
            if p: q=P.fullmatch(p); src[w]=(f"X{int(q[1])+int(q[3])}/Y{int(q[2])+int(q[4])}/{q[5]}",chipdb.delay((int(q[3]),int(q[4]),q[5]),(int(q[6]),int(q[7]),q[8])))
        fan=collections.Counter(s[0] for s in src.values()); t={}
        def D(w):
            if w not in t:
                if w not in src: t[w]=0
                else: s,(c,x,f)=src[w]; t[w]=D(s)+x+f*fan[s]
            return t[w]
        for n,p in N.snk[b]:
            g=N.target(n,p) if not N.dedicated(n,p) else None
            if g:
                w=f"X{g[0][0]}/Y{g[0][1]}/{g[0][2]}"
                if w not in up: w=[k for k in up if k.startswith(f"X{g[0][0]}/Y{g[0][1]}/")][0] if g[3] else None
                if w is None: raise Exception((n,p,g))
                if n in N.mult: w=max([w]+[u for u,_ in g[3] if u in up],key=D)      # up to the pin itself
                d[n,p]=D(w)
    # longest path
    sys.setrecursionlimit(100000); arr={}; rev=collections.defaultdict(list)
    for n,l in N.arcs.items():
        for a,b,x in l: rev[n,b].append((a,x))
    src={(n,p):N.drv[b] for b,l in N.snk.items() if b in N.drv for n,p in l}
    def A(o):
        if o not in arr:
            arr[o]=(N.launch[o],None) if o in N.launch else (-1e9,None)
            for a,x in rev[o]:
                if (o[0],a) in src:
                    y=A(src[o[0],a])[0]+d.get((o[0],a),0)+x
                    if y>arr[o][0]: arr[o]=(y,a)
        return arr[o]
    T=max((A(src[i])[0]+d.get(i,0)+s,i) for i,s in N.setup.items() if i in src)
    if full: return N,d,src,A
    if show:
        i=T[1]; sys.stdout.write(f"{T}\n")
        while i in src:
            o=src[i]; sd=N.sdf.get(f"{i[0]}/{i[1]}",(0,-1))[1]; print(i,'from',o,'route',round(d.get(i,0)),'nextpnr',sd,'arrives',round(A(o)[0]))
            if A(o)[1] is None: break
            i=(o[0],A(o)[1])
    return T
if __name__=='__main__':
    for a in (True,False): T=honest(sys.argv[1],sys.argv[2],a); print('as nextpnr' if a else 'with the delay of F5',round(T[0]),'ps',round(1e6/T[0],2),'MHz')
