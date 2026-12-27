"""inject.py PLACED.json ROUTED.json SDF ROUTES OUT.json: the routes of route.cc in the netlist of nextpnr.  PLACED, ROUTED and SDF as for netlist.py."""
import json,sys
from netlist import Netlist
placed,routed,sdf,routes,out=sys.argv[1:]
N=Netlist(placed,sdf,routed); by={v['bits'][0]:v for v in N.m['netnames'].values() if len(v['bits'])==1}
for v in N.m['netnames'].values(): v['attributes'].pop('ROUTING',None)
R={}; cur=None
for l in open(routes):
    w=l.split()
    if w[0]=='N': cur=R.setdefault(int(w[1]),[])
    elif w[0]=='D': break
    else: cur.append((w[0],w[1] if len(w)>1 else ''))
n=0
for o,b in enumerate(N.nets):
    if o not in R: continue
    r=dict(R[o]); s=N.source(*N.drv[b])
    if s and s[1]: r.pop(R[o][0][0]); r={**dict(s[1]),**r}
    for q,p in N.snk[b]:
        t=None if N.dedicated(q,p) else N.target(q,p)
        if t:
            k=f"X{t[0][0]}/Y{t[0][1]}/{t[0][2]}"; assert k in r,(q,p,k)
            r.update(dict(t[3]))
    by[b]['attributes']['ROUTING']=';'.join(f"{w};{p};1" for w,p in r.items()); n+=1
json.dump(N.doc,open(out,'w')); print(n,'nets')
