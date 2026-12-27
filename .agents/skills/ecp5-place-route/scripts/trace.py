"""trace.py DIR NAME NAMES.json START END [N]: the slowest routed paths from word START to word END (patterns), gate by gate: delay of each gate and wire, distance, fan-out"""
import sys,re,json,collections
import audit; sys.setrecursionlimit(10000)
from floorplan import *
D,n,nm,a,z=sys.argv[1:6]; k=int((sys.argv[6:] or [1])[0]); D+='/'; N,d,src,A=audit.honest(D+n+'.done.json',D+n+'.done.sdf',full=True); names={int(i):v for i,v in json.load(open(nm)).items()}
ch=Chip(nm,D+'mapped.json',D+n+'.json',D+n+'.net'); idx={x:k for k,x in enumerate(ch.names)}; 
def pos(c): m=re.search(r'X(\d+)/Y(\d+)',N.cells[c]['attributes'].get('NEXTPNR_BEL','')); return (int(m[1]),int(m[2])) if m else (0,0)
fan=collections.Counter(src.values()); reg=lambda c: ch.register.get(idx.get(c,-1)); lab=lambda o: '%s[%s]'%tuple(reg(o[0])[:2]) if reg(o[0]) else N.cells[o[0]]['type'].replace('TRELLIS_','')+' '+N.cells[o[0]]['parameters'].get('MODE','')+' '+o[1]+' '+o[0][-52:]
R=[]
def ff(c): return N.cells[c]['type'] in('TRELLIS_FF','DP16KD')
for i,s in N.setup.items():
    if i not in src: continue
    c=i[0]; e=[reg(c)[0] if reg(c) else N.cells[c]['type']]
    if not re.search(z,e[0]): continue
    o=src[i]; steps=[('end '+e[0]+' '+i[1],round(d.get(i,0)),s,pos(c),pos(o[0]),fan[o])]; t=A(o)[0]+d.get(i,0)+s
    while True:
        r=A(o); steps.append((lab(o),round(r[0]),None,pos(o[0]),None,fan[o]))
        prev=(o[0],r[1]) if r[1] else None
        if not prev or prev not in src: break
        steps.append(('  wire to '+prev[1],round(d.get(prev,0)),None,pos(prev[0]),pos(src[prev][0]),fan[src[prev]])); o=src[prev]
    if re.search(a,steps[-1][0]): R.append((t,steps))
R.sort(key=lambda x:-x[0]); print(len(R),'paths')
for t,s in R[:k]: print(round(t),'ps'); [print('   ',*x) for x in s[::-1]]
