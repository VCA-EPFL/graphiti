"""carry.py OLD.json OLD_PADS.json OLD_ROUTES NEW.json NEW_PADS.json SDF_OLD SDF_NEW OUT: the routes of a finished chip for a netlist that is almost the same: nets are found by the cell that drives them.
Nets with other ends keep their wires: the router (`mend`) cuts what leads nowhere and adds what is missing."""
import sys,json; from netlist import Netlist
o,op,ro,n,np,so,sn,out=sys.argv[1:]; A=Netlist(o,so,op); B=Netlist(n,sn,np); key=lambda N,b: N.drv[b]
def ends(N,b): return sorted((q,p,str(N.cells[q]['attributes'].get('NEXTPNR_BEL'))) for q,p in N.snk[b] if N.cells[q]['type']!='TRELLIS_IO' and not N.dedicated(q,p))
where=lambda N,b: N.cells[N.drv[b][0]]['attributes'].get('NEXTPNR_BEL')
new={key(B,b):i for i,b in enumerate(B.nets)}; names={i:b for i,b in enumerate(A.nets)}; keep={}; drop=[]
for i,b in names.items():
    k=key(A,b); j=new.get(k)
    if j is None: continue
    c=B.nets[j]
    if where(A,b)==where(B,c) and A.cells[k[0]]['type']!='TRELLIS_IO': keep[i]=j; ends(A,b)==ends(B,c) or drop.append(k)
f=open(out,'w'); on=False
for l in open(ro):
    if l[0]=='N': i=int(l.split()[1]); on=i in keep; l=f'N {keep.get(i)}\n'
    elif l[0]=='D': break
    if on: f.write(l)
print(len(keep),'nets kept of',len(A.nets),'; new netlist has',len(B.nets),'; changed:',len(drop),drop[:12])
