"""ties.py FIRST.json FIRST.config NEW.json NEW.config OUT.config: the constants at the inputs of the block memories.
nextpnr forgets them when it reads a design again.  FIRST is the design as nextpnr first wrote it, NEW the one that it wrote after it read it again."""
import json,re,sys
from chipdb import split,read
from netlist import belof
first,fconf,new,nconf,out=sys.argv[1:]
wire={}
for i in range(9):
    for a,b,f in read(f'MIB_EBR{i}'):
        if f: wire[i,split(b)[2]]=split(a)
def tiles(f):
    t={}; cur=None
    for l in open(f):
        if l.startswith('.tile '): cur=t.setdefault(l.split()[1],[])
        elif l.strip()=='' or l[0]=='.': cur=None
        elif cur is not None: cur.append(l.strip())
    return t
def rams(f):
    m=next(iter(json.load(open(f))['modules'].values())); return {n:(belof(c),c) for n,c in m['cells'].items() if c['type']=='DP16KD'}
where=lambda bel,p:(lambda d:(f"CIB_R{bel[1]+d[1]}C{bel[0]+d[0]}:CIB_EBR",d[2]))(wire[2*bel[2],f"J{p}_EBR"])
flip=lambda w:bool(re.match(r'JCLK|JLSR',w))  # the text says the opposite of the value there
A,B=tiles(fconf),tiles(nconf); add={}; n=0
for r,(bel,c) in rams(first).items():
    to=rams(new)[r][0]
    for p,b in c['connections'].items():
        if b or c['port_directions'][p]!='input' or (2*bel[2],f"J{p}_EBR") not in wire: continue
        t,w=where(bel,p); v=[l.split()[2] for l in A.get(t,[]) if l.startswith(f"enum: CIB.{w}MUX ")]
        if v:
            t2,w2=where(to,p); x=int(v[0])^flip(w)^flip(w2); add.setdefault(t2,[]).append(f"enum: CIB.{w2}MUX {x}"); n+=1
s=[]; seen=set()
for l in open(nconf):
    s.append(l)
    if l.startswith('.tile '):
        t=l.split()[1]
        if t in add: s+=[x+'\n' for x in dict.fromkeys(add[t]) if x not in B[t]]; seen.add(t)
rest=[t for t in add if t not in seen]
if rest:
    i=next(i for i,l in enumerate(s) if l.startswith('.tile_group') or l.startswith('.bram_init'))
    s[i:i]=[x for t in rest for x in [f".tile {t}\n"]+[y+'\n' for y in dict.fromkeys(add[t])]+['\n']]
open(out,'w').writelines(s); print(n,'constants')
