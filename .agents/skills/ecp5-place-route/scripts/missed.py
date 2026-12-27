"""missed.py ROUTED.json SDF PERIOD [NAMES.json MAPPED.json PLACED.json NETLIST]: why a routed chip misses a period (in ps).
How much of the slow paths is gates, distance and detour, how many ends miss it, and from which word to which."""
import collections, re, statistics as st, sys
import audit
sys.setrecursionlimit(100000); goal = float(sys.argv[3]); N, d, src, A = audit.honest(sys.argv[1], sys.argv[2], full=True)
P=lambda c: re.match(r'X(\d+)/Y(\d+)',N.cells[c]['attributes']['NEXTPNR_BEL']).groups()
ends=[]
for i,s in N.setup.items():
    if i not in src: continue
    t=A(src[i])[0]+d.get(i,0)+s; j=i; wires=[]
    while j in src:
        o=src[j]; w=d.get(j,0)
        if w>0: a,b=P(o[0]),P(j[0]); wires.append((w,abs(int(a[0])-int(b[0]))+abs(int(a[1])-int(b[1]))))
        if A(o)[1] is None: break
        j=(o[0],A(o)[1])
    ends.append((t,wires,i))
ends.sort(key=lambda e:-e[0]); bad=[e for e in ends if e[0]>goal]
print(f'{ends[0][0]:.0f} ps; {len(bad)} of {len(ends)} end points miss {goal:.0f} ps')
for lim in (6000,5750,5500,5250,5000): print(f'  over {lim}: {sum(e[0]>lim for e in ends)}')
print('of these paths: wires', round(st.mean(len(e[1]) for e in bad),1), ' in wires', round(st.mean(sum(w for w,_ in e[1]) for e in bad)), 'ps, in gates', round(st.mean(e[0]-sum(w for w,_ in e[1]) for e in bad)), 'ps; per wire', round(st.mean(w for e in bad for w,_ in e[1])), 'ps,', round(st.mean(l for e in bad for _,l in e[1]),1),'tiles')
b=collections.defaultdict(list)
for i,w in d.items():
    if i in src and w>0:
        p,q=P(src[i][0]),P(i[0]); b[min(24,(abs(int(p[0])-int(q[0]))+abs(int(p[1])-int(q[1])))//2*2)].append(w)
print('tiles: median and best tenth of the wires'); print('  '.join(f'{k}: {st.median(v):.0f}/{sorted(v)[len(v)//10]:.0f}' for k,v in sorted(b.items())))
print('number of wires in a missed path:', sorted(collections.Counter(len(e[1]) for e in bad).items()))
if len(sys.argv) > 4:
    from floorplan import *
    c=Chip(*sys.argv[4:8]); idx={n:k for k,n in enumerate(c.names)}; big={BLOCK:'memory',PAD:'pad',WRITE:'write',LUT:'write'}
    def word(n):
        k=idx.get(n); r=c.register.get(k) if k is not None else None
        return r[0] if r else big.get(c.cells[k][0],'?') if k is not None else '?'
    g=collections.defaultdict(list); wire=collections.Counter()
    for t,w,i in bad:
        j=i
        while j in src:
            o=src[j]
            if A(o)[1] is None: break
            j=(o[0],A(o)[1])
        a,z=word(src[j][0] if j in src else j[0]),word(i[0])
        a,z=(re.sub(r'^[ABC][01]\.','*.',x) for x in (a,z)); g[a,z].append((t,len(w),sum(x for x,_ in w)/max(1,len(w)),sum(l for _,l in w)/max(1,len(w))))
        wire[a]+=1
    for k,v in sorted(g.items(),key=lambda k:-sum(x[0]-goal for x in k[1]))[:28]: print(f'{k[0]:14} -> {k[1]:12} {len(v):4} missed, worst {max(x[0] for x in v):.0f}, {st.mean(x[1] for x in v):.1f} wires of {st.mean(x[2] for x in v):.0f} ps, {st.mean(x[3] for x in v):.0f} tiles')
