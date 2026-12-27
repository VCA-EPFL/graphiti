"""apply.py PLACED.json POSITIONS OUT.json: the netlist with the new positions, not routed."""
import json,re,sys
d=json.load(open(sys.argv[1])); m=next(iter(d['modules'].values()))
L=[tuple(map(int,l.split())) for l in open(sys.argv[2])]
for (n,c),(k,x,y,z) in zip(m['cells'].items(),L):
    if k==4: continue
    b=f"SLICE{'ABCD'[z//2]}.{'COMB' if k==0 else 'FF'}{z%2}"
    old=c['attributes']['NEXTPNR_BEL'].split('/')[2]
    if k==0: b=re.sub(r'\d+$','',old[7:]); b=f"SLICE{'ABCD'[z//2]}.{b}{z%2}"
    elif k==1: b=re.sub(r'\d+$','',old[7:]); b=f"SLICE{'ABCD'[z//2]}.{b}{z%2}"
    elif k==2: b=old
    else: b=f"EBR{z}"
    c['attributes']['NEXTPNR_BEL']=f"X{x}/Y{y}/{b}"
for n in m['netnames'].values(): n['attributes'].pop('ROUTING',None)
json.dump(d,open(sys.argv[3],'w'))
