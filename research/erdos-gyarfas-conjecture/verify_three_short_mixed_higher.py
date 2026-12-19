from subprocess import check_output
from itertools import combinations, permutations, product
from collections import Counter

def test(ms,attach,extra,art,SW,center,rot,col):
    T=6+sum(len(m[1])-3 for m in ms.values())
    D={i:{a:j for j,a in enumerate(sorted({x for e in m[0] for x in e}))} for i,m in ms.items()}
    D[art]={'0':0,'1':1}
    active=sum(1<<r for r in ms)
    data=[center,len(ms[center][1]),(sum(SW)-T)//2,active,art,sum(v<<r for r,v in enumerate(col))]
    left={r:list(ms[r][1]) for r in ms}
    for a,b,x,y in attach:
        left[a].remove(x);left[b].remove(y)
    for r in range(4):
        if r not in ms:
            data+=[0,0,0,0,0]
            continue
        es,p,s=ms[r]
        data += [sum(1<<D[r][v] for v in s),len(p),sum(x in s for x in p),SW[r],len(left[r]),*[D[r][v] for v in rot[r]],*[D[r][v] for v in left[r]]]
    data += [len(attach)]
    for a,b,x,y in attach:data += [a,b,D[a][x],D[b][y]]
    es=[(16*r+D[r][a],16*r+D[r][b]) for r,m in ms.items() for a,b in m[0]]
    es += [(16*a+D[a][x],16*b+D[b][y]) for a,b,x,y in extra]
    data+=[len(es)]
    for a,b in es:data += [a,b]
    return int(check_output(['./fan'],input=" ".join(map(str,data)),text=True))
def profiles(ms):
    D=[]
    for r in range(4):
        if r not in ms:
            D.append((0,));continue
        _,p,s=ms[r]
        D.append(sorted({sum((x in s)!=(y in s) for x,y in zip(o,o[1:]+o[:1])) for o in set(permutations(p))}))
    T=6+sum(len(m[1])-3 for m in ms.values())
    yield from (a for a in product(*D) if sum(a)>=T)
def canon(x):
    return min(y[i:]+y[:i] for y in (x,x[::-1]) for i in range(len(x)))
def rotations(ms,SW):
    opts={}
    for r,(_,p,s) in ms.items():
        opts[r]=sorted({canon(o) for o in set(permutations(p)) if sum((x in s)!=(y in s) for x,y in zip(o,o[1:]+o[:1]))==SW[r]})
    for a in product(*opts.values()):yield dict(zip(opts,a))


def coupling(ms,col,req,pair):
    es={(a,b) for a,b in combinations(range(4),2) if col[a]!=col[b]}
    opt=sorted(es-req)
    for k in range(len(opt)+1):
        for Q in combinations(opt,k):
            fixed=sorted(req|set(Q))
            L=[]
            for a,b in fixed:
                L.append(((('a','a'),) if not CROSS else (('a','b'),)) if (a,b)==pair else tuple(product(sorted(set(ms[a][1])),sorted(set(ms[b][1])))))
            for M in product(*L):
                got=[Counter() for r in range(4)]
                Ed=[];At=[]
                for (a,b),(x,y) in zip(fixed,M):
                    got[a][x]+=1;got[b][y]+=1
                    At.append((a,b,x,y))
                    if b<3:Ed.append((a,b,x,y))
                    if (a,b)==pair:Ed.append((a,b,'b','a' if CROSS else 'b'))
                if any(got[r]-Counter(ms[r][1]) for r in range(4)):continue
                yield At,Ed

import sys
MODE=1
CROSS=0
TARGET=tuple(map(int,sys.argv[1]))
pal=((0,0,0),(0,0,1))[MODE]
states=Counter()
for E in [TARGET]:
 if any(pal[i]==pal[j] and E[i]>E[j] for i,j in combinations(range(3),2)):continue
 acc=[sum(E[r] for r,c in enumerate(pal) if c==i) for i in (0,1)]
 deg=3+abs(acc[0]-acc[1])
 for C in ((int(acc[0]>acc[1]),) if acc[0]!=acc[1] else (0,1)):
  col=pal+(C,)
  for pair in [None]+[(a,b) for a,b in combinations(range(3),2) if E[a]==E[b]==0 and col[a]!=col[b]]:
   req=set()
   if pair is not None:req.add(pair)
   valid=True
   for r,e in enumerate(E):
    if e==0 and (pair is None or r not in pair):
     if col[r]==col[3]:valid=False;break
     req.add((r,3))
   if not valid:continue
   for s in range(deg//2+1):
    ms={r:([('a','q'),('q','b')],'aab' if E[r]==0 else 'aabb','a') for r in range(3)}
    ms[3]=([],"0"*(deg-s)+"1"*s,'1')
    A=list(coupling(ms,col,req,pair))
    for SW in profiles(ms):
     states['profiles']+=1
     hit=False
     for rot in rotations(ms,SW):
      for attach,edges in A:
       states['interfaces']+=1
       if all(test(ms,attach,edges,3,SW,u,rot,col) for u in sorted(ms,key=lambda r:len(ms[r][1]))):
        if E==(0,1,1) and SW==(2,2,4,2):
            assert col==(0,0,1,1) and not any((a,b)==(1,3) for a,b,x,y in attach)
            assert (0,3,'a','1') in attach
            states['extra curvature excluded']+=1
            continue
        states['remaining profile '+str(SW)]+=1
        states['residual']+=1;hit=True
 print('state',E,states,flush=True)
print(states)
if TARGET==(0,1,0):
    assert states==Counter(interfaces=755, profiles=7, residual=23, **{'remaining profile (2, 4, 2, 4)':23}),states
elif TARGET==(0,1,1):
    assert states==Counter(interfaces=1640, profiles=7, residual=52, **{'extra curvature excluded':5, 'remaining profile (2, 4, 4, 2)':52}),states
