# Match induced graphs to the ten-vertex data by their entire decks.
import itertools, pickletools,math,collections
import numpy as np
from functools import cache
C=collections.Counter
def read9():
 marks=[]
 for op,a,i in pickletools.genops(open("numeric/cache_n9.pkl","rb")):
  if op.name=='MARK':marks.append([])
  elif op.name.startswith("BININT"):marks[-1].append(a)
  elif op.name=="APPENDS":
   m=marks.pop()
   if len(m)==9:yield tuple(m)
@cache
def key(t):
 # Canonical labelled-neighborhood quotient with vertex masses; no graph outside
 # the five-cycle blow-ups needs to be matched.
 if len(set(t))>6:return None
 groups=[(v,t.count(v),t.index(v)) for v in set(t)]
 return min(tuple((mass,sum(1<<j for j,(_,_,v) in enumerate(P) if (a>>v)&1)) for a,mass,_ in P)
            for P in itertools.permutations(groups))
def states():
 nine=list(itertools.islice(read9(),1897))
 # Restrict to at most 5 original color classes plus optional isolated padding.
 nids={key(g):i for i,g in enumerate(nine) if len(set(g))<=6}
 print('keys',len(nids),sum(len(set(g))<=6 for g in nine),flush=True)
 assert len(nids)==sum(len(set(g))<=6 for g in nine)
 p=np.load("numeric/c5lift_cache.npz",allow_pickle=False)
 decks=[[]for _ in range(int(p['nJ']))]
 for i,j,a in zip(p['Dcol'].tolist(),p['Drow'].tolist(),p['Dval'].tolist()):
  k=round(a*10)
  assert abs(a*10-k)<1e-8
  decks[i].extend([j]*k)
 assert all(len(g)==10 for g in decks)
 ids={tuple(sorted(d)):i for i,d in enumerate(decks)}
 assert len(ids)==len(decks)
 return nids,ids
@cache
def word(count):
 a=[j for j,n in enumerate(count) for _ in range(n)]
 return tuple(sum(1<<j for j,y in enumerate(a) if x<5 and y<5 and ((x-y)%5 in (1,4))) for x in a)
def counts(n,k):
 if k==1:yield (n,);return
 for x in range(n+1):
  for q in counts(n-x,k-1):yield (x,)+q
def mass(n,weight):
 return math.factorial(sum(n))*math.prod(w**a for a,w in zip(n,weight))//math.prod(map(math.factorial,n))
if __name__=='__main__':
 nine,ten=states()
 # 5 equal parts, plus optional padding with isolates.
 deckrows=[]
 for n in counts(10,6):
  d=[]
  for i,a in enumerate(n):
   if not a:continue
   m=list(n);m[i]-=1
   d+=[nine[key(word(tuple(m)))]]*a
  j=ten[tuple(sorted(d))]
  deckrows.append((j,)+n)
 print('decks found',len(deckrows),len(set(d[0] for d in deckrows)))
 import json
 json.dump(deckrows,open("decks.json","w"))

