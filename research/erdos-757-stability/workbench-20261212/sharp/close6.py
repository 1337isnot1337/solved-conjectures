import check_prescriptions as ck
from check_prescriptions import ROOT,projection,closure
from itertools import combinations,product
from collections import Counter
import os,pickle
def triples(V):
 if not V:
    yield ()
    return
 x=V&-V;L=V-x;B=L
 while B:
    y=B&-B;B-=y
    for Q in triples(L-y):
      yield (x|y,)+Q
specs=list(triples(63))
def joined(A,B,a,b,u,i,marks):
 S=set()
 for x,y in product(A,B):
    w=(y&((1<<ROOT[u])-1))|((x&2)>>1)|(((x&4)>>2)<<i)
    if x&1 or x&2 and y&1 or x&4 and y>>i&1:
      z=(x>>3)|((y>>ROOT[u])<<a)
      S.add(z|(projection(w,marks)<<(a+b)))
 return ck.top(S)
def check(db):
 C=Counter();M=Counter();ev={}
 for u in ROOT:
  for i in range(1,ROOT[u]):
    extra=tuple(j for j in range(ROOT[u]) if j!=i and (j or u!='Z'))
    for a in range(7):
      for b in range(7-a):
       for marks in combinations(extra,6-a-b):
        for A,B in product(db['P',a],db[u,b]):
          C[u]+=1
          T=joined(A,B,a,b,u,i,marks)
          for sp in specs:
            if not any(all(x&p for p in sp)for x in T):
               key=(a,b,u,len(marks))
               M[key]+=1
               ev[key]=(a,b,u,i,marks,A,B,T,sp)
 print(C, M)
 for k,v in ev.items():print(k,v)
if __name__=='__main__':
 if not os.path.isfile('db6'):
    d=closure()
    pickle.dump(d,open('db6','wb'))
 else:d=pickle.load(open('db6','rb'))
 check(d)
