from subtypes import *
def covers(F,n,mx=100000):
 C=sorted(set(c for f in F for c in sub(f)))
 with Solver('cadical195') as sat:
  for e in F:sat.add_clause(list(sub(e)))
  for e,f in combinations(C,2):
   if e&f in (e,f) or (e&f).bit_count()==1:
    sat.add_clause([-e,-f])
  H=[]
  while sat.solve():
   block=[m for m in sat.get_model() if m in C]
   while block:
    q=next((c for c in block if all(any(d!=c and d&e==d for d in block) for e in F)),None)
    if q is None:break
    block.remove(q)
   H.append(block)
   sat.add_clause([-e for e in block])
   if len(H)>mx:break
  return H
if __name__=='__main__':
 F=fano()+[7]
 for i in [0,1,2]:
  L=covers(F if not i else F[:i-1]+F[i:],7)
  print(i,len(L))
  for c in L[:12]:print(*map(word,c))
