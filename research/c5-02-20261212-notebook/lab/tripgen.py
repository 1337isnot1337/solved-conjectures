from split import *
import ast
def make(S,W):
 star,rank,phase,good=form(S)
 n=len(star); w=[tuple(map(int,z)) for z,odd in W if len(odd)>1]
 testable={};sol={}
 for m in range(5,n,2):
  for sub in it.combinations(range(n),m):
   for P in noncross(sub):
    T=[p for p in P if len(p)==3]
    if len(T)!=1:continue
    T=T[0]; Q=tuple(q for q in P if q!=T)
    for t in patterns(P,rank,phase):
     tp=tuple((i,b^t[-1][1]) for i,b in t if i<n)
     for z in w:
      ys={z[i]^b for i,b in tp}
      if len(ys)==1:testable.setdefault((z,T),[[],[]])[ys.pop()].append((Q,tp))
  for (z,T),items in testable.items():
   if z in sol:continue
   for (A,a),(B,b) in it.product(*items):
    U=tuple(sorted(set(A)|set(B)))
    if len(set(sum(U,())))!=2*len(U):continue
    for u in set(range(n))-set(T)-set(sum(U,())):
     i,j,k,l=sorted(T+(u,))
     if not all((x<i<y)==(x<j<y)==(x<k<y)==(x<l<y) for x,y in U):continue
     if not all((x<v<y)==(x<t<y) for (x,y),(v,t) in it.combinations(U,2)):continue
     if good(U+((i,k),)) and good(U+((j,l),)):
      sol[z]=(T,A,B,u,a,b)
      break
    if z in sol:break
  print(S,m,'solved',len(sol),'/',len(w),flush=True)
  if len(sol)==len(w):break
 print('rem',S,[(s,odd) for s,odd in W if len(odd)>1 and tuple(map(int,s)) not in sol],flush=True)
 return sol
if __name__=='__main__':
 import sys
 for k in (list(map(int,sys.argv[1:])) or range(2,7)):
  S={0:[k]};W=ast.literal_eval(open(f'split{k}').read());d=make(S,W)
  open(f'cores{k}','w').write(repr(d))
