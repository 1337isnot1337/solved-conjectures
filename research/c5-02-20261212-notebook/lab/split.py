from gates import *
from pysat.solvers import Solver
def form(S):
 m,L,B=med(S)
 N=len(L)
 u=vals(m,N)
 D=[(a,b,(u[a]^u[b]).bit_count()) for a in range(N) for b in range(a) if (u[a]^u[b]).bit_count()<min(a-b,N-a+b)]
 def good(P):
  R=vals(match(N,[[2*i for i in v] for v in P]),N)
  return all((R[a]^R[b]).bit_count()<=d for a,b,d in D)
 star=sum([list(reversed([x//2 for x in B[5*i%11]])) for i in range(11)],[])
 rank={x:i for i,x in enumerate(star)}
 phase={x//2:i for i in range(11) for x in B[5*i%11]}
 return star,rank,phase,good
def patterns(P,rank,phase):
 T=[p for p in P if len(p)==3]
 Q=[p for p in P if len(p)==2]
 n=len(rank);centers=set(range(n,n+len(T)))
 R=sorted(sum(P,()),key=rank.get);L=len(R);ranks=[phase[x] for x in R];ii=[rank[x] for x in R]
 arcs=[(R[i-1],R[i],(ranks[i]-ranks[i-1]+11*(ii[i]<ii[i-1]))%2) for i in range(L)]
 A=[(x,y,0) for x,y in Q]+[(n+j,x,0) for j,p in enumerate(T) for x in p]
 omit=(L+len(T)-4)//2
 for I in miss(L,omit):
  B=(set(R)|centers)-{x for i in I for x in arcs[i][:2]}
  t=test(A+[arc for i,arc in enumerate(arcs) if i not in I],B)
  if t:yield t
@cache
def miss(L,omit):
 if omit<0:return []
 return [i for i in it.combinations(range(L),omit) if all((j+1)%L not in i for j in i)]
def clauses(S):
 star,rank,phase,good=form(S)
 n=len(star);s=Solver(name='g4')
 s.add_clause([1])
 for v in range(1,n):
  if phase[v-1]==phase[v]:
   s.add_clause([v,v+1]);s.add_clause([-v,-v-1])
 nc=Counter();tests={}
 for m in range(4,n+1,2):
  for sub in it.combinations(range(n),m):
   for p in noncross(sub):
    if max(map(len,p))>2 or not good(p):continue
    for t in patterns(p,rank,phase):
     nc[m]+=1;tests[t]=p
     c=[(-1)**b*(i+1) for i,b in t]
     s.add_clause(c);s.add_clause([-i for i in c])
 counts=Counter();ww=[]
 while s.solve():
  A=s.get_model()
  b=[int(v>0) for v in A[:n]]
  w=''.join(map(str,b))
  odd=tuple(k for k,x in enumerate(star) if b[x]^b[star[k-1]]^(phase[x]!=phase[star[k-1]]))
  counts[len(odd)]+=1
  ww.append((w,odd))
  s.add_clause([-i for i in A[:n]])
  if len(ww)>5000:break
 print('split',S,'tests',len(tests),nc,counts,ww[:3],flush=True)
 return ww,tests
if __name__=='__main__':
 for i in range(2,7):
  w,T=clauses({0:[i]})
  open('split'+str(i),'w').write(repr(w))
