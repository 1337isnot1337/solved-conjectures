from h2 import good
from linkcnt import *
def table(n=3):
 m=3*n
 big=triples(n+1)
 old=triples(n)
 L=[set(t for t in combinations(range(m),2) if tuple(sorted(t+(i,))) in big) for i in range(m+3)]
 def ext(a,t):return {(*e,t) for e in L[a]}
 for i in [0,m]:
  for j in range(0,m+3):
   G=old|ext(i,m)|ext(j,m+1)
   def allowed(S):return good(m+2,G|{(w,m,m+1)for w in S})
   sm=[w for w in range(m) if allowed([w])]
   A=[(t,sum(tuple(sorted((i,j,x)))in big for x in range(3*t,3*t+3))) for t in range(n)]
   def shift(i,t):return (i%3+(i//3!=t))%3
   sat=[t for t in range(n) if shift(i,t)!=shift(j,t)]
   ops=[[e for e in sm if e//3==t] for t in sat]
   out=[v for v in product(*ops) if allowed(v)]
   print(i,j,'expected', [w for w in range(m) if tuple(sorted((i,j,w)))in big],sm,sat,out,flush=True)
if __name__=='__main__':table()
