from sat1 import *
def restrict(I,s,x,y,odd=True):
 s.add_clause([x(0,1)])
 def E(i):return x(i%11,10),x((i+5)%11,1)
 for i in range(11):
  for k in range(2,11):
   if (k%2)!=odd:s.add_clause([-y(i,k)])
   else:
    a,b=E(i-5*k)
    s.add_clause([-y(i,k),a,-b]);s.add_clause([-y(i,k),-a,b])
def survey(I,s,x,y):
 for k in [3,5]:
  counts=Counter()
  wt=0
  while wt<1600 and s.solve(assumptions=[y(0,k)]):
   A=set(s.get_model());d=[''.join(str(int(x(i,h) in A)) for h in range(1,11)) for i in range(11)]
   w=sum(1 for i in range(11) for h in range(2,11) if y(i,h) in A)
   r=sum(d[i][-1]==d[(i+5)%11][0] for i in range(11))
   counts[w,r]+=1
   if counts[w,r]==1 and wt<200:print(k,w,r,' '.join(x[::2] for x in d),flush=True)
   s.add_clause([(-1 if v in A else 1)*v for v in range(1,111)])
   wt+=1
  print(k,wt,counts,flush=True)
if __name__=='__main__':
 import sys
 I,S,X,Y=run(len(sys.argv)>1)
 restrict(I,S,X,Y)
 survey(I,S,X,Y)
