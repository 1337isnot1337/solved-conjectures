from math import comb
def add(*P):return [sum(p[i] if i<len(p) else 0 for p in P) for i in range(max(map(len,P)))]
def mult(a,b=1,*p):
 if isinstance(a,int):a=[a]
 if isinstance(b,int):b=[b]
 if isinstance(a,tuple):a=list(a)
 v=[0]*(len(a)+len(b)-1)
 for i,c in enumerate(a):
  for j,d in enumerate(b):v[i+j]+=c*d
 if p:return mult(v,*p)
 return v
def pw(a,n):
 b=[1]
 for _ in range(n):b=mult(b,a)
 return b
def F(a,b,j,k,x,P=5000):
 s=[a,b];u=[k,k];v=add(mult(j-3*20,u),mult(-20,s))
 return add(mult(20**4*(5*P+10*x),pw(v,4),pw(u,6)),mult(-20**4*j**4*P,s,pw(add(u,mult(-1,s)),5),pw(u,4)),mult(-2*j**4,pw(s,2),add(mult(x,pw(u,4)),mult(-P,pw(s,4))),pw(v,4)))
for j in (109,110):
 for x in (0,141):
  print('m',j,'x',x)
  for a,b in ((0,300),(300,1000),(300,400),(400,1000),(0,301),(301,1000),(300,310),(310,1000),(0,200),(200,300)):
   z=F(a,b,j,1000,x)
   print(a,b, [i for i,n in enumerate(z) if n<=0],min(z)/1000**10)
