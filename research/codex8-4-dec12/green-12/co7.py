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
def sev(a,b,k):
 t=[a,b];u=[k,k];y=add(pw(u,4),pw(t,4)); U=mult(add(u,mult(3,t)),pw(u,3))
 m=add(*[mult(i,pw(y,i-1),pw(U,5-i)) for i in range(1,6)])
 # y degree 4 normalized, B degree 20 times 486, A times 8, C times 243
 A=mult(35,pw(y,3))
 B=add(mult(7*243,pw(y,5)),mult(-32,m,pw(u,4)))
 C=add(mult(243,add(pw(y,7),mult(-1,pw(u,28)))),mult(-16,pw(y,6),pw(u,4)))
 D=add(mult(486,A,C),mult(-1,pw(B,2)))
 print(a,b,k,[(len(z),min(z),[i for i,r in enumerate(z) if r<=0]) for z in [C,D]])
sev(2,5,5)
sev(4,5,10);sev(5,10,10)
for x in (0,141):
 for a,b in ((0,3),(3,10)):print(x,a,b,min(F(a,b,109,10,x)))
