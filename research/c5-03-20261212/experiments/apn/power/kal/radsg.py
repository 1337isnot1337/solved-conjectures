from mom import *
for m in (2,4,6):
 d=data(m);n=d['n'];q=n+1;a=d['a'];lg=d['lg'];G=(-1)**(m//2+1)*(2**(m//2));psi=d['psi'];mul=d['mul'];iv=lambda x:(x!=0)*a[-lg[x]]
 Q=np.arange(q);p=Q[:,None];v=Q[None,:]
 def sg(p,v,w):
  B=w^mul(p,v);A=v^mul(p,p)
  return (B!=0)*psi[mul(A,mul(mul(A,A),iv(mul(B,B))))]
 def sg2(t,w):return (t!=0)*psi[mul(w,iv(mul(t,t)))]
 r=np.arange(q)[:,None,None]
 def ev(T):
  A,B,C,D=T
  if D:
   w=mul(iv(D),A^mul(B,p)^mul(C,v))
   return sg(p,v,w).sum()+sg2(Q,mul(iv(D),B^mul(C,Q))).sum()
  if C:
   V=mul(iv(C),A^mul(B,p))
   return sg(p,V,v).sum()+sg2(mul(iv(C),B),Q).sum()
  if B:
   return sg(mul(iv(B),A),p,v).sum()
  return 0
 def label(T):
  A,B,C,D=T
  f=D!=0
  if D:
   j=iv(D);s=sg(mul(C,j),mul(B,j),mul(A,j))
  elif C:s=sg2(mul(B,iv(C)),mul(A,iv(C)))
  else:s=0
  roots=(D==0)+int(np.sum((A^mul(Q,B^mul(Q,C^mul(Q,D))))==0))
  return s,roots
 import random;random.seed(5);S=set()
 for T in [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,1,0,0),(1,1,1,0)]+[random.sample(range(q),4) for i in range(80)]:
  S.add((tuple(map(int,label(T))),int(ev(T))))
 print(q,S)
