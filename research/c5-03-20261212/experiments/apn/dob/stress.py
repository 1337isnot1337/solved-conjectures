from random import Random
from collections import Counter
from itertools import product
from functools import reduce
import operator
def run(q,p):
 Q=q**5
 exp=[1]
 for i in range(Q-1):
  L=exp[-1]<<1
  exp.append(L^p if L>=Q else L)
 assert len(set(exp))==Q-1 and exp[-1]==1 and max(exp)<Q and 0 not in exp
 log=[0]*Q
 for i,z in enumerate(exp[:-1]):log[z]=i
 def mul(*args):
  if not all(args):return 0
  return exp[sum(log[x] for x in args)%(Q-1)]
 def power(x,n):return exp[(log[x]*n)%(Q-1)] if x else (0 if n else 1)
 def sq(x):return mul(x,x)
 def root(x):return power(x,Q//2)
 def div(x,y):
  assert y
  return exp[(log[x]-log[y])%(Q-1)] if x else 0
 def norm(x):return power(x,(Q-1)//(q-1))
 def conj(x):return [power(x,q**i) for i in range(5)]
 def tr(x):return reduce(operator.xor,conj(x))
 def elem(x):
  e=[1,0,0,0,0,0]
  for a in conj(x):
   for i in range(5,0,-1):e[i]^=mul(a,e[i-1])
  return e
 def fun(x):return power(x,q**4+q**3+q**2+q-1)
 def tail(e,t):return e[2]^mul(t,e[3])^mul(t,t,e[4])^mul(t,t,t,e[5])
 K=[0]+exp[:Q-1:(Q-1)//(q-1)]
 assert len(K)==q
 rng=Random(11221722+q)
 cases=Counter()
 def check(a,x,y,t):
  z=x^y^a
  if not x or not y or not z or len({x,y,z})<3:return
  b=fun(x)^fun(y)^fun(z)
  assert b!=a
  beta=root(b)
  t3=power(t,3)
  X=mul(x,t,t);T=div(div(y,x)^1,t3);A=root(norm(X));H=div(1^root(norm(1^mul(t3,T))),t3)
  Y=mul(X,T)
  assert z==a^mul(t,Y) and tr(T)==mul(t3,sq(H)^tail(elem(T),t3))
  assert root(fun(x))^root(fun(y))==div(mul(A,T^H),mul(X,1^mul(t3,T)))
  if not a:
   cases['zero']+=1
   B=root(norm(T));w=root(t)
   assert mul(A,T^H,T)==mul(1^mul(t3,T),mul(beta,X,T)^mul(power(w,3),A,B))
  else:
   C=root(norm(z))
   assert mul(A,T^H,z)==mul(X,1^mul(t3,T),mul(beta,z)^C)
   if beta not in K: cases['ordinary']+=1;return
   cases['subfield']+=1
   D=beta^1
   H0=div(mul(D,tr(X)),A); T0=div(mul(D,X^tr(X)),A)
   U=div(T^T0,t); V=div(H^H0,t); J=div(C^1,t)
   assert tr(U)==mul(t,t,sq(H)^tail(elem(T),t3))
   assert mul(A,U^V,z)==mul(X,Y^J^mul(t,t,T,D^mul(t,mul(beta,Y)^J)))
   assert sq(J)==tr(mul(X,U))^tail(elem(Y),t)
 if q==2:
  for a,x,y in product((0,1),range(Q),range(Q)):check(a,x,y,1)
 else:
  for j in range(20000):
   check(int(j%10!=0),rng.randrange(1,Q),rng.randrange(1,Q),rng.choice(K[1:]))
  for d in K:
   if not d:continue
   for x in K:
    for y in K:check(1,x,y,d)
 for _ in range(1000):
  X=rng.randrange(1,Q);A=root(norm(X));D=rng.choice(K[1:]);t=tr(X)
  Y=div(mul(D,X,X^t),A);J=rng.choice(K);U=div(mul(X,Y^J),A);U^=tr(U)
  assert tr(Y)==0 and tr(mul(X,U))==0
  assert elem(Y)[2]==mul(sq(div(D,A)),sq(elem(X)[2])^mul(t,elem(X)[3]))
 print(q,cases,flush=True)
for args in [(2,37),(4,1033),(8,(1<<15)+3)]:run(*args)
