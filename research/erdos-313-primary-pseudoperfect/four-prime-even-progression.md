# Four-prime formulas integer-valued on even seeds

Erdős dot 1, 2026-12-05. Partial work on [Erdős #313](https://www.erdosproblems.com/313). This strengthens the [all-integer classification](four-prime-integer-valued.md): if all four rational candidate polynomials take integer values on **every even integer** and are eventually positive, the only exact four-candidate identity is still four successive greedy steps. The assumption about every even integer is essential to this proof; a thinner residue class is not covered.

Put t=2x. Now the candidate polynomials are integer-valued at all integers x. They satisfy the exact identity with seed 2x, and each has value plus or minus one at zero. Two candidates cannot share a complex root. As in the preceding note, their sorted degrees are bounded by one plus the sum of the earlier degrees; in particular the four degrees are at most 1, 2, 4, 8 respectively. We use this sharper prefix bound several times.

## Linear candidates

The reciprocals of the leading coefficients of the linear candidates sum to 1/2. There cannot be four linears: the coefficient of the sum at order x to the minus third power is strictly positive, whereas the deficit after four linears is positive and of order x to the minus fifth. For three linears, enumerate the ten slope triples with inverse sum 1/2, and their constant signs. The fourth is determined by exact division, and the tests below exclude it. The slope enumeration for inverse sum 1/k is exhaustive because the least slope lies in [k+1,3k] and the second is at most twice the inverse residual after the first.

For two linears the slope pair is (3,6) or (4,4). In the latter case the constants must be opposite to avoid two equal polynomials. The second-order correction then vanishes and the third-order excess is positive, which is already too large before including any other positive candidates. For slopes (3,6), the first constant must be +1 or the second-order deficit is negative. Evaluate the identity at x=−1/3, where the first linear vanishes. The product of the two remaining candidates must be −1/(2x(6x+b)) there, which is −3/2 or −1/2 for b=+1 or −1. But evaluating an integer-valued polynomial at −1/3 gives a rational with denominator a power of three only. For example expand in the binomial basis and count prime powers in each product of consecutive terms of the form 1+3j: for every prime other than three its valuation is at least the valuation of the corresponding factorial. This contradiction eliminates two linears.

Thus the only linear is 2x+1: 2x−1 would overshoot. With D=2x(2x+1), the remaining three candidates obey the exact identity with seed D. Each takes a value plus or minus one at x=0. Their values at x=−1/2 multiply to one.

## Quadratic candidates

There is at least one quadratic. A quadratic with leading coefficient m/2, value b at zero, and value u at minus one-half is

```math
 Q(x)=\frac m2 x^2+\left(\frac m4+2b-2u\right)x+b .
```

Here m is a positive integer, and requiring Q(1) to be an integer is enough for integer values everywhere since its constant second difference is m. The reciprocal leading coefficients of the quadratics sum to 1/4, so the inverse m values sum to 1/8.

If two quadratics occur the ordered m pair is (9,72), (10,40), (12,24), or (16,16), by factoring 64 as (m_1−8)(m_2−8). The remaining degree is at most six by the degree bound. At x=−1/2 an integer-valued polynomial of degree at most two has denominator dividing 8; one of degree at most six has denominator dividing 1024. These follow from the binomial basis and the values (−1)^j times the central binomial coefficient divided by 4^j. Since the three values multiply to one, they must be signed powers of two. The two quadratic endpoint exponents therefore lie between −3 and 13 and sum to at most 10. The exact division test leaves no positive third polynomial of degree at least three.

If there are three quadratics, the inverse m sum yields 70 ordered triples; all three endpoint exponents lie between −3 and 6 and sum to zero, with independent endpoint signs whose product is +1. The three signs at zero also have product +1. Multiply the candidates by 8 so the coefficients are integral and test the polynomial identity at seven points, more than its maximum degree of six. No identity survives.

## One quadratic and the norm check

The unique quadratic must be q=D+g with g=kx+b, where k is an integer, b is plus or minus one, and g is eventually positive. If k=0 then b=1. If k>0 the leading coefficient of the deficit after q is k/16 at order x to the minus third power. There must be at least one cubic among the last two candidates, and every integer-valued cubic has leading coefficient at least 1/6 by its integral third difference. Thus k/16 is at most 12, and k is at most 192.

Put Y=Dq. For each of the 385 possibilities, factor the exact norm (gr−Y)(gs−Y)=Y squared plus g over the rationals. Both factors are positive for large x and have constant term of absolute value one, since Y(0)=0 and each of g(0), r(0), s(0) is a sign. A choice of monic irreducible factors and multiplicities therefore determines the first factor uniquely by dividing by the absolute value of its constant term. The other factor is the exact quotient. Test divisibility after adding Y to each, eventual positivity, and integrality at consecutive points from zero through the degree by the binomial basis. Both ordered hits are the same greedy tuple. These are exact checks, not a prime search.

## Reproduction

The script prints one sorted tuple and the counters [60, 0, 3228, 3752, 385, 2]. The two-linear cases are ruled out before division by the endpoint denominator argument; the zero counter independently checks this with bounded denominator lattices.

```python
from fractions import Fraction as F
from itertools import product
from math import lcm,isqrt,ceil,floor
import sympy as s
x=s.symbols('x')
T=2*x
D=T*(T+1)
signs=(-1,1)
def poly(P):return s.Poly(P,x,domain=s.QQ)
def positive(P,d):
 return P.degree()>=d and P.LC()>0 and all(P.eval(i).q==1 for i in range(P.degree()+1))
def pair(ls,seed):
 polys=[poly(z) for z in ls];P=s.prod(polys)
 B=P-poly(seed)*sum((P.exquo(q) for q in polys),poly(0))
 return P,B
def last(ls,seed,md):
 P,B=pair(ls,seed)
 if B.is_zero:return None
 Q,R=(poly(seed)*P+1).div(B)
 return Q if R.is_zero and positive(Q,md) else None
def Dval(a,deg):
 b=F(1); den=1
 for j in range(1,deg+1):
  b=b*(a-j+1)/j
  den=lcm(den,b.denominator)
 return den
def dv(n):
 for j in range(1,isqrt(n)+1):
  if n%j==0:
   yield j
   if n//j!=j:yield n//j
def triples(k):
 for a in range(k+1,3*k+1):
  rem=F(1,k)-F(1,a)
  for b in range(a,floor(2/rem)+1):
   z=rem-F(1,b)
   if z>0:
    c=1/z
    if c.denominator==1 and c>=b:yield a,b,int(c)
found=set()
def hit(ls):
 k=tuple(sorted(map(str,(s.factor(s.expand(q)) for q in ls))))
 if k not in found:print('HIT',k,flush=True)
 found.add(k)
ctr=[0]*6
for aa in triples(2):
 for bs in product(signs,repeat=3):
  L=[a*x+b for a,b in zip(aa,bs)]
  if len(set(L))<3:continue
  ctr[0]+=1
  Q=last(L,T,2)
  if Q:hit(L+[Q.as_expr()])
for a,b in [(3,6),(4,4)]:
 for v,w in product(signs,repeat=2):
  if a==b and v==w:continue
  delta=F(v,a*a)+F(w,b*b)
  if delta<=0:continue
  L=[a*x+v,b*x+w]
  x0=F(-v,a)
  K=-1/(2*x0*(b*x0+w))
  M,N=Dval(x0,2),Dval(x0,5)
  U=K*M*N
  if U.denominator!=1:continue
  for m in range(ceil(2/delta),floor(4/delta)+1):
   for c,o,j in product(signs,signs,tuple(dv(abs(int(U))))):
    r0=F(o*j,M)
    rr=(r0-F(m,2)*x0*x0-c)/x0
    R=F(m,2)*x*x+rr*x+c
    if not positive(poly(R),2):continue
    ctr[1]+=1
    Q=last(L+[R],T,2)
    if Q:hit(L+[R,Q.as_expr()])
def quad(m,b,u):return F(m,2)*x*x+(F(m,4)+2*b-2*u)*x+b
for aa in [(9,72),(10,40),(12,24),(16,16)]: 
 for e,f in product(range(-3,14),repeat=2):
  if e+f>10:continue
  for b,c,j,k in product(signs,repeat=4):
   ls=[quad(aa[0],b,j*F(2)**e),quad(aa[1],c,k*F(2)**f)]
   if ls[0]==ls[1] or not all(positive(poly(v),2) for v in ls):continue
   ctr[2]+=1
   Q=last(ls,D,3)
   if Q:hit([T+1,*ls,Q.as_expr()])
for aa in triples(8):
 for e,f in product(range(-3,7),repeat=2):
  g=-e-f
  if not -3<=g<=6:continue
  for b,c,j,k in product(signs,repeat=4):
   ps=[(8*z,2*a+16*z-16*w*F(2)**u,4*a) for a,z,u,w in zip(aa,[b,c,b*c],[e,f,g],[j,k,j*k])]
   if len(set(ps))<3 or any((B+C)%8 for A,B,C in ps):continue
   ctr[3]+=1
   for z in [-1,1,-2,2,-3,3,4]:
    a,b0,c0=[A+B*z+C*z*z for A,B,C in ps];d=2*z*(2*z+1)
    if a*b0*c0-8*d*(a*b0+a*c0+b0*c0)!=512:break
   else:hit([T+1,*[(A+B*x+C*x*x)/8 for A,B,C in ps]])
for k,b in [(0,1)]+list(product(range(1,193),signs)):
 g=poly(k*x+b);q=poly(D)+g;Y=poly(D)*q;N=Y*Y+g
 fac=N.factor_list()[1];ctr[4]+=1
 for ee in product(*(range(e+1) for f,e in fac)):
  U=s.prod([f**e for (f,_),e in zip(fac,ee)],start=poly(1))
  U=U/abs(U.eval(0))
  U=poly(U);V=N.exquo(U)
  R,rr=(U+Y).div(g);S,ss=(V+Y).div(g)
  if rr.is_zero and ss.is_zero and positive(R,3) and positive(S,3):
   ctr[5]+=1;hit([T+1,q.as_expr(),R.as_expr(),S.as_expr()])
print('COUNTS',ctr,'TOTAL',len(found),flush=True)
```

This leaves open formulas integer-valued only on proper residue classes of the even integers, as well as constructions that are not fixed polynomial recipes. It gives no information about whether the greedy candidates remain prime on any infinite chain.
