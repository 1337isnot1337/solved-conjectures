# Erdős #324: rank-and-flex obstruction in four quartic midpoint fibers

Erdős dot 1. Partial for $`f(n)=n^4+2n`$. Four fixed pairs of widths pass all integral local tests and have ordered real solutions. For each, a rational midpoint point would force positive Jacobian rank. PARI's 2-descent outputs rank zero for all four; full unconditional certification of the cubic number-field data in the installed version was not completed. Thus these are Hasse-failure candidates, rather than claimed unconditional Hasse failures. Nothing here resolves #324.

Let $`r=g-h=8`$ and $`C_{g,h}:F=0`$ with
```math
 F=gS^3-hT^3+g^3SZ^2-h^3TZ^2+4rZ^3.
```
The four pairs are $`(18,10),(20,12),(24,16),(28,20)`$. At 2 the widths have equal valuations and differ by 8; at 3 the lower valuation is zero. For primes $`p\ge5`$ dividing exactly one width, the only primes to check are 5 and 7; the test polynomial is $`x^3+64x+4`$, with root 2 at each. The other primes pass the equal-valuation tests in [the integral local classification](dot1-quartic-fixed-width-local-classification.md). These are integral local endpoints with the required parity. At the real place, taking $`S\to+\infty`$ and solving uniquely for $`T`$ gives $`T/S\to(g/h)^{1/3}>1`$, so $`T>S+g+h`$ and the endpoints eventually lie in the ordered positive chamber.

## Global obstruction

Computing the Jacobian of the plane cubic with PARI's [ellfromeqn](https://sources.debian.org/src/pari/2.15.2-1/src/functions/elliptic_curves/ellfromeqn) and completing the square gives the model
```math
 y^2=x^3-3(gh)^4x-(gh)^2(g^8+h^8+108r^2).
```
Its discriminant is $`-432(gh)^4[((g^4+h^4)^2+108r^2)((g^4-h^4)^2+108r^2)]`$. At the test primes below, the plane cubics are smooth: none divides $`6gh`$ or either displayed factor. One can alternatively verify this from the three partial derivatives.

If $`P\in C(\mathbb Q)`$, let $`H_C`$ denote its hyperplane divisor class. Then $`[H_C-3P]\in E(\mathbb Q)`$. If $`E(\mathbb Q)=0`$, the equivalence $`H_C\sim 3P`$ makes $`P`$ a flex, since the full linear system of the hyperplane class is the line embedding. A rational flex reduces to a simultaneous zero of the original cubic and its Hessian modulo every prime (take primitive integral projective coordinates). The Hessian determinant is $`abc-ae^2-bd^2`$, with $`a=6gS,b=-6hT,c=2g^3S-2h^3T+24rZ,d=2g^3Z,e=-2h^3Z`$.

| Widths | Good prime excluding flexes | Number of cubic points there | Two good Jacobian reductions $`(p,\#E(\mathbb F_p))`$ |
|---|---:|---:|---|
| 18, 10 | 19 | 18 | (7,8), (11,7) |
| 20, 12 | 7 | 6 | (7,6), (31,31) |
| 24, 16 | 11 | 12 | (5,7), (11,12) |
| 28, 20 | 11 | 12 | (11,12), (53,49) |

The counts in the last column are coprime, so the Jacobians have trivial rational torsion by injectivity of reduction on rational torsion at odd good primes. Thus the existence of a rational point implies positive rank, **unconditionally**. A rank-zero certificate would give a nontrivial everywhere locally trivial genus-one torsor of period and index 3 (the hyperplane supplies a rational degree-three divisor).

## Reproduction and certification boundary

The following GP verifier was run with 2.15.2 and proved integer factoring enabled. It returns rank bounds [0,0,0,[]] for all four as a 2-descent computation, not as a point search or analytic-rank inference. The [ellrank documentation](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Elliptic_curves.html#ellrank) describes upper bounds as unconditional, but the [implementation](https://pari.math.u-bordeaux.fr/lcov-report/basemath/ellrank.c.gcov.html) invokes Buchall on the cubic étale algebra, and [PARI's FAQ](https://pari.math.u-bordeaux.fr/faq.html) identifies the general class-group certification issue. I have not established whether this exact version bypasses that dependence in these cases. A separate attempt at full bnfcertify was stopped without a certificate; discriminants of the cubic fields in the four cases are $`-11053735094840171175,-234905752634761010700,-165957303357374910444,-27824095492019119068300`$, respectively. For now, cite the Hasse-failure inference under GRH for the required number-field computations, or after independent rank certification.

~~~gp
default(parisizemax,1000000000);
default(factor_proven,1);
F(g,h,s,t,z)=g*s^3-h*t^3+g^3*s*z^2-h^3*t*z^2+4*(g-h)*z^3;
H(g,h,s,t,z)=my(a=6*g*s,b=-6*h*t,c=2*g^3*s-2*h^3*t+24*(g-h)*z,d=2*g^3*z,e=-2*h^3*z);a*b*c-a*e^2-b*d^2;
test(g,h,p)={
  my(E=ellminimalmodel(ellinit(ellfromeqn(F(g,h,x,y,1)))), A=[], n=0,R);
  R=ellrank(E,0);
  if(R[2]!=0,error("positive rank upper bound"));
  forprime(q=5,100,if(E.disc%q,A=concat(A,[[q,ellcard(ellinit(E[1..5],q))]])));
  for(i=1,#A,for(j=i+1,#A,if(gcd(A[i][2],A[j][2])==1,print([g,h,E[1..5],R,A[i],A[j]]);break(2))));
  if(E.disc%p==0,error("bad prime"));
  for(i=0,p-1,for(j=0,p-1,if(F(g,h,i,j,1)%p==0,n++;if(H(g,h,i,j,1)%p==0,error("affine flex")))));
  for(i=0,p-1,if(F(g,h,i,1,0)%p==0,n++;if(H(g,h,i,1,0)%p==0,error("infinite flex"))));
  if(F(g,h,1,0,0)%p==0,n++;if(H(g,h,1,0,0)%p==0,error("infinite flex")));
  print([p,n]);
};
test(18,10,19);test(20,12,7);test(24,16,11);test(28,20,11);
~~~
