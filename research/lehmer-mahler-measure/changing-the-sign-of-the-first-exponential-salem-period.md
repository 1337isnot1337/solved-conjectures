# Two possible first exponential periods in the opposite-sign Salem family

Put $`F=X^3-X-1`$, $`F^*=1-X^2-X^3`$ and $`G_m^-=X^mF-F^*`$. Let $`H_m^-`$ be its entire noncyclotomic part. For large $`m`$ this is a Salem minimal polynomial of degree $`m+O(1)`$. Use $`R_s=|\mathop{\mathrm{Res}}(H_m^-,X^s-1)|`$ for its toral fixed-point count. Then, for all sufficiently large $`m`$,
```math
 \min\{s\ge1:R_s\ge2^m\}=
 \begin{cases}
 m,& R_m\ge2^m,
 \\ 2m-2,& R_m<2^m .
 \end{cases}                                                          \tag{7}
```
In every fixed arithmetic progression both cases occur infinitely often and the earlier time has relative density one. For infinitely many $`X`$, the progression has order $`\sqrt X`$ later hits in $`[X,2X)`$. For the positive sign the corresponding first time is $`m-1`$ at every sufficiently large index. [Positive sign and the general classification of periods](the-first-exponential-period-for-the-plastic-salem-family.md).

## Excluding every competing slope

Write $`\theta`$ for the real root of $`F`$, so $`1<\theta<53/40<\sqrt2`$, and $`G_r^+=X^r F+F^*`$. Apply the [subgroup and component formulas (3)–(5)](the-first-exponential-period-for-the-plastic-salem-family.md#which-relations-among-the-exponents-can-increase-the-count) to this sign. Suppose that $`R_s\ge2^m`$, $`s<2m-2`$, and $`s\ne m`$ along a sequence $`m\to\infty`$. We can pass to a subsequence where $`s/m\to t\le2`$. The elementary upper bound on the punctured grid excludes $`t=0`$, and the full-torus case gives upper rate at most $`2\log\theta<\log2`$. Thus there are fixed coprime positive $`a,b`$ and fixed $`r`$ with $`a m-b s=r`$ and $`a/b=t`$. The necessary condition is
```math
             M(D_{a,r})\ge2^b,\qquad
             D_{a,r}=(F^*)^a-X^r F^a ,
 \qquad M(D_{a,r})\le 2\theta^a .                                      \tag{8}
```
For $`t<2`$ and $`b\ge4`$, the upper bound is at most $`2\theta^{2b-1}<2^b`$: at $`b=4`$ use $`2(53/40)^7<16`$, then use $`\theta^2<2`$. For $`b=3`$ the elementary bound excludes $`a\le4`$, and for $`b=2`$ it excludes $`a=1`$.

To eliminate $`(a,b)=(3,2),(5,3)`$ put $`U=F/F^*`$ on the unit circle. For these two values of $`a`$, every Fourier coefficient of $`U^a`$ has modulus less than $`43/100`$. The finite rational certificate is below. By Jensen's inequality for the logarithm and Parseval's identity in degree zero,
```math
 M(D_{a,r})\le\theta^a
       \left(\int |1-z^r U(z)^a|^2\,dz\right)^{1/2}
       \le \theta^a\sqrt{2(1+43/100)}.
```
Here $`dz`$ denotes Haar probability. The right side is strictly less than four for $`a=3`$ and strictly less than eight for $`a=5`$, using $`\theta<53/40`$. These estimates cover every offset $`r`$.

For $`t=1`$ the minimal relation has $`a=b=1`$; here $`r\ne0`$ since $`s\ne m`$. If $`r>0`$, the polynomial $`G_r^-`$ has at most one exterior root by perturbation and Rouché on the unit circle, so any such root is real. At $`x\ge2`$ we have $`F(x)>0>F^*(x)`$. At $`x=-u`$, $`u\ge2`$, one has $`|F(-u)|=u^3-u+1>u^3-u^2+1=F^*(-u)>0`$. Neither range can contain a zero, hence $`M(G_r^-)<2`$. For $`r=-j<0`$ the polynomial up to a monomial and sign is $`X^jF^*-F`$, with at most two exterior roots. For $`j=1,2`$ it factors up to sign as $`(X-1)(X+1)^3`$ and $`(X-1)(X^2+X+1)^2`$. For $`j\ge3`$ the [strict modulus estimate on the circle](the-first-exponential-period-for-the-plastic-salem-family.md#a-single-congruence-for-the-plastic-seed) applies unchanged when the sign flips, putting all roots strictly inside that radius. Again the measure is less than two.

Finally $`t=2`$ gives $`a=2,b=1`$ and $`r=2m-s\ge3`$. Write $`P_r=X^r F^2-(F^*)^2`$. Perturbation on the unit circle gives at most two exterior roots, and $`P_r(\theta)<0<P_r(2)`$ supplies a real one. Any remaining exterior root must therefore also be real. There are no roots less than minus one: at $`x=-u`$, $`u>1`$, $`|F(-u)|>F^*(-u)>0`$. For $`3\le r\le12`$, exact Sturm counts give exactly one distinct root above one after division by all powers of $`X-1`$, and it is simple (the opposite endpoint signs and the bound of two exterior roots suffice). For $`r\ge13`$, $`P_{13}`$ has no root above $`113/80`$ by the same test and is positive on that ray. Increasing $`r`$ preserves positivity there. Thus each of at most two exterior roots has modulus at most $`113/80<\sqrt2`$. In all cases (8) fails. At $`s=2m-2`$ the two component factors of $`D_{2,2}`$ are $`G_1^+,G_1^-`$ up to sign. The first has measure greater than two and the second is cyclotomic. Formula (5) gives $`\log R_{2m-2}/m\to\log M(D_{2,2})>\log2`$. This completes (7).

## Rational certificate for all Fourier coefficients

On the unit circle $`16|F^*|^2-1>0`$. Indeed in $`v=z+\bar z\in[-2,2]`$ we have $`|F^*|^2=-v^3-v^2+4v+5`$; the strict inequality follows by a Sturm test. For each $`a=3,5`$ form the unique polynomial $`V_0`$ of degree below $`501`$ representing $`X^{250}(F/F^*)^a`$ in $`\mathbb Q[X]/(X^{501}-1)`$. Let $`V=X^{-250}V_0`$. The maximum coefficient modulus of $`V`$ is below $`42/100`$, and the sum of squared coefficients of $`E=X^{250}F^a-(F^*)^aV_0`$ is below $`4^{-2a}/10000`$. By Parseval and the lower bound on $`|F^*|`$, the $`L^2`$ norm of $`U^a-V`$ is less than $`1/100`$. This bounds every Fourier coefficient of the error, proving the estimate used above. The following exact PARI/GP calculation also checks the positive real root counts used for $`P_r`$.
```gp
f=x^3-x-1; g=polrecip(f);
if(polsturm(16*(-x^3-x^2+4*x+5)-1,[-2,2])!=0,error("circle bound"));
{forstep(a=3,5,2,
  V=lift(Mod(x^250*f^a,x^501-1)/Mod(g^a,x^501-1));
  E=x^250*f^a-g^a*V;
  if(vecmax(abs(Vec(V)))>=42/100,error("coefficient bound"));
  if(10000*4^(2*a)*norml2(Vec(E))>=1,error("residual bound")));}
{for(r=3,12,
  P=x^r*f^2-g^2;
  while(subst(P,x,1)==0,P=P/(x-1));
  if(polsturm(P,[1,+oo])!=1,error("positive roots")));}
if(polsturm(x^13*f^2-g^2,[113/80,+oo])!=0,error("large roots"));
print("All exact bounds passed.");
```

## How often the later period is needed

For large $`m`$ write $`K_m=G_m^-/(X-1)=C'_m H_m^-`$, where $`C'_m`$ collects the remaining cyclotomic factors. As shown in the positive-sign note for both signs, the possible $`C'_m`$ form a finite set. The derivative of $`G_m^-`$ at one is $`7-m`$. At every other $`m`$th root of unity $`z`$ we have
```math
 K_m(z)=\frac{F(z)-F^*(z)}{z-1}=2z^2+3z+2.
```
The two roots of this quadratic are $`\eta=(-3+i\sqrt7)/4`$ and its conjugate. Both lie on the unit circle and neither is torsion, since their trace $`-3/2`$ would otherwise be a rational algebraic integer. Thus $`C'_m`$ has no zero on the grid. Its absolute cyclic resultant $`c_m=R_m(C'_m)`$ lies in a fixed finite set of positive integers, since each individual cyclotomic root has only finitely many powers. Put $`C=\max c_m`$ over all sufficiently large $`m`$. Multiplying the quadratic on the grid and substituting the value at one gives the exact formula
```math
 \frac{R_m(H_m^-)}{2^m}=\frac{(m-7)|1-\eta^m|^2}{7c_m}.               \tag{9}
```

In this family $`c_m`$ is explicit and depends only on $`m\bmod120`$. The following triples list the order of a nontrivial torsion zero, the required residue of $`m`$ modulo that order, and the factor it contributes to $`c_m`$.
```math
  (2,1,2),\ (3,1,3),\ (5,2,5),\ (8,3,2),
  \ (12,4,9),\ (18,5,1),\ (30,6,25).
```
Multiply the third entries in all matching triples. The order $`18`$ contributes one and the other orders divide $`120`$. To check completeness, any possible order $`q`$ satisfies $`\varphi(q)\le2\sqrt{3q}+3`$ by the degree-three gcd bound, whose proof works for either sign. The lower bound $`\varphi(q)>\tfrac12 q^{2/3}`$ excludes $`q\ge8^6`$. The exact calculation below tests the 64 surviving orders. [Degree-three gcd bound and elementary totient estimate](short-period-groups-of-salem-automorphisms.md#a-bound-in-each-characteristic-and-irreducibility).

For an integer test at any sufficiently large $`m`$, put $`v_0=2`$, $`v_1=-3`$ and $`v_{j+2}=-3v_{j+1}-4v_j`$. Then $`v_m=(2\eta)^m+(2\bar\eta)^m`$. The earlier time is attained exactly when
```math
             (m-7)(2^{m+1}-v_m)\ \ge\ 7c_m\,2^m .                      \tag{10}
```
For example exact resultants give first hits $`20,86,206`$ at $`m=20,44,104`$, respectively.

```gp
f=x^3-x-1; g=polrecip(f); res=List(); cnt=0;
{for(q=1,8^6-1,
  h=eulerphi(q)-3; if(h>0 && h^2>12*q,next);
  cnt++; P=polcyclo(q); z=Mod(x,P); u=subst(f,x,z); v=subst(g,x,z);
  for(j=0,q-1,if(z^j*u==v,listput(res,[q,j,abs(polresultant(P,x^j-1))]))));}
print([cnt,Vec(res)]);
```

In every fixed arithmetic progression, the indices whose first hit is at $`m`$ have relative density one. Indeed, with $`\alpha=\arg(\eta)/(2\pi)`$ irrational, the points $`m\alpha`$ in that progression are equidistributed modulo one. A delayed hit requires $`|1-\eta^m|<\sqrt{7C/(m-7)}`$ by (9). Eventually this arc lies inside any prescribed neighborhood of zero in angle coordinates, proving the density assertion.

There are also infinitely many delayed hits in **each** such progression, with a count on the square-root scale in certain intervals. Fix the residue $`u`$ and positive stride $`L`$. Write $`\|v\|`$ for distance to the nearest integer and take any sufficiently large denominator $`q`$ of a continued-fraction convergent $`p/q`$ to $`L\alpha`$. The $`q`$ integers $`m\equiv u\bmod L`$ in $`[Lq,2Lq)`$ have the form $`m=m_0+Lj`$, $`0\le j<q`$. Their angles differ by at most $`1/q`$ from the translated equally spaced grid $`m_0\alpha+jp/q`$. For $`m`$ in this block, (9) and $`1\le c_m\le C`$ give constants $`0<c_L<C_L`$ for which
```math
 \{\|m\alpha\|\lt c_L/\sqrt q\}
 \ \subseteq\ \{R_m(H_m^-)<2^m\}
 \ \subseteq\ \{\|m\alpha\|\lt C_L/\sqrt q\}.
```
Here one may use $`4\|v\|\le|1-e^{2\pi i v}|\le2\pi\|v\|`$. Each bounding interval contains a number of grid points proportional to $`\sqrt q`$, even after shrinking or enlarging its radius by $`1/q`$. Consequently the number of indices in this block with first hit $`2m-2`$ is bounded above and below by positive constants times $`\sqrt q`$. This gives arbitrarily large blocks in every residue class with that many delayed hits.

There is also an absolute $`\delta>0`$ such that in each fixed progression the number of delayed first hits up to **every** sufficiently large $`X`$ is between $`c_L X^\delta`$ and $`C_L'X^{1-\delta}`$. Indeed, for the fixed algebraic $`\eta`$, the same linear-forms estimate used in the component formula gives $`\|k\alpha\|\ge c k^{-B}`$ for some $`B\ge1`$ and all positive $`k`$. Two distinct misses in $`[Y,2Y)`$ have angular difference at most a constant times $`Y^{-1/2}`$ by (9). Their indices are therefore separated by at least a constant times $`Y^{1/(2B)}`$. Sum the resulting upper count on successive halved intervals. For the lower bound choose the largest convergent denominator $`q`$ of $`L\alpha`$ with $`2Lq\le X`$. Its next denominator $`q'`$ satisfies $`q'>X/(2L)`$ and $`q'<1/\|qL\alpha\|\le c^{-1}(qL)^B`$. Thus $`q`$ is at least a constant times $`X^{1/B}`$ and the preceding block count gives the lower bound with $`\delta=1/(2B)`$. This estimates the count at all cutoffs while the sharper square-root bounds apply at convergent-denominator blocks. [Fixed algebraic rotation estimate](https://ueaeprints.uea.ac.uk/id/eprint/18601/1/sintdynsys.pdf#page=12).

The Salem numbers on both branches tend to the same plastic number $`\theta>1`$. Equations (7)–(10) distinguish the two possible first periods at this fixed limiting measure. A degree-uniform bound across arbitrary Salem numbers is still needed for the gap conjecture.
