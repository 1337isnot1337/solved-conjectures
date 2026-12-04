# The trace-field discriminant on the balanced Salem progression

Let $`p\equiv311\bmod420`$ be prime, $`m=p+3`$, $`d=(m-2)/2`$, and write the balanced Salem polynomial as
```math
 G(X)=X^m(X-2)-(1-2X)=(X-1)\Phi_6(X)H(X),\qquad
 H(X)=X^d P(X+X^{-1}).
```
The trace field is $`F=\mathbb Q(\lambda+\lambda^{-1})`$, where $`\lambda>1`$ is the exterior zero of $`H`$. The following exact formula isolates the outstanding arithmetic condition for the geometric comparison (SF12). For a positive integer $`u`$, let $`\mathrm{sf}(u)`$ be the product of the primes occurring to odd exponent. Then, with $`c=(5m-3)/(2m)`$,
```math
  D_F=\mathrm{sf}(U_m),\qquad
  U_m=\frac{|(2m)^d P(c)|}{(m-3)(m-1)}
     =|\mathrm{disc}(P)|\sim \frac{8}{3\sqrt e}\frac{(4m)^d}{m^3}.
                                                                    \tag{BD1}
```
Thus $`D_F^{1/d}\to\infty`$ on a subfamily precisely when $`\log \mathrm{sf}(U_m)/d\to\infty`$ there. The discriminant of the power basis has a diverging $`d`$th root on the whole progression. Below, an explicit subprogression already forces a nontrivial order index. [Balanced field and polynomial HS5](a-half-period-symmetry-of-the-minimizing-salem-form.md#an-infinite-salem-family-with-two-opposite-local-signs). [The discriminant hypothesis of SF12](the-full-signed-principal-period-at-growing-discriminant.md#which-marked-directions-carry-the-minimizing-period). [The other direction of the sharp comparison GW1](the-good-spherical-factors-in-the-principal-inverse-period.md).

## Ramification in the trace field

At two, $`G\bmod2=X^{m+1}-1`$ is squarefree. At three, $`G\bmod3=(X+1)(X^m-1)`$, with $`3\nmid m`$. Removing $`(X-1)\Phi_6`$ removes the sole double root $`-1`$ in characteristic three. The resulting $`H`$ has no repeated roots at either prime, so $`P`$ is squarefree there as well.

At $`\ell\ge5`$, set $`A=X-2`$ and $`B=1-2X`$. They have no common zero modulo $`\ell`$. The derivative identity is
```math
     X A G'-(m A+XA')G
       =mAB+X(A'B-AB')
       =X[(5m-3)-2m(X+X^{-1})].                                   \tag{BD2}
```
If $`\ell\mid m`$ the right side is a nonzero monomial, so $`G`$ is squarefree. Otherwise a multiple root must have trace $`c\bmod\ell`$. Away from $`X=\pm1`$ the trace map is unramified, and each such root of (BD2) is simple. Its multiplicity in $`G`$ is therefore at most two, since a root of multiplicity $`k`$ gives a factor of multiplicity at least $`k-1`$ in (BD2). The point $`-1`$ is absent since $`G(-1)=-6`$. At $`1`$ the right side has order at most two, giving multiplicity at most three in $`G`$. Removing $`X-1`$ leaves multiplicity at most two in $`H`$, or at most one in $`P`$ because $`X+X^{-1}-2=(X-1)^2/X`$. Consequently the only possible multiple factor of $`P\bmod\ell`$ is the rational linear factor of trace $`c`$, with multiplicity two. If $`\ell\mid m-1`$ the critical trace is one, and the factor $`\Phi_6`$ already removed one root from each reciprocal partner. The endpoint analyses cover $`\ell\mid(m-3)(3m-1)`$ as well.

Hensel factorization lifts the simple part to an unramified algebra. The remaining possible constituent has total degree two over $`\mathbb Q_\ell`$ and is either unramified, split, or a tame ramified quadratic field. Hence $`v_\ell(D_F)`$ is zero or one. The index–discriminant formula proves the squarefree identity in (BD1), with
```math
                 \gcd(D_F,6m(m-1)(m-3)(3m-1))=1.                     \tag{BD3}
```
Every nontrivial inertia generator in the normal closure of $`F`$ acts by one transposition. All the finite inertia groups generate the full Galois group after taking their conjugates, since their common normal quotient gives an extension of $`\mathbb Q`$ unramified at every finite prime, which is trivial by Minkowski. The transpositions yield the edges of a connected graph on the $`d`$ labels and generate the full symmetric group. The trace-field normal closure therefore has group $`S_d`$. For the Salem splitting field, complex conjugation flips every reciprocal pair but the real pair. By transitivity its conjugates supply every vector with a single zero and $`d-1`$ ones. Their pairwise sums span the even-weight sign space, and $`d`$ is even, so these odd-weight vectors give the full sign group. The Salem splitting group is $`C_2^d\rtimes S_d`$. The symmetric-group conclusion from the field discriminant is also an instance of [Kondo’s Theorem 1](https://www.jstage.jst.go.jp/article/jmath1948/47/1/47_1_31/_pdf/-char/ja#page=1).

## Evaluating the discriminant

At a pair $`x,x^{-1}`$ of roots of $`H`$ put $`t=x+x^{-1}`$. Substitute $`H=X^dP(X+X^{-1})`$ in (BD2) at both roots and multiply. The resulting equality is
```math
 (P'(t))^2(5-2t)(2-t)^2(t+2)(t-1)^2=(5m-3-2mt)^2 .
```
Also $`2^d P(5/2)=H(2)=1`$, $`P(-2)=H(-1)=1`$, and $`P(2)=H(1)=3-m`$. For primitive sixth root $`z`$, $`m\equiv2\bmod6`$, $`6\mid d`$ give $`G'(z)=(1-m)(z+1)`$ and $`(z-1)\Phi_6'(z)=-(z+1)`$. Hence $`P(1)=m-1`$. Multiplying the squared derivative over all roots and taking the positive square root gives the middle equality in (BD1).

For the asymptotic choose the real $`x>1`$ with $`x+x^{-1}=c`$. Expanding at two gives $`x=2-2/m+O(m^{-2})`$. Thus $`x^{m-d}=2^{d+2}\exp(-1/2+O(1/m))`$ and $`(x-1)\Phi_6(x)=3+O(1/m)`$. In $`P(c)=G(x)/((x-1)\Phi_6(x)x^d)`$ the term from $`1-2x`$ is exponentially small. The leading term is $`-8\,2^d/(3\sqrt e\,m)`$ with relative error $`O(1/m)`$, proving (BD1).

## A recurring index prime

Take $`p=46511`$, $`m=46514`$ and $`\ell=53`$. Modulo $`53^3=148877`$ the parameter $`c`$ is 465. In the quadratic algebra with $`x^2-465x+1=0`$, modular powering gives
```math
    \frac{x^{46514}(x-2)-(1-2x)}
         {(x-1)(x^2-x+1)x^{23256}}
       \equiv 50562=18\cdot53^2 \pmod{53^3}.                          \tag{BD4}
```
The denominator is a unit since the trace reduces to $`41\bmod53`$, away from one and two. The factors $`2m`$, $`m-3`$ and $`m-1`$ are also units at 53. Thus $`v_{53}(U_m)=2`$: the power-basis index contains exactly one factor of 53 and the field is unramified there. For direct reproduction in PARI/GP:
```gp
m=46514; d=(m-2)/2; t=Mod(465,53^3); x0=Mod(x,x^2-t*x+1);
liftall(lift((x0^m*(x0-2)-(1-2*x0))/((x0-1)*(x0^2-x0+1)*x0^d)))
```

The same evaluation holds for every prime $`p\equiv46511`$ modulo $`\mathrm{lcm}(420,2\cdot53^3(53^2-1))`$. This fixes $`c`$ modulo $`53^3`$ and fixes both exponents $`m,d`$ modulo $`53^2(53^2-1)`$. The quadratic algebra is étale at 53 because $`41^2-4\not\equiv0\bmod53`$. Its unit group modulo $`53^3`$ has exponent dividing $`53^2(53^2-1)`$, by reduction to the residue algebra followed by the two principal-unit layers. The residue class is reduced, so Dirichlet's theorem supplies infinitely many such primes in the balanced family.

The obstruction in (BD4) supplies no asymptotic upper bound on the index. Conversely, prescribing ramification at any fixed set of rational primes gives at most the logarithm of their product in $`\log D_F`$, since each exponent is at most one. More generally the contribution of all primes $`\ell\le C d`$ is $`O_C(d)`$ by the elementary Chebyshev estimate. Thus on a subsequence with bounded root discriminant the power-basis index must satisfy $`\log[\mathcal O_F:\mathbb Z[\lambda+\lambda^{-1}]]=(d/2)\log m+O(d)`$ by (BD1). Proving the exact $`3/4`$ ratio by (SF12) on an explicit infinite subfamily still requires growth of the squarefree part in (BD1), or a geometric comparison without the root-discriminant hypothesis.
