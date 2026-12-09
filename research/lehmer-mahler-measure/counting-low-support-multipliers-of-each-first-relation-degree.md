# Counting low-support multipliers of each first relation degree

Let $`p`$ be an odd prime, $`n=\lceil\log_2p\rceil`$ and $`S_n(x)`$ the binary subset sums of $`1,x,\ldots,x^{n-1}`$ in the prime field. Let $`\delta_p(x)`$ be the least $`j\ge1`$ for which a degree-$`j`$ integer polynomial with coefficients of absolute value at most $`3^j`$ vanishes at $`x`$ modulo $`p`$. This tests equalities of two words on the first $`j+1`$ sites with digits from zero through $`3^j`$ and different highest digits. For $`0<\gamma<1`$ define
```math
 N_{\gamma,d}(p)=\#\{x\in\mathbb F_p^\times:
    \mathop{\mathrm{ord}}_p(x)>n,\quad |S_n(x)|\le p^\gamma,\quad \delta_p(x)=d\}.
```
The order test requires only that none of the first $`n`$ positive powers be one.

For a primitive irreducible integer polynomial $`P`$ with positive leading coefficient let $`Y_m(P)`$ count the distinct binary sums in $`m`$ sites at one complex root. Write $`s(P)=\inf_{m\ge1}m^{-1}\ln Y_m(P)`$. Concatenating words gives submultiplicativity, so the infimum is the limit. For every fixed positive integer $`d`$ the ordinary dyadic mean has the exact value
```math
 a_d(\gamma):=\lim_{X\to\infty}
 \frac{\sum_{X\lt p\le2X}N_{\gamma,d}(p)}{\pi(2X)-\pi(X)}
 =\#\{P:\deg P=d,\ P\text{ a monic irreducible nontorsion unit polynomial},
                         \ s(P)\lt\gamma\ln2\}.                         \tag{1}
```
Here a nontorsion unit polynomial has algebraic units as its roots and none is a root of unity. Thus (1) is a finite nonnegative integer. **Lehmer's conjecture holds if and only if for some $`0<\gamma<1`$ these integers are bounded uniformly in $`d`$.** Each degree is averaged on its own. If $`A=\sup_d a_d(\gamma)<\infty`$ then every nontorsion algebraic unit satisfies
```math
                     \ln M(\alpha)\ge
                 \frac{\gamma\ln2}{1+\lfloor A/2\rfloor}.               \tag{2}
```
A proof of the uniform bound remains open.

## Protecting a finite sample of different sums

Fix $`d`$. Factor all the test polynomials at degrees through $`d`$ over the rationals. Their primitive irreducible factors with positive leading coefficient form a fixed finite list. Outside finitely many primes the leading coefficients and contents are units, and distinct factors have disjoint sets of roots by their pairwise resultants. Every $`x`$ with $`\delta_p(x)\le d`$ is a root of one such factor modulo $`p`$. The number of such $`x`$ is bounded in terms of $`d`$.

Fix one factor $`P`$. At each of the at most two widths $`n`$ in $`X<p\le2X`$ take binary representatives for $`V=\min(Y_n(P),\lceil2(2X)^\gamma\rceil)`$ distinct native sums. Each difference $`W`$ of two representatives has nonzero integer resultant with $`P`$, of log absolute value at most $`n\ln M(P)+d\ln n`$ by the product over the roots. Thus only $`O_P(1)`$ dyadic primes can merge that pair at any root. Summed over primes, at most $`O_P(V^2)`$ pairs merge, counting a pair once per prime. At all but $`O_P(n^3V)`$ primes at most $`V/n^3`$ pairs merge. At each root the sample then retains at least $`V(1-n^{-3})`$ distinct field values.

Summing over the list and both widths discards $`O_d(X^\gamma(\ln X)^3)`$ primes. Their contribution to (1) is $`o(1)`$ since there are boundedly many marks per prime. At a remaining root with $`|S_n(x)|\le p^\gamma`$ the cap cannot have been reached, giving
```math
             (1-n^{-3})Y_n(P)\le |S_n(x)|\le Y_n(P).                    \tag{3}
```
The upper inequality holds at every root outside the finite leading-coefficient exclusions, since all native equalities survive reduction.

## The strict threshold and the degree read from the field

A qualifying root in (3) forces $`Y_n(P)<2^n`$ at large widths. A collision at a nonzero native root gives a signed polynomial multiple of $`P`$ with leading and constant coefficients of absolute value one after trimming zero ends. The factor $`T`$ contributes no nonzero field roots. Gauss's lemma makes $`P`$ monic with constant coefficient of absolute value one. All roots of the signed multiple have modulus less than two, by summing the geometric series below its leading term. Consequently the sum of the absolute coefficients of $`P`$ is at most $`\prod_{\alpha:P(\alpha)=0}(1+|\alpha|)<3^{\deg P}`$. Thus $`P`$ itself is a permitted relation at degree $`\deg P`$. All tests of lower degree are coprime to $`P`$ over the rationals. Their nonzero resultants exclude only finitely many primes, so $`\delta_p(x)=\deg P`$ there. Conversely every unit polynomial with $`s(P)<\gamma\ln2`$ has a native collision and hence occurs in the finite test list if its degree is at most $`d`$.

If $`s(P)<\gamma\ln2`$, convergence of $`n^{-1}\ln Y_n(P)`$ and $`n-1<\log_2p`$ imply $`Y_n(P)<p^\gamma`$ for all sufficiently large $`p`$. If $`s(P)>\gamma\ln2`$ then (3) excludes every qualifying root for sufficiently large $`p`$. At equality use $`Y_n(P)\ge2^{n\gamma}`$ from the infimum. A passing prime must satisfy $`p\ge2^n(1-n^{-3})^{1/\gamma}`$. The two resulting intervals in the dyad contain only $`O_\gamma(1+X/(\ln X)^3)`$ integers in total. The fixed bound on roots per prime makes their contribution $`o(1)`$. This proves the strict inequality in (1), including at a discontinuity of its right hand side.

Cyclotomic factors have bounded reduction orders. For every other unit polynomial on the finite list, orders at most $`n`$ occur only at primes dividing one of the nonzero integers $`\mathrm{Res}(P,T^j-1)`$ for $`1\le j\le n`$. The sum of their log absolute values is $`O_P(n^2)`$, so these primes have relative density zero on each dyad. For each remaining qualifying $`P`$, the dyadic mean number of field roots tends to one. Its Galois group acts transitively on its roots, Chebotarev gives the Frobenius frequencies, and the mean number of fixed points in a transitive action is one. Adding the finitely many contributions proves (1).

## Why one degree at a time suffices for Lehmer

For a fixed algebraic unit $`u`$, the power-order lattice in the real and complex embeddings gives $`Y_n(u)\le C_u(n+1)^{\deg u}\exp(n\ln M(u))`$. In each embedding the geometric sum is bounded by $`n\max(1,|u_i|)^n`$. Counting lattice points in these boxes by thickening with a fixed fundamental domain proves the estimate, with complex coordinates counted twice. Thus $`s(u)\le\ln M(u)`$.

Let $`H=\ln M(\alpha)>0`$. Normalize to a unit $`\beta`$ of the same measure whose distinct conjugates have no root-of-unity ratio. Explicitly take $`l`$ divisible by all orders of torsion ratios between conjugates, put $`F=\mathbb Q(\alpha^l)`$, $`e=[\mathbb Q(\alpha):F]`$, and take the relative norm of $`\alpha`$ to $`F`$. Its $`e`$ factors are root-of-unity multiples of $`\alpha`$. Across the embeddings of $`F`$ these products have absolute values $`|\alpha_i|^e`$, one for each fiber. Ratios between products from different fibers are nontorsion, since the corresponding $`\alpha_i`$ have nontorsion ratio. Hence $`\beta`$ and every $`\beta^j`$ for $`j\ge1`$ generate $`F`$, and $`\ln M(\beta^j)=jH`$. [Relative norm argument](how-the-rank-of-the-conjugates-limits-the-low-support-multiplier-count.md#preserving-the-measure-when-the-degree-drops)

For every $`j\ge1`$ with $`jH<\gamma\ln2`$ the two units $`\beta^j`$ and $`-\beta^j`$ contribute two distinct polynomials to the **same degree** $`d=[F:\mathbb Q]`$ in (1). Their conjugacy would give a torsion ratio between two conjugates of $`\beta`$, and powers with different $`j`$ have distinct measures. Therefore $`a_d(\gamma)\ge2(\lceil\gamma\ln2/H\rceil-1)`$ when $`H<\gamma\ln2`$, proving (2). A nonzero nonunit algebraic number has measure at least two from the endpoint coefficients of its primitive minimal polynomial.

In the reverse direction, the native binary entropy lower bound gives $`s(P)\ge c\min(\ln M(P),\ln2)`$ for an absolute $`c>0`$. Binary and sign digits differ by an affine change and Shannon entropy is at most the logarithm of the support size. A positive Lehmer gap therefore makes every integer in (1) zero for a sufficiently small fixed $`\gamma>0`$. This is the direction requiring a uniform comparison of entropy with Mahler measure. [Published entropy bound](https://arxiv.org/abs/1510.04043) · [Direct native atom bound](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

For example $`a_2(\gamma)=2`$ if $`\gamma>\log_2((1+\sqrt5)/2)`$ and is zero otherwise. The only noncyclotomic quadratic units with both conjugates of modulus less than two have minimal polynomial $`T^2\pm T-1`$ by their integral trace and norm. At the golden ratio $`\varphi`$ binary words with no adjacent ones are distinct. At the highest differing site $`i`$ the largest possible contribution from lower sites in such a word is less than $`\varphi^{i-1}/(1-\varphi^{-2})=\varphi^i`$. Their count grows as $`\varphi^n`$, and the lattice upper bound gives $`s=\ln\varphi`$. Complementing odd-position digits preserves the support size under a sign change of the multiplier.

## Averaging over degrees

Fix $`\gamma`$. If $`a_d(\gamma)\ge k`$ for one degree $`d`$ and integer $`k\ge1`$, there is a positive integer $`L`$ such that
```math
                 a_{dm}(\gamma)\ge k\qquad(\gcd(m,L)=1).                 \tag{4}
```
Take $`k`$ distinct polynomials on the right of (1). For a root $`u`$ of each, put $`E=\mathbb Q(u)`$. The group of units of $`E`$ modulo torsion is free abelian of finite rank. Choose a homomorphism from the units to $`\mathbb Z`$ taking $`u`$ to some $`c_u\ne0`$. Let $`L`$ be the product of the absolute values of these integers. For $`m`$ coprime to $`L`$ take $`z^m=u`$ and put $`e=[E(z):E]`$. The norm of the unit $`z`$ is a unit of $`E`$ and its $`m`$th power equals $`u^e`$. Applying the homomorphism yields $`m\mid ec_u`$, hence $`m\mid e`$. Since $`e\le m`$ we have $`e=m`$. Thus each composition $`P(T^m)`$ is irreducible over the rationals of degree $`dm`$.

The powers $`1,z,\ldots,z^{m-1}`$ are independent over $`E`$. Split a width-$`N`$ word at $`z`$ by its exponent modulo $`m`$. Its value identifies all $`m`$ separate binary sums at $`u`$, and every combination occurs. The support size is the product of the corresponding $`Y_{\lfloor N/m\rfloor}(P)`$ and $`Y_{\lceil N/m\rceil}(P)`$ factors. Hence $`s(P(T^m))=s(P)`$. The $`k`$ compositions remain distinct nontorsion unit polynomials, proving (4).

For $`0<r<1`$ form the convergent Abel average
```math
       U_{\gamma,k}(r)=(1-r)\sum_{j\ge1}r^{j-1}
                              \mathbf1_{\{a_j(\gamma)\ge k\}}.          \tag{5}
```
If $`a_d(\gamma)\ge k`$, the degrees $`dm`$ in (4) have natural density $`\varphi(L)/(dL)`$. Summing their geometric series over the $`\varphi(L)`$ permitted residue classes modulo $`dL`$ gives $`\liminf_{r\uparrow1}U_{\gamma,k}(r)\ge\varphi(L)/(dL)>0`$. If every degree has count below $`k`$, the series vanishes. Thus **a zero lower Abel limit for one fixed $`0<\gamma<1`$ and one finite $`k\ge1`$ is equivalent to Lehmer's conjecture.** The same equivalence holds with lower natural density zero for the degrees whose count reaches $`k`$. A uniform upper bound outside a set of degrees of density zero already implies that bound in every degree. Establishing such a bound remains open.
