# Which cyclotomic traces can lie in a Salem permutohedron?

Let $`\lambda=\eta^a>1`$ be a bounded Salem number of degree $`2n`$, with $`\eta`$ primitive on its relative norm-one line. Put $`F=\mathbb Q(\lambda+\lambda^{-1})`$, $`x_l=\eta^l+\eta^{-l}`$, $`s_l=\mathrm{Tr}_F x_l`$ and $`L=\log(3n)`$. Write $`P_k`$ for the permutation hull of the embedding vector of $`x_{ak}`$. All asymptotic assertions are uniform at a fixed ceiling for $`\lambda`$.

For all sufficiently large $`n`$, any native hull with trace zero contains **exactly** the scalar zero and the primitive powers $`x_l`$ with $`1\le l\le ak`$, $`s_l=0`$, whose sorted coordinates pass the majorization test. Across **all** positive powers, only $`L^{o(1)}`$ indices can contain a nonzero cyclotomic trace. All such indices satisfy $`k\log\lambda=\log n+O(\log L)`$. Here a cyclotomic trace is $`\zeta+\zeta^{-1}`$ for a root of unity. These results constrain one specific way of obtaining an integral point. Arbitrary nontorsion outputs outside the early power range are not classified here.

## The endpoint test

Let $`\mu`$ be arcsine measure on $`[-2,2]`$, the image of uniform angle under $`v=2\cos\theta`$. Any native cyclotomic trace of order $`q`$ has field inside the real abelian subfield $`B=F\cap\mathbb Q^{\rm ab}`$. Write $`m=[B:\mathbb Q]`$. The subfield and automorphism estimates give $`m\ll L^{26}`$ for bounded Salem numbers in growing degree. Thus $`\varphi(q)\le2m`$ and $`q\ll m^2`$, the latter by $`\varphi(q)^2\ge q/2`$ prime power by prime power. A cyclotomic trace in $`P_k`$ forces $`|s_{ak}|\le2n`$, hence $`\lambda^k\le4n`$. In this entire range the compact sites have interval discrepancy $`O(L/\sqrt n)`$ against arcsine measure, with native normalization $`1/n`$. Replacing the expanding coordinate by two therefore gives an empirical measure at Wasserstein distance $`O(L/\sqrt n)`$ from $`\mu`$, by integrating distribution functions over $`[-2,2]`$. Also $`s_{ak}=\lambda^k-\lambda^{-k}+O(\sqrt{nL})`$. [Discrepancy, trace and subfield estimates](one-salem-trace-power-forces-a-large-output-degree-or-denominator.md).

Let $`\nu_q`$ be the uniform distribution of the conjugates of the cyclotomic trace. For even $`q>4`$ put $`\theta=2\pi/q`$. The atom at $`2\cos\theta`$ has mass $`2/\varphi(q)\ge 2\theta/\pi`$. Use the convex hinge $`(v-2\cos(2\theta))_+`$. Its $`\nu_q`$ mean exceeds its arcsine mean by at least
```math
 \frac{4\theta}{\pi}(\cos\theta-\cos(2\theta))
 -\frac{2\sin(2\theta)-4\theta\cos(2\theta)}{\pi}
 =\frac4\pi\cos\theta\,(\theta-\sin\theta)\gg q^{-3}.
```
The arcsine integral uses the angle interval $`[0,2\theta]`$. For odd $`q\ge3`$, take $`\theta=\pi/q`$ and the reflected hinge at the lower end. The residue $`(q-1)/2`$ gives the atom $`-2\cos\theta`$ with the same required mass. If $`4\mid q`$ and $`q>4`$, residue $`q/2-1`$ gives a lower atom as well with $`\theta=2\pi/q`$. In all cases $`\theta\le\pi/3`$.

For a native zero trace the estimate for $`s_{ak}`$ gives $`\lambda^k\ll\sqrt{nL}`$. Both upper and lower native hinge means differ from their arcsine means by $`O(L/\sqrt n)`$, including the expanding-site contribution. Since $`q\ll L^{52}`$, the displayed positive discrepancy contradicts convex domination. Orders one and two have nonzero trace and order four gives zero. This excludes every nonzero torsion output when $`s_{ak}=0`$.

For an arbitrary integral $`y\in P_k`$ with $`s_{ak}=0`$, take $`\beta+\beta^{-1}=y`$. The convex positive-part bound gives $`2h(\beta)\le\sqrt{(\lambda^k+\lambda^{-k}-2)/n}`$. Pontreau's two-height estimate excludes independence from $`\lambda`$ in their joint degree at most $`4n`$, as in the nonzero-trace theorem. In the nontorsion case $`\beta^v=\lambda^u`$ with $`u\ne0`$ after clearing torsion. Thus $`\mathbb Q(\lambda)=\mathbb Q(\lambda^u)\subseteq F(\beta)`$, giving equality by the relative quadratic degree. The relative norm is one by a compact complex embedding, and the real place permits only the torsion signs. The lower endpoint greater than minus two excludes $`-x_l`$, while the largest coordinate bounds $`l\le ak`$. The scalar zero is always strictly interior. This proves the exact list at every zero trace and completes the [list at every early nonzero trace](one-salem-trace-power-forces-a-large-output-degree-or-denominator.md#all-early-native-integral-points-lie-on-one-unit-line-when-the-trace-is-nonzero).

## How often a nonzero torsion output can occur

A lower hinge is unaffected by replacing the expanding site by two, even at nonzero trace. Thus the lower-atom test excludes odd $`q\ge3`$ and multiples of four greater than four at every power. For any remaining nonzero torsion output the mean is $`2\mu_{\rm M}(q)/\varphi(q)`$, where $`\mu_{\rm M}`$ is the Möbius function. Its absolute value is at least $`1/m`$, since this is the normalized trace of an integer of degree at most $`m`$. The reflected trace estimate forces positive sign and $`\lambda^k\asymp n/\varphi(q)\gg n/m`$. For fixed $`q`$ the required trace occurs at most once. Indeed if two indices in this range had the same trace, the difference of the two dominant terms would be at least a constant times $`(n/m)(1-\lambda^{-1})\gg n/(mL^3)`$, exceeding both reflected errors. This uses the [height lower bound](https://arxiv.org/abs/1211.3110) in the form $`\log\lambda\gg L^{-3}`$. Apart from scalar two, the only remaining orders are $`q=2r`$ with $`r`$ odd and squarefree and $`\mu_{\rm M}(r)=-1`$.

Let $`N`$ be the least common multiple of all torsion orders whose real trace field is contained in $`B`$. There are finitely many by the totient bound. For each $`p^e\parallel N`$, a primitive $`p^e`$-th trace belongs to $`B`$ by powering an allowed root. In $`\mathbb Q(\zeta_N)`$ the subgroup fixing the compositum of these real prime-power fields has at most $`2^{\omega(N)}`$ elements, by the Chinese remainder theorem and the choice of sign on each component. Consequently
```math
 m\ \ge\ \varphi(N)/2^{\omega(N)}=N^{1-o(1)}.
```
The asymptotic follows from $`\varphi(N)\ge N/2^{\omega(N)}`$ and $`\omega(N)=o(\log N)`$, the latter by the product of the first $`\omega(N)`$ distinct primes. The divisor bound $`\tau(N)=N^{o(1)}`$ now gives at most $`L^{o(1)}`$ different indices. Equivalently there are $`O_{\epsilon}(L^\epsilon)`$ at each fixed positive $`\epsilon`$, with constants also depending on the Salem ceiling. If $`B=\mathbb Q`$, the only possible nonzero torsion competitors in large degree are the scalars one and two.

## A positive converse for prime conductors

Let $`p\ge5`$ be prime and suppose $`\mathbb Q(\zeta_p)^+\subset F`$. If $`s_{ak}=2n/(p-1)`$, then each conjugate of $`-\zeta_p-\zeta_p^{-1}`$ is strictly inside $`P_k`$. Equality of traces is therefore sufficient in this case, in all sufficiently large bounded Salem degrees.

Put $`b=(p-1)/2`$, $`h=\pi/(p-1)`$. The increasing quantile function of the candidate has $`b`$ equal cells. In the $`j`$-th cell put $`u=(2j-1)h`$, $`d=(\pi-u)/p`$. The candidate value is $`-2\cos(u+d)`$ since $`u+d=2\pi j/p`$. The arcsine cell mean is $`-2\cos u\,\sin(h)/h`$. The candidate exceeds this mean by $`\gg p^{-2}`$ in every cell. For $`u\le\pi/2`$ half the difference is at least
```math
 \sin(h)\sin(\pi/(2p))-(1-\sin(h)/h)
 \ \ge\ \frac{3}{p(p-1)}-\frac{\pi^2}{6(p-1)^2}.
```
For $`u\ge\pi/2`$ half the difference is $`(1-\sin(h)/h)|\cos u|+\int_u^{u+d}\sin v\,dv`$. The integral is $`\gg1/p`$ up to $`u=3\pi/4`$. Beyond that point the first term is $`\gg p^{-2}`$.

At every proper quantile knot the lower integrated candidate quantile therefore exceeds the arcsine one by $`\gg p^{-3}`$. Clipping the expanding site of the native vector at two does not change any of its bottom sums through the last proper knot, since $`b\mid n`$. Its integrated quantiles there differ from the arcsine ones by at most the Wasserstein error $`O(L/\sqrt n)=o(p^{-3})`$. Between knots the target's bottom sum is linear and the native bottom sum convex. Equality at mass zero and one and strict inequalities at all proper knots give strict majorization throughout the open interval. At $`p=3`$ the same trace condition gives scalar one as the barycenter.

This exception occurs in unbounded degree. Take $`u=(1+\sqrt5)/2`$ and $`Q_h(T)=C_h(T)-u C_{h-1}(T)`$ over $`B=\mathbb Q(\sqrt5)`$. At the embedding $`u>1`$, the signs at $`T=2\cos(j\pi/(h-1))`$ give $`h-1`$ compact roots and $`Q_h(2)<0`$ gives one root above two. At the other embedding, $`|u'|<1`$ and the extrema of $`C_h`$ give $`h`$ compact roots. A torsion root $`z`$ of the native reciprocal polynomial yields a torsion point $`(z,z^{2h-1})`$ on the fixed graph $`Y=(uz-1)/(z-u)`$. This graph has no positive-dimensional torus coset because the rational function is nonmonomial. By Laurent's torsion theorem the possible $`z`$ form a finite set. Let $`M`$ be the least common multiple of their orders, or one for an empty set. At $`h\equiv1\bmod M`$, any such $`z`$ would satisfy $`z+z^{-1}=2u`$, impossible. A torsion root in the conjugate polynomial would give one in the native polynomial by Galois conjugation. [Laurent, *Équations diophantiennes exponentielles*](https://doi.org/10.1007/BF01388597).

The norm to $`\mathbb Q`$ of the reciprocal polynomial is monic with constant one and exactly one expanding root. Its factor containing the contracting reciprocal must also contain the expanding root by integrality of the norm. All remaining factors would be cyclotomic by Kronecker, so the whole polynomial is irreducible. The trace degree is $`n=2h`$, and the trace field contains $`u=C_h(t)/C_{h-1}(t)`$ at the expanding trace. The expanding root $`\lambda_h`$ tends to $`u`$ since its equation is $`X^{2h-1}(X-u)+(1-uX)=0`$, with opposite signs at any fixed $`1<X<u`$ and $`X>u`$ for large $`h`$. Take arbitrarily large $`k\equiv1`$ modulo the order of the unit $`u`$ modulo $`M`$ and choose $`h=\mathrm{Tr}_B(u^k)`$. This is a positive integer congruent to one modulo $`M`$. For $`k<2h-1`$ Newton sums give $`s_{ak}=\mathrm{Tr}_B(u^k)=h=n/2`$ from the two sparse reciprocal polynomials. Thus order ten gives an actual integral interior point on this bounded family. Its limit $`u>1`$ is fixed.

## An additive relative norm obstructs transfer between powers

If $`x_l`$ is dominated by $`x_j`$, $`l<j`$, then
```math
 b_l>b_j,\qquad b_i=N_{F/\mathbb Q}(2+x_i)
             =|N_{\mathbb Q(\eta)/\mathbb Q}(1+\eta^i)|.
```
All coordinates exceed minus two. Apply strict concavity of $`\log(2+v)`$ to a doubly stochastic mixing. Equality would force a permutation, excluded by the unequal largest coordinates. When $`j/l`$ is an odd integer, $`1+\eta^l`$ divides $`1+\eta^j`$, giving $`b_l\mid b_j`$. Such a transfer is impossible even at matching ordinary traces. The parity restriction is necessary. In Lehmer's degree-ten field, powers three and nine have ordinary trace two and $`b_3=b_9=1`$, whereas powers six and twelve both have trace four and the sixth lies strictly inside the twelfth hull. The latter pair has $`b_6=81`$ and $`b_{12}=1`$.

The [exact verifier](verify_cyclotomic_salem_trace_points.gp) checks both transfer comparisons and constructs an order-ten integral interior point in an explicit degree-eight Salem field. Neither the scarcity of nonzero cyclotomic competitors nor the odd-divisibility obstruction bounds all singleton powers by $`O(\log n)`$. Nontorsion powers on the native line still supply the full known interval of singleton hulls.
