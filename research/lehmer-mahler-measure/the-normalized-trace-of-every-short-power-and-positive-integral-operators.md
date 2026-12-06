# The normalized trace of every short power and positive integral operators

Let $`\alpha`$ be a reciprocal algebraic unit of degree $`d=2n`$ with positive logarithmic Mahler measure $`H`$. Assume that the quotient of any two distinct conjugates is nontorsion. Write $`E=\mathbb Q(\alpha)`$, $`t=\alpha+\alpha^{-1}`$, $`F=\mathbb Q(t)`$, and $`C_j(X+X^{-1})=X^j+X^{-j}`$. Every power $`\alpha^a`$, $`a\ge1`$, still generates $`E`$, and $`C_a(t)`$ generates $`F`$. The least positive denominator of the normalized trace $`\mathop{\mathrm{Tr}}_{F/\mathbb Q}/n`$ on $`\mathbb Z[C_a(t)]`$ is $`D_a=n/g_a`$, where $`g_a`$ generates the ordinary traces of that order. We prove the following three statements.

* Fix $`V\lt\log(2)/2`$. In **every reciprocal signature**, for all $`aH\le V`$ simultaneously,
```math
\log g_a\le(1+o_V(1))\,\frac{\log d}{\log\log d}.
\tag{1}
```
  Thus the denominator on each entire power order is $`n^{1-o(1)}`$. This includes composite trace degrees and ramified primes.

* Suppose $`F`$ admits a nonidentity rational linear map that preserves $`1`$, the ordinary trace, an order containing $`t`$, and whose complexified matrix in the embedding coordinates of $`F`$ is entrywise real and nonnegative. Along any such sequence of growing degree, $`\liminf H\ge\log(2)/2`$. When $`F`$ is totally real we have the stronger bound
```math
H\ge(1/2-o(1))\log n .
\tag{2}
```
  In a totally real field, entrywise nonnegativity means precisely that the map preserves the closed cone of nonnegative elements of $`F\otimes_{\mathbb Q}\mathbb R`$. For a field with nonreal embeddings the statement uses the specified embedding matrix.

* For bounded $`aH`$ and totally real $`F`$, all normalized relative traces from $`\mathcal O_K[C_a(t)]`$ to a proper subfield $`K`$ have a denominator growing in norm, including above the ceiling in (1). For a Salem number, if $`q=[K:\mathbb Q]`$ and $`\mathfrak b`$ is that denominator, then $`(N\mathfrak b)^{1/q}\gg_V\sqrt{n/\log(2n)}/q`$. We give a bound in terms of the number of expanding places for the other totally real trace fields.

Consequently the number of positive integral levels in a fixed excursion window is uniformly bounded among reduced generating units of fields with such a nonidentity operator preserving the maximal order. In fact the primitive unit on the multiplicative line still generates the same fields, and its trace lies in the maximal order. Its high-degree measure is bounded below as above. Bounded degrees contribute only finitely many units under a fixed measure ceiling by Northcott's theorem. In a general trace field the identity is always available, and the operator hypothesis is additional. [The level count and its equivalence to Lehmer in all fields](integral-splittings-of-a-salem-trace-and-the-number-of-relative-traces.md#counting-distinct-levels-for-the-full-lehmer-problem).

## The prime-power content of an entire power order

Fix $`a`$ and write $`h=aH`$. For $`w=p^e\parallel g_a`$ with $`e\ge1`$, every geometric residue of $`\alpha^a`$ has multiplicity at least $`w`$. Indeed the full normalized trace criterion gives that every multiplicity of the trace polynomial modulo $`p`$ is divisible by $`w`$. Passing from inverse pairs to oriented roots preserves that multiplicity, doubling it at self-inverse residues. This uses the forward implication of the trace criterion at the original iterate, before any additional $`p`$-power stabilization. [Powered trace criterion, equation (2)](powered-discriminants-and-spacing-of-integral-trace-iterates.md#exact-detection-after-a-prime-power).

Apply the ramified order-index bound at time $`w`$ to $`\alpha^a`$. All multiplicity weights $`\min(1,m_z/(w-1))`$ equal one. There are at most $`d/w`$ distinct residues, the discriminant of the native power polynomial has absolute value at least one, and its sum of pairwise radial log differences is at most $`2(d-1)h`$. The index inequalities give
```math
d(1-1/w)\log p\le\frac{2w(d-1)h+d\log d}{w-1},
\qquad w(\log p-2h)\le\log d+2\log p .
\tag{3}
```
[Ramified power-order index, equation (1)](ramified-residue-multiplicities-in-prime-power-order-indices.md#the-local-index-increment).

Put $`X=\log d`$. For fixed $`V\lt\log(2)/2`$, (3) and $`p\le w`$ give $`w\log p\ll_V X`$ and $`w\ll_V X`$. Here $`\log p-2V`$ is a fixed positive fraction of $`\log p`$ and bounded $`w`$ may be absorbed in the constants. For $`p\to\infty`$ we have $`p\log p\le(1+o(1))X`$ uniformly, so all prime divisors lie below $`(1+o(1))X/\log X`$. By the prime number theorem their distinct logarithms sum to at most $`(1+o(1))X/\log X`$. The extra logarithms from prime powers of exponent at least two total $`O_V(\sqrt X\log X)`$, since their primes are bounded by $`O_V(\sqrt X)`$ and each contributes $`O_V(\log X)`$. This proves (1). For an arbitrary fixed ceiling $`V`$, exactly the same estimate holds for the part of $`g_a`$ supported on $`p>\exp(2V)`$: the next prime above this fixed cutoff gives a fixed positive margin. [Prime number theorem in the form of Chebyshev's function](https://dlmf.nist.gov/25.16#ii).

## An integral operator forces a relative trace

Suppose $`P:F\to F`$ satisfies the operator hypotheses. In embedding coordinates the row sums are one by unitality, and the column sums are one by trace preservation. It is a Euclidean contraction by Jensen's inequality. All its eigenvalues are algebraic integers since it preserves a full integral lattice, and all their conjugates are also eigenvalues. Kronecker's theorem makes every nonzero eigenvalue a root of unity. Power boundedness excludes nontrivial Jordan blocks at these eigenvalues. Some power $`P^l`$ is therefore an idempotent whose rank is the number of nonzero eigenvalues counted with multiplicity.

Write $`U=P^l`$. For a vector fixed by $`U`$, equality in the quadratic Jensen inequality holds in every row. Hence all the coordinates in its support equal that fixed coordinate, and the vector is constant on each connected component of the undirected support graph. Conversely the indicator of each component is fixed. The image is exactly the space of vectors constant on those components. Within each component the rows coincide, because every output is constant there; the column sums then give the uniform average. This description also follows from the classification of doubly stochastic idempotents.

Over $`\mathbb Q`$ the image is a subalgebra of $`F`$, since coordinatewise products of vectors constant on each component remain constant and the rational fixed space is defined by $`U(x)=x`$. It is therefore a subfield $`K`$. Two embeddings are in the same component precisely when their restrictions to $`K`$ agree, by complexification of the rational fixed space. Thus $`U`$ is the normalized relative trace $`\mathop{\mathrm{Tr}}_{F/K}/b`$ with $`b=[F:K]`$. If the given order contains $`t`$, this relative trace is integral on $`\mathbb Z[t]`$. Taking the ordinary trace from $`K`$ gives $`b\mid g_1`$.

For every proper subfield $`K\subset F`$, the index of $`E`$ over $`K`$ is at least four. There is a $`K`$-conjugate $`y`$ of $`\alpha`$ outside $`\{\alpha,\alpha^{-1}\}`$. A dependence of $`\alpha,y`$ would, by equal positive heights, make $`y/\alpha`$ or $`y\alpha`$ torsion, contradicting reduction because $`\alpha^{-1}`$ is a conjugate. Their joint field has degree at most $`d^2/q`$, where $`q=[K:\mathbb Q]`$. Pontreau's product-height bound yields $`q\ll H^2\log^{26}(3d^2)`$. Thus at bounded $`H`$ we have $`b=n/q=n^{1-o(1)}`$, contradicting $`b\mid g_1`$ by (1) whenever $`H\le V\lt\log(2)/2`$ and $`n`$ is large. [The conjugate independence and subfield bound](two-moments-of-a-positive-mixture-in-every-reciprocal-signature.md#degrees-of-the-two-measured-traces). [Pontreau, Corollary I.1](https://www.impan.pl/shop/en/publication/transaction/download/product/82160#page=3).

If $`K=F`$, the map $`P`$ is invertible, all its eigenvalues are roots of unity and its determinant has absolute value one. All its singular values are at most one and hence equal one. A nonnegative orthogonal stochastic matrix is a permutation matrix, making $`P`$ a field automorphism by coordinatewise multiplication. A nonidentity field automorphism sends $`t`$ to a different trace $`t'`$ in $`F`$. The inverse-pair lift $`y`$ of $`t'`$ is independent of $`\alpha`$ by the preceding conjugate argument. The joint field degree is now at most $`4n`$ since each is quadratic over $`F`$. Pontreau gives $`H^2\gg n/\log^{26}(12n)`$. This rules out the remaining possibility even for $`H=O(\log n)`$. The first assertion on operators follows.

Over the maximal order this gives an exact test in every degree. A nonidentity positive unital trace-preserving integral operator exists if and only if $`F`$ has a nontrivial field automorphism or some proper $`K\subset F`$ satisfies $`\mathop{\mathrm{Tr}}_{F/K}\mathcal O_F=[F:K]\mathcal O_K`$. Conversely, these two alternatives give the automorphism and the normalized relative trace as explicit operators, respectively. For the second alternative the trace ideal always contains $`[F:K]\mathcal O_K`$.

## A small nonzero relative trace at a controlled power

Assume $`F`$ totally real. For its embeddings $`i`$, put $`g_i=g(t_i)`$, where $`g(z)`$ is the log of the larger inverse-pair radius. Write $`L=\max_i g_i>0`$ and $`R=\#\{i:g_i>0\}`$. All expanding roots are real. We have $`\sum_i g_i=H`$ and $`H/L\le R`$. The real-root bound gives $`R\ll\sqrt{n(1+H)\log(3n)}`$ in the range $`H\le n`$. [Real conjugate estimate](the-real-field-generated-by-salem-numbers.md#real-conjugates-and-the-degree-of-a-second-real-conjugate).

Fix a proper $`K\subset F`$. For any positive integer $`j`$, group the roots $`z_i`$ of the minimal polynomial of $`\alpha^j`$ into the $`q`$ fibers of size $`m=2b`$ above the embeddings of $`K`$. Its monic minimal polynomial over $`K`$ has nonzero integral discriminant, whose product over the fibers has absolute value at least one. Reflect each root to $`w_i=z_i/\max(1,|z_i|)^2`$. The normalized difference of two roots is at most $`|1-w_i\bar w_l|`$ after division by $`\max(1,|z_i|)\max(1,|z_l|)`$. Thus the total off-diagonal energy $`-\log|1-w_i\bar w_l|`$ summed over ordered pairs in the same fiber is at most $`2(m-1)jH`$. Smoothing by $`\rho=1-1/m`$ adds at most $`-(m-1)d\log\rho/2`$ off the diagonal and $`d\log m`$ on the diagonal. The nonnegative Fourier expansion, retaining the first moment in each fiber, yields
```math
\max_\tau\left|\sum_{i\mid\tau}w_i\right|\le C\sqrt{n\log(2n)+b jH}
\tag{4}
```
with an absolute constant $`C`$. Only conjugacy within each fiber is needed. [Reflection inequality and smoothing of the disk kernel](two-moments-of-a-positive-mixture-in-every-reciprocal-signature.md#reflected-roots-and-the-trace-upper-bound).

For even $`j`$ the difference between the unnormalized relative trace of $`C_j(t)`$ at $`\tau`$ and the corresponding sum in (4) equals
```math
R_\tau(j)=2\sum_{i\mid\tau,\ g_i>0}\sinh(jg_i),
```
where this sum uses the trace labels, once per inverse pair. Indeed the exterior real member is positive after an even power, while reflection replaces it by its inverse. Compact roots are unchanged. For odd $`j`$ the same increments carry the signs of the corresponding real roots; their absolute sizes are unchanged.

Suppose $`aH\le V`$. Put $`T=C_V\sqrt{(n+bR)\log(2n)}`$ with a sufficiently large fixed constant, and take the first $`j=2a l`$, $`l\ge1`$, with $`\max_\tau R_\tau(j)\ge T`$. It occurs by $`jH\le 2aH+(H/L)\log(2T)\ll_V R\log(2n)`$, from the single pair with exponent $`L`$. The constant in (4) can thus be made small enough relative to $`T`$ by increasing $`C_V`$ (the preliminary bound contains only $`\log C_V`$). The value at $`j=2a`$ is at most $`2\sinh(2V)`$, so in sufficiently large degree the preceding even step is positive. The inequality $`\sinh((l+1)x)/\sinh(lx)\le 2e^x`$ for $`x>0`$, $`l\ge1`$, bounds overshoot by a factor $`2e^{2V}`$. Therefore
```math
y=\frac{\mathop{\mathrm{Tr}}_{F/K}C_j(t)}b
\quad\text{is nonzero and}\quad
\max_\tau|\tau y|\ll_V T/b.
```
The denominator ideal $`\mathfrak b=(b)/\mathop{\mathrm{Tr}}_{F/K}(\mathcal O_K[C_a(t)])`$ clears $`y`$, since $`a\mid j`$. Its norm is at least $`1/|N_{K/\mathbb Q}y|`$. Consequently
```math
(N\mathfrak b)^{1/q}\gg_V \frac{n}{q\sqrt{(n+(n/q)R)\log(2n)}} .
\tag{5}
```
This tends to infinity uniformly since $`q\ll_V\log^{26}(3d^2)`$ and $`R\ll_V\sqrt{n\log(3n)}`$. The Salem case has $`R=1`$. Formula (5) bounds the normalized relative trace of an actual further iterate of each selected level.

## Height growth with a nontrivial correspondence

We prove (2). Fix $`0<\delta<1/4`$ and suppose $`H\le(1/2-\delta)\log n`$. The subfield and real-root bounds give $`q\ll\log^{28}(3n)`$ and $`R\ll\sqrt n\log(3n)`$. It suffices to find a nonzero $`y=\mathop{\mathrm{Tr}}_{F/K}C_j(t)/b`$ whose every conjugate has absolute value less than one; this excludes an integral relative average on $`\mathbb Z[t]`$. The automorphism case has already been excluded.

If $`L\le1`$, take the first even $`j`$ with $`\max R_\tau(j)\ge T=C_0\sqrt{(n+bR)\log(2n)}`$. For the first step, $`\sinh(2g_i)\ll g_i`$ and the sum is $`O(H)`$. As above, $`jH\le2H+R\log(2T)`$, and (4) is smaller than $`T/2`$ with $`C_0`$ large. The overshoot is at most $`2e^2`$. Thus the maximum absolute raw trace is $`O(T)=o(b)`$ and one is nonzero.

If $`1\le L\le(1/4-\delta/4)\log n`$, instead set $`T=\sqrt n\log^2(2n)`$. The same first crossing has $`jH\le2H+(H/L)\log(2T)=O(\log^2 n)`$, so (4) is $`o(T)`$. At the first even step the total correction is at most $`2\sum_i (g_i/L)\sinh(2L)\le (H/L)e^{2L}=o(T)`$ by convexity. The overshoot is at most $`2e^{2L}\le 2n^{1/2-\delta/2}`$. Therefore the maximum absolute raw trace is $`o(b)`$ while one is nonzero.

Finally take $`L>(1/4-\delta/4)\log n`$. The place attaining $`L`$ is unique since $`H-L\le L-(\delta/2)\log n`$. Take the least positive integer $`j`$ with $`e^{jL}\ge \sqrt n\log^2(2n)=T`$. Then $`j=O_\delta(1)`$, $`e^{jL}\le e^LT\le n^{1-\delta}\log^2(2n)=o(b)`$, and (4) is $`o(T)`$. At the largest place the correction has absolute value $`2\sinh(jL)`$. The sum of the absolute corrections at all other places is at most $`2\sinh(j(H-L))=o(e^{jL})`$, by superadditivity of $`\sinh`$ on the positive half-line. No cancellation, for either parity, can remove the leading term in its own fiber. All absolute raw traces are $`o(b)`$ and the leading fiber is nonzero. This proves (2).

For example, suppose the trace field has prime degree $`p`$ and is totally ramified at $`p`$. Its normalized trace to $`\mathbb Q`$ preserves its maximal order: reduction of the multiplication trace of an algebraic integer is $`p`$ times its single residue value, hence zero modulo $`p`$. This supplies an actual nonidentity positive unital trace-preserving map. The same holds more generally for a relative extension of prime degree $`p`$ totally ramified above each prime of an unramified-at-$`p`$ subfield $`K`$. The relative trace is divisible by $`p`$ at every such prime and $`p`$ is a unit at the others. These examples impose a field hypothesis. For a general trace field it remains open whether the number of integral levels in a fixed window is uniformly bounded.

The field hypothesis is realized in unbounded degree by actual Salem numbers. For every odd prime $`p`$ put $`Q_p=C_p-pC_{p-1}`$. It is monic and Eisenstein at $`p`$: $`C_p(T)\equiv T^p\pmod p`$ and the constant term of $`Q_p`$ is $`\pm2p`$. At the $`p`$ extrema $`2\cos(k\pi/(p-1))`$ for $`0\le k\le p-1`$, the term $`-pC_{p-1}`$ dominates $`C_p`$ and alternates in sign. There are consequently $`p-1`$ roots in $`(-2,2)`$ and, since $`Q_p(2)<0`$, one above two. At a compact embedding the inverse quadratic is nonsplit, so its reciprocal lift is irreducible and defines a Salem number $`\lambda_p`$. Its trace field is totally ramified at $`p`$, and
```math
\lambda_p=p\frac{1+\lambda_p^{-2p+2}}{1+\lambda_p^{-2p}},
\qquad p\lt\lambda_p\lt p(1+p^{-2p+2}).
```
Thus these examples have $`\log M=\log p+o(1)`$, showing that the logarithmic order of (2) is attained. The optimal leading coefficient in (2) remains undetermined. [Exact family, power-order and modular multiplicity checks](verify_normalized_trace_correspondences.gp).
