# Ehrhart counts of reciprocal trace conjugates in the normal closure

Let $`\alpha`$ be a nontorsion reciprocal unit of degree $`2n`$ whose distinct conjugates have nontorsion quotients, and let $`H=\log M(\alpha)`$. Let $`L`$ be the normal closure of the trace field $`F=\mathbb Q(\alpha+\alpha^{-1})`$. For a positive integer $`k`$, write $`t_1,\ldots,t_n`$ for the distinct conjugate field elements of $`\alpha^k+\alpha^{-k}`$. Take their convex hull $`P`$ in the real vector space $`L\otimes_{\mathbb Q}\mathbb R`$ with lattice $`\mathcal O_L`$. In an integral basis these are ordinary integral vertices. A point is tested using the same barycentric coefficients at every embedding of the normal closure. The earlier [permutation hull](the-first-trace-hull-of-a-primitive-reciprocal-unit-in-every-signature.md) permits more choices of coefficients and counts points of the original trace field.

Partition the conjugate labels into $`r`$ Galois blocks of common size $`s=n/r`$. Suppose the group contains $`A_s^r`$ acting independently and $`s\ge6`$. Independent $`S_s^r`$ suffices for every $`s\ge2`$. Write $`b_D=s^{-1}\sum_{i\in D}t_i`$ for the average on block $`D`$. The $`b_D`$ lie in the normal closure $`L_0`$ of the block field. Put $`B=\mathrm{conv}\{b_D\}`$ in $`L_0\otimes\mathbb R`$. For a polytope $`Q`$ in a number field write $`N_Q(m)`$ for the number of integers of that field in $`mQ`$, with $`N_Q(0)=1`$.

For any fixed ceiling on $`M(\alpha)`$, for sufficiently large $`n`$ the minimal blocks have $`r\ll (\log(3n))^{26}`$. At **every power with $`kH\le 3n/10`$ and for every integer dilation**, the exact generating function is
```math
 \sum_{m\ge0}N_P(m)z^m=
 \left(\frac{1-z^s}{(1-z)^s}\right)^r\sum_{m\ge0}N_B(m)z^m . \tag{1}
```
Thus all the field-dependent counting in the formula takes place in a polytope of affine dimension at most $`r-1`$. It may have lower dimension, including repeated or vanishing block averages. The reduced reciprocal case covers the Lehmer infimum. Formula (1) counts points in a specified normal-closure lattice and gives no lower bound on $`H`$ by itself. [Independent alternating actions](independent-alternating-actions-on-all-blocks.md). [Exponent 26 for the block count](spectral-bounds-for-galois-invariant-averages-of-short-trace-powers.md#the-least-denominator-in-all-trace-degrees). [Beck and Robins on Ehrhart series](https://link.springer.com/book/10.1007/978-1-4939-2969-6).

## Isolation of a coefficient difference

Here is a finite criterion for (1). The product $`\mathcal D=\prod_D\prod_{i<j\in D}(t_i-t_j)^2`$ is a nonzero rational integer, since it is integral and fixed by Galois. It suffices that $`p^{n(s-1)}\nmid\mathcal D`$ for every rational prime $`p`$. More generally it suffices that no rational prime divides every difference within the blocks in $`\mathcal O_L`$.

Suppose $`y=\sum_i u_i t_i`$ is integral for rational $`u_i`$. Inside a block choose six distinct labels $`i,j,a,b,l,h`$. Apply the integral group ring operator
```math
       (1-(i\ l\ h))(1-(i\ j)(a\ b))
```
to $`y`$. It gives $`(u_i-u_j)(t_i-t_l)`$. For an independent symmetric action, the single transposition difference gives $`(u_i-u_j)(t_i-t_j)`$. If a prime $`p`$ divides the reduced denominator of $`u_i-u_j`$, the corresponding trace difference belongs to $`p\mathcal O_L`$ by Bézout. Conjugating gives the same divisibility for every within-block pair, by transitivity on blocks and on unordered pairs inside each one. Squaring and multiplying gives the asserted integer divisibility. Under the criterion, **every within-block coefficient difference is an integer**. The same operators applied to any rational linear relation among the $`t_i`$ show that its coefficients are constant on each block, whether or not the divisibility criterion holds.

For the asymptotic hypothesis, write $`u_i^*`$ for the absolute log radius of an inverse root from pair $`i`$ of $`\alpha`$, so $`\sum_i u_i^*=H`$. In the Vandermonde determinant of each block use the monic Chebyshev basis $`1,C_1,\ldots,C_{s-1}`$, where $`C_j(w+w^{-1})=w^j+w^{-j}`$. Row $`i`$ has norm at most $`2\sqrt{s}\exp((s-1)k u_i^*)`$. Hadamard's inequality gives
```math
             |\mathcal D|\le(4s)^n\exp(2(s-1)kH).
```
When $`s\to\infty`$ and $`kH\le3n/10`$, the logarithm divided by $`n(s-1)`$ is at most $`3/5+o(1)<\log2`$. This proves the criterion throughout the promised window. For bounded measure, the cited independent-block theorem supplies the group hypothesis and the two-height estimate for the degree of the block field supplies the stated bound on $`r`$.

## The lattice-point bijection

If $`y\in mP\cap\mathcal O_L`$, take nonnegative rational coefficients $`u_i`$ summing to $`m`$ that represent it. Such coefficients exist because this feasibility problem is rational in an integral field basis. On each block set $`v_i=u_i-\min_{j\in D}u_j`$. The $`v_i`$ are nonnegative integers and at least one in each block is zero. They are independent of the representation by the linear-relation observation above. Subtract $`\sum v_i t_i`$ from $`y`$. The remainder $`w`$ is integral and lies in $`(m-\sum_i v_i)B`$, since the residual coefficients are constant per block. It lies in $`L_0`$ by rationality and hence in $`\mathcal O_{L_0}`$.

Conversely, choose any such vector $`v`$ with $`\sum_i v_i\le m`$, and any integer $`w\in(m-\sum_i v_i)B`$. Distribute its rational barycentric coefficients evenly over their respective blocks and add $`v`$. This constructs an integer of $`mP`$ with exactly these offsets and this remainder. When the residual dilation is zero, use zero residual coefficients. Each block has offset generating series $`(1-z^s)/(1-z)^s`$ by removing the vectors with all entries positive. The bijection proves (1).

Writing $`N_Q^\circ`$ for the relative-interior count gives the corresponding series
```math
 \sum_{m\ge1}N_P^\circ(m)z^m=
 \left(\frac{1-z^s}{(1-z)^s}\right)^r\sum_{j\ge1}N_B^\circ(j)z^j . \tag{2}
```
Indeed an interior point of a positive dilation of a hull has a representation using all listed vertices with positive coefficients. To obtain one, subtract a sufficiently small convex weight on their barycenter and represent the remaining point; the converse follows from the supporting-hyperplane test. Rational coefficients may again be chosen at rational points. Subtracting the offsets leaves strictly positive block coefficients, even if the block averages coincide. Conversely, strictly positive coefficients for a point of $`jB`$, $`j>0`$, yield strictly positive coefficients for $`P`$. In particular the least dilation containing an interior lattice point is exactly the same for $`P`$ and the smaller rational polytope $`B`$.

If $`r=1`$, put $`S=\mathrm{Tr}_{F/\mathbb Q}(t_1)`$ and $`g=\gcd(n,S)`$. The residual hull is the scalar $`S/n`$, whose $`m`$th multiple is integral exactly when $`n/g\mid m`$. The polytope $`P`$ is an $`(n-1)`$-simplex since its affine relations are constant on the sole block and sum to zero. Its Ehrhart numerator and normalized volume in the induced difference lattice are therefore
```math
           h^*(z)=\sum_{j=0}^{g-1}z^{jn/g},
           \qquad \mathrm{Vol}_{\mathrm{norm}}(P)=g . \tag{3}
```
Its least dilation with an interior integer is $`n/g`$, and that dilation has just its integral barycenter in the relative interior. More generally in barycentric coordinates of total $`m`$ the lattice consists precisely of vectors whose entries have a common fractional part $`j/g`$. Thus in this case the single integer $`g`$ determines the affine lattice simplex up to integral affine equivalence at fixed $`n`$. In particular it is unimodular exactly when $`n`$ and the field trace are coprime. At trace zero the only lattice points in $`P`$ are its $`n`$ vertices and the origin. At nonzero trace divisible by $`n`$ the barycenter is a nonzero rational integer. In other nonzero trace classes only the vertices occur.

## All points at small dilations, even with several blocks

The following bound isolates an initial interval where the residual count can be read off from a single scalar. For an absolute constant $`C`$ set
```math
 T=C\sqrt{n\log(2n)+s kH}+2\sinh(kH).
```
Every embedding of each $`b_D`$ has absolute value at most $`T/s`$. To see this, group the $`2n`$ powered roots by the block field and reflect each exterior root $`z`$ into the disk by replacing it with $`1/\bar z`$. The product of the within-fiber discriminants is a nonzero integer. The smoothed disk energy bound, retaining the first moment in each fiber of size $`2s`$, gives the first summand of $`T`$ as a bound for every reflected fiber sum. This part of the [relative trace estimate (4)](the-normalized-trace-of-every-short-power-and-positive-integral-operators.md#a-small-nonzero-relative-trace-at-a-controlled-power) uses the discriminant product and absolute values and applies at complex places as well. The sum of the absolute changes on restoring the exterior roots is at most $`2\sum_i\sinh(ku_i^*)\le2\sinh(kH)`$. Each restored fiber sum is $`s b_D`$ because the fiber consists of complete inverse pairs.

If $`mT<s`$, all points of $`jB`$ for $`1\le j\le m`$ have every embedding of modulus strictly below one. Their only possible integer is zero, by the integral norm. Zero belongs exactly when $`S=0`$, since every vertex has normalized trace $`S/n`$ and their uniform average is $`S/n`$. For $`m<s`$ there is automatically a zero offset in each block whenever the total is at most $`m`$. Thus in this range the ordinary count is
```math
 N_P(m)=
 \begin{cases}
 \binom{n+m-1}{m},& S\ne0,
 \\ \binom{n+m}{m},& S=0 .
 \end{cases} \tag{4}
```
Every point of $`mP`$ decomposes into $`m`$ vertices when $`S\ne0`$, or into vertices and copies of the origin when $`S=0`$. The unordered lists are unique. At nonzero trace these small dilations have no interior lattice points. At trace zero the interior points correspond exactly to lists with at most $`m-1`$ vertices, giving $`\binom{n+m-1}{m-1}`$ interior points for $`m\ge1`$ by (2). For all sufficiently large reduced reciprocal degrees of bounded measure, (4) holds simultaneously for every $`M(\alpha)^k\le\sqrt n`$ and every $`m\le\sqrt n/(\log(3n))^{28}`$. This follows from $`T\ll\sqrt{n\log(3n)}`$ and $`s\gg n/(\log(3n))^{26}`$ in that range.

## Exact examples

In the two cubics $`X^3-X-1`$ and $`X^3+X^2-1`$ the normal closure has group $`S_3`$ and the absolute discriminant is $`23<2^6`$. The respective traces are zero and minus one. The Ehrhart numerators are $`1+z+z^2`$ and $`1`$ by (3).

For an imprimitive example take $`p(X)=X^4-6X^2-4X+2`$. Over $`\mathbb Q(\sqrt2)`$ its two quadratic factors have traces $`\pm\sqrt2`$ and discriminants $`10\pm4\sqrt2`$. Their product is 68. The quartic is Eisenstein at two. Its splitting field has degree eight, as also verified below, so both independent transpositions occur. No fourth power of a rational prime divides 68. The residual segment has endpoints $`\pm\sqrt2/2`$ and $`2\lfloor m/2\rfloor+1`$ integers at dilation $`m`$. Here (1) gives the series $`(1+z)(1+z^2)/(1-z)^4`$.

A second imprimitive example has coinciding block averages. Take $`p(X)=(X^2-X+2)^2-2`$. The two quadratic factors over $`\mathbb Q(\sqrt2)`$ both have trace one. Their discriminants $`-7\pm4\sqrt2`$ have product 17, and the splitting field has degree eight. Thus $`B=\{1/2\}`$ and the series in (1) is $`(1+z)/(1-z)^3`$. The four vertices form a quadrilateral. Its $`m`$th positive dilation has $`(m+1)^2`$ closed points and $`(m-1)^2`$ interior points. The [exact verifier](verify_normal_closure_conjugate_ehrhart.gp) computes integral bases in all four examples and counts rational barycentric coordinates using the Smith invariants of the actual edge matrices through dilation eight. For the quadrilateral it counts two triangles and their common diagonal separately.

Several power layers can also be counted simultaneously. The denominator estimate in the original trace field gives a separate short-vector count equivalent to the Salem gap. [Mixed hulls and short vectors in the powers of a reciprocal trace](denominators-and-short-vectors-in-the-first-powers-of-a-reciprocal-trace.md).
