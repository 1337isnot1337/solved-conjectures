# The real and imaginary order polytopes of complex reciprocal traces

Let $`\alpha`$ be a reciprocal nontorsion algebraic unit of degree $`2n`$. Suppose it is power-reduced, meaning that no two distinct conjugates have a root-of-unity quotient. Put $`K=\mathbb Q(\alpha)`$, $`F=\mathbb Q(\alpha+\alpha^{-1})`$ and $`H=\log M(\alpha)`$. For each positive integer $`k`$, write $`x=(x_i)`$ for the full list of embeddings of $`\alpha^k+\alpha^{-k}`$. The signature of $`F`$ is $`(r,s)`$, with $`r+2s=n`$. Complex conjugation acts on the embedding labels by $`c`$. For one root from each inverse pair, put $`u_i=|\log|\alpha_i||`$, so $`\sum_i u_i=H`$.

Two polytopes give different information. In the **common-matrix hull** $`P`$, a single real doubly stochastic matrix averages the complex trace coordinates. Its smallest enlargement that is a product in the real and imaginary coordinates has normalized volume at most $`(0.513+o(1))^n`$ throughout $`e^{kH}=o(n)`$. If a positive fraction of the places are complex, the $`n`$th root of normalized volume tends to zero. At bounded $`H`$ and large $`n`$, the forced native vertex of the product has solid angle at least $`\binom{2s}{s}/(n4^s)`$ in the usual Minkowski metric.

In the common-matrix hull, convexity of the ellipses with foci $`-2,2`$ bounds the height of every integral competitor from the individual radial displacements $`ku_i`$. In the resulting height window, all nontorsion competitors are traces along a single relative-unit direction. Their exponents are at most the input exponent, and equality gives precisely the native field-automorphism orbit in the maximal order. This holds in every signature. The power-reduced setting includes the full Lehmer infimum by [reduction along proper power subfields](integral-splittings-of-a-salem-trace-and-the-number-of-relative-traces.md#counting-distinct-levels-for-the-full-lehmer-problem).

## The common hull and its two projections

For real lists of length $`n`$ write $`u\prec v`$ if $`u`$ is in the convex hull of the permutations of $`v`$. Equivalently, the coordinate sums agree and every sum of the $`j`$ largest entries of $`u`$ is at most the corresponding sum for $`v`$. Use the real Minkowski space $`\mathcal V=\{y\in\mathbb C^n:y_{c(i)}=\overline{y_i}\}`$, with squared norm $`\sum_i|y_i|^2`$. Define
```math
 P=\mathcal V\cap\mathrm{conv}_{\mathbb R}\{\pi x:\pi\in S_n\},
 \qquad
 Q=\{y\in\mathcal V:\Re y\prec\Re x,\ \Im y\prec\Im x\}.
```
Both lie in the real trace hyperplane $`\sum_i y_i=\sum_i x_i`$. A vector in $`P`$ has the form $`Dx`$ with $`D`$ doubly stochastic. Symmetrizing $`D`$ to $`(D+cDc)/2`$ puts a resulting vector in $`\mathcal V`$. If $`D\Re x`$ already has equal coordinates on conjugate pairs, this operation preserves that real list. If $`D\Im x`$ already has opposite coordinates on conjugate pairs, it preserves that imaginary list. Thus the factors of $`Q`$ are exactly the two projections of $`P`$, and $`Q`$ is their Cartesian product. Each factor contains its source as an exposed point, by the Euclidean norm inequality for a convex combination of permutations. This makes $`x`$ a vertex of $`Q`$ as well as of $`P`$.

For an example where the enlargement is strict, take the three roots of $`T^3-T+1`$ as trace values. Write them as $`a,b+ic,b-ic`$ with $`a<b`$ and $`c>0`$ in this paragraph. The squared-root test $`(2^3-2+1)((-2)^3+2+1)=-35`$ gives an irreducible reciprocal quadratic lift over the trace field. In the coordinates given by the real place and the imaginary part at one complex place, $`Q=[a,b]\times[-c,c]`$. In $`P`$ the vertical sections at $`a,b`$ are respectively $`[-c,c]`$ and $`[-c/2,c/2]`$. These four endpoints generate $`P`$, by projecting the six permutations with the conjugation average. Thus the common hull occupies exactly three quarters of the product area.

## Volume in the trace lattice

Let $`R`$ be any order between $`\mathbb Z[\alpha+\alpha^{-1}]`$ and $`\mathcal O_F`$. Put $`g\mathbb Z=\mathrm{Tr}(R)`$, $`\Delta=|\mathrm{disc}(R)|`$ and $`\Lambda=\ker(\mathrm{Tr}:R\to\mathbb Z)`$. Normalize volume in the trace hyperplane by the covolume of $`\Lambda`$. Define
```math
 U=\sum_i (|\Re x_i|-2)_+,\qquad I=\sum_i|\Im x_i|,\qquad p=r+s=n-s .
```
Majorization gives the corresponding bounds $`U,I`$ for every $`y\in Q`$ by convexity. The formula for a reciprocal trace gives
```math
 U+I\le 2\sum_i(e^{ku_i}-1)\le 2(e^{kH}-1).
 \tag{1}
```
In fact the individual real and imaginary excesses are bounded by $`2(\cosh(ku_i)-1)`$ and $`2\sinh(ku_i)`$.

The following finite estimate allows different bounds in the two directions, with $`I^0/0!=1`$:
```math
 \mathrm{vol}_{\Lambda}(Q)\le
 \frac{g\,2^s\,4^{p-1}}{\sqrt{\Delta}}\,
 \frac{I^s}{s!}\exp\!\left(\sqrt{2(p-1)U}\right).
 \tag{2}
```
Work in unscaled coordinates, one real coordinate for each real site and two for each complex pair. The full order lattice has covolume $`2^{-s}\sqrt{\Delta}`$. The trace normal $`w`$ has weights one at real coordinates, two at the real parts of complex sites, and zero on imaginary parts. The trace-zero covolume is therefore $`2^{-s}\sqrt{\Delta}\|w\|/g`$. Relative volume is unchanged by this coordinate choice.

The $`s`$ independent imaginary coordinates have sum of absolute values at most $`I/2`$, giving the cross-polytope volume $`I^s/s!`$. For the real factors project away one of the $`p`$ coordinates. The section Jacobian is $`\|w\|/w_i\le\|w\|`$. Writing $`d=p-1`$, the remaining coordinates satisfy $`\sum_j(|v_j|-2)_+\le U`$. Their volume is
```math
 4^d\sum_{\ell=0}^d\binom d\ell\frac{(U/2)^\ell}{\ell!}
 \le 4^d\exp(\sqrt{2dU}).
```
Here $`\ell`$ is the number of coordinates outside the interval. The bound follows from $`\binom d\ell\le d^\ell/\ell!`$ and $`\sum_{\ell\ge0}z^\ell/(\ell!)^2\le e^{2\sqrt z}`$. Combining the two volumes proves (2).

Suppose $`U+I=o(n)`$ as $`n\to\infty`$. The factor $`2^s4^{-s} I^s/s!`$ is at most $`e^{I/2}`$. If $`s/n\to0`$, the unconditional mixed-signature root discriminant bound tends to the totally real lower bound $`4\pi e^{1+\gamma}`$. If $`s/n`$ stays bounded below, Stirling's inequality gives $`(I/2)^s/s!\le(eI/(2s))^s`$ with $`I/s\to0`$. Every subsequence has a further subsequence of one of these types. Since $`g\le n`$, this proves
```math
 \limsup\mathrm{vol}_{\Lambda}(Q)^{1/n}
 \le\frac{4}{\sqrt{4\pi e^{1+\gamma}}}=0.512822\ldots,
 \qquad
 \mathrm{vol}_{\Lambda}(Q)^{1/n}\longrightarrow0
 \quad\text{if }\liminf s/n>0.
 \tag{3}
```
The same upper bounds hold for $`P`$. [Odlyzko, equation (2.5)](https://www-users.cse.umn.edu/~odlyzko/doc/arch/discriminant.survey.pdf#page=16). [The totally real volume and Fourier calculation](the-solid-angle-and-volume-of-a-salem-trace-permutohedron.md).

## The native solid angle of the product

For bounded $`H`$ and sufficiently large $`n`$, distinct conjugation orbits have distinct real parts, and complex pairs have distinct positive absolute imaginary parts. Indeed the trace permutation group contains independent alternating actions on blocks of size tending to infinity. A rational linear relation on at most four distinct labels is impossible: move one label of nonzero coefficient and two unused labels by a three-cycle supported in its block and subtract the two relations. Distinct powered traces are ensured by power reduction. Equalities of the indicated real or imaginary parts give exactly such relations after using conjugate labels and removing repetitions. [Independent alternating actions](independent-alternating-actions-on-all-blocks.md). [Bound on the block size](spectral-bounds-for-galois-invariant-averages-of-short-trace-powers.md#the-least-denominator-in-all-trace-degrees).

In the real factor, list the distinct real parts in increasing order. A real site has weight one and a conjugate pair has weight two. The tangent cone at the native point consists of zero weighted-sum directions with every weighted prefix sum nonnegative. A tie between the two copies of a complex site adds only the interpolation between the prefixes before and after it. These are all active majorization inequalities. For the natural metric, the weighted coordinate increments have the distribution of independent Gaussian increments of variances one or two, conditioned on their sum being zero. Grouping an ordinary $`n`$-step Gaussian bridge into these consecutive lengths realizes that law. Requiring its partial sums to be nonnegative at every step has probability $`1/n`$, by shifting the almost surely unique lowest partial sum among times $`0,\ldots,n-1`$ to time zero. Checking only group endpoints gives an angle of at least $`1/n`$.

In the imaginary factor, each nonreal site contributes two coordinates of opposite signs, and the real sites contribute zeros. The full majorization inequalities reduce to the upper partial sums of the $`s`$ ordered absolute imaginary parts. At the native point the magnitudes are positive and distinct. Changing signs and ordering the coordinates gives the tangent cone of ordinary partial sums of $`s`$ independent symmetric Gaussian increments of one sign. Its angle is $`a_s=\binom{2s}{s}/4^s`$, including $`a_0=1`$. To see this, the maximum of a walk on $`0,\ldots,s`$ is almost surely unique. Its location at $`j`$ requires one sign for all prefix sums of the reversed first $`j`$ increments and the opposite sign for the final $`s-j`$ prefix sums. Independence and symmetry give $`\sum_{j=0}^s a_ja_{s-j}=1`$. The generating function with constant term one is $`(1-z)^{-1/2}`$. [Sparre Andersen's fluctuation theorem](https://tidsskrift.dk/math/article/view/10385).

These two tangent factors are orthogonal in the Minkowski metric. The solid-angle sum over $`x+\Lambda`$ is therefore at least $`a_s/n`$. In the Gaussian-regularized polytope Poisson formula the zero frequency is the normalized volume. Under (3), the total of the nonzero frequencies for $`Q`$ is at least $`a_s/n-\mathrm{vol}_{\Lambda}(Q)`$. The proof uses the tangent cone of $`Q`$; its angle estimate does not automatically transfer to the smaller $`P`$. [Diaz, Le and Robins, formula (21)](https://arxiv.org/pdf/1602.08593#page=11).

## Integral competitors in the common hull

For $`z\in\mathbb C`$ let $`G(z)`$ be the logarithm of the larger root modulus of $`X^2-zX+1`$. The ellipse identity and its distance consequence are
```math
 C(z):=\cosh G(z)=\frac{|z-2|+|z+2|}{4},
 \qquad G(z)^2\le \mathrm{dist}(z,[-2,2]).
 \tag{4}
```
Indeed the first identity follows from $`z=w+w^{-1}`$ and $`z\pm2=(w\pm1)^2/w`$. Comparing the distances to the two foci with those at the nearest point of the interval gives $`2(C(z)-1)\le\mathrm{dist}(z,[-2,2])`$. Finally $`G^2\le2(\cosh G-1)`$.

For any $`y\in\mathcal O_F`$ choose a reciprocal lift $`\beta+\beta^{-1}=y`$. It is a unit, and the exact logarithmic Weil height is $`2h(\beta)=n^{-1}\sum_iG(y_i)`$: the polynomial obtained by taking the norm of $`X^2-yX+1`$ lists every pair, and counting the logarithmic Mahler measure per degree gives this formula even if the quadratic splits. For $`(y_i)\in Q`$, (4), Cauchy–Schwarz and the two convex budgets give
```math
 2h(\beta)\le\sqrt{(U+I)/n}.
 \tag{5}
```
There is a sharper criterion in $`P`$. If $`y=Dx`$, convexity of $`C`$ gives the coordinatewise inequality $`C(y_i)\le\sum_jD_{ij}\cosh(ku_j)`$. In particular all upper partial sums of the ordered $`C(y_i)`$ are bounded by those of the ordered $`\cosh(ku_i)`$. Jensen's inequality, first for $`\cosh`$ and then the column sums, gives
```math
 2h(\beta)\le\mathop{\mathrm{arcosh}}\!\left(
        \frac1n\sum_{i=1}^n\cosh(ku_i)\right).
 \tag{6}
```
Let $`B`$ be the right side of (5) or (6) in its respective hull. Whenever
```math
 H\,B\,\log^{26}(12n)\lt 4\cdot10^{-42},
 \tag{7}
```
every nontorsion integral competitor has a lift multiplicatively dependent on $`\alpha`$. Indeed an independent pair has joint degree $`D\le4n`$ and logarithmic height product at least $`4\cdot10^{-42}/(D\log^{26}(3D))`$, whereas $`h(\alpha)h(\beta)\le HB/(4n)`$. For bounded $`H`$, (5) includes all powers with $`e^{kH}\le n/\log^{54}(12n)`$ in sufficiently large degree. Formula (6) can reach much later if the radial displacements are dispersed. For instance if $`\max u_i\le C_0H/n`$, then its right side is at most $`k C_0H/n`$, giving (7) whenever $`k C_0H^2\log^{26}(12n)\lt4\cdot10^{-42}n`$. [Pontreau, Corollary I.1](https://www.impan.pl/shop/en/publication/transaction/download/product/82160#page=3).

Take the kernel of the relative norm on $`\mathcal O_K^\times`$. Within it take the saturation of the subgroup generated by $`\alpha`$ and the relative torsion group $`\mu`$. Modulo $`\mu`$ this is a rank-one subgroup of the unit lattice. Choose $`\eta`$ generating its free direction so $`\alpha=\xi\eta^a`$ with $`a\ge1`$ and $`\xi\in\mu`$. If $`\beta`$ in (7) is nontorsion, clearing torsion gives $`\beta^v=\alpha^w`$ with nonzero integers $`v,w`$. By reduction, $`K=\mathbb Q(\alpha^w)\subseteq F(\beta)`$. As $`[K:F]=2`$ and $`[F(\beta):F]\le2`$, the fields agree. The nonidentity automorphism over $`F`$ exchanges $`\beta`$ and $`\beta^{-1}`$. Consequently every nontorsion competitor is of the form
```math
 y=\zeta\eta^\ell+(\zeta\eta^\ell)^{-1},
 \qquad \zeta\in\mu,\quad \ell\ge1.
 \tag{8}
```
Inversion permits a positive exponent. Each such trace generates $`F`$, since $`\mathbb Q(\zeta\eta^\ell)`$ contains a nonzero power of $`\alpha`$ and the extension over its trace field has degree two. Cyclotomic traces $`\omega+\omega^{-1}\in F`$ are the remaining possible integral competitors.

In $`P`$ the bound is exactly $`\ell\le ak`$. Write $`v_0=\log\max_\sigma|\sigma\eta|>0`$. All input coordinates lie in the closed convex ellipse $`C(z)\le\cosh(akv_0)`$. At some embedding the candidate in (8) has $`C(y_i)=\cosh(\ell v_0)`$. This proves the ceiling. At equality that coordinate is on the boundary of a nondegenerate strictly convex ellipse, so a convex combination of source coordinates producing it uses only that source value. It follows that $`y`$ is conjugate to $`\alpha^k+\alpha^{-k}`$. Both generate $`F`$, so this gives exactly the native automorphism orbit in the maximal order. For an intermediate order retain the members it contains. At bounded $`H`$ and large $`n`$, all off-diagonal suborbits have size tending to infinity. Thus no point stabilizer fixes a second label, and $`\mathrm{Aut}(F)`$ is trivial. [Off-diagonal subdegree bound](spectral-bounds-for-galois-invariant-averages-of-short-trace-powers.md).

In $`Q`$ each real coordinate is bounded in absolute value by $`2\cosh(akv_0)`$ and each imaginary coordinate by $`2\sinh(akv_0)`$. The triangle inequality in the reciprocal lift gives $`|y_i|\ge2\sinh(\ell v_0)`$ at a place of greatest radius. Thus $`\ell v_0\le akv_0+\mathop{\mathrm{arsinh}}(1)`$, using $`\sqrt{\cosh^2 t+\sinh^2 t}\le\sinh(t+\mathop{\mathrm{arsinh}}(1))`$ for $`t\ge0`$. In either polytope the finite list (8) still requires the actual membership test. These estimates control competitors conditional on the input and its power; a degree-independent lower bound on $`H`$ remains open.
