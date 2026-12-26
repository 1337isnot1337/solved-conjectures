# How many order points inside the Salem binary zonotope are represented

Let $`\beta>1`$ be a Salem number of degree $`d`$, let $`H=\ln\beta`$ and $`u=d-2`$, and write $`O=\mathbb Z[\beta]`$. For $`l=\lfloor n/2\rfloor`$ and $`r=\lceil n/2\rceil-1`$ put $`S_n=\{\sum_{i=-l}^r b_i\beta^i:b_i\in\{0,1\}\}`$ and $`B_n=\mathrm{conv}(S_n)`$ in its real and complex embeddings. For every integer $`k\ge2`$ with $`\beta^k\lt\sqrt2`$,

```math
 \liminf_{n\to\infty}\frac{|S_n|}{|O\cap B_n|}
       \ge (1-1/k)^{d-2}.                                              \tag{1}
```

In particular, along any family with $`H\to0`$ choose $`k=\lceil(\ln2)/(2H)\rceil-1`$. Taking the width limit first at each source, the lower bound is $`\exp[-(2/\ln2+O(H))(d-2)H]`$ with an absolute error constant. Together with the upper bound $`\exp[-c(d-2)H^2/\ln(2/H)]`$ this shows that the fraction can tend to zero and still cost only $`\exp(o(d))`$ in a count to exponential order in the degree. [Whole-hull upper bound](how-much-of-the-salem-binary-zonotope-remains-unoccupied.md).

Scale the expanding, contracting and neutral coordinates by dividing by $`\beta^r,\beta^l,n`$ respectively. The limiting convex body is $`I^2\times Z`$, where $`I=[0,\beta/(\beta-1)]`$ and $`Z`$ has support function $`h_Z(w)=\tfrac12\mathbb E|\langle w,U\rangle|`$ for independent circular phases $`U`$. We prove that every order point whose rescaled coordinates belong to a prescribed compact subset of

```math
   \mathrm{int}(I)^2\times\mathrm{int}((1-1/k)Z)                       \tag{2}
```

is represented for all sufficiently large widths. The onset may depend on the compact subset, the base and the stride. The two real factors in (1) therefore incur no loss.

## Reserving one stride and a finite set of residue corrections

Put $`\gamma=\beta^k`$ and $`O_0=\mathbb Z[\gamma]`$. Distinct conjugates of $`\beta`$ have distinct $`k`$th powers. Otherwise an automorphism sending one of a colliding pair to $`\beta`$ would produce another conjugate of absolute value $`\beta`$. Thus $`\gamma`$ is Salem, generates the same field and $`O_0`$ has finite additive index in $`O`$. Choose the complex embeddings consistently on the two orders. Let $`J`$ be a fixed nonnegative integer and put $`M=\lfloor(\min(l,r)-J)/k\rfloor`$. Reserve the powers $`\beta^{kj}`$ for $`-M\le j\le M`$. There exist constants $`C_0,b,c>0`$ depending only on $`\gamma`$ such that for all sufficiently large $`M`$ these bits represent every point of $`O_0`$ in the box

```math
 |y_+-C_0\gamma^M|,\ |y_--C_0\gamma^M|\le b\gamma^M,\qquad
                         \|y_{\mathrm{neu}}\|\le c M .                       \tag{3}
```

Here $`y_+,y_-`$ are the two real embeddings. This is the full native interior of the [single-window theorem, (5)](a-single-binary-window-covers-every-small-salem-reduction-at-the-volume-threshold.md#completing-an-arbitrary-residue-class).

Fix a finite disjoint set $`E`$ of positive indices outside this stride whose binary sums meet every coset of $`O_0`$ in $`O`$. Indeed the images of $`1,\beta,\ldots,\beta^{d-1}`$ generate the finite quotient additively, and the powers at multiples of $`k`$ have zero image. Multiplication by the unit $`\gamma`$ preserves both orders and permutes the quotient. Each remaining generator thus has arbitrarily many equal images at distinct indices of the same nonzero residue class modulo $`k`$. Using enough copies for all residues of its cyclic subgroup supplies the single fixed set $`E`$.

## The two real coordinates and the neutral coordinates

Fix the compact subset in (2). Its real coordinates have a positive distance $`\eta`$ from the boundary of $`I`$. Choose $`J`$ so large that both $`C_0\beta^{-J}`$ and $`|I|\beta^{-J}`$ are below $`\eta/8`$. On dividing the two centers in (3) by the respective scales, each center is now at most $`\eta/8`$. Both normalized radii are at least $`b\beta^{-J-k-1}`$ at all sufficiently large widths because $`|l-r|\le1`$. Denote this last positive constant by $`b_*`$.

At either end read the indices inward, starting with normalized coefficient one. The two infinite end patterns used to select the first $`K`$ digits comprise every position before the first reserved power and then omit every $`k`$th position, starting at that power. They agree with the actual free end positions through distance $`K-1`$ once $`n`$ is large. Successive available indices have distance at most two. After a coefficient of size $`a`$ the available tail is at least $`a\sum_{j\ge1}\beta^{-2j}=a/(\beta^2-1)>a`$. Thus the infinite subsums fill the entire interval from zero to the available sum because the two choices for each bit give overlapping tail intervals, and iterative choices leave a remainder tending to zero. The available sum is at least $`|I|(1-\beta^{-J})`$. In particular it contains each target real coordinate after subtracting the appropriate center from (3), with a positive margin.

Take $`K>J+k+1`$ with $`|I|\beta^{-K}\lt b_*/16`$. Truncating either infinite choice to its first $`K`$ indices approximates its target within $`b_*/16`$. Choose the free digits in both end intervals this way. In each real coordinate the opposite end contributes $`o(1)`$ as $`n`$ grows. All free digits farther than these end intervals together contribute at most $`|I|\beta^{-K}`$ to either normalized real coordinate. Thus any choice of the remaining free digits leaves the real error inside the two tolerances in (3). These choices include the eventual correction on $`E`$.

From the middle free positions remove $`E`$. The continuous zonotope of their neutral projections, divided by $`n`$, converges to $`(1-1/k)Z`$. In fact the $`k-1`$ nonzero residue classes have equal asymptotic density and each is equidistributed on the phase torus, since the conjugate phases are multiplicatively independent modulo torsion. Deleting the bounded number of end and correction sites changes every normalized support function by $`o(1)`$. The support functions converge uniformly on the sphere by equicontinuity, and these full-dimensional convex bodies eventually contain every compact subset of the limiting interior. Subtract the neutral value of the chosen end digits from the target. Their normalized norm is at most $`2K\sqrt{u/2}/n`$, so this new value still belongs to the continuous zonotope for all large $`n`$, uniformly over the prescribed compact set.

Choose fractional digits in $`[0,1]`$ representing this value exactly in the neutral coordinates. An extreme point of the fiber has at most $`u`$ fractional digits because otherwise their columns are linearly dependent and the coefficients admit a nonzero perturbation in both directions. Rounding them to binary digits changes the unscaled neutral sum by at most $`u\sqrt{u/2}`$. Select the correction on $`E`$ to put the remaining order point in $`O_0`$. Its unscaled neutral norm is at most $`(u+|E|)\sqrt{u/2}`$, eventually below $`cM`$. Its real coordinates already obey (3), which now supplies exactly the remaining value. This proves (2) with disjoint binary positions.

## The count with its volume coefficient

If $`\Delta`$ is the covolume of $`O`$ in these real and complex coordinates, counting shrinking rescaled fundamental cells gives $`|O\cap B_n|\sim\Delta^{-1}\beta^{n-1}n^u|I|^2\mathrm{vol}(Z)`$. The same count on compact inner products exhausting (2) proves (1), and explicitly

```math
 \liminf_{n\to\infty}\frac{|S_n|}{\beta^n n^{d-2}}
  \ge (1-1/k)^{d-2}\,
    \frac{\beta\,\mathrm{vol}(Z)}{(\beta-1)^2\Delta}.                  \tag{4}
```

There is no source-dependent multiplicative constant in (4) beyond the displayed geometric data. The order of limits is essential since (4) supplies no degree-uniform width at which the estimate begins. For $`n=\lceil\log_2 p\rceil`$, reduction is injective on the distinct native endpoints at every sufficiently large prime and every root of the minimal polynomial in $`\mathbb F_p`$. A nonzero difference has absolute norm $`O_\beta(\beta^{n-1}n^u)\lt p`$. Multiplication by the centered power of the root permutes residues, so (4) applies along any sequence of these reducing primes to the ordinary binary subset-sum counts as well.

## Evaluating the geometric factor to exponential order

Put $`s=u/2`$ and let $`P`$ be the minimal polynomial of $`\beta`$. In the chosen coordinates the power-order covolume is $`\Delta=2^{-s}\sqrt{|\mathrm{disc}(P)|}`$. The volume in (4) obeys the dimension-uniform bounds

```math
 \frac1{2^{2s}s!}\ \le\ \mathrm{vol}(Z)
       \le\frac{2^{-s}}{\sqrt{(2s)!}}.                                \tag{5}
```

For the lower bound, the sharp Steinhaus inequality gives $`\mathbb E|\sum_j\overline{w_j}U_j|\ge(\sqrt\pi/2)\|w\|_2`$. Rotational invariance multiplies this by $`2/\pi`$ when taking the absolute real part. Consequently $`h_Z(w)\ge\|w\|_2/(2\sqrt\pi)`$ and $`Z`$ contains the Euclidean ball of that radius. Its volume is the left side of (5). [Sawa, Theorem A](https://doi.org/10.4064/sm-81-1-107-126).

For the upper bound, with $`V_1,\ldots,V_u`$ independent copies of the real vector underlying $`U`$, the volume formula for sums of segments gives
```math
 \mathrm{vol}(Z)=\frac1{u!}\mathbb E|\det(V_1,\ldots,V_u)|.
```
One obtains this identity first for a finitely supported phase law by expanding the volume of its zonotope, then passes to uniform phases by continuity of support functions and volumes. Since $`\mathbb E V_i V_i^{\mathsf T}=\tfrac12 I_u`$, expansion of the squared determinant and independence of columns give $`\mathbb E\det(V_1,\ldots,V_u)^2=u!\,2^{-u}`$. Cauchy–Schwarz proves the upper bound in (5).

Let
```math
 T_{\beta,n}=
 \frac{(\beta-1)^2\,2^s s!\sqrt{|\mathrm{disc}(P)|}}{\beta}
       \frac{|S_n|}{\beta^n n^{2s}} .
```
Equations (4), (5) and the full convex-hull upper count yield
```math
 (1-1/k)^{2s}\ \le\ \liminf_{n\to\infty}T_{\beta,n}
 \ \le\ \limsup_{n\to\infty}T_{\beta,n}
 \ \le\frac{2^s s!}{\sqrt{(2s)!}}
 \ \asymp (1+s)^{1/4}.                                                \tag{6}
```
For $`k=\lceil(\ln2)/(2H)\rceil-1`$ the logarithms of the two bounds differ by $`O(dH+\ln(2d))`$ as $`H\to0`$. Thus the displayed factorial, discriminant and real-place factors determine the native count coefficient up to $`\exp(o(d))`$ along near-one families, with the width limit taken first. The prime-field interpretation after (4) has the same bounds.
