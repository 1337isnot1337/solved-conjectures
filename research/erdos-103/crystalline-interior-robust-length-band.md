# A robust side-length band obstruction for crystalline interiors

**Related work.** [Mingyu Jeong, Remark 3.5](https://hexagonmath.org/pdf/2612.00324v1#page=18) bounds the longest hull side. The estimate here measures the total deviation from one length and counts off-lattice sites after excluding the true hull vertices. That exclusion also matters in comparing [Theorem 5](https://hexagonmath.org/pdf/2612.00324v1#page=18), which counts all off-lattice sites.

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. Unlike the [periodic-rim result](crystalline-interior-periodic-rims.md), this allows arbitrary switching of lengths, as long as the average absolute deviation from one length is sufficiently small.

**Proposition.** There are absolute $`c_0,c_1>0`$ such that the following holds. For any sufficiently large exact minimum-diameter unit-separated set $`X`$ of diameter $`D`$, any pose $`\Lambda`$ of the unit triangular lattice, and any nominal side length $`1\le a\le c_0D^{1/6}`$, write $`m`$ for the number of true hull vertices, $`\ell_j`$ for the hull side lengths, and $`b`$ for the number of off-lattice points of $`X`$ other than true hull vertices. Then
```math
                b+\sum_j|\ell_j-a|\ \ge\ c_1m.
```
For example, a completely crystalline set away from its hull vertices cannot have all hull side lengths in a sufficiently narrow fixed band about a common length, regardless of the order of those lengths.

## A quantitative near-disk discrepancy estimate

First, for the hull $`K`$ of such an optimizer, and also its bounded inner or outer offsets,
```math
                     \#(\Lambda\cap K)=|K|/q+O(D^{5/6}),
                     \qquad q=\sqrt3/2.
```
Here and below use the analogous formula with the corresponding body in place of $`K`$ for offsets. The estimate is uniform in the lattice pose. To get the exponent, strengthen the [previous discrepancy argument](crystalline-interior-unit-rim-obstruction.md) as follows.

We have $`|K|\ge\pi(D/2)^2-O(D)`$, and $`P(K)\le\pi D`$; a bounded offset preserves these bounds with $`O(D)`$ area and $`O(1)`$ upper perimeter errors. For the area change one can use the disk sandwich from the [previous hull estimate](quarter-power-induced-diameter-matching.md) and compare an offset of thickness $`u`$ with scales $`1\pm u/r`$ about the center of an inscribed disk of radius $`r\gg D`$. Choose the origin to erase the first harmonics of the support function $`h=r_0+g`$, $`r_0=P/(2\pi)`$. The same support-area identities and Fourier Poincaré estimate give $`\int |h'|^2=O(D)`$, $`\|g\|_\infty=O(\sqrt D)`$, and $`r_0=D/2+O(1)`$. The identities hold for convex bodies by polygon approximation (or directly by integration by parts with the curvature measure $`h+h''`$). Nonnegativity of that measure and $`h=O(D)`$ show that the derivative, taken with its one-sided values, can decrease by at most $`CD`$ times elapsed angle. If a one-sided value has magnitude $`M`$, a positive slope stays at least $`M/2`$ for a forward interval of length $`M/(2CD)`$, and a negative one stays at most $`-M/2`$ on the analogous backward interval. We may make $`C`$ larger so these intervals do not cover a full turn, since $`M=O(D)`$ from the circumradius. Thus $`M^3/D\ll\int |h'|^2`$, and $`M=O(D^{2/3})`$. At a supporting normal every support point has its tangential projection between the corresponding one-sided derivatives. Therefore all boundary tangents are within $`O(D^{-1/3})`$ of their radial quarter-turn about this origin, and the polar angle advances along arclength at rate $`\gg1/D`$. The length with tangent in a union of $`J`$ arcs of total angular measure $`\eta`$ is at most $`C(D\eta+JD^{2/3})`$.

For any nonzero reciprocal vector $`k`$, write the Fourier transform of the indicator as a constant times $`1/|k|`$ times the boundary integral of $`e^{-2\pi i k\cdot x}(\widehat k\cdot\nu)`$, where $`\widehat k=k/|k|`$, $`\nu`$ is the outward normal, and $`t`$ the unit tangent. Delete $`|\widehat k\cdot t|<D^{-1/3}`$; its total length is $`O(D^{2/3})`$ by the arc bound. On the remaining finitely many pieces the ratio $`(\widehat k\cdot\nu)/(\widehat k\cdot t)`$ has total variation and sup norm $`O(D^{1/3})`$, by the monotone turning angle and the tangent/cotangent formula. Integration by parts in arclength, with phase derivative $`-2\pi k\cdot t`$, thus bounds the remaining integral by $`O(D^{1/3}/|k|)`$. These estimates apply across corners by bounded-variation integration by parts. Consequently the transform is $`O(D^{2/3}/|k|)`$ for reciprocal $`k\ne0`$, since the minimum such $`|k|`$ is an absolute positive constant. Sandwich the indicator using smooth mass-one convolution of inner and outer parallel sets of thickness $`\delta=D^{-1/6}`$, as in the previous proof. By Poisson summation the nonzero modes contribute
```math
                 O\left(D^{2/3}\sum_{k\ne0}|k|^{-1}
                          (1+\delta|k|)^{-3}\right)
                       =O(D^{2/3}/\delta);
```
the area error at zero is $`O(D\delta)`$. Together these give $`O(D^{5/6})`$, uniformly in rotations and translations.

## Uniform phase cancellation for growing nominal length

Take a sequence with $`D\longrightarrow\infty`$, $`a\le c_0D^{1/6}`$ and $`b+E=o(m)`$, where $`E=\sum_j|\ell_j-a|`$. We will choose $`c_0`$ below. Then $`a m\sim P(K)\sim\pi D`$, and we claim that the vertices are equidistributed modulo $`\Lambda`$ in the following sense: for every fixed reciprocal mode $`k\ne0`$ in rotated lattice coordinates, its exponential sum over vertices in any fixed radial-angle interval is $`o(m)`$. All angular coordinates here use the support-function center.

Write $`v_{j+1}-v_j=\ell_j t_j`$ as before. Use nominal phase increments $`\beta_j=a\,k\cdot t_j`$, with total error at most $`|k|E`$. For $`0<\eta<1/4`$, if $`B=a|k|`$, the set of tangent directions with $`\mathop{\mathrm{dist}}(B\cos\theta,\mathbb Z)\le\eta`$ has measure $`O_k(\sqrt\eta)`$, uniformly for $`a\ge1`$, and consists of $`O_k(a)`$ intervals. Indeed the region $`|\sin\theta|\le\sqrt\eta`$ has measure $`O(\sqrt\eta)`$; on remaining monotone branches the derivative is at least $`B\sqrt\eta`$ in magnitude, and there are $`O(B+1)`$ possible integers. The tangent arc bound then gives bad sides of total length $`O_k(D\sqrt\eta + aD^{2/3})`$. Each side contributes $`a`$ up to its length error, so the number of bad indices is at most that length divided by $`a`$ plus $`E/a`$. After dividing by $`m`$, the resulting bound is $`O_k(\sqrt\eta+aD^{-1/3}+E/(am))`$.

The other indices in any radial-angle interval form $`O_k(a)`$ runs with monotone nominal increments inside single gaps between integer neighborhoods. Summation by parts with $`(e^{2\pi i\beta_j}-1)^{-1}`$ gives total $`O_k((a+E)/\eta)`$ there; this uses variation $`O(1/\eta)`$ per run and the exponential error at most $`2\pi|k|\,|\ell_j-a|`$. After normalization by $`m`$, this tends to zero for fixed $`\eta`$ because $`a/m=O(a^2/D)=o(1)`$ and $`E=o(m)`$. Send $`\eta\downarrow0`$, proving the claim. The argument is uniform along sequences of lattice poses, which only rotate the coordinate frame and modify each exponential by a common phase factor under translation.

## Forbidden-cap count, with no ordering hypothesis

Use the same symmetric cap at every vertex, regardless of the actual side lengths: in radial tangent/inward coordinates it is
```math
       |u|<1/2-\epsilon,\quad d>\epsilon,\quad u^2+d^2<(1-\epsilon)^2 .
```
Fix $`\epsilon,\gamma>0`$ so small that its area is at least $`q+2\gamma`$, possible because the limiting area is $`2\int_0^{1/2}\sqrt{1-u^2}\,du>q`$. The support argument of the [cap proof](crystalline-interior-finite-length-rims.md) places every cap strictly inside $`K`$, and its points are forbidden by their distance to the associated hull vertex. Caps are pairwise disjoint: an overlap would force the two vertices within distance two, so the short radial boundary arc between them has length $`O(1)`$. All directions of that arc are within $`o(1)`$ of the first vertex's radial tangent. The projection of the chord on this tangent has magnitude at least $`1-o(1)`$, by unit separation and near-tangency, whereas an overlap bounds this projection by $`1-2\epsilon+o(1)`$.

Partition the radial angles into finitely many fixed small sectors, and in each sector use a slightly tightened cap of fixed orientation contained in all the caps there and of area at least $`q+3\gamma/2`$. Approximate its periodized lattice count by trigonometric polynomials from below; the localized phase sums show that the disjoint caps jointly forbid at least $`(1+\gamma/q)m+o(m)`$ distinct lattice points of $`K`$. This approximation uses no assumption on the distribution of vertex counts across sectors: the combined zero-mode contribution is at least $`(1+\gamma/q)m`$ using lower approximations chosen with integral at least $`1+\gamma/q`$.

The quantitative lattice estimate gives, since $`b=o(m)`$,
```math
       n\le |K|/q-(\gamma/q)m+O(D^{5/6})+o(m).
```
Its absolute $`O(D^{5/6})`$ error divided by $`m`$ is at most $`C aD^{-1/6}`$ for an absolute $`C`$ as $`am\sim\pi D`$. Choose $`c_0`$ so small that this is eventually at most $`\gamma/(2q)`$. The isodiametric bound then gives $`n<\pi(D/2)^2/q`$ for large $`D`$. As in the prior notes, exact optimality and lattice translation averaging over smaller disks give $`n-1\ge \pi(D/2)^2/q`$. Contradiction. If no uniform $`c_1>0`$ and diameter threshold existed for this $`c_0`$, there would be a sequence with $`b+E=o(m)`$, so the proposition follows.

The gap is still a general irregular crystalline rim, or the absence of crystallinity in the interior. The previous two-length construction shows that phase equidistribution can fail for an arbitrary fixed switching band; the present result uses robustness of the *count* rather than claiming exact equidistribution for every fixed positive band width.
