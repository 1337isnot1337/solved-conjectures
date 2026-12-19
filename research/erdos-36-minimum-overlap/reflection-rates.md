# Two reflection rates at a finite minimum-overlap partition

**Partial theorem, independent review pending.** One scalar feasibility test on a balanced binary partition excludes it from attaining the limiting minimum. The test permits arbitrarily long runs of maximizing shifts on both signs. Under the distance-span hypotheses below, a single nonnegative combination of exchanges on the original word lowers the peak. A 30-cell example forces three consecutive ties on each sign to survive the change of means, and an explicit half-cell exchange lowers all six. A 34-cell example fails the scalar test. [Exact checks](check_reflection_rates.py) · [Earlier moving-mean criterion](moving-cell-means.md)

## Choosing the cell means

Write $`L=2n`$, let $`a`$ be the binary word with $`n`$ ones, and put $`(Ra)_i=a_{L-1-i}`$. For any board profile $`f`$ extend both $`f`$ and its on-board complement $`b^f`$ by zero. Set $`C_f(k)=\sum_i f_i b^f_{i+k}`$, $`A_z(k)=\sum_i z_i z_{i+k}`$, $`m=\max_k C_a(k)`$ and $`K=\{k:C_a(k)=m\}`$. For equal cells the real overlap interpolates the integer knots affinely. A balanced profile with heights in the unit interval and peak below $`m`$ therefore excludes attainment at $`a`$ by the continuous characterization of the limiting ratio. The ratio for this word is $`m/n`$. [Erdős, §18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

Mix at one rate on cells that agree with their mirror images and another rate on the other cells. The corresponding inward vectors are
```math
v=\mathbf1-a-Ra,\qquad w=Ra-a,\qquad f=a+xv+yw.
```
Both vectors sum to zero. Their supports partition the board and on its support each equals $`\sigma=1-2a`$. Reflection fixes $`v`$ and negates $`w`$, so their two cross terms in the autocorrelation cancel. At $`a+v=\mathbf1-Ra`$ the overlap is $`C_a(k)`$, while $`a+w=Ra`$ has overlap $`C_a(-k)`$. Expanding the quadratic along both coordinates gives
```math
C_f(k)=(1-y)C_a(k)+y C_a(-k)+x(1-x)A_v(k)+y(1-y)A_w(k).
```
The reflection average and the quadratic interpolation identity for a single chord already appear in the Dualverse notebook. [Theorems 4.1–4.2](https://dualverse.ai/station/math/erdos-minimum-overlap/)

For $`k\in K`$ put $`d_k=m-C_a(-k)`$. The scalar test asks whether these half-lines have a common point.
```math
r>0,\qquad r A_v(k)+A_w(k)\le d_k\qquad(k\in K).
```
**If this intersection is nonempty, the word cannot attain the limiting minimum.** When $`m\ge n/2`$ there is already a native exchange for every word. The uniform profile has peak $`n/2`$ only at zero, and moving it to $`\mathbf1/2+\epsilon\sigma`$ lowers that knot quadratically for small nonzero $`\epsilon`$. This is mixing with the complement, an ordinary distance combination. Assume henceforth $`2m\lt n`$.

For feasible $`r`$ take the smaller roots of $`x(1-x)=rt`$ and $`y(1-y)=t`$ at small $`t>0`$. At every original maximizing knot,
```math
C_f(k)-m=t\big[r A_v(k)+A_w(k)-d_k\big]-y^2d_k.
```
Each contact whose opposite has smaller count falls strictly, including equality cases of the linear test. All other original knots have slack for small $`t`$. Every cell is now strictly fractional. The knots left at height $`m`$ form the paired set
```math
T=\{k\in K:d_k=0,\ r A_v(k)+A_w(k)=0\}=-T.
```
If $`T`$ is empty the native move suffices. The next argument handles all the surviving knots and every real shift between them.

## A refinement for paired maximizing intervals

Let $`f`$ be any balanced step profile with all cell heights strictly between zero and one. In this section $`m`$ denotes its peak. Suppose $`2m\lt n`$ and each closed unit interval at the peak has its reflected interval at the peak. Isolated peak knots may occur on either sign. A subdivision preserving each cell mean strictly lowers the peak. When $`Rf=f`$, the subdivision can also preserve spatial reflection symmetry.

For a signed unit interval starting at $`k`$, put
```math
H_k(i)=b^f_{i+k+1}-b^f_{i+k}+f_{i-k-1}-f_{i-k},\qquad
p_i=\sum_{h\lt i} f_h+(n-i)f_i,\qquad D=n\mathbf1-2p .
```
The prefix sum is over board indices. At $`0\le j\lt L`$ the incidence identities are
```math
\begin{aligned}
H_j\cdot p &= jC_f(j+1)-(j+1)C_f(j),
\\ H_{-j-1}\cdot(p-n\mathbf1)&=jC_f(-j-1)-(j+1)C_f(-j).
\end{aligned}
```
The [prefix calculation](adjacent-contacts.md#an-explicit-direction-for-one-sign-and-a-necessary-condition-on-both-signs) uses only zero extension, the mass and $`b^f=\mathbf1-f`$, so it holds for fractional heights. Reflection sends $`p`$ for the reversed profile to $`n\mathbf1-p`$ on the original board, giving the second identity. Direct summation gives $`H_j\cdot\mathbf1=-(1-f_j+f_{L-1-j})`$ and $`H_{-j-1}\cdot\mathbf1=1+f_j-f_{L-1-j}`$. At a pair of reflected maximizing intervals the differences $`C_f(j)-C_f(-j)`$ vanish at $`j`$ and at $`j+1`$. These differences are the first $`j`$ cell masses minus the last $`j`$ cell masses. Consequently $`f_j=f_{L-1-j}`$ and on **both** intervals
```math
H_k\cdot D=2m-n\lt0.
```

Write $`p_0(s)=-1`$ on the first half of a cell and $`+1`$ on the second. The first variation of $`p_0(s)D`$ at internal offset $`s`$ on a maximizing interval is $`\min(s,1-s)H_k\cdot D`$. At native knots a zero-mean detail $`h`$ has zero first variation and lowers the overlap quadratically when $`\int A_{h(s)}(k)\,ds>0`$. Add a midpoint-even, zero-mean pulse times $`\mathbf1`$ to $`p_0D`$. The construction below makes its primitive small and its squared norm arbitrarily large. Its aligned autocorrelation contribution is proportional to $`L-\lvert k\rvert>0`$ at every peak. The pulse preserves strict first-order decrease in the open maximizing intervals. There are finitely many fine knots, and a small common positive amplitude preserves the box and decreases the full peak. This proves the first theorem at the moved means. For a spatially symmetric parent, $`RD=-D`$ by the prefix identity. The sign change of $`p_0`$ under within-cell reflection makes the entire detail spatially symmetric, including its even pulse. [Fixed-mean argument](README.md#sufficiency) · [Fang, Theorem 1 and §2](https://hexagonmath.org/pdf/2612.00872v1#page=2)

The incidence formula also gives a test for asymmetric fractional parents with unpaired intervals. On positive maximizing edges let $`h_+`$ be the minimum of $`1-f_j+f_{L-1-j}`$, and on negative edges let $`h_-`$ be the minimum of $`1+f_j-f_{L-1-j}`$. Both are positive when present. A direction $`D+s\mathbf1`$ gives strict decrease on all open maximizing intervals exactly when $`(n+s)h_+>2m`$ and $`(n-s)h_->2m`$, omitting absent signs. With both signs present such an $`s`$ exists precisely when $`m(1/h_++1/h_-)\lt n`$. In particular $`\lVert f-Rf\rVert_\infty\lt1-2m/n`$ suffices.

## Implementation by ordinary distance exchanges

Use the original word's native distance columns $`V_j`$ and forward-minus-backward columns $`D_j`$, with respective spans $`S,O`$. Assume $`w\in S`$. Then $`v=\sigma-w\in S`$ because $`\sigma=n^{-1}\sum_jV_j`$. Each of the following conditions suffices for ordinary nonnegative distance exchanges to lower the peak whenever the scalar test passes.

- The feasible ratios contain an open interval.
- For some feasible ratio, the remaining paired knots have at most one positive magnitude.
- For some feasible ratio, there are finitely many $`z_\ell\in S`$ with $`\sum_\ell A_{z_\ell}(k)>0`$ at every $`k\in T`$. Alternatively, $`\mathbf1\in O`$ suffices.

For the first condition choose an interior ratio. At any persistent contact equality in the linear constraint forces $`A_v=A_w=0`$. At a paired knot $`A_v+A_w=A_\sigma=L-\lvert k\rvert-4m`$, by counting the two kinds of opposite-color pairs. Thus only magnitude $`L-4m`$ can remain. For the second condition, if $`T=\{-j,j\}`$, a further small multiple of $`V_j`$ strictly lowers both knots. Its two native slopes at the binary word are at most $`-m`$, and strict negativity persists at the nearby fractional means. This proof uses only native exchanges. [Self-distance estimate](plateau-exchanges.md#exchanging-the-colors-of-pairs-at-distance-s)

For the third condition take $`u=D(a)=\sum_jD_j\in O`$ from the binary incidence identity. It gives $`H_k(a)\cdot u=2m-n`$ on every residual paired edge. Thus $`H_k(f)\cdot u\lt0`$ for all these edges for sufficiently small $`t`$. Use the detail $`p_0u+\sum_\ell q_\ell z_\ell`$. For a large power of two $`b`$, put adjacent pulses $`+b^3,-b^3`$ of width $`1/(2b^4)`$ in the second quarter of a cell for each $`q_\ell`$. Choose disjoint supports and reflect them evenly in the midpoint. Every pulse has zero integral on each half, squared norm $`2b^2`$, and primitive bounded by $`1/(2b)`$ supported in the middle half. Orthogonality gives aligned autocorrelation $`A_u(k)+2b^2\sum_\ell A_{z_\ell}(k)>0`$ for all large $`b`$. At an interior offset $`s`$, the linear variation of a pulse is a sum of its primitives at $`s,1-s`$ times fixed row entries, by integrating over the two pieces of each overlapping cell. Thus the pulse error is uniformly small where the tent is at least $`1/4`$, and zero elsewhere. In the alternative $`\mathbf1\in O`$ use a single pulse with odd reflection and vector $`\mathbf1`$. The same norm, orthogonality and primitive bounds apply. Finite-knot interpolation completes the strict descent.

Even within-cell shapes valued in $`S`$ and odd ones valued in $`O`$ have signed distance expansions on their common dyadic grid. For ordinary coefficients reserve $`1/(2n)`$ at each native distance and $`1/(2nb')`$ at each fine distance on a subdivision of factor $`b'`$. Together the reserves implement the complement. Small $`x,y`$ allow their signed native expansions to be subtracted from the first reserve independently of the subdivision. Then choose the correction amplitude small enough to subtract its expansion from the remaining reserve. The resulting nonnegative coefficients give the complement of the improved profile, with the same peak. [Distance-span identities](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell) · [Reserve argument](moving-cell-means.md#an-exact-test-after-the-cell-means-move)

The two distance spaces can also be used together. It suffices that there are vectors from $`S`$ and vectors from $`O`$ whose **combined** autocorrelations sum to a strictly positive value at each required knot. Use disjoint midpoint-even pulses for the former and midpoint-odd pulses for the latter. The same half-cell integrals and squared norms give the preceding proof.

In particular, let the binary word be spatially symmetric and let its distance columns span every balanced board-even vector in $`S`$ and every board-odd vector in $`O`$. Suppose strictly fractional, balanced, spatially symmetric native profiles with peak at most $`m`$ approach the word. Then ordinary distance exchanges lower its peak if $`m\ge2`$. The uniform argument covers peaks at least half the color mass. For smaller peaks each change of native means is in $`S`$ and its coefficients in a fixed basis tend to zero. For all sufficiently close profiles any knots left at height $`m`$ are old paired contacts. The same $`D(a)`$ works on their paired edges. Use the full-balanced-space covariance criterion on the magnitudes of **all** old maximizing knots. The last two positive distances are missing by the paired-count bound. Decompose each balanced covariance vector into its board-even and board-odd parts. Their cross terms cancel by spatial reflection, so together these parts have the required autocorrelations. The two-space pulse construction now applies. One finite way to test the hypothesis on the means is a strictly inward symmetric $`d`$ with $`L_d(k)\le0`$ at the old contacts and $`A_d(k)\ge0`$ wherever that first variation vanishes. The exact native change is $`\epsilon L_d(k)-\epsilon^2 A_d(k)`$. [Earlier native expansion](moving-cell-means.md#an-exact-test-after-the-cell-means-move)

## When positive aligned autocorrelations exist

For nonempty $`J\subseteq\{1,\ldots,L-1\}`$ and the full balanced space $`S=\mathbf1^\perp`$, the covariance condition $`\sum_\ell A_{z_\ell}(j)>0`$ on $`J`$ holds **if and only if** the missing positive distances have greatest common divisor one. Use gcd zero for an empty complement. In particular, for the paired set $`J=\{\lvert k\rvert:k\in T\}`$ it always holds at full native rank when $`m\ge2`$. Each unordered pair at distance $`j`$ contributes to at most one of the two signed counts, so $`L-j\ge2m`$ on $`J`$. Both $`L-2`$ and $`L-1`$ are then missing.

Here is a constructive proof. Let $`B_j`$ be the symmetric matrix with ones on both diagonals at distance $`j`$. For each missing distance $`d`$ and $`0\le i\lt L-d`$ take $`b=e_i-e_{i+d}`$. Every such $`b`$ has zero autocorrelation on $`J`$. Assign to each $`b`$ a balanced unknown $`u_b`$. The linear map $`(u_b)_b\mapsto(\sum_b b^{\mathsf T}B_j u_b)_{j\in J}`$ is onto if the missing distances have gcd one. Indeed, a vector $`\lambda`$ in the left kernel makes $`B b`$ constant on the board for $`B=\sum_j\lambda_j B_j`$. Its entry at $`i`$ is zero, so the rows of $`B`$ at $`i,i+d`$ agree. Extend the coefficient list to signed indices by $`c_0=0`$, $`c_s=\lambda_{\lvert s\rvert}`$ on represented magnitudes and zero elsewhere. Row equality for every such $`i`$ makes the entire string from $`-(L-1)`$ to $`L-1`$ periodic with period $`d`$ because the differences of a row and column index exhaust the permitted starting indices. If $`p>q`$ are two periods, the string has length at least $`p+q`$. To compare positions $`i`$ and $`i+p-q`$ use first a step of $`p`$ and then back by $`q`$ when the first step fits. Otherwise first step back by $`q`$ and then forward by $`p`$. Thus $`p-q`$ is also a period. The Euclidean algorithm gives period one, hence $`c_s=c_0=0`$ throughout. This proves surjectivity. Solve for all output coordinates one. For large $`H`$ the balanced vectors $`H b+u_b`$ give sums $`H+\sum_b A_{u_b}(j)>0`$ at every requested distance. All choices can be rational.

Conversely, if the missing distances have gcd $`g>1`$ take $`\lambda_j=1`$ for magnitudes not divisible by $`g`$ and zero otherwise. If none are missing take $`g=L`$. This is a nonzero nonnegative weight supported on $`J`$. For balanced $`z`$, twice the weighted autocorrelation is the sum over pairs in different residue classes modulo $`g`$, which equals minus the sum of the squared class sums. Such a weight precludes simultaneous strict positivity.

For a subspace $`S`$ of codimension $`c=L-\dim S`$, a separate sufficient condition is $`c\lt\min(j,L-j)`$ at every $`j\in J`$. Failure of the covariance condition separates the convex cone of sums of autocorrelations from the open positive orthant. This gives nonzero weights $`\lambda_j\ge0`$ on $`J`$ with $`B=\sum_j\lambda_j B_j`$ nonpositive on $`S`$. Let $`d`$ be the smallest positive support index and $`h=\min(d,L-d)`$. Restrict to the first $`h`$ coordinates and the $`h`$ coordinates starting at $`d`$. Both diagonal blocks vanish and the intervening block $`U`$ is upper triangular with diagonal $`\lambda_d>0`$. The quadratic form on $`(x,U^{-1}x)`$ is $`2\lVert x\rVert^2`$. This positive subspace has dimension $`h>c`$ and intersects $`S`$ nontrivially, a contradiction.

## Exact examples and the remaining obstruction

The word `110100100010000111101110001011` has $`n=15`$, $`m=7`$, and all 30 cells are maximizing endpoints. Its native and odd ranks are both 27 and $`w\in S`$. Both signs attain the peak at magnitudes 1 through 4. The contact constraints at magnitudes 1 and 3 include $`-2r+3\le0`$ and $`2r-3\le0`$. The **only** feasible rate is $`r=3/2`$. At $`x=49/865`$, $`y=32/865`$ the means have the original peak at exactly $`\pm1,\pm2,\pm3`$. In particular three consecutive ties on each sign survive.

Use $`u=D(a)-2D_{24}`$. On each of the four residual unit intervals $`H_k(f)\cdot u=-869/865`$. The three native autocorrelations of $`u`$ are $`23,144,297`$. At amplitude $`1/1730`$ the half-cell detail $`p_0u`$ gives normalized peak $`20950277/44893500`$, a decrease of $`23/44893500`$ from $`7/15`$. The verifier reconstructs nonnegative distance coefficients, the complementary heights and every signed half-grid overlap. The covariance condition also holds here, since $`V_5`$ has autocorrelations $`3,3,2`$.

Repeating every cell $`e`$ times scales the original four-knot runs to $`3e+1`$ knots on each sign. The two reflection vectors repeat, the slope constraints include the original ones multiplied by $`e`$, and all new constraints interpolate the old ones. The same unique ratio leaves $`2e+1`$ surviving knots on **each** sign. Dilating the final exchange, including its distances, preserves the normalized decrease. One can also preserve the moved mean on each repeated cell by splitting inside each new unit cell. The repeated $`u`$ belongs to the new odd span by scaling the original distances. Its midpoint row at each subedge equals the old row, because each neighbor changes once per block. Its native autocorrelations interpolate the old strictly positive values throughout the surviving runs, multiplied by $`e`$. The small-amplitude and reserve argument thus applies with a sufficiently small initial move on the same rate curve. [Dilation identities](moving-cell-means.md#two-forced-intervals-in-a-34-cell-word)

For a fractional symmetric example use the eight heights $`(2,1,1,2,2,1,1,2)/3`$. The normalized peak $`4/9`$ occurs at $`-1,0,1`$. On each quarter of each cell add $`(p_0D+q\mathbf1)/64`$, with $`q=(1,-1,-1,1)`$ across the four quarters. All cell means and global spatial symmetry are preserved. The exact normalized peak becomes $`262057/589824`$.

Finally, the word `1100000101000110111101111101001000` has four consecutive maximizing knots on each sign and all 34 cells occur as maximizing endpoints. At shifts 1 and 4 the rate test requires $`3r\le1`$ and $`2r\ge1`$. Thus the infinitesimal two-rate condition can fail even at full native rank. A finite move to the symmetric profile $`x=1/8`$, $`y=1/2`$ nevertheless lowers its normalized peak from $`8/17`$ to $`501/1088`$. This certifies unrestricted descent for the example. In general at $`y=1/2`$ the symmetric profile has integer overlaps $`(L-\lvert k\rvert)/4+(x(1-x)-1/4)A_v(k)`$, by its even spin. A strictly fractional such profile with peak at most the binary peak below $`n/2`$ suffices, also at equality by the refinement theorem. There is no general proof that either rate test succeeds. These examples illustrate the mechanism and exceed Haugland's published upper bound. The exact constant and unrestricted finite nonattainment remain open. [Haugland](https://arxiv.org/abs/1609.08000) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)

A spatially symmetric 28-cell word defeats the **whole** reflection family, even at finite amplitude. Take `1110111000001001000001110111`. All 28 cells are maximizing endpoints, and the maximizing magnitudes are $`2,3,5,7,8,9,12`$ on both signs at raw height six. Here $`w=0`$ and $`v=\sigma`$. At magnitude two $`A_\sigma(2)=28-2-4\cdot6=2`$, so every $`0\lt x\lt1`$ raises the overlap there to $`6+2x(1-x)`$. The two endpoints give the old peak. Nevertheless the ordinary native move $`(V_1+V_3)/4`$ lowers the full normalized peak from $`3/7`$ to $`93/224`$, attained at $`\pm5`$. Its native and odd ranks are 13 and 14, the full dimensions of the corresponding parity spaces. This example shows why a universal argument needs choices beyond the two reflection rates.

**Attribution.** Fang gives fixed-mean descent for zero or one active unit interval and a weighted obstruction and rank-based correction for several. The reflection and interpolation identities cited above, the earlier incidence formula and the distance-span construction supply the starting results. The rate test, paired-interval refinement, distance criteria and exact examples here await independent mathematical review. [Fang](https://hexagonmath.org/pdf/2612.00872v1#page=1) · [Structural review](https://github.com/1337isnot1337/solved-conjectures/pull/1308)
