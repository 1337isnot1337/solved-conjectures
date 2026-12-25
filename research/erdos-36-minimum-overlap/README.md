# Erdős's minimum overlap problem

J. P. Samar’s December 7 certificate gives the catalogue lower bound **0.38063623** for the Erdős minimum-overlap constant. It covers every finite balanced partition. The exact constant remains open. [Primary proof and formal statement](https://github.com/jsamar/erdos36-lower-bound-lean4/tree/6cd32947f50778308988f564845b4fe4eabb715a) · [Bounds catalogue](https://teorth.github.io/optimizationproblems/constants/1b.html)

The December 9 first-difference estimate gives the stronger candidate lower bound **0.38063645** for every balanced partition. The exact checker verifies both reflection blocks and the full parameter cover. Independent mathematical review of the new bound is pending. [Proof and reproduction](spectral-recovery.md) · [Checker](check_spectral_recovery.py)

The earlier December 9 transition-count argument gives **0.380636249** for every balanced partition. The proof uses the parity of color changes on two randomly displaced grids. At the slightly higher trial peak 0.38063625 it confines the central averaged overlap to a short rational interval. The exact arithmetic passed. Independent mathematical review of the new inequality and its application is pending. [Argument and reproduction](transition-counts.md) · [Checker](check_transition_counts.py) · [Scope and priority](review.md#december-9-transition-counts)

The December 8 argument shows that moments of degree at most two recover the unrestricted constant in the limit when the variance of moving window masses is controlled. It gives an explicit reconstruction with an error of order $`n^{-2/3}`$ and excludes every reweighting of 262 published profiles at cap 0.382 using two prefix masses on the original 192-cell grid. At trial peak 0.3806375, a separate sharp inequality forces the squared norm of the 501 mean cell spins above 364.5. The reconstruction, sharp grid inequality, and two-prefix proof received [independent mathematical review](https://github.com/1337isnot1337/solved-conjectures/pull/1279#issuecomment-7521743011). The numerical trial application has an exact author replay. [Proof and scope](window-moments.md) · [Verifier](check_window_moments.py) · [Direction certificate](prefix-direction-cover.json)

The December 6 supporting-functional proof gave 0.3806361. Samar's subsequent result exceeds that value. Ali Uyar's December 5 paper already proved the sharp fixed-cut variance estimate and obtained 0.380635951724713 before our earlier 0.380635951008 computation. The convex-order note gives the corresponding distributional comparison and weighted extensions. [Supporting-functional proof](continuum-offset.md) · [Convex-order argument](offset-moment.md) · [Uyar's paper](https://github.com/aliuyar1234/verified-math-bounds/blob/88501d78ed35ec76f3cc6642a5d8820a95585bd0/124-erdos-minimum-overlap/PAPER.tex)

A balanced assignment saturates all 17,905 cut inequalities of the binding matrix at one prescribed grid displacement. A half-cell shift couples two grids of the same profile. On these two grids 29 selected inequalities cannot all be tight. [Two-displacement proof and exact check](paired-offsets.md)

Before the trial peak of 0.380636 was excluded, a conditional calculation forced the same dominant color at both ends, the opposite color at the center, and at least 20 interior jumps in a finite binary profile. The end-sign argument also applies at the higher cap used in the current proof. [Proof and exact matrix replay](profile-rigidity.md)

The midpoint-odd cell test below determines which changes can lower the peak of a given grid profile. The [asymmetric refinement](asymmetric-refinement.md) gives a twelve-cell example beyond this test and characterizes when all active integer shifts and plateau averages can be lowered together. For the unrestricted problem, [finite lag averages](lag-bands.md) give a convergent sequence of lower bounds. The first [four-band minimum and its equality cases](four-bands.md) can be determined exactly. An [eight-band trial profile](eight-bands.md) and the [sharp constraints for two cells](two-cell-inequalities.md) address the next level.

Any profile whose peak is at most $`191/500=0.382`$ puts **more than nine sixteenths of one color in the middle half**. Consequently the search for the unrestricted infimum can be restricted to that class after choosing the color. The proof bounds the actual binned statistic in earlier finite matrices at every displacement. A separate integer certificate using only eight band averages gives $`44/125\le L_4\le(148-3\sqrt{11})/392`$. A finite optimization using only consecutive sums of cell-pair masses converges to the full constant. These extensions have author checks and await independent mathematical review. [Central-mass restriction](central-mass.md) · [Eight-band certificates](uniform-eight-bands.md) · [Consecutive lag sums](coarse-lag-sums.md)

A necessary fourth-moment inequality excludes all reweightings of the 262 profiles in three published examples that limit linear lower bounds. One rational weighted polynomial separates their union. Higher moments of the same lag sums give a convergent family of lower bounds. [Mixtures, certificate and scope](mixed-lag-moments.md)

A December 9 argument gives necessary conditions on an exact extremizer. Every analytic profile on a neighborhood of the board admits a strict improvement. A finite binary partition attaining the limiting ratio would need three consecutive maximizing signed differences. The proofs and exact examples await independent mathematical review. [Extremizer conditions and quantitative gap](extremal-profiles.md) · [Checker](check_extremal_profiles.py)

For longer plateaus, exchanges of color between cells at a fixed distance give restrictions on the range of maximizing shifts and on the number of distinct endpoints of maximizing pairs. Exact combinations lowered the peak in every remaining tied-plateau case through 26 cells. Arbitrary finite attainment remains open. [Plateau exchanges and the unresolved case](plateau-exchanges.md) · [Exact replay](check_plateau_exchanges.py)

A condition on the end colors and the visible red mass excludes another class of plateaus at any board size. On a 40-cell word, every single exchange fails at every amplitude, while two distances lower the peak together. The same word requires three real distances for strict first-order descent. [Proof and sharp counts](exchange-distances.md) · [Exact replay](check_exchange_distances.py)

A second-order correction can lower a plateau even when every fixed mixture of the same exchange distances initially raises the peak. An 18-cell partition exhibits this behavior. For a family of centered partitions, the exact exchange range is one third of the outer run length at finite amplitude and one half at first order. [Criterion, sharp thresholds and scope](exchange-range.md) · [Exact replay](check_exchange_range.py)

For any finite partition, allowing only exchange distances on a grid with q subdivisions per cell approximates the best unrestricted finite-amplitude peak within 1/q in normalized units. Rounding preserves feasibility, even when the exchange weights form a measure. [Uniform approximation theorem](exchange-grid.md) · [Exact replay](check_exchange_grid.py)

A finite extremizer would need at least **five consecutive maximizing signed shifts**. The earlier [four-shift reduction](four-consecutive-shifts.md) left solid opposite ends with runs of four on both signs. On those words, three short exchanges and a transfer from the second cell to the penultimate cell lower the full peak when no five consecutive shifts maximize. If both end runs have length exactly two, the transfer is an ordinary distance exchange. The general construction uses a signed coefficient. Two ordinary moves also force specific gaps at the reflected shifts of four-member runs on both signs. For solid opposite ends of at least two cells and peak count at least four, a five-column test for real distances near the board length works at any run length under a weight cap. On a 118-cell partition passing the endpoint test, a sharp threshold shows how far the end transfers must reach after three prescribed short exchanges. Distance six alone improves the original partition. Independent review is pending. [Proof and scope](five-consecutive-shifts.md) · [Exact replay](check_five_shift_condition.py) · [Earlier replay](check_four_shift_condition.py)

For opposite end colors, suppose every positive maximizing shift also maximizes at its negative. Within the two solid end runs, the sharp exchange range for lowering the full peak is strictly greater than one quarter of the longest negative plateau width. Strict first-order descent requires more than one half of that width. When four is the longest run, matching the two middle shifts of each positive four-member run already guarantees a direct improvement. A 36-cell example with separated plateaus requires a distance strictly between one and 35, even at finite amplitude. These results await independent review. [Opposite-end proof and scope](opposite-end-exchanges.md) · [Exact replay](check_opposite_end_exchanges.py)

A finite extremizer would also need **six maximizing shifts in a block of eight consecutive positive or negative integers**. When four is the longest maximizing run, ordinary exchanges already suffice unless each sign has five maximizing shifts in a six-integer block. Explicit distance exchanges give both exclusions at every board size. A single three-distance formula improves every opposite-solid-end word with four-member runs on both signs through 36 cells. A 52-cell example requires a different move. These results await independent review. [Proof and scope](clustered-shifts.md) · [Exact window checks](check_clustered_shifts.py) · [Finite scan](check_four_run_scan.cpp)

At any two signed maximizing shifts, one mixture of exchanges at their two distances lowers both overlaps to first order by more than 1/32 of the peak per unit amplitude. If the maximizing distances fall in two sufficiently narrow intervals, a common mixture lowers the whole peak, even across arbitrarily long plateaus that pass the endpoint test. A first-order obstruction would have to use at least three distinct magnitudes. These results have exact integer certificates and await independent review. [Two-contact proof and worked partitions](two-active-distances.md) · [Verifier](check_two_active_distances.py) · [Certificate](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-36-minimum-overlap/two-active-distances.json)

Three distance exchanges also suffice when every maximizing magnitude lies within r of p, q or p+q and 1024(J+1)r is below the peak count, where J counts interior color changes. The proof first lowers three signed near-maximizing overlaps at once, then treats all contacts in the three groups. An explicit partition with four arbitrarily long plateaus passes the endpoint test and improves under such a mixture. The general case remains open and independent review is pending. [Three-distance proof and examples](three-related-distances.md) · [Exact verifier](check_related_distances.py) · [Certificate](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-36-minimum-overlap/related-distance-certificates.json.xz)

For **three arbitrary signed shifts** within 1/1024 of the peak in relative terms, one balanced transfer decreases all three to first order by more than 1/200 of the peak. This excludes finite attainment when all maximizing shifts have first-variation kernels close to three representatives. A span condition realizes the improvement by nonnegative distance exchanges. In a family with arbitrarily long ties that passes the endpoint test, a single distance works. Independent mathematical review is pending. [Three-shift theorem](three-signed-shifts.md) · [Exact checker](check_three_signed_shifts.py) · [Integer certificates](three-signed-shifts.json)

Ordinary distance exchanges lower the full peak if the maximizing magnitudes strictly below half the board lie in **two sufficiently narrow intervals**. All longer maximizing shifts are unrestricted. Any first-order obstruction must put more than two fifths of its mass at short shifts. An example with two separated short groups and a long plateau passes the endpoint test at every cell. These results await independent review. [Two-band theorem and example](two-short-bands.md) · [Prefix inequalities](prefix-imbalance.md) · [Exact replay](check_two_short_bands.py)

If the shorter maximizing magnitudes lie in an interval of width at most $`m/(16J+28)`$, where $`m`$ is the peak count and $`J`$ counts interior color changes, ordinary distance exchanges lower the entire peak. Here shorter means strictly below half the board. The remaining maximizing shifts can be arbitrarily numerous. A family with unbounded ties on both sides of this cutoff passes the endpoint test. [Conditional spread theorem and example](short-shift-dispersion.md) · [Integer checks](check_short_shift_dispersion.py)

The earlier distribution argument showed that any probability distribution on maximizing shifts that obstructs first-order descent must put more than 9/41 of its mass at distances below half the board. A paired exchange at a short distance and its complementary distance also forces a maximizing shift in an explicit intermediate range depending on the number of color changes. A uniform exchange combined with that pair lowers the full peak of a 32-cell word with five separated groups of maximizing magnitudes. One adjacent-cell exchange with a small endpoint correction strictly decreases the mean over every original real maximizing interval at once. A 40-cell example shows exactly where the resulting inequalities lose information. Independent review is pending. [Distribution theorem, examples and scope](shift-distribution.md) · [Exact checks](check_shift_distribution.py)

For opposite-colored end runs, an explicit test finds transfers between individual pairs of end cells that lower every positive maximizing shift at zero first-order cost on the negative shifts. When the test holds and the longest negative maximizing interval has width $`W`$, short exchanges through $`r`$ within the end runs and the selected transfers lower the full peak exactly for $`r>W/4`$. Strict first-order descent at every contact requires $`r>W/2`$ and is then achievable. The improved peak can be realized by ordinary nonnegative distance exchanges. Two 54-cell examples quantify the scope of the test. Independent review is pending. [Proof and examples](end-depths.md) · [Exact checks](check_end_depths.py)

A uniform exchange that weakly lowers every maximizing shift to first order can always be corrected at one distance to lower the full peak. A separate construction puts different distance exchanges on the middle and outer portions of every cell, preserving prescribed cell means and allowing strict second-order descent at isolated zero-slope contacts inside long original plateaus. On a 34-cell word a uniform allocation of the changes raises the overlap at shift −8 at every amplitude, while rearranging those same changes within cells lowers the full peak. An exact test in terms of the cells changed proves sharp support bounds for this word and the earlier 54-cell example. Independent review is pending. [Proofs and scope](cell-transfers.md) · [Exact replay](check_cell_transfers.py)

Distance exchanges on the two halves of a cell can also lower the full peak when consecutive maximizing shifts all have zero first variation. The proof covers runs of any length under explicit rank and signed-shift conditions. On a 34-cell word every symmetric change with the prescribed means raises the average overlap on each of three consecutive intervals, while a half-cell change with the same means lowers the normalized peak from 8/17 to 15/32. The argument identifies which entire intervals must remain flat to first order if the midpoint test fails. General finite nonattainment and independent mathematical review remain open. [Proof and scope](adjacent-contacts.md) · [Exact checks](check_adjacent_contacts.py)

A change of cell means can lower an entire tied interval at second order even when every weak first variation with those means vanishes on it. An exact half-cell criterion tests the mixed term. On a 34-cell word the resulting distance exchange lowers two opposite forced intervals and the full peak. Dilating the word gives arbitrarily long runs of tied shifts on both signs with the same property. A reciprocal-polynomial condition covers a further class of two-sided configurations. General finite nonattainment remains open. [Proof and scope](moving-cell-means.md) · [Exact checks](check_moving_means.py)

A scalar test chooses separate mixing rates on cells that agree with their mirror images and cells that differ. Whenever it passes, no finite partition attains the limiting minimum at that word. The proof covers paired runs of any length and gives sufficient conditions for an ordinary distance exchange. On a 30-cell partition the only feasible ratio leaves three consecutive ties on each sign. A half-cell exchange lowers them all. On a symmetric 28-cell word every nontrivial reflection mixture raises the peak, while distances 1 and 3 lower it. Independent review is pending. [Theorem and scope](reflection-rates.md) · [Exact checks](check_reflection_rates.py)

For an opposite-ended partition, a strictly inward native direction with nonpositive slopes can be refined to an ordinary distance exchange whenever its zero-slope magnitudes form a single paired run. The length is unrestricted. All paired maximizing runs qualify when every cell has an opposite-color neighbor within the shorter end-run length. Ordered exchanges from the two ends also handle several runs and a largest exceptional magnitude, even when the given mean raises a peak quadratically. A separate polynomial criterion applies after nonincreasing fractional means have been found. A centered 28-cell example fails the reflection-rate test. [Endpoint proof](endpoint-correlations.md) · [Exact checks](check_endpoint_correlations.py)

A separate global moment bound excludes every partition whose two colors have equal sums of positions and equal sums of squares, with a normalized peak of at least 0.3872. There is a quantitative gap even when the moments differ slightly. This comparison applies to arbitrary tied runs without assuming a weak mean direction. [Color-moment obstruction](color-moment-obstruction.md) · [Exact polynomial certificate](check_color_moment_obstruction.py)

When reflected end strips have complementary colors and the maximizing intervals also maximize on the opposite sign, ordinary exchanges lower the full peak exactly when their allowed range exceeds one quarter of the longest interval width, within the complementary strips. Strict first-order descent requires more than half that width. The strip colors can alternate and isolated contacts may occur on either sign. A separate curvature test uses the two overlap counts and the two same-color autocorrelations to handle arbitrary ends. On a 26-cell partition with six consecutive maxima on both signs, a single exchange at distance 3/2 lowers 6/13 to 146/325. Independent review is pending. [Proof and hypotheses](reflected-end-strips.md) · [Exact checks](check_reflected_ends.py)

Geometrically weighted distance exchanges lower arbitrarily long paired runs under a discounted endpoint balance condition. A separate inequality covers unequal endpoint moments and unpaired maximizing shifts. On a 52-cell palindrome the selected autocorrelation bends upward inside a run of six ties, yet an explicit ordinary exchange lowers 6/13 below 9/20. Every palindromic partition with at least three consecutive maximizing shifts through 56 cells admits ordinary descent. Of the 285,698 cases up to color exchange, 3,722 need a direction beyond the uniform-mixing test. An asymmetric 40-cell partition obstructs the entire geometric family at first order and admits a finite move from that family. General finite nonattainment and independent review remain open. [Proof and scope](geometric-exchanges.md) · [Exact checks](check_geometric_exchanges.py) · [Palindromic enumeration](check_geometric_scan.cpp)

A word with seventeen consecutive maximizing shifts resists every single ordinary geometric weighting on every uniform subdivision and at every feasible amplitude. Exchanging uniformly through distance nine lowers its peak on every grid. On a ten-shift partition all decreasing weights face positive first-order barriers at both color orientations, while two uniform ranges give a strict finite improvement. General finite attainment remains open. [Proof and scope](monotone-exchanges.md) · [Exact certificates](check_monotone_exchanges.py)

## The target and the choice of approach

Partition the first $`2n`$ integers equally into $`A,B`$. Minimize over partitions the largest multiplicity of a signed difference $`a-b`$ with $`a\in A,b\in B`$. The limit of this minimum divided by $`n`$ is the sharp asymptotic guarantee. Erdős posed the problem in 1955 and restated it in §18 on printed p. 231 of his 1961 paper. The limit exists. It equals the infimum of the peak cross-correlation of measurable complementary densities on a length-two interval, each of mass one, extended by zero outside it. White credits Moser and Murdeshwar with the function problem, and Swinnerton-Dyer with the equivalence proved in Haugland's work. White states the formulation in equations (1.1) and (2.1). [Erdős](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://doi.org/10.1006/jnth.1996.0064) · [White](https://arxiv.org/pdf/2201.05704)

Step profiles supply upper bounds. Even exact optimization on a fixed grid leaves open whether a finer profile improves it. Conversely, ruling out an entire family of perturbations can identify which cell means or shapes a search must change to make progress. The signed shifts and ties matter in both directions. Known constructions and lower bounds still give distinct values. [Bounds and certificates](https://teorth.github.io/optimizationproblems/constants/1b.html)

## A test on the parent grid

Use unit coarse cells, indexed from $`0`$ to $`N-1`$. Their heights $`0\le a_i\le 1`$ sum to $`N/2`$. Set $`b_i=1-a_i`$ on those cells and set both sequences to zero elsewhere. Write $`f,g`$ for the step functions with these heights and use the overlap $`C(x)=\int f(y)g(y+x)\,dy`$. The factor converting all overlaps here to the length-two normalization is $`2/N`$. Reflecting the shift exchanges the two signed-difference conventions and preserves the peak.

The overlap is affine between consecutive integral shifts. Define
```math
C_k=\sum_i a_i b_{i+k},\qquad
P=\max_k C_k,\qquad K=\{k:C_k=P\},\qquad
J=\{k:k,k+1\in K\},\qquad F=\{i:0\lt a_i\lt 1\}.
```
Here $`P>0`$ since the integral over all shifts is the product of the two positive masses. In particular $`\pm N`$ are outside $`K`$. For any vector $`v`$ supported on $`F`$, put
```math
B_k(v)=\sum_i(v_i b_{i+k}+a_i v_{i+k}),\qquad U_k(v)=B_{k+1}(v)-B_k(v).
```

**Criterion.** On each parent cell replace $`a_i`$ by $`a_i+e_i(u)`$, where $`0\le u\le1`$ is its internal coordinate, $`e_i(1-u)=-e_i(u)`$ almost everywhere, and the new height is in $`[0,1]`$. Use the complementary height for the other color. Some such change strictly lowers the peak if and only if both conditions hold.

1. For every $`k\in K`$ there are two indices $`i,i+k\in F`$ (the same index is allowed for $`k=0`$).
2. There is one real vector $`d`$ supported on $`F`$ such that $`U_k(d)\lt0`$ for every $`k\in J`$.

For nonempty $`J`$ the linear inequalities can equivalently be scaled to $`U_k(d)\le-1`$. If $`J`$ is empty, only the first test is needed. A successful test gives improvements arbitrarily small in supremum norm using at most six constant pieces per cell on a finite dyadic subdivision. Failure of either test excludes this entire class, even at large amplitude.

### Necessity

Write $`E_i(s)=\int_0^s e_i(u)\,du`$ and $`m_i=\int_0^1 u e_i(u)\,du`$. The detail has mean zero, vanishes in every saturated cell, and satisfies $`E_i(1-s)=E_i(s)`$. At integer shift $`k`$ the change in overlap is
```math
-\sum_i\int_0^1 e_i(u)e_{i+k}(u)\,du.
```
The terms linear in the details vanish. Strict improvement at each maximizing shift therefore requires a pair of fractional cells there. This aligned-shift cancellation is known for bisection and for projection onto cell means. [Sonny, §3.1](https://gocheckyourself.org/reports/gcy-p87-erdos36-upper-record-v1/) · [Zanghi, §8](https://www.benzanghi.com/blog/erdos-minimum-overlap-technical)

For shift $`k+s`$, $`0\le s\le1`$, cell $`i`$ meets cells $`i+k`$ and $`i+k+1`$. Integrating over the corresponding portions of the cell gives the linear change $`-U_k(E(s))`$. For example, the first portion contributes $`b_{i+k}E_i(1-s)+a_iE_{i+k}(s)`$. Its integral in $`s`$, together with that of the second portion, gives $`U_k(m)`$ since $`\int_0^1 E_i(s)\,ds=-m_i`$.

Upon integration over $`s`$, the quadratic terms use the integrals of $`e_i(u)e_j(v)`$ over the triangles $`u\lt v`$ and $`u>v`$ in the unit square. Reflection about its center interchanges the triangles and preserves this product. Their sum is zero by the two zero means, so each integral is zero. Thus the change in the *area* under the overlap on $`[k,k+1]`$ is exactly $`U_k(m)`$. A strict peak improvement lowers that area on every interval originally constant at $`P`$. The single vector $`m`$ satisfies the second condition.

### Sufficiency

Let $`p(u)=-1`$ on the first half of a cell and $`p(u)=1`$ on the second. Its primitive is $`-\min(s,1-s)`$. Write $`b^F_i=1`$ on $`F`$ and zero elsewhere. Use a power of two $`r\ge2`$ and set $`\delta=1/(2r^4)`$. On the four consecutive intervals of length $`\delta`$ centered as a group about $`1/2`$, give $`q_r`$ the values $`r^3,-r^3,r^3,-r^3`$ in order. Set it to zero outside these four intervals. Define
```math
h_i(u)=d_i p(u)+b^F_i q_r(u).
```
Both waveforms are odd about the midpoint. The integral of $`q_r`$ on each half vanishes, so $`\int p q_r=0`$. Its squared norm is $`4\delta r^6=2r^2`$. Its primitive $`Q_r(s)=\int_0^s q_r(u)\,du`$ has absolute value at most $`r^3\delta=1/(2r)`$ and vanishes off the middle half of the cell.

At aligned shift $`k`$ the sum of the inner products of the details equals
```math
\sum_i d_i d_{i+k}+2r^2\sum_i b^F_i b^F_{i+k}.
```
The second sum is positive for every $`k\in K`$. The display is therefore positive at all maximizing integer knots once $`r`$ is sufficiently large. The linear change in direction $`h`$ at $`k+s`$ equals
```math
\min(s,1-s)U_k(d)-Q_r(s)U_k(b^F).
```
For $`k\in J`$ the first term is negative throughout $`0\lt s\lt1`$. On the support of $`Q_r`$ the factor $`\min(s,1-s)`$ is at least $`1/4`$. Increasing $`r`$ if necessary makes the sum strictly negative throughout the interior of every maximizing interval. If there are no such intervals take $`d=0`$. Each $`h_i`$ has at most six constant pieces, with dyadic breakpoints common to all cells.

Finally use $`e_i=t h_i`$ with $`t>0`$ sufficiently small. All heights stay in the box because the nonzero details are on finitely many strictly fractional cells. The old maximizing integer knots improve quadratically. Each fine knot strictly inside an old maximizing interval improves to first order. Every other fine knot has positive slack before perturbation. There are finitely many knots, so one positive range of $`t`$ works for all, and affine interpolation controls every shift between knots. This proves the criterion.

## A worked example

On two cells take heights $`(2/3,1/3)`$. The signed integer overlaps at $`-1,0,1`$ are $`1/9,4/9,4/9`$. There is a whole interval of worst shifts from 0 to 1. Split the two cells into heights $`(1/2,5/6,1/6,1/2)`$. The two old maximizing knots now have overlaps $`7/18`$ and $`5/12`$. The new worst overlap is $`31/72`$ at both $`-1/2`$ and $`1/2`$. The global improvement is $`1/72`$. Ignoring the new half-shifts would overstate it. These toy profiles illustrate the test. [Exact checks](check_refinement.py)

## Independent cell shapes can succeed where any shared waveform fails

There is a distinction even on six parent cells. Take heights $`(0,2/3,2/3,1,2/3,0)`$, with fractional cells $`1,2,4`$ numbered from zero. The peak is $`11/9`$, attained at $`K=\{-3,-2,-1,1,2\}`$. The maximizing intervals start at $`-3,-2,1`$.

Suppose the changes on the fractional cells have the form $`v_i\phi(u)`$ for one shared, bounded, mean-zero waveform. Write their amplitudes as $`(x,y,z)`$. The three positive distances $`1,2,3`$ each arise from exactly one pair of fractional cells. The aligned-shift identity forces $`xy,yz,xz>0`$ for any strict improvement. All three amplitudes must have the same strict sign.

For a shared waveform, the integrand $`\phi(u)\phi(v)`$ is symmetric in its arguments. Both triangle integrals vanish because their sum is zero. The area change on every maximizing interval is therefore $`U_k(m)`$ as before, even if $`\phi`$ is asymmetric, with $`m_i=v_i\int_0^1u\phi(u)\,du`$. On the three fractional coordinates the rows of $`-3U_k`$ are
```math
\begin{pmatrix} -1&-5&0\\ -2&1&1\\ 1&1&4 \end{pmatrix}.
```
For a strict improvement every row applied to $`m`$ must be positive. The first and last rows rule out both possible common strict signs, and the zero first moment gives zero in all rows. Thus no admissible shared-waveform refinement lowers the peak, with any number of subcells or even a measurable waveform.

There is a four-way split that does lower it. On the three fractional cells in order set $`p=(-2,-1,1)`$ and $`q=(1,1,3)`$. Add $`(-p_i,-q_i,q_i,p_i)/27`$ to the four child heights of fractional cell $`i`$, indexing $`p,q`$ by that ordered list. All other heights stay fixed. The new peak is $`1781/1458=11/9-1/1458`$, attained at signed quarter-cell indices $`-12,7`$. These are exact maxima over the whole shift domain by affine interpolation and direct evaluation of the 47 nontrivial grid shifts. This proves a distinction between the two refinement classes at fixed cell means. [Rational calculation](check_refinement.py)

## What remains open

Arbitrary mean-preserving changes can have different, asymmetric details in different cells. For those changes define
```math
T_{ij}=\int_{0\lt u\lt v\lt1}e_i(u)e_j(v)\,du\,dv,\qquad
W_k=\sum_i T_{i,i+k}.
```
Integration over the two triangular regions gives the change of area on $`[k,k+1]`$ as $`U_k(m)+W_{k+1}-W_k`$. The two triangles for a fixed pair have opposite integrals by the zero means. The first uses offset $`k`$ and the second uses offset $`k+1`$, with a minus sign from the complementary color. The linear part follows by integrating $`e_i(u)b_j-a_i e_j(v)`$ over the triangles. The [asymmetric refinement note](asymmetric-refinement.md) constructs every skew matrix in these directions up to a common scaling and shows that an asymmetric split can lower every point of a plateau where the odd-refinement test fails. A general test for strict improvement at all shifts with arbitrary cell details remains open.

Allowing changes of all cell means leads to a different question. The [lag-band reduction](lag-bands.md) minimizes the largest interval average over every measurable profile. It gives a finite exact optimization at each fixed resolution, including a [sharp four-band calculation](four-bands.md). The exact value of the full constant and effective sharp bounds at higher band resolutions remain open directions here.

[Prior work, scope and review](review.md)
