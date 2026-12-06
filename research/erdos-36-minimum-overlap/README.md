# Which changes inside a grid cell can lower its worst overlap?

Research checkpoint for [Erdős problem 36](https://www.erdosproblems.com/36), December 6, 2026. The exact minimum-overlap constant remains open. This note gives a test for improving a *given* grid profile. It applies to bounded changes of arbitrary shape that preserve the mean in each cell and are odd about that cell's midpoint. Each cell may have its own shape. The test uses only the original grid, including when a peak extends across an entire interval of shifts.

A sharp bound on the distribution of the random-grid first moment gives an unrestricted lower bound of **0.380635951008**. The proof reuses Samar’s 19 certified matrices. All 11 new rational endpoint checks pass on the binding interval, and a periodic profile attains the moment inequality. A profile with peak at most 0.380636 must be within $`L^1`$ distance 107/1500 of a balanced 500-bin coloring with at most 44 circular runs. Independent mathematical review is pending. [Proof, equality cases and replay](offset-moment.md)

A balanced assignment saturates all 17,905 cut inequalities of the binding matrix at one prescribed grid displacement. A half-cell shift couples two grids of the same profile. On these two grids 29 selected inequalities cannot all be tight. [Two-displacement proof and exact check](paired-offsets.md)

At trial peak 0.380636 the two ends must be almost entirely the same color, the center almost entirely the opposite color, and every finite binary step profile must have at least 20 interior jumps. These conditions also constrain the cumulative mass under reflection. [Proof and exact matrix replay](profile-rigidity.md)

The [asymmetric refinement](asymmetric-refinement.md) gives a twelve-cell example beyond this test and characterizes when all active integer shifts and plateau averages can be lowered together. For the unrestricted problem, [finite lag averages](lag-bands.md) give a convergent sequence of lower bounds. The first [four-band minimum and its equality cases](four-bands.md) can be determined exactly. An [eight-band trial profile](eight-bands.md) and the [sharp constraints for two cells](two-cell-inequalities.md) address the next level.

Any profile whose peak is at most $`191/500=0.382`$ puts **more than nine sixteenths of one color in the middle half**. Consequently the search for the unrestricted infimum can be restricted to that class after choosing the color. The proof bounds the actual binned statistic in earlier finite matrices at every displacement. A separate integer certificate using only eight band averages gives $`44/125\le L_4\le(148-3\sqrt{11})/392`$. A finite optimization using only consecutive sums of cell-pair masses converges to the full constant. These extensions have author checks and await independent mathematical review. [Central-mass restriction](central-mass.md) · [Eight-band certificates](uniform-eight-bands.md) · [Consecutive lag sums](coarse-lag-sums.md)

A necessary fourth-moment inequality excludes all reweightings of the 262 profiles in three published examples that limit linear lower bounds. One rational weighted polynomial separates their union. Higher moments of the same lag sums give a convergent family of lower bounds. [Mixtures, certificate and scope](mixed-lag-moments.md)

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
