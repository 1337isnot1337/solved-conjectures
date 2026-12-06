# Fourth moments exclude three published mixtures in a finite continuum relaxation

The [central-mass theorem](central-mass.md) restricts near-minimizers of Erdős #36 to one orientation of the colors. On its own it leaves a known barrier for lower bounds intact. All 91 even profiles in Sonny's explicit mixture can be oriented to satisfy the new restriction while keeping their signed overlap functions unchanged. Their mean overlap has peak below $`0.3806434808813632`$. The same central-mass observation holds for the two more constrained mixtures in the source. A fourth-degree polynomial inequality on deterministic cell means excludes **each of these three particular distributions** at peak cap $`191/500`$. The inequality is necessary for arbitrary measurable profiles in the original continuum problem. [Sonny's primary report, section 3.1](https://gocheckyourself.org/reports/gcy-p84-erdos36-lower-and-sdp-walls-v1/)

## A finite inequality for every profile below a cap

Use the notation of [consecutive lag sums](coarse-lag-sums.md). For $`N`$ ordinary cells of width $`h=2/N`$, write $`a_i`$ for the first-color cell means and put
```math
V_j=h\sum_{0\le i,i+j\lt N}a_i(1-a_{i+j}),\qquad
P_{p,q}(a)=\frac1{q-p+2}\sum_{j=p}^q V_j,\qquad 1-N\le p\le q\le N-1 .
```
Every profile with these means satisfies $`0\le P_{p,q}(a)\le\Omega(f)`$. Indeed $`h\sum_{j=p}^q V_j`$ is the product mass of pairs in the specified cell offsets, and their physical lags all belong to an interval of length $`h(q-p+2)`$.

Consequently if a probability measure on profiles is supported on $`\Omega(f)\le U`$, its cell means obey
```math
\mathbb E_\nu[P_{p,q}(a)^2]\le U\,\mathbb E_\nu[P_{p,q}(a)]
```
for each fixed run. This is a linear constraint on the moments of the cell means through degree four. It follows by multiplication of nonnegative quantities **for the same profile** before averaging over profiles. The cell means already integrate out the within-cell coordinates. The square is a product of two ordinary numbers, so the inequality uses no single-offset quadrature approximation or identification of a random square with the square of an expectation.

## A test on published barriers

The three source files encode even, balanced step profiles on $`n=192`$ cells and rational mixture weights. Each atom in each file has central mass differing from one half by more than $`9/50`$. Exchanging the colors changes the sign of that excess. For an even profile the signed overlap is even, so exchanging colors preserves it at every lag. Thus choosing the center-heavy version of each atom preserves the mean overlap curve and imposes the central-mass requirement on every atom. This assertion concerns those curves. Atomic sign changes can affect signed linear moment targets in a separately constrained problem.

Take $`N=16n=3072`$ and split each original cell uniformly, retaining its height. Write $`v_j`$ for the original-grid knot overlap and take the 33 fine knots from $`16k-16`$ to $`16k+16`$. Between original knots the step-profile overlap is affine. Summing the two arithmetic progressions gives exactly
```math
P_{16k-16,16k+16}=\frac{17v_{k-1}+32v_k+17v_{k+1}}{68}.
```
The denominator includes the extra band width from the containment proof. With $`P`$ given by this single run, the exact ratios are as follows.

| Published mixture | Atoms | Coarse lag $`k`$ | Strict interval for $`\mathbb E[P^2]/\mathbb E[P]`$ |
| --- | ---: | ---: | --- |
| Purely even | 91 | 13 | $`(0.386100,0.386101)`$ |
| Three prescribed moments | 85 | 11 | $`(0.387518,0.387519)`$ |
| Four prescribed moments | 86 | 11 | $`(0.391375,0.391376)`$ |

Each ratio exceeds $`0.382`$, so even one of the fourth-moment inequalities excludes its corresponding explicit mixture. The primary source already computes larger ratios at individual step-grid lags and labels them discrete diagnostics. Here $`P`$ is a quadratic in the means of *any* continuum profile, and the containment proof gives it the required relation to the continuum cap. The calculation does not exclude other distributions or establish a new global numerical lower bound.

## One polynomial rules out every reweighting of the published atoms

On $`N=256\cdot192=49152`$ cells take the run $`P_k=P_{256k-96,256k+96}`$, and let $`U=191/500`$. There is one list of 51 nonnegative integer weights $`w_k`$ for which
```math
S(a)=\frac{\sum_k w_k P_k(a)(P_k(a)-U)}{\sum_k w_k}
>\frac1{5000}
```
at **every one of the 262 listed atoms** on the finer grid. The same holds for each complement by evenness. Any probability distribution supported on their union consequently has strictly positive expectation of $`S`$. Every distribution obeying the 51 necessary fourth-moment constraints at this cap would give nonpositive expectation. The obstruction therefore applies to all reweightings and mixtures between the three atom lists.

For a grid step atom, an interval of radius $`r\le s`$ around fine knot $`sk`$ on a subdivision by $`s`$ has value
```math
P_{sk-r,sk+r}=
\frac{(2r+1)v_k+\tfrac{r(r+1)}{2s}(v_{k-1}+v_{k+1}-2v_k)}{2r+2}.
```
This follows by summing the affine interpolants on both sides. The [integer weights and verifier](check_mixed_lags.py) use $`(s,r)=(256,96)`$ to evaluate the polynomial on these atoms without materializing the fine grid. A floating-point linear program suggested weights, which were rounded and checked at each input with rational arithmetic. The $`P_k`$ for arbitrary continuum profiles still use all of their actual fine cell means. The result excludes a particular finite support as a witness for a moment relaxation. Finding an inequality that works for all feasible means at a cap below the unrestricted infimum remains open.

There is an explicit limit to these 51 windows. Project Haugland's 51-cell construction to its means on the $`N=49152`$ grid and call the resulting step profile $`\bar f`$. A jump of size $`d`$ at fraction $`t`$ of a fine cell contributes $`2(2/N)t(1-t)\lvert d\rvert\le\lvert d\rvert/N`$ to $`\lVert f-\bar f\rVert_1`$. There are at most 50 interior jumps, each of size at most one, and no fine cell contains two. Hence the norm is at most $`50/N`$. The difference has zero integral, so testing it against any function taking values in $`[0,1]`$ costs at most half this norm. Replacing the two colors in turn increases the peak by at most $`\lVert f-\bar f\rVert_1`$. Haugland's peak is below $`0.380927`$. Each run of 193 knots of the projected profile therefore has
```math
P\le \frac{193}{194}\left(0.380927+\frac{50}{49152}\right)
=\frac{28306652449}{74496000000}\lt0.38 .
```
Thus the point mass on these means passes **all** 193-knot constraints at cap $`0.38`$, even with arbitrary moment order. The finite windows can all have a cap strictly below the actual peak. Longer runs, other resolutions or additional constraints are needed to compete with the unrestricted lower bounds. [Haugland's construction](https://arxiv.org/html/1609.08000)

## Increasing the order recovers the unrestricted constant

Let $`D_N=\min_a\max_{p,q}P_{p,q}(a)`$. For integer $`r\ge1`$, let $`H_{N,r}`$ be the infimum of the caps $`U\ge0`$ for which some probability measure on the balanced cell-mean box obeys, for every run,
```math
\mathbb E[P_{p,q}^r]\le U\mathbb E[P_{p,q}^{\,r-1}].
```
The zero power is one. There are $`J=N(2N-1)`$ runs. Then
```math
D_N J^{-1/r}\le H_{N,r}\le D_N .
```
Concentrating the measure at a minimizer of $`D_N`$ proves the upper bound. For the lower bound, Hölder's inequality gives $`\mathbb E[P^{r-1}]\le(\mathbb E[P^r])^{(r-1)/r}`$ for $`r>1`$. Thus each $`\mathbb E[P^r]\le U^r`$, also for $`r=1`$ by definition. At each vector of means at least one run has value at least $`D_N`$. Integrating yields $`D_N^r\le\sum_{p,q}\mathbb E[P_{p,q}^r]\le J U^r`$.

The [consecutive-sums error estimate](coarse-lag-sums.md) now shows $`H_{N,r}\to\mu`$ whenever $`N\to\infty`$ and $`r/\log N\to\infty`$. For fixed cap and order the constraints are linear in moments through degree $`2r`$. This conclusion uses moments of **actual probability measures** on the balanced box. A truncated positive semidefinite matrix by itself need not be such a moment sequence.

There is also a positivity test for ruling out a given cap. The attainable expectation vectors form the convex hull of the compact image $`a\mapsto(P_{p,q}^r-U P_{p,q}^{r-1})_{p,q}`$. If this hull misses the closed nonpositive orthant, strict separation gives nonnegative weights summing to one whose weighted polynomial is strictly positive throughout the balanced box. Conversely such weights exclude that cap. The three explicit violations above diagnose individual measures. They do not furnish separating weights valid for every vector of means at the same cap.

## Reproduction

Run `python3 check_mixed_lags.py /path/to/data` with the `data` directory for report `gcy-p84-erdos36-lower-and-sdp-walls-v1` at upstream commit `b6e8efbf82057b813a8c8304c2b886237defc943`. The checker pins the three JSON files by SHA-256, verifies the mass, symmetry convention and positive rational weights, computes the 33-knot sum two ways, and compares the ratios to the tabulated rational endpoints. The profiles and mixture weights are Sonny's. This calculation and the continuum moment argument await independent mathematical review. [Exact checker](check_mixed_lags.py) · [Primary data files](https://github.com/SonnyChecksIn/GoCheckYourself-Releases/tree/b6e8efbf82057b813a8c8304c2b886237defc943/releases/gcy-p84-erdos36-lower-and-sdp-walls-v1/gcy-p84-erdos36-lower-and-sdp-walls-v1/data)
