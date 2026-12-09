# Transition counts and the minimum-overlap constant

Let $`f:[0,2]\to[0,1]`$ have integral one. Extend both colors by zero off the board and put $`C(t)=\int f(x)(1-f(x+t))\,dx`$ with the integral taken where both points are on the board. Write $`S_j=(T_\Delta*C)(j\Delta)`$, where $`T_\Delta(t)=(1-\lvert t\rvert/\Delta)_+/\Delta`$. The sharp Erdős guarantee is the infimum of $`\sup C`$ over these profiles. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

**Research theorem, independent review pending.** Every balanced profile has $`\sup C>0.380636249`$. In particular the limiting constant is at least 0.380636249, and some signed difference in every balanced partition of the first $`2N`$ integers has multiplicity at least $`\lceil0.380636249 N\rceil`$. The overlap of the partition's step profile interpolates between its grid counts divided by $`N`$. At trial peak 0.38063625 every possible profile on the 500-cell grid satisfies

```math
\frac{1199}{75000}< S_0 < \frac{1603}{100000},
\qquad \sum_{i=0}^{500}(\mathbb E Z_i)^2>475.455.
```

Here $`Z_i`$ is the spin mass on a randomly displaced cut cell in units of one cell. The grid describes averages of an arbitrary profile. A subsequent [first-difference estimate](spectral-recovery.md) excludes this entire trial peak in an argument awaiting independent review. The exact constant remains open. Samar's December 7 theorem gives 0.38063623. The new ingredient is an integer constraint on disagreement at different distances along the same profile. [Samar's primary theorem](https://github.com/jsamar/erdos36-lower-bound-lean4/tree/6cd32947f50778308988f564845b4fe4eabb715a) · [Exact checker](check_transition_counts.py)

## A sharp bound across spatial scales

Let a measurable color probability $`p:\mathbb R\to[0,1]`$ have constant binary tails outside a bounded interval. Set $`e=0`$ if the two tail colors agree and $`e=1`$ otherwise. For $`t>0`$ define the disagreement and its two averages by

```math
D(t)=\int_{\mathbb R}[p(x)(1-p(x+t))+(1-p(x))p(x+t)]\,dx,\quad
F(t)=\frac{2}{t^2}\int_0^t D(u)\,du,\quad
B(d)=\frac{6}{d^3}\int_0^d(d-u)D(u)\,du .
```

Fix $`d>0`$. Let $`q`$ be the largest integer of parity $`e`$ at most $`B(d)`$, and put $`x=1-((q+2-B(d))/2)^{1/3}`$. Then for all $`t\ge d`$,

```math
D(t)\le qt+2dx .
\tag{1}
```

For the first positive tent average there is also the bound

```math
\int_0^2(1-\lvert y-1\rvert)D(d\,y)\,dy
\le d(q+2x-x^3/3).
\tag{2}
```

Both right sides, viewed as functions of the budget $`B(d)`$, are nondecreasing, including at changes of $`q`$.

**Two independent lattices.** Sample the colors along $`U+t\mathbb Z`$ for uniform $`U\in[0,t]`$, using independent Bernoulli draws at the sampled sites. The number $`K`$ of color changes is finite, has parity $`e`$, and has mean $`m=D(t)/t`$ by integration over the origin of the lattice. Take a second independent copy. Their union refines either ordered list of samples and contains at least $`\max(K,K')`$ changes. The gap from a point of either lattice to the next point in the union is uniform on $`[0,t]`$. Indeed the relative phase is uniform and independent of the first lattice origin. Averaging the disagreements for the two gaps in each period gives $`F(t)`$ for the expected number of changes in the union.

Write $`m=k+r`$ with $`k`$ of parity $`e`$ and $`0\le r<2`$. Among variables on this parity lattice with mean $`m`$, the distribution on $`k,k+2`$ minimizes the expectation of each convex function. The affine line between its values at those adjacent nodes lies below the convex function at every lattice node. Apply this fact separately to the two arguments of the maximum using independence. Two such two-point variables have expected maximum $`m+r(2-r)/2`$. Consequently

```math
F(t)\ge m+\tfrac12r(2-r).
\tag{3}
```

In particular $`F(t)\ge m\ge e`$. Since $`t F'(t)=2(m-F(t))`$ almost everywhere, $`F`$ is nonincreasing. Also $`B(d)=3d^{-3}\int_0^d s^2F(s)\,ds\ge F(d)`$. All these integrals exist even for profiles of infinite variation. Local absolute continuity away from zero follows from the integral defining $`F`$.

**Comparison at earlier distances.** When $`q<F(t)<q+2`$, (3) gives $`m\le q+2-\sqrt{2(q+2-F(t))}`$. This also holds when $`m\le q`$. Set $`g(t)=\sqrt{(q+2-F(t))/2}`$. The derivative identity gives $`tF'(t)\le-4g(t)(1-g(t))`$. Thus $`a(t)=t(1-g(t))`$ is nonincreasing throughout that open range.

If $`F(d)\le q`$, then $`D(t)\le qt`$ for $`t\ge d`$. Otherwise $`q<F(d)<q+2`$. Put $`a=a(d)`$. For $`0<s\le d`$ the preceding monotonicity gives
$`F(s)\ge q+2-2(1-a/s)_+^2`$. This holds as well wherever $`F(s)\ge q+2`$. Integration yields $`B(d)\ge q+2-2(1-a/d)^3`$, so $`a\le dx`$. For later distances in the open range we get $`m\le q+2a(t)/t\le q+2dx/t`$. At and beyond a crossing below $`q`$ we already have $`m\le q`$. This proves (1), and the same comparison gives $`F(d)\le q+4x-2x^2`$.

For the lower half of the tent in (2), $`\int_0^1 yD(d\,y)\,dy=dF(d)/2-dB(d)/6`$. For the upper half integrate (1) against $`2-y`$ over $`[1,2]`$. Substituting $`B(d)=q+6x-6x^2+2x^3`$ proves (2). To see sharpness, take a binary profile with $`q`$ widely separated jumps and a further isolated interval of the opposite color of length $`dx`$. Arrange that all gaps except this interval exceed every tested distance. Then $`D(t)=qt+2\min(t,dx)`$ in that range, giving equality in both bounds. This example concerns the scale inequality on the line.

## Using the source certificate on a finite board

Write $`n=500`$, $`\Delta=2/n`$, $`s=S_0`$ and let $`Z_i`$ and $`c_i`$ be the scaled spin mass and length of cut cell $`i`$. Write $`D_i=\mathbb E(c_i^2-Z_i^2)`$. The coincident-cell identity gives $`\sum D_i=2ns`$. Reflection makes the physical first moment $`h=-\int_0^2(y-1)(2f(y)-1)\,dy`$ nonnegative. Eighteen intervals of Samar's earlier v4 cover have floors exceeding 0.3806376225. It suffices to handle $`0\le h\le3/8000`$, exactly the first interval of the December 7 certificate. [Earlier 19-interval certificate](https://github.com/jsamar/erdos-min-overlap-record/tree/82613bdc4a0e85db099864fa772aac2811fbbe6d/c1b_lower_v4_joint) · [December 7 leaf data](https://github.com/jsamar/erdos36-lower-bound-lean4/blob/6cd32947f50778308988f564845b4fe4eabb715a/Erdos36LowerBound/Certs/Leaf0Data.lean)

In the integer units of the December 7 leaf let $`\mu_j,\lambda_i,\alpha,\theta`$ be the lag, diagonal, variance and threshold coefficients. Let $`N_+=\sum_j(\mu_j)_+`$, $`m_j=(\min(\mu_j,\mu_{-j}))_+`$ and $`\nu=(-\mu_0)_+`$. Both outermost lag weights are negative here. Let $`b`$ denote the smaller unnormalized scalar endpoint **before** the diagonal and lag recoveries. Precisely, divide the source integer `baseNum` by $`48n^2`$ and add the smaller of $`(\beta h-\alpha h^2)/4`$ at the two endpoints. With $`X`$ the sum of the original `xLags` weights, $`b/(N_+-2X)`$ lies between 0.3806362324168986 and 0.3806362324168987. This unrounded source value is already implicit in Samar's certificate. [Scalar definitions](https://github.com/jsamar/erdos36-lower-bound-lean4/blob/6cd32947f50778308988f564845b4fe4eabb715a/Erdos36LowerBound/CertKernel.lean#L659) · [Source soundness calculation](https://github.com/jsamar/erdos36-lower-bound-lean4/blob/6cd32947f50778308988f564845b4fe4eabb715a/Erdos36LowerBound/PureHSoundness.lean#L5723)

The signed inequality, retaining the end-pair row of weight $`w=12596527`$, reads

```math
4\sum_j\mu_j S_j \ge
4b+\alpha G+\sum_i\lambda_i D_i+w\,\mathbb E(c_0c_n-Z_0 Z_n).
\tag{4}
```

To obtain (4), retain the full lag sum before the source bounds it by the peak. Divide the source integrated quadratic identity by $`48n^4`$. The lag products contribute $`4\sum\mu_jS_j`$, and replacing each $`\mathbb E Z_i^2`$ by $`\mathbb E c_i^2-D_i`$ retains the displayed diagonal term. The row `.bnd true 0 500 (-1 : Int) 12596527` contributes the product correction shown, with $`\mathbb E c_0c_n=1/6`$ already accounted for in `cutCost6`. The positive semidefinite quadratic and all the remaining cut slacks are nonnegative. The physical-moment term is bounded below by its smaller endpoint by concavity.

These polynomial identities apply to measurable profiles. Alternatively, round the cumulative color mass on each successive $`1/M`$ grid boundary down to a multiple of $`1/M`$. Adjacent increments are zero or $`1/M`$, and the final mass is exactly one. The primitives of the resulting balanced binary profiles converge uniformly to that of $`f`$. Thus all cut-cell masses converge uniformly in phase, and their integrated polynomials, tent overlaps and first moments converge. Apply this to the source polynomial before its interval endpoint and peak estimates. No convergence of the unsmoothed peaks is needed.

In (4), $`G`$ denotes the reduction in the source variance allowance. The source allows variance $`2z/(3n^2)`$ for the first-moment estimator, with $`z=1-\mathbb E[(Z_0+Z_n)^2+\sum_{i=1}^{n-1}Z_i^2]/n`$. Uyar proved the bound $`z^2/(3n^2)`$. Here $`2s\le z\le1`$, since $`z=2s+(1/3-2\mathbb E Z_0Z_n)/n`$. We may therefore use $`G=2s(2-2s)/(3n^2)`$ or drop this recovery. [Uyar's primary proof](https://github.com/aliuyar1234/verified-math-bounds/blob/88501d78ed35ec76f3cc6642a5d8820a95585bd0/124-erdos-minimum-overlap/PAPER.tex) · [Source variance normalization](https://github.com/jsamar/erdos36-lower-bound-lean4/blob/6cd32947f50778308988f564845b4fe4eabb715a/Erdos36LowerBound/RandomOffset.lean)

**End colors and the extension budget.** Suppose the peak is at most $`P_1=0.38063625`$. The original paired weights $`x_j`$ satisfy $`0\le x_j\le m_j`$ and $`6\sum jx_j\le n\theta/2+\nu`$. Apply the known bound $`S_j+S_{-j}\le6js`$ and $`\lambda_i\ge\theta`$ in (4). One obtains

```math
\sum_i(\lambda_i-\theta)D_i+w\,\mathbb E(c_0c_n-Z_0Z_n)
 \le K=4[(N_+-2X)P_1-b].
\tag{5}
```

On each terminal unit cell choose its majority color. If $`A(v)`$ is the spin integral of a whole unit cell sliding inward from that end, $`\lvert A(v)-A(0)\rvert\le2v`$. The area of the triangle under $`1-\lvert A(v)\rvert`$ gives $`D_1\ge(1-\lvert A(0)\rvert)^2/4`$ on the left, and the reflected bound on the right. Thus the minority masses $`M_L,M_R`$ in cell units are each at most $`\sqrt{K/(\lambda_1-\theta)}<1/20`$. With opposite majority signs, expanding each end spin as its signed capacity minus twice its signed minority mass and using $`\mathbb E c_i=1/2`$ at the tips gives $`\mathbb E(c_0c_n-Z_0Z_n)\ge1/3-M_L-M_R`$. This contradicts (5). Both tails may be extended by the same majority color. [Flash631's lag inequality](https://github.com/flash631/unsolved-science/blob/83d2c4fc87114209e88684c0e25f2a7adbd0f649/submissions/solutions/MATH-10332/artifacts/flash631-continuum-lower/README.md#L65)

For this extension the line disagreement $`D(t)`$ dominates $`C(t)+C(-t)`$ for $`0\le t\le2`$. In cell units let $`r_L(u),r_R(u)`$ be the two minority densities at inward distance $`0\le u\le1`$. Direct integration of the missing boundary strips gives

```math
B(\Delta)=3ns+3\int_0^1(1-u)^2[r_L(u)+r_R(u)]\,du < 3ns+1/50.
\tag{6}
```

Indeed for either tip let $`V(c)=\int_0^c r(u)\,du`$ and $`M=V(1)`$. Its deficit is $`4\int_0^1(c-V(c))V(c)\,dc`$. Integrating the $`cV`$ term and using $`V^2\le M V`$ gives a lower bound $`(2-4M)\int_0^1(1-u)^2r(u)\,du`$, since $`1-u^2\ge1-u\ge(1-u)^2`$. By (5) the correction to $`3ns`$ is at most $`5K/[3(\lambda_0-\theta)]<1/50`$.

## Excluding the lower peak

Let $`P=0.380636249`$ and suppose the peak is at most $`P`$. Write $`\lambda_*=\min_i\lambda_i`$. Retaining the first lag pair in (4) gives the necessary upper bound zero on the normalized residual

```math
R(P,s)=\frac{b-N_+P+\alpha G/4+n\lambda_*s/2+\nu s+
                  m_1(2P-6s)}{N_+}.
\tag{7}
```

Every additional lag shortfall increases the left side of this constraint. On each interval the displayed residual is concave in $`s`$, so its minimum occurs at an endpoint. Set $`l=(24-1/50)/(3n)=1199/75000`$. If $`s\le l`$, (6) gives $`B(\Delta)<24`$. The even-tail bound (1) then gives $`D(\Delta y)\le\Delta(22y+2)`$ for $`8\le y\le33/4`$. The ninth tent has mass $`1/32`$ there. On its whole support the original symmetric disagreement is at most $`2P`$. The ninth pair therefore adds at least

```math
\frac{m_9}{32N_+}\left[2P-\Delta(22\cdot33/4+2)\right].
\tag{8}
```

The checker verifies (7) with (8) at $`0,l`$, and (7) alone at $`l,0.381`$. The least normalized residual exceeds $`1.9\cdot10^{-10}`$. Since $`0\le s\le P`$, the assumed peak is impossible.

**The next trial.** With $`P=P_1`$, the same low interval is excluded by (8). On $`[0.0172,0.381]`$, (7) alone is positive. For $`0.01603\le s\le0.0172`$, use the upper budget $`3ns+1/50=24+6x-6x^2+2x^3`$ in (2). Its even integer part is 24, and $`x\ge13/1200`$. The first-pair recovery beyond (7) is at least $`m_1\Delta[p(x)-1/50]/N_+`$, where $`p(x)=4x-6x^2+7x^3/3`$. Its derivative $`4-12x+7x^2`$ changes sign only once on $`[0,1]`$, from positive to negative. Thus the smaller of $`p(13/1200),p(1)`$ is a uniform lower bound. The three interval checks have least normalized residual greater than $`4.6\cdot10^{-10}`$. This leaves the stated open interval for $`s`$. The mean-norm bound follows from $`\sum(\mathbb E Z_i)^2\ge n-1/2-3ns`$. [Reviewed mean-norm inequality](window-moments.md#the-central-overlap-constrains-the-fixed-mean-vector)

## Checks and status

Run the command below with the unmodified `Leaf0Data.lean` from Samar's December 7 commit and the v4 directory containing `cert_global_pure_h_v4.json` and its two Python verifiers. It checks their hashes, reads the certified coefficients, and replays the original 19 intervals. The December 7 positive semidefinite and cut certificates are cited mathematical inputs. Their Lean kernel build is separate from this Python replay.

```bash
python3 -I -O -B check_transition_counts.py /path/to/Leaf0Data.lean /path/to/c1b_lower_v4_joint
```

The checker also integrates 2,592 step-profile comparisons at rational distances and reproduces 36 equality cases. As a rejection control, all same-grid scalar lag recoveries without (1) still admit the central overlap $`P/27`$ at the claimed peak. The transition-count argument alone leaves a surviving parameter interval at the higher trial peak. The new bound and scale inequalities have a written argument and rational author checks. Independent review is pending. [Exact checker](check_transition_counts.py) · [Campaign audit](review.md)
