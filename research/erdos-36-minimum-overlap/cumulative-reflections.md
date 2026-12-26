# Tied intervals when the cumulative color difference keeps one sign

**Conditional partial result for Erdős #36. Independent mathematical review pending.** We construct one correction that works on all the specified maximizing intervals, even if the individual pairs of cells that disagree with their reflections have both orientations. The previous [ordered-halves theorem](ordered-halves.md) required all those pairs to have the same color on the left. Here the main condition is on **running totals** from the two ends. We also restrict where the negative tied intervals can occur if the totals become equal again.

A strictly inward weak first move still has to be found. Ordinary distance exchanges require the indicated linear span conditions. We do not settle finite attainment or determine the minimum overlap.

## The test

Take a balanced red indicator $`a`$ on $`L=2n`$ unit cells numbered from zero. Write $`b`$ for its blue complement, both extended by zero. Put
```math
\begin{aligned}
 C(k)&=\sum_i a_i b_{i+k},\quad m=\max_k C(k),\quad M=m/n,\quad K=\{k:C(k)=m\},
 \\ B_d(k)&=\sum_i d_i(b_{i+k}-a_{i-k}),\quad \sigma=b-a,\quad v_i=a_i-a_{L-1-i},
 \\ H_k(i)&=b_{i+k+1}-b_{i+k}+a_{i-k-1}-a_{i-k}.
\end{aligned}
```
Between integers use linear interpolation for $`C`$. On the rescaled board $`[-1,1]`$, write $`a(t)`$ for the same word with cells of width $`1/n`$. Use
```math
 V(y)=a(-y)-a(y),\qquad Q(t)=\int_t^1 V(y)\,dy\qquad(0\le t\le1).
```
The difference between the red masses in the first and last $`r`$ units is $`Q(1-r)`$. In particular with $`q=|1-x|`$, $`r=1-q`$ and $`0\le x\le2`$,
```math
 P(x)=\frac{C(nx)-C(-nx)}{n}=Q(q)
```
by cancellation of the red autocorrelations.

Assume, after reflection if needed,
```math
 0.3806\le M\le0.380857,\qquad Q\ge0,\qquad
 \int_0^1 Q(t)\,dt\le A=0.00282 .
\tag{1}
```
The last integral is $`\int_0^1 yV(y)\,dy`$, the negative of the signed first moment on the board. Also assume the [24 cosine intervals](check_ordered_halves.py) used in the [moment test](ordered-halves.md#a-test-using-only-moments). For one common $`\eta=\pm1`$ put $`f(t)=\eta(a(t)+a(-t)-1)/2`$ on $`[0,1]`$. The quantities tested against the listed integer intervals are $`10^4\int_0^1 f(t)\cos(\ell\pi t/2)\,dt`$ for $`1\le\ell\le24`$. These are explicit hypotheses. Applying the moment estimates to an unknown minimizer relies on [Ercan v1, Theorem 1.2](https://hexagonmath.org/pdf/2612.07534v1#page=3).

Select any collection $`E`$ of edges $`[k,k+1]`$ with $`k,k+1\in K`$. Define two numbers.

* $`\alpha`$ is the number of initial pairs of cells agreeing with their reflections, divided by $`n`$, up to a maximum of one. Thus $`Q(y)=0`$ for $`y\ge1-\alpha`$.
* $`\rho`$ is the largest $`r=1-|1-x|`$ on the selected **negative** edges, where $`x`$ is the magnitude of the lag divided by $`n`$. Set $`\rho=0`$ if there is no such edge.

**Theorem.** If any row of the table below satisfies $`500\alpha\ge l`$ and $`500\rho\le h`$, the vector constructed below satisfies
```math
 H_k\cdot u\lt-0.00004\qquad([k,k+1]\in E).
\tag{2}
```
In particular this holds under any one of the following conditions.

* The running difference is strictly positive for $`\alpha\lt r\le1`$. Then $`\rho\le\alpha`$, since negative contacts require $`P(x)=0`$. Isolated zeros after $`\alpha`$ are harmless as well.
* $`\rho\le0.74`$, with no restriction on where the first disagreement occurs.
* $`\alpha\ge0.8`$, with no restriction on returns to zero.

For the first case the distinction from pointwise ordering is illustrated by successive nonzero differences $`+1,+1,-1,+1`$ from the left. The running total stays positive after the first change. The argument permits arbitrarily many changes of direction. The other hypotheses still apply.

## What this proves about distance exchanges

Suppose a real vector $`d`$ satisfies
```math
 \sum_i d_i=0,\qquad \sigma_i d_i>0\quad(0\le i\lt L),\qquad B_d(k)\le0\quad(k\in K).
\tag{3}
```
Use just the edges on which both endpoint slopes are zero. If the test passes, the [pulse argument](mirror-paths.md#getting-strict-descent-at-the-integers-as-well) gives a balanced fractional profile with peak strictly below $`m`$. This excludes finite attainment at the word by the continuous formulation. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

More precisely, let $`F_s(i)=a_{i+s}-a_i`$ for two on-board indices and zero otherwise. Write $`V_s=F_s+F_{-s}`$, $`D_s=F_s-F_{-s}`$ and use their real spans $`S,O`$, respectively, at positive integer distances less than $`L`$. Write $`H`$ for the matrix of selected rows. If
```math
 d\in S,\qquad Hu\in HO ,
\tag{4}
```
an ordinary nonnegative combination of distance exchanges on a subdivision of the original word lowers the full peak. In fact take a preimage in $`O`$ in (2) and apply the [forward-exchange criterion (5)](forward-exchanges.md#linear-tests-giving-ordinary-exchanges). Its support requirement holds since every cell moves in (3). Neither endpoint coverage nor a bound on the lengths of the tied runs is needed.

If the test applies with **all** maximizing edges, (2) also excludes a probability on them with average row zero. By the [separation argument](mirror-paths.md#necessary-flow-for-a-finite-minimizer), a finite minimizer in this class would have to admit the strict color comparison on the native contacts.

## A four-frequency bound for large shifts

We will use $`x\lt1.175`$ at every contact. This is a separate consequence of four of the cosine intervals and a local integral. It strengthens the earlier cutoff of $`1.22`$ under (1).

Let $`s=0.175`$, $`h_0=1_{[0,s)}`$, $`R(y)=\min(1,\max(0,(y-0.12)/0.17))`$ and $`B=\int_{0.12}^{0.29}Q(t)\,dt`$. In this paragraph unspecified integrals are over $`[0,1]`$. For $`x\ge1+s`$ the positive overlap uses only red mass to the left of $`-s`$ and blue mass to the right of $`s`$. At a negative shift interchange the two sides. Taking the smaller mass gives
```math
 C(\pm nx)/n\le(1-s)/2-\left|\int_0^s f\right|\ \pm Q(s)/2
 \le(1-s)/2-\int h_0 f\ \pm Q(s)/2 .
```
Fubini gives $`\int R V=B/0.17`$. Put $`c_j(y)=\cos(j\pi y/2)`$ and
```math
 p=(-365-613c_3-346c_6-106c_9+8c_{15})/1000 .
```
The pointwise inequality $`2|f|+|V|\le1`$ bounds the residuals in $`-(h_0+p)f\pm(1-h_0-R)V/2`$ by half the larger absolute coefficient. Hence
```math
 C(\pm nx)/n\le\frac{33}{80}+\int pf+
 \frac12\int\max\big(|h_0+p|,|1-h_0-R|\big)\ \pm\frac{B}{0.34}.
\tag{5}
```
Balance removes the constant term of $`p`$. The cosine bounds give $`\int pf\le-0.0850545`$. The [checker](check_cumulative_reflections.py) bounds the sum before the signed term by $`0.37174`$ and checks both margins below. It uses the same cosine enclosure as the [central-interval calculation](central-intervals.md#exact-verification-of-the-numerical-lemma). On each interval of a 3,000-piece mesh take the interior value of $`h_0`$ at both endpoints. With $`p`$ linearly interpolated the maximum of absolute affine functions is convex, so trapezoids bound it above. The half integral incurs interpolation error at most $`\sup|p''|/(24\cdot3000^2)`$ by integration of the linear interpolation remainder. The ramp knots lie on the mesh.

Thus $`|B|\le A`$ forces the overlap below $`0.38004`$, giving the claimed cutoff under (1). Without the sign assumption, an overlap of at least $`0.3806`$ in this range requires $`|B|>0.00301`$. If the absolute value of the signed first moment is at most $`A`$, the integral of $`Q`$ over the rest of the half-board must then have opposite sign and magnitude greater than $`0.00019`$.

## The correction

A direct estimate using $`V`$ can lose the cancellation between the two orientations of the disagreements. Instead we integrate by parts and use the nonnegative function $`Q`$ as a weight. The same $`Q`$ determines the correction at **all** shifts.

Choose a passing row and write $`a_0'=l/500`$, $`b_0'=h/500`$. Its [certificate](cumulative-reflections.json) gives a continuous piecewise linear $`w`$ on $`[0,1]`$ with $`w(1)=0`$, extended by zero, and a list of parameter vectors
```math
 \xi=(\theta,\beta,\gamma_1,\gamma_2,\gamma_3),\qquad
 \theta\le1,\quad \gamma_i\ge0.
```
The multiplier $`\beta`$ can have either sign. The first vectors correspond to consecutive bins $`I`$ covering $`[0,1-a_0']`$. If there are two vectors, use this whole interval as one bin. Otherwise use the mesh of $`w`$, truncating the last bin at $`1-a_0'`$. The last vector always stands for unused area. Form the convex combination
```math
 \xi_{\mathrm{avg}}=\sum_I \frac{\int_I Q}{A}\xi_I+
 \left(1-\frac{\int_0^1 Q}{A}\right)\xi_{\mathrm{unused}}.
\tag{6}
```
This is valid by (1) and the support of $`Q`$. Take $`\theta,\beta,\gamma_i`$ from $`\xi_{\mathrm{avg}}`$. Let $`g=\sum_{i=1}^3\gamma_i g_i`$, where $`g_i`$ are the three even balanced functions in [the earlier data](ordered-halves.json), in file order. Extend them by zero.

Set $`W(t)=\int_0^t w`$ for $`0\le t\le1`$ and $`Z(t)=W(1-|t|)`$ on the board, zero outside. Let $`z_i`$ be the cell means of $`Z`$. For a balanced function $`p_0`$ on the board set
```math
 I_i(p_0)=n\int_{\text{cell }i}\int_{-1}^t p_0(s)\,ds\,dt .
```
With $`D=\sum_{s=1}^{L-1}D_s`$, the correction is
```math
 u=D/n-\theta\mathbf1+z-\beta I(\sigma)-\tfrac12\eta I(g).
\tag{7}
```
All data for this vector are rational once the sign $`\eta`$ is specified.

Fix a selected edge at signed lags $`\epsilon j,\epsilon(j+1)`$, where $`j>0`$ and $`\epsilon=\pm1`$. Bars below denote the uniform average over $`j/n\lt x\lt(j+1)/n`$. Put $`\delta=1-2M`$. Because $`Q\ge0`$, every negative contact is paired with a positive one. On a negative edge $`P(x)=0`$ throughout, so $`v_j=0`$ by differencing the two prefix sums. On a positive edge $`v_j\le1`$, and $`v_j=0`$ for $`r\lt\alpha`$. We allow $`v_j=1`$ even at $`x>1`$.

Use the [incidence and primitive identities (6)–(8)](ordered-halves.md#the-weighted-correction). The identities hold for either orientation of each reflected pair. In the uniform term the gap to the other sign is $`P(x)`$ on positive edges and zero on negative edges, where $`P(x)`$ is itself zero. Thus with
```math
 F_g(x)=\int_0^1 f(t)(g(t+x)+g(t-x))\,dt,\qquad
 J(x,y)=Z'(x-y)-Z'(x+y)+\beta 1_{\{y\ge q\}},
```
the response $`H_k\cdot u`$ is the average of
```math
 -\delta+\epsilon\theta+(\epsilon-\theta)v_j
 -\epsilon W(r)+\beta(2\delta-x)-F_g(x)
 +\int_0^1 V(y)J(x,y)\,dy .
\tag{8}
```
Here the endpoint term in the response to $`z`$ is $`-\epsilon W(r)`$ after averaging. The other part comes from translating the cell means of $`Z`$ and integrating its derivative, exactly as in the earlier identity.

Let $`s_w=-w'`$ on the open pieces of the weight mesh, zero outside. For almost every $`x`$ in the range of interest the ordinary derivative of $`J`$ in $`y`$ away from its breaks is
```math
 T(x,y)=
 \begin{cases}
 s_w(1+x-y)+s_w(q+y)+s_w(q-y),&0\lt x\lt1,
 \\ s_w(y-q),&1\lt x\lt1.175 .
 \end{cases}
\tag{9}
```
Indeed for $`x\lt1`$ the kernel is $`w(1+x-y)-w(q+y)`$ plus $`w(q-y)`$ below $`q`$ or $`\beta`$ above it. For $`x>1`$ it is zero below $`q`$ and $`\beta-w(y-q)`$ above. In both cases it starts at zero. The only jump in the open interval is $`\beta-w(0)`$ at $`q`$, since $`w(1)=0`$. As $`Q'=-V`$ and $`Q(1)=0`$, integration by parts gives
```math
 \int_0^1 V(y)J(x,y)\,dy
 =(\beta-w(0))Q(q)+\int_0^1 Q(y)T(x,y)\,dy .
\tag{10}
```
The Lipschitz constant of $`Q`$ is at most one. Integrating the triangle to the right of any point, down to zero, gives $`Q(q)^2/2\le A`$. In particular $`Q(q)\lt0.0751`$.

## Checking the inequalities

For each bin choose a piecewise constant upper bound $`T_I(x)`$ for $`T(x,y)`$ over that bin. For unused area set $`T_I=0`$. For parameters from the corresponding **individual** vector $`\xi_I`$, define
```math
\begin{aligned}
 U_+(x)&=\begin{cases}\theta-W(r),&r\lt a_0',\\1-W(r),&r\ge a_0',\end{cases}
 \\ U_-(x)&=W(r)-\theta\qquad(r\le b_0'),
 \\ B_I(x)&=-\delta+U_\epsilon(x)+\beta(2\delta-x)-F_g(x)
 +0.0751\max(0,\beta-w(0))+A T_I(x).
\end{aligned}
\tag{11}
```
In (11) use $`g`$ from the individual vector as well. The positive bound follows from $`\theta\le1`$ and the restrictions on $`v_j`$. The negative bound uses $`v_j=0`$. Thus (8) is bounded by the convex combination of the $`B_I`$ with the same weights as (6). Indeed the integral in (10) is at most the weighted sum of $`A T_I`$. The jump bound is convex in $`\beta`$, and the other terms are affine in the parameters. This explains why a single vector works simultaneously on every selected interval.

Each upper bound below is rounded up, in units of $`10^{-8}`$. Rows are specified in units of $`1/500`$.

| $`l`$ | $`h`$ | Segments of $`w`$ | Upper bound on (11) |
| --- | --- | --- | --- |
| 0 | 370 | 50 | −185651 |
| 370 | 376 | 125 | −57838 |
| 376 | 378 | 125 | −69713 |
| 378 | 380 | 125 | −131558 |
| 380 | 382 | 125 | −108635 |
| 382 | 384 | 125 | −118623 |
| 384 | 389 | 125 | −15011 |
| 389 | 400 | 125 | −238759 |
| 400 | 500 | 50 | −233082 |

All are strictly below $`-0.00004`$ after rescaling. Averaging proves (2).

### Exact verification

Run `python3 -I -O -B check_cumulative_reflections.py` in this directory. The [checker](check_cumulative_reflections.py) reads the [nine certificates](cumulative-reflections.json). Divide `w` and `parameters` by $`10^8`$. Interpolate `w` linearly at equally spaced nodes on $`[0,1]`$. The search used linear programs with constraints added at violations. Only the integer data enter the proof.

* On the grid of squares of side one weight segment in $`x,y`$, (9) is constant within each of the four triangles cut out by the diagonals. Every break lies on one of the grid lines or diagonals. The checker samples the four interiors at offsets $`(1,2),(5,2),(3,1),(3,5)`$ in sixths of a square. The largest value gives $`T_I`$ throughout the open shift strip, apart from sets of measure zero. It includes the full last square even for a truncated bin.
* At nodes $`i/500`$ through $`588/500`$, the checker uses the [cosine residual estimate](central-intervals.md#exact-verification-of-the-numerical-lemma) for each $`F_{g_i}`$ and subtracts its shift interpolation error before rounding down to multiples of $`10^{-10}`$. These bounds interpolate to lower bounds. Each $`\gamma_i`$ is nonnegative. The checker integrates $`w`$ exactly at the nodes and adds $`\max|w'|/(8\cdot500^2)`$ to bound the error in linear interpolation of $`W(r)`$.
* The remaining terms are affine on each small strip for fixed sign and bin. The two sides of a weight-strip boundary are checked separately. At $`r=a_0'`$ the larger positive bound is used. For $`x>1`$ it is safe to skip the negative test when $`h\le412`$, since $`r>0.825`$ at an actual contact there. The range of $`\delta`$ is $`[0.238286,0.2388]`$. The checker takes the worse endpoint according to the sign of $`2\beta-1`$.

The checker also compares (10) against direct cell translations in 9,800 cases. It uses every antisymmetric coordinate pair and every magnitude cell through 48 cells, with a signed linear spline on each board grid. On each triangle the derivative is constant and the cumulative difference is affine, so evaluation at the centroid integrates the product exactly. This is a regression check on (10). The proof above applies to every board size.

**Scope and prior work.** The [ordered proof](ordered-halves.md) supplies the underlying response formula and the three even functions. The [large-shift calculation](https://github.com/1337isnot1337/solved-conjectures/issues/1278#issuecomment-8086838878) gives (5). The new step for mixed orientations is to use the derivative in (9) and choose the coefficients by the distribution of the area under $`Q`$. This closes the gap in that working note near $`\alpha=0.76`$ under the stated hypotheses. The argument does not cover all returns to zero or general sign changes of $`Q`$. It does not establish (3) or (4) for every word. These are author checks only. No Lean verification or independent certification of the external moment estimates is claimed. [Source comparison](review.md#december-26-bound-status) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
