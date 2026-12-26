# Ordered reflected halves in Erdős #36

**Conditional partial theorem.** [Two internal reviews](https://github.com/1337isnot1337/solved-conjectures/issues/1278#issuecomment-8082351766) covered the original proof. The [moment test](#a-test-using-only-moments) below is a later supplement awaiting review.

Suppose that every pair of cells disagreeing with its reflection has the same color on the left. The pairs may be scattered arbitrarily. At a potential minimizing ratio we give one vector that works simultaneously on the interiors of **all** maximizing unit intervals. Combining it with a strictly inward weak first move excludes finite attainment. Ordinary distance exchanges suffice under the additional span conditions below.

The earlier [single-block proof](central-intervals.md) used one central interval and required either a filled block or a short window. Here we average central intervals with a signed weight. This permits arbitrary gaps, using only an upper bound on the number of disagreements and an upper bound on their total distance from the center. Both bounds come from the estimates in [Ercan v1, pp. 3–4](https://hexagonmath.org/pdf/2612.07534v1#page=3). The numerical inputs from that preprint remain external hypotheses.

## Precise statement

Use the [real overlap convention](central-intervals.md#statement). Let $`a,b`$ be the red and blue indicators of a balanced binary word on $`L=2n`$ cells indexed from zero. Extend by zero. Write
```math
\begin{aligned}
[d,e]_k&=\sum_i d_i e_{i+k},\quad C(k)=[a,b]_k,\quad m=\max C,\quad M=m/n,
\\ K&=\{k:C(k)=m\},\qquad B_d(k)=[d,b]_k-[a,d]_k,
\\ \sigma&=b-a,\qquad v_i=a_i-a_{L-1-i},
\\ H_k(i)&=b_{i+k+1}-b_{i+k}+a_{i-k-1}-a_{i-k}.
\end{aligned}
```
Use linear interpolation for $`C`$. We assume
```math
0.38074\le M\le0.380855,\qquad v_i\ge0\quad (0\le i\lt n).
\tag{1}
```
Reflection permits the reverse ordering as well. The external inputs used under (1) are listed below.

**Theorem.** There is a rational vector $`u`$ given in (5) with
```math
H_k\cdot u\lt-0.00004\qquad(k,k+1\in K).
\tag{2}
```
In particular there is no probability on those intervals with average row zero. Suppose further that some $`d`$ satisfies
```math
\sum_i d_i=0,\qquad \sigma_i d_i>0\quad(0\le i\lt L),\qquad
B_d(k)\le0\quad(k\in K).
\tag{3}
```
Then a balanced profile in the unit box strictly lowers the real peak. Thus every finite minimizer with ordered reflected halves must admit the [strict color comparison](mirror-paths.md#necessary-flow-for-a-finite-minimizer). Some probability on the maximizing shifts gives every blue site a first variation coefficient at least as large as every red site, with at least one strict comparison.

For the ordinary distance statement let $`F_s(i)=a_{i+s}-a_i`$ when both indices are on the board and zero otherwise. For $`1\le s\lt L`$ put $`D_s=F_s-F_{-s}`$, $`D=\sum_s D_s`$. Write $`S,O`$ for the spans of the $`F_s+F_{-s}`$ and the $`D_s`$, respectively. Take the matrix $`H`$ of those rows in (2) with $`B_d(k)=B_d(k+1)=0`$. The improvement can be realized by a nonnegative combination of ordinary exchanges on a subdivision if
```math
d\in S,\qquad H u\in H O.
\tag{4}
```
In particular the second condition holds if applying $`H`$ to the odd columns gives the full rank of $`H`$. Under (4) use any $`o\in O`$ with $`H o=H u`$ in [the harmonic correction theorem](harmonic-correction.md#the-linear-test). The ratio is below $`2/5`$. Without (4) use [the unrestricted pulse argument](mirror-paths.md#getting-strict-descent-at-the-integers-as-well). Both arguments keep the interior signs while handling the integer maxima, and the comparison conclusion follows by separation when (3) fails. Only (2) needs proof here.

## The quantitative inputs

Use board coordinate $`t\in[-1,1]`$ with cells of length $`1/n`$. Let $`a(t),b(t)`$ denote the corresponding step functions. For $`0\lt y\lt1`$ define
```math
V(y)=a(-y)-a(y),\quad q=|1-x|,\quad r=1-q,\quad
P(x)=\frac{C(nx)-C(-nx)}n=\int_q^1 V(y)\,dy\qquad(0\le x\le2).
```
Here $`x`$ is the normalized shift magnitude. The prefix formula follows by canceling the red autocorrelation. If $`V=0`$ almost everywhere, take $`u=D/n`$ by [the mirror identity (3)](mirror-paths.md#cancellation-of-the-interior-terms). Otherwise put $`\alpha=A/n`$ where $`A`$ is the first left index with $`v_A=1`$. Then $`0\le V\le1`$, $`V`$ is supported in $`[0,1-\alpha]`$ and $`P(x)>0`$ exactly when $`r>\alpha`$.

We use the [same version of Ercan as before](central-intervals.md#external-inputs), now taking **all 24** cosine intervals of Theorem 1.2. In detail, assume
```math
\int_0^1 V=P(1)\le0.0696,\qquad
\int_0^1 y V(y)\,dy=\left|\int_{-1}^1 t a(t)\,dt\right|\le0.00282 .
```
Choose $`\eta=\pm1`$ so that for $`f(t)=\eta((a(t)+a(-t))/2-1/2)`$ on the board, the moments $`10^4\int_0^1 f(t)\cos(\pi l t/2)\,dt`$ belong to the indicated intervals for $`1\le l\le24`$. This choice does not change $`V`$. Every maximizing magnitude satisfies $`x\lt1.22`$ by the [proof of Theorem 14.6, p. 50](https://hexagonmath.org/pdf/2612.07534v1#page=50). Theorem 1.1 puts the limiting constant in the range in (1), needed to apply the theorem to a minimizer.

## The weighted correction

The [certificates](ordered-halves.json) specify an even balanced continuous piecewise linear function $`g`$ on the board, a continuous piecewise linear weight $`w`$ on $`[0,1]`$, and numbers $`0\le\theta\le1`$, $`\beta\ge0`$. Extend both functions by zero. Write
```math
W(t)=\int_0^t w(s)\,ds\quad(0\le t\le1),\qquad
Z(t)=W(1-|t|)\quad(-1\le t\le1).
```
Set $`Z=0`$ off the board. Thus $`Z`$ integrates the indicators of symmetric intervals with weight $`w`$. Let $`z_i`$ be its mean on cell $`i`$. For any balanced board function $`h`$ set
```math
I_i(h)=n\int_{\text{cell }i}\int_{-1}^t h(s)\,ds\,dt.
```
Our choice is
```math
u=D/n-\theta\mathbf1+z-\beta I(\sigma)-\tfrac12\eta I(g).
\tag{5}
```
All choices use rational data. In applying (4) the two possibilities for the sign in (5) may be tested directly.

Fix adjacent maximizing shifts $`k,k+1`$, necessarily of the same sign $`\epsilon`$. Write their magnitudes as $`j,j+1`$ in increasing order. Bars denote the uniform average over $`j/n\lt x\lt(j+1)/n`$. On that interval $`\epsilon=-1`$ requires $`r\le\alpha`$, hence $`v_j=0`$. For the positive sign, $`v_j=1`$ requires $`\alpha\le x\le1`$. Put $`\delta=1-2M`$. The [two mirror identities](mirror-paths.md#cancellation-of-the-interior-terms) give
```math
\begin{aligned}
H_k\cdot D/n&=-\delta+\epsilon v_j,\qquad H_k\cdot\mathbf1=v_j-\epsilon,
\\ H_k\cdot z&=[v,z]_{j+1}-[v,z]_j-\epsilon z_j .
\end{aligned}
\tag{6}
```
Also $`z_j=\overline{W(r)}`$. By the [averaged primitive formulas (5)–(6)](central-intervals.md#a-correction-on-every-maximizing-interval),
```math
\begin{aligned}
-H_k\cdot I(\sigma)&=\overline{2-4M-x+P(x)},
\\ \tfrac12\eta H_k\cdot I(g)&=\overline{F_g(x)},\qquad
F_g(x)=\int_0^1 f(t)(g(t+x)+g(t-x))\,dt .
\end{aligned}
\tag{7}
```

To include all gaps, write the correlation difference as an integral. Translating $`Z`$ by one cell and integrating its derivative gives
```math
[v,z]_{j+1}-[v,z]_j
=\overline{\int_0^1 V(y)\big(Z'(x-y)-Z'(x+y)\big)\,dy}.
```
Indeed the average in $`x`$ contributes the factor $`n`$ in the cell means. Pairing the negative and positive board coordinates gives the difference of derivatives. Define
```math
J(x,y)=Z'(x-y)-Z'(x+y)+\beta1_{\{y\ge q\}}.
```
The $`\beta`$ term integrates to $`\beta P(x)`$. Using the zero extension of $`w`$, the following formulas hold away from the boundaries.
```math
\begin{aligned}
0\le x\le1:\quad J(x,y)&=w(1+x-y)-w(q+y)
+\begin{cases} w(q-y)&y\lt q,\\ \beta&y>q,\end{cases}
\\ 1\lt x\le1.22:\quad J(x,y)&=
\begin{cases}0&y\lt q,\\ \beta-w(y-q)&y>q.\end{cases}
\end{aligned}
\tag{8}
```
In particular for $`x>1`$ and $`y\lt q`$ both arguments of $`Z'`$ are outside the board.

Choose a range $`[l,h]`$ for $`\alpha`$ in the table below. Define
```math
B_+(x)=\theta-W(r)+(1-\theta)1_{[l,1]}(x),\qquad B_-(x)=W(r)-\theta .
```
Equations (5)–(7) bound $`H_k\cdot u+\delta`$ by the average of
```math
B_\epsilon(x)+\beta(0.4771-x)+\int_0^{1-l} V(y)J(x,y)\,dy-F_g(x).
\tag{9}
```
For the positive sign we used $`(1-\theta)v_j\le(1-\theta)1_{[l,1]}(x)`$. For the negative sign $`v_j=0`$. The uniform term uses $`2-4M\le0.47704`$.

The positive bound is tested on all of $`[0,1.22]`$. The negative one is needed only for $`r\le h`$. In the first two rows we can restrict it further to $`x\le1`$. Indeed a negative maximizing shift with $`x>1`$ would require $`x\ge2-h\ge1.22`$, impossible by the strict cutoff. In particular the point $`1.22`$ in the second row does not need a negative test. In the last row both signs are tested throughout.

| Range of $`\alpha`$ | $`\theta`$ | $`\beta`$ | Upper bound on (9), rounded up |
|---|---|---|---|
| $`[0,0.72]`$ | 1 | 0 | 0.205725590 |
| $`[0.72,0.78]`$ | 0.40524244 | 0.16664877 | 0.230466650 |
| $`[0.78,1]`$ | 0.13492530 | 1.17431552 | 0.237593278 |

These bounds are all below $`0.23825`$. Since $`\delta\ge0.23829`$, this proves (2) subject to the verification below.

## Exact bounds for the table

Run `python3 -I -O -B check_ordered_halves.py` here. The [checker](check_ordered_halves.py) uses the shared [cosine and interpolation routines](check_central_intervals.py). It uses integers and rational arithmetic. The search used sampled linear programs, adding adverse cosine profiles as constraints, then rounding and computing separate certificates. No solver or sampled feasibility claim enters the verification.

The three records are in table order. The keys `a,b` encode $`50l,50h`$. Divide all other data by $`10^8`$. Keys `m,p` encode $`\beta,\theta`$. Append zero to `w` and `g` and interpolate on uniform grids on $`[0,1]`$. There are 50 segments for $`w`$, and 40, 50 and 50 respectively for $`g`$. Reflect $`g`$ evenly. Its integral is checked to be zero.

**Bounding the disagreement integral.** Let $`X=500`$. For each strip $`j/X\le x\le(j+1)/X`$, $`0\le j\lt610`$, take the corresponding nonnegative entry $`Y`$ of `y`. Bound $`J(x,y)-Yy`$ on the strip with $`0\le y\le1-l`$ by a nonnegative number $`U`$. Then
```math
\int_0^{1-l} V(y)J(x,y)\,dy\le0.00282Y+0.0696U .
```
It suffices to use squares of side $`1/X`$ divided by both diagonals. Within each open triangle (8) is affine because all weight knots lie on the grid and the translated boundaries have slopes $`\pm1`$. The vertical boundary $`x=1`$ lies on the grid too. Evaluate corners and square centers, taking the larger limit at $`y=q`$. At $`x=1`$ the two sides agree for $`y>0`$ and the rule at $`y=q=0`$ includes both limiting values. The extension of $`w`$ is continuous at one. Taking the maximum with zero gives $`U`$. For each shift node use the larger adjacent strip bound.

**Bounding the even integral.** At shift node $`j/X`$, key `q` provides a constant and 24 cosine coefficients. The [residual estimate](central-intervals.md#exact-verification-of-the-numerical-lemma) applies verbatim with all 24 terms. The $`1/3000`$ board grid contains every translated knot. The moment contribution is bounded below using the 24 intervals. The half absolute residual is bounded above by the trapezoidal sum with the curvature and cosine errors included.

**Between nodes.** Add $`\mathop{\mathrm{Var}}(g')/(16X^2)`$ for $`F_g`$ as in the preceding proof, and $`\max|w'|/(8X^2)`$ for $`W(r)`$ since $`r`$ is affine on each strip. Trapezoidal integration of $`w`$ to the nodes is exact. The remaining shift terms on each strip are affine or constant. Closed windows give upper estimates from either side. Thus the checked bounds apply to every required shift. As a separate check, the verifier compares (8) integrated on individual cell rectangles with the correlation difference and prefix formula for $`w(t)=2-2t`$, $`\beta=2`$. The four triangle centroids integrate the affine pieces exactly. This checks 9,800 identities through 48 cells.

**Scope and attribution.** The [reviewed block result](https://github.com/1337isnot1337/solved-conjectures/pull/2936#issuecomment-8081953347) supplies the primitive argument and the earlier certificates. Ercan supplies the external estimates and the cosine residual method. The weighted correction, cost of the disagreement integral and three joint bounds above remove the block and width restrictions under the ordering in (1). The comparison obstruction to (3), the exchange conditions (4), and mixed orientations remain open. No Lean or external referee claim. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)

## A test using only moments

Wade Davis and OpenAI Codex · 26 December 2026 · Research supplement awaiting independent review

Conclusion (2) and its consequences under (3) and (4) still hold with the following changes to the hypotheses. Keep the ordering in (1) and assume
```math
0.3806\le M\le0.380857,\qquad
\int_0^1 yV(y)\,dy\le0.00282.
```
For one common sign $`\eta`$, require $`p_l=\int_0^1 f(t)\cos(\pi lt/2)\,dt`$ to satisfy the same 24 intervals for $`10^4p_l`$ as above. These are explicit tests on the word. We derive the mass bound and shift cutoff needed for the calculation from these tests. The inward direction in (3) is still needed for descent and the span conditions in (4) for its ordinary implementation.

**Total disagreement.** Put $`d=\int_0^1V`$. Since $`0\le V\le1`$, the product $`(y-d)(V(y)-1_{[0,d]}(y))`$ is nonnegative. Integration gives
```math
d^2/2\le\int_0^1 yV(y)\,dy\le0.00282,\qquad d\lt0.0751.
```
This replaces the separate hypothesis $`d\le0.0696`$.

**Large shifts.** Put $`s=11/50`$ and $`Q(t)=\cos^{10}(\pi t/2)`$. Its mean on $`[0,1]`$ is $`252/1024`$. Expanding the power and using $`\int_0^1 f=0`$ gives
```math
1024\int_0^1 fQ=420p_2+240p_4+90p_6+20p_8+2p_{10}.
```
The respective lower endpoints in units of $`10^{-4}`$ are $`1889,-396,579,-243,-157`$. On $`[0,s]`$ we have $`Q(t)\ge1-5(11t/7)^2`$ by $`\pi\lt22/7`$ and $`(1-u)^5\ge1-5u`$ for $`u=\sin^2(\pi t/2)`$. Since $`0\le Q\le1`$ and $`|f|\le1/2`$,
```math
\begin{aligned}
\int_0^s f
&\ge \int_0^1 fQ-\tfrac12\int_0^1|1_{[0,s]}-Q|
\\ &\ge\int_0^1 fQ+\tfrac12(s-252/1024)-\tfrac53(11/7)^2s^3
\\ &\ge 29937353/1881600000>0.01591.
\end{aligned}
```

At any shift $`x\ge1+s`$, the overlap uses only the red mass to the left of $`-s`$ and the blue mass to the right of $`s`$. Each mass separately bounds the normalized overlap. At shift $`-x`$ exchange left and right. The smaller of the two masses in either orientation is at most
```math
\frac{1-s}{2}+\frac12\int_s^1 V(y)\,dy-\left|\int_s^1 f(y)\,dy\right|
\le\frac{1-s}{2}+\frac{0.00282}{2s}-\int_0^s f
\lt0.3805.
```
Indeed $`a(\pm y)=1/2+\eta f(y)\mp V(y)/2`$ and the sign of the disagreement term is favorable for the negative shift. This rules out both signs at and beyond $`1.22`$, including the excluded negative endpoint of the middle row.

**Same certificates.** In (9) replace $`0.4771`$ by $`0.4776`$ since $`2-4M\le0.4776`$. In the strip estimate use $`0.00282Y+0.0751U`$. All prices and all other data are unchanged. The [checker](check_ordered_halves.py) evaluates both sets of bounds and checks the cutoff calculation. In the order of the original table the new upper bounds rounded up are

| Range of $`\alpha`$ | Upper bound with the moment tests |
|---|---|
| $`[0,0.72]`$ | 0.205725590 |
| $`[0.72,0.78]`$ | 0.230549976 |
| $`[0.78,1]`$ | 0.238180437 |

They are below $`0.2382`$. Now $`\delta=1-2M\ge0.238286`$, so the strict margin in (2) holds. The rest of the proof is unchanged.

**Application to a putative finite minimizer.** The peak range follows already from [Samar's finite lower bound](https://github.com/jsamar/erdos36-lower-bound-lean4/blob/6cd32947f50778308988f564845b4fe4eabb715a/Erdos36LowerBound.lean#L111-L113) and [pinfloyd's upper witness](https://github.com/pinfloyd/minimum-overlap-1b-219136-lean/blob/52aa3ea0d36fa4eb188237236fbcfba4c3038576/Solution.lean#L40-L70) using the continuous formulation. [Ercan v1, Theorem 1.2](https://hexagonmath.org/pdf/2612.07534v1#page=3) supplies the first moment and the 24 intervals if assumed. The reported tighter constant bounds in Theorem 1.1 and the large-shift estimate used in Theorem 14.6 are unnecessary here. Application to every ordered finite minimizer remains conditional on the moment estimates. No independent certification of the preprint or Lean verification of this supplement is claimed.
