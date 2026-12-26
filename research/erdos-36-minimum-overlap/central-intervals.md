# One block of mirror disagreements in Erdős #36

**Conditional partial result. [Internally reviewed](https://github.com/1337isnot1337/solved-conjectures/pull/2936#issuecomment-8081953347).** Suppose a finite binary partition attains the limiting ratio and all the pairs that disagree under reflection form a single block in the left half, with the same color on the left in every such pair. Then a probability on the maximizing shifts must order every blue site above every red site in the weak sense of (2) below, with at least one strict comparison. This uses quantitative estimates from Ercan's preprint. The same conclusion holds with some gaps in the block.

The proof gives a single explicit correction for all tied intervals, including arbitrarily long runs of consecutive maximizing shifts. It needs no path or endpoint test. With the additional linear conditions below, ordinary distance exchanges lower the peak. Neither the existence of the inward move nor these linear conditions have been proved in general.

## Statement

Use the notation of [the mirror path argument](mirror-paths.md#the-graph). There are $`L=2n`$ cells indexed from zero. Red and blue indicators $`a,b`$ have mass $`n`$ each and vanish off the board. Write
```math
\begin{aligned}
C(k)&=\sum_i a_i b_{i+k},\qquad m=\max C,\qquad M=m/n,\qquad K=\{k:C(k)=m\},
\\ \sigma&=b-a,\qquad v_i=a_i-a_{L-1-i},\qquad B_d(k)=\sum_i d_i(b_{i+k}-a_{i-k}).
\end{aligned}
```
Interpolate $`C`$ linearly. On the board $`[-1,1]`$ use cells of width $`1/n`$, with $`a(t),b(t)`$ the corresponding step functions. Their real overlap at shift $`y`$ is $`C(ny)/n`$. See [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) and [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704).

Assume $`0.38074\le M\le0.380855`$ and the external estimates specified below. Suppose there is a balanced vector $`d`$ with
```math
\sigma_i d_i>0\quad(0\le i\lt L),\qquad B_d(k)\le0\quad(k\in K).
\tag{1}
```

**Theorem.** Suppose that, after reflection if necessary, the left half of $`v`$ has entries in $`\{0,1\}`$. If there are any ones, let $`[A,B)`$ be their smallest enclosing interval of cell indices. Set $`\alpha=A/n`$ and $`r=(B-A)/n`$. Assume at least one of the following.

* The ones fill the interval.
* $`r\le0.034`$.
* $`r\le0.070`$ and $`\alpha\ge0.90`$.

Then a balanced profile in the unit box strictly lowers the real peak. The empty case is included. Thus a finite minimizer of this form must have a probability $`\lambda_k`$ on $`K`$ such that
```math
G_i=\sum_k\lambda_k(b_{i+k}-a_{i-k}),\qquad
G_i\ge G_l\quad(b_i=a_l=1)
\tag{2}
```
with at least one strict inequality. This follows from the [balanced-space alternative](mirror-paths.md#necessary-flow-for-a-finite-minimizer) when (1) fails.

**Ordinary exchanges.** For signed distances put $`F_s(i)=a_{i+s}-a_i`$ on pairs of board cells and zero otherwise. Use $`S`$ and $`O`$ spanned respectively by $`F_s+F_{-s}`$ and $`D_s=F_s-F_{-s}`$ for $`1\le s\lt L`$. Let $`H`$ have one row
```math
H_k(i)=b_{i+k+1}-b_{i+k}+a_{i-k-1}-a_{i-k}
```
for each $`k,k+1\in K`$ with $`B_d(k)=B_d(k+1)=0`$. For a move by ordinary nonnegative distance exchanges on a subdivision it suffices in addition that $`d\in S`$ and that the explicit vector $`u`$ in (8) belongs to $`O+\ker H`$. A sufficient check independent of the formula is $`\mathop{\mathrm{rank}}(H O)=\mathop{\mathrm{rank}} H`$, using any spanning matrix for $`O`$. Reflection takes distances to their negatives and preserves both conditions after transporting the directions.

## External inputs

Use [Eren Ercan, version 1, Theorems 1.1 and 1.2](https://hexagonmath.org/pdf/2612.07534v1#page=3) and [the first paragraph of the proof of Theorem 14.6](https://hexagonmath.org/pdf/2612.07534v1#page=50). These are hypotheses here. We did not independently certify the preprint's numerical results. The PDF checked has SHA-256 `4166911374fd9f13de1295570023d553c156b723cfc53296a81f0e0ef77f38d3`.

1. Theorem 1.1 puts the limiting constant in the displayed range for $`M`$. Only the claim about minimizers uses this input.
2. All maximizing shifts have normalized magnitude below $`1.22`$. For $`P(x)=(C(nx)-C(-nx))/n`$, we use $`P(1)\le0.0696`$ and $`|\int_{-1}^1 t a(t)\,dt|\le0.00281933`$.
3. Choose $`\eta=\pm1`$ so that for the even function
```math
f(t)=\eta\big((a(t)+a(-t))/2-1/2\big)\qquad (-1\le t\le1),
```
the nineteen numbers $`10^4\int_0^1 f(t)\cos(\pi l t/2)\,dt`$, $`1\le l\le19`$, belong to the corresponding intervals of Theorem 1.2. They are transcribed in frequency order in `BANDS` in [the checker](check_central_intervals.py). This sign choice implements the preprint's possible complementation in the Fourier bounds without changing the colors used for $`v`$. We also have $`|f|\le1/2`$ and $`\int_0^1 f=0`$.

In fact $`P(x)`$ is the integrated left-to-right prefix of $`v`$ through cell coordinate $`nx`$, divided by $`n`$, by cancellation of the red autocorrelation. Hence $`0\le P(x)\le\min(r,0.0696)`$ on $`[0,2]`$. It is positive exactly on $`(\alpha,2-\alpha)`$ for a nonempty block. A filled block has
```math
r=P(1),\qquad r(1-\alpha-r/2)=\left|\int_{-1}^1 t a(t)\,dt\right|.
```
If $`r>0.034`$ it follows that $`\alpha>0.90`$. Otherwise the left side is at least $`r(0.1-r/2)\ge0.034(0.1-0.017)=0.002822`$, since $`r\le0.0696`$. Thus the two width cases cover every filled block.

## A correction on every maximizing interval

Write $`e=(\epsilon,j)`$ for the interval between shifts $`\epsilon j,\epsilon(j+1)`$ in $`K`$, with $`j>0`$ and $`\epsilon=\pm1`$. Here $`k`$ is the smaller signed endpoint. Set $`D=\sum_{s=1}^{L-1}D_s`$ and $`\delta=1-2M\ge0.23829`$. The [mirror identities (3) and (4)](mirror-paths.md#cancellation-of-the-interior-terms) imply
```math
\begin{aligned}
H_k\cdot D/n&=-\delta+\epsilon v_j,
\\ H_k\cdot z&=v_{A-1-j}+v_{A+j}-\epsilon z_j,\qquad
z_i=1_{\{A\le i\lt L-A\}} .
\end{aligned}
\tag{3}
```
For the second identity take the difference of the two translated sums over the symmetric interval. If $`v=0`$, take $`u=D/n`$ and skip to the descent step.

Below, $`x`$ ranges over the open magnitude interval $`(j/n,(j+1)/n)`$ and the bar denotes its uniform average. Put $`c=z_j`$ and $`s=\epsilon v_j`$. If $`c=1`$, then $`P(x)>0`$, so only $`\epsilon=1`$ can maximize. If $`c=0`$ then $`v_j=0`$. Thus $`s\le c`$, and $`s=1`$ requires $`A\le j\lt B`$.

In the narrow case take $`h(x)=1_{[0,0.034]}(x)`$, $`R=0.034`$. In the other width case take $`h(x)=1_{[0,0.070]}(x)`$, $`R=0.0696`$. Write $`p(x)=1_{[0.90,1]}(x)`$. The geometry just proved gives
```math
H_k\cdot z\le h(x)-c,\qquad P(x)\le Rc,\qquad
s\le p(x)\ \text{in the second case}.
\tag{4}
```
Indeed $`v_{A-1-j}=0`$, and $`v_{A+j}>0`$ requires $`j\lt B-A`$. The use of integer cells ensures the entire open magnitude interval then lies in the short window.

For any balanced board function $`w`$ write
```math
I_i(w)=n\int_{\text{cell }i}\int_{-1}^t w(q)\,dq\,dt,\qquad
L_w(y)=\int_{-1}^1 w(t)\big(b(t+y)-a(t-y)\big)\,dt .
```
The average of the parenthesis over $`y=\epsilon x`$ is continuous and piecewise linear with slope $`n H_k(i)`$ in cell $`i`$. Integration by parts gives
```math
H_k\cdot I(w)=-\overline{L_w(\epsilon x)}.
\tag{5}
```
For the step function $`\sigma`$, counting both orientations of unlike pairs gives
$`L_\sigma(\epsilon x)=2-x-4M+P(x)`$ on this interval. In fact the two equal-color terms sum to $`2-x`$ minus both unlike overlaps, and the other two terms subtract the maximizing overlap twice.

For an even balanced function $`g`$, extended by zero, reflection cancels the odd part of $`a`$ and gives
```math
L_g(\epsilon x)=-2\eta F_g(x),\qquad
F_g(x)=\int_0^1 f(t)\big(g(t+x)+g(t-x)\big)\,dt .
\tag{6}
```

**Numerical lemma.** In each case the data below specify $`\beta\ge0`$, $`0\le\lambda\le1`$ and an even balanced piecewise linear $`g`$, with $`\lambda=0`$ in the first case, such that throughout $`[0,1.22]`$
```math
h(x)+\lambda(p(x)-h(x))+\beta(0.4771+Rh(x)-x)-F_g(x)\lt0.23825 .
\tag{7}
```

Define
```math
u=D/n+(1-\lambda+\beta R)z-\beta I(\sigma)-\tfrac12\eta I(g).
\tag{8}
```
To check it, use $`s\le (1-\lambda)c+\lambda p(x)`$ and $`2-4M\le0.47704`$. Equations (3)–(6) bound $`H_k\cdot u+\delta`$ by the average of
```math
(1-\lambda)c+\lambda p(x)+(1-\lambda+\beta R)(h(x)-c)
+\beta(0.4771-x+Rc)-F_g(x).
```
The coefficient of $`c`$ vanishes. By (7), $`H_k\cdot u\lt-0.00004`$ on every maximizing interval. The formula is rational for either choice of $`\eta`$. One may try both signs and test the resulting rows directly.

**Descent.** Under (1), these signs are precisely the interior input to [the strict descent construction](mirror-paths.md#getting-strict-descent-at-the-integers-as-well). Its unrestricted version first scales down the correction to preserve inwardness and then uses pulses with a common second-order change in the means to handle the integer maxima. In the exchange version solve $`H o=H u`$ for $`o\in O`$. The [harmonic correction theorem](harmonic-correction.md#the-linear-test) applies to $`d,o`$, since $`M\le2/5`$. This only requires matching the rows with both slopes zero. If all the rows are absent, use $`o=0`$. The conclusion covers the entire real peak, including shifts inside the subdivisions.

## Exact verification of the numerical lemma

The [two certificates](central-intervals.json) are in case order. Divide every stored integer by $`10^8`$. The entries `m` and `p` encode $`\beta,\lambda`$. Append a zero to `g` and interpolate on a uniform mesh of $`[0,1]`$, reflect evenly and extend by zero. The first node plus twice the sum of the interior nodes is zero, so the integral vanishes. The search used linear programming on sampled functions, adding constraints from adverse moment profiles. We rounded the tests, corrected the first node for balance and computed separate cosine approximants at each shift. The proof only uses the supplied integers.

| Case | Segments on the half board | $`\beta`$ | $`\lambda`$ | Upper bound in (7), rounded up |
|---|---|---|---|---|
| Narrow | 60 | 0.88700196 | 0 | 0.237881566 |
| Near the middle | 40 | 1.39224568 | 0.25846800 | 0.233489238 |

The approximation method follows [Ercan, proof of Theorem 14.6](https://hexagonmath.org/pdf/2612.07534v1#page=50). For each shift $`x=j/500`$, $`0\le j\le610`$, the corresponding row of `q` gives
```math
Q(t)=q_0+\sum_{l=1}^{19}q_l\cos(\pi lt/2).
```
Use the indicated moment bounds $`[a_l,b_l]`$ after dividing the source table by $`10^4`$. Since $`f`$ has zero integral,
```math
F_g(x)\ge\sum_{l=1}^{19}\min(q_l a_l,q_l b_l)
-\tfrac12\int_0^1 |g(t+x)+g(t-x)-Q(t)|\,dt .
```

Let $`N=3000`$. Every translated knot lies on the $`1/N`$ grid. For the residual, the integral of the absolute value of its linear interpolant is at most the composite trapezoidal sum of the absolute node values. The interpolation error of $`Q`$ on a segment $`[a,b]`$ is bounded by $`\sup|Q''|(t-a)(b-t)/2`$. Thus the additional cost in the lower bound is at most
```math
\frac{2.47}{24N^2}\sum_{l=1}^{19}l^2|q_l|.
```
The checker reduces cosine arguments by symmetry to the first quadrant and uses the degree twenty Taylor polynomial at the rational approximation $`3.141592653589793`$ to $`\pi`$ in the arguments. The alternating series for Machin's formula certifies this approximation to within $`10^{-15}`$. The argument error and the remainder after the vanishing term of degree twenty-one together cost less than $`1/C_0`$ for $`C_0=3\cdot10^9`$. Rounding down to multiples of $`1/C_0`$ therefore costs at most $`2/C_0`$ in each cosine altogether. The lower bound subtracts an additional $`\sum_{l=1}^{19}|q_l|/C_0`$ including the factor one half.

Finally $`F_g`$ is the convolution of the even extensions of $`f,g`$, with $`f`$ zero off the board. Its derivative is Lipschitz with constant at most $`\mathop{\mathrm{Var}}(g')/2`$, by convolving the slope jumps with $`f`$. Count jumps at the center and the two ends as well. Linear interpolation in the shift costs at most $`\mathop{\mathrm{Var}}(g')/(16\cdot500^2)`$. All indicator jumps lie at shift nodes. Their coefficients are nonnegative and the windows are closed, so using the node values bounds both adjacent limits from above. This proves (7).

Run `python3 -I -O -B check_central_intervals.py` here. The [checker](check_central_intervals.py) uses only standard Python integers and fractions for the bounds. It also checks the symmetric interval identity and (5)–(6) for the test $`g(t)=1-2|t|`$ on the board, using independent integration on 28,632 signed intervals of balanced words through twelve cells. There is no Lean claim.

**Scope.** The signed incidence and pulse arguments come from the earlier work linked above. The symmetric interval test, the two inequalities (7) with their certificates, and their use together in (8) give the additional exclusion. A general coloring can have disagreements in both orientations and widely separated components. The probability in (2) has not been excluded. [Erdős #36 tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
