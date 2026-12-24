# Exchanges across a plateau in Erdős’s minimum-overlap problem

Split a board of length $`2n`$ into unit cells with binary red heights $`a_i`$ and blue heights $`b_i=1-a_i`$, both of mass $`n`$. Extend both colors by zero. Write $`c_k=\sum_i a_i b_{i+k}`$, $`m=\max_k c_k`$ and $`K=\{k:c_k=m\}`$. The continuous overlap $`C(t)=\int a(x)b(x+t)\,dx`$ interpolates the counts linearly. The limiting constant $`\mu`$ is the infimum of the peak divided by $`n`$ over balanced complementary densities on this board. Thus any admissible density with peak below $`m`$ excludes finite attainment for the original word. [Erdős, §18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/pdf/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

**Candidate partial theorem.** If a finite word attains $`\mu`$, let $`S=\{\lvert k\rvert:k\in K\}`$, let $`J`$ count its interior color changes, and let $`r,b`$ count the distinct red and blue endpoints, respectively, of all maximizing pairs. Then
```math
(J+1)(\max S-\min S)\ge m,\qquad
\sum_{s\in S}s\ge m+1,\qquad
\frac{m}{r}+\frac{m}{b}\le1 .
```
The tests apply to plateaus of any length. The last inequality follows from a stronger condition on sums of maximizing shifts below. A common exchange strictly improved every word with tied positive and negative peaks and a run of three or more maximizing signed shifts through 26 cells. The general case remains open. These results await independent mathematical review.

## Exchanging the colors of pairs at distance s

For $`s>0`$, exchange a small fraction of color on each unlike pair at distance $`s`$. The resulting direction on the board $`I`$ is
```math
V_s(x)=\sum_{e\in\{-s,s\}}\mathbf1_I(x+e)\big(a(x+e)-a(x)\big).
```
It is zero off the board. The two ends of each pair give opposite changes, so the mass is preserved. Its sign is feasible on each color and $`\lVert V_s\rVert_\infty\le2`$. For any direction $`v`$ the exact expansion is
```math
C_{a+\epsilon v}(t)=C(t)+\epsilon L_v(t)-\epsilon^2\int v(x)v(x+t)\,dx,\qquad
L_v(t)=\int v(x)\big(b(x+t)-a(x-t)\big)\,dx .
```

Fix a signed shift $`k\ne0`$. First use only those pairs having red at $`x`$ and blue at $`x+k`$, with transfer from red to blue. At shift $`k`$, each such pair contributes $`b(x+2k)+a(x-k)-2`$ to the linear change per unit mass transferred. The two positive terms integrated over these pairs sum to $`C(2k)`$. Indeed the intermediate point between any red and blue points at displacement $`2k`$ is on the board and has exactly one color. The reverse pairs contribute $`-a(x-k)-b(x+2k)\le0`$ when the blue point is at $`x`$ and the red point at $`x+k`$. Consequently
```math
L_{V_{\lvert k\rvert}}(k)\le C(2k)-2C(k)\le-m
```
at every maximizing shift. This argument applies to a measurable binary profile and real shifts.

For $`s,t\ge0`$ put $`h=\lvert s-t\rvert`$ and take $`V_0=0`$. In the forward term defining $`V_s-V_t`$, the two shifted points disagree in color on a set of measure at most $`C(h)+C(-h)`$ when both belong to the board. At most a further length $`h`$ has just one shifted point on the board. The backward term obeys the same estimate. Thus
```math
\lVert V_s-V_t\rVert_1\le2\big(h+C(h)+C(-h)\big).
```
The factor multiplying $`v`$ in $`L_v`$ is at most one in absolute value. A single $`V_s`$ therefore gives strict descent if, at every maximizing $`k`$,
```math
2\big(h_k+C(h_k)+C(-h_k)\big)\lt 2m-C(2k),\qquad
h_k=\big\lvert\lvert k\rvert-s\big\rvert .
```
For real shifts the functions in the expansion are continuous by continuity of translations in $`L^2`$. Strict negativity on the compact maximizing set holds with a uniform margin on a neighborhood. On its compact complement the old overlap has positive slack. A sufficiently small positive $`\epsilon`$ lowers the full peak.

For a binary profile with $`J`$ interior jumps, points separated by $`h`$ can differ only if a jump falls between them. Hence $`C(h)+C(-h)\le Jh`$. Choose $`s`$ midway between the smallest and largest maximizing magnitudes. If $`(J+1)(\max S-\min S)\lt m`$, all maximizing real shifts satisfy the strict descent test. For a unit-cell word the two extremes of the real maximizing magnitudes are achieved at integer knots. This proves the first necessary condition.

## An integer bound from all maximizing magnitudes

At positive integer $`s`$, write $`d_s(i)`$ for the number of neighbors $`i\pm s`$ on the board. On expanding $`L_{V_s}(k)`$, its four positive neighbor sums are at most $`2(c_{k-s}+c_{k+s})`$. For example the term containing $`a_{i+s}b_{i+k}`$ is at most $`c_{k-s}`$ after dropping the intermediate board restriction. The negative part subtracts $`d_s(i)+d_s(i+k)`$ on each red-to-blue pair of displacement $`k`$. All its red and blue endpoints are distinct. The missing neighbor count over these endpoints is at most the total over the whole board, $`\sum_i(2-d_s(i))=2s`$. It follows that
```math
L_{V_s}(k)\le2(c_{k-s}+c_{k+s}-2c_k)+2s .
```
Sum over $`s\in S`$. At each $`k\in K`$ one shifted count is $`c_0=0`$. Another, at magnitude $`\lvert k\rvert+\max S`$ in the direction of $`k`$, is at most $`m-1`$. All others are at most $`m`$. Thus the direction $`\sum_{s\in S}V_s`$ lowers every active integer knot to first order when $`\sum_{s\in S}s\le m`$. The new profile is constant on unit cells, so checking the knots controls every shift across every plateau.

## A necessary condition on sums of maximizing shifts

At finite attainment both signed peaks equal $`m`$ by the signed padding argument. Zero is inactive in a binary word. Put $`\rho=m/(2n)`$. There must be probabilities $`\lambda_k`$ on $`K`$ with total weight $`\theta\in[\rho,1-\rho]`$ on the positive shifts such that
```math
\sum_{k,\ell\in K}\lambda_k\lambda_\ell c_{k+\ell}
\ \ge\ m^2\left(\frac1r+\frac1b\right).
```
Here the endpoints counted by $`r,b`$ use the full signed set $`K`$. [Signed padding proof](extremal-profiles.md#equal-maxima-on-the-two-sides)

To see why the weights exist, allow every balanced direction $`v`$ on the unit cells with magnitude at most one, nonpositive on red and nonnegative on blue. Let $`d_+,d_-`$ be the largest values of $`L_v(k)`$ on the respective signed sets of maximizing knots. Each one-sided peak has first variation $`d_\pm`$ because the knot set is finite. If the perturbed raw peaks are $`p,q`$, signed padding gives normalized peak at most $`2\max(p,q)/(2n+\lvert p-q\rvert)`$. Its first variation multiplied by $`n`$ is
```math
\max(d_+,d_-)-\rho\lvert d_+-d_-\rvert
=\max_{\rho\le t\le1-\rho}\big(t d_++(1-t)d_-\big).
```
A negative value excludes attainment. The right side is the largest weighted slope over the probability vectors with the stated sign masses. The admissible directions and these vectors form compact convex polytopes and the weighted slope is bilinear. Finite linear-programming minimax therefore supplies a single $`\lambda`$ giving nonnegative weighted slope for every admissible direction.

For these weights set $`u_i=\sum_k\lambda_k b_{i+k}`$ and $`z_i=\sum_k\lambda_k a_{i-k}`$. From red cells send each weighted cut to its blue endpoint. The resulting direction is $`v_i=b_i z_i-a_i u_i`$. It preserves mass because both the incoming and outgoing totals are $`m`$. Its weighted slope is
```math
0\le \sum_i (u_i-z_i)v_i
=\sum_{i\in I}u_i z_i-\sum_{i\ {\rm red}}u_i^2-\sum_{i\ {\rm blue}}z_i^2 .
```
The last two square sums are at least $`m^2/r`$ and $`m^2/b`$ by Cauchy–Schwarz. The product sum counts weighted paths from a red point at $`i-\ell`$ to a blue point at $`i+k`$ through a board point $`i`$. Dropping the intermediate board restriction gives the upper bound $`\sum_{k,\ell}\lambda_k\lambda_\ell c_{k+\ell}`$. This proves the condition. Every $`c_{k+\ell}\le m`$, giving the asserted endpoint inequality.

For a test requiring only integer counts, let $`U`$ be the largest $`c_{k+\ell}`$ for same-sign active shifts and $`H`$ the largest for opposite-sign active shifts. The probability of opposite signs is $`q=2\theta(1-\theta)`$, between $`2\rho(1-\rho)`$ and $`1/2`$. If both endpoint choices of $`q`$ give
```math
(1-q)U+qH\lt m^2\left(\frac1r+\frac1b\right),
```
finite attainment is impossible. For example `1111100000100001001111` has $`n=11`$, $`m=5`$, and maximizing signed shifts $`-7,-4,4,5,6,7`$. Both endpoint sets have size 11, and $`U=H=4\lt50/11`$. In `1111010100000100100111` with the same $`n,m`$, the endpoint counts alone give $`5/9+5/11=100/99>1`$.

## Exact replay and the remaining case

The word `11100100000111` has peak count three at every signed shift from $`-5`$ through $`-2`$ and from $`2`$ through $`8`$. Half-cell rounding raises both one-sided counts from $`3`$ to $`25/8`$. On the original cells the balanced profile
```math
a+\frac{V_2+2V_8}{12}
```
has normalized peak $`17/42\lt3/7`$, attained only at shift $`-3`$. Repeating each cell $`d`$ times stretches each overlap graph by $`d`$ in both variables, so the original positive plateau then has $`6d+1`$ consecutive maximizing integer shifts and the same normalized improvement applies for every $`d\ge1`$. For `11000011` the perturbation $`a+V_2/4`$ lowers the normalized peak from $`1/2`$ to $`13/32`$.

The bounded search covers every balanced word through 26 cells whose positive and negative peaks tie and whose signed maximum has a run of at least three. Complementation reverses the signed lags, so one word from each complementary pair suffices. For each word the checker finds nonnegative integer coefficients on $`V_s`$, $`s\in S`$, giving negative slopes at all active knots. It then constructs rational heights, checks balance and box constraints, and recomputes **all** signed overlaps by carry-free integer multiplication. With maximum absolute direction size $`B`$, the denominator $`4(2n)(1+B)^2`$ keeps the quadratic remainder below the active first-order margin and the perturbation below the original unit gap at inactive knots. Direct pair sums also check the worked profiles. The full run certified all 430,062 qualifying words. The default replay stops at 18 cells. [Exact checker](check_plateau_exchanges.py)

```sh
python3 -I -O -B check_plateau_exchanges.py --max-half 13
```

The 14-cell example also marks a limit of the pair-sum test. Both endpoint sets have size seven. Weights $`3/4`$ on shift $`3`$ and $`1/4`$ on shift $`-5`$ obey the sign constraint and give weighted sum $`23/8>18/7`$, satisfying the necessary inequality. The explicit two-distance exchange still lowers every active knot.

The remaining case includes broad plateaus and separated groups of maximizing shifts that pass these tests. A proof that some nonnegative exchange combination gives negative slopes at every active knot of every such word would rule out finite attainment. The computations supply individual witnesses for this stronger local statement. A further boundary condition and the exact distinction between first-order and finite moves on a 40-cell example are in the [follow-up proof](exchange-distances.md). Finite attainment and the exact value of $`\mu`$ remain open.

The [four-consecutive-shift condition](four-consecutive-shifts.md) rules out every remaining three-shift run at all sizes when no longer run is present. If four is the longest run, the only case left has runs of four on both signs and solid opposite ends. The [second-cell transfer](five-consecutive-shifts.md) now excludes finite attainment in that case. Whether ordinary nonnegative exchanges suffice there remains open.

**Attribution and review scope.** Haugland and White give the continuous formulation used throughout. Earlier work studies refinements that keep every parent-cell mean fixed, and the Proof Foundry describes a first-order switching-potential heuristic. In a binary parent cell, fixing its mean forces the color on that cell. The present exchanges change those means. The two-step count, the estimates for all active shifts, and the probability bound including signed padding are the deductions submitted for review here. A bounded search of the primary papers, the fixed-mean note, the bounds catalogue, the formal statement, both repository branches, and the issue and PR history found no previous exclusion covering arbitrary finite attainment. The finite examples give local improvements of specified words. The established numerical bracket already excludes their particular ratios. [Haugland](https://arxiv.org/abs/1609.08000) · [White](https://arxiv.org/abs/2201.05704) · [Fang, fixed-mean subdivisions](https://hexagonmath.org/pdf/2612.00872v1) · [Proof Foundry, §5](https://az9713.github.io/proof-foundry/) · [Earlier repository refinement](asymmetric-refinement.md) · [Bounds catalogue](https://teorth.github.io/optimizationproblems/constants/1b.html) · [Formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/)
