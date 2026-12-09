# Moving color at selected depths in opposite-colored end runs

Let $`a`$ be a balanced red indicator on $`L=2n`$ unit cells, with blue indicator $`b`$. Extend both by zero. Write $`C(t)=\int a(x)b(x+t)\,dx`$, $`m=\max C`$, and let $`P,N`$ be the sets of positive magnitudes where $`C(t)=m`$ and $`C(-t)=m`$, respectively. Both sets must be nonempty at a finite extremizer by the signed padding argument. Assume both signs attain the maximum. Orient the word with its first $`h`$ cells red and last $`h`$ blue. A balanced fractional competitor of peak below $`m`$ excludes attainment of the Erdős limit $`\mu`$ by this word. [Erdős, §18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704#page=2) · [Signed padding](extremal-profiles.md#equal-maxima-on-the-two-sides)

**Candidate theorem, independent review pending.** The test below identifies words for which color transfers inside the end runs lower all original positive maximizing shifts and leave all original negative maximizing shifts fixed to first order. For every word passing the test, let $`W`$ be the width of the longest interval in $`N`$, with width zero for a singleton. Short exchanges through distance $`0\lt r\le h`$, together with these end transfers, lower the full peak precisely when $`r>W/4`$. Strict first-order descent at every contact is possible precisely when $`r>W/2`$. The witnesses give nonnegative combinations of ordinary distance exchanges on the original word by a construction using the complementary coloring. The positive maximizing intervals can have arbitrary lengths and positions.

## End transfers and the test

Write $`e_i`$ for the indicator of cell $`i`$, and $`T_j=e_{L-1-j}-e_j`$ for the transfer at depth $`0\le j\lt h`$. The ordinary direction $`V_s`$ exchanges equal amounts on every unlike pair at distance $`s`$. With $`V_L=0`$,
```math
V_{L-r}=\sum_{j=0}^{r-1}T_j,\qquad T_j=V_{L-1-j}-V_{L-j}\qquad(1\le r\le h).
```
The first identity holds because every left endpoint in the first $`r`$ cells and every right endpoint in the last $`r`$ cells occurs once. Consequently the signed linear span allows individual nonnegative transfers at any selected depths. Ordinary nonnegative combinations confined to these long distances give transfer amounts decreasing with depth.

Put $`D(u)=C(u)-C(-u)`$ and $`\eta_i=D(i+1)-D(i)=a_i-a_{L-1-i}`$ for $`0\le i\lt L`$. The prefix-minus-suffix identity for $`D`$ gives the last equality. The first variations at maximizing native magnitudes $`u`$ are
```math
L_{T_j}(u)=\eta_{u+j}-1+2\mathbf1_{\{u\le j\}},\qquad
L_{T_j}(-u)=1+\eta_{u+j},
```
with each formula used on its own maximizing sign. Indeed $`m\ge h`$ because $`D(h)=h`$, and $`u\le L-m`$ by pair capacity. On the positive side the two cells contribute $`-b_{u+j}-a_{L-1-u-j}`$, with two extra units when $`u\le j`$. On the negative side $`u>h`$, since $`D(u)=u`$ for $`0\le u\le h`$. The two contributions are $`a_{u+j}+b_{L-1-u-j}`$.

The test asks for nonnegative $`t_j`$ such that $`T=\sum_{j=0}^{h-1}t_jT_j`$ has strictly negative slope at every native positive maximizer and zero slope at every native negative maximizer. The displayed formulas compute the test entirely from the signed overlap counts. The slopes interpolate linearly between native shifts, so the same statements hold on the maximizing real intervals. In particular, one may use depths $`j\lt\min P`$ with $`\eta_{u+j}=-1`$ at every native $`u\in N`$. If every native $`k\in P`$ has $`\eta_{k+j}\lt1`$ at some such depth, the sum of their transfers passes the test.

There is also a necessary condition valid without the test or any width bound. If no nonnegative combination of ordinary distance exchanges lowers the full peak, some probability distribution $`\lambda`$ on the maximizing signed native shifts has nonnegative weighted slope on every native distance and satisfies, at **every** depth $`0\le j\lt h`$,
```math
\sum_{u>0}(\lambda_u+\lambda_{-u})\eta_{u+j}
 \ \ge\ \Pr_\lambda(k>0)-\Pr_\lambda(k\lt0)-2\Pr_\lambda(0\lt k\le j).
```
Zero weights outside the contacts are omitted from the sum. Apply finite minimax to the ordinary columns together with the individual $`T_j`$. Every positive mixture of these columns is box-feasible at small amplitude. A strictly improving mixture can be implemented using ordinary nonnegative distances as proved below. An obstructing distribution must therefore satisfy the displayed slope inequality for each $`T_j`$. Testing just the long distances gives only their prefix sums. [Native minimax and first variations](exchange-distances.md#all-real-distances-in-the-first-order-test)

### End strips with unequal extreme displacements

Individual transfers can also be available when the board ends have the same color. Let $`i_*`$ be the first red cell, $`j_*`$ the last blue cell, $`\ell=j_*-i_*`$ and $`s_-`$ the last red index minus the first blue index. Suppose $`\ell>s_-`$. Take $`h\le\ell-s_-`$ consecutive red cells starting at $`i_*`$ and blue cells ending at $`j_*`$. For every $`0\le d\lt h`$,
```math
V_{\ell-d}=\sum_{j=0}^{d}(e_{j_*-j}-e_{i_*+j}).
```
No blue-to-red pair has this positive displacement. The red-to-blue pairs occupy exactly these two strips, once at each endpoint. Also $`V_{\ell+1}=0`$. Taking successive differences gives each matched transfer. Thus the minimax condition for failure of arbitrary ordinary finite moves includes nonnegative weighted slope on each of these transfers as well. Reflection handles the reversed inequality. The sharp range proof below uses the opposite-colored board ends specified above.

## Sharp short ranges

The range in the theorem describes profiles obtained by adding nonnegative short exchanges on the original word and nonnegative transfers between reflected points of the two solid end strips. Taking the color complement of the resulting profile preserves its peak. The necessary range bounds also hold if the transfers have arbitrary nonnegative depth-dependent amounts throughout those strips.

For a finite measure of short exchanges on $`(0,r]`$ write its even convolution kernel as $`K`$, with an atom at zero making its mass one. Continue $`a`$ constantly as red on the left and blue on the right. The short-exchange profile $`g`$ is the convolution of this continuation with $`K`$ on the board. Write $`F(u)`$ for the overlap at shift $`-u`$ of the continued colors. Then $`C_g(-u)=(K*K*F)(u)`$ for $`u\ge0`$. Here $`F=C(-\,\cdot)`$ on the positive half-line and $`F\le m`$ throughout $`[-h,\infty)`$. These identities also hold for a signed central atom. [Proof of the convolution identities](opposite-end-exchanges.md#two-convolution-identities)

Every $`u\in N`$ lies in $`(h,L-2h-m]`$. For the upper bound a blue point followed by a red point at distance $`u`$ has to start after the first $`h`$ cells and end before the last $`h`$. At such a shift a transfer of amount $`t(x)\ge0`$ from $`x`$ to $`L-x`$ in the end strips raises the negative overlap of $`g`$ by exactly
```math
\int_0^h t(x)\big(g(x+u)+1-g(L-x-u)\big)\,dx .
```
There is no quadratic term in the transfer here. Both sampled points are strictly between the end strips, where the final feasible profile equals $`g`$. The integral is nonnegative. At the midpoint of a negative plateau of width $`W`$, all arguments of $`K*K*F`$ stay on that plateau if $`2r\le W/2`$. The old value $`m`$ persists or increases. For first variation the short kernel reaches only distance $`r`$, so strict first-order descent is impossible there when $`r\le W/2`$.

Conversely suppose $`r>W/4`$. Choose a fine grid of width $`1/d`$ with $`R=\lfloor rd\rfloor`$ and $`R/d>W/4`$. Use $`S=\sum_{\ell=1}^R V_{\ell/d}`$ and the profile $`g_\epsilon=a+\epsilon S`$. Its kernel $`K_\epsilon`$ is a probability for all sufficiently small positive $`\epsilon`$. It charges every grid displacement from $`-R/d`$ to $`R/d`$. At every negative maximizing fine knot, $`K_\epsilon*K_\epsilon*F`$ is strictly below $`m`$. Otherwise all fine knots in an interval of width $`4R/d`$ would have value $`m`$. If the interval reaches zero, $`F(0)=0`$. If it stays positive, affine interpolation would give a longer negative plateau. All arguments are greater than $`-h`$, where the upper bound on $`F`$ applies.

Take the end transfer $`T`$ supplied by the test. In $`g_\epsilon+M\epsilon T`$, a fixed sufficiently large $`M`$ gives strict negative first variation at all positive maximizing fine knots. At a negative maximizing fine knot where $`S`$ has strict negative slope, that slope persists because $`L_T=0`$. At any other negative maximizing fine knot $`u`$, every $`u\pm\ell/d`$ in the support of the short kernel lies in $`N`$. This follows from the first variation $`2\sum_{\ell=1}^R(F(u-\ell/d)+F(u+\ell/d)-2m)`$. The transfer cost against $`g_\epsilon`$ is the $`K_\epsilon`$-average of its costs against $`a`$ at these same shifts. This follows by substituting the convolution for the two interior samples in the integral and using evenness. All those costs vanish. Thus the strict decrease from the double convolution survives even at a knot with zero first variation. The inactive fine knots have positive slack. Feasibility follows from the transfer signs at the original binary cells and sufficiently small amplitude. Affine interpolation now gives strict descent at every real shift. If $`r>W/2`$, choose $`R/d>W/2`$. The single convolution then already sees a deficit at every negative maximizing fine knot, giving the strict first-order assertion.

For the implementation by ordinary exchanges, write the improving profile as $`a+\epsilon\sum_{\ell=1}^{Ld-1}\beta_\ell V_{\ell/d}`$ on the fine grid, using the depth differences above. Summing all the ordinary distance directions gives $`nd(1-2a)`$. The coefficients $`1/(nd)-\epsilon\beta_\ell`$ are nonnegative for all sufficiently small positive $`\epsilon`$. Adding this combination to $`a`$ gives the complement of the improving profile. Its maximum is the same, with the signs of shifts reversed. The thresholds concern the short exchanges and the physical end transfers. The implementation around the complement may use distances throughout the board. [Earlier complement identity](exchange-distances.md#all-real-distances-in-the-first-order-test)

## Two finite checks on the scope

On the 54-cell word `111110110000011100010000100000001101110111111101011000`, the peak is 13. Every cell occurs in a maximizing pair. The positive maximizing shifts are $`3,6,7,8,9,10,16`$ and the negative magnitudes are $`14,15,16,19`$. The first and last three cells are solid. The transfer $`T_2`$ lowers every positive maximizing knot and is invisible at every negative one. Here $`W=2`$. For the profile $`a+(V_1+T_2)/27`$, the normalized peak decreases from $`13/27`$ to $`9472/19683`$, attained at $`-15,8`$. The ordinary nonnegative implementation uses coefficient zero at distances 1 and 51, $`2/27`$ at 52, and $`1/27`$ at all other native distances.

Direct ordinary mixtures confined to $`[0,1]\cup[51,54]`$ encounter the following exact rows.

| Shift | $`V_1`$ | $`V_{53}`$ | $`V_{52}`$ | $`V_{51}`$ |
|---:|---:|---:|---:|---:|
| $`8`$ | 2 | −2 | −4 | −6 |
| $`-15`$ | 0 | 2 | 2 | 2 |

Give the rows weights $`1/5,4/5`$. At a real allowed distance $`s`$, the weighted slope is at least $`(2/5)\min(1,s,L-s)`$ by interpolation in distance. Also $`\lVert V_s\rVert_1\le2L\min(1,s,L-s)`$. For $`s\le1`$ count the two directions across each color change. For $`s\ge L-1`$ only two end intervals of length $`L-s`$ can participate. Elsewhere the bound follows from $`\lVert V_s\rVert_\infty\le2`$. Any nonzero nonnegative mixture $`v`$ of these directions therefore has weighted slope at least $`\lVert v\rVert_1/(5L)`$. Its absolute quadratic contribution is at most $`\lVert v\rVert_\infty\lVert v\rVert_1`$. Every such direct perturbation with $`\lVert v\rVert_\infty\lt1/(5L)`$ raises at least one of the two counts. The same weighted slope on the individual transfer $`T_2`$ is $`-2/5`$. The signed depth difference followed by the complement construction gives access to a different perturbation. Dilating each cell by any positive integer $`e`$ preserves the normalized improvement and produces $`4e+1`$ consecutive positive maximizing shifts on the original five-member run.

A separate 54-cell word `110011111000010000000111100000000111011111111001011100` has longest run four on both signs. It passes the endpoint, five-in-six and six-in-eight tests. Its maximizing shifts are
```math
-24,-23,-22,-21,-19,-5,-4,\quad 3,4,5,6,8,9,10,11 .
```
All 27 cells of each color occur as endpoints. The rows at $`9,-22`$ on the ordered distances $`1,2,53,52`$ are $`(2,2,-2,-4)`$ and $`(0,-2,2,4)`$. Their equal average rules out strict first-order descent using any distances in $`[0,2]\cup[52,54]`$. It also gives zero on both individual depth transfers $`T_0,T_1`$. At finite amplitude the ordinary move $`a+(V_2+V_{53})/3`$ lowers the full normalized peak from $`13/27`$ to $`116/243`$, uniquely at shift 8. This gives a finite improvement within the tested range despite the first-order obstruction. Both individual transfers increase the count at $`-22`$ by two to first order, so this word fails the sufficient end-transfer test. [Earlier clustering tests](clustered-shifts.md)

Both starting ratios exceed Haugland's upper bound. These examples check the exchange mechanism. The covering test is sufficient, and there are words with opposite end colors that fail it. Finite attainment for all remaining words and the exact value of $`\mu`$ remain open. The individual depth tests, their sharp range consequences and the finite examples are submitted for independent review. The earlier sharp one-sided convolution theorem and complement identity are used as dependencies. The bounded prior-work check covered Haugland, White, the [bounds catalogue](https://teorth.github.io/optimizationproblems/constants/1b.html), the switching-potential discussion, the fixed-mean subdivision note, both permanent branches and the campaign history. [Switching-potential discussion](https://az9713.github.io/proof-foundry/) · [Fixed-mean subdivisions](https://hexagonmath.org/pdf/2612.00872v1) · [Exact checker](check_end_depths.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
