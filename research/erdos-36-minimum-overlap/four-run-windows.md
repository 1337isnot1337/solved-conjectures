# Where four consecutive maximizing shifts must occur in Erdős #36

**Partial theorem for ordinary exchanges. Independent mathematical review pending.** We locate extra contacts, two exact neighboring counts and lower bounds on the opposite counts' deficits at the **same** run of four on each sign.

Let $`a`$ be a balanced binary word on $`L=2n`$ unit cells indexed from zero. Extend $`a`$ and its on-board complement $`b`$ separately by zero. Write
```math
 C(k)=\sum_i a_i b_{i+k},\qquad m=\max_k C(k),\qquad K=\{k:C(k)=m\}.
```
Call members of $`K`$ contacts. An ordinary exchange at distance $`s`$ adds a nonnegative multiple of
```math
 V_s(x)=\sum_{h=\pm s}\mathbf1_{[0,L)}(x+h)(a(x+h)-a(x))
```
to the red density on the board. Sum these changes using the original colors. Require the final heights to lie in the unit box. A smaller peak over all **real** shifts rules out attainment of the limiting minimum by this word. See [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) and [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704#page=2).

## The necessary windows

Suppose **no five consecutive signed shifts are contacts**, and no ordinary combination strictly lowers the real peak. By [the four-shift theorem, part 2](four-consecutive-shifts.md) we can orient the word to start with two reds and end with two blues. On **each** sign $`\epsilon`$ there exists a positive integer $`r`$, possibly different for the two signs, with
```math
\begin{aligned}
 C(\epsilon(r+j))&=m &&(j=0,1,2,3),
 \\ C(\epsilon(r-1))&=C(\epsilon(r+4))=m-1.
\end{aligned}
```
Define $`G_j=m-C(-\epsilon(r+j))`$ for $`j=0,1,2,3`$. The following additional conditions hold at those very runs. Vector inequalities are coordinatewise.

* On the **positive** sign, one of the pairs
  ```math
  \{r-3,r-2\},\qquad \{r-2,r+5\},\qquad \{r+5,r+6\}
  ```
  consists of positive contacts. Also $`G\ge(0,1,2,2)`$ or $`G\ge(3,3,2,1)`$.
* On the **negative** sign, at least one of $`r-2,r+5`$ is the magnitude of an additional negative contact. Also $`G\ge(1,1,1,0)`$.

In particular the positive sign must contain six contacts in eight consecutive places, with a run of four inside them. The [earlier density argument](clustered-shifts.md) required six in eight on some sign and five in six on each. The [earlier reflected gap tests](five-consecutive-shifts.md#two-ordinary-exchanges-force-gaps-at-the-reflected-shifts) give other bounds that can apply at different runs. The [second-cell transfer](five-consecutive-shifts.md#the-move) already excludes finite attainment throughout the no-five case. Its formula uses a negative distance coefficient in general. Here the issue is realizing strict improvement by ordinary exchanges alone. These necessary conditions do not decide that question for words satisfying both windows, or for longer runs.

## Two choices of weights

For $`L\le36`$ use the [existing enumeration](clustered-shifts.md#examples-and-limits-of-a-single-exchange) and its [checker](check_four_run_scan.cpp). The four-shift theorem leaves only solid opposite ends with a four-run on each sign. The enumeration verifies a common improving move for all 10,940 such oriented words through that length.

Assume $`L\ge38`$. Then $`m\ge6`$. Otherwise the sum of the counts would satisfy
```math
 n^2\le 2\sum_{j=1}^{2n-1}\min(5,j)=20n-30,
```
impossible for $`n\ge19`$. Read the first and last three bits inward. Up to reversal with color interchange the possibilities are $`111/000,110/000,110/001`$ in that order. Reversal with color interchange preserves every signed count and transports every ordinary exchange. Let $`p`$ count unlike pairs at distance $`L-3`$. The three cases have $`p=3,2,1`$ respectively, since the two strings are paired in reverse order.

Use the following two profiles, one for each sign we want to constrain.
```math
 f=a+\frac1D\left(\sum_{j=1}^4 s_j V_{j/2}+\frac{6t}{p}V_{L-3}\right).
```

| Sign to constrain | $`D`$ | $`(s_1,s_2,s_3,s_4)`$ | $`t`$ |
| --- | ---: | --- | ---: |
| Positive | 194 | (31,17,33,7) | 3 |
| Negative | 301 | (37,34,52,1) | 5 |

The motions are balanced by pair cancellation. Each point has at most one long neighbor, and $`2\sum_j s_j+6t/p\le D`$. Thus the profiles are feasible. Failure of the first profile to improve gives the positive window, and failure of the second gives the negative window.

## Weighted losses

Use $`N=2L`$ half cells and repeat each bit twice to form $`A,B`$. At half-cell knots the new overlap scaled by $`2D^2`$ is the correlation of $`Df`$ with $`D(1-f)`$ on this grid. Between knots it interpolates affinely. Write a signed knot as $`\epsilon q/2`$ with $`q=2k+\phi\ge0`$ and $`\phi=0,1`$.

Put $`H_{\pm j}=s_j`$ for $`1\le j\le4`$, $`H_0=D-2\sum_j s_j`$ and $`W=H*H`$. Entries outside these supports are zero. Before correcting at the ends, use the full-line convolutions $`H*A,H*B`$. Their correlation is the original one convolved with $`W`$. As in the [weighted deficit calculation](clustered-shifts.md#weighted-deficits-and-the-contribution-at-the-ends), make ten weights $`w_i`$ starting at zero, indexed from 0 to 9. For each $`-8\le z\le8`$ write $`z+\phi=2v+u`$ with $`u=0,1`$. Add $`(2-u)W_z`$ to slot $`4+v`$ and $`uW_z`$ to the next slot if nonzero. Symmetry permits this rule on either sign. The total is $`2D^2`$. The loss from $`2D^2m`$ before correcting is
```math
 \sum_{i=0}^9 w_i d_i,\qquad
 \ell_i=k-4+i,\qquad d_i=m-C(\epsilon\ell_i).
```
A ten-bit mask $`z_i`$ marks contacts by ones. It has no five consecutive ones, and $`d_i\ge 1-z_i`$ by integrality.

## Correction for interior lags

Consider $`9\le q\le N-12`$ on the positive sign and $`10\le q\le N-12`$ on the negative sign. For the latter swap the two colors and compute the correlation at positive lag. Write $`a',b'`$ for the colors in that order after any swap. Let $`x,y`$ be the first and last six half-cell bits of the first color read inwards. Put $`s_5=s_6=0`$ and $`u_j=0`$ except for $`u_6=6t/p`$.

The correction to the first convolved color at the left end, numbered from zero in half cells, is
```math
 P_i(x,y)=
 \begin{cases}
 -\sum_{j=-i}^4 s_j x_{i+j}, & -4\le i\lt0,
 \\ \sum_{j=i+1}^6 (s_j x_i+u_j(y_{j-1-i}-x_i)), & 0\le i\le5,
 \\ 0,&\text{otherwise}.
 \end{cases}
```
This removes the exterior values, restores missing neighbors and adds the long exchange. The correction to the second color at the right end, read inwards, is $`P(1-y,1-x)`$. See the [end formula](four-consecutive-shifts.md#the-contribution-from-the-board-ends).

For $`q\ge10`$ the first color's right correction and the second color's left correction cannot meet a partner, even in the full smoothed supports, which extend four half cells outside. At positive $`q=9`$ these same corrections are entirely on board since both wrong colors vanish on the four outer half cells at their respective ends. They can be dropped directly from the actual product since their partners would be off board and they cannot pair with each other in this order. The two remaining corrections cannot meet since their separation is at least $`N-11`$. Thus only two terms remain, each pairing a correction with the opposite smoothed color.

Group $`H*P(x,y)`$ and $`H*P(1-y,1-x)`$ into coefficients $`U_i,V_i'`$, putting the entry at offset $`z`$ into slot $`i=4+\lfloor(z+\phi)/2\rfloor`$. The correction to the scaled correlation is exactly
```math
 \sum_{i=0}^9 \big(U_i b'_{\ell_i}+V_i' a'_{L-1-\ell_i}\big)
 \ \le\ E=\sum_i (U_i^++(V_i')^+).
```
Indeed convolution with $`H`$ can be moved to the other factor by symmetry, and grouping just identifies the original bit at each partner. All $`\ell_i`$ are on board.

Here are the integer bounds. Each pair is in phase order 0, 1. The loss column minimizes $`\sum w_i(1-z_i)`$ over the masks. The three positive caps $`E`$ are in the stated end order. The negative cap is the same at both phases for all three ends.

| $`D`$ | Minimum loss | Positive, first | Positive, second | Positive, third | Negative |
| ---: | --- | --- | --- | --- | ---: |
| 194 | 14078, 14052 | 15060, 16294 | 15044, 16024 | 14448, 15214 | 13968 |
| 301 | 31190, 30204 | 31112, 29420 | 31060, 30082 | 28592, 28540 | 36120 |

In particular the first move is strict on every interior negative lag, and the second is strict on every interior positive lag.

## Lags near zero and the outer boundary

For $`q>N-12`$ there are at most eleven half-cell pairs, so the new scaled count is at most $`11D^2\lt2D^2m`$. For signed half-cell indices $`-9,\ldots,8`$ the correction, including products of the end corrections, is affine in the unspecified original bits. Indeed every end correction is fixed by the six prescribed end bits, and the other factor in each cross term is linear in the colors. Only the first and last ten native cells can enter, since the furthest relevant half-cell index measured from either end is $`5+9+4=18`$. Thus it suffices to compute on $`L=38`$.

Start with every unspecified red bit zero. Compute the new scaled correlation minus the full-line convolution, then add all positive increments obtained by switching one unspecified bit at a time from this base. This bounds the correction without imposing balance. For the loss, take the maximum of $`1-z_i`$ and the following floors at the indicated **signed** shifts. Use 6 at zero, 1 at $`-1`$ and 2 at $`-2`$. The latter two follow from the end colors and
```math
 C(j)-C(-j)=\sum_{h=0}^{j-1}(a_h-a_{L-1-h})\qquad(0\le j\le L),
```
by cancellation of red autocorrelations. Minimize the weighted sum over the same masks. In the stated end order the minimum margins of loss over correction on these lags are $`(2378,8337,9704)`$ for the first move and $`(714,12188,12173)`$ for the second. Hence only interior lags on the specified sign can prevent strict improvement.

## Recovering the contacts and gaps

The following finite comparisons complete the argument. They use [the exact checker](check_four_run_windows.py) and the existing convolution and correlation routines.

1. Enumerate the ten-bit masks with no five consecutive ones. Retain those with slack $`R=E-\sum_i w_i(1-z_i)\ge0`$. For each mask keep starts $`h=1,\ldots,5`$ of four ones with the required additional contacts in the mask and $`\min(w_{h-1},w_{h+4})>R`$. Every retained mask has at least one such start. Both flanks are noncontacts. An additional unit of deficit at either would cost more than the entire slack, so both deficits equal one at a failing lag.
2. Put $`\delta_i=a'_{\ell_i}-a'_{L-1-\ell_i}`$. At fixed $`\delta_i=-1,0,1`$ the largest possible correction in slot $`i`$ is respectively
   ```math
    U_i+V_i',\qquad \max(U_i,V_i'),\qquad 0.
   ```
   Its cost is the slot's contribution to $`E`$ minus this maximum. Enumerate all nine increments $`\delta_0,\ldots,\delta_8`$ of total cost at most $`R`$, ignoring any cost in slot 9. Costs are nonnegative, so a prefix over budget can be discarded. Allowing inconsistent repeated bits only enlarges this list.
3. Set $`S_0=0`$ and $`S_{i+1}=S_i+\delta_i`$. By the difference identity, $`C(\epsilon\ell_i)-C(-\epsilon\ell_i)`$ equals $`S_i`$ plus a constant independent of $`i`$. At contacts this difference is the nonnegative reflected gap. Thus at each contact a lower bound on the gap is
   ```math
    S_i-\min_{j:z_j=1}S_j .
   ```
   For every retained assignment the four bounds at some kept start dominate one of the specified vectors on that sign. Take $`r=\ell_h`$ there. The positive or negative contacts in the statement have strictly positive magnitudes since zero is never a contact.

For reproducibility each table entry gives the number of masks and the number of retained increment assignments summed over these masks.

| $`D`$ | Ends | Phase 0 | Phase 1 |
| ---: | --- | ---: | ---: |
| 194 | 111/000 | 16, 84 | 12, 505 |
| 194 | 110/000 | 16, 112 | 12, 722 |
| 194 | 110/001 | 4, 24 | 12, 324 |
| 301 | 111/000 | 20, 5868 | 20, 5076 |
| 301 | 110/000 | 20, 15624 | 20, 10908 |
| 301 | 110/001 | 20, 11340 | 20, 8748 |

## Examples and checks

On the [118-cell example](five-consecutive-shifts.md#an-endpoint-test-example-with-a-sharp-threshold-for-real-distances) the first move lowers the raw peak by $`254/(2\cdot194^2)`$. Distance six alone already improves that example.

Swap its cells 28 and 46, indexed from zero. The peak is still 29 and the contacts are
```math
 -52,-51,-50,-48,-47,-46,-45,\qquad 6,10,11,16,17,18,19,21.
```
Every cell belongs to a maximizing pair. There are five contacts in six on each sign, with six in eight only on the negative sign. The positive window therefore fails. The first move lowers the raw peak by $`885/(2\cdot194^2)`$. In both examples the new peak is attained only at $`-95/2`$.

Run `python3 -I -O -B check_four_run_windows.py` in this directory with Python 3.12. It checks the tables, all the window and gap comparisons, the two profiles and full endpoint coverage on the modified word. The short-board step uses the separate [earlier scan](clustered-shifts.md#examples-and-limits-of-a-single-exchange). These are author checks. The general exchange question and the exact minimum in [Erdős #36](https://github.com/1337isnot1337/solved-conjectures/issues/1278) remain open.
