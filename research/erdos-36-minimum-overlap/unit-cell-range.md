# How many consecutive maxima can a one-cell exchange lower?

**Partial theorem for Erdős #36. Independent mathematical review pending.** Among all balanced binary partitions on which some mixture of real exchange distances through one cell lowers the peak, the most consecutive maximizing shifts possible is **nine with matching end colors and fourteen with opposite end colors**. Both bounds are attained. In the matching case, from six consecutive maxima onward, a single strict linear test in one variable decides the whole range through one cell. A single distance of one cell suffices whenever the answer is yes in that case.

A sufficient test also treats opposite end colors with arbitrarily many consecutive negative maxima. For larger distances we give a necessary condition on the colors seen in moving windows along each maximizing run. None of these statements determines the exact limiting ratio or decides unrestricted descent.

## The test

Use the notation of [the half-cell theorem](half-cell-range.md). On $`L=2n`$ unit cells let $`a`$ be the red indicator with sum $`n`$, $`b`$ its on-board complement, both extended by zero. Write
```math
 C(x)=\int a(t)b(t+x)\,dt,\qquad m=\max C,\qquad d_k=m-C(k).
```
A contact is an integer $`k`$ with $`d_k=0`$. It is interior if $`k-1,k+1`$ are also contacts. Length counts knots, so a run of length $`N`$ has width $`N-1`$. A distance column $`V_s`$ sums the changes $`a(t\pm s)-a(t)`$ over on-board neighbors of each board point. We add nonnegative mixtures to the original word, preserving mass and requiring final values in the unit box. Range $`r`$ permits any real distances through $`r`$. All impossibility results allow finite nonnegative measures. All improvements use finite sums and control every real lag. By the continuous formulation a strict improvement excludes attainment of the limiting ratio at this partition. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

Put $`J_i=a_i-a_{i-1}`$ for $`1\le i\lt L`$, zero elsewhere, and $`T_k=\sum_i J_iJ_{i+k}`$. Test the strict inequalities
```math
  T_{k-1}+\theta T_k+T_{k+1}\lt0
    \qquad(k\text{ interior}).
\tag{1}
```

* **Necessary.** If at least five consecutive shifts maximize, any improvement of range one forces (1) for some real $`\theta`$.
* **Sufficient.** A solution with $`\theta>1`$ gives an ordinary improvement at distances $`1`$ and $`1/2`$, for any run lengths or end colors. With matching end colors a solution with $`\theta>0`$ suffices and only distance $`1`$ is needed.
* **Matching ends.** If the longest run has length at least six, existence of any real solution of (1) is equivalent to improvement of range one.
* **Opposite ends.** Orient red on the left and blue on the right, with $`h\ge1`$ solid cells of the indicated color at each end. If (1) holds for $`\theta>1`$ on just the **positive** interiors, the exact condition at any range $`1\le r\le h`$ is $`4r>W`$, where $`W`$ is the longest negative maximizing width, zero if absent.

The thresholds of nine and fourteen concern the original range of one. All distances and widths scale together if the board is dilated.

## Reducing all real distances through one cell

Put $`D_k=d_{k-1}+d_{k+1}-2d_k`$ for $`|k|\lt L`$ and $`D_{\pm L}=0`$. Set $`\rho=T+D`$. For the tail $`F(t)`$ of the measure of distances strictly exceeding $`t`$, define
```math
 X=\int_0^1 F(t)\,dt,\qquad Y=X-2\int_0^1 F(t)^2\,dt,\qquad
 Z=\int_0^1 F(t)F(1-t)\,dt.
```
At each integer lag $`|k|\lt L`$ the overlap after the change satisfies
```math
 C'(k)-m=-d_k-XD_k+YT_k+Z(T_{k-1}+T_{k+1}).
\tag{2}
```
Indeed the change is still a sum of odd strips at the internal jumps. Each jump contributes $`J_i F(t)`$ at distance $`t`$ to its left and the negative of that to its right. A segment of length at most one crosses at most one jump in either direction up to endpoints. Contributions from the two directions can overlap and are added. The cell means equal $`X V_1`$, giving linear term $`X(T_k-D_k)`$ by [the jump identity](half-cell-range.md#two-neighboring-jumps-at-a-real-lag). In the autocorrelation, aligned strips give $`2T_k\int F^2`$. Neighboring strips overlap on opposite halves, contributing $`-Z`$ times the two neighboring correlations. All others miss. Subtracting gives (2).

If $`Z=0`$, no weight lies beyond $`1/2`$, since a positive tail there gives a positive product around $`1/2`$. Five consecutive maxima exclude this case by the half-cell theorem. At interior knots both deficits $`d_k,D_k`$ vanish, so division by $`Z>0`$ proves necessity with $`\theta=Y/Z`$.

## From the interior inequalities to an actual exchange

For positive $`k\lt L`$, the endpoint identity gives
```math
 \rho_k=P_k-P_{k-1},\qquad P_i=a_0 b_i+b_{L-1}a_{L-1-i}.
\tag{3}
```
For negative lags interchange colors and use the magnitude. Also $`\rho_0=\rho_{\pm L}=0`$. A sum of consecutive $`\rho`$ on one sign has absolute value at most $`B=2`$, or $`B=1`$ with matching end colors. In a triple centered at zero the sum is at most two, since across the two signs the four endpoint multipliers sum to two.

Take $`p=1/(\theta+2)`$ and start with $`g=a+pV_1`$. Using (2), $`X=p,Y=p^2\theta,Z=p^2`$, and replacing $`T`$ by $`\rho-D`$ gives
```math
\begin{aligned}
 (C_g(k)-m)/p^2 &\le R_k -d_{k-2}-d_{k+2}
 \\ &\quad -2\theta(d_{k-1}+d_{k+1})-(\theta^2+2)d_k,
 \\ R_k&=\rho_{k-1}+\theta\rho_k+\rho_{k+1}.
\end{aligned}
\tag{4}
```
At the outer indices the convention for $`D_{\pm L}`$ can only strengthen the upper bound since the actual second difference there is nonpositive. For $`\theta>1`$, $`R_k\le2\theta`$ by the triple and single bounds. At interior contacts (1) gives strict improvement directly by (2). An inactive integer remains strict, since $`\theta^2+2>2\theta`$. At any other contact $`d_{k-1}+d_{k+1}\ge1`$. Equality with $`m`$ requires $`D_k=1`$ and $`\rho_k=2`$, hence $`T_k=1`$.

No two such equalities can be adjacent by (3). At each equality, $`C_{a+tV_1}(k)-m`$ is identically zero in $`t`$. Its constant and linear coefficients vanish and it is zero at $`p`$. In particular its derivative at $`p`$ is zero. As $`g`$ is constant on cells, the derivative at $`g`$ in the original column $`V_{1/2}`$ is also zero, by its mean $`V_1/2`$. The autocorrelation of this column at $`k`$ equals $`T_k=1`$. Thus adding $`\epsilon V_{1/2}`$ lowers each equality exactly by $`\epsilon^2`$. The other integer and half-integer lags were strict by interpolation and remain so for small enough $`\epsilon>0`$. We can require $`p+\epsilon\lt1/2`$, which ensures feasibility. The half-grid check controls all real lags.

For matching ends and $`\theta>1`$ the equality case is impossible. If the available solution is in $`(0,1]`$, choose one with $`2/3\lt\theta\le1`$. Indeed every interior $`T_k`$ is $`0`$ or $`\pm1`$ by (3), so a strict bound on $`\theta`$ in (1) has an integer endpoint. For $`k\ne0`$ now $`R_k\le 2-\theta\lt2\theta`$ by writing it as the triple sum minus $`(1-\theta)\rho_k`$. At zero $`R_0\le2\lt\theta^2+2`$. The same proof gives strictness with $`g`$ alone.

For the opposite-end assertion the construction so far needs only the positive inequalities to lower the whole nonnegative side. Write $`R(t)`$ for the overlap at $`-t`$ with the red function continued constantly by one on the left and zero on the right, and blue by its complement. Then $`R(t)=C(-t)`$ for $`t\ge0`$ and $`R\le m`$ on $`[-h,\infty)`$. By the [opposite-end formula](opposite-end-exchanges.md#two-convolution-identities) the new negative overlap for $`t\ge0`$ is $`(K*K*R)(t)`$, where $`K`$ has weights $`p`$ at $`\pm1`$, $`\epsilon`$ at $`\pm1/2`$ and positive remaining mass at zero. For $`t\ge1`$ this is at most $`m`$ since $`t-2\ge-h`$. Equality requires $`R(t)=m`$ by the central mass. For $`0\le t\le1`$ there is strict slack before adding the half-cell column, since zero and $`-1`$ are inactive by $`C(1)-C(-1)=1`$ and (4) applies. Keep the slack by taking $`\epsilon`$ small.

The [uniform-kernel argument of Theorem 3](half-cell-range.md#opposite-end-colors-and-longer-ranges) now applies. Every remaining equality has magnitude greater than $`h`$. Mix in a small amount of the uniform grid kernel through $`s\le r`$ with $`4s>W`$. The mixed convolution is nonnegative and samples only values at most $`m`$ at old equalities. The uniform convolution square gives a strict loss there since its grid window is wider than $`W`$. Use an even subdivision and interpolation as in that proof. Conversely the midpoint of a negative plateau of width at least $`4r`$ is unchanged even for a signed central weight.

## Counting the possible run lengths

Work at positive lags by swapping colors if needed. On a maximizing run $`l,\ldots,u`$, the $`N-1`$ symbols $`P_l,\ldots,P_{u-1}`$ belong to $`\{0,1\}`$ with matching ends and $`\{0,1,2\}`$ otherwise. If $`N\ge5`$, necessity of (1) at $`l+2,\ldots,u-2`$ gives a strict decrease of the $`N-3`$ consecutive scores
```math
 P_{i-1}+\theta P_i+P_{i+1},\qquad l+1\le i\le u-2 .
\tag{5}
```
Indeed their differences are (1) by (3), since each of the three knots used is interior. With binary symbols there are at most six scores, giving $`N\le9`$.

With five consecutive binary symbols $`a,b,c,d,e`$ and $`\theta\le0`$, two consecutive strict decreases are impossible. The first precludes $`b>c`$, since then $`b-a+\theta(c-b)+d-c\ge0`$. Likewise $`c\le d`$. If $`c=0`$ then $`b=0`$, and the first decrease forces $`d=0`$, precluding the second. If $`c=1`$ then $`d=1`$ and the second forces $`b=1`$, precluding the first. Thus $`N\ge6`$ and (1) imply $`\theta>0`$ with matching ends. This proves the asserted equivalence.

For ternary symbols each comparison is $`b-a+\theta(c-b)+d-c\lt0`$. Its nonconstant part has slope $`\pm1`$ or $`\pm2`$, and the constant has absolute value at most four. Every feasible strict list therefore holds for one of the eighteen values $`\theta=(2j+1)/4`$, $`-9\le j\le8`$. The following finite recurrence gives at most thirteen symbols, hence $`N\le14`$. Start a path at any triple. Append $`d`$ when the displayed inequality holds and continue from $`(b,c,d)`$. The score strictly decreases, so there are no cycles. The maximum number of symbols is three plus the longest path length in edges. The [checker](check_unit_cell_range.py) uses integer comparisons and also retains the maximizing strings.

| Representative values of $`4\theta`$ | Maximum symbols |
| --- | --- |
| $`-17,-15,-13,-11,-9,-7,-5,-3,-1`$ | 7 |
| $`1`$ | 9 |
| $`3`$ | 11 |
| $`5,7`$ | 13 |
| $`9,11`$ | 10 |
| $`13,15,17`$ | 9 |

## Examples and sharpness

All three examples use ordinary weights. The [verifier](check_unit_cell_range.py) reconstructs their entire overlap curves by exact arithmetic on the indicated grids.

* **Nine contacts with matching ends.** On `10100010111101111000000101` every cell is an endpoint of a maximizing pair. The peak is six on $`-6,\ldots,-3,-1,1,3,\ldots,11`$. Condition (1) gives $`1\lt\theta\lt2`$. The profile $`a+2V_1/7`$ has peak $`292/49`$ at $`6,7,8`$.
* **Fourteen contacts with opposite ends.** On the word below the peak is 24 exactly at $`15,\ldots,28`$. The thirteen symbols are `2221211101000`. The same profile $`a+2V_1/7`$ has peak $`1174/49`$.
* **Five on one sign and six on the other.** On `110000101000101001111111100100` the peak is seven on $`-14,-12,\ldots,-7,1,\ldots,5,7`$. Every cell is a maximizing endpoint. The positive inequalities give $`2\lt\theta\lt4`$, while at $`-10`$ all three entries of (1) vanish. With $`h=2`$ and $`W=5`$ the sharp condition is $`r>5/4`$. The profile $`a+(5V_{1/2}+12V_1+5V_{3/2})/70`$ has peak $`2741/392`$ at $`-19/2`$.

Here is the 96-cell word in the second example.

```text
111010000111111000101011111111111111111111111000000000000000000000000001010111111000011110100000
```

## A necessary window condition for any range

Fix $`r>0`$, $`q=\lceil2r\rceil`$, and again put the maximizing run on the positive sign. An ordinary improvement through $`r`$ requires that the following $`N-2q+1`$ windows, when present, are all distinct. We use the windows
```math
  \left((a_{j+i},a_{L-1-j-i})\right)_{i=1-q}^{q-1},
  \qquad l+q-1\le j\le u-q .
\tag{6}
```
In particular $`N\le2q-1+4^{2q-1}`$. This test permits arbitrary color changes within the end strips. If the colors are solid through $`r`$ at each end, it suffices to use $`P_j`$ and the $`q-1`$ sums $`P_{j-i}+P_{j+i}`$, $`1\le i\lt q`$, in place of a window. Then replace the exponential term by $`2\cdot3^{q-1}`$ with matching ends or $`3\cdot5^{q-1}`$ otherwise.

Here is a direct real-distance proof related to the [integer boundary formula](reflected-end-strips.md). We may assume $`N\ge2q+1`$. Let $`\nu`$ be the distance measure, $`K`$ the even measure on the line with that weight at positive distances and their reflections and remaining mass at zero, possibly negative. Put $`A=K*a`$, $`B=K*b`$. The actual red and blue profiles differ from these convolutions only within distance $`r`$ of either board endpoint. At $`l+q\le k\le u-q`$ the two error terms cannot meet each other, since $`2r\le k\le L-2r`$. Also $`[A,B]_k=(K*K*C)(k)=m`$, because the whole sampling window lies on the plateau. Here brackets denote the overlap of the two indicated functions.

The two cross terms therefore give exactly
```math
\begin{aligned}
 C'(k)-m=\int_{(0,r]}\int_0^s\big[&
 a(x)\{B(k+x)-B(k+x-s)\}
 \\ &+b(L-x)\{A(L-k-x)-A(L-k-x+s)\}\big]\,dx\,d\nu(s).
\end{aligned}
\tag{7}
```
Indeed at the left end red restores the missing-neighbor mass at $`x`$ and subtracts the same exterior convolution mass at $`x-s`$. At the right end blue does the reflected operation. The other two errors have no partner. No smoothness of $`\nu`$ is used.

Expand the two convolutions. For integer $`k`$ this gives a fixed linear form in $`(b_{k+i},a_{L-1-k-i})`$ for $`-q\le i\lt q`$, with coefficients independent of $`k`$. The sampling offsets are between $`-2r`$ and $`2r`$, and the integration in $`x`$ ignores endpoints. In each coordinate the coefficients sum to zero by the subtractions. Thus the right side is $`S_k-S_{k-1}`$ for a single linear form $`S_j`$ on the window in (6). For coefficients $`c_i`$ simply use $`\sum_{t=i}^{q-1}c_t`$ at offset $`i=1-q,\ldots,q-1`$ in that coordinate, using the complemented first bit. Strict improvement forces strict decrease of the scores, proving distinctness.

For solid ends the two multipliers in (7) are constant. Integration of each difference over $`x`$ takes a right interval minus the equal left interval in the lag coordinate. Even convolution preserves this antisymmetry, so the common coefficients on $`P_{k+i}`$ obey $`c_{-1-i}=-c_i`$. The tail sums above are then symmetric around offset zero. This gives the stated compression and the counts.

## Verification and limitations

Run `python3 -I -O -B check_unit_cell_range.py` from this directory. The checker also compares (2) with direct exchanges on 1,911 refined profiles and tests (7), with the full convolution baseline, at 13,951 lags. The finite comparisons illustrate the identities. The arguments for arbitrary measures use integration and the finite score inequalities.

The [five-count identity](four-consecutive-shifts.md) is the weight $`1/3`$ case of (4) away from the boundary. Earlier work also gave a [first-order test](opposite-end-exchanges.md) on solid ends and a [finite test](real-exchange-cutoff.md) for linear combinations of overlaps at integer lags. The present test uses one scalar across all interior knots, controls the other lags in the stated sufficient range and counts possible consecutive scores. The [source review](review.md) and [campaign record](https://github.com/1337isnot1337/solved-conjectures/issues/1278) give the comparison for this open problem. These are author checks. No Lean verification or main-branch result is claimed.
