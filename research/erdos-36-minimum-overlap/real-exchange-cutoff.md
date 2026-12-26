# Exact tests for real exchange distances in the minimum overlap problem

**Research toward Erdős #36. Independent mathematical review is pending.** For a given upper limit on exchange distance, two finite tests control the continuum. The first tests strict first-order descent. The second tests every linear inequality in the overlaps at integer lags, at arbitrary feasible amplitude. The second includes quadratic effects and uses one common rounding of the entire exchange measure.

Consider the balanced partition

```text
0000011010010111111011101110111000010000
```

Use unit cells, with a 1 for red. Its peak count is 8. Its maximizing integer lags are

```math
K=\big(\{-16\}\cup[-14,-11]\cup[-6,-1]\cup[1,4]\cup[6,14]\cup[16,18]\big)\cap\mathbb Z.
```

Every cell belongs to a maximizing pair. The [endpoint test](plateau-exchanges.md#a-necessary-condition-on-sums-of-maximizing-shifts) gives $`8/20+8/20=4/5`$. The real maximizing magnitudes are exactly $`[1,14]\cup[16,18]`$ by affine interpolation.

| Question on this partition | Result in cell units |
|---|---|
| Strict first-order descent at all real maxima with distances at most $`R`$ | Possible exactly when $`R\gt26+285942431/1791152158`$ |
| Finite improvement at integer distances | Minimum required range 5 |
| Finite improvement at arbitrary real distances | Impossible through $`49/12`$, possible through 5 |
| Necessary size of a move through 25 that improves the peak | The change of the red density has essential supremum in absolute value greater than $`1/2144`$ |

Thus **even arbitrary reweighting of all maximizing distances can fail at first order**, although a finite combination of five of those distances lowers the full peak. This goes beyond the [obstruction to using a specified distribution](contact-averaging.md) on a different word. The example already exceeds [Haugland's upper bound](https://arxiv.org/abs/1609.08000) for the limiting ratio. It tests a proposed universal method. It does not settle general exchange descent, finite attainment or the value of the limiting constant.

## Notation

Let $`a,b`$ be complementary binary step functions on a board of $`2n`$ unit cells, both of mass $`n`$. Extend both by zero. Put $`C_f(t)=\int f(x)(\mathbf{1}_{\mathrm{board}}-f)(x+t)\,dx`$. Write $`C=C_a`$. At distance $`s\ge0`$ let $`V_s(x)`$ sum $`a(x\pm s)-a(x)`$ over the on-board neighbors of the on-board point $`x`$, with zero off board. An exchange is $`v=\int V_s\,d\nu(s)`$ for a finite nonnegative measure supported in $`[0,R]`$. Every exchange preserves mass and points inward. At finite amplitude require $`0\le a+v\le1`$ almost everywhere.

```math
C_{a+v}(t)-C(t)=B_v(t)-\int v(x)v(x+t)\,dx,\qquad
B_v(t)=\int v(x)\big(b(x+t)-a(x-t)\big)\,dx .
```

Negative slope on the compact set of real maximizing lags suffices for an improvement at small positive amplitude. Indeed, the slope stays uniformly negative in a neighborhood by continuity. Elsewhere there is positive slack and the quadratic term is uniformly bounded. An improvement excludes this word from attaining the limiting ratio, using the continuous formulation after division by $`n`$. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

## Finite tests for an arbitrary real distance limit

Discard null distances beyond the board. Put $`u=R-\lfloor R\rfloor`$ and $`h=\min(u,1-u)`$.

**First-order test.** In the game minimizing the worst slope at real maximizing lags, use probability measures on distances, including zero. One may restrict both the distances and the maximizing lags to fractional parts

```math
0,\quad h,\quad 1-h
```

with 1 identified with 0. Keep only distances in $`[0,R]`$ and lags that actually maximize. The finite game has exactly the continuum value.

Indeed, with the lag fixed, the slope of $`V_s`$ is piecewise affine in $`s`$. Within each cell the two moving exchange cuts occur at the fractional part of $`s`$ and its reflection, and each summand is integrated separately against a fixed kernel. Its breaks occur only at integers and at the fractional parts of the lag and its reflection. Interchanging the roles gives the corresponding statement for the lag. At the selected lags one can therefore project every distance onto the two surrounding selected distances by linear interpolation, preserving every tested slope. The cap itself is a selected distance. Conversely, a mixture on the selected distances has its worst active slope at a selected lag, since each maximizing interval has integer endpoints. This proves the equality and recovers [integer projection](exchange-distances.md#all-real-distances-in-the-first-order-test) when $`R`$ is integral.

In particular the infimum of the feasible ranges for strict first-order descent, if finite, is algebraic. On each open half-unit interval of caps the indices and all cut orderings in the test are fixed. The matrix entries are affine in the cap with rational coefficients, by integrating constant values over the pieces. The existence of nonnegative weights of sum one giving strictly negative slopes is a semialgebraic condition over the rationals by real quantifier elimination. The endpoints of the resulting intervals are algebraic.

**Finite-amplitude test.** The vector $`(C_{a+v}(k))_{k\in\mathbb Z}`$ of any feasible exchange is an average of such vectors from feasible exchanges supported at distances in $`[0,R]`$ with fractional parts

```math
0,\quad h,\quad 1/2,\quad 1-h .
```

Consequently every linear inequality in these overlaps holds for all allowed real exchanges if and only if it holds on this finite distance set. The same statement holds on a refined lag grid after changing cell units. This is an exact assertion about linear inequalities. Different members of the average may have different worst lags.

**Proof.** Cut the within-cell interval at the distinct points $`0,h,1/2,1-h,1`$. From each nonempty open piece in the left half choose a uniform point, then use its reflection in the corresponding piece on the right. Use these same samples in every cell and for every exchange distance. For a distance $`j+y`$, $`0\le y\lt1`$, replace $`y`$ by the cut point that has the same samples strictly below it as $`y`$ does. There is exactly one, allowing 1 as a carry. No atom lies on a sample almost surely, and the set of distances tied with a sample has measure zero almost surely. The rounding is monotone and fixes the cap and all the cut points.

For the backward neighbor at sample $`r`$, the cell index is determined by whether $`y\gt r`$. For the forward neighbor the comparison is with $`1-r`$. Both samples are in the list. After rounding, the same neighbor indices hold throughout the open piece containing $`r`$, including the same decisions about missing neighbors. Pushing the entire measure forward thus copies the original sampled density onto each corresponding piece. These densities are feasible almost surely, since there are finitely many samples and cells. Mass is preserved by each rounded exchange.

An integer shift pairs the same within-cell coordinate in two cells. Its product of densities on a rounded piece is the original product at the common sample, with zero contribution outside the board. Its expectation, multiplied by the piece length, gives exactly the original integral there. Summation proves the assertion simultaneously at every integer lag. This argument extends the [grid approximation](exchange-grid.md) in a different direction. It preserves the sampled overlap vector in expectation at finite amplitude without an approximation error.

## Finite amplitude on the 40-cell partition

At $`R=49/12`$ the finite-amplitude test gives 17 positive distances $`j/12`$ with $`1\le j\le49`$ and $`j\bmod12\in\{0,1,6,11\}`$. List them in increasing order and denote the corresponding exchanges by $`v_i`$. Work in twelfths of a cell, repeating each bit twelve times. Write $`[x,y]_s=\sum_l x_l y_{l+s}`$ with zero extension.

Give the lags $`(-4,7,10,11,12,13)`$ weights $`p=(6,5,73,25,22,22)`$, respectively. Define

```math
d_i=\sum_k p_k\big([v_i,b]_{12k}-[a,v_i]_{12k}\big),\qquad
Q_{ij}=\sum_k p_k[v_i,v_j]_{12k}.
```

On the second twelfth of red cell 35 (cell indices start at zero), the losses are $`w=(0,1,2,\ldots,2)`$. The [integer check](check_real_exchange_cutoff.py) gives

```math
d=(0,0,0,0,0,0,0,0,29,174,319,348,349,354,359,360,328),
\qquad Q_{ij}+Q_{ji}\le d_i w_j+d_j w_i
```

for all 289 ordered pairs. In particular, for nonnegative feasible weights $`z`$, $`w\cdot z\le1`$. The weighted overlap change in twelfth-cell units satisfies

```math
d\cdot z-z^{\mathsf T}Qz\ge(d\cdot z)(1-w\cdot z)\ge0.
```

The finite-amplitude test transfers this one inequality to every feasible measure through $`49/12`$. All six tested lags originally maximize, so the full peak cannot fall.

In the other direction the profile

```math
a+(V_1+V_2+2V_3+2V_4+3V_5)/22
```

is feasible with peak $`3871/484=8-1/484`$. This proves the sharp integer range. The simpler choice $`a+(V_1+\cdots+V_6)/13`$ has peak $`1347/169`$. Both checks use every signed integer lag and affine interpolation. The exact real range for finite improvement remains open between the stated bounds.

## A quantitative gap near the original word

Weight the active lags $`(-5,-4,-3,-2,-1,7,8,9,10)`$ by $`(3,5,3,2,1,9,14,15,15)`$. The weighted slope of $`V_j`$ is at least one at every integer $`1\le j\le25`$, by direct sums. At zero it vanishes. By interpolation it is at least $`\min(1,s)`$ for each real distance $`s`$ through 25.

All exchanges at a point have the same weak sign. Also $`\|V_s\|_1=2(C(s)+C(-s))\le32\min(1,s)`$, using interpolation from zero for the first cell. Thus the weighted change for any such exchange $`v`$ is at least

```math
\|v\|_1\left(\frac1{32}-67\|v\|_\infty\right).
```

Here 67 is the sum of the weights and each quadratic term is bounded by $`\|v\|_\infty\|v\|_1`$. Strict improvement therefore requires $`\|v\|_\infty\gt1/2144`$. This also rules out escaping the first-order obstruction by changing the ratios of the short exchanges as the amplitude tends to zero in the supremum norm.

## Sharp first-order cutoff

Let

```math
D=3582304316,\qquad U=571884862,\qquad t=U/D,\qquad R_*=26+t.
```

**Lower bound.** In the order $`I=(-5,-3,1,2,4,6,7,8,9,10)`$, weight the lags by

```text
334099125  227418122    1847878  131610371  320777006
505347114  703226821  996275534 1026938157  646637838
```

Their weighted slope at integer distances vanishes through 9 and is strictly positive from 10 through 26. Its values at 26 and 27 are $`U`$ and $`U-D`$. Linear interpolation makes it nonnegative for all real distances through $`R_*`$. No positive mixture through that range can be strictly negative on all of $`I`$. The sum of these weighted slopes over all integer distances is positive as well, so adding the uniform exchange cannot help at first order.

**Upper bound.** The following construction handles the interiors of the maximizing intervals. Start with weight one at $`26+t`$ and weights $`H_j/D`$ at $`j=1,\ldots,9`$, where $`H`$ is

```text
1264348064 1183774192 728004747 315444861 1175234274
 121488279  737092216 678144717 926671886
```

Insert the following additional weights divided by 50. For each insertion of weight $`c`$ at $`j+y`$, subtract $`(1-y)c`$ from the weight at $`j`$ and $`yc`$ from the weight at $`j+1`$.

| $`j`$ | Numerator at $`j+t`$ | Numerator at $`j+1-t`$ |
|---:|---:|---:|
| 1 | 4 | 11 |
| 3 | 3 | 0 |
| 5 | 3 | 0 |
| 6 | 0 | 4 |
| 7 | 1 | 3 |
| 8 | 2 | 0 |

The resulting direction $`v_*`$ has nonnegative coefficients. The subtractions preserve every integer slope. Direct evaluation gives nonpositive slopes at all integer contacts, with equality precisely on $`I`$. At all 42 lags $`k+t,k+1-t`$ with $`k,k+1\in K`$ the slope is strictly negative. To reproduce these evaluations, split every cell at $`t,1-t`$. At the tested lags the direction and kernel are constant on each open piece, so just multiply midpoint values by piece lengths and sum.

Finally put

```math
w=3V_1+V_2+V_3+V_4+V_5+V_6+V_7+V_9+6V_{27}.
```

Its largest integer contact slope is $`-1`$. In $`v_*+\epsilon w`$ combine the two long distances into a single distance of weight $`1+6\epsilon`$ at

```math
26+t_\epsilon,\qquad t_\epsilon=\frac{t+6\epsilon}{1+6\epsilon}.
```

This preserves all integer slopes by interpolation on $`[26,27]`$, so they are strictly negative at the maximizing knots. On each maximizing unit interval the only possible interior breaks of the new slope have fractional parts $`t,1-t,t_\epsilon,1-t_\epsilon`$. At these points the values tend to the strictly negative values checked above, by joint continuity in lag and distance. Hence all real maximizing lags have strictly negative slope for sufficiently small positive $`\epsilon`$. The new distance tends to $`R_*`$ from above, establishing sufficiency for **every** larger cap.

## Reproduction and scope

Run `python3 -I -O -B check_real_exchange_cutoff.py` here. The [checker](check_real_exchange_cutoff.py) uses integers and rational numbers, with no optimizer or third-party dependency. It verifies the word and all certificate data. The rounding, interpolation and perturbation arguments are written proofs. Independent mathematical review is pending. There is no Lean verification.

The [earlier range examples](exchange-range.md) separate first and second order for other partitions. The [decreasing-weight obstruction](monotone-exchanges.md) restricts relative weights. The [contact averaging example](contact-averaging.md) permits reweighting on the same support to succeed already at first order. Here every first-order mixture of maximizing distances fails, including those on all uniform refinements after rescaling. The arguments concern exchanges from the original word in one step. They place no restriction on iterations that recompute the directions at a changed profile.
