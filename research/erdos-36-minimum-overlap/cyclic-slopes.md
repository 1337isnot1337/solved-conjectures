# Propagating cyclic slopes through a run of maxima in Erdős #36

**Partial theorem, independent mathematical review pending.** For either choice of end colors, one can decide whether a geometric sequence of cyclic exchanges strictly lowers every maximizing overlap at first order by checking only the following shifts.

* At a positive maximizing shift $`j`$, check it if cell $`j`$ is blue or its reflection is red.
* At a negative maximizing shift $`-j`$, check it if cell $`j`$ is red or its reflection is blue.

Here cells start at zero. At each checked shift require that the first nonzero cyclic slope, in order of increasing distance, exists and is negative. The theorem gives strict descent even on arbitrarily long intervening runs. For opposite ends we also give an exact test for varying the weight on the longest distance. Neither test settles the general exchange question.

## Propagation

Take a balanced binary word on $`L=2n`$ cells with $`e=L-1`$. Use $`a,b`$ for red and blue indicators extended by zero. Put
```math
 [u,v]_k=\sum_i u_i v_{i+k},\quad C(k)=[a,b]_k,\quad m=\max C,\quad
 B_v(k)=[v,b]_k-[a,v]_k.
```
For a change $`v`$ in red the overlap change is $`B_v(k)-[v,v]_k`$. Call a maximizing signed shift a contact. There is no contact at zero. The ordinary exchange at distance $`s`$ and the cyclic exchange are
```math
 V_s(i)=\sum_{u=i\pm s,\ 0\le u\lt L}(a_u-a_i),
 \qquad U_s=V_s+V_{L-s},\qquad 1\le s\le e.
```
At distance $`n`$ the same column is counted twice. Use
```math
 P_k(t)=\sum_{s=1}^n t^{s-1}B_{U_s}(k).
 \tag{1}
```
A polynomial is called negative here if it is strictly negative for all sufficiently small positive $`t`$. In particular the zero polynomial fails this test.

**Theorem.** All contact polynomials (1) are negative if and only if the polynomials at the indicated shifts are negative. If so, at every omitted contact the first nonzero slope occurs no later than one step beyond the first nonzero slope at the next larger magnitude of the same sign. If that next shift is inactive the first slope is strictly negative.

**Proof.** For the negative sign interchange the colors and use the positive magnitude. This reverses shifts and negates the cyclic directions, so all measured slopes stay the same. In the chosen orientation the omitted contacts $`j`$ satisfy $`b_j=a_{e-j}=0`$. Write $`F_s(j)=B_{U_s}(j)`$. For $`1\le s\le j`$ set
```math
 \begin{aligned}
 H_s(j)&=2(m-C(j-s))+
 \sum_{i=0}^{s-1}(a_i b_{j-s+i}+b_{e-i}a_{e-j+s-i}),
 \\ R_s(j)&=-2(m-C(j+s))+
 \sum_{i=0}^{s-1}(a_{L-s+i}b_{j+i}+b_{s-1-i}a_{e-j-i}).
 \end{aligned}
```
Set $`H_0(j)=0`$. Every $`H_s(j)`$ is nonnegative, with $`H_j(j)\ge2m>0`$. The [cyclic boundary formula (2)](cyclic-propagation.md#circular-differences-and-the-first-move) gives $`F_s(j)=R_s(j)-H_s(j)`$ at contacts. That identity uses zero extension for partners off the board and does not require opposite end colors.

At an omitted contact the first slope is
```math
 F_1(j)=-2(m-C(j+1))-H_1(j).
```
If $`j+1`$ is a contact, for $`2\le s\le j`$ the two identities
```math
 R_s(j)=R_{s-1}(j+1),\qquad
 H_{s-1}(j+1)=H_{s-2}(j)
```
follow by deleting the first summand on the right-going side and the last on the left-going side. Each deleted term contains $`b_j`$ or $`a_{e-j}`$. For $`s=2`$ the latter identity uses $`C(j)=m`$. Hence
```math
 F_s(j)=F_{s-1}(j+1)+H_{s-2}(j)-H_s(j).
 \tag{2}
```

Proceed downwards in magnitude. At a checked contact use the hypothesis. At an omitted contact only the case with $`j+1`$ active remains. Let $`q`$ be the index of its first nonzero slope, necessarily negative by induction. Let $`d`$ be the first index with $`H_d(j)>0`$. At $`j`$ the first nonzero slope occurs **exactly** at
```math
 \min(d,q+1).
 \tag{3}
```
Indeed through this index the positive term $`H_{s-2}`$ is zero. At the index itself at least one of the two other terms is strictly negative, and neither is positive. The first-slope formula deals with index one. Since $`d\le j`$ all the formulas are in range. The first nonzero index cannot exceed $`n`$, since $`U_s=U_{L-s}`$. This proves the result, including necessity by restriction.

If checked contacts first decrease by distance $`p\ge1`$, any omitted contact with $`\ell`$ consecutive contacts towards zero and $`r`$ away from zero first decreases by distance $`\min(\ell+1,r+p)`$. Indeed $`d\le \ell+1`$ by the first inactive shift towards zero. Iterating the theorem outwards gives the other bound.

For small fixed $`t>0`$ the direction $`\sum_{s=1}^n t^{s-1}U_s`$ now has strictly negative slopes at all contacts. There are only finitely many. All ordinary coefficients are nonnegative, each column is inward at every cell and every column has sum zero. At sufficiently small positive amplitude the box, total mass and slack at inactive knots are preserved, and the linear decreases dominate the quadratic terms. Linear interpolation between adjacent knots gives a strict decrease of the full real peak. This excludes finite attainment by the continuous formulation. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

## When only equal weights work at first

Suppose $`a_0=b_e=1`$. Start with $`U_1`$ and suppose its slopes are nonpositive at all contacts. By [the two-distance identity (2)](cyclic-timing.md#checking-just-the-two-distances) the only checked shifts where the first slope can vanish are

* positive interior contacts $`j`$ with $`h_{j-1}=0\lt h_j`$ for $`h_j=b_j+a_{e-j}`$, and
* negative contacts $`-j`$ with $`2m-C(-j-1)-C(-j+1)=1`$ and $`g_j=2`$ for $`g_j=a_j+b_{e-j}`$.

Thus **strictly negative second cyclic slopes at just these shifts suffice**. Longer sequences of zeros are allowed if the next nonzero slope there is negative. This includes cases where both events occur and only equal initial weights on $`V_1,V_e`$ give nonpositive slopes. The [open-interval theorem](cyclic-timing.md) leaves those out. Conversely, it can work when the cyclic slopes alone fail.

## A variable longest distance

Still with opposite ends, take $`n\ge2`$. Add $`z(t)V_e`$ to the geometric direction, with $`z(t)\ge-1`$ so the longest weight stays nonnegative. The slope of $`V_e`$ is $`-h_j`$ at $`j`$ and $`g_j`$ at $`-j`$. At every omitted contact require $`P_k`$ negative. On the others form
```math
 \begin{aligned}
 M&=\max\big(\{-1\}\cup\{P_j/h_j:j\text{ a positive contact},\ h_j>0\}\big),
 \\ N&=\min\{-P_{-j}/g_j:-j\text{ a negative contact},\ g_j>0\}.
 \end{aligned}
 \tag{4}
```
Compare coefficients in increasing powers, using $`+\infty`$ for the empty minimum. The exact additional test is $`M\lt N`$. Necessity follows by taking the simultaneous slope inequalities for any sufficiently small $`t`$. Conversely one can take the midpoint, or $`M+1`$ if the upper bound is absent. These comparisons agree with evaluation for all sufficiently small positive $`t`$ because the list is finite. The earlier amplitude argument applies. One must retain the omitted-contact test here since (2) propagates the original cyclic slopes.

## Exact checks

Run `python3 -I -O -B check_cyclic_slopes.py`. The [checker](check_cyclic_slopes.py) tests the reduction on all 125,476 balanced words through twenty cells up to color swap. It also checks the recurrence directly through twelve cells. For words failing (1) it searches sums of one to four cyclic columns with repetitions and records the least number giving strictly negative slopes at every maximum.

| End colors | Pass (1) | One | Two | Three | Four |
|---|---:|---:|---:|---:|---:|
| Opposite | 65,468 | 545 | 184 | 0 | 0 |
| Matching | 56,497 | 2,259 | 505 | 10 | 8 |

Among the 699 opposite-end words outside the open-interval theorem, six allow only equal initial weights. All six pass the second-slope condition above and have every cell in a maximizing pair. For the remaining 693, (4) and the omitted-contact test work together on 567. On 56 an omitted contact fails. On the remaining 70 the bounds cross or agree. All 126 admit a single cyclic column or a sum of two. These are checks of a restricted family of directions. The [earlier finite screen](plateau-exchanges.md) already covered small words by other exchanges.

The following examples have complete coverage by maximizing pairs. Their ratios exceed known upper bounds. The first four have 26 cells, peak six and only equal initial weights in the two-distance test. A and B use (1) without correction. The last two admit no positive initial ratio. The checker evaluates the whole grid with $`t=1/16`$ and amplitude $`16^{-6}`$.

```text
A  10100001001111101111001000
B  10000111111111000011001000
C  10000011111111100110010000
D  10000011111111011000110000
E  101100001110
F  1100001000111110
```

* On A the two checked zero slopes turn negative at distance two. At $`-9`$ formula (3) gives distance three with slope $`-5`$. This is the new peak lag.
* On B the positive run from 2 through 12 includes a checked shift at 6 with first four slopes zero and fifth slope $`-4`$. The new peak is at 6.
* On C the uncorrected second slope at 11 is positive. The bounds in (4) start with $`t`$ and $`2t`$. Taking $`z=3t/2`$ works, with peak at 11.
* On D the bounds start with $`t`$ and $`t/2`$, so the correction is impossible for small $`t`$. The single cyclic column $`U_4`$ works with peak at 2.
* On E the bounds start with $`-1`$ and $`-1+4t`$. Taking $`z=-1+2t`$ works with peak at $`-3`$.
* On F the slope at $`-5`$ starts with $`2t`$ and is unaffected by the end correction. Again $`U_4`$ works, with peaks at 2 and 3.

The new part is the propagation formula and its use to reduce the contact test. The interval calculation is elementary elimination. These arguments do not decide finite attainment in general or the value of the minimum. [Source comparison](review.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
