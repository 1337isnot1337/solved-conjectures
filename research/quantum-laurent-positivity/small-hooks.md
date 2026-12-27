# Three more pairs of multiplicities

For $`(A,B)=(2,2),(2,3),(4,2)`$ the [hook-length bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/hooks.md) and its [extension](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/hook-extension.md) give
```math
 (v^2-1+v^{-2})W\in\mathbb N[v^{\pm1}]
```
for every positive $`k`$, at both parameters $`v^2,v^3`$. Here $`W`$ is the local alphabet of multiplicities $`2A,3B`$ on $`[2]_v,[3]_v`$ respectively, with both sign twists. We assume the same numerical hard Lefschetz, duality and character inputs. We give the arithmetic to make the bounds reproducible without a search.

## Four and six vertices

For $`A=B=2`$ one has $`n=12k-10`$. The generating series for $`U`$ is
```math
 (1-z)^{-1}(1-z^2)^{-2},\qquad U_n=\binom{6k-3}{2}.
```
The minimum costs in the definition of $`C`$ for $`u=1,2,3,4`$ are
```math
 5k-3,\quad 6k-5,\quad 6k-4,\quad 4k-2.
```
Indeed the minimum sizes on the second side are $`5,3,2,1`$ respectively, and $`e_M(w)`$ for $`w=0,\ldots,6`$ runs through $`0,2,3,3,3,2,0`$.

For $`k=1`$ this gives $`C=1`$ and $`n=2`$. For the last required comparison, $`\gamma_{\delta+2}=\gamma_{\delta+3}\ge V_1=1`$ by symmetry and monotonicity. Their combined contribution $`2\gamma_{\delta+2}+\gamma_{\delta+3}`$ is at least $`U_2=3`$.

For $`k\ge2`$ we have $`C=4k-2`$. Retaining three unit factors and two factors of length two in the denominator after cancellation gives
```math
 2V_C\ge 2\binom{4k-1}{2}+4\binom{4k-3}{2}
 \ge \binom{6k-3}{2}.
```
For the first inequality use zero or one part of size two. For the second the difference is $`30k^2-47k+20>0`$. This proves the claim.

## Four and nine vertices

For $`(A,B)=(2,3)`$ the second reflection sends $`k=1`$ to $`(2,1)`$, already covered. Assume $`k\ge2`$. Then $`n=18k-17`$ and $`C=4k-3`$. Indeed for $`u=1,2,3`$ the minimum second-side sizes are $`7,5,3`$ and the losses are bounded by $`1+7,2+7,1+7`$, respectively. At $`u=4`$ the minimum occurs at one selected variable in the block of size four. The two series are
```math
 U(z)=\frac1{(1-z)(1-z^2)^2(1-z^3)},\qquad
 V(z)=\frac{z}{(1-z)^3(1-z^2)^3(1-z^3)^3(1-z^4)(1-z^5)(1-z^6)} .
```

For $`k=2`$ we have $`C=5`$, $`n=19`$. The unique tuple of selected block counts attaining cost five is $`(2,2,1,0,0)`$. Formula (2) of the extension therefore gives
```math
 \gamma_{\delta+6}\ge V_6-1=99,\qquad U_{19}=166.
```
Thus $`2\gamma_{\delta+t}\ge U_t`$ also for $`6\le t\le19`$ by monotonicity.

For $`k\ge3`$, summing over parts of size three gives
```math
 U_n=\sum_{j=0}^{\lfloor n/3\rfloor}
        \binom{\lfloor(n-3j)/2\rfloor+2}{2}
 \le (9k-5)^3/9 .
```
Indeed each summand is at most half the square of $`9k-13/2-3j/2`$. Integrate the corresponding decreasing function with positive part inside the square from $`-1`$ to infinity.

Put $`m=2k-2`$, $`b_j=\binom{m+j}{5}`$. A lower bound for $`V_C`$ is the coefficient of $`z^{2m}`$ in
```math
 (1+3z^3+z^4+6z^6)\frac{(1+z)^3}{(1-z^2)^6}.
```
It equals $`b_5+3b_4+10b_3+12b_2+18b_1`$. At $`k=3,4`$ this gives $`594,3528`$ respectively. Twice these values exceeds the upper bound for $`U_n`$. For real $`k\ge4`$ the logarithmic derivative of each binomial polynomial is at least $`5/(k+3/2)`$, which is at least $`3/(k-5/9)`$. Thus the comparison persists.

## Eight and six vertices

For $`(A,B)=(4,2)`$ the first reflection at $`k=1`$ gives $`(2,2)`$. Assume $`k\ge2`$. Then $`n=24k-22`$ and $`C=6k-3`$. To see the latter, for $`u=1,\ldots,8`$ the minimum second-side sizes are $`6,5,4,3,3,2,1,1`$. The first-side losses are $`3,6,7,8,7,6,3,0`$ and the second-side losses are the same as in the first case. The two series are
```math
 U(z)=\frac1{(1-z)(1-z^2)^2(1-z^3)(1-z^4)},\qquad
 V(z)=\frac{z}{(1-z)^3(1-z^2)^2(1-z^3)^4(1-z^4)^2(1-z^5)^2}.
```
At $`k=2`$ their coefficients give $`U_{26}=903`$ and $`V_9=582`$, which suffice.

For $`k\ge3`$ the box estimate in the extension gives
```math
 U_n\le(24k-10)^4/1152.
```
Put $`m=3k-2`$ and $`b_j=\binom{m+j}{4}`$. For $`V_C`$ use the coefficient of $`z^{2m}`$ in
```math
 (1+4z^3+2z^4+2z^5+10z^6+8z^7+11z^8)
 \frac{(1+z)^3}{(1-z^2)^5}.
```
This drops some positive terms from the generating series. The coefficient is
```math
 b_4+3b_3+14b_2+26b_1+67b_0+41b_{-1}.
```
Even the last four terms at $`m=7`$ give $`6544`$, whose double exceeds $`62^4/1152`$. The ratio of each of these four terms to $`(8m+6)^4=(24k-10)^4`$ increases for $`m\ge7`$. Indeed the logarithmic derivative of $`b_j`$ is at least $`4/(m+j-3/2)`$ by convexity of the reciprocal, and $`j\le2`$. This completes the comparison.

## Consequence for the frozen degree

In the [previous bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/equal-slopes.md) a new single letter of width two required $`A,B\ge2`$, $`3\nmid A`$, with $`r_1\ge2A+6B`$ and $`r_6\ge3B`$. We can now exclude all three pairs just treated since their output gives strings. The remaining cases have $`r_1\ge22`$ and $`r_6\ge6`$. At width three we require $`A,B\ge2`$ with $`B`$ odd, $`r_1\ge6A+3B`$ and $`r_6\ge2A`$. Removing $`(2,3)`$ gives $`r_1\ge27`$ and $`r_6\ge4`$.

Thus in the [criterion for divisors of six](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/six.md) we may take the four excluded lower bounds to be
```math
 (0,1,1,0),\qquad (27,1,0,4),\qquad (22,0,1,6),\qquad (49,0,0,10).
```
With only compatibility integers 1 and 6 this proves positivity through total frozen degree 58 under the stated inputs. It does not prove all degrees.
