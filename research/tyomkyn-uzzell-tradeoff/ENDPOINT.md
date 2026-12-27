# The extra single vertex at the two-part endpoint

This refines the [two-active-part formula](DOUBLE.md) for [Tyomkyn and Uzzell's Question 5.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf#page=22) at $`\alpha=2/r`$. It uses the same written inputs, in particular the [rigidity lemma](WINDOW.md#1-rigidity-of-the-main-choices). The question at general orders remains open.

Use the notation of [DOUBLE.md](DOUBLE.md), with $`r\ge4`$ fixed and $`n`$ sufficiently large. Assume

```math
 \left|\log_d(n/r)-m\right|\le\xi,\qquad
 H\le 2d^m+P,\qquad P=\sum_{j=1}^{q-1}j^m,
```

where $`\xi`$ satisfies the bounds of [Section 2](DOUBLE.md#2-net-savings-and-distinct-representatives) at the endpoint. Write $`\rho`$ for the remainder after dividing the integer numerator in the formula for $`H`$ by $`m-1`$, so $`0\le\rho\le m-2`$. Put

```math
 N=n-2,\qquad U=\min\left(\lfloor N/r\rfloor,d^m+m+1\right),
 \qquad \Delta=t_r(N)-U(N-U)-t_{r-1}(N-U).
```

**Theorem.** The largest number of vertices without twins is

```math
                   S=2+rm+H+\mathbf1_{\{\Delta\le\rho\}} .
```

Here $`\Delta`$ is the least loss of cross edges needed to fit one part into $`d^m+m+1`$ vertices. When $`n/r\le d^m`$ this loss is zero, recovering the earlier endpoint. Above a power the answer can depend on the remaining edge budget.

## 1. Paying for the extra vertex

By (2) of [DOUBLE.md](DOUBLE.md#1-the-construction) and $`\alpha\xi\lt C/2`$, we have $`H=2n/r-\Theta(n/L)`$. With the same balanced parts allocate the $`H-P`$ active users as evenly as possible. The capacity assumption ensures both active counts are at most $`d^m`$. Both are $`n/r-\Theta(n/L)`$, so the required words fit and every part has many unmarked nonusers. The construction has deficit $`D_*-\rho`$ and $`2+rm+H`$ singles.

If $`\Delta\le\rho`$, take part $`A`$ of size $`U`$ and balance the other parts. Since the number of cross edges is half the difference between $`N^2`$ and the sum of squares of the part sizes, the sum of squared deviations from $`N/r`$ is $`2\Delta+O_r(1)`$. Thus $`U=N/r+O_r(\sqrt m)`$. Give part $`A`$ exactly $`U-m-1\le d^m`$ users. Part $`B`$ gets

```math
                H-P-(U-m-1)=n/r-\Theta(n/L)
```

users, fitting both the available space and $`d^m\ge U-m-1=n/r-O_r(m)`$. The active counts accommodate all numerical words and prescribed ordinary words as $`q^m=o(n/L^2)`$. Part $`A`$ has one unmarked nonuser. Every other part has at least two. The same clique, saturation and twin checks apply. The deficit is $`D_*-\rho+\Delta`$, and the unique nonuser in $`A`$ gives one extra single.

## 2. What saturation forces in the active parts

The balanced construction gives the lower bound needed in Sections 2–4 of [DOUBLE.md](DOUBLE.md). Hence those arguments apply to any extremal graph. In particular, the coordinate cliques are $`E_{As}=\{b_s\}\cup Q_s`$ and $`E_{Bs}=\{a_s\}\cup Q_s`$. The pivots are nonadjacent, and in each active part all but $`O(m^2)`$ of the numerical words occur among the chosen representatives.

We claim that in each active part there are at most $`d^m`$ **single users**, including vertices outside the original core. Take any user $`x`$ of part $`A`$. Add a missing edge from $`x`$ to a pivot or to a different part. A resulting forbidden clique must use one pivot and one vertex in each part.

If its marks contain no whole $`Q_s`$, there are at least $`q^{m-d}`$ numerical words avoiding those marks as omissions. Indeed at most $`d`$ marks occur, and every constrained coordinate allows some letter. Thus a representative in $`A`$ with a suitable word can be chosen outside every component of the missing-pair graph $`R`$ containing another clique user. This discards at most $`d`$ additional words, since the representatives lie in distinct components. We may also exclude $`x`$ itself. The representative sees both pivots, all the clique marks including any $`b_s`$, and all the other unmarked clique vertices. Replacing $`x`$ gives a forbidden clique in the original graph. Consequently any such edge addition must let the clique contain some complete $`Q_s`$.

If $`x`$ sees $`z_B`$, the foreign pivot condition in Section 2 of [DOUBLE.md](DOUBLE.md) forces a miss in each $`Q_s`$. Fix one miss there. Adding $`xz_A`$ if absent, or adding any missing cross edge other than these fixed omissions, still leaves a miss in every $`Q_s`$. This is impossible by the preceding paragraph. Thus $`x`$ sees both pivots and has exactly those numerical omissions.

If $`x`$ sees only $`z_A`$, adding a missing cross edge at $`x`$ gives a forbidden clique using $`z_A`$. Its marks must include some whole $`E_{As}`$. Otherwise, by rigidity an ordinary core single in $`A`$ sees all its marks. This single sees every unmarked part vertex of the clique outside $`A`$ and can replace $`x`$, a contradiction. Since $`x`$ initially misses a member of every $`E_{As}`$, each added edge must have filled the unique omission in its coordinate. If these omissions were all numerical, adding $`xz_B`$ would still leave a miss in every $`Q_s`$, again impossible.

In both cases the word determines all cross misses and both pivot contacts. Equal words in $`A`$ give twins. The same proof holds in $`B`$, proving the claim.

## 3. Necessity of the budget test

[Section 5](DOUBLE.md#5-vertices-missing-both-pivots) bounds the number of single nonusers by one. A numerical part cannot supply that one. Indeed the foreign-pivot estimate in that section uses only $`mh\ge D_*-O(n)`$, $`h-h_{\mathrm s}=O(m)`$ and the core estimates to give $`o(n)`$ users in each numerical part. None of those steps requires $`\alpha\lt 2/r`$.

Suppose the upper value $`2+rm+H+1`$ is attained. Then $`h_{\mathrm s}=H`$ and all pivots and marks are single. Let $`D_0`$ be the difference between $`t_r(N)`$ and the number of complete cross edges with the actual part sizes. Retaining this loss in (3) of [DOUBLE.md](DOUBLE.md) gives

```math
              D_0+(m-2)(h-h_{\mathrm s})\le \rho\le m-2 .
```

For large $`m`$ this leaves at most one nonsingle user. Such a user could have no twin. Every mark and pivot is single, and a nonuser has no pivot neighbor. Hence all users are single. By Section 2 here, the part containing the single nonuser has size at most $`d^m+m+1`$.

For fixed part size $`x`$ the complete cross count is at most $`x(N-x)+t_{r-1}(N-x)`$. This is nondecreasing up to $`\lfloor N/r\rfloor`$, by moving one vertex from a largest other part into the smaller one and balancing the others. Its maximum subject to $`x\le d^m+m+1`$ is therefore attained at $`U`$. Thus $`\Delta\le D_0\le\rho`$, as required.

## 4. Both outcomes occur arbitrarily far out

Let $`u=d^m+m+1`$. The orders below have $`n/r=d^m+O_r(m)`$, so they meet the logarithmic test and, by (2) of [DOUBLE.md](DOUBLE.md), have $`H\lt 2d^m`$ for large $`m`$.

Take $`n=r(u+1)+2`$ and the next order $`n+1`$. In both cases $`\Delta=1`$, by moving a vertex between two parts of size $`u+1`$ in a balanced partition of the nonpivot vertices. The two numerators defining $`H`$ differ by $`(2/r)m+O_r(1)`$. Indeed the budget difference has this size by the mean value theorem, and $`t_r(n)-t_r(n-2)`$ changes by $`O_r(1)`$. The difference lies strictly between zero and $`m-1`$ for large $`m`$. At least one remainder is positive, so an imbalance genuinely buys the extra single.

Instead take $`n=r(u+1+\lceil2\sqrt m\rceil)+2`$. The balanced part sizes off the pivots are equal, so the squared deviations give $`\Delta\ge(1+\lceil2\sqrt m\rceil)^2/2\gt\rho`$. No extra single is possible.

## Finite checks

[`check_double.py`](check_double.py) includes 7,220 direct maximizations of the capped cross count. It also checks graphs at $`r=4`$, $`m=4`$ and $`n=350,351,352`$. In each case $`H=145`$ and $`\Delta=1`$, with $`\rho=0,1,2`$ respectively. The script verifies the integer budget floors by powers, constructs the balanced example for the first order and the adjusted examples for the other two, and checks their deficits, singles and saturation. These are construction and arithmetic checks only. The theorem makes no claim of optimality at those small orders. This endpoint extension is a written proof with the same [partial Lean verification](DOUBLE.md#verification-and-scope) as the underlying formula.
