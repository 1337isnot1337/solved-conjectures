# Quantitative shape of nearly saturated separated cross blocks

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). The [exact cross-block obstruction](latin-cross-palette.md) requires full matchings. The following bounds apply even with a growing number of missing labels. They use no minimum separation between points within a block.

Let $`A,B`$ be disjoint sets of $`m\ge 2`$ distinct planar points each, with no repeated distance in any cross row or column. Let $`K+m`$ be the number of cross distances and put $`\epsilon=K/m\le1/4`$. Denote the diameters by $`r,s`$, centroid separation by $`L>0`$, and the squared cross distance range by $`D`$. Write $`a,b`$ for the centroids and $`u=p-a,\ v=q-b`$. Let $`e=(b-a)/L`$, with perpendicular unit vector $`f`$.

**Bounds.**
1. $`D\le 8rs`$. Each block lies in a strip perpendicular to $`e`$ around its centroid: for every $`p,q`$,
```math
  |e\cdot u|/r\le \eta_A=(r+8\epsilon s)/(2L),\qquad
  |e\cdot v|/s\le \eta_B=(s+8\epsilon r)/(2L).
```
2. Put $`x_p=f\cdot u/r,\ y_q=f\cdot v/s`$, and let $`M_A=m^{-1}\sum_p |x_p|`$, $`M_B=m^{-1}\sum_q |y_q|`$. With $`H=16\epsilon+2\eta_A\eta_B`$,
```math
 M_B\,\big||x_p|-M_A\big|\le H\quad(\text{all }p),\qquad
 M_A\,\big||y_q|-M_B\big|\le H\quad(\text{all }q).
```
3. If $`\min(M_A,M_B)\ge c>0`$, the two blocks each lie in two transverse coordinate bands of relative width $`2H/c`$. For $`H<c^2`$, the proportions of points on either side of the centroid differ from $`1/2`$ by at most $`H/(2c^2)`$. In fact a lower bound on just one of $`M_A,M_B`$ suffices asymptotically: if $`\epsilon+(r+s)/L\to0`$ and $`M_B\ge c>0`$, then $`M_A`$ and $`M_B`$ both tend to $`1/2`$.

## 1. The range shrinks to the product of the diameters

Write $`d_{pq}=|p-q|^2`$ and $`\alpha_p=|p-b|^2,\ \beta_q=|q-a|^2`$. The exact decomposition is
```math
 d_{pq}=\alpha_p+\beta_q-L^2-2u\cdot v.
```
For each of $`A`$ and $`B`$, let a row or column mean be the mean of its $`m`$ squared distances. Since every row misses exactly $`K`$ values from the same palette, the range of row means is at most $`KD/m=\epsilon D`$; the same holds for column means. The displayed identity shows these ranges are $`\mathop{\mathrm{osc}}\alpha`$ and $`\mathop{\mathrm{osc}}\beta`$, respectively. Thus $`D\le 2\epsilon D+4rs`$: the mixed term has absolute value at most $`2rs`$ because distance to a centroid does not exceed the diameter. This gives $`D\le8rs`$. Since the mean of the $`e\cdot u`$ is zero, expanding $`\alpha_p=L^2-2L e\cdot u+|u|^2`$ and subtracting its mean gives $`2L|e\cdot u|\le\epsilon D+r^2`$, and analogously for $`v`$.

This proves a direct slack test: $`K/m\ge \mathop{\mathrm{osc}}(\alpha)/D`$ and similarly for $`\beta`$. For example, when the projection widths of both blocks along $`e`$ are at least $`c`$ times their diameters and $`r+s=o(L)`$, one cannot have $`K=o(m)`$. This does not require internal distance information.

## 2. Centered mean absolute deviations

For each $`p`$, let $`W_p=m^{-1}\sum_q |d_{pq}-\overline d_p|`$, where $`\overline d_p`$ is the row mean. For two rows, keep the center fixed at the first row mean. Unmatched terms in the two length lists have equal count at most $`K`$, with function values in $`[0,D]`$. Changing the center to the second row mean costs at most $`\epsilon D`$, by the triangle inequality. Thus $`\mathop{\mathrm{osc}}_p W_p\le2\epsilon D`$.

Row centering in the exact decomposition gives $`d_{pq}-\overline d_p=\beta_q-\overline\beta-2u\cdot v`$. Discarding $`\beta_q-\overline\beta`$ in the mean absolute deviations costs at most $`\epsilon D`$; discarding the longitudinal product costs at most $`2rs\eta_A\eta_B`$. Consequently
```math
 |W_p-2rs\,|x_p|M_B|\le \epsilon D+2rs\eta_A\eta_B.
```
Averaging over $`p`$, then subtracting, gives
```math
 2rs M_B\,\big||x_p|-M_A\big|
 \le 4\epsilon D+4rs\eta_A\eta_B.
```
The other side is identical with the roles exchanged, giving the asserted $`H`$.

For the population assertion, if $`M_B\ge c`$ every $`|x_p|`$ is within $`H/c`$ of $`M_A`$. The projection of a diameter pair of $`A`$ onto $`f`$ has length at least $`r\sqrt{\max(0,1-4\eta_A^2)}`$. This is at most $`2r(M_A+H/c)`$, whereas $`M_A\le 1/2`$ because $`x_p`$ has mean zero and range at most one (its variance is at most $`1/4`$). Thus $`M_A\to 1/2`$ in the given asymptotic regime. Applying the same argument with a lower bound on $`M_A`$ gives $`M_B\to1/2`$. When both are at least $`c`$, none of the coordinates is zero if $`H<c^2`$. The zero mean of $`x_p`$ implies $`|M_A\,m^{-1}\sum_p\mathop{\mathrm{sign}}(x_p)|\le H/c`$, and likewise for $`B`$; this yields the proportion bound.

## 3. An endpoint overlap test with no small-slack assumption

Let $`A_{\rm low}`$ be the points with $`\alpha_p-\min_A\alpha\le4rs`$, and $`B_{\rm high}`$ the points with $`\max_B\beta-\beta_q\le4rs`$. Take $`p_0`$ minimizing $`\alpha`$ and $`q_0`$ maximizing $`\beta`$. For a length shared by row $`p_0`$ and column $`q_0`$, any corresponding $`p,q`$ satisfy
```math
 (\alpha_p-\alpha_{p_0})+(\beta_{q_0}-\beta_q)
  = 2(u_p\cdot v_{q_0}-u_{p_0}\cdot v_q) \le 4rs.
```
Both left terms are nonnegative. Thus at most $`\min(|A_{\rm low}|,|B_{\rm high}|)`$ squared values are shared. The cross palette therefore has at least $`2m-\min(|A_{\rm low}|,|B_{\rm high}|)`$ values. The same bound holds at the opposite corner, i.e. for $`A_{\rm high},B_{\rm low}`$. For instance, if the centroid separation is much larger than the diameters and the normalized longitudinal projections converge empirically to atomless laws on both sides, both overlap bounds are $`o(m)`$: the sets counted by the test project into relative windows of width $`O((r+s)/L)`$ by the centroid expansion.

## Scope

Almost fully matched separated blocks must either have both transverse mean absolute deviations vanishing relative to their diameters or, when either stays nonzero, split into two nearly equally populated thin groups with separation asymptotic to their diameter. This is a necessary condition only. It does not exclude a recursive split or a block whose diameter is dictated by a vanishing fraction of points; nor does it show there are near-saturated blocks in the original conjecture. In particular the cross palette of two larger angular windows can naturally be about twice the window population. The new bounds do not resolve #657.
