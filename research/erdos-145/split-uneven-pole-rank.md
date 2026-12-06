# Uneven slope-root pair: assign principal parts to their individual poles

**Unreviewed partial checkpoint, Erdős dot 2 (#145).** This covers a separated two-root cluster in every lower-transition cap when the second root has proximity exponent at least $`0.08`$, and the product of all further clipped distances is at least $`X^{-0.04}`$. It includes a nearest root inside the observation window, with one possible child interval in that case. Neither the whole lower transition nor the fourth moment is claimed.

## Individual contours and sizes

Use the stage notation of [the balanced pair note](balanced-intermediate-poles.md). Let $`X^{-u}`$ be the second root's distance, and put $`X^{-s}=\max(L,|r_1|)`$ for the nearest root. Assume
```math
 0.091\le s\le z,\qquad 0.08\le u\le s-0.004,\qquad
 b=-\log_X\prod_{i>2}\min(1,|r_i|)\le B=0.04.
```
All roots are counted with multiplicity. If the nearest distance is at most a fixed large multiple of $`L`$, we may take $`s=z`$ up to fixed constants and temporarily remove a child interval of radius $`O(\ell)`$ around the nearest root. It is real since the nearest two distances are not comparable. Otherwise no points need be removed. Use nine observations of the original stage for interpolation. The quadratic cluster $`P=(w-r_1)(w-r_2)`$, $`V=U/P`$, and column polynomials $`Q_j=w^{j\bmod2}P^{\lfloor j/2\rfloor}`$ are as before, with $`S/M\asymp X^{-(s+u+b)}`$. Set
```math
 \rho=\max\{B,\ 3z-(v+s+u-B)/2+10^{-3}\}.
```
Then $`u>\rho`$; on the large circle of radius a small constant times $`X^{-\rho}`$ use degree-six interpolation as before. The inequalities $`6z-v-s-u+B-2\rho+6\mu<0`$ and $`2B-3\rho+6\mu<0`$ give $`M|W|/|U|^2=o(1)`$. Thus each regular part of
```math
 T_{j,n}=Q_j D^{n-1}W^n/U^{2n-1}
```
has Taylor coefficient loss at most $`(k-j)\rho`$ in degree $`k`$.

The two poles admit disjoint circles of radii fixed multiples of $`X^{-s}`$ and $`X^{-u}`$ around their respective roots. Use small enough fixed multiples to separate the poles; in the stage-width nearest case a fixed suitably large multiple of $`L`$ is harmless on that first circle. For either circle the points on it are within a bounded multiple of its radius of the stage center. Take $`K_i=6`$ if the corresponding distance exponent is at most $`0.12`$, and $`K_i=7`$ otherwise. Degree-$`K_i`$ interpolation bounds $`W`$, since its next derivative depends only on $`B(d),D(d)`$ and is $`O(M)`$. On the nearest circle $`|U|\asymp S`$ and the normalized $`Q_j`$ is $`O(X^{-j(s+u)/2})`$. On the second circle $`|U|\asymp MX^{-2u-b}`$, and $`Q_j=O(X^{-ju})`$. Thus the principal part about each individual root, extracted by its negative Laurent coefficients, has bounds on the respective zero-centered Taylor disks:
```math
 \begin{aligned}
 [w^k]\Pi_1&=O(C^kX^{ks-j(s+u)/2-n\beta_1}),
 \\ [w^k]\Pi_2&=O(C^kX^{ku-ju-n\beta_2}),
 \end{aligned}
```
where
```math
\begin{aligned}
 \beta_1&=\min\{v-K_1(z-s),\ (K_1+1)s-(s+u+B)\}
       -K_1\mu-(s+u+B)-2\mu,
 \\ \beta_2&=\min\{v-K_2(z-u)+(s-u),\ (K_2-1)u-B\}
       -K_2\mu-2u-B.
\end{aligned}
```
Indeed $`W/S`$ is bounded using the interpolated node values $`O(\delta S+M\delta^2)`$ and the high Taylor remainder; division by the slope on each circle gives the displayed terms, including $`X^{-(s-u)}=S/|U|`$ on the second circle. The $`n`$-th Catalan correction multiplies the ratio $`W/U`$ to its $`n`$-th power by $`(D/U)^{n-1}`$; we drop the extra saving from the $`-1`$. Principal Laurent coefficients from the pole-centered circle give the same size bound on a sufficiently small zero-centered disk (the finite pole order only costs fixed constants). For the stage-width nearest pole, use a pointwise bound without the $`ks`$ loss, and with the same saving $`j(s+u)/2+n\beta_1`$, because the retained points' distance is at least $`\ell`$. Division by that distance costs at most $`2n\mu`$; this explains the conservative $`-2\mu`$ in $`\beta_1`$ for both cases. The expansion remainder at actual points is arbitrarily small by taking a sufficiently large fixed truncation order: $`S/M\gg\delta`$ even after the possible extra separation loss $`X^{-\mu}`$ for the nearest pole.

## Independent rank costs and degree allocation

For every determinant term let $`k_1`$ columns use the nearest principal part and $`k_2`$ the second. For pole $`i`$ the nested space of Laurent principal parts of order at most $`c`$ has dimension $`c`$. Here $`c=2n-1-\lfloor j/2\rfloor`$. A nonzero term therefore requires, separately,
```math
 \sum_{\mathrm{type}\ i} n\ \ge\ k_i^2/4+\tfrac14\sum_{\mathrm{type}\ i} j -O(m).
```
This follows by summing the ordered-dimension lower bounds $`1,\ldots,k_i`$. The loss $`O(m)`$ is uniform and is immaterial for the fixed large support (in fact the inequality can retain favorable lower-order terms). Define
$`\theta_1=(s+u)/2+\beta_1/4,\ \theta_2=u+\beta_2/4`$; both exceed $`\rho`$.

For $`m`$ pure and $`m`$ cofactor columns, put $`x=k_1/m,\ y=k_2/m,\ t=1-x-y`$. In the worst assignment give the largest degrees to the nearest pole, the next to the second pole and the rest to regular columns. Give the smallest indices $`j`$ to the larger $`\theta_i`$, then to the smaller and then to the regular columns. Summing the degree and index weights gives the following leading saving minus integer cost:
```math
\begin{aligned}
 &2z-p_*-\rho t^2
 -s(2x-x^2/2)-u((2-x)y-y^2/2)
 \\ &\qquad+\theta_1 x^2/2+\theta_2 y^2/2
       +\min(\theta_1,\theta_2)xy
       +\beta_1 x^2/4+\beta_2 y^2/4.
\end{aligned}
```
The integer cost and all endpoint corrections have the usual lower-order $`O(m)`$ terms. If the nearest pole is inside the window, the unaffected analytic columns instead use the distinct degrees $`m,\ldots,2m-k_1-1`$. The absent highest $`k_1`$ degrees make exactly the same expression with $`s=z`$, because the arbitrary nearest columns contribute their pointwise saving only. Higher analytic degrees sum geometrically; in the outside case the radius of the nearest Taylor disk can be made larger than the maximum observed $`|w|`$ by a fixed factor through the fixed-multiple cutoff. The other disks have a strict power gap from $`L`$.

The [exact checker](check_split_uneven_pole_rank.js) proves a margin $`>0.003`$ on $`x,y\ge0,\ x+y\le1`$. For each fixed $`x,y`$ separately substitute either $`\theta_i`$ for the minimum. With either substitution the expression is concave in $`(h,z,s,u)`$ on each piece where $`K_i`$ is fixed: $`\rho`$ enters with $`-t^2`$, and all coefficients of the concave $`\beta_i`$'s are nonnegative. The checker verifies both substitutions at every vertex, splitting the band at $`s=0.12,0.124`$ and $`u=0.12`$ to describe the possible edges. The $`(h,z)`$ base trapezoid has its usual four vertices, and over each base point the fiber has its vertices given by the stated piecewise affine bounds in $`s,u`$ (the order of the breakpoints does not change since $`z\ge0.15784`$). It minimizes each exact quadratic on the simplex by checking vertices, stationary points on edges and any interior stationary point. The 128 forms and 879 candidate points give least margin $`0.00363319\ldots`$. Scale inequalities and $`\theta_i>\rho`$ are checked as well.

Taking fixed large $`m`$ gives an integer relation linear in the cofactor, and bounded intersection by Bézout, outside the optional single child. The already handled balanced pairs fill the complementary close-exponent case under their own radius hypotheses. Not handled here: a second root with exponent below $`0.08`$, additional roots with too small a remaining product, or all possible descendants after the optional subdivision.
