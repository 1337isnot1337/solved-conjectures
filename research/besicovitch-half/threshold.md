# A candidate density threshold of 0.69 for planar rectifiability

This note concerns the threshold in [Besicovitch's problem](https://github.com/1337isnot1337/solved-conjectures/issues/3041). Take $`c=1.38`$ and $`h=c-1`$.

**Research claim.** If a Borel set $`E`$ in the plane has finite Hausdorff length and

```math
\liminf_{r\downarrow0}\frac{\mathcal H^1(E\cap B(x,r))}{2r}
\ge \frac{c}{2}=0.69
```

for $`\mathcal H^1`$-almost every $`x\in E`$, then $`E`$ is countably rectifiable. In fact the infimum of sufficient thresholds in [De Lellis, Glaudo, Massaccesi and Vittone, Definition 1.2](https://arxiv.org/pdf/2404.17536v2#page=2) is strictly below $`c/2`$. The conjectured threshold is $`1/2`$ with a strict pointwise inequality. That case remains open here.

The proof checks arrangements of two roots and four children. It takes the four-child and triangle packings from [Yongxi Lin's analysis of the six-centre problem](https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/paper/six-point-constant.tex). We allow a radius above the root separation when its ball is disjoint from all the other balls. We also use one packing to restrict the portion of the support that can occur in another. We give the finite tests explicitly and check them independently of the classification in that paper.

## Reduction to six points

If the claimed strict bound fails, choose a sequence of thresholds increasing to $`c/2`$ from below. By [Definition 6.4 and Proposition 6.5 of De Lellis et al.](https://arxiv.org/pdf/2404.17536v2#page=18), the compact Besicovitch pair condition fails at each threshold. We use the normalization and subsequence argument in [the five-ball note](https://github.com/1337isnot1337/solved-conjectures/blob/138a0a3af6dfca7154b6d18ac87d8c87b03af569/research/besicovitch-half/README.md). Here are the details. At the $`n`$th failed condition use leakage parameter $`1/n`$. Given the resulting radius range $`\lambda_n`$, choose the distance between the compact sets less than $`\lambda_n/3`$. Normalize this distance to one and divide the measure by the former distance. Arrange the closest points at zero and $`e=(1,0)`$. Each ball of radius $`0\lt r\le2`$ centred on either set has mass greater than $`2s_n r`$, where $`s_n`$ is the chosen threshold. The mass of any nonempty bounded Borel set is at most its diameter. A ball of radius $`r`$ meeting both sets carries at most $`r/n`$ of mass outside their union.

For each root, choose two points attaining the diameter of its own compact set intersected with its closed unit ball. The open unit ball misses the other set, and the ball of radius three at the same root bounds the leakage from the unit ball by $`3/n`$. Thus each chosen pair has separation at least $`2s_n-3/n`$. Pass to a common convergent subsequence to obtain the following points.

* Red points are $`p_0=0,p_1,p_2`$. Blue points are $`e-w_0=e,e-w_1,e-w_2`$.
* Each child is at distance at most one from its own root. The distances $`L=|p_1-p_2|`$ and $`M=|w_1-w_2|`$ are at least $`c`$.
* Every cross distance $`d_{ij}=|e-p_i-w_j|`$ is at least one.

Choose some of these points $`x_i`$ and assign radii $`r_i\in[0,2]`$. Require disjoint open balls within each colour. Require every ball of radius above one to be disjoint from all the other balls. Then

```math
c\sum_i r_i\ \le\ \max_{i,j}(|x_i-x_j|+r_i+r_j).
\tag{1}
```

To see this extension, let $`\eta_n`$ be the maximum displacement of the six points at the $`n`$th stage of normalization from their limits. Replace the radii by $`\max(0,r_i-2\eta_n)`$. Disjoint pairs stay disjoint. Count all the mass in balls of radius above one. In each other ball count only the mass on the corresponding side. These pieces are pairwise disjoint. The smaller balls miss the opposite side, and the leakage from each of them is at most $`4/n`$, by the leakage estimate on the ball of radius four at the red root. The larger balls still lie in the range of the lower bounds, since the gap was chosen less than one third of the original radius range. The mass of the union is bounded by its diameter. Passing to the limit proves (1), including the case of a zero radius.

We show that some choice violates (1). Throughout, $`c>1.37`$. We use $`2hc>1`$, $`c^2>2(2-c)`$ and $`3c>4`$.

## Four children

Give the red children radii adding to $`L`$ and the blue children radii adding to $`M`$, each between zero and one. Put $`T=c(L+M)`$ and $`H=h(L+M)`$. The within-colour diameter terms are at most $`2\max(L,M)\lt T`$.

The following inequalities suffice for a violation of (1). Only indices 1 and 2 occur here.

```math
\begin{aligned}
\max(d_{11}+d_{22},d_{12}+d_{21}) &\lt L+M+2H,
\\ d_{i1}+d_{i2} &\lt 2+M+2H \qquad (i=1,2),
\\ d_{1j}+d_{2j} &\lt 2+L+2H \qquad (j=1,2).
\end{aligned}
```

Indeed let $`x,y`$ be the first radii in the two pairs. The other two are $`L-x,M-y`$. Look for $`x\in[L-1,1]`$ and $`y\in[M-1,1]`$ making all four cross terms strictly less than $`T`$. These eight half-planes have a common point by the planar Helly theorem. Here is the check for all subfamilies of size at most three.

* The four box constraints alone are feasible. The four cross constraints alone give two open intervals for $`x+y`$ and $`x-y`$, nonempty by the first displayed test.
* One cross constraint is feasible on the whole box in the sense that its minimum there is $`d_{ij}+L+M-2\lt T`$, since $`d_{ij}\le3\lt 2+H`$.
* For two cross constraints involving disjoint pairs, the interval for $`x+y`$ or $`x-y`$ leaves the other coordinate free, so one box constraint can be imposed. For two in the same row, choose the shared red radius as small as the one box constraint permits. If that constraint is a lower bound on the shared radius, use $`L-1`$. The sum of the two cross terms is then strictly less than $`2T`$ by the row test. Split the blue total to equalize the terms, with no further box constraints. If no lower bound is imposed, take the shared radius arbitrarily negative and meet the one box constraint with the remaining free choice. The column case interchanges colours.

Two extra upper bounds speed up the check. Write $`P=|(p_1+p_2)/2|`$ and $`Q=|(w_1+w_2)/2|`$. The sum in either matching is at most

```math
\sqrt{4(1+P+Q)^2+(L+M)^2}.
```

Apply $`(|u|+|v|)^2\le |u+v|^2+|u-v|^2`$ to the two cross vectors. The same argument bounds the sum in row $`i`$ by $`\sqrt{4(1+|p_i|+Q)^2+M^2}`$, and gives the corresponding column bound.

## A triangle and an edge

For the red triangle let

```math
(z_0,z_1,z_2)=(L,|p_2|,|p_1|),\qquad
R=(z_0+z_1+z_2)/2,\qquad r_i=R-z_i .
```

These radii are nonnegative by the triangle inequality and sum to $`R\ge L`$. Each pair adds to the distance between its centres. In particular each radius is at most one. Define

```math
E_j=\max_i(d_{ij}-z_i),\qquad
V_j=\max\bigl(1,\min_i(d_{ij}-r_i)\bigr).
```

A blue ball at index $`j`$ can use any radius up to $`V_j`$ subject to the bound two. If its radius exceeds one, it misses every open red ball. A blue ball of radius $`u`$ contributes a largest cross term $`R+E_j+u`$.

First try just the blue root with radius one. It works if $`E_0\lt h(R+1)`$, since $`c(R+1)>2L`$ by $`L\le2`$ and $`3c>4`$.

Next take a blue edge with endpoints $`i,j`$ at distance $`t`$ and set $`G=h(R+t)`$. Try radii $`u,v`$ adding to $`t`$. The within-colour check is $`2\max(L,t)\lt c(R+t)`$. For the sibling edge this is automatic since $`R\ge L`$ and $`L,M\in[c,2]`$. For an edge incident to the root we need only check the term $`2L`$.

The cross terms are short enough if $`u\lt t+G-E_i`$ and $`v\lt t+G-E_j`$. Impose also $`0\le u\le V_i`$ and $`0\le v\le V_j`$. It suffices that

```math
\begin{aligned}
\max(E_i,E_j)&\lt t+G,
\\ E_i+E_j&\lt t+2G,
\\ E_i&\lt G+V_j,\qquad E_j\lt G+V_i .
\end{aligned}
```

Indeed the two strict upper bounds are positive. The sum of any two upper bounds, one per radius, exceeds $`t`$ whenever at least one of them is strict. Also $`V_i+V_j\ge 2\ge t`$. Thus the two intervals of permitted radii have a sum containing $`t`$, as required. Neither radius can exceed two. We try all three blue edges, then interchange colours for all the triangle tests.

## Using one packing to bound the support in another

The next test needs one more point, whose location is unknown. We first constrain its possible positions with a packing. Then another packing can use a smaller diameter bound. This test uses only radii at most one.

Let $`A`$ consist of all limits of red points on further subsequences of the normalized compact pairs. For any one point $`z\in A`$ we may include $`z`$ among the red centres in (1). Indeed take a subsequence realizing that limit before shrinking the radii. We only use points within distance two of the red root, so the same leakage estimate applies. We will also use the sharper observation that for a red ball with centre $`p_k`$ and radius $`s\le1`$, its cross term with a blue ball of radius $`v_j`$ can be replaced by

```math
U_j+v_j,\qquad
U_j\ge\sup\{|z-(e-w_j)|:z\in A,\ |z-p_k|\le s\}.
```

To justify this, count only the supported red and blue pieces as in (1). If the improved bound failed by a fixed positive amount along a subsequence, choose points in the two pieces witnessing that failure. The red points have a convergent subsequence with limit in the displayed set. The blue points are within $`v_j+o(1)`$ of the limiting blue centre. This contradicts the triangle inequality. There are only finitely many pairs of balls.

We use the following elementary test twice. A blue pair of radii from zero to one, adding to $`M`$ and strictly less than $`x,y`$ respectively, exists if

```math
\min(x,y)>M-1,\qquad x+y>M.
\tag{2}
```

This follows by intersecting $`[M-1,1]`$ with $`(M-y,x)`$.

Fix $`k\in\{1,2\}`$ and $`L-1\le s\le1`$. Suppose some $`z\in A`$ at distance at most $`s`$ from $`p_k`$ has $`|z-p_i|\ge r_i+\varepsilon`$ for all three red indices, with $`0\lt\varepsilon\le1`$. Add its ball of radius $`\varepsilon`$ to the red triangle. Use the blue siblings with radii adding to $`M`$. Put $`T=c(R+M)+h\varepsilon`$. The target is $`T+\varepsilon`$. The new within-colour terms are short if $`s+L+1\lt T`$. The cross terms are short if the blue radii are strictly below the respective bounds

```math
\min\bigl(T+\varepsilon-R-E_j,\ T-s-d_{kj}\bigr)
\quad(j=1,2).
```

If these tests pass, using (2), the hypothetical $`z`$ would violate (1). Thus every supported point of the closed $`s`$-ball about $`p_k`$ lies in one of the three closed balls with centres $`p_i`$ and radii $`r_i+\varepsilon`$.

For the resulting intersection of two balls with centres $`p_i,p_k`$ and respective radii $`a,s`$, use the bound

```math
\begin{aligned}
|z-(e-w_j)|&\le F(d_{ij},d_{kj},b)+F(a,s,b),
\\ F(x,y,b)&=\tfrac12\sqrt{2x^2+2y^2-b^2},
\qquad b=|p_i-p_k|.
\end{aligned}
```

This is the triangle inequality through the midpoint, followed by the parallelogram identity. We can omit an intersection if $`a+s\lt b`$. Otherwise take the minimum with the two triangle bounds $`d_{ij}+a`$ and $`d_{kj}+s`$. Taking the maximum over the three intersections gives an upper bound $`U_j`$.

Finally put radius $`s`$ at $`p_k`$ and $`L-s`$ at the other red child $`p_f`$. Choose blue sibling radii adding to $`M`$ again. Test (2) with the two bounds

```math
c(L+M)-\max\bigl(U_j,d_{fj}+L-s\bigr)
\quad(j=1,2).
```

If it passes, every term in the improved diameter bound is too short. We try the same argument with colours reversed.

## Covering the arrangements

[The integer checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/bounds.py) subdivides eight real intervals. Here is the parametrization and the justification for discarding boxes.

In each triangle order the children by distance from their root, larger first, and write these distances as $`a\ge b`$. Write $`l`$ for the sibling separation. Since $`c\le l\le a+b`$, start with

```math
l\in[c,2],\qquad a\in[c/2,1],\qquad b\in[c-1,1].
```

Exchanging colours by the half-turn $`x\mapsto e-x`$, arrange that the red value of $`b`$ is at least the blue one. The first red child has direction

```math
(u,v)=\left(\frac{t^2-1}{t^2+1},\frac{2t}{t^2+1}\right),
\qquad -2\le t\le2.
```

Indeed a child with vector $`r(u,v)`$ has $`|e-r(u,v)|\ge1`$, so $`u\le r/2\le1/2`$. The omitted direction $`(1,0)`$ is impossible and $`|t|=|v|/(1-u)\le\sqrt3`$. The same parametrization applies to the vector $`w_1`$ in the blue triangle.

Rotate this direction to get the second child direction. The cosine of the rotation is

```math
q=\frac{a^2+b^2-l^2}{2ab}.
```

It increases in $`a,b`$ and decreases in $`l`$, since $`l\ge c>1\ge a,b`$. By reflection in the horizontal axis we may use the nonnegative sine for red. For blue we try both signs. This includes collinear pairs.

The code stores closed intervals with endpoints in units of $`1/N`$, $`N=10^8`$. Products take extrema of the four corner products. Divisions round outwards, and every square root uses the integer floor for lower bounds and one more than the floor for upper bounds. In the rational parametrization, $`u`$ increases with $`|t|`$, and the only interior extrema to check for $`v`$ are at $`t=\pm1`$. Intersect each direction component with $`[-1,1]`$, impose $`u\le r/2`$ and use $`u^2+v^2=1`$ to tighten both intervals. For example, if $`|u|\ge m`$ is known and the interval for $`u`$ lies strictly above $`-m`$, it lies in $`[m,1]`$ after this intersection.

For clarity, the extra distance bounds come from the identities and inequalities

```math
\begin{aligned}
4P^2 &= 2(a^2+b^2)-L^2\quad\text{for red},
\\ |s e-p_i|^2 &= s^2+|p_i|^2-2s(p_i)_x\qquad (s=1,1/2),
\\ d_{ij} &\le |e/2-p_i|+|e/2-w_j|,
\\ d_{ij} &\le |e-p_i|+|w_j|,
\\ d_{ij} &\le |p_i|+|e-w_j|.
\end{aligned}
```

We use upper endpoints on the left sides of strict tests and lower endpoints on the right. In particular we use the lower bound $`\max(L,(z_0+z_1+z_2)/2)`$ for $`R`$ with each term evaluated at its lower endpoints. In the square-root tests for two-term sums the variable $`L+M`$, $`M`$ or $`L`$ occurs on both sides. Its lower endpoint suffices on both sides since $`\sqrt{A^2+x^2}-x`$ is nonincreasing for $`x\ge0`$.

Whenever an intersection is empty or a packing test succeeds, the whole box is discarded. Otherwise bisect a coordinate at an interior grid point and retain both closed halves. The choice of coordinate affects only the work required. An undecided box without such a split, or exhaustion of the visit budget, stops the checker with an error.

For the support test, the first upper bound $`T+\varepsilon-R-E_j`$ is evaluated as $`M+h(R+M)+c\varepsilon-E_j`$, so a lower bound on $`R`$ suffices here as well. Both midpoint estimates take upper bounds for the two distances and a lower bound for the separation. The grid tries $`s=1,0.9,0.8,0.7`$ and $`\varepsilon=0.05,0.1,0.15,0.2,0.3,0.4,0.5`$. Once the first packing test works at a given $`s`$, further increases in $`\varepsilon`$ only enlarge the covering balls, so the code can proceed to the next $`s`$.

Run the linked checker with Python 3.11 or later. It prints the scaled constant, the scale and traversal counts once both orientations have been exhausted. The reviewed Python checker exhausted both orientations in 37,114 boxes to a maximum depth of 44. It discarded 183 empty boxes and ruled out 5,959 boxes by the four-child test, 10,016 by the triangle tests and 2,400 by restricting the supported pieces. The separate C++ prototype, on a coarser grid of scale $`10^7`$, visited 36,712 boxes to a maximum depth of 44. It found 135 empty boxes, ruled out 5,837 by the four-child test and 9,999 by the triangle tests, and excluded the last 2,386 by the additional support test.

Every possible arrangement would belong to at least one surviving box. There are none. This contradicts (1) with the supported-piece observation, giving a sufficient threshold strictly below $`0.69`$. The computation uses integer arithmetic. The geometric argument and its implementation have not been formally verified.
