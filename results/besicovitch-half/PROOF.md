# A density bound for planar rectifiability

This note concerns the threshold in [Besicovitch's problem](https://github.com/1337isnot1337/solved-conjectures/issues/3041). Take $`c=1.37`$ and $`h=c-1`$.

**Theorem.** If a Borel set $`E`$ in the plane has finite Hausdorff length and

```math
\liminf_{r\downarrow0}\frac{\mathcal H^1(E\cap B(x,r))}{2r}
\ge \frac{c}{2}=0.685
```

for $`\mathcal H^1`$-almost every $`x\in E`$, then $`E`$ is countably rectifiable. In fact the infimum of sufficient thresholds in [De Lellis, Glaudo, Massaccesi and Vittone, Definition 1.2](https://arxiv.org/pdf/2404.17536v2#page=2) is strictly below $`c/2`$. The conjecture asks whether the strict inequality above $`1/2`$ suffices almost everywhere.

Throughout, $`B(x,r)`$ denotes an open ball. Countable rectifiability means that countably many Lipschitz images of the real line cover the set up to a set of Hausdorff length zero.

The proof checks arrangements of two roots and four children. It takes the four-child and triangle packings from [Yongxi Lin's analysis of the six-centre problem](https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/paper/six-point-constant.tex). We allow a radius above the root separation when its ball is disjoint from all the other balls. When these tests leave too much slack, we use a nearly diametral segment in the supported pieces. One endpoint supplies a new centre for a second packing. We give the finite tests explicitly and check them independently of the classification in that paper.

## Reduction to six points

Suppose the infimum is at least $`c/2`$. Choose a sequence of thresholds $`s_n>1/2`$ increasing to $`c/2`$ from below. By [Definition 6.4 and Proposition 6.5 of De Lellis et al.](https://arxiv.org/pdf/2404.17536v2#page=18), the compact Besicovitch pair condition fails at each threshold. We use the normalization and subsequence argument in [the five-ball note](https://github.com/1337isnot1337/solved-conjectures/blob/138a0a3af6dfca7154b6d18ac87d8c87b03af569/research/besicovitch-half/README.md). At the $`n`$th failed condition use leakage parameter $`1/n`$. Given the resulting radius range $`\lambda_n`$, choose the distance between the compact sets less than $`\lambda_n/3`$. Normalize this distance to one and divide the measure by the former distance. Arrange the closest points at zero and $`e=(1,0)`$. Each ball of radius $`0\lt r\le2`$ centred on either set has mass greater than $`2s_n r`$, where $`s_n`$ is the chosen threshold. The mass of any nonempty bounded Borel set is at most its diameter. A ball of radius $`r`$ meeting both sets carries at most $`r/n`$ of mass outside their union.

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

We show that some choice violates (1). We use $`2hc>1`$, $`c^2>2(2-c)`$ and $`3c>4`$.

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

## Splitting a ball at an endpoint of a long segment

Take any red edge $`p,f`$ of length $`l`$. On the blue side take the canonical triangle or the sibling edge. Write $`y_j,v_j`$ for the blue centres and radii. All blue radii are at most one. In the sibling case they add to the sibling distance $`M`$. Put $`R=\sum_j v_j`$ and $`T=c(l+R)`$. The blue diameter terms are at most $`2M`$. For each red point $`q`$ put

```math
V_q=\max\left(1,\min_j(|q-y_j|-v_j)\right).
```

Take nonnegative red radii $`s,x`$ with $`s+x=l`$ and a number $`\delta\ge0`$. Assume

```math
\begin{aligned}
2\max(l,M)&\lt T,
\\ |p-y_j|+s+v_j&\le T+\delta,
\\ |f-y_j|+x+v_j&\lt T
\end{aligned}
```

for all blue indices. If there is a number $`g>0`$ such that

```math
\begin{aligned}
hg&>\delta,\qquad g\le1,\qquad g+\delta\le s\le V_p,\qquad x+g+\delta\le V_f,
\\ 2l+2g+\delta&\lt T+cg,\qquad 2M+g\le T\ \text{if } s>1,
\\ (2s-\delta)(\sqrt{2x+\delta}-\sqrt{\delta})^2
&>(2g+\delta)(2x+2g+\delta),
\end{aligned}
```

then this arrangement is impossible.

Use the balls in the normalized compact pairs, shrinking them as before. For a radius above one count the mass in the union of the compact pieces. Its leakage is bounded using a ball of radius five about the red root. For a radius at most one count only mass in the corresponding compact piece. The caps ensure that the counted pieces are disjoint. Their union has mass at least $`T-o(1)`$. In particular it has diameter at least that large. Only pairs involving $`p`$ and a blue ball can reach this limit. Taking endpoints of nearly diametral pairs along a further subsequence gives a point $`z`$ of one of the limiting sides and a blue index $`j`$ with

```math
|z-p|\le s,\qquad |z-y_j|\ge T-v_j=:D,\qquad |z-p|\ge s-\delta.
```

We claim $`|z-f|>x+2g+\delta`$. For $`0\lt t<1`$ set $`m=(1-t)p+tf`$. The two cross bounds and the triangle inequality give

```math
|z-m|\ge (1-t)(s-\delta)+tx .
```

Indeed $`|m-y_j|\le(1-t)(D-s+\delta)+t(D-x)`$. The identity for a weighted mean now gives

```math
\begin{aligned}
|z-f|^2
&=\frac{|z-m|^2-(1-t)|z-p|^2}{t}+(1-t)l^2
\\ &\ge x^2+(1-t)(2s-\delta)(2x+\delta)
-\frac{1-t}{t}(2s-\delta)\delta .
\end{aligned}
```

The strict test implies $`x>0`$. Choose $`t=\sqrt{\delta/(2x+\delta)}`$, taking the limit as $`t`$ tends to zero when $`\delta=0`$. This proves the claim.

Give $`p,f,z`$ radii $`s-g-\delta,x+g+\delta,g`$ respectively. The three balls are disjoint by the claim and the lower bound on $`|z-p|`$. They have radii at most two since the first two add to $`l\le2`$. If $`s\le1`$ the marked point $`z`$ comes from the red compact set. If $`s>1`$, use $`2M+g\le T`$ to see that for every blue index $`i`$,

```math
|z-y_i|\ge T-v_j-|y_j-y_i|\ge v_i+g.
```

Thus the ball at $`z`$ can always be counted. The caps still apply to the two other red balls. All centres stay in a bounded region, so the leakage used for the new balls still tends to zero. The new within-side terms are at most $`\max(2M,2l+2g+\delta)`$, since $`|z-f|\le s+l`$. Each cross term increases by at most $`g+\delta`$ relative to $`T`$, using $`|z-y_i|\le s+|p-y_i|`$. All terms are strictly below $`T+cg`$, contradicting the mass bound for the new packing.

### Choosing the parameters

Use the same grid of scale $`N`$ as for the four-child and triangle tests. The checker chooses a lower bound $`a`$ for the permitted quantity $`s-\delta`$ in the cross bounds, and then sets $`\delta=\max(0,s-a)`$. It takes $`g`$ to be the least grid value strictly greater than $`\delta/h`$.

In the triangle case write $`H=h(l+R)`$ and $`E_q=\max_j(|q-y_j|+v_j-R)`$. Choose $`s>E_f-H`$ and $`a\le l+H-E_p`$. These are precisely the required cross bounds, and the checker takes the smallest positive grid value of $`s`$ allowed by the strict test. We use lower bounds for $`H,l`$ and upper bounds for $`E_f,E_p`$. The caps are lower bounds obtained as in the previous triangle test.

In the sibling case use only unit caps. For a row $`u=(u_1,u_2)`$ of upper bounds on distances to the two blue children, write

```math
F(u)=\min\left(T-M+1-\max(u_1,u_2),\ T-(M+u_1+u_2)/2\right).
```

Use rows $`u`$ for $`p`$ and $`w`$ for $`f`$. Set $`J=2T-M-\max(u_1+w_2,u_2+w_1)`$. We require

```math
x\lt F(w),\qquad a\lt F(u),\qquad a+x\lt J.
```

Indeed the two blue radii must add to $`M`$ and be strictly below $`T-\max(u_i+a,w_i+x)`$ for the respective indices. Both strict bounds exceed $`M-1`$ and their sum exceeds $`M`$ by the three tests, so the split is possible. In the implementation use a lower bound on $`T`$, upper bounds on $`M,x`$, and round upper limits for $`a`$ downwards before subtracting a grid step. The choice among the listed trial values for $`s`$ affects only which sufficient tests are attempted.

Finally the last square-root test uses a lower bound for $`x`$ on the left and an upper bound on the right. All quantities compared before squaring are nonnegative. The expression for the difference of square roots is rounded down and clipped below at zero.

## Forcing a particular pair

We can also arrange that only one cross pair is eligible to attain the required diameter. This gives additional lower bounds for distances to the new point. Use the red sibling edge $`p,f`$ at distance $`L`$ and the blue sibling edge $`y_j,y_v`$ at distance $`M`$. Put $`T=c(L+M)`$, give the red pair radii $`s,L-s`$ both at most one, and set

```math
W=\max(|f-y_v|+L-s,|p-y_v|+s),\qquad
D_*=\min(T-M+1,2T-M-W).
```

Suppose $`W\lt T-M+1`$ and $`D_*>|f-y_j|+L-s`$. Choose the blue radius $`v_v`$ as close to $`\min(1,T-W)`$ as needed from below, or equal when allowed. We can take $`v_v\ge M-1`$, including when $`M=2`$ since then $`T-W>1`$. The radius at $`y_j`$ is $`M-v_v`$. Thus every cross term except $`p,y_j`$ is strictly below $`T`$, and $`T-(M-v_v)`$ approaches $`D_*`$. Within-side terms are strictly below $`T`$. The limiting segment argument produces a red point $`z`$ on a further subsequence with

```math
|z-p|\le s,\qquad |z-y_j|\ge D
```

for any fixed $`D\lt D_*`$. Only a single such choice is needed.

Let $`a=D-|p-y_j|`$. For either $`q=f`$ or $`q=O`$, the red root, we obtain a lower bound for $`|z-q|`$ from $`D-|q-y_j|`$, $`|p-q|-s`$ and the following estimates for $`t=1/8,2/8,\ldots,7/8`$. With $`m=(1-t)p+tq`$ use

```math
\begin{aligned}
|m-y_j|^2&=(1-t)|p-y_j|^2+t|q-y_j|^2-t(1-t)|p-q|^2,
\\ t|z-q|^2&\ge \max(0,D-|m-y_j|)^2-(1-t)s^2+t(1-t)|p-q|^2 .
\end{aligned}
```

Call the resulting nonnegative lower bounds $`b,o`$ respectively. It is impossible to have $`a>s`$ or $`b>L+s`$. There are two further tests when $`a>0`$.

* Take $`g`$ positive and at most $`a,(a+b-L)/2,V+a-L`$, where $`V=\max(1,\min_i |f-y_i|-1)`$ for $`i=j,v`$. Use radii $`a-g,L-a+g,g`$ at $`p,f,z`$ and split $`M`$ between the blue children with unit caps. Disjointness follows from the three distance lower bounds $`L,a,b`$. When the radius at $`f`$ exceeds one it still misses both blue balls, by $`V`$. It suffices that $`2L+s-a+2g\lt c(L+M+g)`$ and that the blue radii can be chosen strictly below
  $`T+hg-\max(|f-y_i|+L-a, |p-y_i|+s)`$. Indeed $`|z-f|\le L+s`$ and $`|z-y_i|\le s+|p-y_i|`$, so every term is then short enough.
* Instead attach a ball of radius $`\varepsilon>0`$ at $`z`$ to the old red triangle. Use $`\varepsilon\le\min(1,a-r_p,b-r_f,o-r_O)`$ for its disjointness. Let $`R`$ be the red semiperimeter and $`E_i`$ the red triangle quantities. Take $`U=c(R+M)+h\varepsilon`$. The new within-side terms are short enough when $`s+L+1\lt U`$, since every red centre is at distance at most $`L`$ from $`p`$. The old terms are below $`c(R+M)`$ within each colour. The cross terms are short if the two blue radii adding to $`M`$ can be chosen strictly below $`\min(U+\varepsilon-R-E_i,U-s-|p-y_i|)`$.

All blue splits in these last tests use unit caps. For bounds $`X,Y`$ the sufficient and necessary strict tests are $`\min(X,Y)>M-1`$ and $`X+Y>M`$.

For the interval implementation, $`T-M+1-W`$ and $`D_*-(|f-y_j|+L-s)`$ are nondecreasing in both $`L,M`$ when the distance bounds are fixed. This follows by expanding both maxima and minima into affine terms. Thus the checker tests them at the lower endpoints and takes $`D`$ one grid unit below the computed lower bound on $`D_*`$. The grid step ensures $`D_*`$ strictly exceeds the competing term even if $`D`$ itself does not exceed that term at the actual lengths. Thus one can choose the blue radii to force the pair and obtain the fixed bound $`D`$ simultaneously. In each later split test the bound for an individual radius minus $`M-1`$, and the sum of bounds minus $`M`$, are again nondecreasing in the variables set to lower endpoints. For the comparison with $`2L+s-a+2g`$ use the upper endpoint for $`L`$ on both sides because $`c<2`$. All estimates on $`a,b,o`$ are lower estimates. Each use of a square root follows the indicated direction of the bound.

## Covering the arrangements

[The integer checker](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/besicovitch-half/bounds.py) subdivides eight real intervals. Here is the parametrization and the justification for discarding boxes.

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

Run the linked checker with Python 3.11 or later. It prints the scaled constant, the scale and traversal counts once both orientations have been exhausted. The Python checker discharged all 35,802 visited boxes, to depth 48. There were 311 empty boxes, 2,410 four-child exclusions, 3,994 triangle exclusions, 7,316 endpoint splits and 3,871 exclusions using a specified pair. The proof uses the Python program.

Every possible arrangement would belong to at least one surviving box. There are none. This contradicts the packing inequalities, giving a sufficient threshold strictly below $`0.685`$. The computation uses integer arithmetic.
