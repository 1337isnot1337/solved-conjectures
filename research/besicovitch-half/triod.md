# A sharp length bound for three arcs

**Claim.** Let three nonconstant simple rectifiable arcs in the plane start at the same point and be otherwise disjoint. For every sufficiently small $`d>0`$ there are initial subarcs whose union has diameter $`d`$ and whose lengths add to at least $`\sqrt3\,d`$. Three straight segments at angles of $`120^\circ`$ give equality in the best constant.

This applies to the support of a measure in [Farag's separated-set reduction, Proposition 10](https://ems.press/content/serial-article-files/38009#page=6). We give the measure consequence after the proof.

## Choosing the subarcs

Rescale so that $`d=1`$. The only requirement on the original scale is that each arc has diameter greater than $`d`$. Stop each arc when its own diameter first reaches one. Parametrize the stopped arcs continuously on $`[0,1]`$ from their common starting point $`o`$.

Write $`D_{ij}(x,y)`$ for the diameter of the union of the first arc $`i`$ up to parameter $`x`$ and arc $`j`$ up to parameter $`y`$. This function is continuous and nondecreasing in both variables. We can choose three parameters so that

```math
D_{12}(x_1,x_2)=D_{13}(x_1,x_3)=D_{23}(x_2,x_3)=1 .
```

Indeed replace each function by $`D_{ij}(x,y)+\varepsilon(x+y-1)`$, with $`\varepsilon>0`$. For given $`x_1`$ the first two equations for the modified functions have unique solutions $`x_2,x_3`$, continuous in $`x_1`$. At $`x_1=0`$ both solutions equal one, and at $`x_1=1`$ both equal zero. The third equation therefore holds for some $`x_1`$. Pass to a convergent subsequence as $`\varepsilon\downarrow0`$.

For these subarcs the diameter of the whole union is one. If one subarc has diameter one, its length and the sum of the other two lengths are both at least one. Thus assume every individual diameter is less than one. Each of the three unit distances is then attained between points on its two different subarcs.

## A triangle estimate

For three points $`u_1,u_2,u_3`$ at pairwise distances $`d_{ij}\le1`$ and any $`o`$ we have

```math
\sum_{i<j}d_{ij}-\sum_i|u_i-o|\le3-\sqrt3 .
\tag{1}
```

Minimize the sum being subtracted over $`o`$. If a minimizer is a vertex, the difference is the opposite side length and is at most one. Otherwise the three unit vectors pointing from a minimizer to the vertices sum to zero, by differentiation. Their mutual angles are $`120^\circ`$. Order the three lengths from this minimizer as $`x\ge y\ge z`$. The distance between the ends of two such arms is

```math
F(x,y)=\sqrt{x^2+xy+y^2}.
```

The difference in (1) is nondecreasing in each arm length since each partial derivative of $`F`$ is at least $`1/2`$ for positive arguments. Increase $`z`$ to $`y`$, then $`x`$ until $`F(x,y)=1`$. These operations preserve the distance bounds. Now $`y\le1/\sqrt3`$ and $`x=(\sqrt{4-3y^2}-y)/2`$. The difference becomes

```math
2+(\sqrt3-2)y-x
=2+(\sqrt3-3/2)y-\tfrac12\sqrt{4-3y^2}.
```

This increases up to $`y=1/\sqrt3`$, where it is $`3-\sqrt3`$. This proves (1).

## Paying for the two choices on each arm

For each pair of subarcs choose one realizing pair of points at distance one. On arm $`i`$ let $`u_i`$ be the earlier of its two chosen points. Write $`s_{ij}`$ for the length along arm $`i`$ from $`u_i`$ to its point chosen for the pair with $`j`$. At most one of the two lengths on that arm is positive. The sum of the three subarc lengths is therefore at least

```math
\sum_i|u_i-o|+\sum_{i<j}(s_{ij}+s_{ji})
\ \ge\ \sum_i|u_i-o|+\sum_{i<j}(1-d_{ij})
\ \ge\ \sqrt3 ,
```

by the triangle inequality and (1). For three straight rays at mutual angles $`120^\circ`$ the total length of any three initial segments of joint diameter one is at most $`\sqrt3`$. Indeed $`F(x,y)\ge\sqrt3(x+y)/2`$, and summing over the three pairs gives the assertion. Equal lengths attain the bound.

## Consequence for the density problem

Let $`\mu`$ be a Radon measure supported on $`X`$ with $`\mu(B(x,r))\ge cr`$ for $`x\in X`$ and $`r>0`$, and $`\mu(S)\le\operatorname{diam}S`$ for bounded Borel sets. Each compact simple rectifiable arc $`J\subset X`$ has mass at least $`(c/2)\mathcal H^1(J)`$. For instance, at almost every point of $`J`$ with respect to $`\mathcal H^1`$ its length density is one. The differentiation theorem for Radon measures, applied relative to $`\mathcal H^1\!\restriction J`$, gives the stated lower bound on the density of the absolutely continuous part of $`\mu`$. This also proves the mass estimate for every subarc. Alternatively one may pack disjoint small balls along almost straight pieces and pass to the limit.

Since singletons have zero mass, the three subarcs of the claim have total mass at least $`c\sqrt3\,d/2`$. Thus for $`c>2/\sqrt3`$ there is no such triod in $`X`$. The argument excludes branching of this kind but leaves totally disconnected supports open.
