# Consecutive lag sums recover the unrestricted constant

Let $`\mu`$ be the continuum minimum-overlap constant for balanced complementary colors on $`[0,2]`$. A lower bound that keeps only cell means and positive mass already converges to $`\mu`$ as the grid is refined. This gives a convergence guarantee for relaxations that keep only some of the joint order constraints. The [exact band problem](lag-bands.md) can have a substantially larger lower bound at a fixed resolution. The grid-peak approximation with an inverse-grid-size error is due to flash631 and uses a different finite optimization. [White's continuum formulation](https://arxiv.org/pdf/2201.05704) · [Flash631's reduction](https://github.com/Okidoki9903/unsolved-science/pull/3730)

Use $`N`$ cells of width $`h=2/N`$. Fix their means $`a_i\in[0,1]`$ with $`\sum_i a_i=N/2`$. For the *step function* with these means define the signed knot overlaps
```math
V_j=h\sum_{0\le i,i+j\lt N}a_i(1-a_{i+j}),\qquad -N\lt j\lt N.
```
Set $`V_j=0`$ elsewhere and form
```math
D(a)=\max_{-N\lt p\le q\lt N}\ \frac{\sum_{j=p}^q V_j}{q-p+2},\qquad D_N=\min_a D(a).
```
This finite problem has $`N`$ real heights and a quadratic inequality for each consecutive interval of knots. The heights of the actual continuum profile inside each cell can be arbitrary.

## A lower bound and an exact allocation problem

The product mass of all differently colored pairs whose cell indices differ by $`j`$ is $`hV_j`$. If $`p\le j\le q`$, all the actual lags of those pairs lie in the interval $`[(p-1)h,(q+1)h]`$. Its length is $`(q-p+2)h`$. Thus at least one of its constituent lag bands has average at least the displayed ratio. In particular $`D_N\le L_N\le\mu`$ for the [true band minima](lag-bands.md).

There is an allocation interpretation at fixed means. Allow the nonnegative knot weight $`V_j`$ to be split arbitrarily between bands $`j-1`$ and $`j`$. The smallest possible largest band load is exactly $`D(a)`$. Necessity follows by summing the weights of consecutive knots. For sufficiency, give each band capacity $`D(a)`$ and connect each knot to its two neighboring bands. By the fractional Hall condition, equivalently max flow and min cut, feasible allocation is equivalent to every subset of knots having total weight at most the capacity of its neighbors. Break such a subset into maximal consecutive runs. Their band neighborhoods are disjoint and each run satisfies its own inequality by definition. The full subset does as well.

This eliminates all variables that encode the ordering of colors within individual cells. For example $`D_2=1/4`$. Every profile puts total product mass one across four unit bands, and the two constant means $`(1/2,1/2)`$ meet all consecutive-knot inequalities at $`1/4`$. The true four-band minimum is $`11/32`$. [Four-band equality cases](four-bands.md)

## Convergence with arbitrary heights inside the original cells

For every integer $`1\le m\le2N`$,
```math
0\le\mu-D_N\le D_N/m + m/(2N).
```
Indeed, for a fixed vector of means the step overlap $`C_a`$ linearly interpolates its knot values. For any real starting point the sum of its values at $`m`$ successive points spaced $`h`$ apart is a convex combination of two consecutive sums of $`m`$ knot values. Each sum is at most $`(m+1)D(a)`$, also if it includes zeros outside the support. Integrating the starting point over one cell shows that every average of $`C_a`$ over an interval of length $`r=mh`$ is at most $`(1+1/m)D(a)`$.

Smooth both step colors with the uniform probability density on $`[-r/2,r/2]`$. Their overlap is the original overlap convolved twice with this density, so it obeys the same bound. Restrict the smoothed colors to the original interval and restore the missing pointwise density in the proportions of the two missing masses. The total missing mass is the expected absolute displacement $`r/4`$ since $`r\le4`$. The increase of any overlap is at most that mass by increasing the two colors in turn, using their upper bounds of one. This gives an admissible profile of peak at most $`(1+1/m)D(a)+r/4`$. Minimize over the means. [Restoration details](lag-bands.md)

Also $`D_N\le D_{sN}`$ for integers $`s\ge1`$. Any run of $`m`$ consecutive parent knots accounts for pairs whose child-index differences lie in a run of $`s(m+1)-1`$ consecutive knots. Each parent pair mass is exactly the sum of its child pair masses. All other masses in the child run are nonnegative, and its band neighborhood has the same physical length as the parent one. Taking the maximum and then the minimum proves monotonicity.

Since $`D_N\le1/2`$, choosing $`m`$ near $`\sqrt N`$ proves convergence. In particular any sound finite relaxation with value between $`D_N`$ and $`L_N`$ has the same limit and the stated error bound with $`D_N`$ on the right. Enforcing pair or four-cell constraints can improve a coarse certificate, while simple containment of all pair mass in its two neighboring bands is enough for convergence. The optimization over the means is nonconvex. This observation supplies no new numerical record for $`\mu`$.

The [rational grid checks](check_lag_sums.py) compare the allocation value with exact band integrals and test the refinement and sliding-sum bounds on all balanced ternary profiles of four and six cells.

Powers of these quadratic lag sums give a [convergent mixed-moment relaxation](mixed-lag-moments.md). One fourth-degree certificate excludes every mixture of the listed profiles in three earlier examples.
