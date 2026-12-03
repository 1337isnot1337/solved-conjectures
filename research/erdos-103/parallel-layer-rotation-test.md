# Eliminating horizontal velocities in parallel-slip layers

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This extends the [doubled staircase](parallel-layers-diameter-staircase.md) from translations to rotations. It neither establishes that an optimizer admits a layer partition nor excludes motions internal to layers when the test passes.

Suppose an optimizer is partitioned into $`g\ge2`$ nonempty, strictly vertically ordered groups, with all intergroup unit contacts vertical. Assume each group has at least two distinct sites. If the horizontal-translation test fails, there is already an infinitesimal flex. Otherwise the nonvertical intergroup diameters have the paired-sign staircase support proved in the earlier note. As an undirected graph on groups this support is a tree: it is connected with $`g-1`$ edges.

## Exact rotation test

For each group $`i`$ assign an affine function $`f_i(x)=b_i+\omega_i x`$. Then the packing admits a first-order feasible motion, rigid on each group and not globally Euclidean, **if and only if** these functions can be chosen not all identical with the following properties (orient intergroup constraints from lower $`i`$ to upper $`j`$):

1. For every vertical unit contact at abscissa $`x`$, $`f_j(x)-f_i(x)\ge0`$.
2. For every vertical diameter at abscissa $`x`$, $`f_j(x)-f_i(x)\le0`$.
3. For each two diameters joining the same pair $`i,j`$ with opposite signs of horizontal displacement, $`f_j(X)-f_i(X)\le0`$, where $`X`$ is the abscissa of the intersection of their supporting lines.

It suffices to retain the minimum and maximum abscissa in each constraint type for each group pair. A feasible nonconstant tuple gives infinitely many incongruent optimizers by the [first-order lift](general-first-order-lift.md).

**Proof.** The velocity field on group $`i`$ is $`(t_i-\omega_i y,b_i+\omega_i x)`$. For a nonvertical cable joining $`i,j`$, put $`\lambda=d_x/d_y`$ and let $`h=x-\lambda y`$ be constant on its line. Divide the length derivative by its positive vertical displacement (equivalently use half the squared-length derivative and divide by $`d_y`$). The cable inequality becomes
```math
 \lambda(t_j-t_i)+(b_j-b_i)+h(\omega_j-\omega_i)\le0.
```
It gives an upper bound on $`t_j-t_i`$ for $`\lambda>0`$ and a lower bound for $`\lambda<0`$. Let $`(\lambda,h)=(p,h_+)`$ and $`(-q,h_-)`$ with $`p,q>0`$. The lower bound is no larger than the upper bound exactly when
```math
 (b_j-b_i)+\frac{qh_++ph_-}{p+q}(\omega_j-\omega_i)\le0.
```
The fraction is $`X`$: equate $`x=py+h_+`$ and $`x=-qy+h_-`$. All such comparisons for a group pair characterize a nonempty interval for its horizontal-velocity difference. Since the group-pair graph is a tree, any choice of one difference per edge is realized by assigning the $`t_i`$ along the tree, with no cycle condition. Vertical constraints give precisely 1 and 2, and all intragroup rows are stationary. Affinity proves the extremal-abscissa reduction.

If all $`f_i`$ are identical, each pair constrains $`t_j-t_i`$ to be zero, and the whole motion is Euclidean. Conversely a planar infinitesimal rigid velocity field is uniquely determined by its restriction to two distinct sites. So nonidentical functions cannot produce a globally Euclidean motion under the group-size hypothesis.

The interval elimination was also checked by 10,000 exact integer tests of the lower/upper bounds versus all opposite-pair comparisons, with 1,610 feasible and 8,390 infeasible cases and no disagreements. These tests check the algebra, not the existence of optimizers of the hypothesized form.

## Consequences

* **One contact per neighboring layer is too few at minimum cable count.** Suppose the only intergroup struts are exactly one per consecutive cut, there is no vertical intergroup diameter, and each staircase link carries exactly two diameters. The reduced homogeneous system then has just $`2g-2`$ half-spaces in dimension $`2g-2`$ after subtracting the common affine function. It has a nonzero solution: if the row rank is deficient take a kernel vector; otherwise solve with every inequality strict. Thus such a partition cannot occur at finite multiplicity. More generally, count only extremal abscissae, and count repeated rows only once: at least $`2g-1`$ effective inequalities are required.
* **Common abscissa gives an exact cut test.** Suppose all effective cable abscissae in 2 and 3 equal $`X_*`$, and all intergroup struts join consecutive layers. Then there is no groupwise rigid flex if and only if every consecutive interface has a strut strictly to either side of $`X_*`$. For necessity, if an interface lacks one side, translate and rotate all higher groups together with $`f(x)=\pm(x-X_*)`$ and keep the lower ones stationary; choose the sign to be nonnegative at every strut on that interface. Every effective cable inequality holds with equality. For sufficiency, a strut on each side gives $`f_{k+1}(X_*)-f_k(X_*)\ge0`$ at every cut. The outermost layers $`1,g`$ share a staircase link, so their cable inequality is the reverse inequality for the sum over all cuts. All these differences vanish at $`X_*`$. The two strict-side struts then force the affine difference at each cut to vanish identically. This condition classifies groupwise motions even if the groups have other internal flexes.

The remaining question in this route is whether true large optimizers force failure of this reduced test or have flexes without an exact layer decomposition. No full resolution is claimed.
