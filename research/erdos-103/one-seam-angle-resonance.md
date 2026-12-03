# One seam direction must have a resonant angle

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This strengthens the eventual fixed-rank obstruction in one case: unlike the [parallel-slip staircase](parallel-layers-diameter-staircase.md), it assumes no slabs or geometric ordering.

Let $`L=\mathbb Z u+\mathbb Z v`$ be a unit triangular lattice with $`u\cdot v=1/2`$. Let $`e`$ be a unit seam direction with
```math
             1,\quad 2u\cdot e,\quad 2v\cdot e
       \qquad\text{linearly independent over }\mathbb Q.
```
Suppose a noncollinear exact optimizer has a connected spanning subgraph of unit contacts with every step either in $`L`$ or equal to $`\pm e`$. If its points occupy more than one coset of $`L`$, then there are infinitely many incongruent optimizers at that order. There is no lower bound on the order in this statement.

## A feasible shear

Translate one site to zero. Every site can be written $`p=z_p+m_p e`$, where $`z_p\in L`$ and $`m_p\in\mathbb Z`$, by summing steps along the graph. The representation is unique: $`m e=z\in L`$ for $`m\ne0`$ would make $`2u\cdot e`$ and $`2v\cdot e`$ rational. In particular the coset labels $`m_p`$ are nonconstant.

Take a unit vector $`w\perp e`$. For every site give $`p`$ velocity $`m_p w`$. Half the squared-length derivative of a displacement $`z+m e`$ is $`m z\cdot w`$, where $`z,m`$ are the differences of the site coordinates. To apply this simultaneously to **all** active edges, not just the spanning subgraph, compare squared lengths:
```math
        |z+me|^2=|z|^2+m^2+2(mz)\cdot e.
```
Here $`|z|^2+m^2`$ is an integer. For a unit contact, independence makes $`mz=0`$, so its derivative vanishes. For diameters, subtract the expansions of any two diameter displacements. Independence makes $`mz`$ the same lattice vector $`Z`$ for all diameter displacements (the product is unchanged under reversing the endpoints). Choose the sign of $`w`$ so $`Z\cdot w\le0`$. The velocities are then feasible to first order on the entire packing.

The motion is not Euclidean: its components along $`e`$ are identically zero, so a global infinitesimal rotation would force the noncollinear packing into a line parallel to $`e`$. A global translation cannot have the distinct perpendicular velocities at different $`m_p`$. The [first-order lift](general-first-order-lift.md) now gives the continuum of optimizers. The lift matters when the cable derivatives vanish; a straight path with the proposed velocities need not keep those cable lengths fixed.

## Finite-size exceptional angles

A version using only configurations of order $`n`$ avoids testing unrestricted rational independence. Suppose the same spanning-contact and multiple-coset hypotheses hold, but do not assume independence. If $`k e\in L`$ for some nonzero integer $`k`$, then $`e`$ already has a rational lattice projection, but a bounded-height relation needs a separate argument. Use the graph to select a simple path from the root to every site and record its formal $`z_p,m_p`$; do not assume that the resulting formal representations are unique. Each of the three integer coordinates of the difference of two such lists has magnitude at most $`2(n-1)`$. No site choice can give all $`m_p`$ equal when the sites occupy multiple cosets.

If every active unit row has $`mz=0`$ in these formal coordinates and all active diameter rows have the same product $`mz`$, the same shear gives infinitely many optimizers, even if a point has another formal representation. Otherwise one of two length comparisons produces a nonzero $`Z\in L`$ and an integer $`k`$ with
```math
                      2 Z\cdot e=k.
```
Use one unit-length equality with $`Z=mz`$, or subtract two squared diameter lengths with $`Z=mz-m'z'`$. Both lattice coordinates of $`Z`$ and $`|k|`$ are $`O(n^2)`$, with absolute constants. For each such $`(Z,k)`$ the line intersects the unit circle in at most two points. Thus for a fixed $`L`$ at order $`n`$, at most $`O(n^6)`$ seam orientations can support a finite-multiplicity optimizer of this type that occupies multiple lattice cosets. This is an upper bound on candidate angles, not an existence result for any of them.

For the original motivation, if groups are translates of the same $`L`$ and all intergroup contacts are parallel, any connected contact graph satisfies the spanning-direction hypothesis. At a generic seam angle, a packing with multiple cosets is therefore flexible at every noncollinear order, whether or not the groups are layered. With a fixed orientation stock of more than one triangular lattice or multiple seam directions, the one-parameter shear need not work. No full resolution of #103 follows.
