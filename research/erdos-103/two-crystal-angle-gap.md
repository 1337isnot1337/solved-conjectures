# Two crystalline orientations cannot be arbitrarily close at finite multiplicity

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This treats a common rotation of an entire second triangular orientation, rather than independent rotations of individual seam vectors.

Write $`L=\mathbb Z[\zeta]\subset\mathbb C`$ for the unit triangular lattice, with $`\zeta=\exp(i\pi/3)`$. Suppose a noncollinear exact optimizer of diameter $`D`$ has a unit-contact spanning tree whose steps are unit vectors in $`L`$ or $`tL`$, where $`t=e^{i\theta}`$, $`\theta\in[-\pi/6,\pi/6]\setminus\{0\}`$, and both types occur. Let $`q\ge1`$ be the maximum number of second-orientation steps on any simple path of the tree. If multiplicity is finite, there are $`0\ne A\in L`$ and $`k\in\mathbb Z`$ with
```math
  2\Re(tA)=k,\qquad |A|\le 2q(D+q).
```
In particular,
```math
                     |\theta|\ \ge\ \frac{1}{4q(D+q)}.
```
The same relation puts the coordinates and squared diameter in a real extension of degree at most two over $`\mathbb Q(\sqrt3)`$, in the chosen orientation.

## A bounded-height resonance

Fix a root and use the tree to write every displacement between sites as $`z+tw`$, with $`z,w\in L`$. Take the formal decomposition from the unique tree path. Then $`|w|\le q`$, and $`|z|\le D+q`$ since the original physical displacement has length at most $`D`$. The squared length, viewed as a function of the common rotation parameter, is
```math
       F_{z,w}(t)=|z|^2+|w|^2+2\Re(tw\bar z).
```
The constant term is an integer and the coefficient $`w\bar z`$ lies in $`L`$. Consider the active unit equations $`F_{z,w}-1`$ and the differences $`F_{z,w}-F_{z_0,w_0}`$ over all active diameters against one reference diameter. If any is not identically zero on the unit circle, its coefficient of this real sinusoid must be nonzero: a nonzero constant alone cannot vanish at the original angle. That coefficient is the required $`A`$; subtracting two terms gives the bound $`2q(D+q)`$.

Otherwise all active units are constant functions of the rotation, and all active diameter functions coincide. Increase or decrease the rotation rate to make their common length derivative nonpositive; if it vanishes, either rate works. The induced feasible velocity is non-Euclidean, since the root and a first-orientation tree edge have no displacement (the edge vector has zero derivative), while a second-orientation edge vector rotates at nonzero rate. The [first-order lift](general-first-order-lift.md) would give infinitely many optimizers. Thus some equation must be nonconstant under finite multiplicity. In fact one must have a nonzero derivative at the current angle: if all derivatives vanish, the same argument applies.

## Separation from the coincident orientation

Write $`A=a+ib`$. If $`k\ne2a`$, both $`k`$ and $`2a`$ are integers. Therefore
```math
       1\le |k-2a|\le2|A|\,|t-1|\le2|A|\,|\theta|.
```
If $`k=2a`$, the resonance equation becomes $`a(\cos\theta-1)=b\sin\theta`$. The assumptions $`A\ne0`$ and $`0<|\theta|\le\pi/6`$ then imply $`a,b\ne0`$ and $`|\tan(\theta/2)|=|b/a|`$. A nonzero imaginary part of a lattice vector satisfies $`|b|\ge\sqrt3/2`$; also $`|\tan(\theta/2)|\le|\theta|`$ on this interval. This gives the same lower bound $`1/(2|A|)`$ on $`|\theta|`$, and yields the claimed separation. The line $`2\Re(tA)=k`$ meets the unit circle in at most two points. Solving the line and circle equations over $`\mathbb Q(\sqrt3)`$ proves the joint degree bound on $`(\Re t,\Im t)`$, and then on all point coordinates and the squared diameter. At most $`O((q(D+q))^3)`$ candidate angles arise from these bounded-height lines.

The bound uses the number of second-orientation steps along a path, not the number of sites in the second orientation. Sparse tree routes can thus give a stronger restriction. Approximate triangular patches do not guarantee a tree with just two exact orientations or an angle below the bound. No conclusion about all large optimizers follows.
