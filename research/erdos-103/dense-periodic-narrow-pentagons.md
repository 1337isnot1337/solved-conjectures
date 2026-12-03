# Narrow five-way faces can occur at positive density in saturated packings

Research checkpoint for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This is a limitation on using the angular budget and strict saturation alone, not a counterexample to the conjecture.

**Construction.** For every sufficiently small $`\delta>0`$, there is a periodic, saturated unit-separated planar packing of density $`q^{-1}(1-O(\delta))`$, $`q=\sqrt3/2`$, in which a positive fraction of the sites belong to [the narrow five-way pentagonal contact faces](angular-budget-and-narrow-pentagons.md). The proportion is bounded away from zero independently of $`\delta`$. Consequently there are finite diameter-at-most-$`D`$ packings of cardinality $`\pi D^2/(4q)+O(D)`$ with $`\Omega(D^2)`$ such faces, each of orientation span $`O(1/D)`$, and total truncated Voronoi deficit $`O(D)`$.

The periodic construction is deliberately **not** globally rigid: its unit graph is disconnected. The finite fragments are not asserted to be exact diameter optimizers. The example shows where the angular-deficit route must use a connectivity, rigidity or exact extremality input.

## A periodic hole-free gluing

Work in the unit triangular lattice $`\Lambda`$ with basis $`(1,0),(1/2,\sqrt3/2)`$, and put $`H=\sqrt3/2`$. Center the five lattice positions of the limiting pentagon at its bottom midpoint:
```math
P_0=\{(-1,0),(0,0),(1,0),(1/2,H),(-1/2,H)\}.
```
Let $`P_\delta`$ be the exact pentagon from the preceding note, translated by $`(-1,0)`$, with its natural correspondence $`v\mapsto p_\delta(v)`$ to $`P_0`$. There is an absolute $`B`$ with $`|p_\delta(v)-v|\le B\delta`$ for all $`v\in P_0`$ (use the displayed trigonometric coordinates there).

Fix an integer $`M=10`$ and a constant $`A>2B`$. First dilate the whole lattice by the factor $`\rho=1+A\delta`$. For each $`\gamma\in M\Lambda`$, replace its five motif sites $`\rho(\gamma+v)`$, $`v\in P_0`$, by
```math
\rho\gamma+p_\delta(v).
```
The motifs are disjoint and have no original lattice nearest-neighbor pair joining different motifs, since their radius about their centers is at most one at $`\delta=0`$ and the centers have distance at least $`M`$.

Only edges of initial lattice-length one need a separate separation check. Other pairs have initial distance at least $`\sqrt3`$, which stays $`>1`$ because the displacements from the uniformly dilated lattice are uniformly $`O(\delta)`$. Two unmodified nearest neighbors are separated by $`\rho>1`$, and two in the same motif are separated by at least one by its explicit construction. For the mixed case, express the original endpoints relative to $`\gamma`$ as $`v\in P_0`$ and $`w=v+e\notin P_0`$, with $`e`$ a unit lattice direction. Then
```math
e\cdot w\ \ge\ 1/2 .
```
Indeed $`|v|\le1`$, so the only possible smaller value of $`1+e\cdot v`$ for the listed vertices and lattice directions is zero, when $`v=-e`$ and $`w=0`$ is in the motif. Equivalently all $`e\cdot v`$ are multiples of $`1/2`$. The mixed distance is therefore at least its projection onto $`e`$:
```math
e\cdot(\rho w-p_\delta(v))
=1+A\delta(e\cdot w)-e\cdot(p_\delta(v)-v)
\ge1+(A/2-B)\delta>1.
```
Thus the whole periodic packing is unit separated. There are no unit edges joining a motif to its neighbors, so each chord-free pentagon remains one bounded face of the plane contact graph; no other site can lie inside it, by its strict local saturation.

Despite being disconnected in unit contacts, the packing is saturated in the plane. Its covering radius is at most $`\rho/\sqrt3+O(\delta)<1`$, since each site of the dilated lattice is moved by at most a constant times $`\delta`$. Every point in the plane, other than the existing sites, is strictly too close to some site to add. The fundamental lattice of periods is $`\rho M\Lambda`$; each fundamental cell retains exactly $`M^2`$ sites and one pentagonal motif. Thus the density is $`1/(q\rho^2)`$ and the pentagons occur with positive uniform frequency.

## Finite fragments at the same leading density and angular deficit as an optimum

Take $`\delta=D^{-1}`$ and retain all sites of the periodic packing in a disk of diameter $`D`$. Choose $`D`$ large enough for all conclusions above. The periodic construction has bounded cell diameter uniformly in these $`D`$, so cell counting gives $`\pi D^2/(4q\rho^2)+O(D)=\pi D^2/(4q)+O(D)`$ sites, with $`\Omega(D^2)`$ entire motifs far from the boundary. Here a boundary strip of fixed width accounts for only $`O(D)`$ cells. Each complete motif has no insertion inside it and has no unit chord. Its unit edge cycle remains a bounded face.

For the truncated Voronoi cells used in [the angular-deficit estimate](quantitative-hexagonal-interior-patches.md), the sum of their areas is at most the area of the outer $`1/\sqrt3`$-offset of the containing disk, $`\pi D^2/4+O(D)`$, and each individual deficit relative to $`q`$ is nonnegative. Subtracting $`q`$ times the number of retained sites gives total deficit $`O(D)`$. One may also greedily saturate the containing disk if desired; packing cardinality is bounded above by the same truncated-cell inequality and none of the pentagons admits an added site inside it or a chord between its existing vertices. The complete faces survive because unit segments between unit-separated sites cannot cross the interior of their unit sides.

This is not just a single cheap face: the same total angular budget, leading-area estimate and absence of insertions can coexist with a positive areal density of higher-arity defects. What this construction does not explain is whether narrow defects can form a **rigid connected** contact system that has the exact optimum diameter.
