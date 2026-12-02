# Lattice defect components must leak to the boundary at strict jumps

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. Applies also to irregular rims and does not assume a crystalline interior. It produces a multiplicity lower bound in terms of independently swappable clusters, but not a lower bound on their number.

Let $`D(n)`$ denote the optimal diameter. Suppose $`D(n+1)>D(n)`$, and let $`X`$ be any exact $`n`$-point optimizer, $`K=\mathop{\mathrm{conv}}X`$. Fix any unit triangular lattice pose $`\Lambda`$. For $`S\subseteq X\setminus\Lambda`$ define its **shadow**
```math
 F(S)=\{z\in\Lambda:\ \exists\,x\in S,\ |z-x|<1\}.
```
Make components on $`X\setminus\Lambda`$ by joining two sites if their individual shadows intersect. Thus the component shadows are disjoint. For every nonempty component $`S`$,
```math
 |F(S)|\ge |S|+1,\qquad
 |F(S)\cap K|\le |S|,\qquad
                 F(S)\setminus K\ne\varnothing.           
```
As any shadow-graph edge has Euclidean length $`<2`$, each defect site lies within distance $`2|S|-1`$ of $`\partial K`$. In particular isolated deep defects cannot occur even in a configuration whose hull lengths oscillate arbitrarily.

Moreover, if $`S`$ has exactly one exterior lattice site in its shadow, then it can be swapped for the same number of lattice sites in $`K`$, preserving exact optimality. If $`r`$ such components contain no true hull vertex, the swaps give $`2^r`$ distinct optimizers as point sets of the same hull, hence at least $`2^r/|\mathop{\mathrm{Isom}}(K)|`$ isometry classes. Here $`\mathop{\mathrm{Isom}}(K)`$ is the group of plane isometries preserving $`K`$, of order at most $`2m`$ for $`m`$ true hull vertices. For sequences with $`|X\setminus\Lambda|=o(n)`$, this can be improved to $`2^r/12`$ for large $`n`$.

## Strict expansion of finite shadows

For any finite nonempty unit-separated $`S\subset\mathbb R^2\setminus\Lambda`$, one has
```math
                             |F(S)|>|S|.
```
The set $`(\Lambda\setminus F(S))\cup S`$ is unit separated. Repeat a sufficiently large copy of this finite change periodically, using a sublattice $`M(\Lambda-\Lambda)`$ (here $`\Lambda-\Lambda`$ denotes the unshifted difference lattice). For large integer $`M`$, different changed regions do not interact, and a period cell has $`M^2-|F(S)|+|S|`$ sites. The maximal planar periodic packing density and its equality case give the claimed strict increase of the shadow: more than $`M^2`$ sites beats the triangular packing and equality forces an exact unit triangular lattice. The repeated configuration still contains an unchanged unit lattice edge, which pins that lattice pose as a set, whereas it has some off-lattice points. For context on finite-change saturation and periodic disk packing, see [Fejes Tóth, G. Kuperberg and W. Kuperberg](https://arxiv.org/abs/math/9511225) and [Connelly and Dickinson](https://arxiv.org/abs/1201.5965). This reasoning does not require the stronger and separate question of solidity of the triangular packing with a disk removed.

Here is a direct proof of the periodic equality fact used above. In any unit-separated packing, truncate each Voronoi cell about its center $`0`$ by the disk of radius $`R_0=1/\sqrt3`$. A neighbor can remove only a circular cap of half central angle $`\theta\le \pi/6`$. These caps have disjoint interiors: if a point of the truncation disk were strictly closer to two neighbors than to $`0`$, the three centers would all be at distance $`\le R_0`$ from that point, two of them strictly closer. But for three centers $`u_i`$ at pairwise distance at least one and any $`z`$,
$`\sum_{i<j}|u_i-u_j|^2\le3\sum_i|u_i-z|^2`$, so this would give $`3<3`$. In particular their boundary-circle arcs are disjoint except for endpoints and the sum of their half angles is at most $`\pi`$. The cap area $`f(\theta)=R_0^2(\theta-\sin\theta\cos\theta)`$ is strictly convex on $`0<\theta\le\pi/6`$, so it is at most $`f(\pi/6)\,\theta/(\pi/6)`$. The truncated cell has area at least $`\pi R_0^2-6 f(\pi/6)=\sqrt3/2=q`$. Equality requires six caps of maximal angle with their circle arcs filling the turn. Their centers form the six equally spaced unit neighbors of $`0`$. In a periodic configuration the average full Voronoi cell area is period area divided by point count, so equality in the density bound forces this local equality at every site. Starting from any unit edge, the two sites and their local equality force the full unit triangular lattice by propagation across equilateral triangles. There is no room for any additional sites by its covering radius $`R_0<1`$. This proves both the periodic density bound and its equality case.

## Strict order forces all components to leak

In an optimizer none of the sites in $`F(S)`$ is already occupied, by unit separation. For a component $`S`$, no off-lattice site outside $`S`$ lies within distance strictly less than one of any member of $`F(S)`$; otherwise there would be a shared shadow site. Consequently replacing $`S`$ by all of $`F(S)\cap K`$ is feasible at diameter at most $`D(n)`$. If the replacement increased the population, one could select $`n+1`$ sites at diameter at most $`D(n)`$, contrary to the strict jump. Thus $`|F(S)\cap K|\le|S|`$; subtract this from the strict shadow expansion. Some site in $`S`$ is then within unit distance of the exterior of $`K`$, and every other site can reach it in at most $`|S|-1`$ shadow-graph edges of length $`<2`$. This gives the depth bound. The same swap argument also shows every unoccupied lattice site in $`K`$ belongs to some component shadow: if it belonged to none, it could be added alone.

If $`|F(S)\setminus K|=1`$, both inequalities are equalities after adding this exterior contribution, so $`|F(S)\cap K|=|S|`$. Replacing the selected components by their inside shadows yields a feasible $`n`$-point set, at exact diameter $`D(n)`$ by minimality. Swaps are independent: lattice insertions stay mutually unit separated, and no insertion touches a remaining off-lattice point at distance less than one. The chosen components are recoverable from the resulting point set, because precisely their original off-lattice sites vanished. For components containing no hull vertex, the old vertices all remain and the convex hull is unchanged, so there can be at most $`|\mathop{\mathrm{Isom}}(K)|`$ congruent outcomes for each resulting optimizer.

## At most twelve congruent outcomes in lattice-dominant sequences

Write $`B=|X\setminus\Lambda|`$. Suppose $`B=o(n)`$. If an isometry $`g`$ maps one fixed-hull outcome to another, at least $`n-2B`$ points of the target belong to $`\Lambda\cap g\Lambda`$, since each outcome has at most $`B`$ off-lattice points. If the lattice intersection is nonempty but $`g\Lambda\ne\Lambda`$, some vector $`u`$ in a unit triangular basis of $`\Lambda-\Lambda`$ is not in the direction lattice $`g\Lambda-g\Lambda`$. Otherwise inclusion of the direction lattices and equality of covolumes would prove equality, and their nonempty intersection would also equate the poses. The two sets $`Q=(\Lambda\cap g\Lambda)\cap K`$ and $`Q+u`$ are disjoint subsets of $`\Lambda`$ in the outer unit offset of $`K`$. This proves $`2|Q|\le n+o(n)`$: indeed the lattice count in that offset is $`\le |K|/q+O(D)\le \pi(D/2)^2/q+O(D)\le n+O(D)`$. The elementary $`O(D)`$ lattice discrepancy here follows by summing fundamental cells and bounding the width-$`O(1)`$ boundary strip; the last inequality follows by lattice translation averaging on disks of radius less than $`D/2`$, and $`D\asymp\sqrt n`$. This contradicts $`|Q|\ge n-2B`$. Thus $`g`$ preserves the triangular lattice pose.

An isometry preserving a bounded full-dimensional hull fixes its centroid, so it is determined by its linear part. There are at most twelve such linear parts preserving a triangular lattice, as they permute its six shortest vectors and preserve the circular order or reverse it. This bounds the number of congruent outcomes by twelve.

The missing step is to force an unbounded number of the interior, singly leaking components or a different source of optimizer multiplicity. The proof does not exclude one large off-lattice component linked to the hull or components melting into a noncrystalline interior.
