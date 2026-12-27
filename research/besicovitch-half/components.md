# What a disconnected support would have to contain

Let $`X`$ be the nonempty support of a Radon measure $`\mu`$ on the plane with

```math
\mu(B(x,r))\ge cr,\qquad \mu(E)\le\operatorname{diam}E
```

for all $`x\in X`$, all $`r>0`$ and all bounded Borel sets $`E`$. Balls are open. This is the measure model in [Farag, Proposition 10](https://ems.press/content/serial-article-files/38009#page=6).

**Claim.** If $`c>2/\sqrt3`$, every connected component of $`X`$ is a point, a compact simple arc, a proper simple ray or a proper line. If $`X`$ is disconnected then it has a nonempty compact relatively open subset. Every such subset contains uncountably many points whose connected component in $`X`$ is a singleton. In particular there are nonempty compact relatively open subsets of arbitrarily small diameter.

We use two geometric facts proved in the accompanying notes. The [triod bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/triod.md) excludes three nontrivial simple rectifiable arcs meeting only at their common initial point. The [endpoint bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/end8.md) excludes a nontrivial simple rectifiable arc containing a relative neighbourhood of one of its endpoints. The second fact applies because $`2/\sqrt3>8/7`$.

## Local paths

The support has locally finite $`\mathcal H^1`$. Indeed on a compact subset take a maximal $`\delta`$-separated net. The disjoint open balls of radius $`\delta/2`$ have mass at least $`c\delta/2`$ each, and for $`0<\delta<1`$ their union has bounded diameter independent of $`\delta`$. Balls of radius $`2\delta`$ about the same points cover the compact set, giving bounded total diameter.

In any compact metric space the component of a point is the intersection of its classes under chains of steps shorter than $`1/n`$, for positive integers $`n`$. Each class is both open and closed, and contains the component. If their intersection were disconnected, it could be covered by two disjoint open sets at positive distance each meeting it. By compactness a whole class for large enough $`n`$ would lie in this cover, contradicting the chain condition. It follows also that some class is contained in any given neighbourhood of the component.

Let $`C`$ be a component of $`X`$. It is closed. If bounded it is a compact connected set of finite length. Suppose it is unbounded, fix $`p\in C`$ and $`r>0`$, and let $`K=C\cap\overline B(p,r)`$. Every component of $`K`$ meets the sphere of radius $`r`$. Otherwise a chain class in $`K`$ containing that component and missing the sphere would be a nonempty proper relatively open and closed subset of $`C`$. Only finitely many components of $`K`$ meet $`B(p,r/2)`$, since each such component has length at least $`r/2`$ by the connectedness of its distance image, and the components are disjoint compact sets. Consequently the component of $`p`$ in $`K`$ is a neighbourhood of $`p`$ in $`C`$.

In either case any two points of $`C`$ belong to a common compact connected subset. Indeed the relation of lying in such a subset is transitive by taking unions, and all its classes in $`C`$ are open by the neighbourhood property. By [Alberti and Ottolini, Proposition 3.4](https://arxiv.org/pdf/1705.09941#page=11), distinct points of this compact connected set can be joined in it by an injective rectifiable arc.

## Ordering each component

As in the triod proof, every compact rectifiable simple arc in $`X`$ has mass at least $`c/2`$ times its length. There cannot be a rectifiable simple closed curve, since its length is at least twice its diameter and a point has zero mass. Two different simple rectifiable arcs between the same points would give such a curve. Indeed a component of the part of one arc outside the other has two distinct endpoints on the other arc, and closing it along the other arc gives a simple closed curve. Thus each pair has a unique simple rectifiable arc.

Let $`d_C`$ be the length of this arc, and zero for coincident points. Two arcs starting at the same point have an initial subarc as their intersection, possibly just the starting point, by uniqueness. Removing the common part and joining the remaining parts gives the arc between their ends and proves the triangle inequality. For $`u,v\in C`$, closing the arc by the segment from $`v`$ to $`u`$ shows that its diameter is at most $`(d_C(u,v)+|u-v|)/2`$. Comparing this to the mass bound gives

```math
(c-1)d_C(u,v)\le |u-v|\le d_C(u,v).
```

Fix $`o\in C`$. Group the other points by whether their arcs from $`o`$ share a nontrivial initial subarc. This is an equivalence relation since two nontrivial initial subarcs of the same arc share a nontrivial initial subarc. There are at most two classes by the triod bound at $`o`$. Within a class the arcs are nested, since any split after a common nontrivial part would give a triod at the split. Assign opposite signs to the classes. The signed distance from $`o`$, zero at $`o`$, is an isometry from $`(C,d_C)`$ onto an interval of the real line. This interval is closed since the metric is complete by the displayed bounds and closedness of $`C`$. This proves the classification, including properness in the unbounded cases.

## Finding small open and closed pieces

There are at most three pairwise disjoint proper simple rays in $`X`$ parametrized by arclength. Indeed take initial lengths $`R`$ on four such rays. Their union has mass at least $`2cR`$ and diameter at most $`2R`$ plus the maximum distance between their starting points, a contradiction for large $`R`$.

If all components were unbounded there would therefore be at most three. Each would be relatively open, since the other components are closed. The endpoint bound would exclude rays, so each component would be a proper line. Two lines would provide four disjoint rays, taking tails in both directions. Hence a disconnected support must have a bounded component $`C`$. Choose a closed ball containing $`C`$ in its interior. Inside the compact intersection with $`X`$, the set $`C`$ is still a component. A chain class containing $`C`$ and missing the boundary sphere now gives the desired compact relatively open subset of $`X`$.

No nonempty compact relatively open subset can be connected. It would itself be a component, so would be either an isolated point, impossible by the mass bounds, or a compact arc with an isolated endpoint, excluded above. Hence any such subset splits into two disjoint nonempty compact relatively open subsets. Repeat down a binary tree. Each infinite branch has nonempty intersection by compactness, and distinct branches give distinct components since no component can cross such a partition. Only countably many components can have positive length, by local finiteness of $`\mathcal H^1`$ and disjointness. All the others are singletons. At any of these singletons the chain classes inside the original compact subset shrink to the point, as proved above.

The argument gives no lower bound for the mass carried by the singleton components. It does not rule out the disconnected case.
