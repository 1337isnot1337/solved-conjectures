# Monochromatic trees in measurable colourings

[Axenovich, Liu and Sagdeev, Question 13](https://arxiv.org/pdf/2512.15516v3#page=21) ask about the ordinary and induced Ramsey thresholds for countable forests in Euclidean space. Here is a result for **Lebesgue measurable colour classes**. It covers forests up to the cardinality of the continuum. The question for unrestricted colourings remains separate.

Work in $`\mathbb R^n`$, $`n\ge2`$, and join all pairs at distance one. Let $`\mathfrak c=|\mathbb R|`$. Let $`T_*`$ be the tree of finite sequences from an alphabet of size $`\mathfrak c`$. Its root is the empty sequence, and its edges append a single letter.

**Theorem.** Given a partial colouring with finitely many measurable classes and domain $`E`$, one can partition $`E`$ into three measurable sets $`B,R,Z`$ with these properties.

* $`Z`$ is null.
* The original colouring on $`B`$ is proper.
* For each $`x\in R`$ there is a point $`y\in R`$ of the same colour at distance one from $`x`$. For every $`\rho\gt0`$ there is a monochromatic induced copy of $`T_*`$ in $`R`$ rooted at $`x`$. Its even levels lie in the open ball $`B(x,\rho)`$ and its odd levels in $`B(y,\rho)`$.

In particular a **single** copy contains every forest of cardinal at most $`\mathfrak c`$ as an induced subgraph. Join a new vertex to one vertex in each component, root the resulting tree at that vertex and give siblings distinct letters. The paths from the root give the sequences. Delete the new vertex. This works also for components consisting of isolated vertices.

## Consequences

Let $`A_k`$ be the supremal upper Banach density of a measurably and properly $`k`$-colourable domain, as in the [finite theorem](README.md#the-finite-tests). For every forest $`F`$ with an edge and at most $`\mathfrak c`$ vertices, the supremal upper Banach density of a domain carrying a measurable $`k`$-colouring with no monochromatic induced $`F`$ equals $`A_k`$. The same holds for ordinary copies. In fact avoiding $`F`$ forces $`R`$ empty, while a proper colouring avoids even a monochromatic edge.

For a full measurable $`k`$-colouring the **lower** Banach density of $`R`$ is at least $`1-A_k`$. Indeed the complementary upper density is at most $`A_k`$. Here lower density uses the liminf of the infimum over translates of expanding cubes. Thus for $`k\lt K=\chi(\mathbb R^n)`$, the measurable set $`R`$ of such roots has positive lower density by the [finite-test equivalence](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Finite-tests-for-Euclidean-distance-colorings-December-9-2026/build/sections/intro.tex#L29-L51). That equivalence also gives a measurable proper $`K`$-colouring. Hence both forest thresholds among measurable colourings equal $`K`$.

In particular this applies to **nine colours in three dimensions and thirteen in four** using the [spatial lower bounds](../README.md). For eight colours in three dimensions, [Uyar's Theorem A](https://www.aliuyar.dev/math/chromatic-number-r3-at-least-10/) gives the explicit lower density

```math
 1-A_8\ \ge\ 1-8\cdot1241/10000=0.0072 .
```

This uses finite subadditivity of upper Banach density for the eight unit-distance-avoiding classes in $`B`$. The estimate is for the measurable set $`R`$ of roots taken over all colours. A single colour need not occupy a fixed fraction of every large cube.

## Vertices with no neighbours of positive spherical measure

It suffices to treat one class. Choose a Borel subset $`C`$ of the class missing only a null set. Write $`\sigma`$ for normalized surface measure on the unit sphere and put

```math
 D(x)=\{u\in S^{n-1}:x+u\in C\},\qquad
 B_0=\{x\in C:\sigma(D(x))=0\}.
```

Take as $`B`$ for this class the points of $`B_0`$ that have Lebesgue density one in $`B_0`$. Only a null subset of $`B_0`$ is lost. For any bounded cube $`Q`$ the function

```math
 v\longmapsto \int_{B_0\cap Q} 1_{B_0}(x+v)\,dx
```

is continuous by continuity of translations in local $`L^1`$. Its integral over unit vectors is zero by Tonelli. Nonnegativity and full support give zero for **every** unit vector. Two density-one points at displacement $`v`$ would give a positive integral on a cube about the first, by intersecting two sets of density one there. This proves that $`B`$ contains no unit pair.

## Keeping usable neighbours

For $`x\in C`$ call a unit pair $`x,x+u\in C`$ usable if $`u`$ lies in the support of $`\sigma`$ restricted to $`D(x)`$ and $`-u`$ lies in the corresponding support at $`x+u`$. These are Borel conditions, as one can use a countable basis of open sets on the sphere.

For each $`x`$ the first support test loses a null subset of $`D(x)`$. The map $`(x,u)\mapsto(x+u,-u)`$ preserves the product of volume and $`\sigma`$, by translation invariance and reflection. Therefore by Tonelli the second test also loses a null subset of $`D(x)`$ for almost every $`x`$.

To make this true at **every** point used in the construction, let $`N_0`$ be the null exceptional set for the second test and recursively put

```math
 N_{j+1}=N_j\cup\{x:\sigma(\{u:x+u\in N_j\})\gt0\}.
```

All these sets are Borel and null by Tonelli. Take $`R=C\setminus(B_0\cup\bigcup_jN_j)`$. For any $`x\in R`$, almost every $`u\in D(x)`$ gives a usable pair with its other endpoint in $`R`$. Indeed a usable endpoint already has positive spherical measure of neighbours, and the recursion excludes the exceptional sets. For a usable pair within $`R`$, every open neighbourhood of either endpoint contains a positive spherical measure of usable neighbours of the other endpoint in $`R`$.

The sets $`B,R`$ so obtained over the colours leave only the null set $`Z`$. It remains to embed the tree.

## Choosing neighbours in general position

Any Borel subset of the unit sphere of positive surface measure contains a set of size $`\mathfrak c`$ meeting every proper affine hyperplane in only finitely many points. To see this, use stereographic coordinates $`z\in\mathbb R^{n-1}`$, dropping one point. The preimage $`A`$ has positive Lebesgue measure since the surface element has a positive smooth density. For some $`b\in\mathbb R^{n-1}`$ the curve

```math
 z(t)=b+(t,t^2,\ldots,t^{n-1}),\qquad 0\lt t\lt1
```

meets $`A`$ on a set of parameters of positive measure. Integrate first over $`b`$ and then over $`t`$ to see this. Such a parameter set has cardinal $`\mathfrak c`$, and the curve is injective. In these coordinates a hyperplane section has equation

```math
 \alpha\lVert z\rVert^2+\beta\cdot z+\gamma=0
```

with coefficients not all zero. This follows by substituting $`(2z,\lVert z\rVert^2-1)/(1+\lVert z\rVert^2)`$. If $`\alpha\ne0`$ the polynomial in $`t`$ has degree $`2(n-1)`$. Otherwise the distinct powers and the constant give a nonzero polynomial as well. This proves the claim, including for $`n=2`$.

## An induced tree with prescribed root

Fix $`x\in R`$ and choose one usable neighbour $`y\in R`$. Take disjoint open balls about them of a common radius smaller than $`\min(\rho,1/3)`$. In this colour let $`V`$ consist of all endpoints in $`R`$ of usable pairs going between the two balls with both ends in $`R`$. Use the **full** unit-distance graph on $`V`$. Every $`z\in V`$ has a positive spherical measure of neighbours in $`V`$ across the balls, by the support property. There are no edges within either ball.

At a fixed $`z`$ one may take the Borel set of usable neighbours in $`R`$ of this colour inside the opposite ball. The preceding argument gives a set $`S_z`$ of $`\mathfrak c`$ such neighbours on the sphere about $`z`$. For any other $`w\in V`$, only finitely many vertices of $`S_z`$ are adjacent to $`w`$. In fact a point at distance one from both centres lies on their perpendicular bisector.

Order the vertices of $`T_*`$ starting with the root, so that parents precede their children and every proper initial segment has size less than $`\mathfrak c`$. For this, enumerate the tree by the initial ordinal of cardinality $`\mathfrak c`$. At each stage list the as yet unlisted prefixes of that sequence in order of length, including the sequence itself. Each stage adds finitely many vertices. Before stage $`\xi`$ at most $`\max(\aleph_0,|\xi|)`$ vertices have been listed.

Map the root to $`x`$. At each subsequent step with parent image $`z`$, choose a new point of $`S_z`$ avoiding every earlier point and every neighbour of any earlier point distinct from $`z`$. Each earlier point excludes at most countably many candidates by the preceding paragraph. The total excluded has cardinal less than $`\mathfrak c`$, since for $`\lambda\lt\mathfrak c`$ one has $`\lambda\aleph_0\lt\mathfrak c`$. This uses no continuum hypothesis or regularity of $`\mathfrak c`$. Each step gives exactly the required adjacency to the earlier vertices. The balls alternate with the levels, proving the theorem.

[Lean](SparseInfinite.lean) checks this last graph argument from the neighbour sets and a supplied order, as well as the countably branching instance with an explicit parent map. The geometric and measure arguments and the construction of the order for $`T_*`$ are written proofs. See the [verification record](audit.md).
