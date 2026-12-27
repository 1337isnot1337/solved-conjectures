# Eulerian lattices of length 5 can violate the lower bound for polytopes

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

For a convex 4-polytope let $`f_i`$ be the number of $`i`$-dimensional faces and $`f_{03}`$ the number of pairs of a vertex and a facet that contains it. Kalai proved

```math
g_2^{\mathrm{tor}}=f_{03}-3(f_0+f_3)+10\ge0 .
```

[Ziegler](https://arxiv.org/pdf/math/0208073#page=5) wrote in his lecture at the 2002 International Congress of Mathematicians that this inequality is “still not established for the case of strongly regular 3-spheres, or for Eulerian lattices of length 5”. He means *connected* lattices: the graph formed by the atoms and coatoms is connected.

**Result.** The inequality is false for connected Eulerian lattices of length 5. For strongly regular 3-spheres it stays open.

## The example

Let $`T`$ be the 7-vertex torus, with vertices $`0,\dots,6`$ and the triangles $`\{i,i+1,i+3\}`$ and $`\{i,i+2,i+3\}`$ modulo 7. It has 7 vertices, 21 edges and 14 triangles, and the link of each vertex is a hexagon.

1. Take the suspension of $`T`$: add two new vertices $`a,b`$ and use the 28 tetrahedra $`t\cup\{a\}`$ and $`t\cup\{b\}`$ for the triangles $`t`$ of $`T`$.
2. Glue the boundary of a 4-simplex to this complex at the single vertex $`a`$, and another one at $`b`$. Each brings 4 new vertices, 10 edges, 10 triangles and 5 tetrahedra.

Let $`L`$ consist of all faces of the resulting simplicial complex, the empty face included, and a top element.

**Theorem 1.** $`L`$ is a connected Eulerian lattice of length 5 with

```math
(f_0,f_1,f_2,f_3)=(17,55,76,38),\qquad f_{03}=152,\qquad g_2^{\mathrm{tor}}=152-165+10=-3 .
```

*Proof.* The suspension has $`9`$ vertices, $`21+14=35`$ edges, $`14+42=56`$ triangles and 28 tetrahedra. Adding the two simplex boundaries gives the stated numbers, and $`f_{03}=4f_3`$.

The intersection of two faces of a simplicial complex is a face, so $`L`$ is a lattice. It is graded, and all intervals below a face are Boolean. It is connected because the complex is.

It remains to look at the intervals $`[x,\hat1]`$. Every triangle lies in exactly two tetrahedra. The link of every edge is a disjoint union of cycles, in fact a single cycle, so it has as many vertices as edges. The interval above a vertex has equally many elements of odd and even rank exactly when the link of the vertex has Euler number 2. The link of $`a`$ is the disjoint union of a torus and the boundary of a tetrahedron, with Euler number $`0+2`$. The same holds for $`b`$. The link of a vertex of $`T`$ is the suspension of a hexagon, and the link of each of the other 8 vertices is the boundary of a tetrahedron. All these are 2-spheres. Finally $`17-55+76-38=0`$, which settles the interval $`[\hat0,\hat1]`$. $`\square`$

The idea is that a torus in one link may be balanced by a sphere glued on at that vertex. Each such sphere lowers $`f_1-4f_0`$ by 6, and the suspension has $`g_2=9`$ only.

## Consequences for the cones of $`f`$-vectors

Ziegler compares rational polytopes, polytopes, strongly regular 3-spheres and connected Eulerian lattices of length 5, and the closed cones with apex $`(5,10,10,5)`$ spanned by their $`f`$-vectors:

```math
f\text{-Cone}(\mathcal P_4^{\mathbb Q})\subseteq f\text{-Cone}(\mathcal P_4)\subseteq f\text{-Cone}(\mathcal S_4)\subseteq f\text{-Cone}(\mathcal L_4).
```

He asks whether any of these inclusions is strict. For polytopes the fatness

```math
F=\frac{f_1+f_2-20}{f_0+f_3-10}
```

is at least $`5/2`$, by the inequality above. For $`L`$ it is $`111/45=37/15`$. So the cones for polytopes and for connected Eulerian lattices differ, and **at least one of the last two inclusions is strict**. This does not decide which one.

The fatness can be lower still.

**Theorem 2.** There are connected Eulerian lattices of length 5 with $`g_2^{\mathrm{tor}}\to-\infty`$ and fatness tending to $`11/5`$.

*Proof.* Let $`q\equiv7\pmod{12}`$ be a prime. The equation $`t^2-t+1=0`$ has two solutions in the field with $`q`$ elements. They are different from $`0`$ and $`1`$, and each is the inverse of the other and also 1 minus the other. So a permutation of four points of the projective line maps a cross-ratio $`t`$ of this kind to one of this kind. Let $`M`$ be the complex on the $`q+1`$ points of the projective line whose facets are the quadruples with such a cross-ratio. Three points and a value $`t\ne0,1,\infty`$ of the cross-ratio determine the fourth point, so every triple lies in exactly two facets.

Hence the link of an edge is a 2-regular graph. The link of a vertex has $`q`$ vertices, all $`q(q-1)/2`$ edges and $`q(q-1)/3`$ triangles, and Euler number

```math
q-\frac{q(q-1)}6=2-2k,\qquad k=\frac{(q-3)(q-4)}{12}.
```

At each of the $`q+1`$ vertices glue on $`k`$ boundaries of 4-simplices. Now all vertex links have Euler number 2, and the faces with a top element form a connected Eulerian lattice, as before. Its numbers are

```math
f_0=(q+1)(4k+1),\quad f_1=\tfrac{q+1}2(q+20k),\quad f_2=2f_3=\tfrac{q+1}6\bigl(q(q-1)+60k\bigr),
```

and $`f_0-f_1+f_2-f_3=0`$. Since $`q^2/k\to12`$, the vector $`(f_0,f_1,f_2,f_3)`$ divided by $`(q+1)k`$ tends to $`(4,10,12,6)`$. So $`F\to22/10`$, and $`g_2^{\mathrm{tor}}=f_1-4f_0+10`$ behaves like $`-6(q+1)k`$. $`\square`$

In Ziegler's coordinates $`\varphi_0=(f_0-5)/(f_1+f_2-20)`$ and $`\varphi_3=(f_3-5)/(f_1+f_2-20)`$ the limit is $`(2/11,3/11)`$, and the dual lattices give $`(3/11,2/11)`$. Together with the region that Ziegler describes for spheres, this shows that the cone for connected Eulerian lattices contains

```math
\varphi_0,\varphi_3\ge0,\qquad \varphi_0+3\varphi_3\le1,\qquad 3\varphi_0+\varphi_3\le1,\qquad \varphi_0+\varphi_3\le\tfrac5{11},
```

where polytopes satisfy $`\varphi_0+\varphi_3\le\frac25`$. We do not know whether $`11/5`$ is the smallest possible limit. The general lower bound is $`F\ge2`$.

## What stays open

* The inequality for strongly regular 3-spheres, which [Brinkmann and Ziegler](https://arxiv.org/pdf/1610.01028#page=2) call one of the two key problems about these cones.
* The inequality for Eulerian lattices in which all intervals of length at least 3 are connected. Ziegler mentions this more restrictive class. The examples here do not belong to it, since the link of $`a`$ is not connected.

## Verification

The [program](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/eulerian-lattice-lower-bound/check_g2.py) checks both theorems' examples (the second for $`q=7,19,31,43`$) and computes Stanley's toric $`g`$-vector of the first directly from its definition. It is $`(1,12,-3)`$. The same holds after taking one or two pyramids, except for a final zero in rank 7, so there are also examples of ranks 6 and 7.

```sh
python3 -I check_g2.py
```

It runs in a few seconds. Nothing here is formalized in Lean or externally refereed.

**Earlier work.** A search on 27 December 2026 of arXiv, Zenodo and the web for Eulerian lattices together with fatness, the toric $`g`$-vector or $`f`$-vector cones found no earlier answer. Brinkmann's [thesis](https://refubium.fu-berlin.de/handle/fub188/8952) on $`f`$-vectors of polytopes, spheres and Eulerian lattices could not be downloaded, so it was not checked.
