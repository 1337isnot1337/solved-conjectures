# Lean formalization

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3789) contributed the Lean formalization with Claude Opus 5.6.

The Lean development proves both generic infinitesimal rigidity bounds, the global rigidity corollary and the sharpness results of the [written proof](PROOF.md). The final theorems require no unproved mathematical results. The final statements are in [CodegreeRigidity.lean](../../lean/Conjectures/CodegreeRigidity.lean), [Examples.lean](../../lean/Conjectures/CodegreeRigidity/Examples.lean) and [Limits.lean](../../lean/Conjectures/CodegreeRigidity/Limits.lean). All names below are in the namespace `CodegreeRigidity`.

## Definitions

Graphs are Mathlib's `SimpleGraph` on a finite vertex type. A configuration assigns a point of $`\mathbb R^d`$ to each vertex. It is generic if all its coordinates together are algebraically independent over the rational numbers (`IsGen`). Such configurations exist (`exists_isGen`).

- `IsRigid d G`: every generic framework of `G` in $`\mathbb R^d`$ is infinitesimally rigid. This means that velocities which preserve all edge lengths to first order preserve all distances to first order.
- `GloballyRigid d G`: if a configuration has the same edge lengths as a generic one, then it has the same distances between all pairs of vertices.
- `MinCodegree G k`: every two different vertices have at least $`k`$ common neighbours.

The proof of `exists_isGen` uses [`BukhIndependentDistances.exists_algIndep`](../../lean/Conjectures/BukhIndependentDistances/Indep.lean) to choose algebraically independent coordinates.

The equivalence of infinitesimal rigidity with the absence of continuous deformations at generic points (Asimow and Roth) is not formalized. It is used only to read the definition. `isRigid_iff_exists` proves that rigidity of one generic framework is the same as rigidity of all of them, and `isRigid_one_iff` that a graph is 1-rigid if and only if every two vertices are connected by a path.

## Main theorems

- `rigid_of_large` (Theorem 1): if $`d\ge1`$, $`n\ge d^3`$ and all codegrees are at least $`d`$, then the graph is $`d`$-rigid.
- `rigid_div_sixteen` (Theorem 2): if all codegrees are at least $`k`$, then the graph is $`\lfloor\frac k{16}\rfloor`$-rigid. This holds for every $`k`$ and every finite graph.
- `exists_constant`: there is a real number $`c\gt0`$ such that for all $`k\ge1`$ every finite graph with codegrees at least $`k`$ is $`\lfloor ck\rfloor`$-rigid. This is the question of Krivelevich, Lew and Michaeli.
- `globallyRigid_of_large` (Corollary 3): if $`n\ge(d+1)^3`$ and all codegrees are at least $`d+1`$, then the graph is globally $`d`$-rigid.
- `exists_sharp`: for all $`d\ge1`$ and $`n\ge d+4`$ there is a graph on $`n`$ vertices with minimum codegree exactly $`d`$ that is neither $`(d+1)`$-rigid nor globally $`d`$-rigid. The graph is the union of two complete graphs that share $`d`$ vertices. The sets of vertices $`A`$ and $`B`$ cover the graph, have $`d`$ vertices in common and each have at least $`d+2`$ vertices. Under these hypotheses `glue_minCodegree` proves the lower bound and `glue_not_isRigid` rules out rigidity in dimension $`d+1`$. For $`d\ge1`$, `glue_not_globallyRigid` rules out global rigidity in dimension $`d`$. The proof uses a rank count and a reflection. The connectivity facts used in the written text are not formalized.

## Limits

- `k14_spec`: the complete graph on 14 vertices without a perfect matching has minimum codegree exactly 10 and is not 10-rigid.
- `const_le`: if a real number $`c`$ has the property that for all $`k\ge1`$ every finite graph with codegrees at least $`k`$ is $`\lfloor ck\rfloor`$-rigid, then $`c\le\frac{27}{32}`$.
- `density_optimal`: on $`0\le s\lt1`$ the function $`\frac1{(1-s)(1+s)^2}`$ is at least $`\frac{27}{32}`$, with equality at $`s=\frac13`$.
- `exists_large_not_isRigid`: for every sufficiently large $`d`$ there is a graph on $`n\ge2.6d`$ vertices with codegrees at least $`d`$ that is not $`d`$-rigid.

The written text uses random graphs for the second and the last of these. The Lean proof uses explicit graphs instead. Their vertices are the points of the plane over a prime field, or several copies of them. Two vertices are adjacent if the line through their points has a slope in a fixed set.

## Published theorems used by the written proof

None of them is a hypothesis of a Lean theorem.

- `villanyi` is Theorem 4 (Villányi), with the three conditions as written. An induction over the last vertex takes the place of the random order.
- `isRigid_of_quotient` is the partition theorem (T2) of Krivelevich, Lew and Michaeli. The connection condition is only required for different vertices of a class.
- `IsRigid.globallyRigid` is the theorem of Jordán that a $`(d+1)`$-rigid graph is globally $`d`$-rigid. The proof removes one vertex at a time and uses derivations of the real numbers.
- The minimum degree theorem (T1) of Jordán, Liu and Villányi is not formalized. The proof of Theorem 2 uses `isRigid_of_dense` instead: a graph on $`m\ge2d+3t`$ vertices in which each vertex has at most $`t`$ non-neighbours is $`d`$-rigid, for $`d\ge1`$. This changes some numbers in the colouring argument, but not the constant $`\frac1{16}`$.

[Large.lean](../../lean/Conjectures/CodegreeRigidity/Large.lean) gives the graph statements (F1), (F2) and (F3) as `gain_min`, `gain_ext` and `Closed.adj_clique`. They use `rk_star_min`, `rk_star_ext` and `link_clique` from [Extension.lean](../../lean/Conjectures/CodegreeRigidity/Extension.lean).
