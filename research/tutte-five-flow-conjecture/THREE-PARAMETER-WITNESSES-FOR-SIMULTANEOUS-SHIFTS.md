# A three-parameter edge can force simultaneous nonvanishing

A physical edge depending on three adjustable currents can supply a strict surplus for the rest of a connected shift system. If every shared edge depends on exactly three currents, every parameter has at least three available values, and the number of incident constraints at each parameter is at most its list size, then a nowhere-zero circulation exists. The number of parameters is unrestricted. A spanning family of suitable triples suffices even when other edges depend on more parameters.

## Currents and the greedy surplus

Use the original circulation family $`h(x)=h+\sum_i x_i v_i`$ and the lists $`L_i\subseteq\mathbb F_5^*`$ defined in the [two-parameter reduction](THREE-CONSTRAINT-SIMULTANEOUS-CYCLE-SHIFTS.md). Absorb physical edges depending on one current into these lists. For each other nonconstant edge retain its support $`E`$ of size at least two and its condition

```math
 b_E+\sum_{i\in E}a_{Ei}x_i\ne0,\qquad a_{Ei}\ne0.
```

Repeated supports may impose distinct conditions and contribute separately to the occurrence degree $`d(i)`$, the number of conditions containing $`i`$. Identical conditions, including nonzero scalar multiples, need only be kept once. The parameter graph is simple and joins distinct parameters appearing together in some condition. Each support gives a clique. Work on each connected component separately and assume $`|L_i|\ge d(i)`$ everywhere.

A strict surplus at one vertex suffices for a simultaneous choice. Root a spanning tree of the parameter graph at that vertex and assign values from children to parents. Each condition forbids at most one value when its last variable is assigned. At any nonroot vertex a condition containing its unassigned parent remains unfinished, and the root has a surplus. This works with arbitrary constant terms, including those obtained by substitution.

## A sufficient test on two parameters

Suppose $`u,v`$ share a triple $`E=\{u,v,w\}`$, each has a list of size at least three, and there is no two-element constraint on $`\{u,v\}`$. Assume that deleting $`u,v`$ leaves the parameter graph connected. Choose their values to satisfy

```math
 a_{Eu}x_u+a_{Ev}x_v=-b_E.
```

Indeed, the two sets $`a_{Eu}L_u`$ and $`-b_E-a_{Ev}L_v`$ each have at least three elements in a field of five elements, so they intersect. No condition is completed by just these two assignments. The selected triple now requires only $`a_{Ew}x_w\ne0`$, already guaranteed by the list at $`w`$.

Substitute in all conditions. Each condition now involving exactly one parameter removes at most one of its available values, and its removal decreases that parameter's occurrence degree by one. The selected triple lowers the degree at $`w`$ without deleting any value. Conditions with two or more surviving variables retain their incidences. Thus $`w`$ has a surplus and all other vertices remain degree-feasible. Their parameter graph is precisely the old graph with $`u,v`$ deleted, since every pair of surviving variables sharing an original constraint still shares that constraint. The greedy argument completes the assignment, even if other supports have more than three parameters.

## When a suitable pair is guaranteed

Call a triple clean if none of its three pairs supports a two-element constraint. Suppose the triangles from clean triples span a connected graph $`T`$ on all vertices of the component, and every list has at least three values. This applies in particular when every retained condition has exactly three parameters. Isolated vertices with nonempty lists can be assigned directly.

Every edge of $`T`$ lies on a triangle. Hence $`T`$ has no bridge. Pick an end block $`B`$ of $`T`$ and denote its cut vertex by $`c`$. If $`T`$ is itself a block, let $`B=T`$ and take any vertex as $`c`$. This block has at least three vertices and is two-vertex-connected. Choose $`u\in B\setminus\{c\}`$. We need a neighbor $`v\ne c`$ such that $`B-\{u,v\}`$ stays connected.

If $`B-u`$ has no cut vertex, any neighbor of $`u`$ distinct from $`c`$ works. There is such a neighbor by two-connectivity. Otherwise $`B-u`$ has at least two end blocks. Choose one whose noncut vertices omit $`c`$. Its interior contains a neighbor of $`u`$, since otherwise its sole cut vertex would also disconnect $`B`$. Choose this neighbor as $`v`$. It is a noncut vertex of $`B-u`$, as required. The original end block meets the rest only at the surviving $`c`$, so $`T-\{u,v\}`$ is connected and spans the full remaining parameter graph. The edge $`uv`$ belongs to a clean triple. The two-parameter test above now yields the simultaneous nowhere-zero choice.

This excludes a class of full covers on the original circulation family. Establishing the required directions, occurrence degrees and lists in an arbitrary minimum counterexample remains open.

The [mixed-support theorem](UNBOUNDED-ARITY-SIMULTANEOUS-SHIFTS.md) proves nonvanishing for arbitrary intersections and unbounded support sizes when every shared condition involves at least three variables. It also includes binary conditions satisfying a direct test on their forbidden values.
