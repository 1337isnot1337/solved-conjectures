# Light edges between deficient five-flow paths

In a connected loopless cubic multigraph, fix distinct vertices $`p,q`$ and suppose there is a signed current of magnitude one or three on every edge which, together with a virtual current two from $`p`$ to $`q`$, has divergence $`5\sigma_v`$ at every vertex, where $`\sigma_v=\pm1`$. Such a current exists for any ordered pair in a smallest five-flow counterexample. Call physical edges of magnitude three heavy and those of magnitude one light. A deficient shore $`X`$ has $`5\sigma(X)-3|\delta X|=2`$. Write $`U`$ for the union of all its physical cut edges over all deficient shores.

There is a polynomial-time change of current that either gives a nowhere-zero five-flow or has the following properties simultaneously.

1. The entire heavy subgraph is a forest. The edges in $`U`$ form paths.
2. Delete $`p,q`$ from those paths, and keep the $`k`$ remaining paths with at least one edge. Orient light edges in the direction in which their signed value is $`+1`$. The light edges joining two **internal vertices** of these paths form an acyclic directed graph after each path is identified to one vertex. In particular there is a single ordering of the paths in which every such link goes strictly forward.
3. Let $`b`$ count the light incidences at these internal vertices whose opposite ends are outside the internal vertices. The entire set of physical edges needed for the permitted-zero tests at this bisection satisfies

```math
 |U|\le 4+k+kb+2\lfloor k^2/4\rfloor.                            \tag{LP1}
```

In every nonempty subcollection of paths, some path has all its incoming internal-site light sockets attached outside the subcollection. By alternation these account for at least half its internal vertices, rounded down. A possibly different path has the same property for all its outgoing sockets. These are the source and sink in the induced directed graph.

Thus bounded path count and bounded attachment to the exterior suffice for a bounded physical contraction preserving **all** permitted-zero tests at once. The exterior itself can have arbitrary order. For a prescribed physical edge take its ends as the virtual pair. Every surviving deficient cut then crosses that edge. [Existence for prescribed vertices](ONE-UNIT-CUT-OBSTRUCTION.md#5-a-balanced-unit-defect-for-every-prescribed-pair). [Physical contraction and exact permitted-zero test (CE2)](ERASING-CYCLES-FROM-ALL-DEFICIENT-FIVE-FLOW-CUTS.md).

## Switching along a directed cycle of paths

Keep the virtual current fixed. Add a unit modular circulation on a simple directed traversal of an undirected physical cycle whenever the new residues are nonzero, and take their unique representatives in $`\{-3,-1,1,3\}`$. The resulting augmented divergence is odd, divisible by five and at most eleven in absolute value, including at $`p,q`$. It is therefore again $`\pm5`$. Its signs sum to zero. Every cut deficit is at most two. If none is positive, the ordinary signed cut criterion gives a nowhere-zero five-flow. Otherwise every deficient shore contains $`p`$, excludes $`q`$ and sends three outward on each physical crossing. In particular every such edge must be heavy in **every** augmented witness for the same bisection and virtual pair. By the degree argument of (CE1), their union has maximum degree two.

On an all-heavy cycle both unit shifts preserve nonzero residues. In the direction of the shift a value $`+3`$ becomes $`-1`$, and $`-3`$ becomes $`+3`$. Choose the traversal with at least one $`+3`$ to decrease the heavy-edge count. This includes a cycle of two parallel edges. After removing all such cycles the heavy edges form a forest, so each nontrivial component of $`U`$ is a path.

At an internal vertex of a path left after deleting $`p,q`$, the two path edges both point outward with signed value $`3\sigma_v`$. Indeed each edge crosses some deficient shore, with a positive sign inside and a negative sign outside, by (CE1). The third edge has outward value $`-\sigma_v`$. Consequently a light edge arrives at a positive internal vertex and departs from a negative one.

Suppose that the directed graph in assertion 2 has a simple directed cycle of $`m`$ links, including a loop when both ends of a link lie on the same path. On each visited path join its entry site to its exit site by the unique path segment. The sites are distinct since each has only one light incidence. The segments and links form a simple physical cycle, also for a loop or a directed digon. A segment starts positive, ends negative, and has length $`2j+1`$ with $`j\ge0`$. In the traversal its heavy currents alternate $`+3,-3,\ldots,+3`$. Adding one on the cycle makes $`j+1`$ heavy edges light on this segment and makes one light link heavy. The total heavy-edge count drops by the sum of the $`j`$'s. If all are zero, the bisection stays fixed: at a positive site the used outward values $`(3,-1)`$ become $`(-1,3)`$, and at a negative site the signs are reversed. Each used heavy edge now has magnitude one in another witness for the same bisection. This contradicts its membership in $`U`$. Thus every directed cycle found at this stage gives a strict improvement.

Repeat the two cycle tests, recomputing the bisection and $`U`$ after a change. There are at most $`|E(G)|`$ changes. The cut criterion and the residual minimum-cut membership test of (CE1) compute $`U`$ in polynomial time. Both cycle searches and the physical lifts are polynomial as well. The resulting bisection still uses the specified virtual pair.

## Counting physical edges on all paths

Write $`t`$ for the number of internal vertices, $`a`$ for the number of light links between them. Each has one light incidence, so $`t=2a+b`$. In a topological ordering $`1,\ldots,k`$, give path $`i`$ weight $`w_i=i-(k+1)/2`$. Each directed link increases weight by at least one. On each path the incoming and outgoing light sockets, **including** the exterior sockets, alternate along its internal sites. Their count difference in absolute value is at most one. Removing the $`b`$ exterior sockets perturbs the weighted sum of the differences by at most $`b(k-1)/2`$. For $`k\ge1`$ this gives

```math
 a\le \sum_i w_i(\deg^-i-\deg^+i)
   \le \sum_i |w_i|+\tfrac12(k-1)b
   =\lfloor k^2/4\rfloor+\tfrac12(k-1)b.
```

The paths have $`t+k`$ edges altogether, and deleting $`p,q`$ removed at most four more. This proves (LP1), also directly when $`k=0`$. The connected contraction (CE2) has at most $`1+|U|`$ vertices. Its original capacities, physical labels and zero permissions are retained. The argument gives no absolute bound on $`k`$ or $`b`$ in a minimum counterexample.

The [standalone checker](verify_deficient_path_links.py) tests the modular switches, the unchanged-sign equality case and the quadratic count.
