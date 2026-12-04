# Restoring a contracted forest across physical bonds

Let $`G`$ be a finite connected bridgeless multigraph, $`F`$ any forest, and $`Q=G/F`$, retaining loops outside the forest. Let $`q\ge3`$ be an integer. Suppose $`Q`$ admits a circular $`r`$-flow with $`2\le r<q`$. Then $`G`$ has a nowhere-zero $`\mathbb Z_q`$-flow if every bond $`B`$ crossing $`k\ge2`$ edges of $`F`$ satisfies

```math
                    |B|\ge\frac{q}{q-r}k.                              \tag{RF1}
```

There is no restriction on the number of tree components or the size of the forest. More generally, grouping the forest edges by bonds that fail (RF1) lets one test each group independently in a given orientation. For a smallest five-flow counterexample this also gives a common high circular-flow lower bound for all mixtures of deletion and contraction on a suitably separated matching.

## Integer currents close to a real reference

Orient $`Q`$ along its $`r`$-flow. Scaling it by $`q/r`$ gives a circulation $`h`$ in the box $`[1+\eta,q-1-\eta]`$, with $`\eta=q/r-1>0`$. Give the forest edges arbitrary fixed orientations and extend $`h`$ to a real circulation on $`G`$. Its currents $`y_e`$ on the forest are uniquely determined by balancing the vertices along each tree.

For each $`e\in F`$, every nonzero-modulo-$`q`$ integer within distance one of $`y_e`$ is individually attainable, with all other forest edges contracted and ordinary currents integral in $`[1,q-1]`$. Indeed the closed circulation box on $`Q`$ has integral vertices, and the linear inverse coordinate on $`e`$ has integer coefficients. Its image is a closed interval with integer endpoints. The coordinate is nonconstant because some cycle of $`G`$ goes through $`e`$. Its signed cycle circulation restricts to a direction of the circulation space on $`Q`$. The point $`h`$ lies in the relative interior of the box section, so $`y_e`$ lies strictly inside that interval. Every integer within distance one consequently lies in the interval. On restoring $`e`$ with that fixed integer value, ordinary network integrality gives an integer circulation with the required bounds. At least one of these integers is nonzero modulo $`q`$, including if $`y_e`$ is a multiple of $`q`$.

Choose any nonempty alphabet $`A_e`$ consisting of such integers. Taking all admissible values gives at most three choices per edge. The nearest nonzero-modulo-$`q`$ integers give at most two, and one can also prescribe a single choice. Put $`d_e=\max_{j\in A_e}|j-y_e|\le1`$.

## Which prescribed values can be restored together?

For a full tuple $`j`$ put the prescribed current $`j_e`$ on $`e`$, keeping the ordinary edges in their oriented box $`[1,q-1]`$. This is an integral transshipment problem. A feasible flow realizes all the requested residues on the original graph.

If it fails, one physical bond witnesses the failure. Indeed cut feasibility asks that the signed demand on every vertex set be at most its available outward capacity. These are the usual circulation inequalities after fixing the forest currents. They follow, for example, by subtracting the lower bounds on all edges and using a maximum flow. A positive violation adds over connected components of the induced physical shore. Choose a violating connected component. If its complement has several components, a component violates the reversed inequality, and its complement is connected because all the other components attach to the first shore. This argument uses connectivity in $`G`$ and allows $`G-F`$ to be disconnected.

For such a violating bond, write $`D=B\cap F`$. Relative to $`h`$, the changes on the forest require an absolute net transfer across the ordinary boundary of at most $`\sum_{e\in D}d_e`$. Each ordinary crossing permits a perturbation of at least $`\eta`$ in either direction. Thus the witness satisfies

```math
                  \eta (|B|-|D|)<\sum_{e\in D} d_e.                    \tag{RF2}
```

A witness with $`D`$ empty is impossible. If $`D`$ consists of one edge, the cut inequality already follows from individual attainability of its assigned value, because the forest currents on edges internal to either side cancel.

Join all edges in $`D`$ into a common group whenever an original bond satisfies (RF2) and $`|D|\ge2`$, and take the resulting connected components on $`F`$. For each group $`U`$, test a proposed tuple on $`U`$ by contracting $`F-U`$ and fixing only the values on $`U`$. **The full relation on the alphabets is the Cartesian product of these group relations.** Every global solution restricts to a solution of each test. Conversely, if locally feasible tuples failed when combined, a witnessing bond would have its whole set $`D`$ in one group. That group's physical test retains this cut and checks the same inequality, since all other forest edges are internal to its shores. This contradicts local feasibility. In particular (RF1) ensures that every group is a singleton and that every full choice from the alphabets is feasible. This proof does not assume that the forest is an inclusion-minimal contraction.

The groups can also be discovered during feasibility testing. Start with singleton groups and retain the feasible tuples on each. If a group has no feasible tuple, the restricted test has failed. Otherwise combine one surviving tuple from every group and test it in $`G`$. On failure, extract a physical bond as above. It meets at least two current groups and satisfies (RF2); merge the groups it meets and retest only their union. There are at most $`|F|-1`$ mergers. If the largest connected component for (RF2) has size $`t`$, at most $`2|F|3^t`$ partial tuple tests and $`|F|`$ full tests suffice to find a solution or certify that none exists in these alphabets. A negative result applies to the prescribed box and alphabets. Different orientations and larger split values remain available on the original graph.

Even on a four-cycle the dependence can be genuine. Orient the cycle consistently, contract two opposite edges and put current $`5/2`$ on both ordinary edges. For the nearest alphabet $`\{2,3\}`$ at both restored edges, precisely the two equal-current assignments lift. The bond consisting of the two restored edges witnesses both failures.

## Mixed minors of a smallest five-flow counterexample

Let $`G`$ now be a smallest bridgeless cubic graph without a five-flow, fix $`0<\epsilon\le1`$, and let $`S`$ be a matching such that every original bond meeting at least two edges of $`S`$ has width at least $`5|B\cap S|/\epsilon`$. For every nonempty $`T\subseteq S`$, mark each of its edges for either deletion or contraction. The resulting graph, with degree-two vertices optionally suppressed, has circular flow number in

```math
                            (5-\epsilon,5].                            \tag{RF3}
```

For the lower bound, a circular flow of value at most $`5-\epsilon`$ on the mixed minor gives one on $`G/T`$ by identifying the endpoint pairs of its deleted edges as well. Applying (RF1) to $`T`$ in $`G`$ would produce a five-flow. For the upper bound, if there are only contractions, a modular flow with its sole zero on any one chosen edge in $`T`$ descends to a five-flow on $`G/T`$. Such single-zero flows are available at every edge by [the minimum-counterexample reduction](PLATEAU-COMPONENTS.md#every-minimal-counterexample-contraction-has-circular-flow-number-five). If the deleted set $`D`$ is nonempty, $`G-D`$ is connected and bridgeless. Otherwise some physical bond would be contained in $`D`$ together with at most one additional edge. Its width is at least three, so it would have $`k\ge2`$ crossings in $`S`$ and width at most $`k+1`$, contrary to the hypothesis. Suppressing degree-two vertices of $`G-D`$ gives a smaller bridgeless cubic graph, or a cycle if there are no cubic sites. Vertex minimality gives a five-flow, and further contractions preserve it. Parallel edges in a suppressed cubic graph are covered by the [ordinary multigraph reduction](PRESERVING-THE-MINIMUM-CYCLIC-CUTS-OF-NEAR-FIVE-CORES.md).

Two ways to select the matching give concrete consequences.

- For a fixed support-size bound $`m\ge2`$, put $`w=\lceil 5m/\epsilon\rceil-1`$. Declare two edges incompatible if they are adjacent or lie on a common bond of width at most $`w`$. Each edge has at most $`4+(w-1)B_w`$ incompatible partners by the [bounded physical-bond count](CONTRACTION-MINORS-FOR-ALL-SMALL-TERMINAL-BONDS.md). Greedy selection on the $`3n/2`$ edges gives a matching of size at least $`3n/(2(5+(w-1)B_w))`$. Every nonempty subset of at most $`m`$ selected edges obeys (RF3) simultaneously for all mixtures. The condition above need only be applied to that subset.
- For arbitrary support sizes suppose the edge expansion of $`G`$ is $`a>0`$, measured by boundary divided by the smaller shore order. Choose $`s\ge1`$ with $`a(s+1)\ge5/\epsilon`$. Greedily select edges at mutual endpoint distance at least $`2s+1`$. A maximal choice has size at least $`n/(12\cdot4^s)`$ by the [cubic ball count](CIRCULAR-FLOW-NUMBERS-AFTER-SIMULTANEOUS-SEPARATED-DELETIONS.md). On the smaller connected shore of any bond crossing $`k\ge2`$ chosen edges, the $`k`$ crossing endpoints have disjoint radius-$`s`$ neighborhoods within the shore. Each contains at least $`s+1`$ vertices by a path to another crossing endpoint. Hence the bond has width at least $`a(s+1)k`$, proving (RF3) for every nonempty subset at once.

The original [separated-deletion estimate](CIRCULAR-FLOW-NUMBERS-AFTER-SIMULTANEOUS-SEPARATED-DELETIONS.md) controls deletions through circulations on their suppressed cores. Here contraction provides the common lower comparison for every mixed minor, and the tests (RF1)–(RF2) apply to arbitrary branched forests as well.
