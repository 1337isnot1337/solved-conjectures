# Terminal immersions in the free edges of a three-flow tensor

Let $`H`$ be a finite connected multigraph with a nonempty set $`T`$ of terminal vertices. Fix reference directions and let $`n_H(z)`$ count the assignments of currents in $`\{1,-1\}\subset\mathbb F_3`$ with divergence $`z`$ on $`T`$ and zero elsewhere. Write $`A=\{z:n_H(z)>0\}`$ and assume $`A\ne\varnothing`$. Thus the graph $`Q=H/T`$ obtained by identifying all terminals has a three-flow. Keep all edges, including resulting loops. Boundary coordinates here are physical vertex divergences.

There is a partition into two forests of $`Q`$ and a set of simultaneously free physical edges. Every terminal graph routed edge-disjointly in the free edges gives a **positive convolution lower bound for the entire integer tensor**. This gives cut and packing tests at arbitrarily many terminals. In a globally minimum quintic counterexample, selecting more than $`(4|V(H)|+4)/9`$ terminals in the original graph forces independently variable terminal dipoles, with the linear bound below.

## A positive routed factor

Use the [free-edge theorem (VS2–3)](INDEPENDENT-VERTEX-SIGNS-IN-EVERY-REALIZED-QUINTIC-TRACE.md#simultaneously-free-edge-directions) on the homogeneous incidence equations of $`Q`$. It gives a partition $`E(H)=J_1\sqcup J_2\sqcup R`$, where each $`J_i`$ is a forest of $`Q`$ and every sign assignment on $`R`$ extends to a three-flow on $`Q`$. Indeed the maximum-degree nonzero squarefree coefficient of the sign-cube indicator has support $`J=J_1\cup J_2`$. The signed number of completions over $`J`$ is constant and nonzero modulo three, and restriction to any column subset $`S`$ gives $`|S\cap J|\le 2\,\mathrm{rank}_Q(S)`$. In particular, physically each $`J_i`$ is a forest having at most one terminal per component. For any subgraph $`P`$ meeting $`T`$ with $`b`$ ordinary vertices,

```math
                    |E(P)\cap J|\le 2b.                         \tag{TI1}
```

The two-forest lemma itself is the prior result. The Alon–Füredi grid bound gives a lower bound on the total number of nonzeros from the degree. Here the restricted-column rank bounds and the actual routes in the complement determine which boundary changes coexist. [Bishnoi, Clark, Potukuchi and Schmitt, *On zeros of a polynomial in a finite grid*](https://arxiv.org/abs/1508.06020). The conclusions below also apply after enlarging $`J`$ within the union of two graphic matroids. Free prescriptions then extend by fixing any signs on the newly removed edges of $`R`$. If $`Q`$ has two edge-disjoint spanning trees, matroid basis extension allows both $`J_i`$ to be spanning trees after repartitioning. This includes four-edge-connected $`Q`$ by the spanning-tree packing theorem.

Let $`L`$ be any loopless multigraph on $`T`$, with isolated vertices allowed. Route each edge of $`L`$ by a nonempty physical path in $`R`$ between its labeled ends. The paths must be edge-disjoint. They may meet at vertices and may pass through terminals. Write $`U`$ for their union of edges. There is a nonnegative integer function $`m`$ on balanced terminal vectors such that

```math
           n_H(z)\ \ge\ \sum_\gamma m(\gamma)n_L(z-\gamma),
           \qquad \sum_\gamma m(\gamma)\ge 2^{|R\setminus U|}.     \tag{TI2}
```

To prove this, orient each route coherently in a reference direction and fix signs on the other free edges. Take **all** completions on $`J`$. For each completion record its boundary minus that of the reference orientation of $`L`$ as $`\gamma`$. Sum these records with multiplicity over all assignments on $`R\setminus U`$. Each such assignment has at least one completion. Now alter the whole orientation of any chosen set of routes, keeping the completion. Divergence stays fixed at every interior point of a route, including intermediate terminals. The resulting boundary is $`\gamma`$ plus the boundary of the chosen orientation of $`L`$. The output recovers every route sign from its first edge, all signs on $`R\setminus U`$, and its completion on $`J`$. This proves the coefficientwise inequality without cancellation.

A routed doubled forest on terminals with $`p`$ edges before doubling therefore gives a translate of an entire $`p`$-dimensional ternary space in $`A`$. On each doubled edge the sum of the two independent signs attains every residue, and distinct forest columns are independent. A routed doubled spanning tree guarantees every balanced boundary, including zero. In particular, for any terminal $`s`$ this follows if

```math
       |\partial_R X|\ge 2|T\cap X|\qquad(s\notin X).
```

Attach two units of supply to each terminal other than $`s`$ and use integral single-sink flow with undirected unit capacities. Removing opposite uses and cycles gives two edge-disjoint routes from each such terminal to $`s`$, all simultaneously. Thus every failure of full support supplies a physical cut violating this inequality for **each** chosen root and **each** free set obtained above.

## What a small support forces in the physical graph

Write $`d_{st}`$ for the unit dipole on distinct terminals $`s,t`$ and $`W=\mathrm{span}_{\mathbb F_3}(A-A)`$. A physical path in $`R`$ from $`s`$ to $`t`$ implies $`d_{st}\in W`$ by (TI2). More generally, take a subgraph $`P`$ meeting $`t`$ terminals. Suppose the components of $`R\cap E(P)`$ on $`V(P)`$ that meet terminals contain $`t_1,\ldots,t_c`$ of them. In a tree in each component take the parity join of all its terminals, omitting one when their number is odd. Pair the incident join edges at every vertex, leaving one unmatched incidence at each odd vertex. This gives $`\sum_i\lfloor t_i/2\rfloor`$ edge-disjoint terminal paths with pairwise distinct ends. Their orientations are independently variable in **one** translate inside $`A`$. Also $`W`$ contains the $`t-c`$ independent dipoles of terminal spanning trees on these classes, using the one-path implication separately. Consequently

```math
        \sum_i\lfloor t_i/2\rfloor\le\log_2|A|,
        \qquad c\ge\max\{t-2\log_2|A|,\ t-\dim W\}.              \tag{TI3}
```

If $`P`$ contains $`p`$ edge-disjoint Steiner trees each spanning its $`t`$ terminals, each tree uses at least $`c-1`$ edges of $`J`$. Contract all free components in $`P`$ to see this, keeping also any components without terminals. By (TI1), $`p(c-1)\le2b`$ where $`b=|V(P)\setminus T|`$. In particular this bounds the packing on any terminal subset with no two joined by a dipole in $`W`$, with $`c-1`$ replaced by the subset size minus one. These give actual multicut restrictions on the union of the two physical forests.

In the [rigid tripod from two adjacent punctures](TWO-PRIVATE-EDGES-FORCE-A-RIGID-TRIPOD.md#four-boundary-directions), the support direction $`(1,1,1)`$ contains no dipole. Each of $`J_1,J_2,R`$ therefore separates **every pair** of the three terminals. In the other piece the only possible free connection is between the two ends of its dipole. Its free graph cannot have two edge-disjoint paths between those ends, since a doubled edge would force at least three responses. Apply these statements within the connected active pieces, omitting an isolated terminal when necessary.

## A simultaneous bound in a quintic minimum

Let $`G`$ be a quintic globally vertex-minimum counterexample among four-edge-connected loopless multigraphs. Apply the preceding results with $`H=G`$ and any $`t\ge 2`$ distinct terminals. Their quotient has fewer vertices, retains four-edge connectivity when it has at least two vertices, and admits a three-flow by minimality. Deleted loops are restored freely. Write $`n=|V(G)|`$ and $`b=n-t`$. The graph $`(V(G),R)`$ has at most

```math
       C=\max\{1,\lfloor(4b+4)/5\rfloor\}
```

components. Indeed if there are $`c\ge2`$, each component has physical cut width at least four. At most four components can have width four. Both sides of a four-cut have at least two vertices since $`G`$ is quintic. Distinct components give distinct unoriented cuts except when $`c=2`$, where the asserted upper bound of four still holds. Now use the [global four-cut bound](AT-MOST-FOUR-ORIGINAL-FOUR-CUTS.md). All crossings belong to $`J`$, so $`5c-4\le 2|J|\le4b`$. Formula (TI3) and its construction supply at least

```math
               \max\{0,\lceil(t-C)/2\rceil\}                     \tag{TI4}
```

terminal pairs with disjoint endpoints and independent dipole choices at once. The choices start from an actual physical assignment whose full boundary can be nonzero. Thus (TI4) controls how many charges can change together even in the graph hypothesized to have no zero response.

There is also a rooted-bond statement at **every individual edge** $`e=uv`$. Take $`H=G-e`$ and identify $`u,v`$. Its only terminal response is zero, since any other response restores $`e`$. By [the private-edge case of VS](INDEPENDENT-VERTEX-SIGNS-IN-EVERY-REALIZED-QUINTIC-TRACE.md#every-edge-of-a-critical-quintic-graph), $`J`$ spans a physically bridgeless graph on $`H`$. Enlarge $`J`$ to two disjoint spanning trees of $`G/e`$ as above. Each lifts to two physical trees, one at each root, whose two connected shores give a rooted bond $`B_i`$ in $`G`$ for $`i=1,2`$. The free components of $`u,v`$ are distinct. Joining components along a spanning tree of their connected quotient and cutting that tree between the two roots gives a third rooted bond $`B_3`$ in $`G`$ avoiding $`R`$. Hence

```math
      B_1\cap B_2\cap B_3=\{e\},\qquad
      (B_1\cap B_2)\setminus\{e\}\subseteq R,
      \qquad |B_i\cap J_{3-i}|\ge2\ (i=1,2).
```

Deleting the entire programmable set still leaves two edge-disjoint physical paths between the puncture ends in the bridgeless reserve. Each of the two separate forests, and the programmable set itself, has its roots disconnected. The shared edges of the first two bonds apart from the puncture lie in a jointly programmable set of exactly $`n/2+3`$ physical edges. Each displayed lower bound follows by cutting the bridgeless $`J`$ across the two components of $`J_i`$. The three bonds and the programming are chosen afresh at each puncture. To force a flow by (TI2) one still needs enough terminal routing in a single free set, or control of the translating boundary.

The [finite verifier](verify_free_terminal_immersions.py) computes physical orientation tensors and checks the positive convolution, rank and terminal-routing conclusions on six small graphs. It checks all 252 maximum-degree free sets of 85 realized sections and all 2,676 routed families within its stated path budget, including five full routed factors. It separately checks (TI4) at every terminal cardinality from two to six on the quintic graph $`K_6`$.
