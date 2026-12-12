# Fractional tree packing in the two four-terminal cores

Let a smallest cubic five-flow counterexample have order $`n`$. Delete the ends of an edge, leaving an interior $`H`$ on $`N=n-2`$ vertices. Write $`S_1,S_2`$ for any two minimal sets of tested edges in the [four-terminal reduction](TWO-FOUR-TERMINAL-OBSTRUCTIONS-COVER-THE-INTERIOR.md), and $`K_1,K_2`$ for the graphs formed by contracting their respective untested edges. For either core $`K`$, let $`v,m`$ be its numbers of vertices and edges. Then
```math
 3|E(K[W])|\le
 \begin{cases}
   5|W|-7,&W\text{ contains both ends of one of the two closing wires},
   \\5|W|-6,&\text{otherwise}
 \end{cases}
 \qquad(|W|\ge2).                                             \tag{FP1}
```
In particular $`3m\le5v-7`$. At least $`(2v+2)/3`$ vertices of each core are single original vertices. The core with more tested edges has at least $`(9n-2)/20`$ vertices, at least $`(3n+6)/10`$ of them single original vertices.

There is also a restriction on the **two reductions together**. Let $`z=|S_1\cap S_2|`$, and let $`r_i`$ be the cycle rank of the spanning subgraph of $`H`$ with edge set $`U_i=E(H)\setminus S_i`$. Then
```math
                 z+\tfrac52(r_1+r_2)\ge N-1.                         \tag{FP2}
```
For example, if both untested subgraphs are forests, at least $`N-1`$ original edges are tested in both cores. If $`z\le(1-\delta)N-1`$ for a fixed $`\delta>0`$, the untested subgraphs contain $`\Omega_\delta(N/\log N)`$ mutually vertex-disjoint original cycles. For each such cycle, contracting it alone in the interior permits exactly one of the two prescribed tuples. The identity of this tuple depends only on which untested subgraph contains the cycle.

## Edge intervals and a spanning-tree packing

Use any orientation of a connected loopless multigraph and prescribe vertex divergences modulo an integer $`q\ge2`$ with total zero modulo $`q`$. On each edge $`e`$ prescribe a cyclic interval of residues represented by the integers from $`l_e`$ through $`l_e+k_e`$, with $`0\le k_e<q`$. If the graph with $`k_e`$ copies of each edge has $`q`$ edge-disjoint spanning trees, the divergences can be realized with every edge in its interval.

This is the interval formulation of the modular orientation theorem. Each copy can be oriented independently, and the number agreeing with the reference direction can be any value from zero to $`k_e`$. We include the weighted-lattice proof. [Jafari, modular Nash-Williams theorem and Appendix A](https://arxiv.org/abs/2610.07034v4). [Tree marginals and the matrix-tree identity](TENSOR-SECTIONS.md#a-variational-section-with-high-current-paths).

Project the $`q`$ disjoint trees onto the physical edge labels. Their mean indicator $`p`$ satisfies $`qp_e\le k_e`$. Mix it with a proportion $`\varepsilon>0`$ of the uniform spanning-tree distribution of the original graph, obtaining a relative-interior point $`p^\varepsilon`$ of the tree polytope. There are positive weights $`c_e`$ whose weighted spanning trees have these marginals. Indeed, in log weights $`t`$ minimize $`\log\sum_T\exp(\sum_{e\in T}t_e)-p^\varepsilon\cdot t`$ on the span of differences of tree indicators. Relative interior gives coercivity there, and the gradient identity at the minimum gives the marginals.

Write $`B`$ for the incidence matrix with columns $`B_e`$, $`C=\mathop{\mathrm{diag}}(c_e)`$, $`L=BCB^{\mathsf T}`$, and $`L^+`$ for its inverse on the zero-sum space, extended by zero on constants. The weighted matrix-tree identity gives $`c_e B_e^{\mathsf T}L^+B_e=p_e^\varepsilon`$. Lift the prescribed divergences to an integer vector $`\beta`$ of sum zero, put $`h_e=l_e+k_e/2`$, and minimize $`d^{\mathsf T}L^+d`$ over $`d\in\beta-Bh+q\{a\in\mathbb Z^{V}:\sum a=0\}`$. Comparison with $`d\pm qB_e`$ gives
```math
 x=h+CB^{\mathsf T}L^+d,\qquad
 |x_e-h_e|\le q p_e^\varepsilon/2,\qquad Bx\in\beta+q\mathbb Z^V.
```
Along a convergent subsequence as $`\varepsilon\downarrow0`$, the bounded currents have a limit in their prescribed closed intervals and the discrete divergence vector is constant. For this integer divergence the ordinary flow polytope with those integer bounds has an integral point. At an extreme point its fractional edges could not contain a cycle, and a leaf of a nonempty fractional forest violates integrality of the divergence. This proves the interval assertion, including edges with zero capacity.

## Density and the two wire magnitudes

No subgraph of $`K`$ with an edge can realize every balanced divergence by nowhere-zero currents. A witness with its unique zero on that edge could otherwise be repaired inside the subgraph, preserving the current outside. Suppose some vertex set of size $`w\ge2`$ spans $`e`$ edges with $`3e\ge5(w-1)`$, and choose such a set inclusion-minimal. Each proper nonempty part $`P`$ contains at most $`5(|P|-1)`$ tripled edges. Thus every partition into $`j`$ parts is crossed by at least $`5(j-1)`$ copies, yielding five disjoint spanning trees in the tripled graph. The interval assertion with $`q=5`$ and ordinary edge intervals $`[1,4]`$ contradicts the repair obstruction. Integrality gives the second bound in (FP1). [Nash-Williams–Tutte spanning-tree packing](https://doi.org/10.1112/jlms/s1-36.1.445).

If $`W`$ contains the ends of one closing wire $`a`$ and $`3e=5w-6`$, add one copy of $`a`$ to the tripled graph on $`W`$. It now has exactly $`5(w-1)`$ copies, and every nonempty vertex subset $`P`$ still spans at most $`5(|P|-1)`$ copies by the bound just proved. Again five trees exist. Choose a nowhere-zero flow on the full two-wire closure and rescale it so the other wire has magnitude $`\{1,4\}`$. Keep that wire and the rest of the exterior fixed. On $`K[W]+a`$, realize the same divergences with every ordinary edge in $`[1,4]`$ and $`a`$ in $`[2,3]`$. The resulting wire magnitudes differ, contradicting [the forced equal magnitudes of the closure](FOUR-FLOW-AND-DENSITY-OBSTRUCTIONS-ON-THE-TWO-WIRE-CLOSURE.md). This proves (FP1).

Let $`d_2,d_3`$ count the vertices of degrees two and three in the core, and let $`t_3`$ count the marks of degree three. All degree-two vertices are marked. Every unmarked degree-three vertex and each degree-two mark is a singleton original vertex by the [small-fibre count](LINEAR-GENUS-BOUND-FOR-A-LARGE-FOUR-TERMINAL-CORE.md#lifting-the-short-face-boundaries-to-the-original-graph). Since $`2m\ge4v-2d_2-d_3`$ and $`d_2+t_3\le4`$, the number of these singletons is at least
```math
 d_3-t_3+d_2\ge4v-2m-(d_2+t_3)\ge(2v+2)/3 .
```
The larger edge count is at least $`(3n-10)/4`$ by the physical covering theorem. The vertex and singleton lower bounds follow by substitution.

## Shared tested edges or disjoint cycles

The interior has $`M=3N/2-2`$ edges. If $`m_i=|S_i|`$ and $`v_i=|V(K_i)|`$, then $`v_i=N-M+m_i+r_i`$. Applying $`3m_i\le5v_i-7`$ and then using $`m_1+m_2=M+z`$ proves (FP2).

For an explicit packing, put $`R=r_1+r_2>0`$. A subcubic graph of cycle rank at most $`R`$ contains, whenever its rank is positive, a cycle whose deletion costs at most $`2\lceil\log_2(2R+1)\rceil+3`$ in rank. Delete leaves, discard isolated vertices and take a component of the remaining 2-core. A cycle component costs one. Otherwise suppress the degree-two paths. The resulting cubic multigraph has at most $`2R`$ vertices by its degree sum, and contains a cycle with at most $`2\lceil\log_2(2R+1)\rceil+2`$ vertices by the breadth-first binary-tree bound, including loops or digons. Lift this cycle back. Its removal costs at most one plus its number of cubic vertices. First delete its off-cycle incidences, at most one per cubic vertex, then delete the separated cycle. Pruned branches have zero cycle rank. Repeating in the two subgraphs packs at least $`R/(2\lceil\log_2(2R+1)\rceil+3)`$ cycles. The subgraphs are edge-disjoint since $`S_1\cup S_2=E(H)`$. A cycle in one and a cycle in the other cannot share a vertex in a subcubic graph.

Finally, for each original edge $`e\in U_i`$, its physical single-zero witness can be chosen at the other tuple $`b^{(3-i)}`$ by the [two-tuple covering proof](TWO-FOUR-TERMINAL-OBSTRUCTIONS-COVER-THE-INTERIOR.md#why-two-boundary-tests-suffice). At least one tuple has such a witness, while a zero solely on an untested edge cannot satisfy the blocked tuple $`b^{(i)}`$. For a cycle in $`U_i`$ contract its edges and restrict that witness, choosing $`e`$ on the cycle, to obtain the opposite tuple with every surviving edge nonzero. Conversely, any solution of the blocked tuple on this contraction would lift to the interior with all tested edges still nonzero. This proves the asserted exclusivity.

The same proof gives the **exact two-tuple response for every simultaneous contraction**. For any subfamily of the packed cycles, the contracted interior admits $`b^{(i)}`$ if and only if that subfamily contains a cycle of $`U_{3-i}`$. In the forward direction, if all contracted cycles lie in $`U_i`$, a solution lifts while preserving every tested edge of $`S_i`$. In the reverse direction choose the single-zero witness at one edge of a contracted $`U_{3-i}`$ cycle. Its restriction has the required boundary on every contracted piece and is nowhere zero on the surviving edges. This includes the empty subfamily, for which both tuples fail. At least half of any packing of $`k`$ vertex-disjoint cycles has physical length at most $`2N/k`$. Consequently a fixed positive overlap deficit gives $`\Omega_\delta(N/\log N)`$ cycles of one untested subgraph, each of physical length $`O_\delta(\log N)`$, with the same unique tuple on every nonempty simultaneous contraction.

The inequalities leave open whether the number of edges in either core has an absolute upper bound.
