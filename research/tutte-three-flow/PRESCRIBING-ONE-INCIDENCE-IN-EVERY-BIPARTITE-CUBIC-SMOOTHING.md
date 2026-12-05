# A connected bipartite cubic smoothing with one prescribed incidence at every site

Let $`Q`$ be a connected finite loopless quintic multigraph. Before choosing a flow, prescribe one incidence $`a_v`$ at each vertex, independently and arbitrarily. Choose one further incidence $`t_v\ne a_v`$ at each site. Split these two incidences onto a new degree-two vertex, leaving the other three at the original vertex. Suppress the degree-two sites; a component made entirely of them counts as a detached circuit.

**The original graph admits a nowhere-zero ternary flow if and only if there is a choice of the additional incidences for which the split graph is connected and the suppressed cubic graph is bipartite.** In particular every native edge is used by the trails of this one spanning cubic graph. Given any original flow and any prescribed incidences, such a choice can be constructed in polynomial time. The prescribed incidence need not be the flow's minority. [Parity detection with a planted minority profile](DETECTING-EVERY-QUINTIC-THREE-FLOW-BY-COLOURING-PARITIES-OF-FIFTEEN-VERTEX-CELLS.md#separating-all-feasible-minority-profiles).

## What the split counts

Represent the binary cographic space by edge vectors modulo cuts. Write $`e_i`$ for the class of the physical edge at an incidence $`i`$. After splitting the selected pairs at $`p`$ sites, denote the rank of their $`p`$ vectors $`e_{a_v}+e_{t_v}`$ by $`r`$. If the split graph has $`c`$ components containing original vertices and $`b`$ components made entirely of degree-two sites, then

```math
                       r=p+1-c-b.
```

The native binary cycle space has dimension $`|E|-|V|+1`$. Its elements are unchanged edge coordinates after the split precisely when the bits at every selected pair agree: this is evenness at the new site, and the original site then remains even as well. The rank of these extra equations is $`r`$ by cycle-cut orthogonality. The split graph has the same edges, $`p`$ extra vertices and $`c+b`$ components, proving the formula. Thus the selected vectors are independent exactly when the split graph stays connected, including every detached circuit in the component count.

For a complete choice, the minority profiles in the box $`\prod_v\{a_v,t_v\}`$ have cardinality zero if the suppressed cubic graph is nonbipartite, and otherwise

```math
                           2^{c+b-1}.
```

On a chosen pair the minority and majority outward values are opposite. A physical flow with its minority in the pair therefore passes through the degree-two vertex. The remaining three currents are all equal at each cubic site. Such a flow on a connected cubic component exists precisely when its sites can alternate signs across every edge, in which case the two global directions are the possibilities. This criterion also excludes a loop at an original site. Each detached circuit separately has two directions. Conversely every such assignment lifts uniquely through every trail. In the original connected graph the minority profile determines the flow up to a single global reversal, giving the displayed count. In particular an odd box count is exactly one and characterizes a connected bipartite smoothing.

## Constructing the smoothing from any given flow

Let $`m_v`$ be the minority in the supplied flow. Fix a sign for the majority at one site. The other majority signs can be assigned consistently exactly when

```math
                       \sum_v e_{m_v}=\mathbf{1}
```

in the cographic space, where the right side is the class of the all-ones edge vector. Indeed the two outward signs on an edge must be opposite. The two minority bits at its ends therefore add, modulo two, to one plus the difference of the majority bits. Connectedness also gives uniqueness up to reversal.

At the sites where $`m_v\ne a_v`$, form the differences $`e_{m_v}+e_{a_v}`$. If some nonempty subcollection sums to zero, change the minority from $`m_v`$ to $`a_v`$ on that subcollection. The same cographic equation certifies the new profile, and the number of disagreements decreases. Repeat until the remaining differences are independent; each dependence is found by binary linear elimination. Reconstruct the resulting physical flow by propagating the majority signs. Split the pairs at the remaining disagreement sites, taking $`t_v=m_v`$. They preserve this flow, and the rank formula gives a connected split graph.

At any still unprocessed vertex $`v`$, the prescribed $`a_v`$ is now the minority. The current split graph carries a nonzero flow, so the edge at $`a_v`$ belongs to a binary cycle. Among the five incidences at $`v`$, some incidence $`t_v`$ is omitted by that cycle: its binary degree there is even and it uses $`a_v`$. The cycle witnesses independence of the new pair equation from the preceding ones. Since the added incidence is a majority, splitting it with the minority also preserves the flow. This argument uses the split graph before suppression, so no special convention for loops of an intermediate suppressed graph is needed. Continuing gives independent pairs at every vertex, a connected split graph, and a bipartite cubic smoothing by the component count. The reverse implication follows by orienting the bipartite cubic graph from one class to the other and lifting along its trails.

There is also a parity proof of existence for every prescribed $`a`$. At one site the four pair indicators for $`\{a,t\}`$, $`t\ne a`$, form a basis of the even-weight binary functions on the five minority choices. They therefore span each avoidance indicator used in the [fifteen-site parity test](DETECTING-EVERY-QUINTIC-THREE-FLOW-BY-COLOURING-PARITIES-OF-FIFTEEN-VERTEX-CELLS.md). A nonzero avoidance parity implies a nonzero box parity for some choices $`t`$, which is exactly the connected bipartite case above.

## An Eulerian choice of prescribed incidences

In the complete graph on $`0,1,2,3,4,5`$, choose the outgoing incidences of the directed Hamiltonian cycle in that order, closing at zero. Choosing the incoming incidences as partners detaches that cycle and leaves two triangles joined by a matching. Even preserving connectivity does not force bipartiteness: partners at the six vertices given by edges $`02,01,02,03,04,15`$ give a connected nonbipartite smoothing. Replacing just the last partner by $`35`$ gives a connected bipartite smoothing for the same prescribed arms. Thus starting with an Eulerian factor does not remove the need to choose the partners. The existence of successful partners on all five-edge-connected quintic graphs remains equivalent to the three-flow problem.

[Exact component, box-count and prescribed-arm checks](verify_prescribed_quintic_smoothing.py).
