# Meyniel's conjecture: a terminal-clique criterion for weighted shadow sweeps

2026-12-27 research checkpoint, self-audited and not independently reviewed. This sharpens an optimization of a specific pursuit certificate. It does not prove Meyniel, and the certificate need not equal the unrestricted cop number. No priority claim.

For the [weighted shadow sweep](https://github.com/1337isnot1337/solved-conjectures/issues/2026#issuecomment-8121213124), the objective on a contact graph \(L\) is
\[
W(L,k)=\min_\sigma\max_v\bigl(k_v+d_\sigma^+(v)\bigr).
\]
Here \(d_\sigma^+(v)\) is the current degree at elimination, with each earlier removed vertex's remaining neighbors joined into a clique. We distinguish this acquisition-weight objective from weighted treewidth using the *sum* of weights of the vertices in a bag.

## Width-constrained sweep budget

Let \(t\ge1\), and let \(L\) be \(t\)-vertex-connected on at least \(t+1\) vertices. Given a budget \(B\), call the expensive set \(S=\{v:k_v+t>B\}\), of size \(m\), and list its costs \(k_{(1)}\ge\cdots\ge k_{(m)}\). Write \(L+K_S\) for the graph obtained by filling all missing edges on \(S\). There exists an elimination order of width at most \(t\) with weighted objective at most \(B\) **if and only if**
\[
m\le t,\qquad
k_{(j)}+j-1\le B\ (1\le j\le m),\qquad
\mathrm{tw}(L+K_S)\le t .
\]

**Necessity.** Elimination preserves \(t\)-connectivity while at least \(t+1\) vertices remain. Indeed, for a set of fewer than \(t\) still-present vertices to be avoided, connect any surviving pair by an original path avoiding that set, and shortcut each eliminated segment by a fill edge. The fill-edge path criterion follows by induction through elimination (concatenate witness paths through the removed vertex). Hence every removal until the final \(t\) vertices has current degree at least \(t\), and the last \(t+1\) vertices form a clique in the fill graph. All vertices of \(S\) must be in the final \(t\) and make a clique there. For the \(j\) highest-cost vertices of \(S\), the earliest among them must pay for the \(j-1\) others still present, giving \(k_{(j)}+j-1\le B\). The final fill supergraph has a width-\(t\) order; it contains \(L+K_S\), and starting with an intermediate supergraph contained in that final fill does not create any new fill edge outside it when using the same order. This gives the treewidth test.

**Sufficiency.** A clique in a graph of treewidth at most \(t\) can be left to the end of a width-\(t\) elimination order. For clarity, root a width-\(t\) tree decomposition at a bag containing the clique (existence follows from the Helly property for the vertex occurrence subtrees). Fill all bags into cliques, eliminate by decreasing depth of the highest bag containing each vertex, and among those introduced at the root eliminate other root vertices before the designated clique. At each step later neighbors in this bag-completion are contained in the vertex's highest bag, so they form a clique and take at most \(t\) slots. Restrict to the original graph, where the fill can only be smaller. Apply this to \(L+K_S\). Every vertex outside \(S\) has enough budget for \(t\) later neighbors. Eliminate the vertices of \(S\) from least expensive to most expensive when only they remain; a vertex with cost \(k_{(j)}\) then has at most \(j-1\) later neighbors, giving the claimed budget. The same order is valid on \(L\).

Whenever all \(B-k_v\le t\), the extra width constraint is automatic for a budget-feasible order, so the test decides the unrestricted *certificate budget* in that regime.

## Exact unrestricted certificate with two consecutive cost levels

Suppose now \(\mathrm{tw}(L)=t\) and \(\kappa(L)\ge t\), and all costs are \(K-1\) or \(K\), with \(K\ge2\). Let \(S\) be the cost-\(K\) vertices. Then
\[
W(L,k)=
\begin{cases}
K+t-1,& |S|\le t\text{ and }\mathrm{tw}(L+K_S)=t,\\
K+t,&\text{otherwise}.
\end{cases}
\]
The first removal uses degree at least \(t\), giving the lower bound \(K+t-1\); an ordinary width-\(t\) order gives the upper bound \(K+t\). At the lower budget all capacities are at most \(t\), and the expensive set is exactly \(S\), so the criterion above decides between the two integers.

The completion condition cannot be replaced by merely counting the expensive vertices, for any \(t\ge2\). Take \(L=K_{t,t+1}\), of connectivity and treewidth \(t\): eliminate the larger shore first to see width at most \(t\), and use minimum degree \(t\) at the first step for the reverse bound. Make two vertices of the larger shore expensive and the rest cheap. The cardinality and sorted-cost tests permit the lower budget, but adding the edge between the two expensive vertices creates a \(K_{t+2}\) minor. Pair the other \(t-1\) vertices of the larger shore with \(t-1\) distinct vertices of the smaller shore into disjoint connected branch sets. Leave the last small-shore vertex and both expensive vertices as singletons. All branch sets touch, including the pair of expensive singleton branches by the new edge. Thus the completion has treewidth at least \(t+1\), forcing \(W=K+t\). By contrast, making two adjacent vertices expensive on the very same contact graph gives \(W=K+t-1\). This is a difference between optimal **certificates**, not a lower bound for the actual host cop number.

## Audit and prior art

For generated graphs of orders three through seven having connectivity at least their exact treewidth \(t\ge2\), direct subset-DP checked the width-constrained criterion against 10,752 budgets, and checked the unrestricted two-cost law on 703 cases. In the DP, a surviving neighbor was found by searching via eliminated vertices in the original graph, rather than using a clique-completion test. All comparisons matched. These finite checks are not a proof beyond the preceding arguments.

The classical background is [Rose–Tarjan–Lueker](https://epubs.siam.org/doi/10.1137/0205021) on elimination and [Vandenberghe–Andersen](https://seas.ucla.edu/~vandenbe/publications/chordalsdp.pdf) on chordal graphs and elimination, including leaving a specified clique to the end. The latter fact is not claimed as new. Targeted prior-art searches did not establish priority for the acquisition-cost specialization or the two-cost law. [Erde v2](https://arxiv.org/html/2611.36721v2) concerns weak Meyniel rather than the full square-root conjecture.
