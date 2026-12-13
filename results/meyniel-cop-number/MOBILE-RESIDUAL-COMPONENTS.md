# Meyniel’s conjecture: residual components after mobile alignment

**Status: structural partial only.** This does not resolve the unrestricted square-root conjecture. Direct written self-audit; no independent mathematical review, Lean formalization, or priority claim.

## Conditional upper bound

Let $`G`$ be a connected finite graph, with partition into nonempty fibers $`R_q`$ and simple quotient $`Q`$, so cross-fiber edges give quotient edges. Let each quotient vertex $`q`$ have a labelled multiset $`F_q`$ of $`p`$ ambient positions, for a fixed positive integer $`p`$. Along each edge of $`Q`$, suppose the two formations admit a bijection moving every position at most one step in $`G`$. Use $`N_G[X]`$ for the union of the closed neighborhoods of the positions in $`X`$.

For each $`v`$ in $`N_G[R_q]\setminus N_G[F_q]`$, write $`C_q(v,S)`$ for the connected component of $`G-N_G[S]`$ containing $`v`$, where $`S`$ is a submultiset of $`F_q`$. Define
```math
B=\max_{q,v}\min_{S\subseteq F_q}\bigl(\lvert S\rvert+c(C_q(v,S))\bigr),
\qquad c(G)\le \max\{p\,c(Q),B\}.
```
The outer maximum over no admissible pairs is zero. The empty subformation may be omitted from the minimum if a nontrivial certificate is desired. The component need not be contained in a fiber. Even after selecting its subformation, one pays for only the component the robber can actually reach.

## Proof

Start the $`c(Q)`$ virtual cops before the robber chooses a vertex. Each quotient cop is lifted by its $`p`$-cop formation. Quotient stays are lifted by stays, and every quotient edge is lifted by a supplied matching. An ambient robber move projects to a legal quotient move. Use a winning visible-robber strategy on $`Q`$ until a virtual cop aligns with the robber's fiber $`R_q`$, either initially or just after a cop turn. If initially aligned, hold the formation for the first cop turn, unless an immediate capture is possible. An actual cop sharing the robber's vertex wins already.

Hold the aligned team in place through the next robber move. Its destination $`v`$ belongs to $`N_G[R_q]`$, even if it left the fiber. If $`v`$ is in $`N_G[F_q]`$, the team captures on the next cop turn. Otherwise, choose $`S`$ attaining the inner minimum for this observed $`v`$. The cops in $`S`$ stay fixed. Any subsequent robber move into $`N_G[S]`$ gives an immediate or next-turn capture, so a surviving robber is confined to $`C_q(v,S)`$. This also holds during setup. All cops outside $`S`$ are free; at least $`c(C_q(v,S))`$ can be deployed to initial vertices of a winning strategy in that component, using paths in connected $`G`$. The confined robber's later location is a valid start for that strategy. Thus the same budget pays for quotient pursuit and the selected endgame, rather than summing their costs.

## Clique-supported patches without exterior domination

Take a connected base graph $`Q`$ as an induced subgraph. Add disjoint, connected induced patches $`H_i`$ with no edges between patches. Each has a nonempty supporting clique $`T_i`$ of $`Q`$, at least one edge to that clique and no edges to base vertices outside it. Label every vertex of $`H_i`$ by any vertex of $`T_i`$ and each base vertex by itself. These labels define legal quotient projection, and the quotient is exactly $`Q`$: every projected cross-label edge is a base edge, while the base already supplies every edge. Use $`F_q`$ consisting of the single base vertex $`q`$.

On alignment, a surviving robber outside the base is in some patch $`H_i`$ with $`q`$ in $`T_i`$. Its next move stays in that patch or reaches an adjacent-or-equal base vertex of $`q`$, which the aligned cop can take. If still in the patch and outside the guard's closed neighborhood, it lies in the graph induced by what remains of $`H_i`$ after deleting its neighbors of $`q`$. The whole patch is otherwise sealed because every attached base vertex is in the guard's closed neighborhood. In this corollary the reserves can use a winning strategy on **all** of $`H_i`$ rather than needing a bound on the cop number of the restricted induced component: their moves through watched vertices of the patch are legal, while the robber is confined to a subset of the patch. This gives
```math
c(G)\le \max\{c(Q),1+\max_i c(H_i)\}
```
for a nonempty patch collection. There is no cop-number monotonicity assumption about vertex deletion.

For a concrete separation at the same formation width and positions, take a base edge $`ab`$, keep it, and add a four-vertex path $`x_1,x_2,y_2,y_1`$ whose ends attach only to $`a,b`$, respectively. Label the $`x`$ vertices by $`a`$ and the $`y`$ vertices by $`b`$. The old exterior-domination condition fails: for instance $`y_2`$ lies outside the $`a`$ fiber, is adjacent to $`x_2`$ inside it, and is not adjacent to $`a`$. The new result applies, giving two cops for the resulting 6-cycle. The construction allows arbitrary base graphs with patches on their cliques, not just this example.

## Prior art and audit notes

The [previous formation theorem](MOBILE-FORMATIONS.md) supplies the matching lift with exterior domination. [Turcotte and Yvon](https://arxiv.org/abs/2006.02998) already use the standard stationary closed-neighborhood guard and a local game in a connected component, and [Bonato, Clarke, Finbow, Fitzpatrick and Messinger](https://arxiv.org/abs/1308.2839) use guarded retracts in tree decompositions. Neither basic move is claimed new. The refinement here is the selection of a *subformation after the first robber move*, combined with a quotient-pursuit budget and a local component allowed to cross the fiber boundary. The clique-supported patch argument uses a full patch only for the reserve strategy; it is a separate sufficient condition, not a claim about exact cop numbers for clique-sums. A bounded primary-source check did not establish priority for these exact forms. [Erde’s weak-conjecture theorem](https://arxiv.org/abs/2611.36721v2) and [the full open statement](https://openproofnetwork.org/problems/meyniel-conjecture/) address different scopes.

The first robber move cannot be dropped at alignment: the new guard may already be one move away from the robber while an escape remains possible before the next cop turn. The choice above is after that move, uses only currently occupied positions, and needs no future robber move. The proof gives no universal bound on the size of a suitable subformation or on the local cop numbers. General ends of this route remain open.
