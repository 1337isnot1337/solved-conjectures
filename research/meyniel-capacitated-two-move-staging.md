# Meyniel's conjecture: capacitated two-move staging in guarded territories

**Status: a finite pursuit certificate, not a resolution of Meyniel's conjecture.** Direct written audit; no independent mathematical review, formal verification or claim of priority. The single-stage-point argument is an adaptation of the classical Lu–Peng and Wagner strategies.

We use the usual visible, alternating game on a finite connected graph $`G`$: all cops place themselves, the robber places himself, and then all cops move or stay on their turn before the robber moves or stays. Meyniel's conjecture is that $`c(G)=O(\sqrt{|V(G)|})`$ for all such graphs. The shorter-time restriction below applies only after a setup and is not part of the conjecture.

Let $`R\subseteq V(G)`$ be a territory to which the robber is already confined by guards: if the robber leaves $`R`$, he is caught on the next cop turn regardless of how the reserve team moves. For $`R=V(G)`$ no guards are needed. Cops in the reserve can walk through the whole ambient graph. Choose stage vertices $`z_1,\ldots,z_m`$ anywhere in $`G`$.

### Integral and fractional bounds

If $`R=\bigsqcup_i R_i`$ and every $`x\in R_i`$ is within two steps in $`G`$ of $`z_i`$, a team of
```math
\sum_i\left\lfloor\sqrt{2|R_i|}\right\rfloor
```
additional cops suffices. Once their initial positions for the territory are reached, capture takes at most two cop turns. In particular when $`G`$ has one vertex within distance two of every vertex, the bound is $`\lfloor\sqrt{2|V(G)|}\rfloor`$. The one-stage condition is on the radius, not on the diameter or bipartiteness.

More generally, assign each $`x\in R`$ fractional weights $`\omega_i(x)\ge0`$ with $`\sum_i\omega_i(x)=1`$, supported only on stage vertices within two steps of $`x`$. Set $`M_i=\sum_{x\in R}\omega_i(x)`$. Then
```math
\sum_i\left\lceil\sqrt{2M_i}\right\rceil
```
additional cops suffice with the same two-turn conclusion after setup. With $`m`$ stages this is at most $`\sqrt{2m|R|}+m`$, but the mass sum is usually the useful quantity. A territory separated by stationary, geodesic or other already-verified guards may use its own stage vertices on either side of the guarded boundary; only the two-step paths of the reserve cops need exist in $`G`$. If several mutually exclusive territories are possible after setup, the same reserve team of the largest required size can be relocated to the actual territory.

## Proof

Compute initial positions off-line. Keep a set $`U`$ of not-yet-dominated territory vertices, starting at $`R`$. Let $`C_U(v)=N_G[v]\cap U`$ be the closed neighbourhood restricted to $`U`$ (including a possible robber stay). A static cop on $`v\in U`$ can remove $`C_U(v)`$ from $`U`$: any robber visiting a removed location is caught on the next cop turn, since some static cop already controls it. Static cops do not have to move unless they can capture.

For the integral partition let $`n_i(U)=|R_i\cap U|`$ and $`k_i=\lfloor\sqrt{2n_i(U)}\rfloor`$. While some $`v\in U`$ has $`|C_U(v)\cap R_i|>k_i`$ for any $`i`$, place a static cop on $`v`$ and remove $`C_U(v)`$. This decreases $`\sum_i k_i`$ by at least one: the witnessing part loses at least $`k_i+1`$ vertices and $`2n_i(U)<(k_i+1)^2`$, so the new square root is strictly below $`k_i`$. All other terms are nonincreasing. If $`U`$ becomes empty, the static cops suffice. Otherwise stop at a set where all the closed-neighbour counts are at most their final $`k_i`$, and put $`k_i`$ mobile cops at stage $`z_i`$. The potential shows the prescribed bound pays for both the static and mobile cops.

If the robber is already controlled by a static cop, capture him immediately. Otherwise his current position $`v`$ lies in $`U`$. Each possible next position in $`C_U(v)\cap R_i`$ gets one distinct cop from $`z_i`$. On the first turn that cop follows the first step of a path of length at most two to the assigned position, or stays if already there. This puts it within distance one of its target. The robber's next move either visits a static-controlled location, leaves the guarded territory, or ends at an assigned position. The appropriate cop therefore captures him on the second cop turn, if he was not captured earlier. The assignments are all made before the robber's move and account for every possible legal destination.

For fractional stage weights let $`m_i(U)=\sum_{x\in U}\omega_i(x)`$ and $`k_i=\lceil\sqrt{2m_i(U)}\rceil`$. The analogous removal step is used whenever $`\sum_{x\in C_U(v)}\omega_i(x)>k_i`$ for some $`i`$. Again the potential drops by at least one: for the witnessing $`i`$, $`2m_i(U)\le k_i^2`$ and the new $`2m_i`$ is strictly less than $`k_i^2-2k_i<(k_i-1)^2`$. At termination for a currently uncontrolled $`v`$, assign the possible positions in $`C_U(v)`$ to stage slots. The weights restricted to this set give a fractional flow of one unit per position to the hubs, with hub $`i`$ receiving at most $`k_i`$. All capacities (one per position, $`k_i`$ per hub) are integral, so an integral assignment exists by max-flow/min-cut and integrality; use distinct cops for those positions. The same two-turn argument works. In either version the static positions and hubs are fixed before this response, and the reserve team may travel to its setup positions while the pre-existing guards hold the territory. Departures from the territory are dealt with by the guards; this result does not prove such guards exist in an arbitrary graph.

## Comparison and limitation

[Frankl's 1987 paper](https://www.sciencedirect.com/science/article/pii/0166218X87900333) records the early cop-number setting. [Lu–Peng](https://doi.org/10.1002/jgt.20642) prove square-root bounds for diameter two and bipartite diameter three. [Wagner, Lemma 2 and Theorem 1](https://arxiv.org/abs/1312.7555v3) give a two-turn response and a greedy $`\sqrt{2n}`$ bound in those classes. The one-stage conclusion above uses precisely their response and degree-removal structure: retaining a fixed common stage needs radius two rather than a distance-two guarantee from every vertex. The multi-stage statement applies this bookkeeping simultaneously with stage-specific capacities; integral flow is used so each individual mobile cop has only one assigned next position. A bounded search did not verify an earlier statement of the exact guarded fractional-stage formulation. No priority claim.

The radius-two assumption is not the same as diameter two or bipartite diameter three. For example, start with any graph on vertices $`x`$ and add a common $`z`$ and disjoint private links $`z-a_x-x`$, retaining all original edges. The new graph has radius at most two. If the original graph has an odd cycle and also two vertices at original distance at least four, the enlarged graph is nonbipartite with diameter four. This is not a transfer of an upper bound back to its original induced subgraph: the extra paths are essential resources for the mobile cops.

One cannot expect an arbitrary graph to have such a square-root two-turn strategy: a stationary robber at a vertex must be within distance two of some initial cop, so on a long path at least $`|V|/5`$ initial cops would be required for a universal two-turn win, although one cop eventually wins. The full conjecture requires more than a uniform rapid-capture certificate. [Erde's recent weak-conjecture preprint](https://arxiv.org/abs/2611.36721v2) reports an $`O(n^{3/4}\log n)`$ bound, not the full square-root one. The present theorem neither verifies nor supersedes the weak general statements; it only covers the stated structure.
