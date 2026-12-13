# Meyniel’s conjecture: moving shadow guards with a shared reserve

**Status: conditional structural partial.** The unrestricted square-root conjecture remains open. Direct written self-audit only; no formalization, independent review, or claim of priority.

## Moving an entire guard formation

Let $`\pi`$ assign every vertex of a finite connected graph $`G`$ a label in a connected graph $`Q`$, such that adjacent ambient vertices have adjacent or equal labels. Each label $`q`$ has a formation $`F_q`$ of $`p`$ ambient cop positions, counted with multiplicity. For each edge of $`Q`$, some bijection of its end formations moves every position by at most one step in $`G`$. Let $`A`$ be a set of marked interface vertices such that each $`a\in A`$ is occupied in $`F_{\pi(a)}`$. For each component $`C`$ of $`G-A`$, assume a valid local reserve of $`k_C`$ cops suffices once the robber stays in $`C`$; one can always use $`k_C=c(C)`$.

The following bound permits a different subformation on each component. For each component $`C`$, put $`X_C=C\cup \partial_G^+ C`$, where the added vertices are outside vertices with a neighbor in $`C`$. For each label of a vertex in $`X_C`$, give a subformation $`S^C_q\subseteq F_q`$ of common size $`s_C`$. Require a one-step bijection only for pairs of distinct labels across an ambient edge with one endpoint in $`C`$ and the other in $`X_C`$. Require in addition that every $`a\in\partial_G^+ C`$ belongs to $`S^C_{\pi(a)}`$. Then
```math
c(G)\le \max\{p\,c(Q),\ \max_C(s_C+k_C)\}.
```
When $`G-A`$ is empty the second maximum is zero. Without the restricted subformations use $`s_C=p`$ and take the full formations.

## Proof and timing

Play a winning quotient strategy with $`c(Q)`$ virtual cops. Represent each by one entire formation. The labelled robber's motion is legal, and each virtual move is realized by one-step matching, so eventually one formation aligns at $`F_{\pi(r)}`$ just after a cop turn, or on initial placement. If $`r`$ is in $`A`$, that formation already captured. Otherwise $`r`$ lies in some visible component $`C`$ of $`G-A`$; keep $`S^C_{\pi(r)}`$ and release all other cops to form the local reserve. The displayed maximum buys the initial formations and then leaves at least $`k_C`$ freed cops.

On the next robber turn, the new vertex either belongs to $`C`$ or to its exterior boundary in $`A`$. Observe that move; on the next cop turn take the matched subformation at the new label. Staying in the same label requires no repositioning. If the new vertex is on the boundary then the matching puts a guard cop exactly on it. Otherwise, the guard formation is once again aligned and repeats the argument. This does not require the boundary to lie in a stationary closed neighborhood. If alignment exists initially and the robber is outside $`A`$, the retained subformation can stay on the first cop turn while reserves start setup. Local setup paths may go through any part of connected $`G`$; after setup a reserve strategy on $`C`$ finishes the game. The moving guards can share vertices with the reserve cops and need not block setup paths.

## Non-retract illustration

Let $`Q`$ be a cycle of length $`m\ge4`$ and let $`G[A]`$ be its connected two-sheeted cycle cover, a cycle of length $`2m`$. The marked formation at each label is the pair of cover vertices over that label. To the two marked vertices over one particular label attach a new vertex $`w`$, adjacent to exactly those two marked vertices and assigned that same label. The folded cycle edges and the new edges satisfy the projection conditions. Take the full two-cop shadow guard and one reserve for $`w`$, giving $`c(G)\le4`$. The marked cycle is not a retract of $`G`$: the two vertices adjacent to $`w`$ have distance $`m`$ inside it but distance two in $`G`$, and a retraction cannot increase distance between fixed vertices. Thus the width-one classical theorem cannot be applied with this marked set as the retract. The purpose of the example is to distinguish the hypotheses, not to assert that four cops are necessary. More generally the marked sets can be arbitrary finite matching lifts, with added vertices obeying only legal label changes and bounded local endgame cost.

## Attribution and limits

The width-one retract case is not new: the Berarducci–Intrigila bound gives $`c(G)\le\max\{c(Q),1+c(G-Q)\}`$ for a retract $`Q`$, where the disconnected term is interpreted as the maximum local cost of a component. See [Turcotte–Yvon, Corollary 2.3](https://arxiv.org/html/2006.02998v2#S2) and [Bonato, Clarke, Finbow, Fitzpatrick and Messinger](https://arxiv.org/abs/1308.2839) for retract guards. Finite graph covers supply the usual matching lift; the [preceding static-formation theorem](meyniel-mobile-quotient-formations.md) was also a matching lift. The refinement is to move as a shadow guard of a possibly non-retract interface and release all but the component-specific subformation. A bounded source search did not settle priority for that exact generalization. Nothing here constructs small formations or cheap endgames on arbitrary graphs.
