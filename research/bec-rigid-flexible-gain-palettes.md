# Rigid and flexible quotient gains for BEC palettes

**Status:** Exact-threshold structural partial of Bollobás–Eldridge–Catlin. Direct written self-audit only. No independent review, Lean certification, unrestricted resolution, or priority claim.

Use the [quotient-gain palette model](https://github.com/1337isnot1337/solved-conjectures/blob/31b179c8099161da83fa9c26a083f99a6637c75c/research/bec-heavy-quotient-gain-palettes.md). The type permutations form a group G, H is normal in G, and $`Q=G/H`$. Each oriented heavy interface $`ij`$ now has a nonempty **list** $`S_{ij}\subseteq Q`$ of safe quotient transitions, with $`S_{ji}=S_{ij}^{-1}`$. In the zero-residue version, every lift in G of an element of $`S_{ij}`$ is a safe type transition: none of its matched type rectangles contains a red edge. In the [residue version](https://github.com/1337isnot1337/solved-conjectures/blob/143a7b3cd30a617f2eec173c5e9db1af68a1650b/research/bec-noisy-quotient-gain-palettes.md), it suffices to verify the final compatible-type degree test.

Call selected singleton-list edges rigid, and require balance on their subgraph. Other heavy edges are flexible, even if a singleton restriction is not designated rigid. On each rigid component fix one quotient potential $`h_i\in Q`$. Then:

1. For a flexible edge $`ij`$ inside one rigid component, require $`h_jh_i^{-1}\in S_{ij}`$.
2. For flexible edges between rigid components C,D, orient them all from C to D. Define the combined list

~~~math
T_{CD}=\bigcap_{\substack{i\in C,\ j\in D\\ij\ {\rm flexible}}}h_j^{-1}S_{ij}h_i.
~~~

Only adjacent component pairs need a test. If the rigid components have an ordering in which, for each component D, the sum of $`|Q\setminus T_{CD}|`$ over its earlier neighbors C is strictly less than $`|Q|`$, then the type-label assignment can be completed. With zero residues, if the maximum light external degree is at most $`r/32`$ for equal type size r, the resulting palette is proper and equitable by the earlier theorem. The noisy version uses its compatible-type degree test instead. The same frugal-palette bridge then gives the stated BEC packing condition.

## Contracting the rigid components

Every potential satisfying the rigid edges is of the form $`u_i=h_i z_C`$ for i in a rigid component C, for one common right multiplier $`z_C\in Q`$. Indeed on a rigid edge the local relation for u and the fixed relation for h imply $`h_j^{-1}u_j=h_i^{-1}u_i`$; conversely the same right multiplier cancels on a rigid edge. On a flexible edge from C to D, the required relation is $`h_j z_D z_C^{-1}h_i^{-1}\in S_{ij}`$. This is exactly $`z_D z_C^{-1}\in h_j^{-1}S_{ij}h_i`$. Internal flexible edges have no relative multiplier to choose, giving condition 1. Combining all external constraints on one component pair gives condition 2.

Choose the multipliers in the stated order. For a fixed earlier C, multiplying its combined list by $`z_C`$ on the right forbids exactly $`|Q\setminus T_{CD}|`$ choices of $`z_D`$. The union bound leaves one permissible choice. After choosing all multipliers, lift the potentials to G. Heavy compatibility, light-conflict avoidance, and the equitable size and frugality calculations follow from the cited palette theorems. The cancellation argument is ordinary gain-graph balance; the last step at the quotient is a greedy forbidden-difference coloring.

## Rigid cycles with a flexible triangle at equality

Let $`L=s+2`$ be divisible by four, s sufficiently large, and $`Q=G`$ be cyclic of order four acting regularly on four equal types of size $`r=L/4`$; H is trivial. Arrange the s original pieces into rigid components of size four, except one of size six. This is possible since s is congruent to two modulo four. On each component take a cycle. Prescribe gain one modulo four on each edge of a four-cycle; on the six-cycle use gain one on four edges and zero on the other two, orienting cyclically. These cycles are balanced and have explicit potentials h.

Put red edges on each such rigid interface in the three target-type rectangles forbidden by its prescribed gain, using a bipartite regular graph of degree $`h_R=\lfloor r/8\rfloor`$ in each rectangle. Every other quotient gain is then unsafe because it matches to a rectangle with red edges, and the prescribed one is safe. Every vertex has $`3h_R`$ red neighbors through each of its two rigid interfaces.

On the components choose a connected simple graph of maximum degree three containing a triangle, for example a long cycle with a chord between vertices two apart. Realize an edge between components by one flexible interface, assigning a different original piece to each incident flexible edge at a component. On $`ij`$ from C to D forbid exactly the original transition $`h_jh_i^{-1}`$: put an $`h_F`$-regular bipartite graph in each rectangle matched by that transition, where $`h_F=\lfloor r/2\rfloor`$. Then $`T_{CD}=Q\setminus\{0\}`$ after contraction. Any component order has at most three earlier neighbors, so greediness applies. In contrast, a separately selected permissible relative gain one on each edge around the flexible triangle does not balance: its sum is three modulo four. The theorem selects the gains jointly rather than assuming a balanced selection.

Use the [four light edges and role allocation](https://github.com/1337isnot1337/solved-conjectures/blob/4841a9ebd728d675974d30812718fcb820fbca10/research/bec-simultaneous-frugal-labels.md#a-complete-red-quotient-at-equality) on all remaining piece pairs. The light-degree bound is six. Every vertex has external degree at most $`6h_R+h_F+6<s`$, and meets at most two rigid pieces, one flexible piece, and three light neighbors. Adding connected internal circulants of degree s minus the actual maximum red external degree makes red connected with maximum degree s. The palette is at most seven-frugal when counting its own piece. Use the same clustered blue graph with maximum degree s and external degree $`d=2\lfloor s/200\rfloor`$; then $`4e dt<s`$ and $`(s+1)^2=Ls+1`$.

## Audit and attribution

Checked the right-multiplier convention without assuming Q commutative, intersections of parallel component constraints, the greedy forbidden-count inequality, all block degrees and the exact threshold. [Zaslavsky's gain-graph balance framework](https://www.sciencedirect.com/science/article/pii/0095895689900634) and group-valued forbidden-difference coloring are established ingredients. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) give fixed-slack and bounded-actual-degree results; a manuscript for Kun's announced exact large-order proof remains unverified. The certified type transitions and original red/blue partitions are retained assumptions. No priority claim is made.
