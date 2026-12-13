# Ordinary total colouring through an odd-cycle matching certificate

**Status.** Completed written structural partial result for the Behzad–Vizing Total Colouring Conjecture; directly self-audited. No independent review, Lean certification, priority claim, or unrestricted resolution. This is ordinary total colouring, **not list total colouring**.

Let G be a finite simple graph of maximum degree Δ. Suppose V(G)=X⊔Y, where Y is independent and H=G[X] has maximum degree at most two. Let F be the bipartite subgraph of edges between X and Y and let Y_*={y∈Y:d_F(y)=Δ}. If there is a choice of one edge on every odd cycle of H, with combined endpoint set W, such that
```math
|N_F(S)\setminus W|\ge |S| \quad\text{for every } S\subseteq Y_*,
```
then G admits a total colouring with Δ+2 colours. In particular:
- the result is unconditional if H has only paths, even cycles and isolated vertices;
- arbitrary H of maximum degree two is allowed when Y has no vertex of maximum degree;
- more generally, if there are ℓ odd cycles and every nonempty S⊆Y_* satisfies |N_F(S)|≥|S|+2ℓ, any selection of the cycle edges works.

The reduction preserves exact Δ+2 and works for graphs of unbounded order and degree, including sparse graphs. It does not assume planarity, fixed odd-cycle lengths, or a maximum degree bound.

## Make one colour absent at the chosen endpoints

The Δ=0 case needs only vertex colours, so assume Δ≥1. Every x∈W has degree two in H, so d_F(x)≤Δ−2. Set X_*={x∈X:d_F(x)=Δ}; it is disjoint from W. In F−W the stated Hall condition gives a matching covering Y_*. There is also one covering X_*: for S⊆X_* its Δ|S| crossing incidences all remain in F−W, and each neighbor has degree at most Δ. Thus |N_F(S)|≥|S|.

Combine these two matchings into a single matching M covering both specified sets. To check this step, keep common edges and examine the alternating paths and cycles in their symmetric difference. An even-length path has both endpoints on one side, so choose the matching designated to cover the specified vertices of that side. All internal vertices are covered by either choice. On an odd-length path its first and last edge belong to the same matching, which covers both endpoints. An alternating cycle can use either matching. This yields M in F−W with the required coverage.

Give all edges of M a base colour γ. The remaining bipartite graph has maximum degree at most Δ−1, so use [Kőnig's line-colouring theorem](https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds25/pdf/) with the other Δ−1 base colours. This colours F with Δ base colours and leaves γ missing at all vertices of W. Let M(x) be the set of missing base colours at any x∈X. Then |M(x)|≥d_H(x).

## Colour the paths and cycles and their vertices

Take two additional colours α,β and give all Y vertices α. If x∈X is isolated in H, assign β. For each nontrivial path in H, alternate its edges α,β. If its length is odd, use α on both ends; if the length is even, the two end edges already have different colours. Each interior vertex may choose from M(x), of size at least two. An endpoint adjacent to an α edge can choose from M(x)∪{β}, of size at least two. An endpoint adjacent to a β edge can choose from M(x), of size at least one. Thus at most one endpoint can have a singleton list, and greedily colour from that end (or either end if neither list is a singleton).

On an even cycle alternate edge colours α,β. Every vertex has a list M(x) of size at least two. An even cycle is 2-choosable: shrink to two-element lists, alternate if they all agree, and otherwise start at a list with a colour absent from the preceding list, then greedily colour around the cycle.

On an odd cycle assign its chosen edge xy the base colour γ, which is absent from the crossing edges at both endpoints. The remaining path has even length. Alternate its edges starting at x with α and finishing at y with β. Give x the vertex colour β. At y at least one base colour in M(y) remains after deleting γ; start with one such colour and greedily colour along the path backwards from y toward x, using the at-least-two-element missing-base lists at all internal vertices. The last vertex next to x uses a base colour and so cannot conflict with β. This also prevents a vertex conflict across xy.

All colours assigned to X vertices avoid α, which is the common Y vertex colour. By construction they avoid their incident crossing edges and the newly coloured internal edges. A base-coloured internal edge has no incident crossing edge of its colour; α and β are not used by any crossing edge. Every endpoint, edge-edge and vertex-vertex conflict has now been checked. Thus this is a total colouring with Δ+2 colours.

## A rank criterion that does not prescribe cycle edges

Take the transversal matroid T on X given by matchings into Y_* in F. Its rank is |Y_*| by Hall (all Y_* have degree Δ and all X vertices have crossing degree at most Δ). A subset W of X can be avoided by some matching covering Y_* precisely when W is independent in the dual T*. For any U⊆X,
```math
r_{T^*}(U)=|U|-|Y_*|+\max\{|M'|:M'\text{ matches }X\setminus U\text{ to }Y_*\}.
```
For each odd cycle C of H request (|C|+1)/2 vertices. These disjoint requests have an independent simultaneous solution in T* if for every subcollection J of odd cycles,
```math
r_{T^*}\left(\bigcup_{C\in J}V(C)\right)
\ge \sum_{C\in J} (|C|+1)/2 .
```
This is [Rado's independent-transversal theorem](https://doi.org/10.1093/qmath/os-13.1.83) applied to repeated copies of each cycle vertex set; the inequality on whole cycles implies the inequalities for any partial collection of the copies. The selected set has an edge on every odd cycle because its independence number is (|C|−1)/2. Take the endpoints of one such edge from each cycle. Their union stays independent in T* by heredity, giving the required odd-cycle matching certificate. This rank bound is a sufficient certificate, not a necessary condition for total colourability.

## Attribution and status

The conjecture is due independently to Behzad and Vizing; see the [historical account and original references](https://combinatorialpress.com/jcmcc-articles/volume-086/the-history-of-the-total-chromatic-number-conjecture/). The current ordinary problem is still treated as open in [Zhu–Zhou–Xu, arXiv:2609.19503](https://arxiv.org/abs/2609.19503); the recent [Henderschedt–McDonald–Shan result](https://arxiv.org/abs/2507.05548) concerns large minimum degree. [Murthy, arXiv:2003.09658v3](https://arxiv.org/abs/2003.09658v3) claims a full proof; no verified resolution from that announcement was established in this bounded check. [Noel's counterexample](https://arxiv.org/abs/2609.38417) concerns the distinct list-total conjecture, not this one. The present proof uses Hall/Kőnig and Rado as stated, not a list-total theorem. No priority is asserted for this structural certificate.
