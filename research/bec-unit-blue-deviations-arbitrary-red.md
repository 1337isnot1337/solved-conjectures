# Exact BEC with arbitrary red graph and blue parts of sizes A−1, A, A+1

**Status.** Completed written structural partial theorem, directly self-audited. No independent mathematical review, Lean verification, priority claim, or unrestricted Bollobás–Eldridge–Catlin resolution.

Let A≥3 and B≥5 be integers. Let red R and blue F have order AB−1 and maximum degrees at most B−1 and A−1 respectively. Suppose the blue graph partitions into B mutually anticomplete parts, each of size A−1, A, or A+1. Then the graphs pack. The red graph is arbitrary: no component, locality, frugality, cap-ratio or sparsity assumption is made. Unlike the usual clique-factor deduction from equitable colouring, blue can have overfull parts, and their interiors need not be unions of cliques. The result does require no blue edges between parts.

## Reduce packing to enough colour-board transfers

Equitably colour R into B classes by [Hajnal–Szemerédi](https://doi.org/10.1017/S0963548307008619). There is one class of size A−1 and B−1 full classes of size A. There is an underfull blue part since the order is AB−1. Reserve one such part for the short red class. Among the remaining blue parts the numbers of underfull and overfull parts are equal; write that number as W, so 2W≤B−1.

For two full red classes X,Y, a transfer from X to Y is available if some label x∈X has at most one red neighbor in Y. With e_R(X,Y)<2A, a transfer is available in both directions: otherwise the red edge count would be at least 2A by looking from the chosen side. An available transfer allows the two classes to occupy a blue part of size A−1 and one of size A+1. Remove x from the donor class, and use it as the extra label in the recipient part. The overfull blue part has a nonedge by the blue degree cap; if x has its unique red neighbor y in Y, put x,y at that blue nonedge, then fill the remaining positions with Y. If x has no neighbor in Y, use any position. All other labels in either part are red-independent. Different transfer pairs need not be checked against one another because there are no blue exterior edges.

Thus it is enough to obtain floor((B−1)/2) disjoint pairs of full red classes with at least one usable orientation per pair, allowing a proper size-preserving recolouring if needed. Use any W of these pairs, and map unused full classes to nominal blue parts.

## Dense graph of good colour boards

On the B−1 full classes form a graph G with edge XY if e_R(X,Y)<2A. The red-degree budget per class is at most A(B−1), so a class has at most floor((B−1)/2) bad neighbors among the B−2 other full classes. Hence
```math
\delta(G)\ge B-2-\lfloor(B-1)/2\rfloor .
```
If B is even, on B−1 vertices this is at least (B−2)/2. Add a universal vertex. The resulting even-order graph has minimum degree at least half its order, so has a perfect matching (for example by Dirac's theorem). Remove the pair incident with the added vertex for the desired near-perfect matching.

If B is odd, set B−1=2k. Then G has minimum degree at least k−1. If it has a perfect matching we are done. Otherwise [Tutte's factor theorem](https://doi.org/10.1112/jlms/s1-22.2.107) gives a set S of s vertices such that G−S has at least s+2 odd components (use parity). If s≥k there are too few vertices outside S. For s≤k−1 each component has size at least k−s, by minimum degree. Therefore
```math
(s+2)(k-s)\le2k-s,\quad\text{equivalently}\quad s(k-s-1)\le0 .
```
Only s=0 and s=k−1 survive, and both admit an elementary recolouring repair. We do not assume the colour-board graph after the repair has larger minimum degree.

## Repair the only two Tutte obstructions

**Two odd cliques.** If s=0 there are exactly two components of order k, k is odd, and both are complete by minimum degree. Every board across the two collections is bad. For any full red class X in either collection the k opposite boards already spend at least 2Ak=A(B−1), its entire degree budget. Thus each opposite board has exactly 2A edges, and there are no red edges to any class of its own collection or to the short class. Equality in the total count does not by itself assert two neighbors per vertex in any given opposite class. If some opposite board already has a label with at most one neighbor in the opposite class, use it as the cross transfer and pair all remaining classes within their separate cliques.

Otherwise each full class on either side has every vertex incident to at least two red edges into every opposite class; degree equality now indeed forces exactly two per vertex in every board. Choose classes X and X' in one collection and Y in the other. There are two such same-side classes because k is odd and B≥5 implies k≥3 here. Pick y∈Y. Swap one neighbor of y in X with a nonneighbor of y in X' (possible since A≥3). Properness and sizes are preserved because a whole same-side collection is red-independent. Now y has only one neighbor in the modified X. Pair Y to X with this orientation and pair all remaining classes within their separate collections, where the red boards stay empty. This gives k usable pairs.

**A large independent set.** If s=k−1, G−S consists of k+1 isolated vertices; call their classes I. Each class in I has k bad boards to the other I classes. These spend its full budget, so the boards have exactly 2A edges and there are no red edges from I classes to S classes or the short class. If any pair inside I has a usable transfer, pair it and match the remaining k−1 classes in I to S, using empty cross boards.

Otherwise every vertex of each I class has at least two neighbors in each other I class (or else a transfer would be usable), hence has exactly two by the red degree cap. Since k≥2, pick a class X∈I, a label x∈X, and a label y∈Y for some class Y∈S. Exchange x and y. This remains proper since the original boards between I and S are empty and both source classes were independent. For any other I class Z, the board with modified X loses precisely the two edges from x to Z and gains none from y, so its count is 2A−2. Pair modified X with one such Z. Match S to the remaining I classes; the modified Y now has exactly the two edges from x to each such class, and all other S boards are empty. These are all good (2<2A). Again there are k usable disjoint pairs.

For both cases the short class never moves. The transfer reduction now proves the theorem.

## Scope, audit and sources

The key equality is saturation of a full red class's degree budget by k bad boards. It first gives no edges outside those boards; the precise two-neighbors-per-vertex conclusion is used only after excluding an already usable transfer. This distinction is necessary: equality of a board's total count alone would not imply that all its degrees are two. Every recolouring preserves independent red colour classes and their exact sizes. The final use of a single transferred label is why the statement requires unit blue size discrepancies and no blue exterior edges. It is an infinite structural family with arbitrary red graph, not a bounded-order computational result.

The conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. [Hajnal–Szemerédi](https://doi.org/10.1017/S0963548307008619) supplies the initial equitable colouring; the matching criterion is [Tutte](https://doi.org/10.1112/jlms/s1-22.2.107). [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) proves the asymptotic bound and exact large-order bounded-smaller-cap regime, not an unrestricted exact proof here. The [perturbed-parts balanced-donor proof](https://github.com/1337isnot1337/solved-conjectures/blob/47fbb7d2bf5b27c976cd26384c22830761f8b514/research/bec-perturbed-blue-balanced-donors.md) permits larger bounded blue deviations and bounded exterior degree at the cost of red component hypotheses; the present matching argument removes all those red hypotheses in this zero-blue-boundary unit-deviation regime. Priority is not asserted.
