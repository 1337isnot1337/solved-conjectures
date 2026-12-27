# Choosing a contraction of an odd wheel

We work with loopless multigraphs. Existing loops can be discarded throughout, since they affect neither the cuts nor the divergence conditions.

**Theorem.** Let $G$ be a finite 5-edge-connected multigraph containing a wheel with odd rim length at least three. Delete the edges of this wheel, identify its vertices in two nonempty groups, and add one edge joining the two new vertices. Discard loops. There is a choice of the two groups for which the resulting graph is 5-edge-connected.

Thus in a counterexample to Tutte's conjecture of minimum order among 5-edge-connected graphs, every open neighborhood induces a forest. The statement about the choice of groups is independent of the three-slot approach to <https://github.com/1337isnot1337/solved-conjectures/issues/375>.

## Relation to earlier work

Li, Luo and Wang, *Nowhere-zero 3-flow of graphs with small independence number*, Lemma 2.7, prove the flow lifting implication for every partition of the wheel vertices. Their Proposition 2.9 guarantees 5-edge-connectivity for every contraction of their specified form, grouping two adjacent rim vertices together, under the additional hypothesis of essential 8-edge-connectivity. See <https://www.lijiaao-dm-nk.com/pdf/pub/Jiaao08_Nowhere-zero3flow-ind_DM2018.pdf#page=4>. We allow any partition and show that at least one works with ordinary 5-edge-connectivity. We make no assertion that any pair of consecutive rim vertices works.

## Four groups of terminals

Let $H$ be the graph left after deleting the wheel edges and let $T$ be the set of wheel vertices. For $U\subseteq T$ put

```math
h(U)=\min\{|\delta_H(X)|: X\cap T=U\}.
```

A nonempty set with no terminals has cut size at least five in $H$. There are at least four terminals with singleton value at least two. Indeed a rim vertex loses only three cut edges in any cut separating it from all other terminals. For a triangle rim the center has this property as well.

Choose four such terminals $a,b,c,d$. The two values $h(\{a,b,c\})$ and $h(\{a,b,d\})$ sum to at least $h(\{c\})+h(\{d\})\ge4$. To see this take two minimizing sets and apply the cut inequality for their two differences. Thus some three of the chosen terminals together have value at least two. Put each of these three in its own group and all remaining terminals in the fourth group. Each group has value at least two, the last by symmetry.

We claim that for some division of these groups into two pairs, the union of a pair has value at least four. Suppose instead all three divisions admit cuts of size at most three. Use the three cuts as binary coordinates on the vertices of $H$, choosing sides so that the terminals of the four groups receive the four even-parity words of length three. Vertices with the same word form a cell. Each even cell has cut size at least two. Each nonempty odd cell has cut size at least five.

Sum the three cut sizes. Each edge between cells contributes the Hamming distance of their words. The sum is at most nine. It is at least the sum of the cut sizes of the odd cells, because distinct odd words have distance two. There is at most one nonempty odd cell.

If there is no odd cell, edges between cells each cost two. Thus there are at most four, and every even cell has degree at least two in the multigraph of these edges. There must be exactly four edges forming a four-cycle or two doubled edges. In either case some division into pairs crosses all four edges. Each of the three divisions occurs as a coordinate, a contradiction.

Suppose there is one odd cell. One even cell is far from it, at distance three. The other three are near it, at distance one. The sum of the degrees at the even cells is at least eight. An edge between the odd cell and the far cell would cost two more than its contribution to this degree sum, contradicting the upper bound nine. Thus the far cell needs at least two edges to near cells, at cost at least four. The odd cell needs at least five edges to near cells. This uses the entire budget. All three cuts have size three, and there are no other edges between cells.

Label the near cells by the coordinate where they differ from the odd cell. Write $a_i,b_i$ for the numbers of edges to near cell $i$ from the odd and far cells respectively. We have $\sum_i b_i=2$. Coordinate $i$ has cut size $a_i+2-b_i=3$. The degree of near cell $i$ is therefore $a_i+b_i=1+2b_i\ge2$. All three $b_i$ are positive, impossible. This proves the claim.

Now identify the wheel vertices in the two groups given by this division into pairs. A cut separating the two new vertices costs at least four in $H$ and gains one from the added edge. Every other nontrivial cut still costs at least five since it lifts to a cut of $G$ with all wheel vertices on the same side. This proves the theorem.

## Application to a smallest counterexample

For clarity here is the elementary lifting argument underlying the earlier result. Use orientations with divergence zero modulo three. An orientation of the reduced graph fixes all exterior edges, restoring the discarded loops in arbitrary directions. The wheel vertices acquire required divergences summing to zero modulo three. They cannot all be zero since on either identified group the sum has to account for the added edge.

An odd wheel realizes every nonzero demand vector with total zero modulo three. Direct the rim cyclically as reference and let its edge signs be $x_i\in\{1,-1\}$ in the field of three elements. With spokes referenced from rim to center, the spoke at rim vertex $i$ can meet its demand $b_i$ exactly when $x_i\ne x_{i-1}+b_i$. With $b_i=0$ this requires opposite signs. With $b_i\ne0$ exactly one of four transitions is forbidden. At least one rim demand is nonzero. Every transition relation contains a permutation, and one relation has three entries. Keeping only a permutation at all other positions, the composition still has three entries, so it has a diagonal entry. This gives the required closed sequence. The center equation then follows from the total demand. For an even wheel the zero demand also works, by alternating signs. These are the wheel facts cited in Lemma 2.6 of the same paper.

If a smallest 5-edge-connected counterexample contains an odd wheel, the chosen contraction is smaller and gives a solution lifting to the original graph. For an even wheel simply contract it to a single vertex, using the even-wheel fact to lift. A parallel pair can likewise be contracted since two independently directed edges realize all three residues between the two endpoints. Hence a smallest counterexample is simple and has no cycle among the neighbors of any vertex.

This reduction does not settle the conjecture. In particular the lack of cycles within neighborhoods still allows triangle-free graphs of high connectivity.
