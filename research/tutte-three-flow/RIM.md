# Odd wheels with four-edge-connectivity

Here is a version of the wheel reduction for the original connectivity of Tutte's conjecture, <https://github.com/1337isnot1337/solved-conjectures/issues/375>. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/WHEELS.md> for the case with 5-edge-connectivity and no degree restrictions.

**Proposition.** Let $G$ be 4-edge-connected. Suppose a wheel of odd rim length in $G$ has at least four vertices of degree three in the wheel and degree five in $G$. The operation of deleting the wheel edges, identifying its vertices in two nonempty groups and joining the two new vertices by one edge preserves 4-edge-connectivity for some choice of the groups. Loops are discarded. Every modulo-three orientation of the resulting graph lifts.

In particular every open neighborhood in a smallest counterexample to the original conjecture induces a forest. Here minimality is first by order and then by edge count over all 4-edge-connected loopless multigraphs. Simplicity and 5-regularity follow from <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/HALVES.md>. A cycle in a neighborhood gives a wheel, and in the triangle case the center is also of degree three in the wheel. Even wheels realize all zero-sum demands and hence can be contracted directly.

**Proof.** Let $T$ denote the wheel vertices and $H$ the graph obtained by deleting just the wheel edges. For $U\subset T$ let $h(U)$ be the minimum size of a cut in $H$ with $U$ as the intersection of one shore with $T$.

For any of the four specified vertices $v$ we have $h(\{v\})\ge2$. Indeed, if a shore $S$ witnessing the contrary consists only of $v$, its cut in $H$ has size two. Otherwise $S-\{v\}$ is nonempty and its cut in $G$ has size at most three. At most one edge to the exterior of $S$ remains, and at most two edges go to $v$, since its three wheel edges go outside $S$.

As in the five-edge case, take four such vertices $a,b,c,d$. The sum of $h(\{a,b,c\})$ and $h(\{a,b,d\})$ is at least $h(\{c\})+h(\{d\})\ge4$ by applying the cut inequality for the differences of two minimizing sets. Choose a triple whose value is at least two. Form four groups consisting of each of its vertices singly and all other terminals together. By symmetry every group has value at least two.

Suppose all three divisions of the groups into pairs can be separated by cuts of size at most two in $H$. Choose one such cut per division. Label vertices by their three side bits, choosing the sides so the first group has label $000$. The four groups have the four even labels. Each of their label classes has cut size at least two in $H$. Sum those four cut sizes. An edge between different even classes contributes twice and crosses two of the chosen cuts. An edge from an even to an odd class contributes once and crosses at least one chosen cut. Therefore the sum is at most the total size of the three chosen cuts, giving $8\le6$.

Thus one division costs at least three. Contract the two pairs of groups separately and join them by an edge. Cuts separating these two vertices cost at least four, and all other cuts still come from cuts of $G$ of the same size. This proves the connectivity assertion.

The added edge forces a nonzero sum of internal demands on each group, so the odd wheel can supply the demands. This last lifting argument is from Li, Luo and Wang, Lemma 2.7 of <https://www.lijiaao-dm-nk.com/pdf/pub/Jiaao08_Nowhere-zero3flow-ind_DM2018.pdf#page=4>. The elementary calculation for both wheel parities is also given in the five-edge version above.

This excludes cycles in neighborhoods of a smallest counterexample. It gives no restriction on cycles with no common neighbor.
