# A complete bipartite subgraph in the original four-edge setting

**Proposition.** A 4-edge-connected loopless multigraph $G$ containing a copy of $K_{3,3}$ whose six vertices have degree five in $G$ admits a reduction to a smaller 4-edge-connected loopless multigraph $J$ from which every modulo-three orientation lifts. Extra edges on these six vertices are allowed.

Consequently a smallest counterexample to Tutte's 3-flow conjecture, <https://github.com/1337isnot1337/solved-conjectures/issues/375>, contains no $K_{3,3}$ as a subgraph. Minimality here is first by order and then by edge count among all 4-edge-connected loopless multigraphs. The degree reduction is at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/HALVES.md>.

**Proof.** Delete the nine edges of the chosen copy, leaving $H$ with the two classes $A,B$ of the copy as terminals. Every nonempty set containing no terminal has cut size at least four in $H$. A set containing just one terminal has cut size at least two. This holds for a singleton since that terminal has degree two in $H$. Otherwise a cut of size at most one would, on removing that terminal from its shore, give a nonempty terminal-free set of cut size at most $1+2=3$.

Apply the theorem at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/SIX-TERMINALS.md>.

* If $h(A)\ge3$, identify each class separately and join the two resulting vertices by a new edge. A cut separating them costs at least four by the extra edge. The other cuts have size at least four already.
* Otherwise identify each $a$ with $\pi(a)$, using the bijection from that theorem. No new edges are needed. Any cut splitting the three new vertices isolates just one of them from the other two. It therefore has size at least four by the choice of the pairs. A cut keeping them together already has size at least four.

In each case discard loops, restoring them in arbitrary directions before lifting. Orientations throughout have divergence zero modulo three. They specify demands on the six original terminals to be supplied by the nine deleted edges. These demands have total zero. In the first case their sum on $A$ must replace the contribution of the added edge, so is nonzero. By the sign matrix calculation in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/CUBIC-SIX.md> the nine edges realize every such demand.

In the second case the two demands at each identified pair are opposite. Use a matrix of signs in $\mathbb F_3$ on the nine edges referenced from $A$ to $B$, with paired indices in the same order. The required row and column sums are identical lists. If their total sum is nonzero use the preceding nonzero-sum calculation. A remaining list is constant or a permutation of $(0,1,-1)$. Constant lists follow by taking a circulant sign matrix whose first row has the required sum. For the permutation case permute rows and columns together in
$$
\begin{pmatrix}
1&1&1\\
1&1&-1\\
1&-1&-1
\end{pmatrix}.
$$
This proves the orientation lift.

This reduction uses the original 4-edge-connectivity and the degree hypothesis on just six vertices. In the second construction the new vertices may have degree four, so this does not by itself give the 5-edge-connected reduction from the earlier note.
