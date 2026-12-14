# Root pairing for tight-family lifts with many labels

Complete clique-boundary scope only; this refines the local test in #2354. It is not a resolution of Chvátal's toughness conjecture. Written self-audit, no independent review or priority claim. Exact virtual-slot Euler formulations were already used in #2337 and are closely related to the Many Visits TSP formulation of Mannens–Nederlof–Swennenhuis–Szilágyi.

Fix a connected contracted assignment for a tight family $A$. Keep its two available seats at every slot assigned twice to $A$, and one available seat at each cross slot to a component of the exterior. The latter component is represented by a dummy root. Each root has positive even valence; every individual available seat in a given physical slot can be assigned to any eligible label within $A$. A lift must preserve all exterior endpoint assignments.

## Exact pairing equivalence

The fixed assignment lifts to connected support **if and only if** the following problem has a solution. At each root pair its cross-slot occurrences arbitrarily. For every pair of physical slots with eligibility sets $P,Q\subseteq A$, create one virtual slot whose endpoints must be one label in $P$ and one in $Q$ (in either order). A twice-assigned interior slot remains a slot whose two endpoints can be any labels in its eligibility set. Find a connected Euler assignment on $A$ with the original label demands and these rules.

To prove necessity, take a connected even graph realizing the lift, contract each exterior component to its root, and orient an Euler circuit. Pair two consecutive incidences at each root according to every visit of that circuit. Suppressing these visits gives a closed walk on $A$ traversing all its virtual slots, with the original degree requirements and correct eligibility. Conversely each virtual edge expands to the two chosen physical cross incidences on the same connected exterior component. This preserves endpoint eligibility, degrees and connectivity; exterior paths need not be edge-disjoint for the connectivity argument, because the final even multigraph is formed by retaining the actual outside edges once and every actual cross slot once. This statement allows the pairing to depend on the witness; it does not say that an arbitrary pairing preserves existence.

## An explicit symmetric completion certificate

For any chosen pairing, require a nonempty intersection $P\cap Q$ per pair and restrict both virtual endpoints to this intersection. This produces an ordinary balanced complete port system, possibly stronger than necessary for the exact asymmetric problem. Write $w(I)$ for the available-seat capacity visible to a family $I\subset A$, and define
```math
\lambda(I)=
\sum_{\text{paired }(P,Q)}
\left(\frac{\mathbf{1}_{P\cap I\ne\varnothing}+\mathbf{1}_{Q\cap I\ne\varnothing}}{2}
-\mathbf{1}_{P\cap Q\cap I\ne\varnothing}\right).
```
Its neighborhood count is exactly $w(I)/2-\lambda(I)$ (an interior slot contributes one, and a paired exterior slot accounts for the displayed difference). Every term is between zero and one. If all proper nonempty $I$ in the original tight family have surplus at least $t+g$, the available-seat count is at least $2d(I)+2g$ because exactly $2t$ of the original seats at $N(A)$ are unavailable. Hence the virtual reserve is at least $g-\lambda(I)$ for each such family. In particular, even multiplicity of every A-eligibility signature **at each root separately** allows a no-loss pairing with $\lambda=0$. Pairing identical types first and pairing the remaining compatible types loses at most the number of mismatched pairs, with the displayed formula usually giving a smaller loss. Counts pooled across different roots do not give this inference.

Any certified connected solution of the reduced system gives a valid fixed-exterior lift. For example, when the virtual reserve is at least $h\ge1$, there are at most $2h+1$ local labels, and the virtual post-private-loop excess is less than $4h$, the rank-three path/low-excess theorem applies. Exact pair-only connected boundaries and the previous hub certificates can also be used. Thus certain large tight families can already be lifted at a gap below $a-2$, although a general all-lifts bound at half the block size remains open. The linear obstruction remains valid because equal-signature pairing there recovers an auxiliary model with $2g+2$ labels at gap $g$, beyond the current range.
