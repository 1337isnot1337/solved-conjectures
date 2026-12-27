# Adaptive regional transit sweeps for graph powers

Meyniel research checkpoint, 2026-12-27. Ordinary endpoint cops and robber with equal jump budget \(p\) in the base graph. Self-audited, not independently reviewed or formally verified. No claim of priority or resolution of the conjecture. This is an algorithm for a **prescribed** split and a specified confined-guard protocol, not a search for a decomposition or a characterization of unrestricted cop number.

## Exact safety and acquisition tests for the protocol

Use the ambient graph \(H\), active intrinsic region \(U\), path \(P=(v_0,\ldots,v_L)\), and connected child partition of \(U\setminus V(P)\) as in the [static regional note](https://github.com/1337isnot1337/solved-conjectures/blob/0bbbb7209eacd87417c81e6c4936ef5e62fc12cc/research/meyniel-transit-ready-regional-path-sweeps.md). From \(x\in U\), a surviving reply \(y\) is allowed only when it has a path of length at most \(p\) in the same child as \(x\). Write \(A_x\) for those endpoints; it is empty on \(P\). Set \(F_x=B_H(x,p)\setminus A_x\). A reply inside a child but requiring an ambient shortcut is forbidden just as an exit is.

A state \((i,x)\) is *post-cop* when the confined guard is at path position \(i\) and the robber at \(x\), with the robber to move. To release the old guard, take the largest set \(S\) of such states satisfying:
1. \(F_x\subseteq B_H(v_i,p)\).
2. For each \(y\in A_x\setminus B_H(v_i,p)\) there is some \((j,y)\in S\) with \(|i-j|\le p\).

Compute \(S\) by starting with states passing (1) and deleting states failing (2) until stable. Each surviving state is safe: deliver an ambient-power capture whenever possible, otherwise use a witnessing path move. Conversely a violation of (1) supplies an immediately uncaught forbidden reply. Inductively, a state deleted at a later stage supplies an uncapturable allowed reply for which every path update is already losing in finitely many further rounds. Thus the greatest fixed point is exact for indefinite enforcement of the protocol. A state where \(i\) already holds the robber may be treated as an immediate terminal capture; keeping it as a formal state does not create spurious survival because \(v_i=x\) covers the entire legal reply ball. A robber reply onto the guard is similarly covered by the immediate-capture clause.

During acquisition an existing parent guard, or the root rule, limits unpunished replies to \(B_{H[U]}(x,p)\). Let a *pre-cop* state \((i,x)\) be a guard at \(v_i\) and robber at \(x\) with the cops to move. Start \(T\) with pre-cop states where either \(d_H(v_i,x)\le p\) (capture immediately) or some \((j,x)\in S\) has \(|i-j|\le p\) (activate the guard). Repeatedly add \((i,x)\) when there is an on-path move to \(j\), \(|i-j|\le p\), for which \((j,y)\in T\) for **every** \(y\in B_{H[U]}(x,p)\). The stage of insertion bounds the waiting rounds. Outside the stable \(T\), the intrinsic-arena robber always has a reply outside \(T\), so capture or activation is not guaranteed by this protocol. This necessity refers to treating all intrinsic replies as available; the actual old guard may rule out more. Relocate to a common index \(i\) with \((i,x)\in T\) for all \(x\in U\) before starting acquisition. The old guard stays active during relocation and acquisition. The new one can replace it immediately upon reaching \(S\), since the set \(F_x\) explicitly includes ambient exits, including those the old guard would have stopped. Therefore the same \(1+\max\) leaf-cost bound holds for a recursion with certified adaptive splits. A path-only terminal can be assigned cost 1: when \(A_x=\varnothing\) every next reply is captured. Both fixed points on at most \((L+1)|U|\) states are polynomial-time even by full scans, without any interval assumptions.

An intermediate sufficient certificate is useful: a static label map need only satisfy the transition inequality on **allowed** replies after activation. If there is one index within \(p\) of every chosen label (or direct capture is possible from that index), it can activate in one move from that common index. No tracking constraint is then needed on forbidden replies. This distinction is separate from history-dependent safety.

## Nine vertices: full tracking fails even with every list nonempty

For \(p=2\), let the path be \(0,1,2,3,4\), the sole child be \(\{5,6,7,8\}\), and add edges \(07,35,47,56,67,68\). The permitted static readiness lists \(J_0,\ldots,J_8\), written as digit sets, are
\(0,1,2,3,4,234,24,2,01234\).
Because \(0,4\) are ambient square neighbors via 7, their forced labels 0 and 4 violate full tracking. However labels \((0,1,2,3,4,2,2,2,0)\) satisfy readiness and the transition condition on all allowed replies by the two-neighborhood tables. A cop starting at path index 2 activates in one move for every robber position. The child is a tree, whose square dismantles by folds \(5\to6,\ 6\to7,\ 7\to8\). Hence two cops suffice. In the ambient square fold \(6\to7,\ 8\to5,\ 5\to3\); the remaining six vertices form \(K_6\) minus matching \(03,14,27\), which is not dismantlable. Thus the ordinary cop number is two. This example does not require history-dependent labels or direct capture of an allowed reply.

## Twelve vertices and an infinite extension: a readiness list can be empty

Again \(p=2\). Use path \(0,1,2,3,4,5\), child \(\{6,7,8,9,10,11\}\), and added edges
\[
07,\ 19,\ 27,\ 4\,11,\ 67,\ 7\,11,\ 89,\ 9\,10,\ 10\,11.
\]
The readiness list at 11 is empty: both 0 and 5 are forbidden replies; the path positions within two of 0 are \(\{0,1,2\}\) and those within two of 5 are \(\{3,4,5\}\). Thus no readiness map assigning one position to every \(x\) exists, even with full tracking relaxed as in the first example. Direct capture nevertheless prevents needing a ready state there.

For a reproducible check the rows below give an invariant \(S_x\) (digit sets), the allowed reply set \(A_x\), and the child-fold and ambient-fold checks below give the exact cop number. The readiness inclusions and the quantified safe-update rule can be verified by closed two-neighborhood enumeration.

| Robber \(x\) | \(S_x\) | \(A_x\) |
| --- | --- | --- |
| 0 | 02 | empty |
| 1 | 1 | empty |
| 2 | 2 | empty |
| 3 | 3 | empty |
| 4 | 4 | empty |
| 5 | 345 | empty |
| 6 | 02 | 6,7,11 |
| 7 | 2 | 6,7,10,11 |
| 8 | 0123 | 8,9,10 |
| 9 | 02 | 8,9,10,11 |
| 10 | 23 | 7,8,9,10,11 |
| 11 | empty | 6,7,9,10,11 |

Starting at path index 2, the cop can move to a listed position for every \(x\ne11\) (choose an index no further than two); if \(x=11\), capture directly via 7. During maintenance any allowed reply to 11 from a listed state is directly capturable; otherwise rule (2) would fail. The full safety computation returned the displayed 20 states. The acquisition computation found all 72 pre-cop states, 62 at rank zero and 10 after one waiting round. Child-power folds \(6\to7,\ 7\to10,\ 8\to9,\ 9\to10,\ 10\to11\) prove cop-win. Ambient-square folds \(0\to2,\ 4\to11,\ 5\to3,\ 3\to2,\ 6\to2,\ 8\to1\) leave \(K_6\) minus the matching \(1\,11,\ 2\,10,\ 79\); this graph has distinct equal-size closed neighborhoods and no corners. Folds use the induced graphs of the original powers, not recomputed powers. Thus the upper bound of two is sharp.

Attach an arbitrary finite rooted tree by identifying its root with 8, including its new vertices in the child. Old-to-old distances stay unchanged. A new vertex can reach an old vertex within two only at 8 or 9; all those moves stay intrinsic to the child. For a new vertex use safe labels \(\{0,1,2,3\}\). For a transition involving a new vertex, choose label 2 at the destination (2 is also safe at old vertices 8 and 9); each relevant starting safe label is within two. No new forbidden replies arise, because old-to-new jumps originate in 8 or 9 and remain intrinsic. Rule (1) at old 11 still fails for every label. Acquisition from 2 is unchanged on old states and immediate on all new states. Pendant leaves can be peeled from the child square: a base leaf's neighbor dominates it in the square and removal does not change distances between survivors. The same peeling in the ambient square leaves the original nondismantlable square. This gives arbitrarily large connected examples, still exact two cops, not just a search observation on a small graph.

## Attribution and scope

- [González Hermosillo de la Maza and Mohar, Guarding isometric subgraphs and Cops and Robber in planar graphs](https://arxiv.org/abs/2406.01068) characterize one-cop guards of isometric subgraphs via wide shadows. The protocol here additionally enforces specific intrinsic next arenas in an endpoint power game and distinguishes acquiring a guard from maintaining it.
- [Bonato et al., tree decompositions and the cop number](https://arxiv.org/pdf/1308.2839) give classical guard handoffs via retract covers. [Nowakowski and Winkler](https://www.sciencedirect.com/science/article/pii/0012365X83901607) supply the dismantling criterion. Finite safety/attractor iteration is standard, e.g. [RWTH notes, section 1.3](https://logic.rwth-aachen.de/files/LS-WS15/chapter1.pdf#page=13).
- [Erde's weak Meyniel proof, v2](https://arxiv.org/html/2611.36721v2) has a weaker exponent than the universal square-root bound. This checkpoint does not supply a universal path split or bound the leaf costs for arbitrary graphs.
