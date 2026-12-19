# Kelly–Ulam: audit of the 2017 path-count proof claim

**2026-12-18, #1643. Prior-art audit.** [Tadayyonfar and Ashrafi, arXiv:1712.10322v1](https://arxiv.org/pdf/1712.10322v1#page=4), claim an ordinary reconstruction proof from path counts. The full public five-page version was available. Theorem 2.4 contains a valid one-vertex conclusion but also a false two-vertex claim for a prescribed matching of ordinary cards. No counterexample to Kelly–Ulam itself is asserted.

## Source-matched obstruction

The paper fixes labels v_i in G and u_i in H with G−v_i isomorphic to H−u_i for each i. For i≠j its path argument infers equality of the number of paths containing v_j in G−v_i and containing u_j in H−u_i. That does not follow: the unrooted card isomorphism need not carry the first indicated survivor to the second.

Let G and H be the same cycle C_n for any n≥4, with vertices 1,…,n in cyclic order. Use v_i=i and u_i=π(i), where π swaps 1 and 2, fixing all other vertices. Each matched card is a path on n−1 vertices, so every prescribed card match is valid. For i=3,j=1 and one-edge paths, the two indicated survivors in their matched cards have degrees two and one, respectively: removing 3 deletes an edge at 2 but not at 1. Thus the local count equality used at the start of Theorem 2.4 fails. For the asserted two-vertex conclusion take i=1,j=n and again one-edge paths. The pair 1,n is adjacent in the first graph but the assigned pair 2,n is not adjacent in the second. This refutes that conclusion under the paper's fixed labeling. Corollary 2.5 applies exactly that two-vertex claim at length one, so the proof does not establish reconstruction.

## What remains true, and where the distinction occurs

Fix any graph motif F of order s<n and count unlabelled copies, either consistently induced or consistently not induced. Summing its count over the ordinary vertex deck counts each copy n−s times. This is the standard [Kelly counting lemma](https://doi.org/10.2140/pjm.1957.7.961). The deck therefore gives the total count T. In a specified (unrooted) card G−v, the motif count T_v^− is also visible. Their difference T−T_v^− is the number of motif copies containing the omitted vertex v. This proves the one-vertex part of Theorem 2.4 for all lengths asserted there, and for all such motifs. It uses no identification of a *surviving* vertex across cards.

For two given omitted vertices the corresponding inclusion–exclusion formula is

    total containing both v,w
      = T − count(G−v) − count(G−w) + count(G−{v,w}),

with all counts of the same motif. The term on the second deletion requires knowing which two omitted vertices produced the card. The ordinary deck yields the **multiset** of (n−2)-cards by deleting one more vertex everywhere and dividing multiplicities by two; it does not supply that indexing through an arbitrary matching of the (n−1)-cards. The cycle example shows the distinction even when every first card is identical in type. In the example the first-card path-count errors can sum to zero across all i≠j, without vanishing termwise, so the valid one-vertex identity cannot repair the final inference.

## Status and attribution

This is separate from the [2024 vertex-substitution proof claim](VERTEX-SUBSTITUTION-PROOF-CLAIM-AUDIT.md), although the two arguments encounter the same distinction between matched cards and jointly matched survivors. Later primary work, including [Dufresne et al.](https://arxiv.org/abs/2604.16567) and [Zinchenko](https://arxiv.org/abs/2611.13728), does not supply a generally accepted ordinary resolution. No priority claim is made for the gap or the attribution of classical counting. The witness and counts were checked directly; no independent review, formal verification, outreach, or main promotion.
