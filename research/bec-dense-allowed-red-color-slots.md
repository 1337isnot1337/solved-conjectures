# Dense allowed-slot graphs in clustered Bollobás–Eldridge–Catlin packing

**Status:** Proved structural partial, direct written audit only. No independent review, Lean certification, or priority claim. This does not resolve unrestricted BEC.

Retain the [red forbidden-slot layout](https://github.com/1337isnot1337/solved-conjectures/blob/663e1f494b43b41490a32731641ce2d0fa5bf7cd/research/bec-forbidden-red-color-slots.md) and all its notation except $F$. In each mobile palette stratum of size $N\ge P$, form the balanced bipartite graph of allowed color-to-column assignments, with forbidden pairs deleted. Suppose each allowed graph has a perfect matching and that, for some fixed $0<\lambda\le1/2$, every allowed pair $uv$ satisfies
```math
\deg(u)+\deg(v)\ge (1+2\lambda)N.
```
Assume $P\ge3/\lambda$ and the blue pieces have minimum size $p\ge6$. All pinned red vertices sharing a column are independent in red, as before. With $T=ad+rb+rd$, the following condition suffices:
```math
\frac{32(K+1)LBT}{\lambda^2P^2p^2}
+\frac{32(\max\{Kf,Hg\}+Hg)Bd}{\lambda Pp^2}
+\frac{32Btd}{p^2}\le\frac12.
```
In particular it suffices that every color and column in its stratum forbids at most $(1/2-\lambda)N$ placements. That min-degree condition implies the degree-sum bound and Hall: a source subset of size at most $N/2$ has at least $N/2$ neighbors, and a larger subset meets the neighborhood of every target vertex. For constant $\lambda,K,H$ and all relevant sizes on the scale of $s$, this still yields exact-threshold packing with arbitrary blue interiors and sufficiently small linear red mobile external degree and blue external degree, using the full degree cap at pinned red vertices. Unlike the singleton approach, the forbidden density is not required to be small.

## Switching conditional on avoiding nonneighbors

Take a uniform allowed perfect matching in every red stratum, and independent uniform perfect matchings of all blue permutation factors. A canonical collision event specifies at most two pairs in each factor. Join events sharing a source or target in a common factor. For an event $E$ and any set of nonneighbors, let $\Omega$ be the assignments avoiding all events in that set. We bound the fraction of $\Omega$ that also realizes $E$ by switching *away* from $E$ within $\Omega$.

Fix an assignment in $\Omega$ realizing $E$. In a red factor, with prescribed pair $u_i v_i$, choose a source $z_i$ whose present image $w_i$ obeys that both $z_iv_i$ and $u_iw_i$ are allowed. In the present matching, at least $\deg(u_i)+\deg(v_i)-N\ge2\lambda N$ sources meet both requirements. If the factor contains $k$ prescribed pairs, exclude all their sources and the sources already chosen for switches; at each step this excludes at most $2k-1\le3$ sources. Thus there are at least $\lambda N$ choices at every step. Make all switches using the original assignment, after selecting disjoint pairs of sources. In a blue factor of size $N\ge p$, all positions are allowed; there are at least $N-3\ge N/2$ choices at each step.

After switching, every new assignment pair uses an endpoint of $E$, so no nonneighbor event can become true. The result is still in $\Omega$. The map from the original realizing assignment together with its ordered choices of switch sources to the resulting assignment is injective: for each prescribed pair its target $v_i$ has new preimage exactly $z_i$, so the result determines all swap partners and reversing the swaps recovers the original assignment. This works independently in each factor, giving the product of the lower bounds on choices. Consequently, for any set of avoided nonneighbors of positive avoidance probability, an event using $j$ red prescriptions and two blue prescriptions has conditional probability at most $4/[(\lambda P)^j p^2]$. This is a conditional upper bound, not a claim that uniform allowed matchings inherit the exact unconditioned canonical probabilities.

## Applying the conditional local lemma

Use only collisions with no pins, or with an external blue edge if there is a pin. Same-column red edges incident to a pin cannot arise: a mobile edge would require a forbidden red assignment, and two pinned endpoints are independent in that column. Thus these events suffice. Let $b_E$ denote the conditional probability bound just proved, and give $E$ weight $x_E=2b_E$. All these weights are less than one under the size assumptions.

The [original endpoint counts](https://github.com/1337isnot1337/solved-conjectures/blob/663e1f494b43b41490a32731641ce2d0fa5bf7cd/research/bec-forbidden-red-color-slots.md#proof) still hold as counts, since restricting to allowed assignments only deletes possibilities. In particular, no-pin counts are at most $KLBT$ per red endpoint and $LBT$ per blue endpoint; mixed counts are at most $`\max\{Kf,Hg\}Bd`$ and $HgBd$, respectively; and two-pin counts are at most $Btd$ per blue endpoint. There are no singleton events in the new model. Multiplying each count by the corresponding $2b_E$ and summing over the at most four red and four blue endpoints of an event gives the three terms of the displayed gate. Hence the total adjacent weight is at most one half. Since the product of one minus adjacent weights is at least one half, the conditional-probability form of the lopsided local lemma gives a packing.

**Scope and sources.** The argument is a direct two-switch count for the product space in this packing construction. Conditional switching for random perfect matchings is an established method; compare [Coulson–Perarnau, Rainbow matchings in Dirac bipartite graphs](https://arxiv.org/abs/1711.02916) and [Lu–Székely](https://people.math.sc.edu/lu/papers/randinj.pdf). No novelty is claimed for switching or for the local lemma. The additional degree-sum or dense-list certificate is not guaranteed by the BEC degree-product hypothesis. The prior-resolution comparison remains [Kim–Liu](https://arxiv.org/abs/2612.10346v1), [Lin–Yang](https://arxiv.org/abs/2612.05794v1), and the [Kun announcement qualification](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7649945044).
