# Robust asymptotic list packing and an exact BEC degree-gap corollary

**Scope:** A list version of the large-cap asymptotic packing theorem, obtained by modifying Kim–Liu's proof, and an exact-product exceptional-prepacking corollary with no upper-cut or local-sparsity hypothesis. Direct written self-audit; no independent mathematical review, formal verification, priority claim, or unrestricted exact BEC resolution.

## List packing theorem

For each fixed ε>0 there are constants D and σ>0 as follows. Let H,F have order N and integer degree **caps** d_1,d_2≥D with d_1d_2≤(1−ε)N. Let B_0 be any bipartite graph of forbidden placements between their vertex sets, with maximum degree at most σN. Then H and F pack by a bijection avoiding B_0.

The list packing formulation is that of [Győri–Kostochka–McConvey–Yager](https://arxiv.org/pdf/1501.02488). The proof here adapts [Kim–Liu, Theorem 1.4 and Section 10](https://arxiv.org/html/2612.10346v1#S10). That theorem has no prescribed forbidden board. We inherit their fixing distribution, matrix balancing, concentration and rotation; the point is to check that an arbitrary sparse static board is compatible with every step of their proof.

## Modify the Kim–Liu good-pair induction

Take δ=ε/4, and choose their constants c,γ,k,θ_0,…,θ_k and degree threshold D with the same hierarchy, in particular c much smaller than δ, the successive θ's sufficiently separated, θ_k much smaller than c and γ, and D sufficiently large. Take σ≤θ_0 and also σ/c sufficiently small relative to δ. Keep all their ordinary graph-conflict, residual-size, degree-deviation and conflict-matrix invariants. Add one invariant: every **fixed** placement avoids B_0. A tentative bijection on the unfixed sides need not avoid B_0. The initial pair with all vertices unfixed satisfies the new invariant vacuously. The degree caps can be used instead of the actual maxima throughout Section 10: the upper degree estimates use these caps, their lower bound enters the error estimates, and Lemma 9.5 explicitly accepts caps.

In a j-good pair write h for the number of residual vertices on each side; h≥cN. Write L for the original fixed-placement candidacy graph and use L*=L minus the restriction of B_0. For each residual bijection also use L*_φ=L_φ minus that restriction. Observe the following quantitative changes to Lemma 10.2:

1. In its pointwise estimate the leading raw term is now at most (1−4δ)h, up to the original errors. Those errors together are at most δh by the chosen hierarchy. Removing B_0 loses at most σN≤(σ/c)h more neighbors. In particular all L*_φ have minimum degree at least δh, hence so does L*.
2. In its cut estimate, K_A is unchanged: the forbidden board is not a new graph conflict and is not included in this matrix. The ordinary fixed-placement argument gives at least 4δ|S||T|−θ_jNh eligible entries in L, because the original mean matrix has entries at most 1−4δ. The extra board deletes at most σN min(|S|,|T|)≤σNh. Therefore L* has at least δ|S||T|−2θ_jNh entries in every cut. In the notation of Lemma 9.3, 2θ_j/c replaces θ_j/c in its error parameter. The separation of constants allows this fixed factor.

Now apply Lemma 9.3 to **L*** with the same δ and spectral accuracy as in Lemma 10.3. Multiplying the resulting regular matrix by e^(−3/(2c)) gives the same γh row and column sums and the same spectral estimate. This R still satisfies R≤Q entrywise for the original conflict-free probability matrix Q, since its support lies in L*⊆L. No algorithm samples a bijection conditioned to avoid the board. The random step of Definition 9.4 still samples the same uniform tentative bijection and then thins using this new R. In particular a newly fixed entry belongs to the support of R, so it avoids B_0. Nonfixed entries may be forbidden without affecting any graph-conflict count.

All estimates E1 through E4 of Section 10.2 and the updates to J1 and J2 now apply unchanged: Lemma 9.5 accepts any dominated R, its statistics only concern the ordinary graph conflicts, the marginal sums are the same, and the expectation of the new fixed-conflict matrix still depends on R via the original equation. Older fixed placements are never changed. This proves the augmented good-pair induction. There is no need to approximate the static forbidden board in operator norm.

After k rounds use L* in the rotation. The pointwise condition above holds for every residual permutation. The ordinary count of residual internal conflicts remains at most 9ch² by the same degree-moment estimate in (36). Subtracting this from the L* cut lower bound gives

~~~math
e_{L^*_\varphi}(S,T)\ge
\delta|S||T|-2\theta_kNh-9ch^2
\ge (\delta/2)|S||T|
~~~

when both cut sides exceed δh/2, by the original hierarchy with the factor two absorbed. The source residual degree criterion of Lemma 9.7 is unchanged. It gives the remaining packing inside L*, while the fixed placements satisfy the new invariant. This proves the list theorem.

## Exact-product corollary: remove the cut hypothesis after a degree-gap prepack

Suppose H and F have order n, caps a≤b satisfying (a+1)(b+1)≤n+1, and a legal prepack on an exceptional set E of order o(n). Assume the target remaining after this prepack has maximum degree at most (1−η)b, for some fixed η>0. Assume the static forbidden board from the prepack has degree at most σ' n on both sides for a sufficiently small fixed σ' depending on η, and a and ⌊(1−η)b⌋ exceed the threshold D above. Then the whole graphs pack preserving the prepack. Indeed the residual order N is asymptotic to n and its cap product is at most (1−η)n≤(1−η/2)N; the residual static board satisfies the list threshold of that slack. Thus the preceding theorem applies. This removes even the macroscopic upper-cut hypothesis of the [fixing-free degree-gap transfer](https://github.com/1337isnot1337/solved-conjectures/blob/d4115c59dc70d43b58aed631820c5b420e402282/research/bec-macroscopic-degree-gap-transfer.md), in the large-cap range.

For instance, if E has small core attachments on the core side and satisfies the [random-order exceptional prepack certificate](https://github.com/1337isnot1337/solved-conjectures/blob/881c10a107cfe1602d2a5d050a05f67bb23b1cfd/research/bec-random-order-exception-certificate.md), that construction supplies the static board. There is no restriction on the residual host pseudorandomness or local neighborhoods in this corollary. At balanced equality let even a=b and n=b²+2b, let E have size 2b, choose an arbitrary even-degree regular graph on E with degree near 3b/4, and give each exceptional vertex its deficit up to b as neighbors in the core, using distinct core endpoints. The core may be **any** graph of maximum degree at most b/4 before these attachments: for instance a union of cliques of order near b/4, rather than a spectral core. The product of the two original caps is exact when the source is b-regular. The random-order prepack works for any capped source; the core has a fixed degree gap and the static board is small in both directions. The list theorem gives the packing even when the core has macroscopic cuts with edge density far above their degree-centered mean.

**Audit and limits.** The proof keeps graph-conflict statistics and outside forbidden entries separate. In particular it does not assume the initial tentative bijection is list-legal, does not change the law of the tentative bijections, and does not insert board entries into K_A. Fixed positive slack in the residual product absorbs the board losses; this does not yield an asymptotic list theorem at zero slack or prove that arbitrary exact BEC pairs have a suitable degree-gap prepack. The list extension is a modification of Kim–Liu's argument, not a separate proof of their probabilistic lemmas. A bounded prior-art search identified the earlier list-packing formulation and other regimes; no priority claim is made.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/37f25f38013697d5941205bae28d75b434d5b067/research/bec-asymptotic-list-packing-robustness.md). See the [scope and verification audit](AUDIT.md#asymptotic-list-packing-and-degree-gap-transfer).
