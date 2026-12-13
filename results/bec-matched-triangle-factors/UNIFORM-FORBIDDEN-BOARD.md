# Asymptotic list packing up to the degree-product gap for uniform boards

**Scope:** A list-packing strengthening of the large-cap asymptotic result. If the forbidden board has a normalized upper cut bound, it can have any fixed maximum degree fraction below the degree-product slack. This does not resolve unrestricted exact BEC or allow an arbitrary board at that density. Direct written self-audit; no independent mathematical review, formal verification or priority claim.

## Statement

Fix constants 0≤s<ε<1. Let H and F have order N and degree caps d_1,d_2 at least a sufficiently large constant depending on ε−s, with d_1d_2≤(1−ε)N. Let B be the bipartite graph of forbidden source-target placements, with maximum degree at most sN. Assume its upper rectangle discrepancy satisfies

~~~math
e_B(S,T)\le s |S||T|+o(N^2)
~~~

uniformly over all subsets S,T of the respective sides. Then for sufficiently large N the graphs pack avoiding B. No target-host cut condition is imposed on H or F. Equivalently one can assume the upper density bound s+o(1) on cuts of every fixed positive size fraction: if one side of a cut has size at most qN then its excess is at most qN², and q can be made arbitrarily small.

This is an extension of the [previous sparse-board proof](ASYMPTOTIC-LIST-PACKING.md) adapting [Kim–Liu, Theorem 1.4 and Section 10](https://arxiv.org/html/2612.10346v1#S10). Here s need not be tiny in their hierarchy of constants; it can be any fixed value strictly below ε. The new ingredients are an ℓ-infinity invariant for surviving forbidden degrees and the normalized upper bound for cuts of B.

## Track the shrinking forbidden rows and columns

Use the previous good-pair induction, including legality of already fixed placements relative to B. Put δ=(ε−s)/4, and choose the original Kim–Liu hierarchy with this δ. Use their deterministic residual fractions μ_j=(1−γ)^j and h≥cN. For each original source row x, keep track of |N_B(x)∩U|, and for each original target column u, keep track of |N_B(u)∩X|. At stage j these counts can be kept within O(j N^(7/8)) of μ_j times their original B degree, uniformly over all 2N labels. The base stage is exact.

At a random fixing step, the balancing matrix on the allowed board has every row and column sum γh, so each current source or target is fixed with marginal γ. Apply [Kim–Liu Lemma 9.5 (S3)](https://arxiv.org/html/2612.10346v1) to the indicators of the **current** B-neighbor sets. The centered fourth moment of each count of newly removed neighbors is O(N²), since the tested vector is an indicator on at most N labels. The probability of error greater than N^(7/8) is O(N^(−3/2)) per set. Hence all 2N extra estimates hold with probability 1−o(1), even when the cut and source-host neighborhoods are irregular. They can be imposed jointly with the paper's original E1–E4 events, which hold simultaneously with probability at least 1/2. Subtracting the newly removed count from the old count multiplies the previous error by 1−γ and adds at most N^(7/8), proving the invariant. The number of rounds is fixed in terms of ε−s. Thus on the residual board every row and column of forbidden placements has degree at most

~~~math
s\mu_j N+o(N)\le s h+s\theta_jN+o(N).
~~~

Here the residual-order error is the paper's original θ_jN bound. The extra tests do not modify the meaning of the graph-conflict matrices.

## Check both eligibility bounds

The pointwise raw exclusion estimate of Kim–Liu Lemma 10.2 is at most (1−ε)h plus the original small degree and size errors. Subtracting the residual forbidden degree now costs at most sh+sθ_jN+o(N), not sN. The slack margin ε−s=4δ leaves the required δh reserve with room to spare.

The ordinary fixed-conflict cut estimate follows from their J2 with lead density coefficient at least ε. Removing B subtracts at most s|S||T|+o(N²), even on residual cuts chosen using earlier random steps, by the assumed uniform rectangle bound on the original board. Therefore the balance lemma still applies with parameter δ and only a constant-factor change in the θ_j N h error. The extra o(N²) term is absorbed into θ_jNh for large N, because the θ_j and c are fixed. Its supporting matrix R is still dominated by the original Q of conflict-free tentative placements; it is simply supported on ordinary candidate entries outside B. This supplies the unchanged fixing law and justifies the extra fourth-moment tests above.

At the last stage the internal residual conflict count is still bounded by 9ch² in the original argument, because J1, J2 and the graph-conflict definitions are untouched. The cut bound with slack ε−s and the tracked pointwise bound meet the same final rotation. Thus a packing avoiding B exists.

## Example and limits

For any fixed 0<s<ε, independently forbid each source-target pair with probability s−N^(−1/4) for large N. The maximum forbidden degree is at most sN with probability tending to one by a binomial tail over the 2N vertices. An absolute deviation O(N^(3/2)) simultaneously over all 4^N rectangles holds with probability tending to one by Hoeffding and a union bound (with a sufficiently large absolute constant). Hence this theorem treats boards with typical degree (s−o(1))N all the way up to, but below, the given product slack ε, without prescribing a tiny degree threshold relative to ε.

The rectangular condition matters for this argument: an arbitrary board with degree sN can delete an entire positive-size rectangle and cannot generally be handled by the same cut estimate. No optimality claim at s=ε is made. The list formulation originates with [Győri–Kostochka–McConvey–Yager](https://arxiv.org/abs/1501.02488); the balancing, fixing and rotation mechanisms here are Kim–Liu’s. This result does not resolve the exact product where ε would be zero with a nonempty forbidden board.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/0569b08d80f6952a9978ad0f25934d8ddf060f2b/research/bec-list-packing-uniform-board-density.md).
