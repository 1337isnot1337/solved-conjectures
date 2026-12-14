# How many voters does sample compression need?

**Partial result on [ProofAtlas 218](https://www.proofatlas.ai/open-problems/#problem-sample-compression-conjecture-linear-size-in-vc-dimension).** The linear sample compression conjecture remains open. Written proof with an author audit. No independent review.

**Lean status:** none.

Choose a few sample inputs as probes. For each possible labeling of those inputs, take the first classifier realizing it in a fixed order. How many of these classifiers must vote to recover the whole sample?

In VC dimension $d\ge1$, exactly $2^{d+1}-1$ voters suffice in the worst case for a strict majority, allowing a probe budget depending only on $d$. For example, the sharp count is seven in dimension two. The proof also determines the best pointwise error for every vote size.

The key intersection result gives the sharp fractional Helly order $2^d$ in terms of primal VC dimension. If a fixed positive fraction of the subfamilies of that size intersect, some point lies in a fixed positive fraction of all the sets.

The number of voters can be much larger than the message specifying them. The upper bound uses many probes, and the class giving the lower bound has a short direct compression scheme.

[Proof](PROOF.md) · [Sources and author audit](AUDIT.md) · [Research thread](https://github.com/1337isnot1337/solved-conjectures/issues/2456)
