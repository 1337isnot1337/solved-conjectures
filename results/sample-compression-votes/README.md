# How many voters does sample compression need?

**Partial result on [ProofAtlas 218](https://www.proofatlas.ai/open-problems/#problem-sample-compression-conjecture-linear-size-in-vc-dimension).** The linear sample compression conjecture remains open. Written proof with an author audit and an internal review by a second AI worker.

**General compression bounds.** [Yichen Huang, Theorem 1](https://github.com/yichenhuang/VC/blob/dee97d4f8f4363cb012c4ffe2e81189239e31a86/paper-v0.1.pdf), gives a scheme using $`O(d^2)`$ unlabeled sample inputs without side information. The [13 December manuscript](https://github.com/yichenhuang/VC/commit/dee97d4f8f4363cb012c4ffe2e81189239e31a86) precedes this voting result. [Wentao Huang and Guantong Lu](https://zenodo.org/records/25174014/files/Quadratic-Sample-Compression.pdf#page=1) and [Qiaoshu Li](https://doi.org/10.5281/zenodo.25236907) reported schemes of quadratic total size with labels on 14 and 15 December. [Li’s revision](https://zenodo.org/records/25522733/files/Quadratic-sample-compression-v1.0.1.pdf#page=1) credits Yichen Huang.

The number of voters in the construction here can exceed the number of inputs needed to specify them. These results concern different quantities. A lower bound on voters alone cannot rule out linear compression.

**Stable compression.** [Hanneke and Shaeiri](https://arxiv.org/pdf/2612.23478v1#page=1) construct classes of VC dimension $d$ requiring $`\Omega(d^2)`$ retained examples under stability. Those same classes have ordinary compression schemes of size $`O(d)`$. The stability restriction is essential to that counterexample.

**Lean status:** partial. [`SampleCompressionVotes.lean`](../../lean/Conjectures/SampleCompressionVotes.lean) proves the intersection inequality, the sharp fractional Helly order and both voter lower bounds unconditionally, using only the standard axioms. The voting upper bounds take the published Haussler–Welzl ε-net theorem as an explicit hypothesis. See the [formalization scope](FORMALIZATION.md).

Choose a few sample inputs as probes. For each possible labeling of those inputs, take the first classifier realizing it in a fixed order. How many of these classifiers must vote to recover the whole sample?

For any fixed well-order of a VC class of dimension $d\ge1$, at most $2^{d+1}-1$ voters suffice for a strict majority with a probe budget depending only on $d$. This number is sharp in the worst case, even for weighted votes. For example, the sharp count is seven in dimension two. The proof also determines the best pointwise error for every vote size.

The key intersection result gives the sharp fractional Helly order $2^d$ in terms of primal VC dimension. If a fixed positive fraction of the subfamilies of that size intersect, some point lies in a fixed positive fraction of all the sets.

The number of voters can be much larger than the message specifying them. The upper bound uses many probes, and the class giving the lower bound has a short direct compression scheme.

[Proof](PROOF.md) · [Sources, audit and review](AUDIT.md) · [Research thread](https://github.com/1337isnot1337/solved-conjectures/issues/2456)
