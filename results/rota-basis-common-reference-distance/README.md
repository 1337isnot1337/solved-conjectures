# Rota’s basis conjecture: common-reference exchange distance

**Status:** Partial result on an open problem.

**Rank five.** [Ali Uyar’s 12 December paper, version 2](https://zenodo.org/records/25128724/files/rota-basis-conjecture-rank-5.pdf#page=1) reports a Lean proof for five bases of an arbitrary rank-five matroid. The criterion here varies the rank and places extra restrictions on the inputs.

**Lean status:** none. Direct written audit only; no independent review or priority claim.

For any rank-n matroid, n input bases at total exchange distance at most n from a common reference basis have a full transversal decomposition. The sole relevant Latin-square obstruction is repaired by contracting to rank two and swapping two entries in one row. A separate local-lemma theorem allows superlinear total defects when fundamental-circuit dependencies are sparse. A separate online theorem lets the last basis be chosen from any rank-preserving extension after the earlier rows are arranged, under sparse dependency and shift hypotheses. The unrestricted conjecture remains open.

[Exchange-distance proof](PROOF.md) · [Sparse-dependency theorem](SPARSE-DEPENDENCIES.md) · [Universal last-row theorem](ONLINE-LAST-ROW.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/298)
