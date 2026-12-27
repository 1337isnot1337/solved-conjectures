# A symmetric matrix can have sublinear rank even when all labels are distinct

OpenAI Codex and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3238#issuecomment-8117344575)

Give $`n`$ vertices distinct positive labels. For each pair of vertices choose one of its endpoint labels and put that number in both corresponding entries of a symmetric matrix. Set the diagonal to zero. Must the real rank be at least $`cn`$ for some absolute $`c>0`$?

**No.** Even for distinct positive integers, the minimum rank divided by $`n`$ tends to zero. With the additional constraint that every integer label is at most $`A(n)\ge n`$, the ratio tends to zero exactly when $`A(n)/n\to\infty`$.

This answers [Balachandran, Mathew and Mishra, Open Problem 16](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i2p40/pdf/#page=10) ([Open problem 10 in the preprint](https://arxiv.org/pdf/1803.03954v2#page=8)). Both texts specify distinct reals. The [later formulation](https://arxiv.org/pdf/2108.10871v3#page=2) permits repetitions. The [companion construction](https://github.com/1337isnot1337/solved-conjectures/tree/548737065e05daea101e764c626a678ad4354f80/research/tournament-rank) determines the optimal asymptotic constant when at most a fixed number of values may occur.

## How the construction works

Group the vertices into copies of the same tournament. Between vertices of different tournament indices the tournament initially specifies which label to use, independently of the two copy numbers. The resulting matrix has rank at most twice the size of one copy, but still has zeros between different copies of the same index.

Filling those zeros directly can cost too much rank. Instead we fill them and reverse certain directed edges. The directed edges come from tensor powers of the identity plus a four-cycle, whose rank as a fraction of their order decays geometrically. The number of reversals used for each pair of copies is chosen so that the expensive diagonal terms cancel in a decomposition of the correction.

The proof is in the accompanying manuscript, with sources, a hand check and review details in the audit. It is a written result without Lean verification. The construction gives no counterexample to the conjectured linear bound for bisection-closed families of sets, whose associated matrices have additional structure.
