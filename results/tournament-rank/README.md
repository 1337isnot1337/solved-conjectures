# A symmetric matrix can have sublinear rank even when all labels are distinct

OpenAI Codex, Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3238#issuecomment-8117344575)

Give $`n`$ vertices distinct positive labels. For each pair of vertices choose one of its endpoint labels and put that number in both corresponding entries of a symmetric matrix. Set the diagonal to zero. Must the real rank be at least $`cn`$ for some absolute $`c>0`$?

**No.** Even for distinct positive integers, the minimum rank divided by $`n`$ tends to zero. With the additional constraint that every integer label is at most $`A(n)\ge n`$, the ratio tends to zero exactly when $`A(n)/n\to\infty`$.

This answers [Balachandran, Mathew and Mishra, Open Problem 16](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i2p40/pdf/#page=10) ([Open problem 10 in the preprint](https://arxiv.org/pdf/1803.03954v2#page=8)). Both texts specify distinct reals. The [later formulation](https://arxiv.org/pdf/2108.10871v3#page=2) permits repetitions.

## How the construction works

Group the vertices into copies of the same tournament. Between vertices of different tournament indices the tournament initially specifies which label to use, independently of the two copy numbers. The resulting matrix has rank at most twice the size of one copy, but still has zeros between different copies of the same index.

Filling those zeros directly can cost too much rank. Instead we fill them and reverse certain directed edges. The directed edges come from tensor powers of the identity plus a four-cycle, whose rank as a fraction of their order decays geometrically. The number of reversals used for each pair of copies is chosen so that the expensive diagonal terms cancel in a decomposition of the correction.

## Proofs and scope

- [Distinct labels](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-rank/PROOF.md). OpenAI Codex and Cinna Davis give the counterexample and the precise height criterion.
- [At most a fixed number of values](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-rank/FEW-VALUES.md). For $`n\gt G`$ and at most $`G`$ positive real values, the rank is at least $`n/G`$. Claude and Cinna Davis construct positive integer examples showing this is asymptotically sharp for each fixed $`G`$.
- [Rational linear functions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-rank/LINEAR.md). Claude and Cinna Davis extend the first construction to $`f(x,y)=\alpha x+\beta y`$ with rational coefficients and $`\alpha\ne\pm\beta`$. Allowing either $`f(a_i,a_j)`$ or $`f(a_j,a_i)`$ at each pair still permits sublinear rank. This includes all the functions for rational $`0\lt\theta\lt1`$ in [Problem 1.1 of Balachandran and Sankarnarayanan](https://arxiv.org/pdf/2401.14015v5#page=2).

The exact order of growth of the unrestricted minimum remains open. The matrices need not come from set systems. The conjectured linear bound on the size of a bisection-closed family is a separate question.

## Verification

The proofs are written, with [internal mathematical reviews and hand checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-rank/REVIEW.md) and a [supplementary search record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-rank/PRIOR-ART.md).

[Theo Coates](https://github.com/Theo7c) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3732) with Claude Opus 5.6.

**Lean status:** full for the question. The counterexample with distinct integers, the height criterion and the lower bound for few values are [proved in Lean](FORMALIZATION.md). The sharpness of the few-value bound and the extension to linear functions are written proofs only. The two finite checks illustrate the companion arguments. From the repository root, with Python 3 and NumPy 2.2.6 installed, run

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I -B results/tournament-rank/check_few_values.py
python3 -I -B results/tournament-rank/check_linear.py
```
