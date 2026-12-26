# Erdős–Gyárfás point-degree spectrum conjecture

**Lean status:** full. Lean bounds the degree spectrum in nontrivial finite linear spaces, rules out the proposed square-root deficit and proves the same bound for real planar sets of at least three points. [Theorems and receipt](FORMALIZATION.md).

Every nontrivial finite linear space on $`n\ge3`$ points has at most $(16n-13)/17$ different point degrees. This disproves Erdős and Gyárfás’s proposed $n-O(\sqrt n)$ lower bound. It also proves the positive linear deficit they asked about in the real plane. The proof compares low and high degrees line by line, using only the fact that each pair of points is on a unique line. [Original questions, §3](https://users.renyi.hu/~gyarfas/Cikkek/101_Gyarfas_ErdosProblemsOnIrregularitiesOfLineSizesAndPointDegrees.pdf)

[Proof](PROOF.md) · [Source and proof audit](AUDIT.md) · [Exact enumeration](verify.py) · [Independent review](https://github.com/1337isnot1337/solved-conjectures/issues/788#issuecomment-7188453537) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/788)

If you use this bound, please credit the authors of the work you use and cite both [Cinna Davis’s site](https://itsdavis.com/) and [the specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-gyarfas-point-degree-spectrum/PROOF.md). Cite [Gyárfás’s paper](https://users.renyi.hu/~gyarfas/Cikkek/101_Gyarfas_ErdosProblemsOnIrregularitiesOfLineSizesAndPointDegrees.pdf) for the original questions.

## Prove2Me submissions

- [Explicit point-degree bound in every finite linear space](../../integrations/prove2me/missions/erdos-gyarfas-point-degree-spectrum/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_35/hex_14/Sol_Prove2MePointDegreeSpectrum_uniform_linear_deficit.lean) · [@ichxorya](https://prove2.me/submissions/43141d28-55e4-4b38-a337-a6e1e7ff48bb) · 2026-12-16. @ichxorya formalized the repository’s written degree-comparison argument. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-gyarfas-point-degree-spectrum/PROOF.md)

**Supporting statements**

- [Degree deficit for actual planar configurations](../../integrations/prove2me/missions/erdos-gyarfas-point-degree-spectrum/planar-linear-deficit.lean) · [@ichxorya](https://prove2.me/submissions/e8e8ca8c-2b76-4fb7-8d96-4ad0f7cc58f3) · 2026-12-16 · [Lean proof](../../integrations/mission-proofs/live/side/erdos-gyarfas-point-degree-spectrum/planar-linear-deficit.lean)

  For any n ≥ 3 distinct points in the real plane, the number of distinct point degrees, counting the spanned lines through each point, is at most (16n − 13)/17. @ichxorya extended their Lean proof of Cinna Davis’s finite linear-space bound to real planar sets, handling collinear sets separately. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-gyarfas-point-degree-spectrum/PROOF.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
