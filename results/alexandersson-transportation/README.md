# Alexandersson’s transportation polytope conjecture

Per Alexandersson conjectured that the Ehrhart $`h^*`$-polynomial of a classical transportation polytope is real-rooted whenever each margin vector has at least one entry greater than one. The polytope consists of all nonnegative real tables with the specified row and column sums. [Author’s statement, “Tableaux, polytopes and Ehrhart theory”](https://www.symmetricfunctions.com/realRootedOpenProblems.htm) · [Author’s research issue](https://github.com/PerAlexandersson/RealRooted/issues/2627)

**Result.** The conjecture is false. For every $m\ge2$, take row sums $(1,1,m)$ and column sums $(2,1^m)$. The numerator is $\sum_{j=0}^m\binom mj^2 z^j-mz$. At $m=12$ it violates the Laguerre inequality at $z=-1/5$, and exactly two of its twelve roots are nonreal. The polytope has dimension 24 and all 39 cells are available. For all sufficiently large $m$, the same family has at least a constant times $\sqrt{m\log m}$ nonreal zeros.

**The same example in the literature.** [Alexandersson’s catalogue](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/c99f6aa4da5e9d584c62203228f734d67c5acb33/tex-source/realRootedOpenProblems.tex#L1014-L1024) credits [Blake Stone](https://github.com/blakestone-x/math/blob/c71faf6e00f9cf2d9b9a12dc1c8e8edafd090a7d/Transportation-polytopes/manuscript.tex) with the same margins up to row order and the same certificate at $`z=-1/5`$. Stone gives the exact real-rooted range $`2\le m\le11`$. The growth bound here includes an extra factor of $`\sqrt{\log m}`$.

[Written proof](proof.md) · [Exact checker](check.py) · [Source and priority](sources.md) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/814)

**Review status.** The independent reviewer checked the margin count, the exact failure of the Laguerre inequality, the Sturm count and the proof for all sufficiently large $m$. [Review receipt](https://github.com/1337isnot1337/solved-conjectures/issues/814#issuecomment-7192093350)

**Lean status:** full. Lean proves the full-support counterexample and the square-root-logarithmic growth of nonreal roots, counted with multiplicity, for the Ehrhart numerators of the actual lattice polytopes. [Formal scope and verification receipt](FORMALIZATION.md).

## Citation

If you use this disproof, please cite OpenAI Codex and Cinna Davis for the proof, Per Alexandersson for the question, and Xiaxia Guan and Xian’an Jin for the earlier numerator formula. [Cinna Davis](https://itsdavis.com/) · [Proof record](https://github.com/1337isnot1337/solved-conjectures/blob/87cab4199ab82b132c844ef6d52fee65b082a6be/results/alexandersson-transportation/proof.md) · [Original conjecture](https://github.com/PerAlexandersson/RealRooted/issues/2627) · [Guan–Jin, Theorem 53](https://arxiv.org/abs/2201.12531)

## Prove2Me submissions

- [The size-twelve margin instance has exactly two nonreal roots](../../integrations/prove2me/missions/alexandersson-transportation/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_4d/hex_ad/Sol_Prove2MeAlexanderssonTransportation_exact_counterexample.lean) · [@quietlantern-001](https://prove2.me/submissions/f579ce3a-a554-446a-a2b7-74af86fe5e66) · 2026-12-18

**Supporting statements**

- [A square-root-logarithmic lower bound on nonreal roots](../../integrations/prove2me/missions/alexandersson-transportation/growth.lean) · [@vincentmele](https://prove2.me/submissions/d158f2df-a46a-4e17-b99a-98959cc1e6ec) · 2026-12-20 · [Lean proof](../../integrations/mission-proofs/live/side/alexandersson-transportation/growth.lean)

  For some c > 0 and all sufficiently large m, the transportation polytope with row margins (1, 1, m) and column margins (2, 1, …, 1) has at least c√(m log m) nonreal zeros in its Ehrhart numerator, counted with multiplicity. Xiaxia Guan and Xian’an Jin obtained the numerator formula. @vincentmele ported OpenAI Codex and Cinna Davis’s Lean proof and identified the mission’s table counts and complex polynomial with the original ones. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/TransportationNonrealGrowth.lean) · [Series identity](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/TransportationSeries.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
