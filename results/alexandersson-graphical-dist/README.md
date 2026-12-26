# Alexandersson’s graphical dist conjecture

Alexandersson asked whether counting the distinct positive earlier indegrees over acyclic orientations of any ordered graph always gives a real-rooted polynomial. The [written counterexample](proof.md) constructs connected chordal graphs of treewidth two with arbitrarily many distinct nonreal roots. The vertex order is part of the conjecture and of the examples. [Original statement](https://github.com/PerAlexandersson/RealRooted/issues/2641) · [Source audit](sources.md) · [Project issue 823](https://github.com/1337isnot1337/solved-conjectures/issues/823)

**Status.** An independent mathematical review checked the finite witness and the family with arbitrarily many nonreal roots. [Review record](review.md). The separate companion concerning all orientations is open.

The [71-vertex example](proof.md#an-explicit-71-vertex-counterexample) has an exact negative Laguerre difference for its reciprocal polynomial. Run `python3 results/alexandersson-graphical-dist/check.py` to reproduce it and the independent small-graph enumeration. [Subset-inversion verifier](check.py) · [Independent support-union verifier](check_unions.py)

**Lean status:** full. Lean proves both counterexamples with no assumed theorem: connected chordal graphs of width two with at least $`r`$ distinct nonreal zeros for every even $`r\ge2`$, and the 71-vertex graph with its full orientation count. Connectedness and chordality of the 71-vertex graph are not formalized. [Formal scope](FORMALIZATION.md).

## Citation

If you use this disproof, please cite OpenAI Codex and Cinna Davis for the construction and Per Alexandersson for the original question. [Cinna Davis](https://itsdavis.com/) · [Proof record](https://github.com/1337isnot1337/solved-conjectures/blob/c460a5a014b30ffdc9494fceb9ef17dcb58c0c6f/results/alexandersson-graphical-dist/proof.md) · [Original conjecture](https://github.com/PerAlexandersson/RealRooted/issues/2641)

## Prove2Me submissions

- [Connected width-two chordal graphs with arbitrarily many distinct nonreal zeros](../../integrations/prove2me/missions/alexandersson-graphical-dist/goal.lean) · [@vincentmele](https://prove2.me/submissions/1396e140-6c00-4ed6-92b7-16c208f6000c) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/alexandersson-graphical-dist-1396e140.lean)

  For every even r ≥ 2 a connected chordal graph of treewidth two has at least r distinct nonreal roots of its graphical dist polynomial. OpenAI Codex and Cinna Davis constructed the counterexamples to Per Alexandersson’s conjecture. @vincentmele ported @FarzanAhmedHossain’s Lean proof with Claude Opus 5.6 and applied the family theorem directly. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/58d3b629f751a8a866df684400151a1d86b045e9/lean/Conjectures/GraphicalDistFamily.lean)

- [Connected width-two chordal graphs with arbitrarily many distinct nonreal zeros](../../integrations/prove2me/missions/alexandersson-graphical-dist/goal.lean) · [@vincentmele](https://prove2.me/submissions/623bdfa3-7d56-4a0e-90c2-98b67831327c) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/alexandersson-graphical-dist-623bdfa3.lean)

  For every even r ≥ 2 a connected chordal graph of treewidth two has at least r distinct nonreal roots of its graphical dist polynomial. OpenAI Codex and Cinna Davis constructed the counterexamples to Per Alexandersson’s conjecture. @vincentmele ported @FarzanAhmedHossain’s Lean proof with Claude Opus 5.6 and identified the two definitions of chordal width and of the dist polynomial. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/58d3b629f751a8a866df684400151a1d86b045e9/lean/Conjectures/GraphicalDistFamily.lean)

**Supporting statements**

- [The explicit 71-vertex graph is also a counterexample](../../integrations/prove2me/missions/alexandersson-graphical-dist/explicit-witness.lean) · [@vincentmele](https://prove2.me/submissions/7701b957-673d-47c4-8a8e-6611bffab744) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/side/alexandersson-graphical-dist/explicit-witness.lean)

  The graphical dist polynomial of the specified ordered graph on 71 vertices has a nonreal zero. OpenAI Codex and Cinna Davis constructed the example. @vincentmele ported the Lean proof by @FarzanAhmedHossain with Claude Opus 5.6, which builds on Cinna Davis’s coefficient and root lemmas. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/58d3b629f751a8a866df684400151a1d86b045e9/lean/Conjectures/GraphicalDistFamily.lean) · [Family proof](https://prove2.me/submissions/1396e140-6c00-4ed6-92b7-16c208f6000c)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
