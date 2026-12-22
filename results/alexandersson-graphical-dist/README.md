# Alexandersson’s graphical dist conjecture

Alexandersson asked whether counting the distinct positive earlier indegrees over acyclic orientations of any ordered graph always gives a real-rooted polynomial. The [written counterexample](proof.md) constructs connected chordal graphs of treewidth two with arbitrarily many distinct nonreal roots. The vertex order is part of the conjecture and of the examples. [Original statement](https://github.com/PerAlexandersson/RealRooted/issues/2641) · [Source audit](sources.md) · [Project issue 823](https://github.com/1337isnot1337/solved-conjectures/issues/823)

**Status.** An independent mathematical review checked the finite witness and the family with arbitrarily many nonreal roots. [Review record](review.md). The separate companion concerning all orientations is open.

The [71-vertex example](proof.md#an-explicit-71-vertex-counterexample) has an exact negative Laguerre difference for its reciprocal polynomial. Run `python3 results/alexandersson-graphical-dist/check.py` to reproduce it and the independent small-graph enumeration. [Subset-inversion verifier](check.py) · [Independent support-union verifier](check_unions.py)

**Lean status:** full. Lean proves both counterexamples with no assumed theorem: connected chordal graphs of width two with at least $`r`$ distinct nonreal zeros for every even $`r\ge2`$, and the 71-vertex graph with its full orientation count. Connectedness and chordality of the 71-vertex graph are not formalized. [Formal scope](FORMALIZATION.md).

## Citation

If you use this disproof, please cite OpenAI Codex and Cinna Davis for the construction and Per Alexandersson for the original question. [Cinna Davis](https://itsdavis.com/) · [Proof record](https://github.com/1337isnot1337/solved-conjectures/blob/c460a5a014b30ffdc9494fceb9ef17dcb58c0c6f/results/alexandersson-graphical-dist/proof.md) · [Original conjecture](https://github.com/PerAlexandersson/RealRooted/issues/2641)
