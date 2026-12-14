# Juhnke’s arbitrary-step lattice-path log-concavity conjecture

**Prior work.** Juhnke's Conjecture 6 was already proved, with a Lean proof, by Principia Math's MathDB problem 405093, pushed to GitHub on 26 October 2026 ([Lean proof](https://github.com/PrincipiaMathOrg/math-solutions/blob/d666d137cffe0919704062a655d41d3bd86bce6f/mathdb/Principia/MathDB/Problem405093.lean) · [written solution](https://github.com/PrincipiaMathOrg/math-solutions/blob/34b8b155d7db464ad7306f70b16d3af9cee34501/site-backup/mathdb-405093/mathdb-405093-solution.tex)). Cite that work for the result. This page records a later derivation first posted on 24 November 2026. It is unranked and is not counted as a new resolution. [Details](PROOF.md)

**Proved and fully formalized in Lean.** The literal path counts are log-concave and unimodal for every dimension `d ≥ 2` and every step count. The result covers Conjecture 6 in the original report; the distinct coherent-path Conjecture 5 is outside this entry.

- [Complete proof](PROOF.md)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #463](https://github.com/1337isnot1337/solved-conjectures/issues/463)
- [Exact counting and diagnostic checker](check.py)

- [Complete Lean theorem](../../lean/Conjectures/JuhnkePathsTheorem.lean)
- [Statement audit, attribution, and verification scope](LEAN-AUDIT.md)
- [Strict build, all-owned audit, and stock-kernel replay receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/juhnke-20261124/receipt.json)
