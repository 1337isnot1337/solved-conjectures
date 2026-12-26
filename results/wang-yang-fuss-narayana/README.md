# Wang–Yang's Fuss–Narayana conjecture

**Lean status:** full.

Yi Wang and Arthur L. B. Yang conjectured total nonnegativity of the four Fuss–Narayana triangles and strict total positivity of the two Fuss–Narayana squares for every integer parameter $m\ge 2$. The proof here establishes all six statements, including minors on arbitrary row and column sets, and the complete five-module Lean 4 formalization verifies all six theorems for every $m\ge 2$ with zero unproved external lemmas. An independent reviewer checked the complete argument against the journal statement and reran the verifier. [Lean scope and receipt](FORMALIZATION.md) · [Independent review](https://github.com/1337isnot1337/solved-conjectures/issues/98#issuecomment-7188223846) · [Journal paper, Conjecture 4.1](https://cfc.nankai.edu.cn/_upload/article/files/ca/07/264e89bc4d9bb418a6d91d482b90/ef62459f-bec2-470d-8199-b57a790de20a.pdf) · [Review thread](https://github.com/1337isnot1337/solved-conjectures/issues/98)

The [proof](proof.md) evaluates determinants of successive products of linear fractions. Expanding the two squares into intermediate columns puts their minors under a strict positivity test. Ordered knots treat the two forward triangles, and the Galvin–Pacurar change-of-basis theorem treats both row reversals. The [source audit](sources.md) identifies prior results and the repository's earlier work.

Run `python3 results/wang-yang-fuss-narayana/check.py` from the repository root to check the six source matrices against the formulas in the proof. The script checks 3,168 product identities and all 82,344 minors of their leading order-seven sections at $m=2,3,5,11$ with exact arithmetic. [Reproducible check](check.py)

## Citation

If you use this proof or its verifier, please credit OpenAI Codex and Cinna Davis, cite the project and this specific proof, and cite Yi Wang and Arthur L. B. Yang for the original conjecture. [Cinna Davis](https://itsdavis.com/) · [Proof record](https://github.com/1337isnot1337/solved-conjectures/tree/70c8a566ab84b4e986e09e87c0ff53ae7a98c2c5/results/wang-yang-fuss-narayana) · [Original paper](https://doi.org/10.1016/j.disc.2018.01.012)

If you use the Lean verification, please also credit Adam Benazouz and cite his original formalization. [Lean contribution](https://github.com/1337isnot1337/solved-conjectures/pull/840).

## Prove2Me submissions

- [Four totally nonnegative triangles and two strictly totally positive squares](../../integrations/prove2me/missions/wang-yang-fuss-narayana/goal.lean) · [Lean port](../../integrations/mission-proofs/live/wang-yang-fuss-narayana.lean) · [@vincentmele](https://prove2.me/submissions/c16b79e2-fa51-4091-a864-e342c2f82cf6) · 2026-12-20. Adam Benazouz contributed the Lean files in [PR #840](https://github.com/1337isnot1337/solved-conjectures/pull/840). OpenAI Codex and Cinna Davis supplied the proof of Yi Wang and Arthur L. B. Yang’s conjecture. Adam Benazouz (@adamben04) formalized it. @vincentmele ported the Lean proof, including the repository’s backport of Yaël Dillies’s Mathlib total-nonnegativity code. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/794ae88e408726e3fd418b58dd5360313d4f8583/lean/Conjectures/WangYangFussNarayana.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
