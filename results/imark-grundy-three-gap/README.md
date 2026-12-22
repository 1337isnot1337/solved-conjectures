# Friman–Nivasch’s Grundy-value-three gap question for i-Mark

In the game i-Mark with moves “subtract one”, “halve an even pile” and “divide a multiple of three by three”, every position has Sprague–Grundy value 0, 1, 2 or 3. Friman and Nivasch proved that the values 0, 1 and 2 recur with bounded gaps and left open whether the value 3 does. This result answers the question: every interval of 240 consecutive positions after any position contains a position of value 3, and 240 is optimal. The proof combines a direct computation for small positions with thirteen finite certificates that hold uniformly along arithmetic progressions of difference 1296. [Proof](PROOF.md) · [Original question, §4](https://arxiv.org/pdf/2007.00721v3)

[NHLOCAL](https://github.com/NHLOCAL) contributed the theorem, the certificates and a Lean 4.19 formalization, developed with OpenAI ChatGPT (GPT-6.2). The repository wrote its own checker and exposition. The review for this publication was done by a repository agent; there has been no independent human review. [Contributor’s submission](https://github.com/1337isnot1337/solved-conjectures/issues/997) · [Sources, priority and provenance](AUDIT.md) · [Checker](check_imark_gap.py) · [Certificate data](imark_windows.json)

**Lean status:** full. The recurrence defines the Grundy values of the stated game. Every interval of 240 subsequent integers contains a value three, and no smaller uniform bound works. [Lean source](../../lean/Conjectures/NHLocalIMark.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#nhlocalimark)

The repository check is [`check_imark_gap.py`](check_imark_gap.py), which needs `python-sat` and takes about a minute.
