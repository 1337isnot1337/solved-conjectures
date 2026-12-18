# Buratti–Galici–Montinaro–Nakić–Wassermann’s cyclic additive (511, 7, 1)-design question

A Steiner 2-design is additive when its points lie in an abelian group and every block sums to zero. Buratti, Galici, Montinaro, Nakić and Wassermann asked whether there is a cyclic EA(2⁹)-additive (511, 7, 1)-design, the least unknown case in their family, and could not answer it. This result answers yes with an explicit design. Its 511 points are the nonzero elements of the field with 512 elements. Its 6,205 blocks are translates of twelve zero-sum base blocks and the 73 cosets of the subgroup of order 7. Multiplication by a primitive element permutes the points in one cycle and preserves the blocks. [Proof](PROOF.md) · [Original question](https://arxiv.org/abs/2511.01073)

[NHLOCAL](https://github.com/NHLOCAL) contributed the construction and a Lean 4.19 formalization, developed with OpenAI ChatGPT (GPT-6.2). The repository wrote its own checker and exposition. The review for this publication was done by a repository agent; there has been no independent human review. [Contributor’s submission](https://github.com/1337isnot1337/solved-conjectures/issues/997) · [Sources, priority and provenance](AUDIT.md) · [Checker](check_steiner_511.py)

**Lean status:** full. The cyclic design on 511 points has blocks of size seven, unique pair coverage, translation symmetry and a bijective nonzero binary labeling with zero sum in every block. [Lean source](../../lean/Conjectures/NHLocalSteiner511.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#nhlocalsteiner511)

[`check_steiner_511.py`](check_steiner_511.py) checks every block and every pair in under a second.
