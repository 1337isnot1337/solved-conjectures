# Binary Sidon spaces and cyclic orbit codes

[Proof](PROOF.md) · [Sources and review](REVIEW.md) · [Verification script](check.py) · [Issue 1589](https://github.com/1337isnot1337/solved-conjectures/issues/1589)

There is **no** $`k`$-dimensional binary Sidon space in $`\mathbb F_{2^{2k}}`$ for any $`k\ge4`$. Such a space would be an additive subspace in which the product of two nonzero elements determines the unordered pair of factors. Dimensions two and three admit examples.

This settles the binary half-dimensional question of [Gluesing-Luerssen, Morrison and Troha, p. 12](https://arxiv.org/pdf/1403.1218#page=12), including every dimension beyond their exhaustive computation for $`k=4`$. For cyclic codes of $`k`$-spaces in dimension $`2k`$ the theorem gives two sharp bounds for $`k\ge4`$.

| Requirement | Optimum |
| --- | --- |
| Subspace distance at least $`2k-2`$ | Exactly $`2^k+1`$ codewords, the subfield spread |
| One orbit of size $`2^{2k}-1`$ | Maximum minimum distance $`2k-4`$ |

The proof studies the field elements missing from the ratios of the nonzero vectors. Binary power sums, translation and inversion restrict their root polynomial so strongly that a determinant of order ten bounds the number of possible roots by 45. Even $`k=4`$ would require 46. The argument works in all larger dimensions without enumerating spaces.

This also rules out an unbounded family of binary spaces at the critical dimension as a route to [Erdős 44](https://www.erdosproblems.com/44). That integer extension problem remains open.

For the integer question, Adam Henriksson’s 9 December drafts address [Sidon triples of growing span](https://zenodo.org/records/25023011/files/Erdos-44-Growing-Sidon-Triples.pdf#page=1) and, assuming the generalized Riemann hypothesis for Dedekind zeta functions, [the four-point prefix](https://zenodo.org/records/25022936/files/Erdos-44-Four-Point-Sidon-Prefix.pdf#page=1) $`\{0,1,3,11\}`$. They concern embeddings in Bose–Chowla sets. The nonexistence result here concerns binary vector spaces only.

**Verification.** Written proof with exact algebraic and small-field cross-checks. No independent referee. The proof of nonexistence does not depend on the script.

**Lean status:** full. [`BinarySidonSpaces.lean`](../../lean/Conjectures/BinarySidonSpaces.lean) proves the nonexistence of binary Sidon spaces of dimension $`k`$ in dimension $`2k`$ for every $`k\ge4`$. [`BinarySidonCyclicCodes.lean`](../../lean/Conjectures/BinarySidonCyclicCodes.lean) proves the cyclic orbit code consequences and the examples in dimensions two and three. Only the standard axioms are used. See the [formalization scope](FORMALIZATION.md).

## Prove2Me submissions

- [The unique binary cyclic code at distance 2k−2](../../integrations/prove2me/missions/binary-sidon-spaces/goal.lean) · [@vincentmele](https://prove2.me/submissions/0a2e6d77-1ec7-4b0b-a5fb-5445de431eca) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/binary-sidon-spaces.lean)

  For every k ≥ 4, the only nonempty cyclic code of binary k-spaces in dimension 2k with subspace distance at least 2k − 2 is the subfield spread of size 2ᵏ + 1. @FarzanAhmedHossain formalized the binary Sidon and cyclic code results of OpenAI Codex and Cinna Davis with Claude Opus 5.5 and 5.6. @vincentmele added matrix entry lemmas and translated subspaces and scalar orbits to finite sets. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/925c4a7afb4fe8a18d7a894eddd86b14fc018547/lean/Conjectures/BinarySidonCyclicCodes.lean) · [Sidon spaces](https://github.com/1337isnot1337/solved-conjectures/blob/ea39c22348bf29a4c27251b80673565f82f67d09/lean/Conjectures/BinarySidonSpaces.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
