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

**Verification.** Written proof with exact algebraic and small-field cross-checks. No independent referee. The proof of nonexistence does not depend on the script.

**Lean status:** full. [`BinarySidonSpaces.lean`](../../lean/Conjectures/BinarySidonSpaces.lean) proves the nonexistence of binary Sidon spaces of dimension $`k`$ in dimension $`2k`$ for every $`k\ge4`$. [`BinarySidonCyclicCodes.lean`](../../lean/Conjectures/BinarySidonCyclicCodes.lean) proves the cyclic orbit code consequences and the examples in dimensions two and three. Only the standard axioms are used. See the [formalization scope](FORMALIZATION.md).
