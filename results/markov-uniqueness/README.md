# Markov uniqueness and large prime-power factors

[Proof](power-bounds.md) · [Sources and checks](power-audit.md) · [Tracking issue #400](https://github.com/1337isnot1337/solved-conjectures/issues/400)

**Lean status:** full. [`MarkovUniquenessPowerBounds.lean`](../../lean/Conjectures/MarkovUniquenessPowerBounds.lean) proves both power bounds and the stated uniqueness consequences, with the written constants and only the standard axioms. See the [formalization scope](FORMALIZATION.md).

**Partial result.** Frobenius asked whether a largest entry $`M`$
determines the other two entries of a positive integer Markoff triple
up to order. The equation is
```math
 a^2+b^2+M^2=3abM .
```
The proof gives three sufficient tests. Let $`N`$ be the odd part of
$`M`$. Uniqueness holds if any of the following conditions is met.

- There is no factorization $`N=EF`$ into coprime factors with
  $`256E^{41}>(3M)^{12}`$ and $`256F^{41}>(3M)^{12}`$.
- An odd prime power $`P`$ dividing $`3M-2`$ satisfies
  $`10^{12}((3M-2)/P)^{11}\lt M`$.
- The same condition holds with $`3M+2`$ in place of $`3M-2`$.

In particular the first test raises the exponent for both factors
in a hypothetical collision from one quarter to $`12/41`$.
The other two tests allow the cofactor of the prime power to grow
with the maximum. The full conjecture remains open.

The proof uses elementary integer arithmetic. The
[interpolation checks](check_power.py) test identities and constants.
A second Codex worker completed an [internal mathematical review](https://github.com/1337isnot1337/solved-conjectures/pull/2465#issuecomment-7718745027).
There has been no external refereeing.
