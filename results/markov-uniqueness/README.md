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

**Earlier exponent.** [Hu Tan and Ying Zhang](https://doi.org/10.5281/zenodo.23376954) had already obtained the exponent $`12/41`$ on 14 October 2026. The first test here increases the constant. The other two tests concern the companion numbers $`3M\pm2`$. See the [comparison of constants](power-audit.md#earlier-exponent-and-comparison-of-constants). The full conjecture remains open.

**Bounds on the size of an exception.** Write $`T_0(x)=x`$ and $`T_{j+1}(x)=2^{T_j(x)}`$. [Fang, Li, Liao, Lu and Tang, version 5](https://hexagonmath.org/pdf/2612.05259v5#page=1) claim uniqueness whenever $`M\le T_3(8.741850290809137075237011365)`$ or $`M\ge T_2(8987)`$. [Webster Heffern](https://hexagonmath.org/pdf/2612.09821v1#page=1) separately reports a computational proof through $`\mathop{\mathrm{arcosh}}(3M/2)\le 2^{447}`$. These size tests leave an interval where the factorization tests here can still apply.

The proof uses elementary integer arithmetic. The
[interpolation checks](check_power.py) test identities and constants.
A second Codex worker completed an [internal mathematical review](https://github.com/1337isnot1337/solved-conjectures/pull/2465#issuecomment-7718745027).
There has been no external refereeing.
