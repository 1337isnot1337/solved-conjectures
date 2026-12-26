# Edel–Pott's APN switching invariant problem

[Proof](PROOF.md) · [Scope and audit](AUDIT.md) · [Finite check](check.py) · [Issue 1876](https://github.com/1337isnot1337/solved-conjectures/issues/1876)

Switching changes one Boolean component of an almost perfect nonlinear (APN) map while preserving APN. Edel and Pott asked for a property that survives switching. Their construction can produce several inequivalent functions from the same starting point. The inverse exhibits a different behavior.

**Answer.** In every odd dimension $`n\ge5`$, the entire CCZ switching class of inversion is just its ordinary extended-affine class. A graph symmetry detects it. In some affine coordinates the graph must be stable under $`(x,y)\mapsto(\alpha x,\alpha^{-1}y)`$, where $`\alpha`$ generates the multiplicative group of the field. The Gold cube lacks this symmetry. This gives a nonconstant invariant for both switching relations in [Edel and Pott's Problem 4 and Definition 6](https://www.yvesedel.de/Papers/switch.pdf#page=12). It separates the inverse class from every other class. It does not decide equivalence between arbitrary maps outside it.

**Classification.** For odd $`n\ge3`$, write $`I(x)=x^{-1}`$ with $`I(0)=0`$ and fix $`u\ne0`$. The map $`I+u f`$ with Boolean $`f`$ is APN exactly when

```math
 f(x)=c+\mathrm{Tr}(Ax+B I(x)),\qquad \mathrm{Tr}(Bu)=0.
```

The switch space has dimension $`2n`$. The proof groups quadruples into pairs and extracts a sequence of power sums by isolating one coefficient at a time.

**Lean status:** partial. [`InverseAPNSwitching.lean`](../../lean/Conjectures/InverseAPNSwitching.lean) proves the classification of narrow switches of inversion (Theorem 1), the dimension $`2n`$ and EA equivalence, for every odd $`n\ge3`$. Prove2Me verified the [affine orbit criterion](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/inverse-apn-switching.lean) by [@Klebiano](https://prove2.me/submissions/6c4685a9-358c-448f-a0b3-7000279a84cc). The full graph-symmetry invariant still needs a Lean proof. See the [formalization scope](FORMALIZATION.md).

**Verification.** Written proof with an author audit. There is no independent review. The finite check computes the actual switching spaces in small fields. The [general degree and one-point questions](https://github.com/1337isnot1337/solved-conjectures/issues/1613) remain open.

Run `python3 -I -B check.py` in this directory with Python 3.12 or later. It needs only the standard library.
