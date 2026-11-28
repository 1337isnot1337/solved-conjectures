# Benfield–Lippard’s stable Waring-gap symmetry conjecture

**Disproved.** Conjecture 10.1 predicts that the largest stable exception equals twice the number of stable exceptions minus one whenever the exponent is a power of two. At exponents 64 and 128 the largest exception is strictly smaller. This also refutes the authors’ intended finite-domain version of Conjecture 10.2.

The proof identifies the entire stable exception monoid in each counterexample, not a finite range of tested offsets. A small exact arithmetic certificate and a separate Apéry-set argument verify the defects.

- [Proof and exact certificate](PROOF.md)
- [Independent audit](AUDIT.md)
- [Discovery issue #398](https://github.com/1337isnot1337/solved-conjectures/issues/398)

The [parity conjecture](../benfield-lippard-waring-gap-parity/) is separate. No claim is made about the asymptotic ratio.

## Lean status

**Partial for the source formulation.** Lean proves both pointwise gap counterexamples and the bridge to uniform stabilization from the fixed-length cofiniteness conclusion of the paper’s Theorem 1.1. The cofinite positive-power representation theorem is a published input. [Exact Lean scope and receipts](LEAN.md)
