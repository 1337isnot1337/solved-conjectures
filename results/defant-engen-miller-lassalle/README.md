# Defant–Engen–Miller’s Lassalle refinement conjecture

**Proved.** Proves strict log-concavity in every nontrivial row of the first-value refinement of the Lassalle sequence.

**Lean status:** full. The stack-sorting counts agree with the coefficient recurrence. The uniform estimate and the checked finite ranges prove the original log-concavity conjecture and strict inequality at every interior index. [Lean source](../../lean/Conjectures/LassalleComplete.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#lassallecomplete)

**External Lean proof.** [pmaster’s formal proof](https://github.com/lefttosolve2/open-math-agents/pull/143556) adapts Davis’s analytic and finite-row framework. It supplies a Bessel-free proof and a combinatorial bridge, proves the strict quotient inequality and deduces the weak form of Conjecture 7.1. [Source comparison](../../docs/verification/prior-art-audit-20261214/lean-credit.md).

- [Complete proof](PROOF.md)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #466](https://github.com/1337isnot1337/solved-conjectures/issues/466)
- [Exact enclosure verifier](interval_check.py)
- [Lean proof of the conjecture and strict interior inequalities](FORMALIZATION.md)
