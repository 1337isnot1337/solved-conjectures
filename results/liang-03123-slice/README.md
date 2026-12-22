# Liang’s 0.3123 slice problem

**Status:** solved. This answers Open Problem 6.2 in Liang’s *Quaternary games with infinite misère quotients*. The smaller heap’s residue modulo seven, the gap’s residue modulo seven, and the equality flag determine the bulk outcome. The proof gives an exact table reduction for all pairs in the stated slice.

**Lean status:** full. For 0.3123 the reduction modulo seven gives an exact outcome table and the bulk rule for [1, 2, x, y] from smaller heap 13. It also rules out a residues-only rule with a large-gap cutoff. [Lean source](../../lean/Conjectures/Liang03123.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#liang03123)

This does not claim to solve arbitrary heap sums of 0.3123 or to reprove its quotient infinitude, which Liang proved separately.

[Proof](PROOF.md) · [Audit](AUDIT.md) · [Exact certificate](verify.py) · [Independent checker](check_independent.cpp)
