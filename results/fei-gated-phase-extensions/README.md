# Friedgut–Kalai Fourier entropy–influence conjecture

**Status:** Partial result on an open problem.

**Lean status:** none. Direct written audit only; no independent review or priority claim.

## Monomial incidence theorem

Write a Boolean sign as a parity of distinct monomials in independent fair bits. If each set of $`t`$ variables occurs together in at most $`D`$ monomials, the Fourier entropy is at most $`C(t,D)`$ times the total influence. For example, if two monomials share at most one variable, this gives a universal bound with no ordering or degree restriction. The dependence on the incidence parameters leaves [ProofAtlas rank 305](https://www.proofatlas.ai/open-problems/#problem-fourier-entropy-influence-conjecture) open.

[Pair case](incidence/README.md) · [General incidence theorem](incidence/BICLIQUES.md) · [Sources and checks](incidence/AUDIT.md)

## Gated phases

Two exact Fourier marginals give an entropy increment and fresh-gate influence budget. This yields dimension- and degree-independent bounds for iterated phases with bounded coordinate interfaces or bounded-rank Fourier selectors, including banks of overlapping private gates, and a stronger criterion for linear monomial interactions. The unrestricted conjecture remains open.

[Proof and audit](PROOF.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/2389)
