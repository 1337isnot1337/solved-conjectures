# Friedgut–Kalai Fourier entropy–influence conjecture

**Status:** Partial result on an open problem.

**Lean status:** partial. [Lean checks the gated extension lemma, closure from a constant sign and the monomial phase bound](FORMALIZATION.md). The incidence theorem has no Lean proof. It has an internal review by a second AI worker. There is no claim of external review or priority.

## Monomial incidence theorem

Write a Boolean sign as a parity of distinct monomials in independent fair bits. Fix integers $`t\ge2`$ and $`D\ge1`$. If each set of $`t`$ variables occurs together in at most $`D`$ monomials, the Fourier entropy is at most $`C(t,D)`$ times the total influence. For example, if every two distinct monomials share at most one variable, this gives a universal bound with no ordering or degree restriction. The dependence on the incidence parameters leaves [ProofAtlas rank 305](https://www.proofatlas.ai/open-problems/#problem-fourier-entropy-influence-conjecture) open.

[Pair case](incidence/README.md) · [General incidence theorem](incidence/BICLIQUES.md) · [Sources and checks](incidence/AUDIT.md)

## Gated phases

Two exact Fourier marginals give an entropy increment and fresh-gate influence budget. This yields dimension- and degree-independent bounds for iterated phases with bounded coordinate interfaces or bounded-rank Fourier selectors, including banks of overlapping private gates, and a stronger criterion for linear monomial interactions. The unrestricted conjecture remains open.

[Proof and audit](PROOF.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/2389)
