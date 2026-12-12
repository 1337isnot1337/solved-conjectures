# Kurşungöz’s generalized $`q`$-Bessel unimodality conjecture

**Proposed affirmative answer for every multiplicity vector.** Fix
any $`k\ge2`$ and nonnegative integers $`n_k,\ldots,n_1`$. Read the
coefficients of $`b(n_k,\ldots,n_1)`$ in increasing powers of $`q`$.
They rise weakly to a mode and then fall weakly. Either side may
have ties. This is [Conjecture 4](https://arxiv.org/pdf/2502.17117v1#page=9)
of Kağan Kurşungöz, also posed on [p. 24 of the published
paper](https://pjm.ppu.edu/sites/default/files/papers/PJM_15%28Special%20Issue%20III%29_2026_17_to_24.pdf#page=8).

## Why cycles appear

Think of $`n_i`$ as the number of cycles of length $`i`$. Write each
cycle with its smallest element first, order the cycles by those
minima and erase the parentheses. Counting inversions of the resulting
word over all permutations of this cycle type gives the **reversal**
of the source polynomial. For example the three permutations with
one fixed point and one transposition give the words 123, 123 and 132.
Their enumerator is $`2+q`$, the reversal of $`b(1,1)=1+2q`$.

With only fixed points and transpositions, the result also proves the
type A part of [Hart–Rowley Conjecture 6.2(i)](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=18).
This concerns ordinary lengths in each involution class, read in
the class's parity as explained by [Schubr, equation (1.4)](https://doi.org/10.5281/zenodo.25030971).
The claim does not extend here to type B, to sums over classes or
to general log-concavity.

## How the proof works

Deleting the first cycle gives a sum of shorter polynomials multiplied
by uniform factors. Each summand is unimodal by induction, but the
modes can move. We locate a common window in which the **sum** is
concave and check that **each summand** is still rising at the left
edge and already falling at the right. Induction then controls all
coefficients outside the window.

- [Main proof and coverage table](PROOF.md) give the recurrence,
  Fourier comparison and induction.
- [Moment identities](MOMENTS.md) and [interval estimates](INTERVALS.md)
  control the errors for unbounded parameters.
- [Small-excess proof](SMALL.md) uses rational functions and
  exact coefficient checks near the all-singleton profile.
- [Verification guide and source audit](VERIFICATION.md) give commands,
  results, prior work, scope and limitations.

**Verification.** This written proof requires exact computation and
outward-rounded interval arithmetic. The author checks passed. There
has been no independent mathematical review and no Lean formalization.

Cinna Davis directed the project. OpenAI Codex developed the proof
and checks, using the earlier repository reductions and the sources
credited in the guide. See [the research version](https://github.com/1337isnot1337/solved-conjectures/tree/9d873373fd6dbbade6658ef8c34ee284d19ff3e6/research/kursungoz-generalized-q-bessel)
and [issue #166](https://github.com/1337isnot1337/solved-conjectures/issues/166).
