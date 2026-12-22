# Trifference and the weighted fourth moment

**Partial result on perfect ternary three-hashing.** A ternary code is
trifferent if every triple of distinct words has a coordinate with
three different letters. How large can such a code be? The exact exponential
rate in [ProofAtlas 378](https://www.proofatlas.ai/open-problems/#problem-trifference-ternary-perfect-three-hash-exponential-rate)
remains open.

The [proof](MOMENT.md) bounds a weighted fourth moment of Fourier sums over
any trifferent code with complex coefficients. A trifferent code has unique
unordered sums of distinct words in its binary embedding, but deleting
coordinates can cause many pairs to have the same sum. The proof counts
the endpoints of those pairs and controls the cost of repeated projections
by averaging over binary boxes.

The resulting cancellation estimate for the signed triple sum of
[Girardi, Della Fiore, Lami and Dalai, Lemma 2](https://arxiv.org/pdf/2612.20309v1#page=5)
is $5M(9/2)^{n/4}$ for $M$ words of length $n$. Using $M\le 2(3/2)^n$
reduces the exponential base for that sum from about 2.22548 to 2.18472.
Keeping the factor $M$ instead gives a bound on the off-diagonal part of
the polynomial that is uniform in code size. The signed sum and code size
are different quantities. The argument does not give a new rate bound.

The [review](REVIEW.md) compares the two primary estimates, credits
[Mergen's rank method](https://doi.org/10.5281/zenodo.25173676) and explains
the checks. Run these from this directory.

```sh
python3 -I -B check.py
python3 -I -B check_transfer.py
```

The [first check](check.py) compares projected energies with direct Fourier
sums. The [second](check_transfer.py) compares the polynomial with an
enumeration of restrictions using rational arithmetic. These are small
examples for a written proof. There has been no external refereeing.

**Lean status:** full for this partial result.
[`TrifferenceFourthMoment.lean`](../../lean/Conjectures/TrifferenceFourthMoment.lean)
proves every estimate in the note with only the standard axioms and no assumed
theorem. The growth rate remains open. See the
[formalization scope](FORMALIZATION.md).

[Research source and internal review](https://github.com/1337isnot1337/solved-conjectures/tree/d1972cb01b89564466d166201b556c619dcfb4f1/research/trifference)
· [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/2445)
