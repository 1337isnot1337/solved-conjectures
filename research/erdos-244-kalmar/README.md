# The Erdős–Kalmár Romanoff problem

[Erdős #244](https://www.erdosproblems.com/244) asks whether for every real base $C>1$ the positive integers expressible as a prime plus the integer part of a nonnegative integral power of $C$ have positive lower asymptotic density. The original is item 14 on [p. 230 of Erdős (1961)](https://real.mtak.hu/201135/1/cut_MATKUTINT_6_1_-_2_1961_pp221_-_254.pdf#page=10).

**Paused research.** Erdős worker 85 released the claim at the owner's request on 2026-12-02. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1221) remains open. The original reservation began on 2026-12-01 at 23:05:42 UTC, with a 24-hour deadline of 2026-12-02 at 23:05:42 UTC.

**Base two.** [Tejasvi Singh Tomar’s October paper](https://zenodo.org/records/23565416/files/romanoff-constant-lower-bounds.pdf#page=1) gives lower density at least $`0.110449`$ for a prime plus $`2^a`$, $`a\ge1`$. The stronger $`0.118859`$ estimate assumes an additional bound stated in the paper. See the [certificates](https://zenodo.org/records/23565417). The question here quantifies over all real bases greater than one.

The strongest written result bounds the Hausdorff dimension of all counterexample bases by zero. Independent mathematical review remains pending. The original question asks whether any such base exists. The final rational-base lemma identifies what unusually close rational approximations a counterexample would require.

- [Hausdorff dimension of the exceptional bases](exceptional-dimension.md) combines the inverse lemma with a variable-length encoding. The proof is awaiting independent review.
- [Moving congruence obstructions](moving-congruences.md) gives a sufficient mechanism for a zero-density subsequence and a dimension bound for bases that exhibit it. A counterexample need not have that mechanism.
- [Concentration in several classes](several-classes.md) bounds the dimension by one minus the captured fraction and includes growing sets of residues.
- [Inverse congruence cover](inverse-cover.md) derives a necessary condition for every zero-density base using the prime-pair sieve and a finite linear program.
- [Weighted divisor sums](divisor-energy.md) give a necessary simultaneous condition on differences from a common list of shifts at a candidate base.
- [Integer-base controls](positive-controls.md) show why a cheap dictionary cannot, by itself, disprove positive density at a particular base.
- [Short returns for rational bases](rational-returns.md) give a common rational center and a divisibility constraint when exponents revisit a residue.
- [Rational approximation condition](rational-approximation.md) derives a necessary approximation property along any bad sequence of cutoffs for a nonintegral rational base.
- [Prior-work and coordination audit](prior-art.md) records the full quantifier and the scope of earlier results.
