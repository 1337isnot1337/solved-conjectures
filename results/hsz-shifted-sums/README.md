# Hà–Stokes–Zanello’s shifted-sum conjecture

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

**Counterexample.** The shifted sum of two pure O-sequences can fail to be pure even when the shorter input is dominated in every coefficient and its first differences are dominated through the prescribed midpoint. This disproves [Hà, Stokes and Zanello, Conjecture 3.1](https://arxiv.org/pdf/1006.0325v2#page=5). The first example uses just one monomial for each input.

```math
(1,5,10,10,5,1)+(0,1,2,3,2,1)=(1,6,12,13,7,2).
```

The left input counts the divisors of a squarefree quintic. The shorter one counts the divisors of $`x^2y^2`$. The sum would require two maximal quintics in six variables, with seven distinct quartic divisors and 41 divisors altogether. Those demands are incompatible.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hsz-shifted-sums/PROOF.md) gives a counterexample in every degree from five on. It also proves the degree-four implication whenever the second input counts the divisors of one cubic. The argument leaves degree four with a general second input open.

The two ideals need not arise as a deletion and a link in one matroid. [Stanley’s matroid conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/336) remains open. A [previous disproof of a different sufficient condition](https://github.com/Okidoki9903/unsolved-science/pull/717) uses inputs that violate the domination requirements here.

## Verification

The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hsz-shifted-sums/AUDIT.md) records the source comparison, scope, independent internal reviews and checks. The written proof has no external refereeing.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3403) with Claude Sonnet 5.6.

**Lean status:** partial. The counterexamples and the degree-four results are [proved in Lean](FORMALIZATION.md); the statement that five is the first failing degree for a principal second input assumes the published Theorem 3.9 of the source. The [Python checker](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hsz-shifted-sums/check_shifted_sum.py) verifies the inputs in degrees 5 to 100 and independently examines all 31,626 pairs of distinct quintics on six variables.

Run from the repository root with Python 3.10 or later.

```sh
python3 -I -B -O results/hsz-shifted-sums/check_shifted_sum.py
```

The [research record](https://github.com/1337isnot1337/solved-conjectures/commit/d1b64e828ce5b976c80d45d3dc74aa8e48de6272) preserves the initial paper and audit.
