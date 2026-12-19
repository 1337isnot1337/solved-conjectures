# Scope and checks for the small-valuation bound

## Source comparison on 11 December 2026

The [1980 question on printed p. 71](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=67) and [Graham's later Conjecture 8.8](https://mathweb.ucsd.edu/~ronspubs/20_02_favorite.pdf) require coprimality to 105 infinitely often. The [counting proof](README.md) concerns exactly those primes. It allows a positive fraction of carries in bases 3 and 5. Even a single carry in either base could prevent a solution.

* [Erdős, Graham, Ruzsa and Straus](https://doi.org/10.1090/S0025-5718-1975-0369288-3) give the two-prime theorem. The existing [two-base construction with prescribed positions](../prescribed-ternary-digits.md) here gives full control in bases 5 and 7 and prescribes a set of ternary positions. Our simultaneous upper bounds use a different tradeoff. They leave some quinary positions uncontrolled.
* [Croot–Mousavi–Schmidt](https://arxiv.org/abs/2201.11274) and [Bloom–Croot](https://arxiv.org/abs/2509.02835) address small valuations or few large digits for sufficiently large primes. Their size hypotheses exclude this fixed triple. The tolerance in our result is fixed.
* The [previous audit](../prior-art.md) checked the Betts claim and the conditional projection approach. The [new census](https://doi.org/10.5281/zenodo.24895099) and [December account](https://doi.org/10.5281/zenodo.24895313) explicitly leave infinitude open. The Palomar and Formal Conjectures matches concern weaker variants. See the [renewed search](https://github.com/1337isnot1337/solved-conjectures/issues/1209#issuecomment-7635571327) and the [live discussion](https://www.erdosproblems.com/forum/thread/376). Supplementary searches for fixed-prime valuation bounds, carry counts, 105 and simultaneous small digits did not identify this estimate. These checks are bounded by index coverage and the access limits recorded in the issue.

## Self-review

1. **Prime powers.** The threshold is the infinite string of middle digits. The word law sets the incoming state to 1 at each short boundary so ties cannot be mistaken for successes. The proof charges every position outside the selected blocks.
2. **Signs and units.** The predictor reads low frequency labels first. Direct matrix comparisons for all balanced frequencies of length three, both boundaries and both output states check this order. Entropy uses logarithms in the corresponding prime base. The frequency bounds are converted to a single scale before multiplying them.
3. **Fixed digits.** Testing the two weighted scores suffices for existence. The count uses the extra tests with one septenary digit fixed. The transform estimate permits one factor to be removed at any location.
4. **Scales.** The exponent $0.499$ is strictly below $1/2$ even when a stationary point is present. Only two exponentials occur. The averaged bound is uniform in the parent, so conditioning on earlier choices is legitimate.
5. **Limits.** The amplitude errors are chosen before the fixed block length. Only after the latter is fixed does the number of blocks tend to infinity. Passing from the resulting powers of 7 to all cutoffs uses the strict exponent gap above $1/5$.

## Reproduction

Run `python3 -I -B verify.py` here with `python-flint==0.9.0`. The calculation on the homelab used Python 3.12 and 240-bit balls. The septenary transfer ratio was below 0.369098. The ternary and quinary probability laws had mean possible-carry rates below 0.179751, with certified entropy bounds below 0.267818 and 0.229255 respectively. All 608 entries in the direct transform comparisons enclosed the independently computed values in the sense that the differences contained zero. These comparisons are consistency tests. The finite inequalities are the ones in [the estimates](estimates.md). The choice of the predictor tables by approximate optimization is outside the required checks. Every entry is positive and divided by the actual row sum.

This is research progress on [issue #1209](https://github.com/1337isnot1337/solved-conjectures/issues/1209). No independent review or Lean verification has taken place.
