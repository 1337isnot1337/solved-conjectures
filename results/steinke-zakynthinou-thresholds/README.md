# Steinke–Zakynthinou's agnostic threshold problem

Lean verifies the proper-threshold case of Conjecture 6 in Section 3 of
Steinke and Zakynthinou's COLT 2020 paper. Two independent internal reviews
checked the written proof. The [source audit](PRIOR_AUDIT.md) found no earlier solution to this case.

## Result

The Lean theorem gives one proper randomized learner for each positive sample size. Its original CMI is at most **3.83 nats** for every iid labeled distribution. On every sample its expected empirical excess is at most $`512/\sqrt n`$. The source comparator class includes the always-zero threshold at infinity. The returned finite real threshold has a Borel Markov law. [Lean scope review](LEAN_REVIEW.md) · [Source theorem](../../lean/Conjectures/SteinkeZakynthinou.lean)

The [private-tag proof](PROOF.md) analyzes a different construction. It obtains less than 21 nats and empirical excess at most $`2056/\sqrt n`$.

### Sharpened constant for the Lean learner

The original 300-nat bound has been tightened for the same measurable rational
shifted-tree learner. The proof follows the constant improvements proposed in
[claim #2664](https://github.com/1337isnot1337/solved-conjectures/issues/2664),
adapted to the Lean construction's noise scale $`256\sqrt n(3/4)^j`$.

- The geometric sum of active-depth weights has squared sum at most seven times
  the sum of their squares, the factor $`(r+1)/(r-1)`$ at $`r=4/3`$.
- The aligned leaf costs differ by at most three, giving a child-minimum gap
  difference of at most six. The shared-draw likelihood ratio is at most $`4/3`$
  in either direction, using $`\log(4/3)\ge1/4`$.
- Each internal node at depth $`j`$ contains at most $`4n/2^j`$ leaves.
  Combined with the geometric depth sum, the sum of weighted row counts is at
  most $`36n`$. The shared-support charge coefficient is $`147/(32768n)`$.
- The adaptive rank has exponential moment at most two for base $`3/2`$,
  by summing increments against the geometric tail. The properization cost
  is therefore bounded by the auxiliary information plus $`\log 2+\log 3`$.

The kernel-checked averaged charge and final CMI satisfy

```math
\begin{aligned}
\int \mathop{\mathrm{poolCharge}}(T)\,dP(T)
  &\le \log 2+\frac{1323}{4096}\lt\frac{144579}{139264},
\\ \mathop{\mathrm{CMI}}_D(A_n)
  &\le 3\log 2+\log 3+\frac{1323}{2048}\lt\frac{383}{100}.
\end{aligned}
```

The endpoints are `integral_poolCharge_le_sharp`,
`integral_poolCharge_le_certified`, `shiftedTreeLearner_cmi_le_sharp`,
`shiftedTreeLearner_cmi_bits_le_sharp` and `properThresholdTheorem_source_sharp`.
The former 300-nat and 600-bit theorems remain available as corollaries.
The proof of the samplewise loss bound is shared with the original Lean result.
The private-tag exponential-rule construction in the written proof retains its
own information and accuracy estimates.

A [finite-coin version](EFFICIENCY.md) gives a worst-case polynomial-time proper learner with CMI below 23 nats and expected samplewise empirical excess at most $`2057/\sqrt n`$. It uses $`O(n\log(n+1))`$ fair bits and feature comparisons. The [implementation](efficient.py) accepts exact rational inputs. The efficiency provision adds 20% if the sponsors accept it.

A [deterministic polynomial-time learner](DETERMINISTIC.md) achieves the same prize target using the order of the input rows. Its empirical excess is at most $`2048\lceil\sqrt n\rceil/n`$ on every ordered sample, and its original CMI is below 7000 nats. The [priority lemma](PRIORITY.md) bounds the information cost of selecting one row. The [implementation](deterministic.py) computes exact rational weights. The prize terms specify a further 20% for determinism, for a potential US$28 if the authors apply both increases to the base.

The proof combines a randomly shifted tree on a folded rank cycle,
an adjacent-sample information comparison, private tags with endpoint
rounding, and an adaptive rank code that converts the result to a proper
threshold without changing its training predictions.

The catalogue treats the proper and improper variants as one prize target. The general VC-dimension conjecture remains
open in this work.

## Evidence

- [Complete proof](PROOF.md).
- [Exact statement, current offer, and prior-art audit](PRIOR_AUDIT.md).
- [Independent shifted-tree and atom review](TREE_REVIEW.md).
- [Independent properization review](PROPERIZATION_REVIEW.md).
- [Coordinator's separate full-proof review](ROOT_REVIEW.md).
- [Consolidated proof composition check](COMPOSITION_REVIEW.md).
- [Exact finite diagnostic](verify.py) and [its recorded result](verification.json).
- [Original reviewed draft bytes and hashes](reviewed-sources.json).
- [Research coordination](https://github.com/1337isnot1337/solved-conjectures/issues/223).

## Reproduce the supplementary check

```sh
python3 results/steinke-zakynthinou-thresholds/verify.py --max-n 6
python3 results/steinke-zakynthinou-thresholds/verify_efficiency.py
python3 results/steinke-zakynthinou-thresholds/verify_deterministic.py
```

The standard-library script checks all small replacement pairs and label
assignments through sample size six, including cycle folds, paired leaf
costs, and exact inactive-node cancellation. The all-size information
and accuracy claims use the written proof, not an extrapolation from
these checks. The second checker replays 8,190 finite-coin runs against a separate implementation that counts each candidate’s empirical losses directly.

The third checker independently enumerates every shifted-tree leaf on 125 sample multisets, compares the decoder on 1,364 ordered samples, and measures the priority inequalities over every rank permutation for 203 weight vectors.

## Prize and verification status

The [primary offer](https://proceedings.mlr.press/v125/steinke20b/steinke20b.pdf)
states US$20 for the proper real-threshold problem and US$15 for an
improper learner, with optional bonuses. The sources checked list no expiry or withdrawal.
No prize claim has been submitted or paid.

[The Lean theorem](../../lean/Conjectures/SteinkeZakynthinou.lean) proves the source statement for the actual measurable proper learner, with original CMI at most 3.83 nats or 6 bits and expected empirical excess at most $`512/\sqrt n`$ on every labeled sample. One constant, 1024, satisfies both source inequalities. The Lean learner uses the rational child rule and label-first rounding. The efficiency and determinism extensions have their own written proofs.

```sh
cd lean
lake build Conjectures.SteinkeZakynthinou
lake env python3 ../scripts/replay_lean.py --root Conjectures.SteinkeZakynthinou
```

## Prove2Me submissions

- [One proper learner with both distribution-independent bounds](../../integrations/prove2me/missions/steinke-zakynthinou-thresholds/goal.lean) · [Lean port](../../integrations/mission-proofs/live/steinke-zakynthinou-thresholds.lean) · [@vincentmele](https://prove2.me/submissions/d600fb73-cd23-477d-98d3-a55d3c5a0116) · 2026-12-20. @vincentmele ported the repository’s Lean proof and added the AgBridge equivalences for the measure-theoretic definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/SteinkeZakynthinou.lean)

The mission asks for at most 300 nats. The repository now gives a stronger 3.83-nat bound.

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
