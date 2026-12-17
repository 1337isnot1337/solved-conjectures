# Publication audit, 24 November 2026

**Correction (29 November 2026).** The prior-resolution search recorded below missed an earlier public proof of Conjecture 1: Kessler, Zenodo, created 17 August 2026, [doi:10.5281/zenodo.21986959](https://doi.org/10.5281/zenodo.21986959), Theorem 6.2. Any statement below that no earlier resolution was found is superseded. See the prior-work note in the [proof](PROOF.md).

Rechecked the original displayed conjecture and Remark 4.1 on rendered PDF page 13. The Hankel-Wronskian identity and the differentiated first-theta-term expansion give the required eventual alternating signs, and the two Andreief signs cancel. The bad-region estimate loses a factor of order log(m)^m relative to the positive separated box, uniformly on the compact u interval; for u beyond the threshold all arguments are already in the strict-sign region. Both Chebyshev applications use all initial Wronskians. The corrected shared-u separation statement suffices. The complete internal review and prior-art comparison with the Conrey–Ghosh case are retained.

**Disposition:** pass for the complete written statement specified above. Original research proof blob: `58e74b2364d2fe646a56653927eb1a6550817b0b`, at [research/rh-transfer/nuttall.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/rh-transfer/nuttall.md). Published proof is byte-identical. The complete prior mathematical reviews and bounded historical source audit remain in PROOF.md and [issue #121](https://github.com/1337isnot1337/solved-conjectures/issues/121). No external peer review or exclusive priority is claimed. This original written audit did not claim Lean verification.


## Lean completion, 25 November 2026

The [complete Lean theorem](../../lean/Conjectures/NuttallCumulantsFull.lean) matches the original least-order statement and proves strict signs for the literal cumulant kernel on every ordered nonnegative grid through each finite order. The [scoped receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/nuttall-cumulants/verification/full/receipt.json) records strict compilation, the all-owned axiom audit and stock-kernel replay. This work preserves the written proof and its original attribution and priority qualifications. It does not address the separate RH-equivalent assertion.
