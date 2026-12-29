# Five-speed Loneliness Spectrum Conjecture

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

## Result

The values below 1/5 are exactly s/(5s+1) for positive integers s. Cordella’s twelve sporadic primitive quintuples exhaust the exceptions to the two known families.

**Earlier exclusion.** [Adam Oliner, 14 November 2026](https://zenodo.org/records/24232945/files/three-share-quintuples-fan-sun-towers-v1.pdf#page=1) proves loneliness at least $`1/5`$ if, for some $`g\ge3`$, three of the five speeds are divisible by $`g`$ and the other two are coprime to it. This rules out those quintuples before the full classification.

**External Lean proof.** [Vico Bonfioli’s Lean theorem](https://github.com/ElVec1o/lonely-runner-five-speed/blob/b76ff7d307bf8adfa987ec153e7026871fe56845/lean/LRSpectrumFull/L5S5/FiveSpeedFinal4.lean#L14) proves the attainable values below one fifth. His [paper, Section 6](https://github.com/ElVec1o/lonely-runner-five-speed/blob/b76ff7d307bf8adfa987ec153e7026871fe56845/paper/main.tex#L303-L304) lists the two families and the same twelve sporadic tuples and distinguishes the computation from the formal statement. [Yi, Gill, Kim and Bu, Theorem 14.10](https://arxiv.org/pdf/2610.40694v3#page=71) credit Bonfioli and give a separate search. The [project’s classification](https://github.com/1337isnot1337/solved-conjectures/blob/50c04a17940c2b323505f94fdb97b183cebd0d18/five-speed-spectrum/PROOF.md) was recorded on 18 November UTC. [Bonfioli’s first release](https://github.com/ElVec1o/lonely-runner-five-speed/releases/tag/v1.0.0) followed on 19 November. These dates alone do not give the order of discovery. [Source comparison](../../docs/verification/prior-art-audit-20261214/lean-credit.md).

## Proof and sources

Read [the proof](PROOF.md) for the original problem, assumptions, argument, and cited sources.

## Verification

Run from the repository root:

```bash
python3 results/five-speed-spectrum/verify.py
```

See [the verification guide](../../docs/verification.md) for dependencies and the distinction between computational checks and formal proofs.

## Formalization

Partial formalization. Lean proves both critical-family reductions, all twelve listed example values, and the realization of every `s/(5s+1)`. It also proves the unconditional four-speed coordinate cutoff 5,832 and the complete finite plane certificate with 122,880 indexed cases.

Lean also proves the complete threshold classification at `1/6`: every positive
primitive five-speed tuple at or below that value is a permutation of
`[1,2,3,4,5]` or `[1,3,4,5,9]`, and both have value exactly `1/6`. Gcd normalization
extends this to all positive five-element lists. The proof includes an
independent unconditional five-speed lower bound and preserves the existing
Renault proof. Its full 250-module closure, 7,070 finite frames, and 7,586
required theorem endpoints passed fresh sources, the complete axiom audit,
and exact stock kernel replay. See the [tight-five checkpoint](../../docs/verification/loneliness-five-runner-exact-44549751944/README.md).
The full spectrum classification below `1/5` remains partial.

The four-speed gap input is now proved. Every positive distinct four-speed
tuple below `2/9` is a positive scaling and permutation of `(1,2,3,4)` or
`(1,3,4,7)`, and its value is exactly `1/5`. The four-speed runner bound follows.
The proof's complete 84-module closure has source, axiom, and independent
kernel component coverage.

The geometric plane classification and five-speed cutoff can use that proved
input. Every positive primitive tuple below `1/5` is then bounded by 279,841
or contains a dilated critical quadruple. The bounded five-speed enumeration
remains open. See the [four-speed proof](FOUR_SPEED_GAP_LEAN.md),
[plane classification](PLANE_REDUCTION_LEAN.md),
[pigeonhole cutoffs](PIGEONHOLE_REDUCTION_LEAN.md), and
[status report](../../docs/lean-status.md).

## Supporting files

- [`CRITICAL_FAMILIES_LEAN.md`](CRITICAL_FAMILIES_LEAN.md)
- [`NORM_REDUCTION_LEAN.md`](NORM_REDUCTION_LEAN.md)
- [Finite critical-plane certificates](PLANE_CERTIFICATES.md)
- [Geometric plane classification](PLANE_REDUCTION_LEAN.md)
- [Pigeonhole cutoffs](PIGEONHOLE_REDUCTION_LEAN.md)
- [`generate_plane_certificates.py`](generate_plane_certificates.py)
- [`generate_lean_examples.py`](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/five-speed-spectrum/generate_lean_examples.py)
- [`cover.json`](cover.json)
- [`sieve.cpp`](sieve.cpp)
