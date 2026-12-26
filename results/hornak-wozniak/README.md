# Horňák–Woźniak conjecture

Both conjectures in §4 of Horňák and Woźniak's *On arbitrarily vertex decomposable trees* hold. Every tripod passing their arithmetic admissibility tests admits a partition into connected pieces of any prescribed sizes. A four-arm tree with a one-edge arm has the same property whenever both its arm sequence and the remaining tripod's sequence pass the tests. [Original conjectures](https://umv.science.upjs.sk/preprints/dokumenty/A3-2006.pdf) · [Journal article](https://doi.org/10.1016/j.disc.2007.04.008)

An [explicit construction](EXISTENCE.md) gives both kinds of decomposable trees for every prescribed shortest regular arm, answering two further questions from the authors’ 2010 problem collection.

The proof treats the first and last feasible counts of the larger part in the two-consecutive-size reduction. It also shows that three of the five admissibility tests suffice.

[Proof](PROOF.md) · [Literature check](NOVELTY.md) · [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/67)

**Lean status:** full. [`HornakWozniakAVD.lean`](../../lean/Conjectures/HornakWozniakAVD.lean) proves both conjectures and the existence theorem, using the earlier `Hornak*` modules, with no assumed theorem. See the [formalization scope](FORMALIZATION.md).

The standard-library check compares the arithmetic tests to direct partition searches on small trees and checks the local transfer by direct bin allocation. It also checks the admissibility of instances from the explicit construction.

```bash
python3 results/hornak-wozniak/verify.py
```

An optional symbolic cross-check uses `z3-solver` to test the two local endpoint implications as linear integer formulas. The written proof establishes the implications directly.

```bash
python3 results/hornak-wozniak/verify_symbolic.py
```

## Prove2Me submissions

- [Every admissible tripod realizes every positive partition of its order](../../integrations/prove2me/missions/hornak-wozniak/goal.lean) · [@vincentmele](https://prove2.me/submissions/1aaf32db-26f3-4b08-9684-bc4dbb77d852) · 2026-12-23 · [Lean proof](../../integrations/mission-proofs/live/hornak-wozniak.lean)

  Every tripod with arm orders 2 ≤ a ≤ b ≤ c passing Horňák and Woźniak’s five tests at indices 1 through a + b − 2 admits a connected partition for every list of positive sizes summing to its order. @vincentmele ported @FarzanAhmedHossain’s Lean proof with Claude Opus 5.6, building on the earlier tripod modules and argument by OpenAI Codex and Cinna Davis. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/6cb76194d22a6701160008d038cd763f6b38a5ac/lean/Conjectures/HornakWozniakAVD.lean)

**Supporting statements**

- [The additional one-edge arm preserves decomposability under the two tests](../../integrations/prove2me/missions/hornak-wozniak/admissible-four-arms.lean) · [@vincentmele](https://prove2.me/submissions/b3f81e53-c0cc-4aaf-8e8b-f9880e139cad) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/side/hornak-wozniak/admissible-four-arms.lean)

  For integers 2 ≤ a ≤ b ≤ c, if the arm orders (a,b,c) and (2,a,b,c) both pass all five admissibility tests for every modulus from 1 through a+b−2, the four-arm tree admits a connected vertex partition for every list of positive sizes summing to its order, proving §4 Conjecture 2. Written proof and earlier Lean modules by Cinna Davis. Claude Opus 5.6 completed the Lean proof of both conjectures and the existence theorem. @vincentmele ported the repository development and exposed the four-arm theorem. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/6cb76194d22a6701160008d038cd763f6b38a5ac/lean/Conjectures/HornakWozniakAVD.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
