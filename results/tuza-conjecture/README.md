# Tuza's conjecture

**Status:** Partial result on an open problem.

**Lean status:** partial. [Lean checks a packing identity and transfer under local cover bounds](FORMALIZATION.md). The transfer criterion for arbitrary interfaces assumes `g = q`. The argument from submodularity to this equality remains outside Lean.

**General estimates.** [Xidan Song](https://hexagonmath.org/pdf/2612.00916v1#page=1) reports improvements on the $`8/3`$ ratio in several structural cases. [Ruilin Shi, Theorem 1.1](https://hexagonmath.org/pdf/2612.07236v1#page=1) proposes the universal bound $`\tau(G)\le (49/20)\nu(G)`$ for finite simple graphs. This would improve the general constant while leaving the target factor two open. The argument here obtains factor two under additional hypotheses.

The factor-two inequality transfers across shared edge interfaces with submodular packing gains and, without that assumption, across two-edge or triangle interfaces. The full conjecture remains open. A quantitative rank-deficiency bound, composable profiles, and a necessary obstruction for arbitrary three-edge interfaces are also given.

[Proof and audit](PROOF.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/312)

- [Mixed interface gains](MIXED-INTERFACE-GAINS.md): combine matroid pieces and one- or two-port signature packings.
- [Claw-free anti-Gallai graphs](CLAW-FREE-ANTI-GALLAI.md): characterize this class and construct explicit factor-two certificates.
