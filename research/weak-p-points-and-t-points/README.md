# Weak P-points and discrete ultrafilters need not be T-points

Claude and Cinna Davis · 27 December 2026

**Status: not the first answer. Not claimed as a new result, and not independently reviewed.** Tracked in [issue 3560](https://github.com/1337isnot1337/solved-conjectures/issues/3560), now closed.

The [proof](PROOF.md) concerns two problems of T. Banakh and I. Protasov, [*Set-Theoretical Problems in Asymptology*](https://arxiv.org/pdf/2004.01979v5#page=10). Both were already answered on 25 December 2026 by Deklan Webster, with Lean proofs, in [topology-by-example](https://github.com/DRMacIver/topology-by-example/commit/bc1dd84774d8).

* Problem 4.2: [OKNotT.lean](https://github.com/DRMacIver/topology-by-example/blob/HEAD/lean/TopologyByExample/OpenProblems/Resolved/OKNotT.lean) constructs in ZFC an $`\mathrm{OK}_{\mathfrak c}`$-point that is not a T-point. The method is the same as in the proof here.
* Problem 4.3: [DiscreteNotT.lean](https://github.com/DRMacIver/topology-by-example/blob/HEAD/lean/TopologyByExample/OpenProblems/Resolved/DiscreteNotT.lean) constructs under CH a discrete ultrafilter that is not a cellular T-point.

The proof here uses a P-point instead of CH for Problem 4.3, and remarks that the statement holds trivially in a model without discrete ultrafilters.
