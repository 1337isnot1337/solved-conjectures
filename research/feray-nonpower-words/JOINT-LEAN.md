# Lean progress on joint cycle laws

The first step of the [joint proof](JOINT-CYCLES.md#1-a-joint-law-for-the-phases) concerns a single random row. Even far apart, its entries can be dependent because all the words use the same permutations. The following deterministic estimate controls that dependence. The [verification issue](https://github.com/1337isnot1337/solved-conjectures/issues/2433) tracks the remaining work.

## What the estimate says

Fix a finite disjoint union of cyclically reduced circuits, a finite nonempty palette and a palette permutation at each oriented incidence. Read one representative of each root up to rotation and inversion. Each representative must have no smaller rotational period. A row gives one color at every position. For any probability law on rows, compare the following quantities.

* Pair the sources and targets of each generator in occurrence order, applying the prescribed color permutations. Compare the probabilities of each corresponding partial pattern in both orientations.
* Sum the entropies of the target lists, using just one orientation per generator. Subtract the entropy of the whole row.

[The stability theorem](../../lean/Conjectures/JointWordRoots.lean) says that for every positive tolerance, a single positive threshold works for every row law. If the absolute discrepancies of all the pattern probabilities and the entropy excess above are at most that threshold, the law is within the tolerance in total variation of the product of its individual marginals. Zero probabilities are allowed.

## Proof map

1. [Submodularity](../../lean/Conjectures/JointWordEntropy.lean) uses the existing cylinder probabilities. A compatible pair of prescriptions fixes a single pattern on the union. Its normalized weight is at most one, even for a zero-mass cell.
2. Every phase has [two distinct incidences](../../lean/Conjectures/JointWordCircuits.lean), including a loop. In the [entropy bound](../../lean/Conjectures/JointWordCover.lean), remove one list. All phases still occur once, and its complement still occurs twice. This bounds the independence deficit for that particular list by the total entropy gap.
3. [Transport](../../lean/Conjectures/JointWordTransport.lean) pulls a splitting of a target list back along the signed edge bijection. Two positions no splitting can distinguish must [read the same periodic string](../../lean/Conjectures/JointWordSeparation.lean) going forward or backward. The [finite root tests](../../lean/Conjectures/JointWordRoots.lean) rule this out. A reflection of the same circuit would either reverse a letter into itself or force adjacent inverse letters.
4. [Compactness](../../lean/Conjectures/JointWordStability.lean) turns this equality argument into the uniform estimate. The comparison product uses each position's own marginal, so different circuits need not have the same color proportions.

## Scope and reproduction

Run `python3 scripts/verify_feray_joint_candidate.py` from the repository root with the pinned Lean toolchain. This builds and checks the import closure of the [root module](../../lean/Conjectures/JointWordRoots.lean), audits all owned declarations and replays the kernel. It reuses the original [phase definitions](../../lean/Conjectures/NonpowerWordPhases.lean), [entropy equality](../../lean/Conjectures/NonpowerWordEntropy.lean) and [continuity lemmas](../../lean/Conjectures/NonpowerWordStability.lean).

This checkpoint assumes the finite root tests and the two numerical bounds. It does not establish the probability estimate for random permutations, the marked joint limit, the reduction of powers or separation from short counts. No independent mathematical review is claimed. The [complete verification of the original theorem](FORMALIZATION.md) applies to positive words in two letters.
