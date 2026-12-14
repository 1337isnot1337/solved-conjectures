# Lean progress on joint cycle laws

The first step of the [joint proof](JOINT-CYCLES.md#1-a-joint-law-for-the-phases) concerns a single random row. Even far apart, its entries can be dependent because all the words use the same permutations. The [phase limit](../../lean/Conjectures/JointWordPhase.lean) controls that dependence in probability, even if one chooses the colorings after seeing the permutations. The [verification issue](https://github.com/1337isnot1337/solved-conjectures/issues/2433) tracks the remaining work.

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

## From signed words to random rows

For a fixed finite common palette, choose a palette permutation at each circuit start. Allow its coloring to disagree with the prescribed change under the entire word at a bounded number of labels. At a position, read the starting color through the inverse of the prefix leading to it. Use the **same uniform label** at all positions on all circuits.

The theorem `Roots.phase_limit` in [JointWordPhase.lean](../../lean/Conjectures/JointWordPhase.lean) proves that for any fixed positive tolerance, the fraction of generator tuples admitting even one such family of colorings whose row law differs from product by at least that tolerance tends to zero. The fraction counts independent uniform input permutations, one per generator. The lemma `row_marginal` identifies each factor as the empirical color law at its circuit start.

* [Edge tests](../../lean/Conjectures/JointWordEdges.lean) allow both directions of an edge to constrain the same permutation. Only one direction contributes a factor in the probability bound.
* [Counting](../../lean/Conjectures/JointWordCounting.lean) sums over all arrays of each type and then over histograms. For any fixed number of generators this bound tends to zero at every fixed positive entropy threshold. [The array limit](../../lean/Conjectures/JointWordArrayLimit.lean) combines it with deterministic stability.
* [Signed traversal](../../lean/Conjectures/JointWordOriented.lean) transports the exceptional set of labels along a reversed edge and inverts the palette map. The [offset calculation](../../lean/Conjectures/JointWordOffsets.lean) locates the wrap at which the full-word coloring constraint is needed. The [prefix calculation](../../lean/Conjectures/JointWordPhase.lean) then applies the result to all allowed colorings together.

## One switch across all the words

[The switch identity](../../lean/Conjectures/JointWordSwitch.lean) is exact. Changing one generator by a right transposition preserves the joint input law, and therefore the sum of the changes of any joint observable is zero. At a positive occurrence pull the endpoints back through the preceding prefix. At a negative occurrence use the prefix through the letter itself. If this is the last letter, the latter prefix is the full word. Coincident endpoints are allowed.

[The source map](../../lean/Conjectures/JointWordSources.lean) is injective on all occurrences of the selected generator, across all circuits and both signs. At a phase following a negative occurrence, read the color through the incoming edge. This shifts the twist and at most doubles the per-step error budget. It gives exactly the color at the required endpoint, including at a negative wrap.

[The joint endpoint theorem](../../lean/Conjectures/JointWordEndpoints.lean) compares the two lists of colors obtained from a single pair of uniform labels to those obtained from fresh independent labels at every occurrence. For every fixed positive tolerance, the probability that some allowed coloring and some test bounded in absolute value by one distinguish these laws by at least the tolerance tends to zero. The test may use the entire pair of lists. [The ordered formula](../../lean/Conjectures/JointWordOrdered.lean) connects the actual endpoints to the same transposition operator as in the original proof.

## Scope and reproduction

Run `python3 scripts/verify_feray_joint_candidate.py` from the repository root with the pinned Lean toolchain. This builds and checks the import closure of the [root module](../../lean/Conjectures/JointWordOrdered.lean), audits all owned declarations and replays the kernel. It reuses the original [phase definitions](../../lean/Conjectures/NonpowerWordPhases.lean), [entropy equality](../../lean/Conjectures/NonpowerWordEntropy.lean) and [continuity lemmas](../../lean/Conjectures/NonpowerWordStability.lean).

The estimate now applies to random permutations under the finite root tests. The formal statement uses a common palette, fixed twists and a common fixed exception bound. The endpoint comparison is for colors. Transferring it to changes of cycle lengths and counts, deriving the marked joint limit, handling powers and separating short counts still require Lean proofs. No independent mathematical review is claimed. The [complete verification of the original theorem](FORMALIZATION.md) applies to positive words in two letters.
