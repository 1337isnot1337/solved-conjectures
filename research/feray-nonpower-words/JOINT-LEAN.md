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

## What the switches imply for an individual circuit

Fix one circuit and one generator. Let the number of cuts be the total number of times that generator occurs, counting both signs. Start at the permutation produced by the word. Independently for each cut, multiply on the right by a transposition with two fresh uniform labels, sampled with replacement. Use the identity at coincident labels.

The [two stationarity estimates](../../lean/Conjectures/JointWordRanked.lean) say that the expected change tends to zero for the following statistics.

* The total number of cycles, without any normalization. The argument only bounds its change.
* Any continuous real test of the decreasing normalized cycle lengths in the product topology.

[Restriction to a circuit](../../lean/Conjectures/JointWordRestrict.lean) completes the source map to a permutation of its positions. This supplies extra labels at positions the selected generator never uses. [The comparison](../../lean/Conjectures/JointWordComparison.lean) controls observables on pairs of cut lists by their variation at matching colors and by collisions in the independent colors. [The drift bound](../../lean/Conjectures/JointWordDrift.lean) then uses exact stationarity of the true update. Colorings, cycle geometry and finite-sample approximation are reused from the positive-word proof.

## The limit for one signed root

Choose one circuit in a finite family satisfying the [root tests](../../lean/Conjectures/JointWordRoots.lean), with its designated start and exact positive length. Use independent uniform permutations for the generators and their inverses for reverse letters. Normalize each cycle length by the degree of the permutations, put the lengths in decreasing order and pad with zeros.

The theorem `Roots.l1_limit` in [JointWordMarginal.lean](../../lean/Conjectures/JointWordMarginal.lean) gives convergence in law to the ranked uniform stick partition, also called Poisson–Dirichlet with parameter one. It covers every bounded real test that is continuous for the sum of the absolute coordinate differences. The finite expectation in this statement is the average over the generator tuples themselves.

1. [Control of small cycles](../../lean/Conjectures/JointWordTight.lean) uses any generator appearing in the circuit. If it occurs a total of $`r`$ times, the expected fraction of labels in cycles of normalized length at most $`t`$ is eventually at most $`16rt + \varepsilon`$ for every fixed positive threshold and tolerance. This gives a fixed number of leading ranks whose expected mass is arbitrarily close to one.
2. [Subsequence laws](../../lean/Conjectures/JointWordLaws.lean) live first on the compact set of decreasing nonnegative sequences of mass at most one. The preceding estimate forces the missing mass, a nonnegative quantity, to have expectation zero. Every limiting law is therefore supported on unit partitions. The discrete kernel estimate also shows invariance under the corresponding power of the split–merge kernel.
3. [Uniqueness for every positive power](../../lean/Conjectures/NonpowerWordConclusions.lean) identifies every subsequential law. On unit partitions, coordinate convergence implies convergence in the [sum norm](../../lean/Conjectures/NonpowerWordNormLimit.lean).

The proof allows any finite number of generators and both signs. It identifies the distribution of one ranked list at a time. Showing that lists for distinct roots become independent needs a further argument.

## Scope and reproduction

Run `python3 scripts/verify_feray_joint_candidate.py` from the repository root with the pinned Lean toolchain. This builds and checks the import closure of the [root module](../../lean/Conjectures/JointWordMarginal.lean), audits all owned declarations and replays the kernel. It reuses the original [phase definitions](../../lean/Conjectures/NonpowerWordPhases.lean), [entropy equality](../../lean/Conjectures/NonpowerWordEntropy.lean) and [continuity lemmas](../../lean/Conjectures/NonpowerWordStability.lean).

The estimate now applies to random permutations under the finite root tests. The formal statement uses a common palette, fixed twists and a common fixed exception bound. The joint comparison is for colors. The ranked limit is marginal. Identifying the joint law, including residues, powers and separation from short counts, still requires Lean proofs. No independent mathematical review is claimed. The [complete verification of the original theorem](FORMALIZATION.md) applies to positive words in two letters.
