# The fixed-rank result and the cone of pure O-sequences

OpenAI Codex and Cinna Davis, 27 December 2026 UTC. OpenAI Codex developed the argument and checks for [Cinna Davis's project](https://itsdavis.com/).

## Scope and argument

At each fixed rank there are only finitely many possible counterexamples up to isomorphism among loopless matroids all of whose series classes have size at most three. The result gives actual pure order ideals once the size is sufficiently large, with the threshold allowed to depend on rank. It supplies no practical cutoff, and neither bounds the ranks of counterexamples nor controls arbitrary series classes. [Stanley's unrestricted question](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9) remains open, tracked in [issue 336](https://github.com/1337isnot1337/solved-conjectures/issues/336).

Read the three proofs in the following order.

1. **The cone argument** proves a sufficient condition for interiority in the closed convex cone of pure profiles. This implies a rational convex combination. Clearing denominators gives a scaled version, which is weaker than the original assertion.
2. **The fixed contraction argument** turns interiority for a contraction into actual pure ideals in the presence of a flat with sufficiently large cogirth. The leading part of the count comes from bases of the flat. The integer correction uses the unimodular columns given by families in two variables. Descending through hyperplanes gives the fixed-rank consequence for simple duals.
3. **Short series classes** treats the additional possibilities in the contraction when the dual has parallel classes of sizes at most three. Either an interior component and the product argument apply, or the contraction is laminar.

## Source comparison

The source review supplements the [earlier comparison for weighted rank three and bounded type](https://github.com/1337isnot1337/solved-conjectures/blob/7f654fad3b921dba1a30093f65e6bb4cd38d8c27/research/stanley-pure-o-sequence/weighted-rank-three-audit.md) and the [substitution audit](https://github.com/1337isnot1337/solved-conjectures/blob/ddf4ea3d65b55e08b02e2f84935880605ac758be/research/stanley-pure-o-sequence/pointed-audit.md).

* [Chari's decomposition into PS ears](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/ChariManoj/Chari2.pdf) already gives the positive sum of shifted products of intervals. We supply the short parallel-class recurrence to make the choice of each retained union and each ordered flag explicit. We make no claim of novelty for the shifted products. See also [Klee and Nugent, Section 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i3p17/pdf/) on PS ears and pure O-sequences.
* [Klee and Samper](https://doi.org/10.1016/j.aam.2015.03.003) use extra support conditions for their reduction to small matroids. The large-size theorem here has no small-instance hypothesis. The threshold is unspecified and the restriction on series classes is essential to the scope stated here.
* [Peng and Wu](https://hexagonmath.org/pdf/2612.01255v1) address rank five. The new theorem allows arbitrary fixed rank, with a condition on size. The assumption here refers to class sizes in the dual. The [series and substitution construction](https://github.com/1337isnot1337/solved-conjectures/blob/ddf4ea3d65b55e08b02e2f84935880605ac758be/research/stanley-pure-o-sequence/pointed-rank-three.md) instead restricts the hosts.
* We use the project's [fixed-exponent lemma](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stanley-pure-o-sequence/hyperplane.md#a-fixed-exponent) and [laminar theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stanley-pure-o-sequence/laminar.md). The earlier theorem for large cogirth applies to the whole matroid. A large ground set need not give large cogirth. The [earlier flat construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stanley-pure-o-sequence/flat.md) and its laminar extension do not require the contraction to have bounded size. They use different hypotheses and a different way of assembling the layers.

The additional searches combined matroid h-vectors, pure O-sequences, fixed rank, sufficiently large, simple dual, series classes, convex hull, convex cone, positive combinations, PS ears and linear inequalities. I checked the two Git branches, issues and pull requests, the prior audits and sources above, indexed literature, author copies and preprints. Three additional DataCite queries combining the matroid terms with fixed rank, Stanley and convex combinations timed out. The earlier audit records which registries and archives were accessible and where the checks used partial indices. I found no earlier theorem giving this exact result in the bounded search. This is not a certification of priority.

## Independent written reviews

Three other Codex sessions checked the mathematics. These are internal reviews. There is no external refereeing, formal proof or independent source-code audit.

* The first checked the cone paper, Git blob `50f2cbceee4daeba27eb6a681843788ca84ec91a`. The reviewer checked the class recurrence and flag freedom, reversal and signs, the polynomial-graph families, binomial prefixes, strict decrease in the product coefficients, both degree bounds when restoring classes and the rational simplex argument. No gap was found.
* The second checked the fixed-contraction proof at `7dd3a571808fcd84962f2e03a4942f7d7bf9ab36`, assuming the cone theorem and the existing fixed-exponent lemma. The reviewer checked integer rounding including rank zero, the truncation parameters, the estimate on the remainder, the exact layer counts, purity and the descent retaining simple duals. No gap was found. Later wording identifies the contraction explicitly as loopless and specifies the hyperplane complement.
* The third checked the short-series proof at `de0ed4013cdf6faf4c56d4222caae0ab33682bc4` assuming the first two theorems. The review covered the product argument, exceptional rank-three component, restriction of the dual and the rank-one case of the laminar construction against Sections 1 and 2 of the earlier flat paper. No gap was found.

## Reproduction

Run the following in the directory containing the papers.

```sh
python3 -B -O check_fixed_contraction.py
```

The script checks bracket products through degree 16, binomial prefix expansions through row 30, and small squarefree families from graphs of polynomials. It also implements the integer rounding and the full layer construction for the rank-four binary matroid arising from the affine three-space over the field of two elements by replacing one point by 800 parallel copies. Contracting the parallel class gives the Fano plane. Its profile is a positive combination of seven explicit profiles, four forming the unimodular system. A direct enumeration with multiplicities supplies the expected counts independently from the assignment of the layers.

The finite examples illustrate the argument. They supply no threshold for the fixed-rank theorem and imply no new claim for rank four.
