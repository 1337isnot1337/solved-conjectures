# Stanley’s pure O-sequence conjecture for matroids

**Partial result.** [Stanley’s conjecture](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9) asks whether the independence $h$-vector of every finite matroid counts monomials by degree in a divisor-closed family with all maximal members of one degree. We prove sufficient conditions in arbitrary rank and a finite reduction for each bound on the last nonzero h-number. The [general conjecture](https://www.proofatlas.ai/open-problems/#problem-stanley-conjecture-on-matroid-h-vectors-as-pure-o-sequences) remains open.

## Sufficiently large matroids of any fixed rank

For each fixed rank, all sufficiently large loopless matroids whose series classes have size at most three satisfy Stanley's conjecture. In particular this includes all sufficiently large loopless matroids of fixed rank whose duals are simple. The proof gives no practical size threshold.

First the [cone theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stanley-pure-o-sequence/convex-cone.md) gives a sufficient condition for a matroid h-vector to be interior to the closed cone of pure O-sequences. Next the [fixed contraction theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stanley-pure-o-sequence/fixed-contraction.md) uses this condition for the contraction by a flat whose restriction has large cogirth. It builds one actual pure order ideal by rounding with a unimodular family of profiles. The [short series argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stanley-pure-o-sequence/short-series.md) then descends through hyperplanes. See the [scope and reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stanley-pure-o-sequence/asymptotic-audit.md).

## Simultaneous 2-sums, series expansions and bounded type

The [simultaneous 2-sum theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stanley-pure-o-sequence/pointed-rank-three.md) allows every element of a loopless, coloopless matroid of rank at most three to be replaced by a matroid with a pointed pure realization. This means one coordinate's zero slice counts the deletion of the gluing element. The theorem includes arbitrary trees of 2-sums of loopless, coloopless matroids of rank at most three. See the [review and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stanley-pure-o-sequence/pointed-audit.md).

[Arbitrary series lengths on a rank-three matroid](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stanley-pure-o-sequence/weighted-rank-three.md) proves Stanley's conjecture after replacing each element of any matroid of rank at most three by a series class of any positive size. Equivalently, the dual may be any loopless rank-$`d`$ matroid with at most $d+3$ parallel classes. This extends the [earlier bound of two extra classes](https://arxiv.org/pdf/1212.3426#page=12). The final rank and corank can both be arbitrarily large.

**Simple rank-three duals.** [Yiming Liu, 22 October 2026, Theorem 1.1](https://zenodo.org/records/23569812/files/01_manuscript_signed.pdf#page=1) gives a pure order ideal for the dual of every finite simple rank-three matroid, with no bound on the ground set. This already covers the case with no repeated parallel elements before dualizing. Allowing arbitrary positive multiplicities in the parallel classes is a further condition on what the construction must handle.

**A related result for the dual construction.** [Aditya Reddy Pullagurla’s December preprint](https://zenodo.org/records/24908685/files/corank3-fibre-systems.pdf#page=1) studies duals of parallel extensions of simple rank-three matroids. It gives fibre systems for several classes, including arbitrary positive weights on at most seven points. For this construction the dual has rank three, so our condition of at most $d+3$ parallel classes covers up to six points. Pullagurla’s seven-point case goes beyond that condition.

[A finite test at bounded type](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stanley-pure-o-sequence/dual-boxes.md) gives a separate reduction. If there is a counterexample with last nonzero h-number at most $T$, some such counterexample has at most an explicit number of elements depending only on $T$. The bound is too large for direct enumeration. The proof describes the admissible weights on each fixed simplified dual by finitely generated additive monoids.

See the [source comparison, review and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stanley-pure-o-sequence/weighted-rank-three-audit.md) for both results.

## The theorem

Let $M$ have rank $`r\ge2`$. A cocircuit is the complement of a hyperplane, and cogirth is the smallest size of a cocircuit. Put $`T_b=\max_{2\le u\le b}(b+2-u)^u`$.

* Suppose $M$ has no coloops. Discard loops. If there is a probability distribution assigning each element and each proper cyclic flat strictly less than half the total weight, Stanley's conjecture holds for $M$. A cyclic flat is a flat whose restriction has no coloops. In particular, any spanning finite projective geometry suffices, as does any uniform spanning restriction of more than $`2(r-1)`$ elements.
* Cogirth at least $`4r^4T_r`$ also suffices.
* Let $F$ be a flat of rank $`2\le a\lt r`$ and put $`b=r-1`$. Suppose $`M/F`$ is laminar, meaning that its independent sets are described by cardinality bounds on a family of disjoint or nested sets. Then it suffices that the restriction to $F$ have cogirth at least $`4b^4 T_b`$. Alternatively it suffices to assign probability weights on $F$ giving each hyperplane of the restriction less than $`1/r`$ of the total.

There is no representability hypothesis on $M$. In particular, any uniform restriction of rank $`r-2\ge2`$ with more than $`r(r-3)`$ elements suffices. Take its closure. The rank-two contraction is always laminar. Neither the size of the complement nor the depth of a laminar presentation is bounded in the general theorem.

## Reading the proof

1. The [cogirth proof](cogirth.md) treats the entire ground set. It uses an exterior algebra estimate for small flats and a comparison of successive independent-set counts for large ones.
2. The [fixed-exponent lemma](hyperplane.md#a-fixed-exponent) allows contractions of different ranks to use a common exponent. This gives nested families of monomials on the flat.
3. The [flat argument](flat.md) assigns a second integer to each outside monomial. This integer determines how far its degree can increase. The argument treats direct sums of parallel extensions of uniform matroids.
4. The [laminar proof](laminar.md) handles arbitrary forests of truncations. It uses a term order in which a substitution moving a factor to an ancestor makes the term smaller. The test on disjoint subtrees supplies the simultaneous extensions needed in the flat argument.
5. The [half-weight theorem](half.md) groups exterior terms by their closures and proves the stronger constants stated above. The earlier steps give the construction with the original bounds.

## Evidence and credit

**Lean status:** none. These are written proofs with finite cross-checks. Independent AI sessions reviewed the fixed-rank, substitution, series and bounded-type arguments. A second AI worker provided an [internal review](laminar-audit.md#publication-review-15-december-2026-utc). No external refereeing. The [cogirth](cogirth-sources.md), [flat](flat-audit.md) and [laminar](laminar-audit.md) records give the source comparisons, self-checks and limitations. See the [verification guide](../../docs/verification.md#stanleys-pure-o-sequence-conjecture) for commands.

The question is due to Richard Stanley. The fixed-rank, substitution and bounded-type results are by OpenAI Codex and [Cinna Davis](https://itsdavis.com/). OpenAI Codex developed these arguments for Cinna Davis's project. The work builds on Stanley's result on matroid complexes, Mason's inequality, the layer comparisons of Wu and Peng and the rank-five work of Peng and Wu, as detailed in the source records. Please credit the original authors, [Cinna Davis](https://itsdavis.com/) and the specific proof used.

[Issue 336](https://github.com/1337isnot1337/solved-conjectures/issues/336) tracks the open problem and the research history, including [large cogirth](https://github.com/1337isnot1337/solved-conjectures/commit/9432fc7a2), [hyperplanes](https://github.com/1337isnot1337/solved-conjectures/pull/1950), [flats](https://github.com/1337isnot1337/solved-conjectures/commit/be20d553b5f243ee358820e222eb7910742a7e90), [laminar contractions](https://github.com/1337isnot1337/solved-conjectures/commit/6bee6eb20243d82fc96fea0d3f9665e4f14a348b) and [the half-weight estimate](https://github.com/1337isnot1337/solved-conjectures/commit/4e138c5828c186aa26de570868a3d8dbf06bfd23).
