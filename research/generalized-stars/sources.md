# Source, scope and checks

## Question and earlier work

M. Bucić, N. Draganić, B. Sudakov and T. Tran, [*Unavoidable hypergraphs*](https://doi.org/10.1016/j.jctb.2021.06.010), J. Combin. Theory Ser. B **151** (2021), 307–338. See [the recursive definition](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=4) and [Question 6.4](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28), also [arXiv v2](https://arxiv.org/pdf/2011.12944v2#page=21). The paper treats the three-uniform order in Theorem 5.1 and uses four-uniform stars with selected branching numbers. The authors indicate that they expect the methods to extend to arbitrary degrees in four. I found no general four- or five-uniform answer there.

A single branching level is a sunflower with prescribed kernel size. See [Bradač, Bucić and Sudakov](https://doi.org/10.1090/proc/16160) for the general sunflower theorem. Also see the [later work on the Duke–Erdős problem](https://arxiv.org/abs/2511.17142). Those results do not prescribe several branching levels at once. The multiple-level results here are proposed by the Codex research effort in [Cinna Davis's project](https://itsdavis.com/). The sampling argument builds on that of the [dense-range proof](https://github.com/1337isnot1337/solved-conjectures/blob/80a62cecf1eb93480ab620aeabe184eb179686bb/research/unavoidable-hypergraphs/embedding.md). The [earlier use of entropy vectors](https://github.com/1337isnot1337/solved-conjectures/blob/80a62cecf1eb93480ab620aeabe184eb179686bb/research/unavoidable-hypergraphs/entropy.md) was for the optimal pattern problem.

## Bounded earlier-resolution check, 12 December 2026

The [source search on the same paper](https://github.com/1337isnot1337/solved-conjectures/blob/80a62cecf1eb93480ab620aeabe184eb179686bb/research/unavoidable-hypergraphs/sources.md) includes author publication lists and the venue checks for both spellings of generalized stars. I extended it with the question number, generalized and generalised stars, forbidden intersections, nested sunflowers and Turán numbers of higher-uniformity stars. See the [scope record](https://github.com/1337isnot1337/solved-conjectures/issues/1815#issuecomment-7655053679).

* I checked both branch catalogues, open and closed issues and PRs, and searched GitHub, the Omega tracker, Principia Math, formal-conjectures, Mathlib, the AI result registries, OpenAI's collection and the graph theory repositories. The work on unavoidable hypergraphs in the dense, intermediate and near-complete ranges concerns the largest size over patterns. The decomposition problem asks for isomorphic pieces across a prescribed list of hosts.
* The DataCite searches covering Zenodo, figshare, ResearchGate and Valency yielded the paper and unrelated work on hypergraph regularity. I checked Hexagon, Palomar, the Justin Sun Prize repository, recent arXiv work, indexed forum and social searches and the Wikipedia list. I did not identify a numbered Erdős problem for this exact statement.
* OpenCitations gave the two sunflower papers above. The Semantic Scholar arXiv query returned the related work on [graphs](https://arxiv.org/abs/1912.04889). OpenAlex rate-limited the forward query. Some forum pages and social posts are unindexed or inaccessible. This was a bounded search. I found no earlier resolution of these multiple-level results.

## Author checks

I checked the treatment of orders that vary from path to path, including the first level with only two children. I also checked that the entropy lower bound permits a zero limiting conditional entropy and that the stabilization proof preserves **all** target identities in the first t positions. The polynomial construction counts all distinct words of evaluations, with the correct rank even for a constant polynomial. In the small cases the normalized inequalities use a strictly positive slack before the rates are increased. The solver is asked about the entire continuous parameter region after that increase.

Run here with Python and the pinned solvers.

```sh
python3 examples.py
python3 -m pip install z3-solver==5.5.0.0 cvc5==1.5.0
python3 order.py z3
python3 order.py cvc5
```

The [examples](examples.py) compared the finite formula with a separate enumeration of nonincreasing conditional bounds for 108 inputs in four and 324 in five. The four-uniform short list was checked as well. There were 124 checks on polynomial systems over the field of five elements.

The [order checker](order.py) returned `unsat` in each case on homelab with each solver.

| Uniformity | Nonempty sets of active splits | Choices of blocks over all cases | Trial orders over all cases |
| --- | --- | --- | --- |
| 4 | 7 | 80 | 74 |
| 5 | 15 | 452 | 540 |

The solvers share the enumeration, normalization and relabelling and use different expressions for the elementary squares and the failed interval constraints. cvc5 enables proof production and internal proof checking. No independent mathematical review, external refereeing or Lean verification is claimed.

### Large products

The [argument for all uniformities at large products](large.md) uses the Frankl–Katona intersection lemma as stated in [Bradač, Bucić and Sudakov, Proposition 6](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=7). Our application allows a range of sizes. I checked the ordering when only one coordinate in the selected set has small full conditional support and when the last split is at the penultimate level. In extending a minimal safe set, one of its positions is specified freely. The stronger bound on the final position pays for the loss.

Run `python3 large_check.py`. The [direct checks](large_check.py) verified 9,865 instances of the set selection conclusion on union-closed families with up to four points and 82,251 extension inequalities through uniformity 40. The script compared the estimates with the lower construction in the small-uniformity formula on 4,141 degree lists with specified n in uniformities three through seven. In 3,063 cases the new upper and lower bounds coincide at the level of the monomials. These are sample and arithmetic checks of a written proof.

The [consecutive-split proof](adjacent.md) also uses Frankl–Katona. I checked the equality case when the last block has size one more than the first. In the final selection the interval must allow both possible sizes. The argument reserves a specified coordinate outside the selected set.

## Further results in arbitrary uniformity, 26 December 2026

The [recursive bound](chains.md), [two consecutive splits](adjacent-entropy.md) and [successive suffixes](suffix-entropy.md) use the reduction and the lower constructions of [PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920). The selection argument uses the Frankl–Katona lemma in [Bradač, Bucić and Sudakov, Proposition 6](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=7). The [common-index construction](common-index.md) generalizes one of the [six-uniform lower bounds](six.md#three-constructions). That note credits the earlier archive and describes the new upper-bound verification.

A bounded check of the issue and pull requests, the paper posing Question 6.4 and the literature on generalized stars and sunflowers found no resolution of that question for all degree lists. The four notes give proofs and reproduction commands. Clear1nsight used OpenAI Codex for the arguments, implementation and tests. A separate Codex review checked the recursive estimates, the two entropy arguments and the strict lower-bound examples. Human review is pending.

The [Lean verification of successive suffixes](suffix-entropy.md#lean-verification) includes the Frankl–Katona lemma and the finite-field lower construction of [the earlier argument](small.md#proof-of-every-lower-bound). It uses Mathlib's Vandermonde matrix and Bertrand theorems. The [finite hypergraph reduction](direct.md) formalizes both directions of the [earlier equivalence](reduction.md#a-finite-reduction) with explicit constants. It replaces sampling and pruning by a greedy choice of disjoint child subtrees. Its separate lower bound counts the internal vertices in a continuation and uses a maximal code. The [block and clique results](link-equality.md) apply the exchange argument of [Kirsch and Radcliffe, Lemma 44](https://arxiv.org/pdf/2207.02336v2#page=15) and track deficient links. [An earlier manuscript by Blake Stone](https://github.com/blakestone-x/math/blob/59969600592d72c8e378f74ed107ed6e1c4cd407/Combinatorics/Kirsch-Nir-Conjecture24-Kirsch-Radcliffe-Problem2-Localized-Hypergraph-Equality-20261225/manuscript.md#L118-L135) gives both zero-deficit clique classifications and a counterexample at equal ranks. The [rounded bound](rounded.md) applies [Chao and Dong's proof of the Gan–Loh–Sudakov conjecture](https://arxiv.org/pdf/2201.05181v2#page=1) inside each link. The [all-remainder proof](residues.md) uses the singleton equality case of [Zhao and Peng, Lemma 2.10](https://arxiv.org/pdf/2608.25746v1#page=10) and extends the exchange argument to two block sizes.

The [higher-rank argument](ranks.md) adapts [Chakraborti and Loh's covering count](https://arxiv.org/pdf/1909.04873v2#page=7). The [general attainment criterion](asymptotic.md) and [finite minimization for pair supports](pairs.md) use [Glock, Kühn, Lo and Osthus](https://arxiv.org/pdf/1611.06827v3#page=3). At the packing endpoint [Caro and Yuster](https://math.haifa.ac.il/raphy/papers/pack.pdf#page=2) give the large-order answer. These are partial results on [Kirsch and Radcliffe, Problem 1(a)](https://arxiv.org/pdf/2207.02336v2#page=19), with a specific degree range. See also [Hou and Zhao](https://arxiv.org/pdf/2606.02110#page=3) for power norms of degrees and Steiner systems. No priority is claimed. The eventual minimization and design existence applications are written arguments. Separate Codex reviews checked realization, parity, recovery of the exceptional vertices and the scope of the cited results.

The [sharp vertex degree range](sharp.md) compares two thresholds. The cost of a new clique in one link comes from the colex shadow calculation in [Kirsch and Radcliffe, Theorem 21 and Corollary 22](https://arxiv.org/pdf/2207.02336v2#page=7). Applying the [support bound](ranks.md) one point above the target and discarding oversized components yields the exact rounded count for all remainders under the two width conditions. The binomial lower endpoint addresses the vertex case of Problem 1(a) in this range. The upper endpoint and the classification for intermediate caps allow larger degrees. Clear1nsight used OpenAI Codex for the argument, Lean proofs and checks. Human review is pending.

For [four-cliques in triple systems](four.md), the cap $`6=\binom42`$ gives an instance of [Kirsch and Radcliffe, Problem 1(a)](https://arxiv.org/pdf/2207.02336v2#page=19) beyond the support criterion. The argument counts the triples shared by three or four cliques at a vertex and uses the [all-remainder criterion](residues.md) at equality for cap six. Clear1nsight used OpenAI Codex for the argument, formalization and checks. Lean covers the exact counts and all equality cases at six and seven, both endpoints of the degree range and a [nine-vertex example](StarSevenExample.lean). For the [classification at seven](four.md#equality-at-cap-seven), the [incidence count](StarSevenIncidence.lean) and [disjoint groups of cliques](StarSevenGrouping.lean) force the exceptional family whenever at least five points remain after removing the complete blocks.

The [finite reduction at the binomial vertex cap](vertex.md) uses the local shadow bound and the complete-block argument in [Kirsch and Radcliffe, Theorems 21 and 47](https://arxiv.org/pdf/2207.02336v2#page=16). Subtracting the incidences of one extra clique gives the threshold for the exact recurrence. The proof formalizes the binomial equality case from Mathlib’s Kruskal–Katona theorem. Clear1nsight used OpenAI Codex for the written argument and Lean proofs. No priority is claimed.

The [greedy interval bound](intervals.md) uses the conditional support reduction of [PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920). The [earlier order test](order.py) labels coordinates by greatest increment to reduce symmetry. Choosing by least maximum conditional support instead bounds the number of choices throughout the obstructed interval. The matching lower bound for maximal final degree uses the existing [direct construction](direct.md#a-direct-construction-using-all-the-descendants). Clear1nsight used OpenAI Codex for the argument, Lean proofs and checks. Human review is pending.

The [arbitrary first degree theorem](first.md) starts the [greedy order](intervals.md) separately at each coordinate and combines the resulting support bounds using a minimal closed set. Its marked terms specialize [formula (1)](small.md#the-formula) from [PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920). A [common index](StarFirstLower.lean) realizes those counts exactly, with the same private alphabet at each marked coordinate. See also the [construction with unequal alphabets](common-index.md). Clear1nsight used OpenAI Codex for the argument, Lean proofs and checks. Human review is pending.

The [verifier](verify_suffix.sh) compiles 118 modules on Lean 4.35.0 with warnings treated as errors, checks 86 statements, audits 360 theorems and replays the modules with `leanchecker`. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Trailing levels of degree one

The [linear stabilization and two-split bounds](trailing.md) use the [conditional support reduction](reduction.md), [transfer between ranks](stability.md) and [selection fact](large.md#a-set-selection-fact) of [PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920). The selection fact uses Frankl–Katona as stated in [Bradač, Bucić and Sudakov, Proposition 6](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=7). The greedy cover argument combines that selection fact with repeated tests on the complement of a safe set. The matching lower bound uses the [earlier simplification](common-index.md#strict-improvement-over-the-polynomial-formula) of the [polynomial construction](small.md). The [recursive bound](chains.md) already covers the separated range in the theorem.

Clear1nsight used OpenAI Codex for the proof and [finite checks](trailing_check.py). A separate Codex review identified the first-level exception to the threshold and suggested the exact two-split counts with compatible alphabets. These are written partial results on [Question 6.4](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28). The exact equalities apply to the relation maximum, while the Turán numbers are determined up to factors depending on the uniformity.
