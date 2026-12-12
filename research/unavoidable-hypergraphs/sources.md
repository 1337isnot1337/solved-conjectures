# Sources and audit for the dense unavoidable hypergraph theorem

## Exact question and attribution

[Bucić, Draganić, Sudakov and Tran, *Unavoidable hypergraphs*](https://doi.org/10.1016/j.jctb.2021.06.010), Journal of Combinatorial Theory, Series B **151** (2021), 307–338, state Conjecture 6.2 on [page 334](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28). The same number appears on [page 21 of arXiv v2](https://arxiv.org/pdf/2011.12944v2#page=21). They trace Question 6.1 to Chung and Erdős in 1983. Their introduction and Section 5 describe the earlier low-uniformity work, including [Chung and Erdős on triples](https://users.renyi.hu/~p_erdos/1987-23.pdf). Theorem 1.1 of Bucić and coauthors treats uniformity four. Their appendix treats a range very close to full density in higher uniformities.

The [theorem here](README.md) gives the full two-sided estimate of Conjecture 6.2, including the transition between the two terms, in every fixed uniformity. The new content is the general lower bound beyond those previously handled cases. The shape is the authors' proposed union of generalized stars, with integer rounding and constant factors in the branching numbers. The upper bound follows their examples. The ordering argument for supermodular functions, the conditioning estimates with constant loss and the tree embedding are the proposed proof in [Cinna Davis's](https://itsdavis.com/) research project with Codex. The work arose in [issue 1721](https://github.com/1337isnot1337/solved-conjectures/issues/1721), which concerns a different quantifier. There one may tailor the common piece to a specified list of hosts. Here a single pattern must work in every host, and there is no decomposition in the statement.

## Search for earlier resolutions, 12 December 2026

I checked the journal and preprint statements and the publication lists of [Bucić](https://sites.google.com/princeton.edu/matija-bucic/research), [Draganić](https://sites.google.com/view/draganic/publications), [Sudakov](https://www.math.ethz.ch/~sudakovb/papers.html) and [Tran](https://tuaentran.wixsite.com/homepage/research). I searched by article title, authors, identifiers, statement number, generalized and generalised stars, unavoidable r-graphs and minimising Turán numbers. The direct arXiv query for the title returned the source. The graph-only [universal and unavoidable graphs](https://arxiv.org/abs/1912.04889) does not treat the higher uniformities. Both OpenCitations matches, [Bradač, Bucić and Sudakov](https://doi.org/10.1090/proc/16160) and [the later Duke–Erdős paper](https://arxiv.org/abs/2511.17142), study a prescribed sunflower. The former resolves the separate Conjecture 6.3.

I checked both repository branches and issue and PR matches including closed records. The use of a three-uniform theorem in [the earlier Ulam work](https://github.com/1337isnot1337/solved-conjectures/pull/1519) is a dependency. The same terminology in [Erdős problem 593](https://www.erdosproblems.com/593) concerns uncountable chromatic number.

The bounded venue search included DataCite (Zenodo, figshare, ResearchGate and Valency), Hexagon, Palomar, GitHub repository, issue and PR searches, Omega problem records and tracker, Principia Math, formal-conjectures, the Mathlib index, Lee Marshall's results and releases, Justin Sun Prize submissions and the AI-repository indices in the [related audit](https://github.com/1337isnot1337/solved-conjectures/blob/5665a5ee335ce1d80449e6a3a7a84dab2af68403/research/ulam-triple-decompositions/odd/sources.md). I also checked OpenAI's index, mathdiscoveries, the Wikipedia list and indexed web searches. No matching prior solution surfaced. This search has limits. OpenAlex rate-limited the forward query, Semantic Scholar returned one record by arXiv ID and no usable DOI list, and web indexing of social media and other repositories is incomplete. There was no corresponding numbered Erdős problem identified for a dedicated per-number report.

## Argument checks

* An increment represents the log of n times a **point** probability. It is evaluated at the edge being sampled. The conditional probability inequality holds outside a set of small probability for each pair of conditioning sets. It need not hold pointwise everywhere. The union bound uses a number of events depending only on r.
* The quadratic correction in the [embedding](embedding.md) is bounded in log units. The normalization is undone using the bounded increments of W, so it does not introduce a logarithmic factor.
* The [ordering proof](ordering.md) uses the total weight to rule out a bad interval even at the penultimate position. At that endpoint the extra unit comes from the choice of the first position or from the earliest positive score.
* The trimming step retains a positive proportion for every surviving prefix. Sampling independently down sibling subtrees is legitimate even if their labels happen to agree. The count of competing labels depends on the depth of the split and the level of the repeated label. Removing entire bad paths and pruning the tree preserves a regular subtree.
* The clique, component, cover and random-host bounds all apply to the same unavoidable pattern. The last uses the polynomial gap to full density.

The [supplemental test](check.py) checks the interval inequalities using integer arithmetic. Run `python3 check.py` here. It exhausts monotone supermodular integer tables with empty weight zero and with (ground-set size, total weight) equal to (2,12), (3,9) or (4,3). It also tests deterministic mixtures of convex functions of intersection sizes through dimension ten. Across the sampled parameter values it checks 33,676 orders, exercising every case of the ordering algorithm. These finite tests are separate from the proof for arbitrary real weights and uniformities.

Written proof with author checks. No independent mathematical review, external refereeing or Lean verification.

## Supplement on Question 6.1

The [one-centre construction](sparse.md) gives an additional bound below the dense regime. It addresses part of the interval immediately below the one in Conjecture 6.2 and is tracked in [issue 1815](https://github.com/1337isnot1337/solved-conjectures/issues/1815). The comparison point is [Theorem 1.1(ii)](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=2) of the same paper in uniformity four, where two different bounds compete. The supplement concerns uniformity seven and higher. Its common tree is fixed before seeing the host. A single shared vertex and a bound on each component give the matching upper bound, using the dense proof at the endpoint. This supplements the dense theorem on the same page.

The argument arose from the simultaneous decomposition problem in [issue 1721](https://github.com/1337isnot1337/solved-conjectures/issues/1721). A consecutive run of large scores forces a lower bound on the weight accumulated through that run. The new step here is to count both exceptional positions and positions with a large increment over the chosen centre. Either one can fit them all in a single block or the total available weight rules out a violation on any single step. A nonpositive score is resolved in favour of a nonexceptional position while possible. This last choice matters in the count.

Run `python3 sparse_check.py` for the [additional exact tests](sparse_check.py). In 3,578 orders they verify all intervals of the proposed order on a family of sums of convex functions, including examples with a prescribed collection of terminal increments equal to one. The tests are supplemental to the proof for real weights.

I repeated the branch and issue comparison, checked the primary text of Question 6.1 and its neighbouring remarks, and refreshed the title, DOI, author, sparse-range and minimum Turán number searches. The direct arXiv query returned the source. The exact-title DataCite query found two records of the source and a regularity paper. I found no prior determination in the stated range in those checks or the GitHub, Palomar and Hexagon results. The venue search and its limitations above apply, including rate limits on the refreshed OpenAlex and Semantic Scholar queries. No independent mathematical review or Lean verification.

## Full adjacent interval in sufficiently large fixed uniformity

The [interval theorem](interval.md) addresses the same Question 6.1. I checked the previous statement and references again on 12 December, including the Chung–Erdős paper, the final 2021 article, its preprint and subsequent work under the terms unavoidable hypergraphs, sparse regimes, minimum Turán numbers and higher uniformities. Both branch catalogues and the matching issue and PR records contain the shorter interval here and applications to simultaneous decompositions. I found no earlier statement of these two turning points in general uniformity. The bounded search limitations above still apply.

In the [upper bound](interval-upper.md), a common centre is ordered first. The choices of embedding into the pair hosts can differ. The dependence between positions established using the matching is a property of the ordered edges of the fixed pattern, hence survives those different embeddings. For the lower bound, the first positions are not prescribed. Even the profile proportional to the positive part of the number of chosen positions among the first $`q-1`$ minus one illustrates the distinction. With total two, starting the two-position case inside this support leaves only two outside positions of sufficiently small increment over that pair. Taking the two omitted positions first allows every remaining position. The [closure proof](interval-ends.md) guarantees an eligible start.

The [selection argument](interval-select.md) shortens the tree construction from [the first version](https://github.com/1337isnot1337/solved-conjectures/blob/12c90d8df4224dae215db85b4c4c53d958bbdf2d/research/unavoidable-hypergraphs/interval-order.md) and improves the cutoff to $`r\ge16`$. The delicate case is four low positions. If one is used in the middle block, the witness forcing that choice already accounts for more than two thirds of a unit outside the three terminal positions. The same weight cannot be spent again to violate a terminal bound.

Run `python3 interval_check.py` for [exact calculations](interval_check.py) with both transitions, their midpoint and both density endpoints at q equal to 15, 16, 17, 20, 24 and 36. The program checks every interval of 653 orders. It finds starting positions by direct search and tests choices of the middle and final positions. Specific examples force the second trial block and the four-low-position witness. The examples are positive sums of convex functions of intersection sizes scaled to the required total, excluding profiles violating the increment cap. The analytic argument covers all admissible profiles. No independent review, refereeing or Lean verification.

## First growing interval and the full five-uniform order

I checked [Question 6.1](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=27), the discussion of the first intervals, the [four-uniform argument in Section 4](https://arxiv.org/pdf/2011.12944v2#page=8) and [Theorem A.3](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=30). The [sunflower bound](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=3) directly supplies the first-interval lower bound. The upper bound there must control every pattern. The [even-uniform argument](first.md) uses a product host. It fails for four-sets exactly when reaching the first polynomial dimension leaves no further position in that half. The two embeddings used to bound the number of first k vertices and the number of extensions of each such tuple are allowed to differ.

For [five-sets](five.md) both terms from the first interval and the middle order are forced at their common endpoint. At the upper endpoint of the middle order the two branching rates each equal one third. Above the dense power range the proof cites the earlier large-partite-system theorem and [Question 6.5 as answered here](https://github.com/1337isnot1337/solved-conjectures/blob/d6882b7c09c4ad837bcdcacd22d200387345ec0c/research/unavoidable-near-complete/README.md).

In addition to the venue checks above I searched for the first nonconstant range, the even case, five-uniform and six-uniform unavoidable hypergraphs, minimum Turán numbers and generalized stars on 12 December 2026. I checked the two branch catalogues, issue and PR matches, and later work on sunflowers and universality. I found no prior answer to these new ranges. The published four-uniform result and the theorem on prescribed sunflowers are dependencies. The general Question 6.1 in every density and uniformity remains open here.

Run `python3 first_check.py` for [finite checks](first_check.py). The program checks every allocation of the positions to two halves for k from two through nine, detecting the exception at two. It also tests every interval of 11,090 five-position orders on sums of two convex functions of intersection sizes, including all three first-position cases and both ways to choose the final pair. The tests are supplementary. No independent review or Lean verification.

## Entropy formula

The [growth exponent](entropy.md) addresses the same Question 6.1 over all densities. I also checked the 12 December search for the broader problem using entropy, entropy cones, growth exponents, unavoidable hypergraphs and conditional degrees, with the source, publication lists, OpenCitations, arXiv, DataCite, GitHub, AI registries and venue checks discussed above. The same limitations on citation services apply.

Entropy bounds on the size of a relation with degree constraints and sharpness by entropy constructions are established tools in database theory. See [Abo Khamis, Ngo and Suciu](https://arxiv.org/abs/1612.02503). The new application here requires a common pattern across hosts. The lower bound uses an edge subset witnessing failure for every possible permutation at once. In the opposite direction, simultaneous embeddings into any finite list of hosts constrain the same sequence of prefix counts on the same class of ordered pattern edges. Compactness is used only after passing to a limit for that fixed list.

Every estimate for a rational type uses its distribution and alphabet fixed as n grows. The closed set of almost-entropic vectors enters through approximation with strict entropy margins. There is no claimed effective rate of convergence uniform over the alphabet sizes, or reduction of the optimization to a finite linear program.

Run `python3 entropy_check.py` for [finite tests of the type construction](entropy_check.py). All binary joint types on three coordinates at length four and four coordinates at length three were tested. The 330 and 816 types give 30,072 coordinate and conditioning-set checks against exact ratios of integer products. No numerical evaluation of the entropy cone enters the analytic proof. No independent or Lean review.

## Full six-uniform order

The same source and venue checks as for the first growing interval include the six-uniform case. The new [intermediate range](six.md) goes beyond the earlier bounds from sunflower Turán numbers. I found no matching earlier formula. The endpoint $`n^4`$ gives order $`n^{1/3}`$, not the $`n^{1/2}`$ that the two-transition expression for large r would predict. The two new hosts in the common-pair case are a product of two dimension-two systems and a system of labelled triples with a common group and modular sum zero. Their embeddings can differ. The order on the pattern, including the two common vertices, is the same for both. The upper transition $`d=8/19`$ also gives $`6u=4/5`$ in the lower bound.

For the six-position lemma run the [two encodings](six_order.py) from this directory in a Python environment with the packages below.

```sh
python3 -m pip install z3-solver==5.5.0.0 cvc5==1.5.0
python3 six_order.py z3
python3 six_order.py cvc5
```

Both returned `180 unsat` on 12 December 2026. They share the constraints defining the weight function and the symmetry rule. The negated order tests are encoded separately. Each is over all real weights and all real s in the interval, with strict violations and no discretization. cvc5 runs with internal proof production and checking enabled. This is a computer-assisted step in the proof of the six-uniform lower bound. There is no independent mathematical review or Lean verification.

## Adjacent interval in intermediate uniformities

The [additional argument](middle.md) for the same Question 6.1 lowers the cutoff from sixteen to eleven, including the first phase in ten as well. No extra conjecture is counted. The [selection lemma](middle-tail.md) distinguishes one of five possible terminal positions. The remaining weight bound for four candidates is smaller, because a single large interaction could otherwise prevent the distinguished point from going first. The [four-set case](middle-heavy.md) reserves the points not already chosen before counting the remaining weight. The primary sources, branch and venue checks for this interval above apply.

Run `python3 middle_check.py` for [exact arithmetic checks](middle_check.py). The counts of possible middle and terminal parameters tested are 26, 35, 36, 39 and 51 as N runs from nine to thirteen. The tests include the [eight-position bounds](eight.md), the exceptional four-set inequalities and every embedding inequality in 1,914 sample orders on sums of convex functions of intersection sizes. The latter search selects blocks directly from the sufficient conditions, separately from the existence proof. It includes the first transition in uniformity eight and both in uniformities nine through fifteen. The intermediate construction through uniformity eleven is analytic. There is no independent mathematical review or Lean verification.

## Seven positions after the initial block

The [shorter middle block](seven.md) extends the same interval theorem to uniformity ten and the first phase in nine. It requires two computer-assisted steps. I checked that the two arc configurations are exhaustive, that the excluded terminal points cannot be witnesses for the initial failure and that a trial leaving two offending points can be replaced by the complement of a five-set if needed. The two checks involve different partitions of seven points.

Run the [seven-position checker](seven_order.py) with the same exact versions as the six-uniform supplement.

```sh
python3 seven_order.py z3
python3 seven_order.py cvc5
```

Both solvers reported `210 unsat` in each of the two initial and two terminal cases. Both encode all real-valued supermodular profiles under the respective hypotheses. They use the same arc cases and different expressions for the two blocks and their prefixes. cvc5 additionally produces and checks its proofs internally. The new ranges are part of the same Question 6.1 with the same bounded source search. No independent review or Lean verification.

## Six positions after the initial block

The [next construction](six-after.md) is analytic. It completes the second phase and the rest in uniformity nine, and handles the first phase in eight. The first phase in nine still uses the preceding computer-assisted argument. This is distinct from the [six-uniform theorem](six.md). I checked the small intersection in the initial pair argument and the exchange in the four-candidate case. The latter needs the individual full increments of both moved points for the bound at p, but their joint increment only on sets avoiding p for the two final points. The tests above include those uniformities. The same source search, scope and review limitations apply.

## Seven-uniform order and the full adjacent interval

The [seven-uniform transition table](uniform-seven.md) and the [completion in uniformity eight](eight-finish.md) continue the same [Question 6.1](https://github.com/1337isnot1337/solved-conjectures/issues/1815#issuecomment-7654249527). The preceding primary and alternative-name checks apply. I repeated the bounded search for these uniformities, the intermediate edge counts, the sunflower centre of size three and possible consequences of the general extremal theorem. The published sunflower lower bound continues to the first new transition. The first phase of the higher-uniformity formula fails in uniformity seven, where the [restrictions on triples](seven-first.md) save a power. I found no earlier determination of these orders. The proof for the last two phases in eight also uses the [starting pair lemma](seven-start.md) with no assumption on the individual increment cap.

For the seven-uniform upper bound I checked that each group of edges can be split by positions in all three embeddings at once. The earlier-neighbour order is fixed on the pattern. Once the first two positions are common, a vertex in position three or four determines the first four up to bounded choice in the sum-zero case with last special position four. For the lower bounds I checked the terminal placeholders in [the four-point reduction](seven-finish.md), the conditioning in the path case of the initial pair lemma and the small outside increments in the [six-point closure](eight-finish.md). The [arithmetic script](branch_check.py) checks 15 seven-uniform parameters, five eight-uniform parameters and all interval inequalities for 547 and 279 sample orders respectively.

Run the following with the exact solver versions given above.

```sh
python3 branch_check.py
python3 seven_start.py z3
python3 seven_start.py cvc5
python3 seven_finish.py z3
python3 seven_finish.py cvc5
python3 eight_pair.py z3
python3 eight_pair.py cvc5
```

The counterexample searches are over **all real weights** subject to the stated hypotheses. The [starting pair checker](seven_start.py) tests 21 pairs in each of the disjoint-cycle and path cases. The [last phases in seven](seven_finish.py) test 198, 690, 60 and 180 orders in the four-point, five-point, pair and singleton cases respectively. The [pair in eight](eight_pair.py) tests 180 orders. Both solvers must report `unsat` in each case. The scripts share reductions and symmetry choices. cvc5 also checks proofs internally. These are computer-assisted supplements. No independent mathematical review or Lean verification is claimed.

## Ordered prefix bounds for the middle interval in uniformity eight

The [continuation of Question 6.1](https://github.com/1337isnot1337/solved-conjectures/issues/1815#issuecomment-7656732067) concerns the gap between the first and adjacent intervals. The source and venue checks above apply. I repeated the search by title, author names, eight-uniform unavoidable hypergraphs, middle densities and the equivalent Turán-number formulation. The earlier seven-uniform transition and the eight-uniform adjacent range are distinct. I found no prior matching estimate in this bounded search.

The [prefix lemma](prefix.md) uses polynomial interpolation independently on successive digits. The shortest-path argument accounts for all the bounds in the same part of the pattern. For the [upper estimate](eight-upper.md) I checked the possible ties when two systems each occupy four positions, and the two thresholds where the active triple test changes. The proof is written out. As a cross-check, run `python3 eight_upper.py` from this directory with Z3 as above. It checks legality of the tests and rules out an excessive rate sum, allowing any one of 560 block placements across the nine tests in the first range and 280 placements across the five tests in each of the other two ranges. All six counterexample searches returned `unsat`. No independent mathematical review or Lean verification is claimed.
