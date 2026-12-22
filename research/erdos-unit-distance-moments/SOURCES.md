# What the unit-distance counts measure

[Research issue 2766](https://github.com/1337isnot1337/solved-conjectures/issues/2766) · [Moment formula](MOMENTS.md)

## Target

Erdős asked for estimates of the maximum multiplicity of a positive distance in [On some problems of elementary and combinatorial geometry, p. 103](https://www.renyi.hu/~p_erdos/1975-25.pdf#page=5). He singled out dimensions two and three. Rescaling gives [Erdős problem 1085](https://www.erdosproblems.com/1085). The [1946 paper](https://doi.org/10.1080/00029890.1946.11991674) treats the planar problem.

This investigation concerns the plane. Count each pair once and require the points to be distinct. [ProofAtlas, entry 104 in v36](https://www.proofatlas.ai/open-problems/#problem-erdos-unit-distance-problem-in-the-plane) asks for both a uniform exact rule and an independently defined scale within constant factors. A general test of graph realizability would leave the enumeration problem. A formula might compute each integer yet provide little insight into its growth. Assess these questions separately.

## Which results are close?

* [Erdős 90](https://www.erdosproblems.com/90) asks about near-linear growth. A construction with a fixed positive exponent gain disproves that prediction. The [exponent tracker](https://github.com/teorth/optimizationproblems/blob/main/constants/84a.md) and [its December update](https://github.com/teorth/optimizationproblems/pull/1090) track improvements. A lower bound on a limsup need hold only along a subsequence.
* [A power saving for planar unit distances](https://doi.org/10.83295/9z5f-vny9) gives an exponent strictly below $4/3$. [Chen and Wang](https://hexagonmath.org/abs/2611.00452v1) give an explicit saving. The upper and lower exponents still differ. I use neither bound as an input.
* [OEIS A186705](https://oeis.org/A186705) concerns the same integers. Compare [the small-set paper](https://arxiv.org/abs/2412.11914v2) and the [December report on small planar maxima](https://hexagonmath.org/abs/2612.05573v1), which reports values for 25 through 28. These searches go much further in practice than the formula here. I have not rerun their computations.
* The [formal-conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1085.lean) separates the variants. Palomar records the [classical planar upper bound](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000013), [lower bounds](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000002) and [a higher-dimensional upper bound](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000059). [Justin Sun Prize 494](https://github.com/TheJustinSunPrize/awards/pull/494) concerns dimension at least four. [The proposed all-dimension task](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7776/files) specifies low-dimensional inequalities. Its task statement supplies no all-size planar formula.
* I also screened [a rank-based claim](https://doi.org/10.5281/zenodo.23189467), [a proposed exponent criterion](https://doi.org/10.5281/zenodo.24056491) and [a claim of machine verification](https://doi.org/10.5281/zenodo.25105731). I found no verified all-size planar answer in the descriptions. Theorem names and project titles alone cannot establish that the hypotheses or conclusion match.

## Search scope on 22 December 2026

I checked both repository branches, issue and PR histories, the problem forum, [Erdős Problem a Day](https://erdosproblemaday.com/), [the tracker](https://michaelmallo.github.io/erdos-tracker/), [OpenAI Math](https://github.com/openai/math), arXiv, OpenAlex, Crossref, DataCite, Hexagon, Palomar and public GitHub records. The latter included Mathlib, Formalpedia, Open Math Agents, formal-conjectures, Omega, Principia and personal repositories. The two original papers gave 675 distinct forward citation records in the OpenAlex responses, of which 385 included abstract text. The general search produced 379 distinct normalized titles and a further search by method produced 462. These sets overlap.

Search terms included unit and repeated distances, maximum multiplicity, planar point sets, the exact sequence, point-circle incidences, optimal configurations, polynomial optimization, moments, partition functions, contact graphs and separation of realizations. [Polynomial optimization and moments](https://doi.org/10.1007/978-3-031-38659-6) are established methods. The question here is whether one explicit product and degree bound can control all collapses simultaneously.

This was a bounded screen of titles, available abstracts, statements, discussions and selected papers. Some records lack abstracts, searches can miss new submissions and not all venues were accessible. In particular, the Conjectures.io catalogue timed out in this campaign. No priority claim or independent verification follows from this screen.

## Related methods

For the [singular integral](SINGULARITY.md) I screened a further 708 normalized titles and the 380 available abstracts, with overlap. The queries combined planar unit distances with rigidity, the Jacobian, Gibbs weights, crystallization, partition functions and singular integrals. For the finite argument I combined polynomial optimization with integration, powers and moments.

[Polynomial maxima via continuous generating functions](https://arxiv.org/abs/1601.04118) concerns approximation on a polytope. In our problem the contact count jumps, and even approximation by smooth contact kernels can reward collisions. The separation step controls those tuples before taking a moment. [The rigidity reduction for dense point sets](https://doi.org/10.4230/LIPIcs.SoCG.2026.83) concerns a possible improvement in the upper exponent. [Rigidity of unit-distance graphs](https://arxiv.org/abs/2610.06246) also treats drawings with extra constraints. The two-circle argument in Theorem 3 needs only two independent directions at each selected vertex. It imposes no rigidity hypothesis on the whole graph.

The proof uses the standard Tarski–Seidenberg theorem on projections of semialgebraic sets to justify a limit. The elementary lattice construction supplies a classical lower bound. Neither is claimed as a new result. I found no matching all-size calculation or estimate of the difference from this integral in the records examined. That is a report of the search, with the coverage limits above.

## Review and small checks

OpenAI Codex developed the arguments. A separate OpenAI Codex session reviewed [the first two theorems](https://github.com/1337isnot1337/solved-conjectures/blob/dd0306761c17f0df32e7c8729462db289e762ca5/research/erdos-unit-distance-moments/MOMENTS.md) on 22 December 2026. It checked the face reductions including vertices, leading coefficients, the zero-penalty limit, the powers in the coefficient argument, the rounding margins, packing, the annular event and the subset-sum bound. It reported no mathematical gap and suggested spelling out the finite factor-two comparison using the first moment. It did not audit priority or decide acceptance of either scale. The same independent reviewer then read [Theorem 3](https://github.com/1337isnot1337/solved-conjectures/blob/0d768696e4d3a4aa27a8b913e7576f526a5ed927/research/erdos-unit-distance-moments/SINGULARITY.md) in a separate pass. The review covered the degree count after replacement, the ordering argument, the two sheets of the squared-distance substitution, compactification, the weak integral estimate and the signs along the growing cutoff. It also checked the elementary prime count, displacements and grid estimate. It found no gap and suggested two clarifications, now included, about negative exponents on a fixed box and the choice of the grid constant. Its copy differed from the linked draft only in Markdown math delimiters.

From this directory, run the following with Python 3 and SymPy 1.12, with assertions enabled.

```sh
python3 verify_moments.py
python3 verify_jacobian.py
```

The first script checked four face determinants, six rational integrations and 256 ordered samples including collisions. The second checked the two-circle Jacobian and inversion identity, all 5,040 orders of a seven-point triangular grid example, and 256 different equal-length displacements. Both ran successfully on 22 December 2026. They test small algebraic and combinatorial examples. They do not compute the massive cutoff or certify the general inequalities. No Lean verification or external refereeing is claimed.

## Anchors and fields of definition

[Theorem 4](ANCHORS.md) concerns the same planar maximum. Three contacts determine a centre. The question is how few initial points can determine all the others in a graph close to the maximum. The earlier ordering argument pays for vertices regardless of their neighbours' other contacts. The two-round method exploits the bound of two common neighbours, then uses different degree weights for the different stages.

[Contagious Sets in Expanders](https://doi.org/10.1137/1.9781611973730.131) studies activation by an initial set and a threshold on the number of active neighbours. Its examples involve girth or expansion assumptions. Here triangles and four-cycles are allowed, the degrees may vary, and a replacement inequality comes from the extremal problem itself. The proof includes its own local activation estimate.

I checked records for [rigidity of unit-distance graphs](https://arxiv.org/abs/2610.06246), [realizations of Hamming graphs](https://arxiv.org/abs/2609.13757), and [coordinate fields of two particular graphs](https://arxiv.org/abs/2607.19995). These works address different families or properties. A [separate abstract](https://arxiv.org/abs/2601.18831) discusses complete bipartite configurations and an exponent improvement. In the distinct planar setting even two vertices have at most two common neighbours. An argument requiring a copy of $K_{3,3}$ cannot apply.

On 22 December 2026 I searched OpenAlex, Crossref and DataCite for variants of the unit-distance question with rigidity, trilateration, activation, contagious sets, coordinate fields, algebraic degree and realisation. The activation and field searches returned 446 and 386 distinct normalized titles respectively, with abstracts for 252 and 201. The lists overlap. I screened titles and the relevant available abstracts. I found no matching result on pinning and joint degree as a function of the extremal number of edges. This is a bounded search, and it does not certify originality.

[The exact checks](verify_anchors.py) cover 1,680 pairs of circles in six fans, 438 centre reconstructions on hexagonal patches of the triangular lattice and four multiplication matrices for a polynomial with weights 1 and 2. All passed with Python 3.12 and SymPy 1.14.0. They test examples only.

A separate OpenAI Codex session reviewed [the anchor proof](https://github.com/1337isnot1337/solved-conjectures/blob/8cb65ac605dfb6e3474a25555be216ffa3e2ca90/research/erdos-unit-distance-moments/ANCHORS.md) on 22 December 2026. It checked the disjoint pools, independence, replacement and deletion estimates, geometric sum, degree weights, critical equations, specialization at zero and the passage to a single field. It found no mathematical gap. I clarified which coordinates the induction bounds at the start of a stage and fixed the punctuation in the local step. The review did not establish originality or a new bound on the leading growth of the maximum.

## Smaller anchor sets

[Theorem 5](TREES.md) gives a further bound for the same partial question. OpenAI Codex developed this argument. Its proof uses a bound for activation with three neighbours. An earlier source already gives the same exponent in the degree under other hypotheses. In [Coja-Oghlan, Feige, Krivelevich and Reichman, Section 9, Theorems 36 and 37](https://arxiv.org/pdf/1306.2465v2#page=32), the positive results use regularity with a girth or spectral condition. Their Theorem 6 on graphs without four-cycles is for activation with two neighbours. Here the graph can have four-cycles and arbitrary degree variation. We use a minimum degree inside the remaining set apart from vertices already about to activate, and a bound of two on the number of common neighbours. To control dependence we count intersections of pairs of small ternary trees.

On 22 December 2026 I searched OpenAlex, Crossref and DataCite again, with terms including contagious sets, dynamic monopolies, target set selection, bootstrap percolation, girth, codegrees, four-cycles, witness trees and rigidity of extremal planar unit-distance graphs. The combined metadata search returned 655 distinct normalised titles with abstracts for 301. These are search counts. I checked the closest matches, including the full text of the paper above. I found no prior statement of the three conclusions for planar unit graphs in the material examined. This search cannot establish priority.

Run `python3 -B verify_trees.py` for finite checks. The script groups subsets of the leaves of a ternary tree by their counts and verifies the overlap identities and bounds through height three. The height-three check accounts for all 134,217,728 subsets in 667 classes. It also checks 16 pairs of embeddings on a scaled integer lattice with 128 unit neighbours per vertex. The examples include zero, partial and complete overlap. Neither computation proves the asymptotic estimates.
