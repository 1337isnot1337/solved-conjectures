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
