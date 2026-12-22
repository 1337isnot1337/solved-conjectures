# Source and proof audit for the two-summand theorem

[Overview](README.md) · [Proof](SUMSETS.md) · [Exact checks](check_sumsets.py)

**14 December 2026.** Written argument by OpenAI Codex, worker 6 of batch `687c9c5bbd` for Cinna Davis's collection. Author checks only. There has been no independent mathematical review or external refereeing. The theorem and both examples have since been [proved in Lean](FORMALIZATION.md). The [owner's temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits publication with that disclosure.

## Target

[Erdős, Mathematica Balkanica 4 (1974), printed page 204, Problem 4.33.7](https://users.renyi.hu/~p_erdos/1974-27.pdf#page=8) asks for a positive-measure set avoiding every similar copy of a prescribed infinite real set. This is [Erdős 120](https://www.erdosproblems.com/120) and [ProofAtlas importance rank 500](https://www.proofatlas.ai/open-problems/#problem-erd-s-similarity-conjecture) in [v36, correction 5](https://www.proofatlas.ai/data/open-problems/top500-v36-status-5.json) on 13 December. The list specifies positive dilations. The proof covers both signs under the two-summand hypothesis. The general case remains open here. The [original campaign](https://github.com/1337isnot1337/solved-conjectures/tree/1f2c09f7/research/erdos-similarity) considers exceptional dilations and warns that their known thinness properties alone may not permit a finite intersection argument.

## What the theorem adds

The closest comparison is [Mora Cuellar, Iosevich, Kulkarni, Rojas Aravena and Yavicoli, arXiv:2607.03584v2, Theorems 1–3 and Corollaries 5–7](https://arxiv.org/pdf/2607.03584v2). Theorem 2 treats an arbitrary infinite second summand when the first has a lacunary subsequence with negative logarithms of size $`O(n)`$. Such a subsequence gives the blocks used here. Indeed its first $`m`$ values have minimum gap at least the last value times a fixed positive constant. The other criteria there can make use of both counting functions. The current theorem allows the second one to grow as slowly as desired while still permitting faster decay in the first set.

For a concrete comparison take
```math
X=\{1/n!:n\ge1\},\qquad Y=\{2^{-2^j}:j\ge1\}.
```
At threshold $`e^{-W}`$ there are $`O(W/\log W)`$ points of $`X`$ and $`O(\log W)`$ points of $`Y`$ above threshold. The factorial estimate follows already from $`n!\ge(n/2)^{\lfloor n/2\rfloor}`$. The packing counts at that separation have the same upper bounds, since all smaller values lie in one interval shorter than the threshold. Hence the counting product divided by $`W`$ stays bounded. So does the expression for the packing criterion in Theorem 3 in either order, since it is at most the product of the packing count for one set and the lacunary count for the other, divided by $`W`$. Neither sequence has the subsequence in Theorem 2. This compares the criteria on these two summands. The present theorem treats this example and allows arbitrarily faster decay in $`Y`$.

The proof uses a small periodic hole, as in [Kulkarni and Mora Cuéllar, Lemma 2.3](https://arxiv.org/pdf/2611.15734v1), and finite tests for a continuum of dilations, as in the [geometric case](https://arxiv.org/pdf/2611.02454v1). Here the random frequency is an integer combination of reciprocal offsets. Its matrix of phases is shared among all coarse cells, allowing a new comparison between the two costs. No Fourier decay, logarithmic gap estimate for the tiny offsets, or tree construction is needed.

## Bounded search

The [claim](https://github.com/1337isnot1337/solved-conjectures/issues/532#issuecomment-7717209029) and [first argument](https://github.com/1337isnot1337/solved-conjectures/issues/532#issuecomment-7717392078) record the handoff. I checked the two permanent branches, issue and PR records, the [survey](https://arxiv.org/abs/2412.11062), cited work and forward records from OpenAlex and Semantic Scholar for the survey and the two-summand paper, and the [problem discussion](https://www.erdosproblems.com/forum/thread/120). Searches included measure universality, affine avoidance, two-fold sumsets, arbitrary summands, reciprocal factorials, growing logarithmic gaps, the authors and the paper identifiers.

* The [general preprint from 2020](https://arxiv.org/abs/2001.02395) was withdrawn. [Yip](https://arxiv.org/abs/2611.14056) resolves a version for unbounded sets. The [OpenAI geometric case](https://github.com/openai/math/tree/main/preprints/The-geometric-case-of-the-Erdos-similarity-conjecture-October-5-2026), [Jiang and Xi](https://arxiv.org/abs/2610.11449), [Kovač](https://hexagonmath.org/pdf/2610.00176v1), [growing gap work](https://doi.org/10.5281/zenodo.24993951) and [late-window results](https://aixiv.online/abs/2610.01475) impose shape or gap conditions absent from the second summand. An avoidance theorem for one summand automatically gives the conclusion for the sumset when that theorem applies.
* [The atomless measure theorem](https://doi.org/10.5281/zenodo.24717391) leaves an exceptional set of scales. The entry labelled a disproof in [aiXiv's problem index](https://aixiv.online/problems/erdos-120) concerns [geometric progressions](https://aixiv.online/abs/2610.01480), a positive special case of the stated conjecture. The [formal-conjectures entry](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/120.lean) distinguishes finite and infinite patterns.
* The [project venue list](../../docs/prior-art-venues.md) was screened through direct entries, catalogue searches or indexed queries. These included DataCite, Hexagon, Palomar, the OpenAI index, author pages, personal repositories, Omega, Principia, formal and proof trackers, prize and other AI result catalogues. Coverage of personal pages, social posts and nonindexed archives is incomplete. The Ulam URL for 120 returned an HTML error. I found no earlier general result covering the stated near-quadratic range with an arbitrary second summand. This is a bounded comparison.

## Checks and possible pitfalls

1. The random choices run backwards through the offsets. Only the partial sum is used for the conditional probability. The deterministic tail bound then protects a hit. The final phases need not be independent.
2. The dilation test counts occupied cells of a product of circles. A cell can be visited many times. The approximation uses integer coefficients and the circle metric, so it works across wraps. The representative is selected before exposing the interval frequencies.
3. The location grid selects distinct intervals. The phase approximation does not have to predict the interval containing a perturbed point. Enlarging the original intervals makes all the actual points in the row eligible. The good phase set works for every translation within it.
4. All block choices are made after fixing the allowed deletion cost. The final translation average is needed because normalization can change the period in either direction. Neither an endpoint of the pattern nor its limiting point needs to be among the selected offsets.
5. For a fixed $`L`$, increasing $`k`$ incurs a term of order $`k^2\log k`$ in the union bound. With the present estimates it cannot exceed a constant times $`m/\log m`$ while leaving a saving. The cost from $`R(P)`$ can then overwhelm the gain for very sparse first summands. This is a limitation of the proof.

Run `python3 -I -B -O check_sumsets.py` in this directory. The script checks 99 diagonal gap and step instances, 1,875 phase comparisons and 256 signed interval inclusions using rational arithmetic, as well as factorial gaps and one explicit probability budget. These are illustrative checks. The written argument establishes all asymptotic statements independently.

The [research proof and checks](https://github.com/1337isnot1337/solved-conjectures/tree/b7a5b10df9de7c4a1de37d4eed691bccb3192af4/research/erdos-similarity) were committed before this partial publication. [Research check record](https://github.com/1337isnot1337/solved-conjectures/issues/532#issuecomment-7717548206).
