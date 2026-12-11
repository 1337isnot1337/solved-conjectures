# Sources and proof review

This partial result concerns [the sharp clique ratio](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/CpOverCc.html),
tracked in [issue #990](https://github.com/1337isnot1337/solved-conjectures/issues/990).
The [proof](PROOF.md) gives a fixed-cover bound, its uniform consequence
for minimum cover number at least nine, and the earlier project lower
bound. The exact unrestricted constant remains open.

## Attribution

Paul Erdős, Ralph Faudree and Edward Ordman posed the question.
Their [1988 paper](https://www.renyi.hu/~p_erdos/1988-04.pdf)
([DOI](https://doi.org/10.1016/0012-365X(88)90197-5)) contains the
construction behind the $`1/64`$ example. The formulation with a
strict inequality for infinitely many orders is also in
[Chung's survey, question 66](https://fanchung.ucsd.edu/wp/ramsey_survey.pdf#page=14).

This is work in Cinna Davis's Solved Conjectures project. The
[26 November reduction](https://github.com/1337isnot1337/solved-conjectures/blob/fdd8d72ab2e9264b43d9e317af730498cb2c80c9/research/erdos-faudree-ordman-clique-partition-ratio/REDUCTION.md)
already supplies the changed part sizes, profile program and asymptotic
rounding. The
[capped score estimate](https://github.com/1337isnot1337/solved-conjectures/blob/39cd85d7bae51b010e273330a6a55f365b99ca0c/research/erdos-faudree-ordman-clique-partition-ratio/HIGH-SCORE-STABILITY.md)
is also earlier project work. The rounding uses the
[Pippenger–Spencer theorem](https://doi.org/10.1016/0097-3165(89)90074-5).
The entropy argument uses the classical matrix scaling principle and
includes its proof under the hypotheses needed here.

Codex derived the weighted rectangle inequality, the path bound and
its neighborhood-overlap refinement in the 11 December 2026 research
session. The first [path argument](https://github.com/1337isnot1337/solved-conjectures/commit/1923d96a6a6991e3b33c56eb5e71e1beb56f9bd1)
excludes ten covers. The
[overlap refinement](https://github.com/1337isnot1337/solved-conjectures/commit/39cd85d7bae51b010e273330a6a55f365b99ca0c)
excludes nine without a bipartiteness assumption. The supporting
lemmas are included for the graph theorem. No separate priority claim
is made for general tools used in their proofs.

## Bounded prior-resolution search

The [dated search record](https://github.com/1337isnot1337/solved-conjectures/blob/1923d96a6a6991e3b33c56eb5e71e1beb56f9bd1/research/erdos-faudree-ordman-clique-partition-ratio/RATIO-SOURCES.md)
details the sources, indexing coverage and access limits. The queries
covered the original authors, the ratio in words and symbols, the
original paper and identifier, the survey and Memphis formulations,
the constants and the related difference problem. The records
included DataCite, OpenAlex, Semantic Scholar, preprints, formal
libraries, proof repositories and the project's two catalogues. A
repeat search of GitHub issues and pull requests also identified
[work on the strict gap](https://github.com/rjwalters/lean-genius/pull/34742).
That work exhibits a graph for which the partition number is larger
than the cover number. It gives no asymptotic ratio bound of this form.

The papers [arXiv:2608.11536](https://arxiv.org/abs/2608.11536) and
[Ning, arXiv:2609.20305](https://arxiv.org/pdf/2609.20305#page=2)
treat the difference between the parameters. A large difference is
compatible with a vanishing normalized ratio when the cover number
grows. [Erdős problem 81](https://www.erdosproblems.com/81)
uses restricted graph classes. I found no determination of the
unrestricted ratio or earlier proof of this nine-cover exclusion in
the sources inspected. Some citations lack abstracts, the Omega
tree listing was truncated and several search endpoints were rate
limited. These searches cannot rule out all prior work.

## Checks and limits

The proof received a self-review under the
[temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264).
There was no independent mathematical review, external refereeing
or Lean formalization.

- In the passage to profiles, rows of limiting mass zero disappear
  before any division. The expected degree is computed conditional
  on the fixed edge having the intended label. Almost-regularity,
  uniformity and small codegrees hold separately in each profile
  pool. Only finitely many pools are used before taking the limit
  in the cutoff.
- In the four-cycle argument the two sampled pairs are independent.
  Their two cross entries can be dependent. Each cross entry alone
  has the product law, which is enough. Column switching is used
  only on a fully supported rectangle. Entries with the same row
  or the same column are included.
- The single-label inequality allows endpoints outside the label.
  Within its two neighbor sets, a repeated type represents distinct
  vertices, so diagonal penalties occur in the three- and four-vertex
  inequalities. Zero negative row mass forces zero excess degree and
  is excluded before division.
- Deleting the common neighbors leaves the middle-edge sum unchanged.
  Nonpositivity on a clique applies to the remaining quadratic
  estimate before averaging across labels. The path sum and the two
  other factors in Hölder use ordered pairs. The objective uses
  half of each ordered sum.
- The final scalar bound is still $`1/8+8/270>8/56`$ at eight covers.
  The proof does not justify the analogous exclusion there.

The [arithmetic check](verify.py) treats all two-by-three arrays
with entries in $`\{0,1/2,1\}`$ and a fixed pair of nonuniform
probability vectors. For each it tests all symmetric row penalties
with entries in $`\{0,1/4,1/2,3/4,1\}`$, taking the least admissible
column penalties. It also checks the final polynomial bound and the
strict endpoint comparison using exact arithmetic. This finite test
does not prove the unrestricted weighted rectangle inequality.
