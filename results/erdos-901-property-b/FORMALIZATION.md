# Lean formalization: Erdős–Lovász Property B (partial result)

This covers the repository's partial result for Erdős Problem 901. It does not
resolve the problem, whose order of magnitude stays open.

## Formalized

The internal codegree theorem of `CODEGREES.md`, for finite vertex types and
uniform families with no proper two-colouring (`PropertyB.NotTwoColorable`).

- `PropertyB.codegree` in `lean/Conjectures/PropertyBCodegree.lean`: the finite
  ordered-prefix form, for every `n ≥ 512` and `0 < β < 1`. No bound on the
  number of edges is assumed. The subfamily has at least `2^n / (1024 n^a)`
  edges, `a = 1/(2-β)`, and each of its edges has a list of `⌊β n⌋` distinct
  vertices satisfying the degree bounds `2^(n-j) / (n^5 (N choose t))`.
- `PropertyB.deg_of_goodList` in
  `lean/Conjectures/PropertyBCodegreeAsymptotic.lean`: those bounds give the
  exponential codegree bound at any scale `c > 0`, so the same subfamily and
  lists serve all scales.
- `PropertyB.codegree_asymptotic`: the asymptotic statement for families with
  at most `2^n n^α` edges, `α ≥ 0`, with the `o(1)` written as an arbitrary
  `ε > 0` for large `n`.
- `PropertyB.codegree_example`: the case of at most `n 2^n` edges, `β = 1/2`,
  `c = 1/5`, exponent `1/6 - ε`.
- `PropertyB.two_edges_large_intersection`: two different edges meet in at
  least `(1/(α+1/2) - ε) n / log₂ n` vertices.

Supporting modules: `PropertyBProb.lean` (finite product measures and the
asymmetric local lemma), `PropertyBExposure.lean` (deletion witnesses and
adaptive exposure), `PropertyBCompletion.lean` (completion of the colouring).

One change of method: the written completion uses independent continuous
ranks in `[0,1]`. The Lean proof uses independent uniform ranks in a large
finite set and adds events excluding ties between two free vertices.

## Not formalized

- `DENSE-CONTACTS.md`: many separate collections of neighbours at one centre.
- `CROSS-CENTERS.md`: distinct neighbours and agreement among the centres.
- `SPREAD.md`: the bound on how often a vertex is used as a contact.
- Consequently the whole "Exact intersections at many edges" section of the
  landing page is not formalized.
- The examples of `CONTACT-AUDIT.md` and the Python finite checks.

## Credit

The question is due to Erdős and Lovász (1975, p. 610). The written results are
from Cinna Davis's project, with research and drafting credit as recorded in
the repository's notes. The completion step adapts the first/last conflict and
central interval method of Cherkashin and Kozik (arXiv:1310.1368).

An agent reviewed the statements adversarially against the written proofs; this is not independent human review.
