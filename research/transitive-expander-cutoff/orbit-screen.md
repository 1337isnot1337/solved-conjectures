# Orbit variance bound, 27 December 2026

For the original question the quantifier over **all** transitive
expanders is essential. The [orbit argument](https://github.com/1337isnot1337/solved-conjectures/blob/821009333488f30d6d214a1e948ed5f1cbf6d62c/research/transitive-expander-cutoff/orbit-coupling.md)
bounds the variance for each fixed start, and hence gives a
worst-start window. The sufficient condition involves one subgroup of
automorphisms. Its orbits may have different sizes and it need not act
freely. A gap in the general problem remains when every such subgroup
has large orbit entropy or large conjugacy classes. The tensor example
checks that a nonabelian expanding family can satisfy the condition.

A second Codex session independently reviewed the argument, including
the example. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/821009333488f30d6d214a1e948ed5f1cbf6d62c/research/transitive-expander-cutoff/orbit-coupling.md#internal-review)
identifies the draft, the coupling and conditional expectations checked,
and the scope of the review. The SHA-256 of the typeset research file is
`b5731f9902f943b31d9c2467850904a503f745798480f8f5756b657270e38cf5`.
The proof is analytic. It uses no numerical input and has no external
refereeing or Lean verification.

## Comparison with earlier results

* [Salez's criterion](https://doi.org/10.5802/ahl.199) explains the role of
  concentration of information for expanders. The new estimate gives a
  sufficient condition for that concentration.
* [Hermon, Huang, Pedrotti and Salez](https://arxiv.org/abs/2409.16869)
  assume a conjugacy-invariant jump measure.
  [Blachar, Hermon and Salez](https://arxiv.org/abs/2611.23180) work on
  abelian groups. In the tensor example the ambient group is nonabelian
  and the jump measure fails conjugacy invariance.
* [Random generators](https://arxiv.org/abs/2610.41347) and
  [long-range expansion](https://arxiv.org/abs/2609.14945) give different
  hypotheses. Here the generators are fixed and only ordinary spectral
  expansion is assumed besides the symmetry condition.
* The [December 2026 construction of D’Ambrosio](https://doi.org/10.5281/zenodo.25671323)
  has a growing cycle quotient. Test functions pulled back from this
  quotient rule out a uniform gap. It gives no counterexample under
  Peres’s hypotheses.
* The [earlier endpoint argument](https://github.com/1337isnot1337/solved-conjectures/blob/d214c449fff89b66610ad331e795225ccb39565e/research/transitive-expander-cutoff/endpoint-commutator.md)
  compares extensions at opposite ends of an interval.
  [Li’s notes](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/expander-cutoff)
  also study that approach. Here a coupling repairs one changed block
  in the interior of the walk.

The bounded search used Peres, Salez, the source identifier 2508.21055,
and combinations of *vertex-transitive expander*, *cutoff*, *Cayley*,
*varentropy*, *concentration of information*, *conjugacy class*,
*automorphism orbit*, *abelian subgroup* and *semidirect product*.
It covered the two project branches, open and closed issues and PRs,
arXiv, DataCite, authors’ pages, and targeted searches of the
[prior-art venues](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md).
These included the Omega and Principia records, formal proof registries
and public proof collections. OpenAlex and Semantic Scholar rate-limited
citation lookups. Some DataCite queries timed out, and the Hexagon and
Palomar APIs denied direct access, so coverage there depended on web
indexing. No equivalent theorem surfaced. The search cannot establish
priority.
