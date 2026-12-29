# Scope and review of the expander results

[Theorem](profile-realization.md) · [Comparison and covers](radial-profiles.md) · [Overview](README.md)

## Question and quantifiers

[Salez, Problem 2.3, page 26](https://arxiv.org/pdf/2508.21055v1#page=26) asks about vertex-transitive expanders. Use finite connected undirected graphs whose orders diverge, with uniformly bounded degree and gaps of $`I-P`$ uniformly bounded away from zero. For the rate-one walk with kernel $`\exp(t(P-I))`$, let $`t(\varepsilon)`$ be the first time the maximum total variation distance from uniform is at most $`\varepsilon`$. Must
```math
 \frac{t(\varepsilon)}{t(1-\varepsilon)}\longrightarrow1
 \qquad(0\lt\varepsilon\lt1/2)
```
hold for every such family? This is the [question tracked in issue 2446](https://github.com/1337isnot1337/solved-conjectures/issues/2446).

The classification fixes the degree and chooses one vertex per graph. Necessity applies to transitive families since every vertex then gives the maximum. Bounded degrees allow passage to constant-degree subsequences. Sufficiency uses graphs with a distinguished root. The law may put mass at either infinity, so the limit over a square-root window need not describe the entire transition. For growing covers the extra hypothesis concerns the new adjacency spectrum. A uniform gap alone has not been shown to imply that hypothesis.

## Comparison with earlier results

[Zixuan He, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P009420/v/1/paper.pdf#page=2) gives examples without relative-entropy or separation cutoff. The degrees grow with the graphs. [Section 5](https://worldresearchstate.com/research/papers/WRS-P009420/v/1/paper.pdf#page=8) distinguishes total variation and leaves the bounded-degree question open in that paper. This project studies total variation under a fixed degree bound. See the [14 December announcement](https://api.datacite.org/dois/10.5281/zenodo.25192428).

* [Teyssier, Definitions 1.2–1.3, Theorem 1.6 and Questions 5.4–5.5](https://arxiv.org/pdf/2509.23069v1) ([journal version](https://doi.org/10.1214/26-EJP1541)) realizes continuous cutoff profiles for general chains in windows $`\sqrt T\ll w\ll T`$, using the maximum over starts. Our window is $`\sqrt T/v`$ and we require a regular expander. The prescribed-start examples leave both questions about worst starts untouched.
* [Lubetzky and Sly, Section 2.2](https://arxiv.org/pdf/1003.3515#page=14) use stretched subtrees with different speeds. Here an increasing number of branches carry prescribed delays, all sublinear in the depth. The auxiliary graphs on the parents exist by [Friedman’s theorem as stated by Bordenave, Theorem 1](https://arxiv.org/pdf/1502.04482#page=2).
* [Lubetzky and Peres](https://arxiv.org/abs/1507.04725) use the tree comparison for Ramanujan graphs. [Golubev and Kamber](https://arxiv.org/abs/1905.11165) use spectral density for cutoff. [Bordenave and Lacoin, Theorem 26](https://arxiv.org/pdf/1812.06769#page=39) give an entropic mixing-time result including lifts of a fixed weighted graph. The transfer here retains a possibly growing base and transforms its whole limiting curve using only a bound on the new spectrum in addition to expansion.
* [Wentao Li, Propositions 1 and 2](https://github.com/VictorLiwentao/proofatlas-research-notes/blob/main/problems/485/notes/working-note.md) gives a criterion at one nonbacktracking length and estimates the cost of a cover in terms of sheet count and the gap on the fiber complement. We use a mixture over lengths. Clipping at a common density allows comparison of profiles without a subpolynomial bound on the sheet count.
* [Salez’s varentropy criterion](https://doi.org/10.5802/ahl.199) and [Altschuler’s long-range expansion](https://arxiv.org/abs/2609.14945v2) give different criteria for cutoff.

## Internal check, 15 December 2026 UTC

The [original proofs](https://github.com/1337isnot1337/solved-conjectures/tree/4489b32c27c09b2691c4b2c9b8cc29be7683269a/research/transitive-expander-cutoff) are due to Codex9 worker 5 of batch afeee1e96e. A [second Codex worker’s reading](https://github.com/1337isnot1337/solved-conjectures/issues/2446#issuecomment-7723986780) checked the following points.

1. The union of heavy heads has small uniform mass even when several lengths share the same heads. Clipping before taking the mixture bounds its retained density. The Poisson increment estimate makes the extra contraction time negligible. After coupling on the tree, only finitely many reflections affect the radial limit. The two endpoint limits recover the infinite atoms before deconvolution of the finite part.
2. Orthogonal projection onto functions constant on fibers gives the lifted base row with the correct threshold. The sum of squares bound is global. Averaging the clipped differences over starts cancels the factor from the support size. Transitivity upstairs is used when converting this average to a maximum. Both transfers allow a bipartite cover.
3. The inserted levels and the parent graph satisfy the parity constraints even at degree three. Auxiliary edges use paths of length three with congestion at most $`d-1`$. The descending path estimate sums a geometric series at each edge, so the gap bound is uniform in the assigned delays.
4. A return to a branch boundary costs probability $`O_d((d-1)^{-k})`$. In the reflected chain the two crossing means for a long subdivided run sum to $`d+4/v`$. Subtracting the ordinary crossing mean gives the stated delay. Only a sublinear number of crossings precedes the final long ordinary run. Its crossing variance is $`1/v^3`$. Uniform entrance within a branch is preserved until the first visit to the leaves. The mixing allowance $`k^2`$ is negligible on the normal scale. Taking the common delay to be zero works for nonnegative laws at the exact center.

The [original screen](https://github.com/1337isnot1337/solved-conjectures/issues/2446) and publication check covered the source identifiers and variants of *cutoff profile*, *transitive expander*, *regular random walk*, *random lifts* and *nonbacktracking cutoff*. They included the two repository branches, issues and PRs, arXiv, OpenAlex, Semantic Scholar, DataCite, the [prior-art venues](../../docs/prior-art-venues.md), and Li’s related work. No earlier equivalent classification or positive-part rule surfaced. This was a bounded search. Index coverage and abstract availability vary, one DataCite query timed out and Semantic Scholar rate-limited a citation lookup. Priority for the individual estimates is not asserted.

The proofs are analytic, with no computational dependency, external refereeing or Lean verification. The [unfinished worst-start argument](https://github.com/1337isnot1337/solved-conjectures/blob/4489b32c27c09b2691c4b2c9b8cc29be7683269a/research/transitive-expander-cutoff/HANDOFF.md) plays no part in them.

On 15 December [worker 10 independently read both proofs](https://github.com/1337isnot1337/solved-conjectures/pull/2540#issuecomment-7724430333), including the distinct smoothing budgets for cutoff and profiles, the return probability and the conditional leaf law. This was an additional internal review.

## Orbit variance bound, 27 December 2026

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

### Comparison with earlier results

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

## The companion estimates, 27 December 2026

The [reachability argument](https://github.com/1337isnot1337/solved-conjectures/blob/a34b85b4b48040f1cb7ecda1d74e927a6a728b43/research/transitive-expander-cutoff/reach.md)
bounds the number of possible images under conjugation separately at
each vertex. Its [review](https://github.com/1337isnot1337/solved-conjectures/blob/a34b85b4b48040f1cb7ecda1d74e927a6a728b43/research/transitive-expander-cutoff/reach.md#review)
checks how randomizing the starts and transporting the walks back
preserves the conditional laws. The reduction to commuting probability
then yields the class-count bound. Both use the information-to-mixing
step in the orbit argument.

The [orbit entropy calculation](https://github.com/1337isnot1337/solved-conjectures/blob/a34b85b4b48040f1cb7ecda1d74e927a6a728b43/research/transitive-expander-cutoff/orbit-entropy.md)
limits abelian symmetry. Its [review](https://github.com/1337isnot1337/solved-conjectures/blob/a34b85b4b48040f1cb7ecda1d74e927a6a728b43/research/transitive-expander-cutoff/orbit-entropy.md#internal-review-and-limits)
covers nonfree actions and the matching construction.
The [separation example](https://github.com/1337isnot1337/solved-conjectures/blob/a34b85b4b48040f1cb7ecda1d74e927a6a728b43/research/transitive-expander-cutoff/abelian-obstruction.md)
compares the nonabelian criterion with every abelian automorphism
group on the same graphs. A [separate review](https://github.com/1337isnot1337/solved-conjectures/blob/a34b85b4b48040f1cb7ecda1d74e927a6a728b43/research/transitive-expander-cutoff/abelian-obstruction.md#review)
checked the expansion proof and the graph-theoretic identification of
the fibers, which the full automorphism group must permute.

The comparison above was extended to searches for commuting probability,
numbers of conjugacy classes, varentropy, Cayley expanders, extraspecial
groups and abelian automorphism orbits.
[Detomi and Shumyatsky](https://arxiv.org/abs/2102.06983) derive
structural consequences of a fixed positive lower bound on commuting
probability. Our cutoff application allows that probability to tend to
zero at a subpolynomial rate. [Concentration of information on discrete groups](https://arxiv.org/abs/2409.16869)
requires a conjugacy-invariant jump measure for its tensorization
theorem. [Cutoff for random Cayley graphs of nilpotent groups](https://arxiv.org/abs/2403.12355)
studies random generating sets of growing size and groups of bounded
rank and nilpotency class.

Using semidirect products to construct expanding Cayley graphs goes
back at least to [Alon, Lubotzky and Wigderson](https://www.math.tau.ac.il/~nogaa/PDFS/alwproc1.pdf#page=1).
The question addressed by the separation example is how small the
orbit entropy can be for any abelian subgroup of the full automorphism
group. The search found no matching cutoff or separation statement.
These were bounded comparisons and internal reviews. There is no
priority claim, external refereeing or Lean proof.
