# Checking universality for the primal type-A lattice

Source and prior-resolution check, 11 December 2026, for [issue #967](https://github.com/1337isnot1337/solved-conjectures/issues/967).

## Scope

The [paper of Bachoc, Moustrou, Vallentin and Zimmermann](https://arxiv.org/pdf/2502.08819#page=8)
([journal version](https://doi.org/10.1017/fms.2026.10169)) proves stability
for root lattices in Theorem 1.3. Section 1.6 asks whether the stable
examples have universal cold spots. Here the family is the primal
lattice $`A_{N-1}`$ of zero-sum integer vectors in the usual Euclidean
metric. The full target is to classify the minimizers on its entire
translation torus for every $`N\ge2`$ and every $`\alpha>0`$ in the
Gaussian $`e^{-\alpha r^2}`$. The two proofs settle an infinite family in
that question. Other lattices in Section 1.6 require their own arguments.

The earlier [project result](https://itsdavis.com/solved-conjectures/docs/research-results/root-a-high-rank-cold-spots/)
already proves the all-scale statement in all sufficiently high ranks.
It also gives two uniform parameter ranges with existential endpoints
and several comparisons for special translates. A new large-parameter
argument is useful here only if it gives a concrete uniform threshold
that the remaining estimates can reach.

## Search and scope checks

- I reviewed the [earlier priority screen](SOURCE_AUDIT.md), the primal
  proofs and the separate dual result. On updated main and research,
  searches for the authors, cold spots, identifier 2502.08819 and
  the root and dual families found the existing high-rank and special
  cases, the dual family, the Leech work, and checkerboard results.
  The dual consists of projections of integer vectors and has a
  different answer. The issue and pull request history, including
  [#970](https://github.com/1337isnot1337/solved-conjectures/pull/970)
  and [#976](https://github.com/1337isnot1337/solved-conjectures/pull/976),
  retains this distinction.
- I searched for the paper title and authors, stable and universal
  cold spots, Gaussian polarization, root lattices, translated theta
  functions, heat kernels and deep holes. The [classification of
  critical points on two-dimensional flat tori](https://arxiv.org/abs/2611.19067)
  treats dimension two. The [honeycomb result](https://doi.org/10.1007/s00013-026-02300-8)
  has different sites. I inspected the citing titles and available
  abstracts returned by Semantic Scholar. Both the preprint and
  journal DOI resolved to OpenAlex records. OpenAlex rate-limited
  the citing-works request.
- DataCite searches on the authors and the phrases above identified
  [Li–Wang on checkerboard lattices](https://doi.org/10.5281/zenodo.23567522)
  and [Folkerts on exceptional and related lattices](https://doi.org/10.5281/zenodo.24366350).
  The latter manuscript covers $`E_6,E_8,E_7^*,BW_{16}`$ and even
  $`D_n^+`$ for $`n\ge8`$. Neither statement includes the general
  primal type-A family.
- I checked Hexagon, Palomar, GitHub issue, pull request and repository
  searches, the available Omega tree, Principia source and backup files
  at `a1b3371`, Mathlib and formal-conjectures sources, the Lee Marshall
  release and result indices, the OpenAI manuscript index, Math
  Discoveries, the graph-theory-AI catalogues, open-problems-catalog,
  count-ex-machina, AIxiv, and indexed author, forum and social-media
  results. The Open Math Agents hit was the
  [project's own catalogue listing request](https://github.com/lefttosolve2/open-math-agents/issues/225838).
  I found no matching separate Justin Sun Prize submission or numbered
  Erdős Problems assertion.
- GitHub search was intermittently rate limited. I repeated the
  central phrases through the GitHub connector. The recursive Omega
  tree was truncated. Index and full-text coverage, especially of
  personal sites and social posts, is incomplete. I found no existing
  all-rank all-scale determination for the primal family in this
  bounded search.

## Ingredients

The within-level argument in [the explicit-range note](UNIVERSAL.md)
includes a proof of the needed integer-mean form of Hoeffding's
comparison. See the [survey of the Poisson binomial distribution](https://arxiv.org/pdf/1908.10024#page=3)
for background. The [Jacobi triple product](https://dlmf.nist.gov/20.5)
supplies the symmetric coefficient comparison. No originality is
claimed for those ingredients.
