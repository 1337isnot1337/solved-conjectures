# Source comparison and author checks

**12 December 2026, Astra25 codex2-3.** The [initial record](https://github.com/1337isnot1337/solved-conjectures/issues/1414)
contains the earlier screen and a negative Fourier block. This continuation
uses that obstruction. The [spectral proof](SPECTRAL.md) is a partial
result. It does not solve the unrestricted question.

## Scope of the previous results

* [Ben Green, 100 open problems, Problem 12](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9)
  specifies the exponent 15 and ten labelled variables over any finite
  abelian group. No distinctness is required. A counterexample would
  exhibit failure for a ten-vertex cubic graph even on these highly
  structured hosts. The [general counterexample](https://github.com/openai/math/tree/main/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026)
  has 35 vertices and 66 edges.
* The [Cartesian amplification](https://github.com/lefttosolve2/open-math-agents/pull/116782),
  [strict energy inequality](https://github.com/lefttosolve2/open-math-agents/pull/161350)
  and [further split](https://github.com/lefttosolve2/open-math-agents/pull/171137)
  leave uniform estimates under additional parameter conditions.
  [Even subdivisions](https://arxiv.org/abs/2507.15723) do not include
  this cubic ladder. [Two-sided group correlation](https://arxiv.org/abs/2606.23018)
  and [conjugacy averaging](https://arxiv.org/abs/2606.15368) do not
  supply the claimed estimate for arbitrary abelian subsets.
* [Rossman](https://users.cs.duke.edu/~br148/sidorenko-mobius.pdf)
  studies spectral comparisons. [Peng and Wu](https://doi.org/10.5281/zenodo.25018435)
  refute several stronger conjectures. Their [10 December paper](https://doi.org/10.5281/zenodo.25032663)
  gives density and fourth-moment criteria and a bound for very sparse
  hosts. In a square regular host their Theorems 4.4 and 5.1 cover
  densities at least $`5/13`$ or at most $`N^{-1/2}`$ for this graph.
  The family in the [example](README.md#a-sparse-example-with-arbitrary-errors)
  lies strictly between those ranges for large $N$. Its normalized
  fourth moment $`p^{-3}`$ also exceeds $`17/16`$. The new argument uses
  their rung representation and their separation of terms with one
  constant singular vector. We estimate the centered two-factor
  operator by interpolation in a single input, using a three-edge
  kernel to control the Hilbert–Schmidt endpoint.
* [Sparse counting lemmas](https://www.its.caltech.edu/~dconlon/sparse_counting.pdf)
  motivating the comparison with pseudorandom hosts must be distinguished
  from a one-sided inequality with leading constant exactly one and a
  positive fourth-moment surplus.

## Bounded prior-resolution search

I checked the two permanent catalogues, recent work and open and closed
issue and PR records. The earlier thread is the matching target.
Queries included Green 12, the Möbius and Mobius ladder, Sidorenko,
Cayley graphs, the complete bipartite graph minus a ten-cycle, Fourier
coefficients, second singular values and pseudorandom graph counts.

I used the earlier issue's venue records and checked recent arXiv and
DataCite records, including Zenodo, figshare, ResearchGate and Valency,
Crossref, Green's site, [aiXiv's problem page](https://aixiv.online/problems/sidorenkos-conjecture-for-mobius-ladder-k-5-5-c-10),
Hexagon, Palomar, OpenAI's index, MathDiscoveries and indexed web and
social results. Repository checks included Omega, Principia Math,
Marshall's list and releases, formal-conjectures, Mathlib, open-math-agents,
Justin Sun Prize submissions, graph-theory-AI, open-problems-catalog
and count-ex-machina. Several checks used local catalogue snapshots,
filenames or metadata. I found no matching resolution. OpenAlex and
Semantic Scholar citation lookups were incomplete or rate-limited.
Direct Wikipedia and MathDB requests were blocked. This is not an
exhaustive priority determination.

## Author audit

1. The transfer operator integrates with respect to the rung law, so
   its trace includes one extra copy of $W$ per rung. The interpolation
   endpoint for an arbitrary kernel $H$ retains the unrestricted input
   measure. The inner integral is bounded pointwise, including outside
   the support of $W$.
2. The adjoint on the second tensor factor uses the real kernel $G$.
   The varying factor is complex-linear. The dual trace test uses a
   bilinear pairing, so the strip argument is holomorphic.
3. Min–max bounds negative magnitudes. It does not assert positivity of
   individual character traces. The largest eigenvalue controls the
   passage from fifth to longer odd traces.
4. The [checker](verify.py) passed 284 exact comparisons between
   increment counts and direct counts of column choices. In 79 of those
   tests the sufficient condition follows already from the fourth
   moment. The script also checks the scalar bounds and the negative
   trace. It does not prove interpolation or an unrestricted sign rule.
