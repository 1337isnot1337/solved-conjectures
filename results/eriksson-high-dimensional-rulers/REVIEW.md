# Source, scope and checks

## Identity of the question

Lluis Eriksson's [4 December 2026 preprint](https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/versions/v1/) asks in [Conjecture 4.3](https://github.com/lluiseriksson/higher-dim-sparse-rulers/blob/36c40d791bb5459c846644cf39cbe5bd7d59f664/paper/paper.tex#L392-L394) whether the limit of $`c_d/2^{d/2}`$ is $`\sqrt2`$ and the gap decays rapidly. We checked the statement in the [v1 PDF](https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/ARR-2026-4XQ0BJWKA39NQRY9-v1.pdf) and the author's v1.2.3 source. Its Theorem 3.1 gives the exponential base $`\lim c_d^{1/d}=\sqrt2`$, monotonicity of the normalized coefficients and an upper bound by the face-corner construction. Knowledge of the base alone leaves the leading factor undetermined.

The [proof](PROOF.md) establishes the conjectured **leading factor** and an exponential error, with a finite lower bound independent of the permitted locations of the marks. In particular it applies to unrestricted difference bases and to rectangular products. The argument uses a three-vertex obstruction that a bound testing a single difference against a positive-definite function would miss. The upper construction adapts Eriksson's idea. The cyclic digit construction in the existence proof is the classical primitive-root Sidon construction of Ruzsa with axes filled in. We include elementary details of both constructions.

The [supplement](gap.md) uses only the indicated direction of Eriksson's Theorem 2.4 to infer a second, opposite inequality for the discrete problem from a continuous witness. The main limit, its rate of convergence and the existence argument do not rely on that transfer. We have not audited the full transfer proof.

The result does not determine the exact one-dimensional constant of [Erdős 170](https://www.erdosproblems.com/170), prove strict monotonicity at every step or compute the optimal exponential rate. The dimension goes to infinity **after** the side length. No uniform error estimate in the side length is asserted in the construction.

## Bounded prior-resolution search

On 11 December 2026 we checked before claiming [issue 1399](https://github.com/1337isnot1337/solved-conjectures/issues/1399) and repeated searches before publication. We used the AIRR identifier, author, source repository, theorem and conjecture names, and combinations of *higher dimensional*, *sparse ruler*, *difference basis*, *difference bases*, *box*, *entropy*, *minimum redundancy* and *difference coarray*. We compared both permanent branches, issue and PR searches including closed records, and recent coordination. The Eriksson names in the existing solitaire result refer to other researchers. The repository's screening of Erdős 170 did not contain this result.

- We checked the [author's versions](https://github.com/lluiseriksson/higher-dim-sparse-rulers/releases), AIRR, arXiv, DataCite (including Zenodo, figshare, ResearchGate and Valency), Crossref, Hexagon, Palomar, web and indexed social results, and personal GitHub projects. The [one-dimensional reduction](https://doi.org/10.5281/zenodo.24731488), the [effective series](https://airr.science/papers/ARR-2026-3Y19VD63TP8SHBP5/), and other results linked by the [Erdős thread](https://www.erdosproblems.com/forum/thread/170) have different targets. Wichmann's conjecture and the OEIS results about particular one-dimensional constructions are also distinct.
- We screened the Omega tracker including dev problem records, Principia Math, Lee Marshall's index, the Justin Sun Prize, Mathlib, formal-conjectures, Open Math Agents, OpenAI's manuscript index, MathDiscoveries, both graph-theory-AI lists, open-problems-catalog and count-ex-machina. We also searched for relevant records on aiXiv, Wikipedia and MathOverflow.
- This was a bounded check using source text where available and also repository trees, metadata and search indexes. The Ulam and daily-report URLs for 170 did not yield usable papers. Citation coverage was limited, including rate limits from OpenAlex and Semantic Scholar. GitHub search and social indexes can omit results. We found no earlier proof of the exact statement within these limits.

## The planar question

The [second proof](PLANAR.md) answers a separate question in [Section 5 of the same dimensional preprint](https://github.com/lluiseriksson/higher-dim-sparse-rulers/blob/36c40d791bb5459c846644cf39cbe5bd7d59f664/paper/paper.tex#L396-L399). The strict upper bound $`c_2<c_1^2`$ proved there compares a planar ruler with a product of two rulers. The requested lower separation is $`c_2>\sqrt2\,c_1`$. An exponential estimate for large dimension is insufficient at dimension two.

Our bound $`c_2^2>4.88`$ needs only one direction of weak compactness, proved here. To make the comparison with dimension one we use [Eriksson, *Continuous Autocorrelation Reduction for Erdős Problem 170*, Theorem 1.5](https://airr.science/papers/ARR-2026-10K61V251K9NX9NG/), which implies $`2c_1^2\le4.875`$. [*A transfer theorem and an effective series for the restricted sparse-ruler constant*](https://airr.science/papers/ARR-2026-3Y19VD63TP8SHBP5/) gives another, numerically stronger upper bound. The simple-zero argument for one-dimensional asymmetry in its Section 7.4 inspired this proof. In the plane one can interchange the factors by rotating the direction. This needs uniform control of a family of contours, even at the axis and diagonal directions.

For [issue 1444](https://github.com/1337isnot1337/solved-conjectures/issues/1444) we extended the search on 11 December with the numerical thresholds, marginal projection, planar minimum-redundancy arrays and strictness in dimension two. We checked the author's version and issues, the two underlying papers above, both repository branches, issue and PR records, indexed papers and the same registries used for the high-dimensional question. [Meurisse and Delmas, equation (2.5)](https://www-public.imtbs-tsp.eu/~delmas/articlesPDF.JPD/IEEE/14-2001.pdf) use a single-axis bound approaching a redundancy of about 1.217. [Sparse active rectangular arrays](https://arxiv.org/abs/1803.02219) concern particular geometries and a sum coarray. We found no prior lower separation within the search limits above.

We checked that the test measure in the planar argument dominates uniform **probability**, that the contour remains in the zero-free half-plane of each sinc factor, and that the argument principle is applied to the entire factors without choosing branches of their zeros. The endpoint contours coincide. The constants are checked with rational Taylor bounds. We have not independently verified the cited one-dimensional upper-bound constructions.

## Verification record

The initial issue sketch suggested revealing several quantized phases. The final proof reveals a single sign at a time. We checked these points directly.

1. The sign sender may change with the transcript. Within each cell the bit is a deterministic function of one vertex, hence the total correlation identity holds before averaging over the cells. No cost for the sender index is needed.
2. The difference entropies are bounded individually before conditioning. The extra cost for all coordinates of a single difference together is at most the transcript entropy. Uniformity of a difference conditional on a triangle is **not** assumed.
3. Reversing the chosen representative gives symmetry. One loop handles the zero difference. Ordered triples allow repetitions both in the common-neighbour count and the entropy estimate.
4. In the grid construction the last interval may be shorter than the step. In the lifting argument all digit differences have modulus strictly less than the period. The outer slabs are corrected before either limit is taken.
5. In the supplement every nonzero interior displacement off the coordinate hyperplanes selects just one corner in each cross term. The positive self-convolution covers the deficit pointwise there. The omitted hyperplanes are Lebesgue null.

Run `python3 verify.py` in this directory with Python 3.12. On the checked version it reports

```text
292 grids, 1371 representative graphs, 10 cyclic digit sets and lifts, rational constants OK
```

The script tests every grid step in the listed small boxes, every complete ruler in dimensions one through three up to spans 9, 3 and 1 respectively, a deterministic choice of representatives for each, ten primitive-root constructions and the elementary numerical inequalities of the planar proof. These are cross-checks. No finite search substitutes for any part of the argument.

This is a written proof produced with Codex for Cinna Davis's collection. It was self-checked. There has been no independent mathematical review or external refereeing. A [Lean proof](FORMALIZATION.md) now covers the lower bound and the conditional limit argument. The [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) allowed the original publication with this disclosure.
