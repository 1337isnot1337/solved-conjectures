# Sources and checks for the progression bound

## Scope and comparison

The [theorem](proof.md) concerns the density of progressions in sets whose uniformity error tends to zero at fixed density. Its new step is the joint encoding in (4)–(5). The interpolation weights, field norm and uniformity transfer all have precedents.

1. I. Ruzsa, [Problem 3.2 in Croot and Lev](https://ecroot.math.gatech.edu/E2S-01-11.pdf), asks for every fixed power, with coefficient one. The fourth-moment definition there uses unnormalized Fourier coefficients and divides the fourth moment by the fourth power of the group order. This is the nonconstant part of the fourth power of the normalized Gowers $`U^2`$ norm. Our upper bound gives the requested conclusion for every exponent below six. That estimate alone leaves [Green, Problem 13](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf), on a possible exponent-100 lower bound, undecided.
2. Mingyang Deng, Jonathan Tidor and Yufei Zhao, [*Uniform sets with few progressions via colourings*](https://doi.org/10.1017/S0305004125000106), [arXiv v2](https://arxiv.org/abs/2307.06914v2). See Definitions 1.3, 1.11 and 1.17, Conjectures 1.4, 1.12 and 1.18, Propositions 2.2 and 7.3, and Lemma 4.2. Theorem 1.20 settles the individual nonsymmetric cases and odd lengths. For four terms, Theorem 1.8 converts a coloring into an exponent $`3+\tfrac12\log_r N`$ for $r$ colors on the cyclic group of order $N$. The use of a separate set of labels in Lemma 3.6 costs the factor one half.
3. Ruizhe Shi and Yiqi Dong, [*An Improved Upper Bound for Colorings Without Symmetrically Colored k-Term Arithmetic Progressions*, v2](https://arxiv.org/abs/2607.20752v2), Theorem 1.1, Corollaries 1.3–1.5 and Section 6. Their layered norm uses all odd degrees through $`k-1`$ to prevent equality of symmetric pairs. In Section 6 they use the coloring transfer to obtain any exponent below five for four terms and, for larger even $k$, exponents below $`k-1+k^2/(4(k-1))`$. They already disprove Gowers’s random-baseline prediction for all even lengths. Here the correction for carries has bounded cost as the prime grows. A single top-degree norm enforces the vertical equation directly, giving exponent $`2k-2`$ without an epsilon loss.
4. Xuancheng Shao, [*Gowers-uniform sets with few arithmetic progressions*](https://arxiv.org/abs/2611.29676v1), treats three-term counts, sparse majorants and relative uniformity. Those have different quantifiers from this fixed-density theorem.

Neither the direct construction nor the special four-term version gives a coloring using subpolynomially many colors. The later [coloring proof](coloring.md) resolves the symmetric coloring conjecture and gives the subpolynomial upper bound for [Erdős 160](https://www.erdosproblems.com/160).

## Bounded prior-resolution search, 11 December 2026

I checked the published Deng–Tidor–Zhao paper, the preprints above and their stated dependencies. I searched for both the full conjecture and the quantitative bounds, using the author names, the arXiv identifiers, Green 13, Erdős 160, Fourier-uniform 4-APs, symmetric colorings in both spellings, Ruzsa and k-AP density. A stronger result on the same density would also matter.

- The Semantic Scholar citation list for the journal article returned the two later papers discussed above. Its query for Shi–Dong returned no citing papers. I also checked arXiv, Zhao’s research page, DataCite including Zenodo, figshare, ResearchGate and Valency deposits, Crossref, and indexed web results. Some Crossref and OpenAlex searches and Semantic Scholar arXiv lookups were rate limited.
- I inspected the [Erdős discussion](https://www.erdosproblems.com/forum/thread/160), its proof claims, [OEIS A402186](https://oeis.org/A402186), relevant formal-conjectures and open-math-agents records and personal repositories. The finite tables, exponent improvements, statement changes and formalizations concern the coloring problem. A proof of an unspecified improvement over an earlier exponent does not prove the conjectured subpolynomial bound.
- Other checks included the Omega problem directory and issue search, Principia Math statement and solution trees, Marshall’s releases and result paths, Mathlib paths, Justin Sun Prize records, Hexagon, Palomar, OpenAI’s manuscript index, MathDiscoveries, the graph-theory-AI catalogues, open-problems-catalog and count-ex-machina. I also looked for indexed announcements, including X, Erdős Problem a Day, aiXiv and the Wikipedia list. Some GitHub searches hit a shared rate limit. The Ulam PDF URL for 160 and the direct OEIS history request returned 404. Directory and keyword searches are incomplete, especially for unrelated titles.
- The issue and PR inventory, both branch catalogues, and research text searches by author and source led to [this thread](https://github.com/1337isnot1337/solved-conjectures/issues/1360). I found no earlier proof of the sixth-power estimate or the stated simultaneous theorem. These checks leave priority uncertain.

## Proof audit

I checked the following possible failure points.

- A short lift can straddle zero even when its span is small. Equation (2) controls both half-circles after multiplication by $L$, and a proper prefix cannot have vanishing weight. This is why the bins refine a partition into $`2L`$ equal parts.
- The weighted sum of the bin labels is an integer. The signed coefficient bound is strictly below the radix, so vanishing modulo $Q$ makes every coefficient zero before the norm is read. The prime is larger than the span of every tuple.
- The last vertical coordinate is determined only up to finitely many choices for some patterns. Dropping that coordinate gives an upper bound and avoids a multiplicity assumption. The remaining $`k-1`$ coordinates are equidistributed by the full Vandermonde matrix.
- The cube argument is over all cyclic orders. It uses differencing of a fixed polynomial, without dividing in the varying cyclic group. The prime defining the norm stays fixed while the group order increases.
- A constant depending on the pattern family is allowed. No estimate uniform in the length, the span, or a family growing with $N$ is claimed.

## Exact replay

Run `python3 -I -B verify.py` from this directory. It uses the standard library. On 11 December 2026 the checks passed for 4,004 node sets, 15,625 cubic base-point and step pairs, and 2,000,000 torus cell and carry choices. All 1,200 vanishing differences in the last test had equal digit vectors. The [four-term note](four-term.md) explains the coverage. These are consistency checks. The proof uses no exhaustive-search assumption.

This was a self-review. There has been no independent mathematical review, external refereeing or Lean verification.
