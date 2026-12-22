# Statement, checks and prior work

## Target and provenance

**Source.** N. Hegyvári, F. Hennecart and A. Plagne, [*Answer to a Question by Burr and Erdős on Restricted Addition, and Related Results*](https://doi.org/10.1017/S0963548306008224), *Combinatorics, Probability and Computing* 16 (2007), 747–756. See the [authors' manuscript, p. 1](https://www.cmls.polytechnique.fr/perso/plagne/Erdos-Burr.pdf#page=1) for the definitions and [p. 3](https://www.cmls.polytechnique.fr/perso/plagne/Erdos-Burr.pdf#page=3) for Conjecture 6. The manuscript used here has SHA-256 `2012568bc0c255ec0c234cc5cbf8eb7081022987a52cef80eccb192a0f954a02`. See also [Hegyvári's dissertation, Conjecture 4.4](https://real-d.mtak.hu/1038/7/dc_1260_16_doktori_mu.pdf).

**Statement checked.** The conjecture requires $`\Delta((h+1)\times A)\le\Delta(h\times A)`$ at every adjacent pair of positive orders, for sets of positive integers. Each sum has exactly the indicated number of pairwise distinct summands. The gap is a limsup between consecutive elements of the indicated sumset. The [elementary counterexample](COUNTEREXAMPLE.md) proves the opposite strict inequality at one such pair for every sufficiently large starting order. The [smaller example](SPECTRUM.md) realizes a single exceptional order in the otherwise cofinite tail, for every starting order from 27 onward. These give one disproof of the same conjecture.

**Attribution.** Cinna Davis with OpenAI Codex, 11 December 2026. The [working record](https://github.com/1337isnot1337/solved-conjectures/issues/1359) and the [first full proof](https://github.com/1337isnot1337/solved-conjectures/commit/f45e5ddd5e548c99f886ba2adacf8bc59fcde556) document the construction. A search for families of digit sets closed under choosing three partners led to the eight rows. For the smaller example a search assigned residues to ten indices and selected omitted values by a finite set cover. Only the displayed witness is needed for verification. No optimality of the search is claimed.

## Checks of the argument

This is an author audit. **This audit predates the [Lean check of the exact spectrum](../../docs/verification/shared-lean-20261218.md#hhpgapspectrum).** No independent mathematical review or external refereeing is claimed. The [temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies.

- The fifth summand repeats a specific index. The digit calculation forces equality of the same two words in every column. The largest possible column is 44, just below the next number congruent to 22. Equal alphabets at different indices are kept separate by the labels.
- The count modulo $`q`$ isolates five words at a missing target, even when larger words could in principle appear. A matched omitted value equals the label sum over the integers. Congruence alone could shift the word target by one or more and invalidate the argument.
- In the cofinite direction, fixing the word count, the residue, the unused markers and the extra words leaves a single quotient that grows with the target. The free types exclude all extra types. A uniform threshold exists because only finitely many such choices are needed at each fixed order.
- At order $`h+1`$ in the smaller example only the class with five words can fail far out. The explicit omitted targets in that class are unbounded. Together these give gap two. The claim for all higher orders allows a separate threshold for each order.

### Reproduction

Run both scripts from this directory with Python 3 and assertions enabled.

```sh
python3 verify.py
python3 cross_check.py
```

[The certificate verifier](verify.py) enumerates the digit sumsets, the 2,002 and 48,620 multisets of five and nine decimal labels, all five-index matches modulo 900 and all 210 four-index candidates. There are ten matches and 119 admissible four-index patterns. The four residue checks use respectively 116, 154, 449 and 900 word-label sums. In every row the differences cover all 900 residues.

[The cross-check](cross_check.py) reads the displayed data from the two proofs, without importing the verifier. For each matching multiset of five types it follows all possible carries and records the same-type pairs still equal in every processed column. There is no reachable state with zero carry and all pairs separated after a positive number of columns. It also uses subset-sum dynamic programming on all 24 markers for the order-27 example. Of the 144 choices of order and word count at orders 27 through 32, all except order 28 with five words cover all residues by the indicated method. The general conclusions follow from the proofs.

## Bounded prior-resolution search

Checked on 11 December 2026, first when selecting the problem and again when preparing publication. No earlier resolution of this precise statement was found. This is a bounded search result.

- The source proves the two-to-three inequality and gives non-increasing subsequences in Proposition 7 and Theorems 8–9. Its Proposition 5 preserves finiteness of the gap. Our gap increases from one to two. The authors' earlier [2003 paper](https://doi.org/10.1515/crll.2003.055) concerns densities. See [Plagne's bibliography](https://www.cmls.polytechnique.fr/perso/plagne/publications.html) and the [Erdős library's record of Conjecture 6](https://erdosproblems.ai/wiki/library/additive_bases/hegyvari_2007_answer_question_burr_erdos_restricted_addition).
- Semantic Scholar and [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.1017/S0963548306008224) led to [Chen–Fang (2014)](https://doi.org/10.1016/j.ejc.2014.05.002) and [Fang–Cheng (2025)](https://doi.org/10.1016/j.disc.2024.114260). The former's abstract describes a set representing all of $`\mathbb Z`$ with arbitrarily large gaps at *each* restricted order. That example is unbounded below and has no finite-to-larger gap transition. The latter treats unions through a prescribed order. Related work on [restricted order two](https://doi.org/10.1016/j.disc.2023.113388) and [the density threshold](https://doi.org/10.1007/s40840-026-02103-8) also uses a different question. Bibliographic records and available abstracts were checked. The full Chen–Fang text was inaccessible and the OpenAlex citing-work endpoint rate-limited the search.
- [Erdős 880](https://www.erdosproblems.com/880) concerns gaps at the ordinary basis order. [Erdős 338](https://www.erdosproblems.com/338) and [Chen–Yang–Zhao](https://arxiv.org/abs/2611.33191) concern restricted order with unions of arities. Those pages, their forums, [Gao's work on 338](https://github.com/Leo66Gao/solved-conjectures/tree/main/erdos-338), and the [earlier threshold project](https://github.com/1337isnot1337/solved-conjectures/issues/1256) do not establish the adjacent exact-order inequality or its failure.
- Searches used the three surnames, DOI, “restricted addition”, “restricted sumsets” with gaps, “restricted asymptotic bases”, “restricted order”, monotonicity, and adjacent-order failure. Checks covered the repository branches, issues and PRs, author pages, DataCite including Valency, recent arXiv records, zbMATH, Omega issues, PRs and dev problem records, Principia Math, Lee Marshall's releases and results, Mathlib, formal-conjectures, open-math-agents, related personal repositories, Hexagon, Palomar, Justin Sun Prize records, the OpenAI collection, mathdiscoveries, the graph-theory-AI collections, open-problems-catalog and count-ex-machina. Also checked indexed forum and preprint reports including Erdős Problem a Day, aixiv, and the Wikipedia solved-problems list. Direct social search and several automated page requests returned limited or no usable text. No completeness of indexing is assumed.
