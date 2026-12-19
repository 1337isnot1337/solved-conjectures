# Prior-resolution audit, 29 November 2026

This audit checked every ranked entry in the README Results table for an earlier public resolution by someone else. The table at `f58b5be5` had 198 entries. Eight had one, and they are now unranked later derivations under the collection's policy. Their files stay, and each proof opens with a prior-work note that links the original source. The per-entry outcomes are in [`verdicts.tsv`](verdicts.tsv).

## Method

Each entry's landing page, proof, sources and audit files were compared with the exact statement in its primary source. The searches covered:

- DataCite records, which include Zenodo, figshare and ResearchGate deposits.
- hexagonmath.org and the Palomar registry.
- arXiv, and forward citations of each primary source in Semantic Scholar and OpenAlex.
- Local copies of public AI-proof collections: the Omega Institute's `trureturing` problem records, together with searches of its issues and pull requests; Principia Math's `math-solutions`; Lee Marshall's `ai-math-results`; `google-deepmind/formal-conjectures`; the Justin Sun Prize submissions; `mnn31/erdos-lean`; and OpenAI's manuscript index.
- erdosproblems.com and OEIS histories where relevant.

Dates are server-side: DataCite creation, arXiv version 1, GitHub issue and pull-request creation, and GitHub push records. Our own dates are the first repository issue or commit with the result.

## Unranked entries

| Entry | Earlier source | Earlier date | Ours |
| --- | --- | --- | --- |
| [Nuttall's conjecture](../../../results/nuttall-cumulants/PROOF.md) | F. C. P. Kessler, Zenodo, [doi:10.5281/zenodo.21986959](https://doi.org/10.5281/zenodo.21986959), Theorem 6.2 | 17 Aug 2026 | 20 Nov |
| [Ma–Tang’s random subset-sum threshold conjecture](../../../results/ma-tang-random-subset-sums/PROOF.md) | A. Koide, figshare, [doi:10.6084/m9.figshare.34528845.v1](https://doi.org/10.6084/m9.figshare.34528845.v1) | 15 Oct 2026 | 24 Nov |
| [Heim–Neuhauser’s ordinary D’Arcais root conjecture](../../../results/heim-neuhauser-ordinary-darcais-root/PROOF.md) | H. Wu, Zenodo, [doi:10.5281/zenodo.24246361](https://doi.org/10.5281/zenodo.24246361), Theorem 2 | 15 Nov 2026 | 24 Nov |
| [Juhnke’s arbitrary-step lattice-path log-concavity conjecture](../../../results/juhnke-lattice-paths/PROOF.md) | Principia Math, MathDB 405093, [Lean proof](https://github.com/PrincipiaMathOrg/math-solutions/blob/d666d137cffe0919704062a655d41d3bd86bce6f/mathdb/Principia/MathDB/Problem405093.lean) | 26 Oct 2026 | 24 Nov |
| [Welton–Khudairi–Tuite lower general position product conjecture](../../../results/welton-khudairi-tuite-lower-gp-product/PROOF.md) | R. Zhang, Zenodo, [doi:10.5281/zenodo.23383004](https://doi.org/10.5281/zenodo.23383004) | 15 Oct 2026 | 26 Nov |
| [Zhang's Question 8.4](../../../results/zhang-deletion-values/PROOF.md) | Omega Institute, [`trureturing` pull request 13635](https://github.com/the-omega-institute/trureturing/pull/13635), Lean proof; also Y. J. Peng, Zenodo, [doi:10.5281/zenodo.24363090](https://doi.org/10.5281/zenodo.24363090) | 6 Oct and 19 Nov 2026 | 20 Nov |
| [CUT Family B](../../../results/cut-family-b/PROOF.md) | Omega Institute, [`trureturing` issue 19829](https://github.com/the-omega-institute/trureturing/issues/19829) | 21 Oct 2026 | 18 Nov |
| [Wang–Yang's conjecture](../../../results/wang-yang/PROOF.md) | D. S. P. Salazar, [arXiv:2607.09868](https://arxiv.org/abs/2607.09868), §7.3 | 10 Jul 2026 | 20 Nov |

Two of these are judgment calls. The CUT Family B issue gives the same proof but asserts one finite range of residues from the first-period table instead of writing it out. Salazar's paper answers the open problem that Wang and Yang pose after Conjecture 1.10. The representation in its proof, together with Hardy's theorem, refutes the conjecture, but the paper does not state that consequence. Both follow the rule applied earlier to the Han–Sabag–Kostina–Hassibi entry.

## Overlaps that do not remove an entry

- **Later third-party work.** Thirteen entries have overlapping third-party results dated after ours. Priority stays with this repository. The closest are Zhu's Jacobi–Stirling disproof, which came 6 minutes after our issue, and the five-speed spectrum, which came 3.5 hours after our publication.
- **Earlier partial results.** Twenty-three of the kept entries have earlier partial results: special cases, one clause, or weaker forms. Most were already credited in the entry's files.
- **Classical tools.** The Nathanson Sidon-systems answer can also be derived quickly from the Bose–Chowla theorem. The Dospolova–Germanskov–Zaporozhets refutation can be assembled from several results of Long and Sudakov's identity. Both sources predate the questions and do not address them, so the entries stay. The derivations are already disclosed in the entries' audit files.

Earlier partial work found by this audit and not yet credited in the entry files:

- Kumar, [doi:10.5281/zenodo.24430898](https://doi.org/10.5281/zenodo.24430898), for the eventual-monotonicity clause of the Cyrusian–Kaplan entry.
- Yonezu, [doi:10.5281/zenodo.24053986](https://doi.org/10.5281/zenodo.24053986), for the 123-avoiding case of the big-descent entry.
- Lee Marshall's Theorem B1 for the six-speed spectrum entry.
- Van Doorn's Proposition 2 on the erdosproblems.com forum, and Yu and Chen's earlier irrational-ratio proof, for the Hegyvári entry.
- Seamons, [doi:10.5281/zenodo.23288280](https://doi.org/10.5281/zenodo.23288280). This contradicts the Lángi–Wang page's remark that the general nonconvex Steinhaus problem remains open.

## Partial results

The same venues were checked for the 32 entries in the README list of partial results on open problems. For each entry the screen asked three questions: whether someone had published the same partial theorem earlier, whether the full problem had been resolved, and whether earlier work covered part of the claim. Per-entry outcomes are in [`partial-verdicts.tsv`](partial-verdicts.tsv).

- **Removed from the list:** Bourin's crossed-Heinz conjecture. [Tian and Xu](https://arxiv.org/abs/2611.35532) proved it in full on 26 November 2026, the day before the partial theorems here were published.
- **Later derivation within an entry:** the Stanley page on proper trees of diameter six. [Kyf-eng](https://github.com/Kyf-eng/diameter-six-chromatic-trees) proved the result for every tree of diameter six about twelve hours earlier, with a Lean proof.
- **Resolved later:** Komjáth's property B problem was answered affirmatively by a Lean proof merged on 28 November 2026, after our partial results.
- **Earlier partial work now credited:** shifted Lonely Runner (Callens), Erdős's four-cycle threshold (Walters et al.), Hadamard 2396 (Kumar; Blackthorn), Erdős–Hammer (Savova), wild number (AFTD), two-speed insertion (Allikvere), and Stanley tree reconstruction (Carptopus; Atwell).

**6 December follow-up.** The [source comparison](../../erdos-sauer-research.md#leading-asymptotic-from-earlier-work) confirms that Basit et al., Theorem 1.10, and Rödl, Schacht, Siggers and Tokushige, Theorem 1.1, already imply the leading Erdős–Sauer asymptotic. The page records the stronger large-uniformity overlap with Guruswami and Sandeep and retains its explicit packing savings and bounded-overlap result. The exact unrestricted question remains open.

### Erdős 624 correction

**12 December 2026.** The screen missed [the disproof of Erdős 624](https://conjectures.io/results/6f349986-c876-4902-8b27-52f19652d5cb), certified on 19 November before the repository’s work. Its bounded gap transfers to the original exterior formulation. We removed the set-mapping entry and corrected the partial verdict.

The [certified source](https://conjectures.io/results/6f349986-c876-4902-8b27-52f19652d5cb/solution/download) gives an unrestricted coloring on $`2^d`$ points for each multiple $`d\ge 200000`$ of 100. Every set of at least $`h=d+1217`$ points sees every color on its subsets. For any sufficiently large $`n`$, take the least such $`d\ge\log_2 n`$, restrict to $`n`$ points and map the palette onto them. To meet the [original exterior rule](https://www.renyi.hu/~p_erdos/1968-01.pdf), change the value of each proper subset naming one of its members to any point outside it. For each desired color $`c`$, any $`(h+1)`$-set contains an $`h`$-set avoiding $`c`$. A subset of that smaller set naming $`c`$ keeps its value. Thus $`H(n)\le d+1218\lt\log_2 n+1318`$, contradicting the conjectured divergence and superseding our upper bound.

## Limits

- The journal version of the Babai-spectra source, Discrete Math. 349 (2026) 114721, could not be read. Its abstract and arXiv version leave Conjecture 2.1 open.
- Lazzarini's 2015 thesis and the March 2026 revision of Steinerberger's problem list could not be retrieved.
- Forward citations of Erdős–Galvin–Hajnal (1975) and Gyárfás (2002) are not indexed.
- Search indexes miss unindexed and private work. A clean result is not a certificate of priority.
- ResearchGate pages and posts on X were not readable by the screens.
