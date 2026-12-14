# Prior art and formalizations, 14 December 2026

[Per-record search ledger](../../prior-art-screen-20261214.tsv) · [Lean evidence and chronology](lean-credit.md) · [Catalogue](../../../CONTENTS.md) · [29 November audit](../prior-art-audit-20261129/README.md)

**One additional earlier resolution changes the ranking.** The signed-set strictness theorem for a common alphabet had already appeared in a paper by thriller1982. The [earlier preprint](https://github.com/thriller1982/borg-signed-sets-chang-liu-liu-equality/blob/fac5524540503b24a46cf8ed17f02a3d74d998d4/PREPRINT.md#1-statement) and [deposit](https://doi.org/10.5281/zenodo.25055371) date to 10 December. The [local research thread](https://github.com/1337isnot1337/solved-conjectures/issues/2278) began on 14 December. The ranked catalogue loses one entry, going from 341 to 340 in this snapshot.

## Why the signed-set claim changed

The earlier result allows an arbitrary positive weight per domain. Set every weight to one. Its equivalence classes of coordinates are exactly the classes with identical base stars. Its maximizing classes then have largest base star. For three or more labels every maximizer is a star. For two labels, a maximizing class of size at least three admits a non-star antipodal selector, and this is the only obstruction. That includes the full exception in the later proof. Both arguments use equality in the ordered Chang–Liu–Liu inequality and Fourier support. This establishes public priority. It does not establish that either author saw the other proof.

A weight fixed on a domain does not permit arbitrary changes in probability between two signings of that same domain. The [revised page](../../../results/borg-signed-set-strictness/) keeps the extensions to heterogeneous alphabets, biased labels and the specified templates as supplements. The [comparison](../../../results/borg-signed-set-strictness/AUDIT.md) links the superseded argument in history. No first-proof claim is made for those supplements here.

## What the screen covers

The [base tree](https://github.com/1337isnot1337/solved-conjectures/tree/0241d20af6277e6f5f089649d3f0d0a4b7267503) has 533 result directories, including all 341 then-ranked records. The ledger also contains 19 additional pages or packages from the contents and partial-results indexes, seven archive records and two [linked research consequences](https://github.com/1337isnot1337/solved-conjectures/tree/32a976dda4c8ea51306f7178f87f311023ab01e8/research). One of the seven archives is explicitly an unresolved calculation. The 561 records are units of review, not a count of solved problems. Ranks include ties. A directory with several subtheorems, such as [Erdős–Gyárfás covers and cuts](../../../results/erdos-gyarfas-abelian-covers/), gets one row. Repeated archive copies are grouped with their result. Unpublished campaigns on the working branch are outside this catalogue screen.

| December review | Records | Interpretation |
|---|---:|---|
| Earlier resolution | 1 | The earlier theorem implies the local claim. See the correction above. |
| Lean comparison | 17 | The [proof register](lean-credit.md) distinguishes solved questions, overlapping witnesses, restricted goals, supporting lemmas and later formalizations. |
| Scope compared | 64 | The final column records the comparison or scope limit. Some comparisons use abstracts or existing source audits. |
| Search leads | 345 | A source identifier, registry or text match merited a pointer. Its mathematical significance remains open. |
| Metadata screen | 134 | No lead retained by the filters. No determination of priority. |

The [November review](../prior-art-audit-20261129/README.md) supplies 229 matching historical dispositions, preserved separately. Its verdicts apply to the statements then examined. A historical “clear” is not a December clearance. This review does not certify novelty for the remaining entries. Search coverage and direct proof review are different, especially for packages expanded since their first commits.

## Comparisons that affect interpretation

| Claim | Earlier or parallel work | Scope retained |
|---|---|---|
| [Erdős 1075](../../../results/erdos-1075-uniformity-four/REVIEW.md) | [Qiyuan Gu](https://zenodo.org/records/22667633) disproved the conjecture for all uniformities at least five, leaving three and four. | The four-uniform argument adapts Gu's construction. A disproof of the universal statement was already known. |
| [Erdős 917](../../../results/erdos-917-critical-graphs/REVIEW.md) | [Gu's December paper](https://hexagonmath.org/pdf/2612.00037v1) already gives a disproof in other colors. Substituting nine into its odd-case formula gives one third. | The nine-color construction gives two fifths. This distinction matters even though both papers discuss the same problem number. |
| [Erdős 811](../../../results/erdos-tuza-rainbow-triangles/) | [6l5uar's table](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/README.md) leaves the two-triangle target open in general. | The six-color argument needs degree parameter at least 104 and no extra structural condition. |
| [Erdős 805](../../../results/erdos-805-local-ramsey/) | [Yi Yu](https://doi.org/10.5281/zenodo.24701870) excludes an arrangement of many blocks with extreme cross densities. | The conclusion here excludes every fixed logarithmic power without assuming those blocks. |
| [Bell–Skandera](../../../results/bell-skandera/) | [Vadim Genkin](https://doi.org/10.5281/zenodo.24827063) treats degrees through 12. | The local proof has no degree ceiling. Credit the finite result separately. |
| [Matrix rings](../../../results/akbari-ghandehari-hadian-mohammadian-commuting-graphs/) | [Shahverdi and Shahverdi](https://arxiv.org/abs/2610.37150) handle all even sizes. | The reduction is credited. The odd-prime argument supplies the missing case. |
| [Erdős 1033](../../../results/erdos-1033-triangle-degree-sums/) | The [external Lean development](https://github.com/ukniusanqian-alt/erdos1033-k3-lean/tree/342e35ca5ffd6d5c2a92985eca8f077caa6f3c1b) gives 4574/3125 and an exact value at 3682. | The coefficient 1.46368 is below the local 1.463877226961… . The exact finite value is a distinct achievement. |
| [Erdős 611](../../../results/erdos-611-clique-transversals/) | [liuhua3251](https://github.com/liuhua3251/erdos-611-clique-transversal/tree/3b03dee34e0af2fa3961d581071a4f351b636a05) formalizes the threshold for a single common vertex and its sharpness. | A linear lower bound on the size of a necessary transversal asks for more than failure of a single common vertex. |
| [Partial Hasse polynomials](../../../results/bogo-li-pi17-partial-hasse/REVIEW.md) | The [Lean solution](https://github.com/lefttosolve2/open-math-agents/blob/8be84599ad8c8ed3e78e4bb2142cf3161b722aff/proofs/arxiv-2601.16944.lean) reflects the coefficients of the polynomial defined in its challenge. | The geometric identification, nonvanishing and behavior at exceptional primes need their own arguments. |
| [Ordered set partitions](../../research-results/alexandersson-ordered-set-partitions/PROGRESS.md) | [Bowen Zuo](https://doi.org/10.5281/zenodo.24574689) and [Scott Schubr](https://doi.org/10.5281/zenodo.24575151) give overlapping interlacing results after the 26 November archive. [Chengyi Fang](https://zenodo.org/records/25117011) gives the full theorem. | The archive already credits the completion. Edge asymptotics and a full interlacing theorem have different quantifiers. |
| [Parking polytopes](../../research-results/hill-luo-trinh-vindas-melendez/cube.md) | [Khaled Abdelli](https://doi.org/10.5281/zenodo.25154713) reports dimensions three through six. His [Lean source](https://github.com/1khvled/b-parking-magic/blob/480d0de9f67e6d9c3fe1226fd4ff3a398484eb0c/BParkingMagic.lean#L390) has endpoints in dimensions three and four. | The archived cube argument reduces the first parameter in general dimension. The finite-dimensional results do not remove the general boundary hypothesis. |

The [Bressoud–Goulden](../../../results/bressoud-goulden-unimodality/), [Fu–Tang–Han–Zeng](../../../results/fu-tang-han-zeng-gamma/) and [Jin–Nebel](../../../results/jin-nebel-unimodality/) records credit Yassine Smara's own contributions. Finding another deposit by that contributor is consistent with those credits. The two complexity consequences at the top of the [contents](../../../CONTENTS.md) explicitly take a separation theorem as an input.

## How to use the ledger

* Each row gives a repository path, pre-correction rank when applicable, title, a commit and its recorded time, a source or tracking link, review files where found, older verdict and source, queries with hit totals, selected leads and the December assessment. The time is a navigation aid from path history. A commit can predate publication, a result can move, and a supplement can postdate its directory. Use releases, discussion timestamps and source versions for priority.
* Repeat the 1,088 recorded queries with the [DataCite DOI API](https://api.datacite.org/dois) using `query` and `page[size]=50`. Author names, distinctive title terms, and Erdős numbers where available supplied the queries. They returned 30,006 rows before deduplication. **494 queries had more hits than retrieved.** Creation dates describe DOI records. They need not be the first public dates. Different spellings, repositories without DOIs and preprints outside the index can be missed.
* For the core 552 records, I compared titles, abstracts or identifiers against snapshots of [Hexagon](https://hexagonmath.org/) (4,063 records), [Palomar](https://palomar-registry.org/) (2,755), and the indexes below. The nine extra rows received separate DataCite and scope checks. The search favored uncommon shared words in titles, with a smaller contribution from abstracts and a bonus for a shared Erdős number. The ledger shows up to three selected metadata leads, generally preferring earlier dates. Similarity is a retrieval aid. It can surface unrelated subjects or miss identical theorems with different notation.
* The source scan used arXiv and DOI identifiers, problem numbers, filenames and selected text. The index column gives paths relative to the pinned projects or an OpenAI family number. A shared reference often means that two papers cite the same question. The 1,426 distinct arXiv identifiers matched 24 Open Math Agents proof filenames among 70,180 tree entries. I checked the corresponding Lean statements for quantifiers and conclusions. Only a subset reached [local compilation and kernel replay](lean-credit.md). The other repositories' verification claims are attributed to their sources.
* For any remaining lead, compare the primary theorem and hypotheses, check both implications, and locate the earliest public version of each argument. Treat credited adaptations, reuse of a supplied statement and evidence of copied proof text separately. No independent second review of this December audit was performed.

## Pinned indexes

| Code | Search material |
|---|---|
| omega | [the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing/tree/cc22d70957dc1a94712fb27c8d8f6952fbb4c16d) · 2,979 problem records |
| prin | [PrincipiaMathOrg/math-solutions](https://github.com/PrincipiaMathOrg/math-solutions/tree/a1b33719539381f690f2658716ce496d796bd7c9) · 1,254 documents |
| deep | [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/7b465cb0ddde5a4b2c23aad4f2c545ce8600ae14) · 2,123 files |
| lm | [LeeMarshall1113/ai-math-results](https://github.com/LeeMarshall1113/ai-math-results/tree/be0958ceb77c338c761095e405f086da110fca93) · 98 documents |
| ten | [10m-u/open-problems-catalog](https://github.com/10m-u/open-problems-catalog/tree/ca8d4d44ba3db527f19f28928c240168f545ecfe) · 560 documents |
| count | [suvrit/count-ex-machina](https://github.com/suvrit/count-ex-machina/tree/f686e157172ff406e6abf0843d4a9559d9dad5b8) · 76 documents |
| oma | [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents/tree/8be84599ad8c8ed3e78e4bb2142cf3161b722aff) · proof paths and matched challenges |
| openai | [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) · 373 numbered summaries parsed |

If you rely on this review, please cite [Cinna Davis’s project](https://itsdavis.com/) and the [specific record](https://github.com/1337isnot1337/solved-conjectures/tree/main/docs/verification/prior-art-audit-20261214) and credit the original authors of the result or formalization. When author context helps, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
