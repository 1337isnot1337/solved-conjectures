# Audit of the independent-trace and separator results

12 December 2026. This is an author check of a written argument. There has been no independent mathematical review or external refereeing. The main theorems have since been [proved in Lean](FORMALIZATION.md). The repository owner's [temporary review permission](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) covers the missing independent review.

## Statements and source match

* [Holroyd and Talbot, Conjecture 12](https://arxiv.org/pdf/math/0307073), [journal article](https://doi.org/10.1016/j.disc.2004.08.028), ask for the maximum-star inequality for intersecting independent $r$-sets in every finite graph when $2r\le\mu(G)$, with a displayed strict clause for $2\lt r\lt\mu(G)$. The unrestricted target in [issue #348](https://github.com/1337isnot1337/solved-conjectures/issues/348) remains open in this work.
* [Borg and Holroyd, author version](https://staff.um.edu.mt/peter.borg/publications/paper1_final.pdf), [journal metadata](https://www.um.edu.mt/library/oar/handle/123456789/75621), [DOI](https://doi.org/10.1016/j.disc.2008.05.052). Their Theorem 1.5 treats a nonempty anchor. The next paragraph raises the difficulty of removing the anchor. Their Theorem 1.6 covers unanchored width three with **all** small sets of one common size. These are the statement numbers in the author PDF. See also [Borg's thesis, Section 8.1](https://oro.open.ac.uk/64072/1/13890019.pdf) and [Hurlbert's survey, Theorems 14 and 15](https://arxiv.org/pdf/2501.16144). The new [double-partition theorem](double-partitions.md) treats every unanchored width at least three, without size restrictions, including strictness at equality and positive rank weights. This answers the general anchor-removal problem for those widths. We do not assign a new conjecture number to the discussion between their theorems.
* The [independent-trace theorem](independent-traces.md) has a hypothesis on the selected family. In an arbitrary graph it does not assert that an independent set meeting all pairwise intersections exists. The [separator theorem](clique-trees.md) instead restricts the graph. The latter's chordality test is on the **complement**, while the later work on [ordinary coronas and well-covered chordal graphs](https://doi.org/10.5281/zenodo.25075310) has a different hypothesis.

## Dependencies and attribution

The arguments here were developed in the Codex research session recorded in [#348](https://github.com/1337isnot1337/solved-conjectures/issues/348). The main new steps are a comparison of weighted and unweighted trace ratios for each cyclic order, the extension count at a fixed available set, the combination of single-block and two-block equality tests, and the accounting for repeated supports across clique separators.

We use the following earlier results.

* Borg and Holroyd's Lemmas 3.1 and 3.2 give the compression and its intersection property. Lemma 3.3 reverses a compression giving a full star at a fixed rank. Theorem 2.3 is a sharp crossing-family inequality. We use its strict case with exactly three classes. The hypotheses include a bound on the number of classes. This is why rank two has a separate argument.
* Peng and Wu's [uniform trace paper, Theorems 2 and 3](https://doi.org/10.5281/zenodo.25019793) supplies the earlier mixed simplex estimate and the independent neighborhood witness case. In its Section 4 each outside set together with all available witnesses is maximal. This can fail for a nonfirst part of size greater than one in a double partition.
* Peng and Wu's [exterior-rank paper, Lemma 3](https://doi.org/10.5281/zenodo.25021477) identifies labels in disjoint bags. Their Section 8 treats a common-vertex condition and a boundary case with vertex multiplicity at most two. Our overlap criterion has no bound on vertex multiplicity.
* The precise weights used here are from [Peng and Wu's strict trace paper, Theorem 2.1 and Lemmas 2.2 and 2.5](https://doi.org/10.5281/zenodo.25029036). Its ordered-clique theorem has conditions on the permitted rows. The all-order average in its Lemma 2.2 is important to our support conclusion at exactly $2r$.

These are cited written results. No claim is made to have machine-checked their proofs.

## Proof checks

1. **Cyclic weights.** The comparison in (3) uses the unweighted ratio for each order before averaging. An interval count divided by its length can go down when it exceeds one. The argument only needs a one-sided crossing of a threshold at most one. The complement pairing proves that bound before the tilt is introduced. The denominator and all the multipliers of the order-dependent ratio are deterministic. Empty intervals contribute zero. Full intervals have as many starts as the circle has labels.
2. **Exact availability.** For an outside set $U$, extending $U\cup S(U)$ cannot create a newly available vertex of $O$ and cannot block an element of $S(U)$. Each counted one-step extension therefore stays in the same group, with at most $l+1$ ways back. The proof explicitly separates $l>p$, where dividing by a binomial coefficient of zero would be invalid.
3. **Boundary equality.** A weighted maximum forces total weight one and equality in every contributing comparison. This gives equality on $O$ at the top rank even if the optimal star center varies between ranks. In the single-block tests the difference of the two star coefficients is positive for rank at least two. The equality clause at size $2r$ is used only when the revealed side has positive count. Two other blocks exist precisely because the width is at least three. Their crossing test transfers back to the pure slice by upward closure. A smaller trace missing the center extends to a forbidden pure top-rank set. Reversal uses the original rank-by-rank compression, with the lower ranks recovered by meeting the full top star.
4. **Clique cuts.** The tree proof counts distinct supports, with the same colors reused away from a separator. The recovered set on a separator can strictly contain the actual intersection of a representative with the separator. It nevertheless meets all selected members since a clique cannot use both exclusive sides. Keeping all facets meeting the entire selection ensures a connected subtree. An unselected clique repeated in distinct kept components would have a disjoint witness joining them through one additional facet.
5. **Scope checks.** The two-block triple example shows why endpoint strictness cannot simply be asserted for every width. The independent pair example in the separator note rules out a stronger conditional rank interpolation. Neither is a counterexample to Holroyd–Talbot.

## Reproducible finite checks

From this directory run the following with Python 3.10 or newer. Both files use only the standard library, with explicit checks that also run under optimization.

```sh
python3 check_double_partitions.py
python3 check_clique_trees.py
```

The [double-partition checker](check_double_partitions.py) produced the following counts.

| Check | Scope | Comparisons |
|---|---|---:|
| Tilted trace ratios | 2,745 intersecting antichains on sizes one through five, reducing to distinct count profiles and testing all nonempty prefixes for the indicated parameters | 14,710 |
| Available-set extensions | All 4,096 graphs with a designated independent triple and three outside vertices, including 2,532 groups with some short outside sets | 16,343 |
| Equality at the boundary | 21 profiles of unanchored double partitions with largest admissible size six, all 1,024 orientations of complementary triples and three rank weight vectors | 64,512 |

All 168 equality cases in the last test have a common point on the positive-weight levels. That enumeration concerns maximal trace systems on the six distinguished labels. It does not enumerate all families on the original graph or replace the reversal argument. The [separator checker](check_clique_trees.py) independently exercises the cyclic comparison without the last level and the tree merges. Its scope is recorded in the [separator note](clique-trees.md#checks-and-remaining-questions).

## Bounded search for earlier resolutions

On 12 December 2026 the search used Holroyd, Talbot, Borg, the two article identifiers, double and unanchored partitions, complete multipartite components, independent traces, clique trees, chordal complements and the graph and hereditary formulations. The check compared both repository branches and the issue, pull request and comment inventories. The November private-clique work in #348, the star-center degree problem and the Hurlbert–Kamat thread are different statements.

The search covered author pages and thesis, the accessible Semantic Scholar forward records, Crossref, the Hurlbert survey, arXiv, DataCite including Zenodo, figshare and Valency Hub, the Peng–Wu papers above and [the general hereditary threshold and rank-five paper](https://doi.org/10.5281/zenodo.25068121). It also used the project venue list, including GitHub issue and repository searches, Principia's problem and solution files, the Omega tracker, Formal Conjectures, Mathlib and other formal archives, the Justin Sun Prize and open-math-agents, Lee Marshall's catalogue, OpenAI's manuscript index, graph and open-problem catalogues, Hexagon, Palomar, aiXiv, MathDiscoveries, Erdős-related sites and broader web searches. This is a bounded check. Some registries were screened only by titles, paths or indexed text. The OpenAlex forward query was rate-limited, some requests timed out, and the indexed record can lag a release. The author PDF provides the source statement. We found no general resolution of the unanchored problem above or of the unrestricted graph conjecture. Absence of a search match does not establish priority.
