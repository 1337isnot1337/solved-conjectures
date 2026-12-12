# Audit of the rainbow two-triangle theorem for Cayley colorings

[Theorem](all-cayley.md) · [Palette reduction](transitive-palettes.md) · [Research commit](https://github.com/1337isnot1337/solved-conjectures/commit/d9449940c7e8353c4bb0153dcf838e2f0f7b5427) · [Issue 809](https://github.com/1337isnot1337/solved-conjectures/issues/809)

## Statement and source

Erdős and Tuza, [Rainbow Subgraphs in Edge-Colorings of Complete Graphs](https://doi.org/10.1016/S0167-5060(08)70377-7), Annals of Discrete Mathematics, 1993, pp. 81–88, singled out $K_4$, $C_6$ and $2K_3$ at six colors. The [Clemen–Wagner introduction, arXiv v1](https://arxiv.org/pdf/2303.15476v1#page=1) explicitly quotes the regular-coloring question. The [Erdős 811 record](https://www.erdosproblems.com/811) asks the eventual version. I checked the Crossref record and the quoted passage. Access to the original publisher chapter was limited to metadata.

The theorem treats two vertex-disjoint triangles using six different colors. It covers every admissible order with a transitive color-preserving group of order coprime to six, including every balanced Cayley coloring. A Hall subgroup also handles solvable transitive actions. The uniform positive-density conclusion is stronger than existence on these hosts. No general conclusion for arbitrary transitive actions or arbitrary colorings follows. In particular a [square-root transversal](README.md#a-square-root-bound-on-vertex-disjoint-rainbow-copies) already obstructs uniform positive density without hypotheses.

## Earlier work and bounded prior-art check

* Clemen and Wagner disprove the clique case. Six-cycle arguments, including the [separate Cayley theorem under issue 870](https://github.com/1337isnot1337/solved-conjectures/blob/d9449940c7e8353c4bb0153dcf838e2f0f7b5427/research/erdos-pyber-tuza-rainbow-six-cycle/ALL-CAYLEY.md), concern a different graph with the same number of edges.
* Earlier reductions include [coleski's Class A work](https://github.com/coleski/erdos811-class-a), the [Problem a Day report](https://www.erdosproblemaday.com/report/811) and the [December 6 manuscript by 6l5uar](https://doi.org/10.5281/zenodo.24894621). The latter treats the order-13 obstruction and balanced graphons. Neither supplies arbitrarily large exactly balanced finite counterexamples to the two-triangle question. The small counterexample is consistent with the present theorem since it contains complementary palettes, which transitivity would let us separate.
* On 12 December 2026 I screened the [problem thread](https://www.erdosproblems.com/forum/thread/811), related papers, arXiv, Crossref, DataCite including Zenodo, public proof repositories and registries, the Omega project, Principia, AI Math Results, [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/pull/8423), Mathlib and [open-math-agents](https://github.com/lefttosolve2/open-math-agents/pull/174407). I used author names, the DOI, the problem number, balanced rainbow colorings, disjoint triangles, $2K_3$, group and Cayley terminology. The author-site and citation-index searches were incomplete, including rate limits from OpenAlex and Semantic Scholar. I found no prior resolution of the transitive density statement. This is a bounded search.
* On the two branches and in issue and PR history the matching two-triangle result belongs to the present package. The earlier [normal Cayley argument](https://github.com/1337isnot1337/solved-conjectures/blob/21df052afe915ef5dfea7f6ef8bc400255f01aa9/research/erdos-tuza-rainbow-triangles/normal-cayley.md) assumes conjugation invariance and is superseded here. This supplement changes no full-resolution count.

## Proof checks

The argument uses pairwise uniformity of the orbit positions. It never assumes that three positions of the orbit are independent. The tripartite removal step is needed because small triangle density alone does not control a dependent sample. In the added potential difference, the two endpoints are the same four-slot function evaluated on positions shifted by one. Conditional on the starting vertex and the group element, a change of the independent sixth vertex cancels these terms exactly.

The [reproduction commands](all-cayley.md#verification-and-scope) use standard Python with integer arithmetic and assertions. The author replay on homelab gave the following results.

| Test | Result |
| --- | --- |
| [Palette enumeration](palettes.py) | 1,024 families, 13 classes, three survivors |
| [Four vertices](four_vertex.py) | 14,172 labeled patterns, score from 12 to 2,878 |
| [Five vertices](../../../results/erdos-tuza-rainbow-triangles/verify_five_palette_certificate.py) | 551 representatives, minimum 72, mean at most $-164735/9$ |
| [Five-point orbit](check_progression.py) | 126 step words, 90,798 extensions, minimum 16 |

The [five-vertex proof](FIVE-VERTEX-PALETTE-CERTIFICATE.md) and its two Python files reuse the earlier work under [issue 870](https://github.com/1337isnot1337/solved-conjectures/issues/870). A separate C++ implementation also ran the orbit check without taking color orbits, using the sign rules for palettes and the reversed direction of potential relaxation. It found 708 step words, 504,162 extensions and the same minimum. The Python verifier is sufficient by itself for the orbit step.

Computer-assisted written proof by Cinna Davis and GPT-6.3 Astra. Author checks only. The [owner's temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits publication without independent mathematical review. No Lean verification or external refereeing claimed.
