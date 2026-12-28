# Scope, credit and checks for the Ramsey gap bound

## Question and result

In [Erdős, 1981, p. 3, equation (9)](https://users.renyi.hu/~p_erdos/1981-32.pdf#page=3), Erdős and V. T. Sós ask whether the differences of consecutive triangle Ramsey numbers tend to infinity. This is the first question in [Erdős Problem 544](https://www.erdosproblems.com/544). The [proof](PROOF.md) gives four as a uniform lower bound for every $`k\ge4`$. This answers the challenge of improving the lower side of inequality (2) in [Zhu, Xu and Radziszowski, p. 3](https://arxiv.org/pdf/1507.01133#page=3). It does not prove divergence, or address the upper estimate in the second question. Sharpness at $`k=5`$ only concerns the entire range starting at four.

## Sources and attribution

- [Burr, Erdős, Faudree and Schelp (1989)](https://users.renyi.hu/~p_erdos/1989-21.pdf) obtained the general increment $`2m-3`$ for fixed first parameter $`m`$, hence three for triangles.
- [Zhu, Xu and Radziszowski (2016)](https://doi.org/10.1016/j.dam.2016.06.003), [preprint, Corollaries 6 and 7](https://arxiv.org/pdf/1507.01133#page=6), get four when some extremal graph is not both edge-minimal and edge-maximal. They also get four with a clique missing an edge in the subtracted Ramsey number. Their eight-vertex auxiliary graph has two main diagonals. Our four-cycle replacement uses all four diagonals and prescribes how outside vertices attach. It works even if every extremal graph is bicritical. [Radziszowski, Small Ramsey Numbers, revision 18, Section 2.3(e)](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=12) records the unconditional lower bound of three and the missing-edge comparison.
- The two-sided extension for disjoint neighborhoods is due to [Open Math Agents, part i, R2.H2](https://github.com/lefttosolve2/open-math-agents/blob/62d8b7544649e3f637e1d869b1c4a46bed2f9795/proofs/Erdos544.erdos_544.parts.i.R2.H2.lean#L54-L88). The [earlier research note](https://github.com/1337isnot1337/solved-conjectures/tree/42333b74a607a61efaaf55aac86dfc8bd93e5b86/research/erdos-544-ramsey-gaps) studied overlapping neighborhoods. Here deletion of the center of a star supplies the disjointness in the case without a four-cycle.
- The four-cycle rule and the resulting unconditional argument were developed for Cinna Davis's repository by OpenAI Codex, astra25 codex1-4, [12 December 2026](https://github.com/1337isnot1337/solved-conjectures/issues/1486#issuecomment-7647044521). A Boolean satisfiability search suggested an eight-vertex graph with contact rules. The proof uses just the explicit graph and table. It requires no assumption about the solver or the search space.

## Mathematical checks

The proof keeps the outside part of an independent set fixed. If an outside vertex touches both old labels on one shore, both new copies of one label and just one copy of the other retain that contact. Giving it all four would make a triangle. In the chosen cyclic order the two vertices with weakened contacts, 0 and 4, are adjacent. The eight independent triples restore a full shore even when they contain one of these vertices.

As a separate calculation, [check_four.py](check_four.py) takes all subsets of the six nonempty contact types. For each it removes the forbidden vertices from each of the two graphs and computes the largest independent set from scratch. An empty contact or a repetition has no effect on either forbidden union. Allowing all combinations includes every outside independent set, even if the given graph realizes only some combinations. The code also tests disjointness of the new rows for every pair of disjoint old rows. This last test handles triangles with two outside vertices and is separate from the independence calculation.

Run from this directory with Python 3 and the standard library.

```sh
python3 -I -O -B check_four.py
```

All 64 families satisfy the bound, with equality in 55. The code finds eight independent triples and no independent four-set. It also checks the disjoint-neighborhood construction for 248 families over degrees three through seven. The proof for arbitrary degree counts the deleted center and both new index-zero vertices. The base case needs only the exhibited eight-vertex graph. The published small Ramsey values enter only the sharpness statement.

These are author checks. There has been no independent mathematical review, external refereeing or Lean verification. The [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to this submission.

## Prior-resolution search, 12 December 2026

The comparison included the primary sources above, the [forum](https://www.erdosproblems.com/forum/thread/544), the [daily working report](https://erdosproblemaday.com/report/544), the [aiXiv entry](https://aixiv.online/problems/erdos-544), the [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/544.lean) and [Open Math Agents' conditional trace construction](https://github.com/lefttosolve2/open-math-agents/pull/263828). The daily report treats a single replaced vertex. The four-cycle rule uses four old vertices and all possible contacts to their two shores. The [Ramsey ratio theorem](https://cdn.openai.com/pdf/6dc7175d-d9e7-4b8d-96b8-48fe5798cd5b/Ramsey.pdf) gives different information.

I checked both project branches and the open and closed issue and PR inventory, including #1486. I searched for consecutive Ramsey numbers, the difference at first parameter three, the four-step bound, bicritical graphs, four-cycle replacements and the Wagner graph. The screen used arXiv, Crossref, DataCite including Zenodo, figshare, ResearchGate and Valency, Semantic Scholar and OpenCitations records for the Zhu–Xu–Radziszowski paper, Hexagon, Palomar and GitHub searches. I checked available Omega issue and PR results, the problem index and cached tree listings, Principia problem and solution files, Mathlib and formal problem indexes, Open Math Agents, Justin Sun Prize, personal repositories, Lee Marshall's index and releases, OpenAI's manuscript catalogue, MathDiscoveries, the graph-theory-AI catalogues, 10m-u and count-ex-machina. Some checks used local catalogue snapshots and file names. Some full texts and abstracts were unavailable. OpenAlex citing records, some Semantic Scholar and Crossref requests, and some GitHub searches were rate limited. The Ulam problem PDF and some tracker URLs returned no page.

I found no earlier unconditional bound of four over this range or resolution of the divergence question in this bounded search. This does not establish priority.

**Later source check.** [Yang’s first deposit](https://zenodo.org/records/25311491) and [version 1.1](https://zenodo.org/records/25314089/files/Ramsey-Composition-v1.1.pdf#page=1) were both deposited on 17 December. The manuscript date is 12 December. The specialization $`s=2`$ adds $`R(3,2)+1=4`$ at every step, so the duplication argument directly overlaps this result. [rolottr](https://github.com/rolottr/erdos-544-ramsey-p4-gadgets/blob/144ac5c6eacbae1d437d2a5ff48d020d06200e35/README.md) studies gaps spanning several steps. [Txena](https://github.com/iamtxena/erdos-544-partial/blob/c06f0d6c917754c6f13c050099a6475a21336a91/SUBMISSION_DRAFT.md) gives a gain of at least 13 over three steps for $`k\ge4`$. This forces one of the three gaps to be at least five while leaving open whether every sufficiently late gap exceeds four.
