# Sources and mathematical review

OpenAI Codex and Cinna Davis · 26 December 2026

A separate OpenAI Codex review reconstructed the ordinary theorem, the weighted reduction and disjoint-base theorem, and the packing argument. All three passed this internal mathematical review. They are written proofs. No computation is required and there is no Lean verification.

## Scope and prior work

Erdős, Problem 2, printed p. 361, <https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1>, attributes the general question to Lovász. The statement at <https://www.erdosproblems.com/628> agrees with Song's Conjecture 1.1 at <https://arxiv.org/pdf/2607.20376#page=1>. Two disjoint witnesses suffice since enlarging either side cannot lower its chromatic number.

Qian Peng and Peiwei Wu's preprint <https://doi.org/10.5281/zenodo.25025160> was deposited on 9 December 2026 and is dated 10 December. Theorem 1 gives the claw-free range $`t\le4s-3`$ for $`s\le t`$. Theorem 2 leaves three-cliqued and fuzzy antiprismatic graphs as alternatives for a smallest claw-free counterexample. Theorem 3 includes all unweighted induced Schläfli subgraphs and selected weighted families. Theorem 4 proves the ordinary non-orientable case for $`s\ge4`$ and treats a homogeneous clique meeting every triad. Section 9 on p. 17 identifies the outstanding ordinary non-orientable cases $`s=2,3`$ explicitly, at <https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L454-L457>.

Theorem 1 here covers both orders and all ordinary orientable antiprismatic graphs. The weighted theorem assumes disjoint base triads. These arguments do not resolve the separate question in Peng and Wu about arbitrary weights on non-three-cliqued Schläfli subgraphs at $`s=2`$.

Chudnovsky, Fradkin and Plumettaz (CFP), <https://arxiv.org/pdf/1309.1020>, seek a clique of small unspecified order whose deletion costs fewer colours than its size. Their 3.1 gives the recolouring argument in our proof. Their 5.5 applies in the single-base-triangle case of Theorem 2 because the blowup is ordinary, the selected fibre has size at least two, and deleting its base point leaves independence exactly two. For the path branch, CFP 6.6 gives order at most four, while 6.8 states a brace or triangle. Its proof invokes 6.6 with the four-vertex bound. Peng and Wu point out this difference on p. 9. Our proof uses the original cell definitions, then counts the gaps between one-hub terms directly. It makes no inference from an unspecified order at most four to a prescribed smaller side.

## Checks on the argument

* **Criticality.** The restriction preserves the strict chromatic gap and failure of the prescribed split. Balogh, Kostochka, Prince and Stiebitz cover independence two at <https://doi.org/10.1016/j.disc.2008.11.016>. A surviving triad connects the complement, the hypothesis needed for Gallai's order inequality in Stehlík, Corollary 2, <https://pagesperso.g-scop.grenoble-inp.fr/~stehlikm/papers/Ste03.pdf#page=1>. Chudnovsky–Seymour VI, 1.1, <https://web.math.princeton.edu/~pds/papers/claws6/paper.pdf#page=3>, supplies an $`s`$-clique. Longbrake–Tariq, <https://arxiv.org/pdf/2406.15164#page=3>, Definition 1.8, Lemma 2.3 and Theorem 1.11 then apply. The final extension of an arbitrary edge uses a common-neighbour set of chromatic number exactly $`s-2`$. The $`s=2`$ case uses failure directly.
* **Small cases.** Two disjoint triangles have a perfect cross matching in the prismatic complement. Each other vertex contributes to at most three of the six common-neighbour counts. The resulting bound $`n\ge2k+2`$ forces four surviving triads even at equality. Summing degrees on a triangle forces $`k\ge11`$. In the non-orientable branch we checked Preissmann–Robin–Trotignon, Section 3.3 and Theorem 4.1, <https://arxiv.org/pdf/1910.11001#page=22>. Three permutation diagonals in each of three arrays give nine colours for every induced support of the exceptional template.
* **Orientable branch.** Chudnovsky–Seymour I, <https://web.math.princeton.edu/~pds/papers/claws1/claws1.pdf#page=25>, gives both structural alternatives in 11.1–11.2. We checked the attachment traces on PDF p. 24 and the original cell rules on pp. 5–7. At path length parameter $`p=2`$, (P6)(4) still supplies the mate in $`M_3`$. An empty first matching forces $`p\ge3`$. At the shortest cycle $`p=5`$, the distance from cell six to cell one is five. In the case without a matched end the two surviving colours are calculated in the global successor order, allowing any permutation of the path's residue colours.
* **Rooks, hubs and weights.** In the rook term the two required distinct witnesses have only one possible location. Every additional matched edge of a hub term contributes its two off-triangle vertices to gaps by their projections. The outer gap uses equal labels, whereas an internal gap uses a shift by minus one. For two weighted base triangles these still give different sums. Extra copies of an endpoint contribute once, while the chosen representatives contribute zero. The last bound counts the entire weight on base triangles.
* **Packing.** Each application of Gallai after deleting independent triples retains one further triple in the relevant induced graph. The independence-two alternative uses Wang and Yu, <https://doi.org/10.1016/j.disc.2021.112781> and <https://arxiv.org/pdf/2008.08017>, with parameters $`t-1\ge s\ge4`$ and chromatic number strictly above the clique number plus one, within the published range.

## Search for prior resolutions

The 26 December 2026 search covered the problem and forum at <https://www.erdosproblems.com/forum/thread/628>, the papers above, arXiv, DataCite, forward citations through OpenAlex and Semantic Scholar, GitHub issues and proof repositories, and public AI-assisted mathematics catalogues. Search terms included the conjecture's name, Erdős 628, double-critical graphs, antiprismatic graphs, clique covers, prescribed splits and the authors' names. We compared the ordered and weighted statements against the December preprint. The forum census is finite. Song's even-hole-free theorem at <https://arxiv.org/pdf/2607.20376#page=2> does not cover this family. Two triangles sharing just one vertex, with no other edges, give a prismatic graph whose complement contains an induced four-cycle.

No earlier proof of the full ordinary antiprismatic statement surfaced in this search. Some requests to citation services were throttled, the direct Conjectures.io lookup timed out, and coverage of unindexed manuscripts, personal repositories and announcements is incomplete. The unrestricted problem remains open in the sources checked.

## Review record

The separate review used the following SHA-256 digests of the manuscripts before editorial changes.

| Manuscript | SHA-256 |
| --- | --- |
| Ordinary theorem | 61b3fbce3aa2a878ec1c4a55f88fc43fdd0795c3128cc1e810489893a44bc3d1 |
| Weighted theorem | b791bb787610bce4fd779345e47d1de1550e04d746de087385e434e388afab14 |
| Packing proposition | 7176d14a408f781e1a48478bce53e6875dfbcc9f008b5c68c2e458195d0e5fd7 |

The structural and prior-work checks used the Chudnovsky–Seymour I PDF with SHA-256 5184ba38a6a96c35f4a772cac47a83e01bca87db68d5130b3b35e787cd814d4c, the CFP preprint with SHA-256 9f4156e4a31032361134759f643b030c8f5a29ba70b15a3e4cadb03139502134 and the Peng–Wu archived PDF with SHA-256 faebd842046feb7815b97673b30483ace42cd985c7626253cbf48c424d86a523.

## Check of the weighted example

A further reading covered the illustration at the end of the weighted proof. No triangle uses a cycle edge, since consecutive labels differ. A triangle across three of the original parts would require two successive increments to equal one modulo three. These facts also check the cost certificate. The vertex of cost $`2/3`$ has neighbours only of cost $`1/3`$ and no two of them are adjacent. A cycle edge costs one and the remaining cliques have cost at most one. The total cost has ceiling $`mh+4`$, achieved by the stated partition. The five-cycle in the neighbourhood of the added vertex needs three cliques to cover it.
