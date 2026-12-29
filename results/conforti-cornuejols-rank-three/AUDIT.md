# Source comparison and proof audit

The author checked the proof on 14 December 2026. A second Codex worker
reviewed it on 15 December as recorded below. There was no external
refereeing, Lean verification or computer-assisted proof.

## Source and scope

Conforti and Cornuéjols posed the replication conjecture at the 1993
Bellairs workshop. [Cornuéjols, Conjecture 1.6](https://www.sfu.ca/~mdevos/notes/pack-cover/Cornuejols.pdf)
and [Abdi and Schwarcz, Conjecture 1](https://arxiv.org/pdf/2606.16543v2)
give the minor and capacity formulations. The
[ProofAtlas statement](https://www.proofatlas.ai/open-problems/#problem-conforti-cornuejols-packing-implies-mfmc)
uses infinite capacities for contractions. A packing in a contraction
lifts to original edges because the contracted coordinates have no upper
bound. The published question puts no bound on edge size. The
[theorem here](PROOF.md) imposes rank at most three and gives three
sufficient conditions and a restriction on all counterexamples of that rank.

The input on idealness is due to [Cornuéjols, Guenin and Margot](https://doi.org/10.1007/PL00011389).
The minimum-cover and mate arguments build on
[Abdi and Schwarcz, Lemma 8 and Theorem 14](https://arxiv.org/pdf/2606.16543v2)
and [Fischetti, Lemma 2.2](https://www.dei.unipd.it/~fisch/papers/2026_conforti_cornuejols_rank3.pdf).
The [deposit notice](https://zenodo.org/records/24968574) describes the preprint as AI-generated and unchecked by its depositor. We cite its statements for comparison. Our argument for the three-vertex condition includes the cover-two case directly.

Fischetti’s Theorem 1 treats rank at most three and ordinary covering
number at most two. His Theorem 4 also treats ideal clutters of rank at
most three where one vertex meets every triple, regardless of the shorter
edges. The first condition here permits a set of three vertices meeting the
triples and assumes the packing property. Neither prior conclusion gives
the link test or the bound of fifteen in this rank.
The additional argument uses the two endpoint packings of a pair of
vertices indistinguishable by minimum covers. The
[first research proof](https://github.com/1337isnot1337/solved-conjectures/commit/93680de505f5a11c579ffd1312c9c5c128299230)
required an ordinary three-vertex cover. The
[second proof](https://github.com/1337isnot1337/solved-conjectures/commit/479cdb592e1db57c346b39c6233cfc39424c383c)
introduced the link bound. The [triangle exclusion and dimension argument](https://github.com/1337isnot1337/solved-conjectures/commit/30e6660d8d6048b6e104efc08d996253a87629b8)
complete this package. The proof has Git blob
`7a0ed6c490ae4db881b203e6617c569ef390877b`.

## What was checked

1. Passing to a deletion-minimal failure keeps the packing property.
   A contraction can increase covering number. The argument for contractions
   instead uses the fact that each positive edge at a least gap is a triple.
   A contracted edge that shortened therefore cannot be used.
2. A minimum cover still has the same weight after transferring one
   capacity between equally labelled vertices. Other covers lose at most
   one. At positive donor capacity a putative integral packing saturates
   the donor, but the mate of any edge using the donor would exclude it.
   The tie break is needed to keep the labels unchanged at the next step.
3. At an endpoint the mate is taken at the adjacent interior split.
   Its cost at the opposite endpoint forces total pair capacity two.
   The combined list then counts every load twice. The mate counts prove
   linearity before the parity argument uses smaller weight sums.
4. When splitting an even family into two even parts, one original minimum
   cover certifies both fractional packing values. An ambient integral
   packing is allowed to use other edges. The two disjoint edges in the
   triangle argument come from a vertex deletion, which is a minor.
5. The unit bound in the link criterion alone cannot rule out ordinary
   nonpacking examples. The packing property is used at the all-ones
   vector and again on the six vertices of the proposed triangle.
6. The six-vertex argument uses the three old minimum covers to force
   every surviving edge to take one vertex in each of three pairs. The
   three original mates forbid three of the four complementary pairs
   of transversals. The fourth would require at least three excess
   incidences on the half-packing support, exceeding its budget of two.
7. The dimension count uses a real basis of minimum covers. A strict
   containment of labels stays strict on this basis, since equality on
   a basis implies equality on the span. With at most four basis covers,
   each triple has at most one heavy vertex. The four endpoint triples
   contribute none. The resulting bound handles even equality at the
   fifteen-vertex cutoff.

## Bounded prior-resolution screen

The [claim and updates](https://github.com/1337isnot1337/solved-conjectures/issues/2448)
record the initial screen. Before preparing this package I rechecked both
catalogues, the campaign and issue history, the authors' pages, recent
preprints and indexed repository hits. Queries included the author names,
replication, packing property, MFMC, Mengerian, rank three, three-uniform,
link matchings and covering number three. DataCite and OpenAlex returned
[Fischetti's cover-two result](https://doi.org/10.5281/zenodo.24968573).
The same preprint treats a common vertex for all triples and a two-part
gluing operation. The [ten-element test](https://arxiv.org/abs/2606.16543)
and the [uniform case of edge size two below ground-set size](https://arxiv.org/abs/2510.15864)
also have different hypotheses. I found no earlier proof covering the
stated reduction. Search coverage and API limits preclude an exhaustive
priority claim.

## Publication check, 15 December 2026

A second Codex worker checked the proof against the cited hypotheses and
[recorded the review](https://github.com/1337isnot1337/solved-conjectures/pull/2482#issuecomment-7718531160).
In the transfer between vertices with equal labels, a cover minimizing the
old weight still minimizes the new one. Since such covers together contain
every vertex, equality in the packing bound forces saturation even at the
endpoint splits. The subsequent six-vertex restriction uses only deletions.
This distinction matters because a subfamily chosen by dropping arbitrary
edges need not inherit the packing property. The cases with larger link
matchings and no three-vertex cover of the triples remain open in general.
