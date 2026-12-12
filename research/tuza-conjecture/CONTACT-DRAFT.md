# Draft exchange for two contacts at a one-red triangle

**Unreviewed working note, 12 December 2026.** [Issue 312](https://github.com/1337isnot1337/solved-conjectures/issues/312) concerns [Erdős 167](https://www.erdosproblems.com/167). In a finite simple graph, can all triangles be hit by at most twice the maximum number of edge-disjoint triangles? See [Tuza](https://doi.org/10.1007/BF01787705), the [earlier repository reduction](OVERLAP.md), [Vuong, arXiv 2612.12882v1](https://arxiv.org/abs/2612.12882v1) and [Song, Hexagon 2612.00916](https://hexagonmath.org/2612.00916). The aim was to improve the universal packing versus cover bound. I have no improved bound and have not determined whether the local observation below is already implicit in the recent papers.

## Setup

Use the one-red packing framework of Vuong, especially Section 4. Color the edges of a maximum triangle packing blue and other edges red. The red graph is triangle-free. Remove the edges of a maximum packing of triangles with two red edges and one blue edge to obtain $H$. Choose in $H$ a maximum packing $Q$ of triangles with exactly one red edge and extend it to a packing $P$ in $H$. Call an edge of $H$ free if it is outside the edges of $P$.

Write $abz$ for a member of $Q$ with red base $ab$ and blue gates $az,bz$. A free page $abx$ has two free blue sides $ax,bx$. Restrict attention to members with a unique free page. By a contact at $az$ I mean the following configuration, matching the two-gate case of the residual triangle analysis.

* A different member $acy$ of $Q$ has red base $ac$, blue gates $ay,cy$ and unique free page $acx$ with the same $x$.
* The triangle $azy$ has free red edge $zy$ and uses the two packed gates $az,ay$.

This note takes the contact configuration as a hypothesis. Extending the local conclusion to all the residual triangles requires the classification hypotheses of the source.

## Simultaneous exchange

Suppose there is also a contact at $bz$, with partner $bdw$, free page $bdx$ and free red edge $zw$. I obtain $y=w$.

Indeed, the partners must be distinct. If they were the same triangle it would contain $a,b$ and hence the already packed edge $ab$. The four labels $a,b,c,d$ are distinct. The identifications $c=b$ and $d=a$ reuse $ab$, and $c=d$ would give the red triangle $abc$. If $y$ and $w$ differ, delete $abz,acy,bdw$ from $Q$ and insert
```math
azy,\qquad bzw,\qquad acx,\qquad bdx.
```
The first two triangles use four distinct packed gates and two distinct free red edges. The last two use the two released red bases and four distinct free blue edges. Thus the four are edge-disjoint and disjoint from the retained packing. Each has exactly one red edge. This contradicts maximal cardinality of $Q$.

Consequently, when both gates support contacts, every such contact uses the same red edge $zy$. Fix a contact on one side and apply the argument to every contact on the other side, then reverse the roles. The partner on the $a$ side is unique since the packed gate $ay$ belongs to only one member of $Q$, and likewise at $b$. If just one side supports contacts, that gate meets them all. Hence one edge per source suffices for its incident contacts, allowing the red edge as an option. In the two-sided case $a,b,y,z$ span a complete graph, so this case disappears in a graph without a four-clique.

## Unfinished directions and limitations

The exchange saves no quantified fraction of the global cover budget by itself. In the weighted combination of covers in Vuong, one needs a saving that survives the zero-slack cases. A possible test would compare the probability of paying for a common red edge with that of paying separately for the two gates under a random cut. The effect of the private hinges, repeated pages, singleton blocks and the other cover inequalities still needs accounting. The local choice may charge an already covered triangle twice.

For the original packing in a graph without a four-clique, a tempting strategy was to cover a base and one gate per member with a private page. A residual triangle using three packed gates may obstruct these choices simultaneously. A swap at two gates can fail if two proposed replacements share an outer side. If the two contacts also depend on other packed triangles, those triangles may themselves have incompatible replacement pages. I have no argument excluding this coupled obstruction or treating members without a private page. No claim of a solution of the unrestricted or four-clique-free case is made.

The preliminary search covered the problem forum and sources cited there, recent papers and their references, Semantic Scholar, Hexagon, the repository and issue history, formal libraries and problem databases including Conjectures.io. It was bounded and concerned the original problem. A separate novelty and proof audit of this draft is outstanding.
