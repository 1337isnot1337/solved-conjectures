# Erdős–Gyárfás: mixed triangle blow-ups and fractional cycle double covers

**Status.** Restricted structural theorem. The original written self-audit predates the [partial Lean formalization](FORMALIZATION.md) of the counting argument. No unrestricted resolution, independent mathematical review or priority claim. The planar claw-free case is already known.

Let $`H`$ be a finite connected simple cubic graph equipped with a fractional cycle double cover, nonnegative weights on simple cycles with total weight two through each edge. Let $`F`$ be the total cycle weight, $`n=|V(H)|`$, and $`\chi=F-n/2`$. For every edge of $`H`$, independently choose either to join its two corresponding triangle ports by an edge or to identify those ports to one vertex. Each vertex of $`H`$ has one triangle, with one separate port for each incident edge. Call the two choices linked and fused. If the resulting graph has no cycle of length 4, 8, or 16, then
```math
11\,|V(H)|\le -130\chi.
```
Equivalently, in the absence of these lengths, every fractional cycle double cover of the skeleton has total weight at most $`27n/65`$ in cycle weights. Any cellular embedding on a closed surface in which every face boundary is a simple cycle supplies a cycle double cover, with $`\chi`$ its Euler characteristic. Thus all such blow-ups for $`\chi\ge0`$ have a power-of-two cycle; for each fixed surface the same conclusion holds once the skeleton is large enough. No face-intersection or orientability condition is required. The conclusion concerns the mixed blow-up, not the arbitrary cubic skeleton itself.

## Lifting a cycle, with fused chords accounted for

Let a skeleton cycle have length $`\ell`$, with $`a`$ linked edges on the cycle. Following the cycle with one edge at each triangle plus its $`a`$ link edges gives a simple cycle of length $`\ell+a`$. The base vertices are the ports of edges on the skeleton cycle, distinct except for the intended identification of the two ports on a fused cycle edge. In a traversed triangle a detour through the third port adds one edge. A third port cannot equal a base vertex, since it belongs to an edge outside the skeleton cycle. The only collisions between third ports occur at the two ends of a fused chord; these conflicting pairs are disjoint because a cubic vertex on a cycle has exactly one unused incident edge. If there are $`b`$ fused chords, choose at most one end for each and any of the remaining detours. This yields every integer length in
```math
[\ell+a,\ 2\ell+a-b],\qquad 0\le b\le\lfloor \ell/2\rfloor.
```
This direction of the cycle-spectrum formula is already in [erdos-sweep and Keerthan, Theorem 3 and Lemma 7](https://isitsolved.com/journal/2612.00779/power-of-two-cycles-in-claw-free-graphs-cubic), following the link-only cubic-claw-free correspondence of [Nowbandegani, Esfandiari, Shirdareh Haghighi and Bibak](https://arxiv.org/abs/1109.5398). The surface argument below is the part at issue here.

## Short skeleton cycles are vertex-disjoint

Assume no lengths 4, 8, 16 occur in the blow-up. A skeleton triangle has no chord and its interval contains 4 if $`a\le1`$, otherwise 8. Thus the skeleton has no triangle; a skeleton quadrilateral is then chordless and its interval contains 8. There are now no skeleton cycles of length 3 or 4, so cycles of lengths 5, 6 and 7 are chordless. The interval for a 5-cycle contains 8 unless $`a\ge4`$; that for a 6-cycle contains 8 if $`a\le2`$ or 16 if $`a\ge4`$; and a 7-cycle always gives 8 or 16. For an 8-cycle, if $`b=0`$ then the interval contains 16. A fused chord in an 8-cycle must be antipodal (a shorter chord forms a triangle or square), hence belongs to two 5-cycles. Since each 5-cycle has at most one fused edge, all eight ring edges are linked, and the lower endpoint is exactly 16. Consequently every skeleton cycle has length 5, 6, or at least 9. Each pentagon has at least four links and each hexagon has exactly three.

Any two distinct simple cycles through a cubic vertex use two of its three incident edges each. They therefore share at least one edge. More generally, their symmetric difference is 2-regular on its support: each vertex lies on neither cycle, one cycle, or both cycles using either the same pair or two different pairs of edges.

First consider two short skeleton cycles sharing exactly one edge. Their symmetric difference is one simple cycle of length $`\ell=8,9,10`$ for type 5+5, 5+6, or 6+6. For 5+5 the length-8 case is already impossible. For 5+6 the number of links on the boundary is at least $`4+3-2=5`$ and at most 7. Indeed if the shared edge is linked the total of at most eight loses two; if it is fused the pentagon has only four links. Thus $`9+a\le16`$ and $`18+a-b\ge18+5-4>16`$. For 6+6 there are four or six links, and $`10+a\le16`$ and $`20+a-b\ge20+4-5>16`$. Again the lift yields length 16. The chord bound here is included explicitly: the outside boundary need not be chordless.

If two short skeleton cycles share $`k\ge2`$ edges, their symmetric difference is a nonempty 2-regular graph with at most eight edges. It is nonempty because the cycles are distinct. This argument also allows shared paths. Since the girth is at least five, it must be a single simple cycle. For two pentagons, $`k=2`$ gives a 6-cycle whose link count is at least $`4+4-2k=4`$, a contradiction. If their lengths are 5 and 6, $`k=2`$ gives length 7. For two hexagons, $`k=2`$ gives length 8 and $`k=3`$ gives length 6 with even link count $`6-2s`$, where $`s`$ counts shared linked edges; a surviving 6-cycle needs exactly three links. These contradictions show that no two short skeleton cycles even meet at a vertex.

## Euler count

Let $`f_5,f_6,f_\star`$ be the total weights of covering cycles of length 5, 6, and at least 9, so $`F=f_5+f_6+f_\star`$. Counting edge uses and using cubicity gives $`n=2(F-\chi)`$ and $`\sum_C(6-\ell(C))=6\chi`$. It follows that $`f_5\ge3f_\star+6\chi`$.

At any cubic vertex, the total weights of covering cycles using its three incident pairs are each one: their three pairwise sums are two by the edge-cover equations. In particular every individual short cycle has weight at most one. Since the short skeleton cycles are pairwise vertex-disjoint, $`5f_5+6f_6\le n`$, or $`3f_5+4f_6\le 2f_\star-2\chi`$. Combining gives $`7f_\star+4f_6\le-20\chi`$. In turn
```math
3F\le5f_\star-f_6-2\chi\le -\frac{114}{7}\chi,\qquad
n=2(F-\chi)\le-\frac{90}{7}\chi.
```
Equivalently $`7n\le90(n/2-F)`$, so $`F\le19n/45`$. A cellular embedding with simple facial cycles has $`F-n/2`$ equal to its Euler characteristic by the cubic degree sum and Euler's formula.

## A parity improvement for weighted nonagons

Write $`S=5f_5+6f_6`$ and $`f_9`$ for the total weight of 9-cycles. Mark the edges of all short cycles with positive weight. Distinct such cycles are vertex-disjoint. At a vertex on a short cycle there are two marked incident edges and one unmarked edge. Hence a long cycle which uses only those vertices, and never uses the two marked edges at a vertex as its turn, must alternate between marked and unmarked edges, and have even length.

At a vertex on a short cycle of weight $`w`$, the total weight of long cycles using the two marked edges as a turn is at most $`1-w`$, by the turn equation. At an uncovered vertex the total cycle weight through it is three. Each nonagon must have at least one of these two types of defects. If $`U`$ counts uncovered vertices, summing defect weights gives $`f_9\le n-S+2U\le3(n-S)`$, since $`U\le n-S`$. A cycle with more than one defect may be counted several times, which preserves this upper bound.

The total weighted length is $`3n`$, so
```math
S+9f_\star\le3n,\qquad S+10f_\star-f_9\le3n,\qquad 4S+10f_\star\le6n.
```
Because every short cycle has length at least five, $`F\le S/5+f_\star`$. For $`S\le12n/13`$, the first inequality gives
```math
F\le \frac{S}{5}+\frac{3n-S}{9}\le\frac{27n}{65}.
```
For $`S\ge12n/13`$, the last inequality gives
```math
F\le \frac{S}{5}+\frac{6n-4S}{10}\le\frac{27n}{65}.
```
Thus $`\chi=F-n/2\le-11n/130`$, as claimed. The earlier $`19n/45`$ bound follows without the parity argument.

## A cover source that does not require the Cycle Double Cover conjecture

In a bridgeless cubic skeleton, choose an even subgraph uniformly in the binary cycle space. Every edge has probability $`1/2`$ of being used: it is in some cycle, and symmetric difference with that cycle pairs the even subgraphs using the edge with those not using it. Every even subgraph is a vertex-disjoint union of simple cycles, since degrees are zero or two. Give each cycle four times the probability that it occurs as a component. These weights form a fractional cycle double cover. The main bound in particular says that the expected number of components in a uniform random even subgraph is at most $`27n/260`$ if the mixed blow-up has no cycle of length 4, 8 or 16. This probabilistic corollary does not assume any integral cycle double cover.

The separate [pentagon–hexagon turn-core theorem](PENTAGON-TURN-CORES.md) gives a dyadic cycle without any cycle cover or surface condition when the requisite port configuration is present.

The [claw-free surface theorem](CLAW-FREE-SURFACES.md) removes the simple facial-boundary hypothesis for the surface corollary and makes the conclusion in terms of the original claw-free graph.

## Prior art and remaining scope

- [Daniel and Shauger's planar claw-free result, as cited in the primary paper on 3-connected cubic planar graphs](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i2p7/pdf/) already covers planar blow-ups, without the present facial assumptions. The point here is the fractional cycle-double-cover bound on the mixed skeleton, including the torus and Klein bottle cases under the simple-facial-cycle hypothesis, with the witness always of length at most 16.
- [Pulapaka](https://doi.org/10.1016/S0012-365X(99)00046-1) gives the standard polyhedral-map intersection convention. The proof above does not require polyhedral intersections.
- [Power-of-two cycles in Petersen covers and sparse graphs (December 10)](https://hexagonmath.org/pdf/2612.01080v1) and [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594) concern distinct restricted mechanisms. Recent work on claw-free graphs cited above supplies the structural reduction and interval formula, not a verified unrestricted resolution. Primary-source searches for the claw-free conjecture on nonplanar surfaces and for mixed triangle blow-ups with Euler or cycle-double-cover bounds did not locate this exact statement. No priority guarantee.
