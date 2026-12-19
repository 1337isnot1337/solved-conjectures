# Erdős–Gyárfás: mixed triangle blow-ups on polyhedral surfaces

**Status.** Restricted structural theorem. No unrestricted resolution, independent mathematical review, formal verification, or priority claim. The planar claw-free case is already known.

Let $`H`$ be a finite connected simple cubic graph cellularly embedded on a closed surface of Euler characteristic $`\chi`$. Require each face boundary to be a simple cycle, every edge to be incident with two different faces, and any two edge-adjacent faces to intersect exactly in their common edge. For every edge of $`H`$, independently choose either to join its two corresponding triangle ports by an edge or to identify those ports to one vertex. Each vertex of $`H`$ has one triangle, with one separate port for each incident edge. Call the two choices linked and fused. If the resulting graph has no cycle of length 4, 8, or 16, then
```math
7\,|V(H)|\le -90\chi.
```
In particular all such blow-ups for $`\chi\ge0`$ have a power-of-two cycle. For every fixed surface the same conclusion holds once the skeleton is large enough. The conclusion concerns the mixed blow-up, not an arbitrary cubic graph drawn on the surface.

## Lifting a cycle, with fused chords accounted for

Let a skeleton cycle have length $`\ell`$, with $`a`$ linked edges on the cycle. Following the cycle with one edge at each triangle plus its $`a`$ link edges gives a simple cycle of length $`\ell+a`$. The base vertices are the ports of edges on the skeleton cycle, distinct except for the intended identification of the two ports on a fused cycle edge. In a traversed triangle a detour through the third port adds one edge. A third port cannot equal a base vertex, since it belongs to an edge outside the skeleton cycle. The only collisions between third ports occur at the two ends of a fused chord; these conflicting pairs are disjoint because a cubic vertex on a cycle has exactly one unused incident edge. If there are $`b`$ fused chords, choose at most one end for each and any of the remaining detours. This yields every integer length in
```math
[\ell+a,\ 2\ell+a-b],\qquad 0\le b\le\lfloor \ell/2\rfloor.
```
This direction of the cycle-spectrum formula is already in [erdos-sweep and Keerthan, Theorem 3 and Lemma 7](https://isitsolved.com/journal/2612.00779/power-of-two-cycles-in-claw-free-graphs-cubic), following the link-only cubic-claw-free correspondence of [Nowbandegani, Esfandiari, Shirdareh Haghighi and Bibak](https://arxiv.org/abs/1109.5398). The surface argument below is the part at issue here.

## Short faces and their shared edges

Assume no lengths 4, 8, 16 occur in the blow-up. A skeleton triangle has no chord and its interval contains 4 if $`a\le1`$, otherwise 8. Thus the skeleton has no triangle; a skeleton quadrilateral is then chordless and its interval contains 8. There are now no skeleton cycles of length 3 or 4, so cycles of lengths 5, 6 and 7 are chordless. The interval for a 5-cycle contains 8 unless $`a\ge4`$; that for a 6-cycle contains 8 if $`a\le2`$ or 16 if $`a\ge4`$; and a 7-cycle always gives 8 or 16. For an 8-cycle, if $`b=0`$ then the interval contains 16. A fused chord in an 8-cycle must be antipodal (a shorter chord forms a triangle or square), hence belongs to two 5-cycles. Since each 5-cycle has at most one fused edge, all eight ring edges are linked, and the lower endpoint is exactly 16. Consequently every face has length 5, 6, or at least 9. Each pentagon has at least four links and each hexagon has exactly three.

Two distinct adjacent short faces have a simple outside boundary: their facial cycles share exactly the one common edge and no other vertices. The union minus that edge gives a skeleton cycle of length $`\ell=8,9,10`$ for type 5+5, 5+6, or 6+6. For 5+5 the length-8 case is already impossible. For 5+6 the number of links on the boundary is at least $`4+3-2=5`$ and at most 7. Indeed if the shared edge is linked the total of at most eight loses two; if it is fused the pentagon has only four links. Thus $`9+a\le16`$ and $`18+a-b\ge18+5-4>16`$. For 6+6 there are four or six links, and $`10+a\le16`$ and $`20+a-b\ge20+4-5>16`$. Again the lift yields length 16. This proves no two short faces are edge-adjacent. The chord bound here is included explicitly; the outside boundary need not itself be a facial or chordless cycle.

## Euler count

Let $`f_5,f_6,f_\star`$ be the numbers of faces of length 5, 6, and at least 9. Write $`n=|V(H)|`$, $`F=f_5+f_6+f_\star`$. Counting face sides and using cubicity gives $`n=2(F-\chi)`$ and $`\sum_{\text{faces}}(6-\ell)=6\chi`$. It follows that $`f_5\ge3f_\star+6\chi`$.

At any cubic vertex, each pair of distinct face sectors shares an incident edge. A face cannot visit the vertex twice because its boundary is a simple cycle. Therefore there is at most one short face incident with each vertex. Hence $`5f_5+6f_6\le n`$, or $`3f_5+4f_6\le 2f_\star-2\chi`$. Combining gives $`7f_\star+4f_6\le-20\chi`$. In turn
```math
3F\le5f_\star-f_6-2\chi\le -\frac{114}{7}\chi,\qquad
n=2(F-\chi)\le-\frac{90}{7}\chi.
```
This completes the proof. The argument uses precise map assumptions, not a claim that every embedding of the skeleton or of the enlarged graph is polyhedral.

## Prior art and remaining scope

- [Daniel and Shauger's planar claw-free result, as cited in the primary paper on 3-connected cubic planar graphs](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i2p7/pdf/) already covers planar blow-ups, without the present facial assumptions. The point here is the direct genus-obstruction bound on the mixed skeleton, including the torus and Klein bottle cases under the stated embedding conditions, with the witness always of length at most 16.
- [Pulapaka](https://doi.org/10.1016/S0012-365X(99)00046-1) gives the standard polyhedral-map intersection convention. The proof uses only the explicit weaker local assumptions above.
- [Power-of-two cycles in Petersen covers and sparse graphs (December 10)](https://hexagonmath.org/pdf/2612.01080v1) and [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594) concern distinct restricted mechanisms. Recent work on claw-free graphs cited above supplies the structural reduction and interval formula, not a verified unrestricted resolution. Primary-source searches for the claw-free conjecture on nonplanar surfaces and for mixed triangle blow-ups with Euler bounds did not locate this exact statement. No priority guarantee.
