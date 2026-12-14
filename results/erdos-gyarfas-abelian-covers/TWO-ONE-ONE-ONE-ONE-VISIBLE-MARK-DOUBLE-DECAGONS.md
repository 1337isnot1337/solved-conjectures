# A visible mark with two doubled seams forces separated decagons

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Self-audited structural restriction, no independent review or priority claim. This leaves the separated-decagon case open.

Use the disjoint short-star layout 2+1+1+1+1, with a simple planar brace after deleting two parallel tags. Both doubled pairs consist of literal tags and the single three-path mark stays visible. Assume no physical 4-, 8- or 16-cycle. The retract is cubic, the seams are disjoint, and the physical facial lifts have total excess eight above hexagons: eight root switching corners and two mark incidences add twenty, while a cubic plane graph requires twelve to reach all hexagons. Each face lifts to length 2 modulo 4. Thus the long faces are either one length-14 face or two decagons.

For a doubled seam, both tags use opposite physical leaves at both roots. Retaining either leaves the retained incidence in the double group at both roots. Each root switches on exactly one of the seam's two incident faces. The exterior arcs of these faces attach to opposite leaves at both roots. If both faces are short, each switches once and its exterior arc has length three, so the two literal tags and the two arcs close a physical 8-cycle. The short faces cannot use the mark in this configuration, because their switches already use their entire excess over a compressed square. Therefore each seam lies on a long face.

## Replacing a seam next to a short face

If a lifted face F contains the seam and the other lifted face is short, let a count the switches of F at its two seam roots. The contribution of this seam and its chosen returns to F is 1+2a. The exterior short arc has length 6-(1+2(2-a))=1+2a, and arrives at both opposite leaves to the sites on F's two legs. Appending the two literal tags gives a replacement of length 3+2a (+2); instead using the two physical leaf switches gives length 5+2a (+4). These replacements are simple and avoid the rest of F by the proper intersection of the two compressed faces, since all expansions use distinct gadgets. In particular a unique length-14 long face gives a physical 16-cycle with the +2 replacement.

## Two decagons cannot share a doubled seam

If both decagons lie at one seam and each switches once, their exterior arcs both have length seven. With the two literal tags they close a physical 16-cycle, since the switches are at opposite ends. Otherwise one face switches twice and the other not at all. Retaining the other tag exchanges which of the two faces switches at each root; all other facial lifts stay unchanged. Hence the two lengths become six and fourteen. The preceding replacement now applies to the length-14 face.

## A decagon cannot contain both doubled seams

By the previous paragraph the other face along each seam is short. If the two short exterior arcs are internally disjoint, use the +2 replacement at one seam and the +4 replacement at the other, giving 16. Otherwise the two neighboring short faces share an edge by cubicity. Proper intersection with F shows this is an ordinary outside edge, so the complementary-disk order forces each seam-free leg of F to connect a pair of roots having a common outside neighbor on their short arcs. The two legs are therefore even in length before expansion. They have combined physical length at most four: at least one switch on F at each seam is mandatory, since the opposite face is short. Thus both legs have compressed length two, both are unmarked, and the two seams each switch once on F. Neither short arc can then use the mark either (its length is three and all inner vertices are ordinary).

At either length-two leg between roots B and C, let y be its intermediate vertex and x the common outside neighbor on the short squares. The square B,y,C,x is facial in a simple cubic 3-connected plane brace: a chord is excluded by bipartiteness, and vertices on both sides would need three attachments on each side, more than the four unused incidences. The spokes at B on this square use opposite leaves, as do those at C, by the opposite-leaf property of the short arcs. The square therefore lifts to exactly eight, another contradiction.

Consequently the two long faces are decagons, and each contains exactly one doubled seam, not shared with the other. The location of the mark and the contact between these separated decagons still need to be analyzed.
