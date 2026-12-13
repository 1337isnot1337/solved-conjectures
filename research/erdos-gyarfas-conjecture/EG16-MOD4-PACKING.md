# Disjoint cycles of length divisible by four in bipartite graphs

12 December 2026, worker eg16. Partial result toward [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296). No priority claim or independent review.

**Theorem.** Let $`G`$ be a nonempty finite simple bipartite graph with minimum degree at least three and no cycle of length four or eight. Let $`C`$ be **any** shortest cycle among those whose lengths are divisible by four. Every component of $`G-V(C)`$ with more than one vertex contains a cycle of length divisible by four. There is at most one singleton component, and at least one nonsingleton component.

In particular there are two vertex-disjoint cycles of length divisible by four. The assertion for an individual nonsingleton component only needs the degree bound on vertices of that component, provided a shortest cycle of the stated kind exists. The quantifiers allow arbitrary order and arbitrary higher degrees. Existence of a first such cycle follows from [Dean, Lesniak and Saito (1993)](https://doi.org/10.1016/0012-365X(93)90535-2), or from the elementary argument below.

This gives two independent binary flows with **disjoint simple** supports, each of weight zero modulo four. The odd factors in their lengths need not have been removed. For instance the two cycles in the test below can both have length twelve. There is no inference that their union is a simple cycle.

## Short paths outside the chosen cycle

Write $`L=|C|\ge12`$, number its vertices cyclically starting at zero, and put $`H=G-V(C)`$. Call a vertex of $`H`$ a contact if it has a neighbor on $`C`$. A label for it is the position of any such neighbor. A contact with at least two labels is called a multiple contact.

For an external path of length $`d`$ between different cycle vertices, let $`t\le L/2`$ be their distance on $`C`$. Both arcs have the same parity as $`d`$. If an arc has length congruent to $`d`$ modulo four, its length is at most $`d`$, since replacing that arc by the path otherwise gives a shorter cycle of length divisible by four. We obtain the following restrictions.

| $`d`$ | Restriction |
| --- | --- |
| 1 | $`t=1`$, so there is no chord |
| 2 | $`t\equiv0\pmod4`$ |
| 3 | $`t=3`$ |
| 4 | $`t\equiv2\pmod4`$ |
| 5 | $`t=1`$ or $`5`$ |
| 6 | $`t\equiv0\pmod4`$ or $`L=12,\ t=6`$ |

Indeed, for odd $`d`$ exactly one arc has the matching residue, and for these small odd values it must be the shorter arc. For even $`d`$ either both or neither do. In the former case $`d\ge L/2`$, with equality required in the displayed range. A path in $`H`$ extended to the same label at both ends instead gives a cycle of length $`d`$. For $`d=4`$ this is impossible and for $`d=6`$ the row still holds with $`t=0`$.

**Multiple contacts.** All labels of a multiple contact agree modulo four by the second row. No neighbor of it in $`H`$ is a contact. Otherwise two different labels would both lie at distance three from a fixed label. The two possible positions differ by six modulo $`L`$, contradicting agreement modulo four.

There is at most one multiple contact of each color. To see this, take two different contacts $`x,y`$ of the same color with two labels each. If the label pairs coincide, there is a four-cycle. If they have just one common label, the four-edge route between the other two labels via $`x`$, the common label and $`y`$ can be closed by the arc avoiding the common label. Its length together with that arc is divisible by four and less than $`L`$, since the omitted arc has two pieces each of positive length divisible by four.

For four distinct labels in cyclic order $`x,x,y,y`$ by ownership, use both two-edge routes through the contacts and the two arcs between different owners. The omitted arcs again each have length a positive multiple of four. This argument also works when the colors of the contacts differ. In the alternating order $`x,y,x,y`$ use either pair of opposite arcs. The sum of the two arcs in each choice is zero modulo four, since the two labels per owner agree modulo four and all four labels have the same parity. The two cycles use complementary arcs. The shorter resulting cycle has length at most $`L/2+4\lt L`$, again impossible.

If there are two multiple contacts of opposite colors their label sets are disjoint. Neither can have three labels, since two labels of the other would separate those three into two open arcs, placing two of the three on the same arc and giving the forbidden nonalternating order. A singleton component of $`H`$ has at least three labels. Thus at most one singleton exists, and such a vertex can serve only one color on $`C`$. Every cycle vertex has an outside neighbor by the degree assumption and chordlessness. This proves that some component is nonsingleton.

## Consecutive contacts and hexagons

Four consecutive vertices on a simple path in $`H`$ cannot all be contacts. Choose one label per vertex. Successive labels differ by three up to sign. Two successive signs cannot differ, by the row for length four. The end labels would then differ by nine up to sign modulo $`L`$, incompatible with distance one or five when $`4\mid L`$ and $`L\ge12`$.

On a six-cycle in $`H`$ there are at most three contacts. If three occur, they are consecutive, $`L=12`$ and after orientation and translation their labels are $`0,3,6`$ in path order. Indeed, two contacts of the same color on the hexagon are joined along it by paths of lengths two and four. Adding the label edges gives lengths four and six. The table forces $`L=12`$ and antipodal labels, so there cannot be three contacts of that color. A third contact of the other color is adjacent to at least one of the pair. Its label is at distance three from one antipode and therefore from both. If it were opposite one of the pair on the hexagon, the row for length five would fail. It must be their unique common neighbor on the hexagon, proving all assertions.

We also need the following exceptional case. Suppose $`z`$ in $`H`$ is adjacent to a leaf $`w`$ of $`H`$. The leaf has at least two labels. No two other neighbors of $`z`$ in $`H`$ can both be contacts, since their labels and one label of $`w`$ would be pairwise different by two modulo four, by the length-four row. Furthermore $`z`$ cannot immediately precede three consecutive contacts $`a,b,c`$ around a hexagon $`z,a,b,c,u,v,z`$. Otherwise normalize their labels to $`0,3,6`$ as above. Every label $`p`$ of $`w`$ is two modulo four by the four-edge route to label zero through $`z,a`$. If $`p=6`$, the five-edge route via $`w,z,a,b`$ to label three closes to an eight-cycle. If $`p=2`$, the route via $`w,z,v,u,c,b`$ to label three also closes to an eight-cycle. Only label ten remains, too few.

## The block argument

Here is a short form of the series-parallel fact we use. A bipartite graph with no cycle of length divisible by four has no subdivision of $`K_4`$. Two of its branch vertices would be the same color, giving three internally disjoint even paths between them. Two of the three have equal residues modulo four and close to a forbidden cycle.

In a simple 2-connected graph without a subdivision of $`K_4`$, for any edge $`ab`$ there is a vertex of degree two outside $`\{a,b\}`$. For completeness, use induction from the triangle. A 3-connected graph contains a subdivision by taking a vertex, a cycle after deleting it, and three internally disjoint paths from the vertex to distinct points on the cycle by the fan lemma. Otherwise take a separating pair $`s,t`$. Choose a component of its deletion containing neither $`a`$ nor $`b`$ (the edge keeps any surviving ends together). Retain the component with $`s,t`$ and add $`st`$ if necessary. This smaller graph is 2-connected, since paths after one vertex deletion can replace any excursion into the omitted side by the new edge or omit a return to the same vertex. Any subdivision using a new edge lifts along an omitted path from $`s`$ to $`t`$, since each omitted component touches both vertices. Induction at $`st`$ gives the desired vertex, whose degree is unchanged. This also proves existence of the first cycle in the theorem, by applying the fact in an end block of a minimum-degree-three component with $`ab`$ incident to its possible cut vertex.

Suppose a nonsingleton component $`J`$ of $`H`$ has no cycle of length divisible by four. It has at most two leaves, since each is a multiple contact. Each such leaf has a neighbor with no label and degree at least three in $`J`$. These neighbors are distinct, since two leaves with the same neighbor would be multiple contacts of the same color. Deleting all leaves once therefore leaves a nonempty connected graph $`J'`$ of minimum degree at least two.

Choose a 2-connected block $`B`$ of $`J'`$ so that among its degree-two vertices all are contacts except possibly the following two.

- One unrestricted exception $`h`$.
- One vertex $`z`$ adjacent in $`J`$ to a deleted leaf.

Indeed, if there is only one block, the only possible exceptions are the at most two neighbors of deleted leaves. Otherwise choose an end block with at most one such neighbor in its interior. This is possible since there are at least two end blocks with disjoint interiors, and none is a bridge by minimum degree two. Its cut vertex accounts for $`h`$.

If $`B`$ is a polygon its length is two modulo four, at least six. A hexagon would have at least four contacts, which is impossible. A polygon of order at least ten would have four consecutive contacts, also impossible.

Otherwise suppress all degree-two vertices in $`B`$ to obtain a multigraph with minimum degree at least three and no loops by 2-connectivity. We can find two parallel edges whose corresponding paths have no $`h`$ in their interiors. The multigraph has at least two vertices since it has no loops. If it has two vertices, there are at least three parallel edges and at most one has $`h`$ inside. For three or more vertices, collapse parallel classes to obtain a simple 2-connected graph with no subdivision of $`K_4`$. The degree-two fact gives one degree-two vertex there, incident with a nonsingleton parallel class before collapse. Applying the fact at the edge of this class gives a degree-two vertex outside its two ends and hence a second nonsingleton class. At most one class can contain $`h`$ in an edge interior.

The two selected paths belong to a triple of internally disjoint paths with common ends. For three or more vertices use a route avoiding the collapsed edge in the simple graph. Both selected paths are odd by the same-color argument and congruent modulo four by exclusion of a cycle of length divisible by four. One has all its internal vertices contacts and hence has length one or three. The other has length at most five. Indeed a path of odd length at least seven has at least six internal vertices. Avoiding four consecutive contacts would put the only possible exception $`z`$ between two contacts, excluded above.

The pair cannot have lengths one and one in a simple graph. Lengths three and three put at least three contacts on a hexagon in two separated pairs of sites, with no three consecutive among those four sites. Lengths one and five put at least three contacts among four consecutive sites on a hexagon. There must be exactly three and they must be consecutive. Hence $`z`$ is at an end of the four sites and immediately precedes the three contacts in one direction, the other excluded configuration. This exhausts the possibilities and proves the theorem.

## Checks and earlier work

Run `python3 verify_eg16_mod4.py` in this directory for the [local checks](verify_eg16_mod4.py). On 12 December 2026 the script checked 24,309 distinct pairs of double attachments in one color, and the path and hexagon configurations, for base lengths twelve through forty-eight in steps of four. Coincident labels are permitted in the path tests. It also checked a second disjoint twelve-cycle in each nonsingleton component after deleting each of the 1,008 shortest cycles of the [Tutte 12-cage](https://mathworld.wolfram.com/Tutte12-Cage.html), using the LCF data given there. The all-orders argument above is separate from these finite checks.

The elementary decomposition uses the classical [Dirac and Duffin characterization of series-parallel graphs](https://pagesperso.g-scop.grenoble-inp.fr/~levequeb/Publications/SubdivisionK4-JCTB.pdf), with the needed part proved above. [Dean, Lesniak and Saito](https://doi.org/10.1016/0012-365X(93)90535-2) force a first cycle of length divisible by four even with two degree-two vertices. [Albayrak, version 1.3](https://doi.org/10.5281/zenodo.24806973) gives density and edge deletion bounds for that modulus. Those do not by themselves control deletion of all vertices of an arbitrarily long chosen cycle. Here one cycle is prescribed up to the shortest-length requirement, and the argument uses the labels of its neighbors. [Ducoffe and Dumitru, v1](https://arxiv.org/abs/2609.28594v1) and [MathLab, version 2](https://doi.org/10.5281/zenodo.25118064) give structural and finite-order information for the original conjecture.

The bounded overlap scan on 12 December included shortest cycles with length divisible by four, vertex-disjoint cycles, the equivalent residue descriptions, external components, bipartite series-parallel blocks and cycle packing. It included the two permanent branches, issue 296, GitHub code including [Prixkuri](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/results.en.md) and [EvanDashRust](https://github.com/EvanDashRust/Conjecture-Killers/tree/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64), Hexagon Math, web and arXiv results, Zenodo versions, DataCite, OpenAIRE and Crossref. The Zenodo keyword request and OpenAlex citation request were incomplete. No exhaustive exclusion of prior work is intended.

The remaining problem is to recover a power of two as the length of one simple cycle. A second disjoint multiple of four is insufficient. The bipartite hypothesis is essential to the path restrictions used here. No conclusion about all orders of general graphs of minimum degree three follows from this note.
