# Small cyclic bonds must split separated bipartite fragments

Let $`G`$ be a smallest bridgeless cubic graph without a five-flow. Let $`H`$ be a connected induced bipartite subgraph containing an edge, with $`p\ge2`$ boundary sockets at distinct vertices. Write $`\rho`$ for the minimum distance between different socket owners in $`H`$. Then the following necessary conditions hold.

- If $`\rho\ge66`$, a cyclic bond of **the original graph** has fewer than $`3p`$ edges and splits $`H`$ into two connected cyclic parts, each of order at least $`1+\lfloor(\rho-6)/3\rfloor`$. Its intersection with $`H`$ has width strictly below $`5p/2`$. This cut passes through the interior of the fragment.
- Writing $`h`$ for its ambient edge expansion capped at one, $`G`$ satisfies $`h(\rho-8)<50`$. There is no hypothesis on cyclic width inside $`H`$, or on the number or distribution of odd cycles outside it.
- At fixed $`p`$ a bounded physical contraction minor of $`G`$ suffices to check every socket word in the family of sign corrections below. All socket currents vary, as do the initial scalar, bipartition orientation and sites of the corrections. The test certifies actual flows when it passes. Its completeness concerns this family of vertex signs.

The proof uses cyclic six-edge connectivity of a smallest counterexample and the result that neither shore of a cyclic six-edge cut can be bipartite. Its girth also exceeds four. [The bipartite six-shore theorem](BOTH-SHORES-OF-A-MINIMUM-CYCLIC-SIX-CUT-CONTAIN-ODD-CYCLES.md). [Girth and the minimum graph](DELETING-ONE-WIRE-FROM-A-RIGID-PAIR.md).

## An unextendible socket word

Choose an ordinary edge $`e`$ of $`H`$. Deleting $`e`$ leaves a connected bridgeless graph, since $`G`$ is three-edge-connected. Suppressing its two degree-two ends gives a smaller bridgeless cubic graph and hence a five-flow. Pull the flow back and set $`e`$ to zero. Its outward socket word on $`H`$ has all entries nonzero and sums to zero modulo five. It cannot extend across $`H`$ without a zero, since the exterior currents would then give a five-flow on $`G`$. This argument allows the exterior to be disconnected.

For any balanced socket word use odd representatives $`b_i\in\{-3,-1,1,3\}`$. At fixed vertex signs $`\sigma`$, extension follows exactly when the total vertex sign is $`\sum_i b_i/5`$ and every shore $`S`$ of $`H`$ satisfies
```math
            \left|5\sum_{v\in S}\sigma_v-\sum_{i\in S}b_i\right|
                  \le3d_H(S).                                         \tag{SB1}
```
This is bounded integral incidence feasibility after writing the ordinary currents as $`-3+2z`$. A violated inequality always has a bond witness in $`H`$. [Odd representatives, integral feasibility and bond reduction](FULL-FIVE-FLOW-BOUNDARY-SUPPORT-OF-NEAR-BIPARTITE-CUBIC-FRAGMENTS.md#choosing-the-vertex-signs-for-a-prescribed-word).

Color $`H`$ properly by signs $`\chi=\pm1`$. Change the sign at a socket only if $`b_i=-3\chi_i`$. Each further correction flips three consecutive signs on a reserved two-edge path, altering the sign sum by twice its old middle sign. Four consecutive vertices allow either choice of middle sign. Relative to the comparison current of five units on each edge directed from old positive to old negative, reversing the comparison on the two edges of each corrected path, the tripled divergence requires additional loads. A socket with $`b_i/\chi_i=3,1,-1,-3`$ has load respectively $`-4,2,8,-16`$ times $`\chi_i`$. A corrected path with old middle sign $`s`$ has successive loads $`20s,-10s,20s`$. Thus it costs at most forty on any shore and fifty in total variation. Four units of spare capacity in each direction on every edge suffice to route the additional loads. In particular, if the absolute net load of a shore is at most four times its width, that shore passes (SB1). [Comparison currents and their loads](FULL-FIVE-FLOW-BOUNDARY-SUPPORT-OF-NEAR-BIPARTITE-CUBIC-FRAGMENTS.md#loads-on-a-cut).

## Using the scalar and the two bipartition orientations

Multiplication of the word by two swaps the two absolute odd-representative magnitudes. Use it if necessary so the number $`m`$ of magnitude-three entries is at most $`p/2`$. Scaling back preserves extension. Put $`q=p+m`$. Fix one proper coloring $`\chi`$. Write $`U,V`$ for the sums of the signs of, respectively, the magnitude-three and magnitude-one entries, and $`C_3,C_1`$ for the sums of $`\chi`$ on their owners. In the two starting colorings the discrepancy between the sign total after socket corrections and the required total is
```math
                  a\pm b,\qquad a=(2U-V)/5,\qquad b=(C_1-2C_3)/3.     \tag{SB2}
```
Indeed before any changes the sign total is $`\pm(C_1+C_3)/3`$ by the signed cubic degree sum. On each magnitude-three socket the new sign is the sign of the entry, and a magnitude-one socket retains its original sign. Subtracting $`(3U+V)/5`$ gives (SB2). The number $`r_\pm`$ of necessary path flips of the required sign is $`|a\pm b|/2`$, an integer by degree parity. Both numbers are at most $`4q/15\le2p/5`$. Their average is $`\max(|a|,|b|)/2\le q/6`$.

The variation of the socket loads, averaged across the two starting colorings, is $`10m+5(p-m)=5q`$. Therefore one orientation, chosen from the word alone, has total variation at most $`5q+50q/6=40q/3`$ after the required flips. As the total load is zero, its absolute sum on any shore is at most $`20q/3`$. Every failure at this orientation satisfies
```math
                        d_H(S)<5q/3\le5p/2.                            \tag{SB3}
```
This works for any choice of the $`r_\pm`$ distinctly reserved paths flipped in the required direction. It is enough to preselect $`K=\lfloor2p/5\rfloor`$ four-vertex paths.

## A single correction cannot obstruct a cyclic cut

Call each socket owner and each actually corrected path an object. A cyclic bank of a bond of $`H`$ meeting no object has zero load. If it meets just one socket and no corrected path, its physical cut width in $`G`$ is $`d_H+1`$. Both original banks contain cycles, so $`d_H\ge5`$. This covers its socket load of at most sixteen.

Suppose it meets just one corrected path and no socket. Then its cut in $`G`$ is its cut in $`H`$, of width $`d`$. Both physical banks contain cycles, and the bank itself is bipartite. Hence $`d\ge7`$ by the six-shore theorem. Let $`\Delta_0`$ be its old sign sum. Then $`3\Delta_0=d_+-d_-`$ for the counts of positive and negative crossing ends on this bank; in particular $`|\Delta_0|\le d/3`$ and $`\Delta_0\equiv d\pmod2`$. If the path changes the bank sum by at most two in magnitude, (SB1) holds for $`d\ge8`$ by $`5(d/3+2)\le3d`$. For $`d=7`$, parity gives $`|\Delta_0|\le1`$.

The remaining bank contains both ends of the two-edge path but omits its middle. Its sign sum changes by $`4s`$. Two crossed edges have ends of old sign $`-s`$ inside, giving $`s\Delta_0\le(d-4)/3`$. The new sum in the direction $`s`$ is safe at $`d\ge10`$ by $`5(d+8)/3\le3d`$. At $`d=8,9`$ parity bounds $`s\Delta_0`$ by zero and one respectively, which also suffice; the opposite direction only improves. At width seven add the omitted middle vertex to the bank. Its two end neighbors were already inside. Its addition gives a connected induced bipartite bank of physical width at most six, and the complementary cycle survives since the middle had at most one neighbor in that bank. This contradicts the six-shore theorem or cyclic six-connectivity. Thus **both banks of every failed cyclic bond must meet at least two distinct objects**.

A tree bank meeting just one object always passes. For a socket-free tree its original proper coloring changes only at the designated path; the possible monochromatic triples are disjoint because $`G`$ has no four-cycle. The tree degree identity gives (SB1). A one-socket tree of width two or three has enough comparison capacity in the direction of its only possible sixteen-unit load. For a tree meeting several objects, assign weights twenty to sockets and forty to paths. If the distance between each two is at least a quarter of their combined weights, doubling a spanning tree of the bank and touring one representative from each shows $`4(v-1)\ge L`$ at order $`v`$ and total weight $`L`$. The width is $`v+2-h_S`$ for $`h_S`$ socket vertices. The four spare units of socket weight pay for each such vertex. [Tree identity and the one-object checks](FULL-FIVE-FLOW-BOUNDARY-SUPPORT-OF-NEAR-BIPARTITE-CUBIC-FRAGMENTS.md#tree-shores).

## A physical separator inside the fragment

Set $`\ell=\lfloor(\rho-6)/3\rfloor`$. For each of $`K`$ distinct owners take a shortest path in $`H`$ to another owner, and reserve the four vertices at distances $`\ell,\ldots,\ell+3`$. These vertices exist. The distance from an owner to its own reserved path is $`\ell`$, to a foreign one at least $`\rho-\ell-3`$, and between two reserves at least $`\rho-2(\ell+3)\ge\ell`$. Thus $`\rho\ge66`$ gives all object distances at least twenty. No tree bank can fail.

Apply (SB3) to the unextendible word. A failed bond in $`H`$ has both banks cyclic, and each contains two objects at distance at least $`\ell`$. Each bank consequently has at least $`\ell+1`$ vertices. To obtain the claimed bond of $`G`$, assign every connected component of $`G-V(H)`$ entirely to whichever bank contains more of its incident sockets, breaking ties either way. It has a neighbor in the chosen bank, so both lifted banks are connected. At most $`\lfloor p/2\rfloor`$ new crossings are introduced in all. The physical width is strictly below $`5p/2+p/2=3p`$. Every crossing inside $`H`$, and both connected cyclic intersections with $`H`$, are preserved.

More locally let $`h=\min(1,\min_{0<|S|\le|G|/2}|\delta_G(S)|/|S|)`$. Suppose $`\rho\ge8+50/h`$. Instead reserve the four vertices beginning at distance $`\lceil15/h\rceil`$ from their owner. The three distance bounds above give distance at least $`(w_i+w_j)/(4h)`$ for weights $`w_i,w_j\in\{20,40\}`$. On a failed cyclic bond choose its smaller bank within $`H`$, and write $`v`$ for its order. It meets at least two objects. The doubled spanning-tree tour now gives $`4h(v-1)\ge L`$. The ordinary cut width drops from the ambient width by precisely $`h_S`$, the number of sockets on this bank. Hence $`4d_H\ge4hv-4h_S\ge L-4h_S`$, covering its entire load and contradicting failure. Forest banks satisfy the earlier estimate since $`h\le1`$. This proves the ambient expansion bound.

In particular suppose some vertex set meeting every odd cycle is covered by pairwise disjoint connected vertex sets of intrinsic diameter at most $`a`$, separated in $`G`$ by distance at least $`D`$. Suppose the exterior has a component containing an edge. If two of its sockets attach to the same set, their shortest exterior path, the two socket edges and an internal connecting path give a cycle of length at most their exterior distance plus $`a+2`$. Two sockets attaching to different sets have exterior distance at least $`D-2`$. This includes repeated owners at distance zero, using simplicity when the two internal endpoints coincide. Thus at girth $`g`$,
```math
                        h(\min(g-a,D)-10)<50.                           \tag{SB4}
```
For a single connected set take $`D=\infty`$. If the lower bound on socket distance is positive, all owners are distinct and there are at least two, since $`G`$ is bridgeless. Otherwise (SB4) is immediate. Neither the number of covering sets nor the order of a set enters (SB4).

## One bounded contraction for the whole test

Keep as anchors the socket owners and the four vertices of every preselected path, at most $`m_0=p+4\lfloor2p/5\rfloor`$ vertices. Assume $`\rho\ge66`$ and use the first path placement above. Put $`w=3p-1`$. In a minimum graph, at most $`B_w`$ bonds of width at most $`w`$ separate a fixed pair of anchors, with $`B_w`$ depending only on $`w`$. Listing such bonds for the endpoint pairs of an abstract spanning tree on the anchor set lists all small bonds that separate any anchors. Contract the connected bags obtained by deleting the union of their boundaries in $`G`$ and discard internal loops. The resulting minor has at most
```math
                            1+w(m_0-1)B_w
```
vertices and at most $`w(m_0-1)B_w`$ retained edges. Keep anchor marks on their bags, the type of each crossing edge (inside or outside $`H`$), and its directed ends for ordinary bipartite edges. [Cut listing, the effective bound and contraction](CONTRACTION-MINORS-FOR-ALL-SMALL-TERMINAL-BONDS.md#listing-all-bonds-between-two-terminals).

Every failed test for a word with either minimizing orientation and any placement of its required flips among these paths has a physical witness on this list. Conversely any failed inequality for the restriction to $`H`$ of a minor shore is a genuine failure. The minor labels suffice to evaluate it: the crossed ordinary edges give $`d_H`$; their signs at the inside ends together with the inside socket signs give three times the old sign sum. Add the actual sign changes at the anchors to recover its new sum. Thus a single bounded physical minor decides all these sign tests, and solving the original integral incidence problem recovers a flow whenever a test passes. Bounding the socket number or forcing one of these tests to pass in every minimum graph remains open.

The [arithmetic verifier](verify_separated_bipartite_shore_bounds.py) checks the scalar and orientation identities for each socket contribution and the exceptional width-seven pattern in the single-path inequality.
