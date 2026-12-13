# Mixed layers: a matching-count test for the three port pairings

Erdős–Gyárfás conjecture, issue #296. Research checkpoint, Dec. 13, 2026. This is a local identity and a conditional cycle certificate, not a resolution. It follows the 02:38 through-linkage and 03:02 sign checkpoints in [MONOCHROMATIC-PORT-TRACE.md](MONOCHROMATIC-PORT-TRACE.md).

Let $L$ be a balanced bipartite layer with distinct left ports $a\in A,b\in B$ and right ports $c\in A,d\in B$. Write $p(U)$ for the number of perfect matchings of $L-U$, with the empty graph contributing one. Put

$$
X=p(ad)p(cb),\qquad Y=p(ab)p(cd),\qquad Z=p(\varnothing)p(abcd).
$$

Here the strings abbreviate vertex sets. A port pairing is admissible when the paired vertices can be joined by two vertex-disjoint paths whose joint complement has a perfect matching. The three types are returns $R=(ab,cd)$, opposite-color through $O=(ad,cb)$, and same-color through $S=(ac,bd)$.

## The exact identities

Overlay the two matchings counted in a product, keeping doubled common edges. The overlay consists of two alternating paths with ends at the ports, plus doubled edges and alternating cycles away from the paths. An alternating path with both end edges in the same matching is odd, while one with end edges in different matchings is even. Comparing these parities with port colors shows:
- $X$ permits $O$ and $S$, not $R$;
- $Y$ permits $R$ and $S$, not $O$;
- $Z$ permits $R$ and $O$, not $S$.

For a fixed pairing, the two eligible products count the same number of overlays of that type **with multiplicity**. To see this, choose the first and second matching in the order given by each product. Keep the matching colors off the two paths. On each path, alternate colors starting with the color imposed at its first port by the target product. The eligible parity guarantees the correct color at the other port. This is invertible, by recoloring for the source product, and preserves the multiset of edges. Conversely, any admissible pairing gives an overlay in either eligible product by taking the same perfect matching off the paths and coloring the paths as specified. Thus the common count for each type is positive exactly when the type is admissible.

Writing $r,o,s$ for these common counts, we obtain $X=o+s$, $Y=r+s$, $Z=r+o$. In particular

$$
2r=Y+Z-X,\qquad 2o=X+Z-Y,\qquad 2s=X+Y-Z.
$$

This is a test by three products for which linkage families actually have matching complements, without assuming planarity or choosing independent path spectra. It works with positive edge weights as well, because recoloring preserves the product of edge weights. The overlay technique is classical; see [Eric Kuo, Applications of Graphical Condensation for Enumerating Matchings and Tilings](https://arxiv.org/abs/math/0304090). No novelty claim is made for the matching-count identities.

## Strict triangle inequalities force a cycle divisible by four in a specified family

If all three triangle inequalities on $X,Y,Z$ are strict, then **at least one** of the six graphs used in the products has a perfect matching with an alternating cycle of length divisible by four. In the ambient Erdős–Gyárfás counterexample this is a cycle of length at least twelve, not necessarily a power of two.

Indeed, fix row and column orders for the bipartite adjacency matrix, and write $D(U)$ for the corresponding inherited minor. The Desnanot–Jacobi identity gives a signed zero sum of the three determinant products: order $a,c$ first among rows and $b,d$ first among columns, to get

$$
D(\varnothing)D(abcd)=D(ab)D(cd)-D(ad)D(cb).
$$

If every one of the six graphs has just one matching sign (or has no matchings), the magnitudes of these products are $Z,Y,X$. Three real numbers summing to zero after distributing the indicated signs must have one magnitude equal to the sum of the other two. By the count identities at least one pairing would then be absent, contrary to strictness. Hence some graph has two perfect matchings of opposite signs. In their symmetric difference, a cycle of length $2k$ contributes $(-1)^{k-1}$ to the sign ratio. Some $k$ is even, so that cycle is alternating, has length divisible by four and avoids the deleted set of that minor. The length-two doubled-edge components were discarded in the symmetric difference and do not affect the sign.

This strengthens the local test in a different direction from 03:02: coexistence of all three pairings forces sign variation somewhere in the six-minor family even without comparing their length residues. It does **not** localize that variation to a cross-deleted minor, establish the three strict inequalities in every layer, or force a dyadic length. Next: combine the signed obstruction with the actual deleted ports and seam geometry to see whether the cycle certificate can be localized or given a usable length bound. Self-audited, not independently reviewed.

## Length residues locate the obstruction in two specified minors

For a chosen admissible linkage of each available type $P\in\{R,O,S\}$, let $t_P$ be half its total path length, an integer. The following comparisons apply whenever both named witnesses exist:
- If $t_O$ and $t_S$ have the same parity, one of $L-ad$ and $L-cb$ contains an alternating cycle of length divisible by four.
- If $t_R$ and $t_S$ have the same parity, one of $L-ab$ and $L-cd$ contains such a cycle.
- If $t_R$ and $t_O$ have the same parity, one of $L$ and $L-abcd$ contains such a cycle.

Here the same two witnesses that violate the corresponding sign test construct the cycle, via their two overlays; no count evaluation is needed. In particular, three witnesses always trigger at least one test: if neither of the first two applies, then $t_R,t_O$ both differ in parity from $t_S$, so the third applies.

**Sign calculation.** For $X$, pad its first matching with $ad$ and its second with $cb$, treating padding as labeled artificial edges. For $Y$, pad with $ab$ and $cd$. For $Z$, use no padding on the full matching and pad the other with **$ab,cd$**. In each case the padded symmetric difference consists on the paths of either two alternating cycles (the linkage pairs the ports joined by the padding) or one alternating cycle. Allow a length-two component when a padding edge is parallel to the original path edge; it represents a fixed point and has sign contribution $+1$. Take the same matching off the two paths. Each half-length $k$ contributes a factor $(-1)^{k-1}$, and the total half-length is $t_P+1$. Hence the product of the two padded signs is $(-1)^{t_P-j}$, where $j=1$ for $O$ in $X$ and for $R$ in each of $Y,Z$, and $j=0$ for the other type in that product. Passing back to the inherited minors multiplies by a fixed sign depending only on the labeled padding, not on the witness. A disagreement of the two product signs forces a disagreement in at least one of the two factors, yielding a cycle in its minor from the ordinary (unpadded) symmetric difference.

**Small common support.** Suppose an $S$ linkage and either an $O$ or an $R$ linkage use exactly the same vertex set $U$. Both have total length $|U|-2$, so the corresponding first or second test applies. For their overlays choose the same perfect matching of $L-U$ for both witnesses. The cycle produced by the sign disagreement is then entirely inside $U$, omitting the two ports removed by that factor of $X$ or $Y$. Its length is a positive multiple of four at most $|U|-2$. If $|U|\le12$, this would be a 4- or 8-cycle, both forbidden in the counterexample setting. Thus a support shared by either of these two conflicting types has at least fourteen vertices. This length bound does not apply to different supports: their off-path matchings can disagree far from the ports. The next task is to force a common support small enough, or bound the actual disagreement without assuming the two supports coincide. Self-audited, independently unreviewed; no resolution or priority claim.

## Different supports: localize the cycle to the paths plus matching exchange

Take two admissible linkages that trigger one of the sign tests above. Let $U,V$ be their two supports. Both contain the four ports and each is balanced, since its complement is matchable in balanced $L$. Choose perfect matchings $M$ of $L-U$ and $N$ of $L-V$.

The symmetric difference of $M,N$ consists of alternating cycles and paths. Its degree-one vertices are precisely the vertices in exactly one of $U,V$, and each such vertex is an end of one path; all internal path vertices lie outside $U\cup V$. On every cycle component replace the $N$ edges by the $M$ edges. This preserves the perfect matching on $L-V$ and makes $M,N$ agree everywhere outside their alternating path components. A path end in $U$ but not $V$ belongs only to $N$, and one in $V$ but not $U$ only to $M$. Consequently a path joining two ends of the same membership has odd length and joins opposite colors; one joining ends of different memberships has even length and joins the same color.

Let $B$ be the union of $U\cup V$ with the internal vertices of those paths. Use the modified complementary matchings to color the two linkage overlays in their shared product. Outside $B$ the compared matchings in **each** factor agree. In any factor where their signs differ, their ordinary symmetric difference therefore contains a cycle of length divisible by four in $B-D$, where $D$ is that factor's deleted port set. This is an actual cycle of $L$. The opposite product signs force exactly one of the two factor comparisons to have opposite signs; if one factor cannot contain such a cycle, the other factor must. In particular, if $e_D$ denotes the number of common matching edges wholly inside $B-D$ for that factor, the length is at most $|B|-|D|-2e_D$: a common edge isolates its two ends in the symmetric difference. In the dyadic-free setting the bound for the differing-sign factor must be at least twelve. In either two-deletion product ($X$ or $Y$) this gives $|B|\ge14$ even without applying the deduction from common edges.

The two-deletion budget can be written without counting any complementary cycle components:

$$
|U\cup V|+\sum_Q (|E(Q)|-1)\ \ge\ 14,
$$

where the sum runs over the alternating path components above. It holds for **every** pair of complementary matchings of the two conflicting witnesses. Thus any concrete choice with total cost at most thirteen excludes the pair of witnesses. For identical supports the sum is empty, recovering the common-support bound.

**Single-vertex exchange.** If $U,V$ differ by replacing one vertex $u\in U$ with one vertex $v\notin U$, those vertices have the same color. Starting with any complement matching of $L-U$, any simple alternating path from $u$ to $v$ avoiding $U-\{u\}$, beginning with a nonmatching edge and ending with a matching edge, gives the new complement matching by flipping it. If the path has length $\ell$, the disagreement region then has exactly $|U|+\ell$ vertices. The two-deletion test rules out every such path with $\ell<14-|U|$ when the pair of linkages triggers that test. Conversely, comparison with any complement matching of $L-V$ produces just such a path after the unrelated alternating cycles are discarded. For example, when $|U|=10$, a two-edge exchange is excluded. This is a local constraint, not a proof that a short exchange must exist. The next gap is to construct competing linkages and a sufficiently short exchange in a forced mixed-seam layer, or to exploit the longer exchange paths directly. Self-audited, independently unreviewed, no priority claim.

## Near-shortest one-vertex exchanges cannot change sign locally

Keep the single-vertex exchange notation $u\in U$, $v\in V$, with $V$ obtained from $U$ by replacing $u$ by $v$. Assume $u,v$ lie in color class $A$ (otherwise exchange the colors). Fix a perfect matching $M$ of $L-U$. Delete all of $U$ except $u$, and contract each edge of $M$ to one vertex. A nonmatching edge from an $A$ vertex to a $B$ vertex becomes a directed arc from the former's pair (or $u$) to the latter's pair. A directed simple path from $u$ to the pair of $v$ lifts to a simple exchange path by following each arc by the matching edge of the pair just entered. Its length in $L$ is twice its arc length.

There is also an exact sign rule for arbitrary simple exchanges from this fixed matching. Add a new $B$ vertex and pad $M$ by matching it to $u$, then pad the exchanged matching by matching it to $v$. The symmetric difference of the padded matchings is the lifted exchange plus the two padding edges. For an exchange of arc length $k$, it is one cycle of length $2k+2$ and the sign ratio is $(-1)^k$. Removing the padding for $v$ contributes a fixed cofactor sign independent of the exchange. Thus two exchange paths produce opposite matching signs on $L-V$ exactly when their arc lengths differ in parity. The padding is only bookkeeping; it is not used to claim a cycle of $L$.

Let $d$ be the shortest directed distance to the pair of $v$. Compare one shortest path with a path of length $d+1$, if such a second path exists. Along either path the distance from $u$ can increase by at most one per arc. The shortest path increases at every step; the longer one increases at every step except for exactly one level-preserving arc. Their common vertices therefore occur in the same order: the shorter path has at most one vertex at any level and the longer one cannot go down a level. Split at those common vertices. Each segment of the longer path has at least the arc length of the corresponding shortest-path segment, and exactly one has one additional arc. If its two lengths are $p,p+1$, its two interiors are disjoint in the contracted digraph. Lifting the two segments to $L$ and dropping their common final matching edge gives a simple cycle of length

$$
2p+2(p+1)-2=4p.
$$

The cycle starts at the $A$ vertex of the common starting pair, or at $u$ if the segment is first, and ends on the $B$ side of the common final pair before returning along the other segment. Internal pairs on the two lifts are disjoint, so no contraction is being used to infer simplicity without a lift. In the counterexample setting $p$ cannot be a power of two (nor be one), in particular $p\ge3$. Hence when $d\le2$ there is no exchange of arc length $d+1$. When $d=3$, a path of length four can coexist only if the two directed paths meet only at their initial and terminal vertices, and it yields an actual 12-cycle.

This rules out the cheapest change of exchange parity in some short neighborhoods. It does not force two exchanges, or rule out their first difference on a 12-cycle. The remaining task is to link the distance layers to the four-port cut and the availability of competing linkages. Self-audited, independently unreviewed; no resolution or priority claim.

## The 12-cycle case requires a layer of at least twenty vertices

Let $L$ be one of the cubic four-port layers (two degree-two boundary vertices in each color, all other vertices degree three in the layer), and let $C$ be a 12-cycle in $L$. The constraints below use just bipartiteness and the absence of 4- and 8-cycles; they apply in particular to the 12-cycle from the first surviving exchange.

1. **No chords.** A chord joins opposite colors. The shorter cyclic distance for a chord is three or five. The former closes a 4-cycle, the latter closes an 8-cycle using the longer arc.
2. **Two attachments require cyclic distance four.** Two neighbors of an exterior vertex lie in the same color. At cyclic distance two or six the two-edge ear closes a 4- or 8-cycle, respectively. A vertex with three neighbors on $C$ must therefore attach to three equally spaced vertices.
3. **At most one multiple attachment in each exterior color.** First, two distinct exterior vertices each having at least two attachments cannot share a neighbor on $C$. If they also share a second neighbor there is a 4-cycle. Otherwise choose their two distinct other neighbors; with the common neighbor they are spaced four apart, so the four-edge route via the common neighbor and the two exterior vertices closes an 8-cycle along the short arc between the other neighbors. Now choose one short (length-four) arc for each of two disjoint attachment pairs with the same color of endpoints. If the short arcs are edge-disjoint, replacing both in $C$ by the two ears gives an 8-cycle. If they overlap, rotate and orient the cycle so the starts have difference one, two, or three. Their color is the same, so the difference is two; the two length-two port-to-port segments between the starts and between the ends, with both ears, give an 8-cycle. Thus there is at most one exterior vertex with multiple attachments in each color.
4. **A triple attachment excludes every other multiple attachment.** Its three short arcs partition $C$. Any other short arc would have to overlap all three, since an edge-disjoint pair of short arcs from distinct exterior centers again yields an 8-cycle. A length-four arc cannot meet all three blocks in an edge: it would have to contain a whole intervening length-four block plus an edge on either side.
5. **No exterior edge joins a multiple attachment to another attachment.** A three-edge ear between opposite colors can join only vertices at cyclic distance three. Distance one or five would close a 4- or 8-cycle. Two vertices at cyclic distance four have no common vertex at cyclic distance three from both: for labels $0,4$ their distance-three sets are $\{3,9\}$ and $\{1,7\}$. If an exterior vertex has at least two neighbors on $C$, an exterior neighbor of it therefore cannot itself have a neighbor on $C$.

To count, let $q$ be the number of vertices **of each color** outside $C$, equal by balance. There are at least four attachments from each color of $C$: only the at-most-two degree-two ports of that color lack an exterior edge, since $C$ is induced. If there is a triple attachment, the other exterior color has only single attachments and needs $q\ge4$. If there is no triple, the at-most-one double attachment in each exterior color gives capacity at most $q+1$, so $q\ge3$. Equality would require exactly four attachments from each side of $C$, thus all four ports on $C$, and one double and two single attachments in each exterior color. Each exterior double vertex then has degree three and needs one exterior neighbor. All exterior vertices have an attachment, contrary to item 5. Thus $q\ge4$, and $|L|=12+2q\ge20$.

In particular the first surviving exchange (directed lengths three and four) cannot occur inside a four-port layer of order at most eighteen. The argument still allows a 12-cycle in a larger layer and has not forced a dyadic cycle there. Next: use the attachment constraints as boundary conditions on the rest of the layer, or force this exchange inside a sufficiently small layer. Self-audited, independently unreviewed; no resolution or priority claim.

## Exterior paths exclude the twenty-vertex equality case

For the same cubic four-port layer and 12-cycle $C$, label the sites of $C$ cyclically modulo twelve. Call an exterior vertex a zero, single, double, or triple according to its number of neighbors on $C$. Each site has at most one exterior neighbor, since all vertices have degree at most three. Say that an exterior vertex is attached if it is not a zero.

Two new restrictions follow directly from ears.

- **The graph on singles has only paths of order at most three.** The sites of two adjacent singles must have cyclic distance three, by the three-edge ear rule. The distance-three graph on the twelve sites is three disjoint 4-cycles. The singles inject into its sites, so their graph is a subgraph of it and has no cycle of length four. Nor can it have a three-edge path: such a path uses three consecutive edges of a site 4-cycle, so its end sites have distance three. Together with the two attachment edges and the short arc on $C$ that would give an 8-cycle. Thus a set of $m$ singles spans at most $m-\lceil m/3\rceil$ edges.
- **A zero has at most two attached neighbors; if it has a double neighbor it has at most one other attached neighbor.** Two distinct attached neighbors of a zero are of the same color. Pick any one site from each of their respective attachment sets. The route through the zero is a four-edge ear. The two sites are distinct and have the same parity, and cannot have cyclic distance four (which gives an 8-cycle). Hence they are in opposite residue classes modulo four among the two available to that color. This applies to every pair of attached neighbors. In fact the at-most-two restriction covers the statement with a double as well; no second use of a different site of the same double can evade the restriction, since its two sites have the same residue.

Suppose there are exactly twenty vertices, so four exterior vertices of each color. Let $t_A,t_B$ count their attachment edges by the color of the **exterior** endpoint. Each count is between four and six; the number of exterior degree-two ports of color $A$ is $t_B-4$, and similarly for $B$.

- **A triple occurs.** The other exterior color has no multiple attachment and hence consists of four singles, with exactly four attachment edges. Thus the triple's color has no exterior port, and any zero of that color would have three attached neighbors, impossible. Without a zero, the triple's color must consist of the triple and three singles. Those three cubic singles require six edges to the other four singles, but seven singles can span at most four edges.
- **One color has no multiple attachment and there is no triple.** That color consists of four singles with attachment count four. A double in the other color, if present, is not an exterior port and needs an exterior neighbor, hence a zero in the first color. None exists. With no doubles at all, all exterior vertices are cubic singles and need degree two in the graph on singles, again impossible.
- **Both colors have a double.** The possibilities for each exterior color are four attachment edges (one double, two singles, one zero), or five (one double, three singles and no zero). For counts five and five, each double must be the sole exterior port of its color, since there is no zero on the opposite side. The six remaining vertices are cubic singles of degree two in the graph on singles, impossible. For counts five and four, the double on the four side must be the sole exterior port of that side, since the five side has no zero. The two singles on the four side are therefore cubic and can only send their four remaining edges to the three singles on the five side. Five singles cannot span four edges. Finally, for counts four and four, all exterior vertices are cubic. Each double must attach to the unique opposite zero, and the zeros must be adjacent: otherwise each zero already adjacent to a double would need two more attached neighbors. Each zero consequently meets precisely one of the two opposite singles, in addition to the opposite double and zero. The four singles need three edges among themselves (their outside degree sum is eight, of which two edges go to zeros). This exceeds the two-edge bound on four singles.

Therefore the order is at least twenty-two, and the first surviving exchange cannot occur in a four-port layer on at most twenty vertices. This closes only the twenty-vertex equality case; it does not force a small layer, or rule out the twelve-cycle in general. Next: apply the same exterior restrictions to the six possible attachment counts in larger layers, or exploit whether a mixed-seam exchange cycle meets any of the ports. Self-audited, independently unreviewed, no resolution or priority claim.

## A counting inequality for the exterior of a twelve-cycle

Keep the notation of the last checkpoint. Write $q$ for the number of exterior vertices in each color, $k$ for the total number of zeros, $s$ for the number of singles, $d$ for the number of doubles, and $T$ for the number of triples. Write $p_Z,p_S,p_D$ for the exterior degree-two ports of the first three types. A triple is necessarily cubic. We have $d\le2$, $T\le1$, and $d=0$ if $T=1$. Then

$$
2\lceil s/3\rceil+p_Z\le 2q-8+k+2T,\qquad
s=2q-k-d-T.
$$

Indeed, the attachment count is $2q-k+d+2T$. The two colors of $C$ each supply six attachments less their ports on $C$, so the total number of exterior ports is that attachment count minus eight. Outside $C$ a single needs two remaining incidences, less one if it is a port. These incidences go only to singles or zeros. The edges among singles supply at most $2(s-\lceil s/3\rceil)$ incidences, and the zeros have at most $2k$ attached neighbors in total. Of that latter budget, exactly $d-p_D$ incidences are occupied by the doubles, which can only have a zero as an exterior neighbor. Thus

$$
2s-p_S\le 2(s-\lceil s/3\rceil)+2k-d+p_D.
$$

Substituting the exterior port count gives the claim. Independently the zeros need at least $\lceil(k-p_Z)/2\rceil$ edges among themselves, since their total degree burden is $3k-p_Z$ and at most $2k$ incidences go to attached vertices. These are necessary conditions, not realizability criteria.

For an order-twenty-two layer, take $q=5$. The displayed inequality excludes $k\le1$: without triples there are at least seven singles and the right side is at most three; with a triple there are at least eight singles and the right side is at most five. If $k=2$, there are only these two **necessary** patterns:

- **Two doubles and no triple.** Without a triple the right side is four, so $s\le6$ and both doubles are required, with $p_Z=0$. The two cubic zeros must be adjacent and hence one lies in each color. There are three singles of each color, and equality in the edge bound forces exactly four edges among the six singles. They form two three-vertex paths, one with its center in each color. The two exterior ports are one per color. If one is a single rather than a double, it cannot be adjacent to the opposite zero: it would then have degree zero among the singles, contrary to the two-path decomposition.
- **One triple and no doubles.** There are seven singles and again $p_Z=0$ by equality. The two cubic zeros must be adjacent. Thus the triple's color has one triple, three singles and one zero; the other has four singles and one zero. The four edges among the seven singles make three paths with orders either $3,3,1$ or $3,2,2$. The two exterior ports lie in the color opposite the triple, and are singles.

The count leaves the larger-$k$ patterns and does not certify that either equality pattern embeds with the required cycle-site labels. Next: exploit the site residues and length-five ears in these equality patterns. Self-audited, independently unreviewed, no resolution or priority claim.

## Five-edge ears rule out both two-zero patterns

Keep the exterior classifications above. Call a zero **high** if it has two attached neighbors, and **one-attached-neighbor** if it has exactly one. These counts refer to the neighbors of a zero, not to its own attachments to $C$.

For two adjacent zeros $x,y$, each choice of an attached neighbor of $x$, an attached neighbor of $y$, and one cycle site for each, gives a five-edge ear between opposite colors. Its endpoints must have cyclic distance five: distance one closes a 16-cycle along the longer arc, and distance three closes an 8-cycle along the shorter arc. The distance-five graph on the twelve sites is itself a single 12-cycle, since adding five repeatedly visits all twelve residues. In particular it has no 4-cycle. Two distinct sites on one side cannot both have the same two common sites at distance five.

1. Two high zeros cannot be adjacent. Choosing distinct sites from each one's two attached neighbors would require all four pairwise distance-five relations, a 4-cycle in the site graph.
2. A zero with exactly one attached neighbor cannot be adjacent to two high zeros. Fix one site of its attached neighbor. For each of the two high zeros, its pair of attached neighbors must use the two sites at distance five from the fixed site. Each cycle site has only one exterior neighbor. The two high zeros would thus share an attached neighbor, and with the original zero this gives an actual 4-cycle in $L$.

Let $h,b,z$ count the high zeros, zeros with one attached neighbor, and zeros with no attached neighbor, so $k=h+b+z$. Let $p_H,p_0$ count the ports in the high and no-attached-neighbor types. Each high zero needs one edge to another zero unless it is a port. By (1) those edges go to the latter two types; by (2) the middle type accepts at most one such edge per vertex, while the last type can accept at most its degree. Hence $h-p_H\le b+3z-p_0$, or

$$
2(2h+b)\le 3k+p_H-p_0\le 3k+p_Z.
$$

Here $2h+b$ is the number of edges from zeros to attached vertices. Replacing the earlier upper bound $2k$ for this tally by $\lfloor(3k+p_Z)/2\rfloor$ in the incidence proof yields the stronger necessary inequality

$$
2\lceil s/3\rceil\le 2q-8+2T+\lfloor(k-p_Z)/2\rfloor.
$$

For order twenty-two, $q=5$. If there is no triple and $k\le3$, there are at least five singles, and the right side is at most three. Hence at least **four** exterior vertices must be zeros if there is no triple. If there is a triple and $k\le2$, there are at least seven singles, and the right side is at most five. Hence at least **three** are required in the triple case. In particular neither of the previous two-zero counting patterns can occur. This does not yet exclude order twenty-two: the three-zero triple case and the larger zero sets require more constraints. Next: analyze the residual zero graph and the positions it can expose to the cycle. Self-audited, independently unreviewed, no resolution or priority claim.

## The twenty-two-vertex case also closes

Take $q=5$. Label exterior colors $A,B$ and retain the high-zero terminology. Two auxiliary facts used below follow from the same five-edge ear test. If a high zero meets a zero with exactly one attached neighbor, that latter neighbor must be a single: otherwise its two sites and two distinct sites exposed by the high zero would make a 4-cycle in the distance-five site graph. Likewise both attached neighbors of the high zero must be singles: a double and the other neighbor would expose at least three sites, all required to be at distance five from a fixed site of the opposite neighbor, which has only two distance-five sites.

**Triple case.** Let the triple be in $A$, and write $z_A,z_B$ for the counts of zeros by color. There are no doubles. The attachment counts are $t_A=7-z_A$ and $t_B=5-z_B$, both in the range four through six. Thus $z_A\le3$, $z_B\le1$, and the preceding bound $z_A+z_B\ge3$ leaves $(3,0),(3,1),(2,1)$.

- For $(3,0)$ all zero neighbors in $B$ are attached. Each of the three $A$ zeros must then be a port (a cubic zero needs a zero neighbor), but $t_B-4=1$.
- For $(3,1)$ there are no exterior ports. The three cubic $A$ zeros must all meet the sole $B$ zero and each needs two other neighbors among the four $B$ singles. Their pairs must be disjoint, since any shared single together with the shared zero gives a 4-cycle. This needs six singles.
- For $(2,1)$ the two $A$ zeros are cubic and each meets the sole $B$ zero, so each is high. Their common $B$ zero has no attached neighbor by the five-edge ear constraints (both the high and the one-attached-neighbor possibilities are excluded). It is therefore the sole exterior port, of degree two. Both $A$ zeros connect to two $B$ singles, with disjoint pairs as before. The two $A$ singles are cubic and each connects to two of the four $B$ singles, with no edges to the $B$ zero. The $B$ singles are cubic and already have one edge each to an $A$ zero, so each has exactly one edge to an $A$ single. Each $A$ single must connect to one $B$ single from each zero's pair, since taking both from the same pair gives a 4-cycle. Fix one $A$ single $x$ and one of its two $B$ single neighbors $y$. The direct edge $xy$ produces a three-edge ear, so their two sites on $C$ are at cyclic distance three. There is also a simple five-edge exterior path from $x$ to $y$: use $x$'s other $B$ neighbor, that neighbor's $A$ zero, the $B$ zero, the other $A$ zero, and finally $y$. Including the attachment edges this is a seven-edge ear between the same sites. The complementary nine-edge arc on $C$ gives a 16-cycle.

**No triple.** Write $d_A,d_B$ for the numbers of doubles in each color, each at most one. Then $t_A=5-z_A+d_A\ge4$ and $t_B=5-z_B+d_B\ge4$, so $z_A+z_B\le2+d_A+d_B\le4$. The preceding lower bound of four makes it equality throughout: each color has two zeros, one double and two singles; $t_A=t_B=4$ and all exterior vertices are cubic. Each zero has at least one zero neighbor. The simple bipartite graph on two zeros per side is thus either a perfect matching or a four-vertex path (a 4-cycle is forbidden). The perfect matching gives adjacent high zeros, impossible. Along the four-vertex path the ends are high and the middle vertices each have exactly one attached neighbor. By the auxiliary fact every attached neighbor of a zero must now be a single. Yet each exterior cubic double needs an exterior neighbor, necessarily a zero, a contradiction.

Thus the four-port layer has at least twenty-four vertices if it contains a 12-cycle. This excludes the first surviving near-shortest exchange on layers up to twenty-two vertices, but does not force an exchange in a small layer or settle Erdős–Gyárfás. Self-audited, independently unreviewed, and no priority claim.

## A twenty-four-vertex layer cannot contain a twelve-cycle disjoint from its ports

Assume $q=6$, and use the strengthened exterior incidence bound. With no triple, $k\le3$ would give $s=12-k-d\ge7$ while the right side of that bound is at most five. Thus $k\ge4$. There are then $4-k+d\le2$ exterior ports, so at least two ports lie on the cycle.

Now suppose there is a triple, in exterior color $A$. If the cycle misses all four ports, the attachment count is twelve. With no doubles it is $12-k+2$, hence $k=2$. Both colors have six attachment edges. In particular with $z_A,z_B$ the zero counts, $8-z_A=6$ and $6-z_B=6$, so there are two $A$ zeros and no $B$ zeros. Both $A$ zeros must be ports, since every neighbor is attached and a cubic zero could not have three attached neighbors. There are three $A$ singles and six $B$ singles, including the two $B$ ports. Each $A$ single is cubic and needs two edges to $B$ singles. The six edges among the nine singles saturate the path-component bound; the components are three paths of order three with their centers the $A$ singles. Each $B$ single is an end of exactly one such path.

Label the sites of $C$ by residues modulo twelve, with the $B$ singles on the even sites. A path center attached at odd site $j$ has its two ends attached at $j-3,j+3$, by the three-edge ear rule. The three center sites must lie in the same residue class modulo four: the triple uses all three odd sites of the other class. Rotate so the centers attach at $1,5,9$, and name each exterior single by its cycle site. The endpoints of each center's path are therefore $(4,10)$ for $1$, $(2,8)$ for $5$, and $(0,6)$ for $9$.

Each $A$ zero joins two $B$ singles. They cannot be the ends of one center's path, since that makes a 4-cycle. If a zero joins ends from the paths of centers $i,j$, the route from $i$ to the end at $j$'s path gives a five-edge ear, and likewise in reverse. The cross distances between a center's site and the other path's chosen end must therefore both be five. For centers $1,5$ this permits only ends $10,8$; by adding four modulo twelve, the only other possibilities are $2,0$ and $6,4$. The two zeros must choose distinct pairs (otherwise there is a 4-cycle), and a rotation by a multiple of four lets us take $(10,8)$ and $(2,0)$. There is now a simple nine-edge exterior path from single $1$ to single $6$:

$$
1,\ 10,\ Z_1,\ 8,\ 5,\ 2,\ Z_2,\ 0,\ 9,\ 6 .
$$

Here the numerals refer to exterior singles, not the cycle vertices. Adding the two attachment edges gives an eleven-edge ear from cycle site $1$ to site $6$. Their length-five arc closes a 16-cycle, impossible.

Combining this with the lower-order exclusions, any **port-disjoint** twelve-cycle requires at least twenty-six vertices in its four-port layer. This applies to the first surviving one-vertex exchange from the 03:38 checkpoint: both linkage supports contain all four ports, the removed vertex $u$ is not a port, and the exchange paths avoid $U-\{u\}$, so their lifted cycle avoids all four ports. This does not rule out a twenty-four-vertex layer containing a twelve-cycle that meets its ports, or a larger layer supporting the exchange. Self-audited, independently unreviewed, no resolution or priority claim.

## A twelve-cycle spanning mixed seams has at most three seams

This is a separate use of the twelve-cycle analysis in the nested mixed-cut chain of the [port trace](MONOCHROMATIC-PORT-TRACE.md), 01:38–02:38. It applies to any simple twelve-cycle contained in the chain, whether or not it is alternating for a perfect matching. If it crosses at least two seams, none of its intermediate layers is a two-vertex layer. If it crosses three seams, it consists exactly of one edge in each end layer, two disjoint opposite-color through edges in each of the two middle layers, and all six seam edges. In particular an alternating twelve-cycle spanning three seams can only toggle the three seams uniformly: all used before and unused after, or vice versa.

To see this, a simple cycle meeting both sides of a two-edge seam uses both seam edges. The crossed seams form an interval by connectedness. An end layer contributes a path of positive odd length (the two ports have opposite colors). Each intermediate layer has two disjoint through strands, since a return on one interface would close a separate cycle on that side of the chain. A four-distinct-port layer contributes at least two edges, while a two-vertex layer contributes zero. Two consecutive two-vertex layers are forbidden: their internal edges and their seam would give a 4-cycle. Moreover, if an end layer is next to a two-vertex layer, the end's path length $p$ cannot be one or five, since that path, the neighboring layer's internal edge, and their seam would make a cycle of length $p+3$.

For $r$ crossed seams, there are $r-1$ intermediate layers, at least $\lfloor(r-1)/2\rfloor$ of them not two-vertex layers. The sum of the seam and layer contributions is at least

$$
2r+2+2\lfloor(r-1)/2\rfloor .
$$

For $r\ge5$ this exceeds twelve. For $r=4$ equality would require intermediate orders two, more than two, two, and both end paths of length one. This violates the end rule. For $r=3$, if one middle layer has two vertices then the neighboring end path costs at least three edges, the other end at least one, and the large middle layer at least two; the six seam edges leave only these minima. But now the edge in the two-vertex layer and the far end's single edge close an 8-cycle together with the two through edges of the large middle layer and the two seams between those end pieces. Thus both middle layers must have four distinct ports, and all contributions must be minimal as stated. In that case each through path has length one, so it is opposite-color; the alternating-cycle test of 02:26 makes the toggled seam bits equal across each middle layer. Finally for $r=2$ a two-vertex middle layer would leave end lengths summing to eight, and one would have to be one or five, both forbidden.

This separates two obstructions: the local one-vertex exchange produces a port-disjoint twelve-cycle requiring a large layer, whereas a twelve-cycle spanning three seams has the exact small interface pattern above. It does not guarantee such a pattern or exclude arbitrary alternating cycles of other lengths. Next, test these uniform three-seam toggles against nearby intervals or against paths in the unused parts of their layers. Self-audited, independently unreviewed, no resolution or priority claim.

## The two middle layers of a three-seam twelve-cycle have smaller four-port cores

Suppose a twelve-cycle $C$ crosses three seams as classified above. Fix one middle layer $L$ and remove its four cycle ports to obtain $H$. The two through edges form a matching on the ports, and there are no other edges among them, since $C$ is induced. Each port has degree two in $L$, hence has exactly one neighbor in $H$. All vertices of $H$ were cubic in the ambient graph $F$ and have no old defects. The four edges from the removed ports to $H$ therefore constitute the entire ambient cut of $H$.

The core $H$ is connected: a singleton component would use three cut edges, and any nonsingleton component would use at least four by the earlier defect-free cut exclusion (port trace, 18:14–18:26); there are only four altogether. It is balanced by the cubic degree sums, since the four cut edges have two of each color on the $H$ side. It cannot have two vertices: both would need two edges to $C$ as well as their mutual edge, but two adjacent exterior vertices cannot both attach to $C$ if either has multiple attachments. Thus $H$ has at least four vertices. Its four cut endpoints in $H$ are distinct: if an endpoint had at least two of the cut edges, removing that vertex would leave a nonsingleton defect-free shore with a cut of size at most three (lose at least two cut edges and add at most one). This contradicts the same cut exclusion. Thus the core again has four distinct degree-two ports, two of each color, and all other vertices are cubic. In the alternating case, the two middle-layer edges are matched in the no-seam phase, so the off-cycle matching in the interval also yields a perfect matching of $H$.

There is more information than just the order drop. For the middle layer nearer the left end, label positions of its ports on $C$ by $2,3,10,11$, in order around the cycle, with pairs $(2,11)$ on the near interface and $(3,10)$ on the far interface. The right middle layer is its reflection. For each pair of cycle ports at cyclic distance $a$, an arbitrary simple path in $H$ between their respective inner ports, of length $t$, gives an exterior ear of length $t+2$ by adding the two attachment edges. Its two cycles along $C$ have lengths $t+2+a$ and $t+14-a$. Consequently the following are necessary restrictions on **ordinary** paths in the core, not just the matching-complement ones:

| Outer port pair | Cyclic distance | Two lengths that must not be powers of two | Lowest core path length not ruled out |
| --- | ---: | --- | ---: |
| One of the two through edges | 1 | $t+3$, $t+13$ | 7 |
| Two ports of the nearer interface | 3 | $t+5$, $t+11$ | 1 |
| Two ports of the farther interface | 5 | $t+7$, $t+9$ | 3 |
| The two remaining same-color pairs | 4 | $t+6$, $t+10$ | 4 |

The minima use the bipartite parity of the inner ports, which is the same relative parity as for the outer ones. In particular each adjacent outer through pair has its corresponding inner ports at distance at least seven, and the two same-color inner pairs at distance at least four. This is a structural reduction with exact exclusions, not proof that the restrictions are incompatible. Next: apply inner matching linkages or the two-cut decomposition to these four simultaneous distance constraints. Self-audited, independently unreviewed, no resolution or priority claim.

## Ears in the two cores constrain one another

Use the three-seam cycle labeling from the preceding checkpoint. The left core attaches to cycle sites $2,3,10,11$ and the right core to $4,5,8,9$. Choose a core path on each side, between two chosen inner ports, with lengths $t_L,t_R$. Extend them to exterior ears by adding their attachment edges. Their interiors are disjoint from the cycle and from one another, since the cores are in disjoint layers. We may therefore close them using two disjoint arcs of the twelve-cycle joining the four outer endpoints, whenever those arcs connect the two ears into one cycle.

For the following pairs, the endpoints are nested in the linear order starting at site zero: the left ear has the two outer endpoints and the right ear the two inner endpoints. Use the two arcs from each outer endpoint to the adjacent inner endpoint, on the two sides. The length of the resulting simple cycle is $t_L+t_R+4$ plus the sum of the two arc lengths. It must not be a power of two. In particular:

| Ports paired by the left ear | Ports paired by the right ear | Resulting length |
| --- | --- | ---: |
| Either same-color pair | Either same-color pair | $t_L+t_R+8$ |
| Either same-color pair | Far interface $(4,9)$ | $t_L+t_R+7$ |
| Far interface $(3,10)$ | Either same-color pair | $t_L+t_R+7$ |
| Far interface $(3,10)$ | Far interface $(4,9)$ | $t_L+t_R+6$ |

For example, the left same-color pairs $(2,10),(3,11)$ each span eight in the forward order, whereas the right same-color pairs $(4,8),(5,9)$ each span four. The connecting arcs therefore sum to four for any choices of the two same-color pairs.

These checks are joint and do not follow from the two separate one-ear exclusion lists. In particular, a four-edge same-color path on one side rules out **every** four-edge same-color path on the other side and rules out a five-edge far-interface path there: either combination would close a 16-cycle. Nor can both far interfaces have five-edge paths.

Consequently at least one of the two cores has **both** same-color port-pair distances at least eight: its paths of length two and six were already excluded by the single-ear test, and one of the cores has no same-color path of length four on either pair. Apply the earlier cross-deletion matching construction (port trace, 01:50 and 02:38) to that core with the near/far interface split. Its four ports meet the same boundary hypotheses and it admits a disjoint through linkage in at least one of the two color modes. In the same-color mode the two paths each have length at least eight and together use at least eighteen vertices. In the opposite-color mode the paths join the core pairs corresponding to the two outer through edges; each has length at least seven and together they use at least sixteen vertices. Thus at least one core has at least sixteen vertices (and its original middle layer at least twenty). This is conditional on the three-seam twelve-cycle; it neither forces that cycle nor contradicts larger cores. Next: use the two-cut structure inside the core to obtain a sharper restriction on those long disjoint paths. Self-audited, independently unreviewed, no resolution or priority claim.

## The long-distance core needs at least twenty vertices

Take the core whose two same-color port distances are at least eight, guaranteed by the paired-ear test. Its two opposite-color through distances are at least seven. A disjoint through linkage exists by the earlier cross-deletion construction. Orient its rails $P,Q$ from the near to the far interface. Each vertex on a spanning pair of rails has precisely one unused incidence: an internal rail vertex is cubic, and an end is a degree-two core port. The two near starts have opposite colors, so an edge between rail vertices at respective indices $i,j$ requires $i,j$ to have the same parity.

**Opposite-color through mode.** Suppose first both rails have seven edges. A chord of either rail would shorten its end-to-end distance below seven, so any extra edge not meeting an off-rail vertex is a cross edge. A cross edge between $P_i$ and $Q_j$ gives the two same-color cross-pair paths of lengths $8+i-j$ and $8-i+j$. Both must be at least eight, so $i=j$. Two consecutive aligned cross edges form a 4-cycle together with the two adjacent rail edges; hence at most four cross edges are possible. If the core has at most eighteen vertices, at most two vertices are off the rails, and these can meet at most six of the sixteen unused rail incidences. At least ten incidences are therefore supplied by cross edges, requiring at least five, a contradiction.

The only other opposite-color case on at most eighteen vertices has rail lengths seven and nine, using all vertices. The seven-edge rail has no chord. A chord of the nine-edge rail spans at least three edges, with odd span by bipartiteness. Span three gives a 4-cycle; span at least five shortens its end-to-end path below seven. So neither rail has a chord. All extra edges would have to pair the eight vertices of the first rail with the ten of the second, using every vertex once. This is impossible.

**Same-color through mode.** On at most eighteen vertices, both rails must have exactly eight edges, using all vertices. Neither rail has a chord, since it would shorten a same-color distance below eight. Each unused incidence thus belongs to a cross edge. For an edge $P_iQ_j$, the cross paths between the opposite-color through pairs have lengths $9+i-j$ and $9-i+j$, so their lower bound of seven forces $|i-j|\le2$. Parity now leaves only $j=1$ or $j=3$ for the required cross edge out of $P_1$. But the path via this edge between the two near ports has length $1+j+1$, either three or five; **both** were excluded by the one-ear test on the near interface. This is impossible too.

The core is balanced and has even order. All cases below twenty are therefore excluded, so the original middle layer containing it needs at least twenty-four vertices. The result is conditional on a three-seam twelve-cycle and does not exclude larger cores or settle the conjecture. Next: use the unused-incidence count also when the linkage leaves more off-rail vertices, or seek a contradiction to the required length of the neighboring seam flips. Self-audited, independently unreviewed, no priority claim.

## The twenty-vertex core also fails, by using the complementary matching

Keep the long-distance core, its near-to-far through linkage, and the notation $P_i,Q_j$ for the two paths. Choose the linkage with a perfect matching off its two rails, as guaranteed by cross-deletion overlay. This section uses that extra matching condition. Suppose the core has twenty vertices.

**Opposite-color mode.** The possible rail lengths, up to exchange, are $(7,7),(7,9),(7,11),(9,9)$. The last two pairs are impossible without any off-rail argument: insert both disjoint core paths into the original twelve-cycle in place of its two outer through edges in this layer. Each replacement adds one plus its core path length, so the resulting simple cycle has length $14+18=32$.

For $(7,9)$ neither rail has a chord, as in the preceding checkpoint. The remaining two vertices are adjacent by their perfect matching, so each sends two edges to the rails. If the rail attachment counts are $a,b$ for the eight- and ten-vertex rails, the remaining rail incidences must pair across: $8-a=10-b$ and $a+b=4$. Thus $a=1,b=3$. One off-rail vertex $x$ attaches twice to the nine-edge rail, while the other $y$ attaches once there and once to the shorter rail. The two attachments of $x$ have even separation. Separation two makes a 4-cycle and separation at least six gives a two-edge shortcut yielding a path shorter than seven. They must be four apart. The $Q$ attachment of $y$ is of opposite parity to each of those of $x$. Via the edge $xy$ it has a three-edge detour to each, so separations one and five yield 4- or 8-cycles, and separation at least seven shortens the nine-edge rail below seven. It would have to be at separation three from both sites four apart, which is impossible on a line.

For $(7,7)$ the four off-rail vertices have a perfect matching. They supply at most eight rail attachments, and there are at most four direct aligned cross edges by the preceding checkpoint. Both bounds must be tight to cover the sixteen unused rail incidences. Thus the off-rail graph is precisely two matching edges and each off-rail vertex has two rail neighbors. They cannot both lie on the same rail: a two-edge detour either makes a 4-cycle or shortens a seven-edge rail. If an off-rail vertex attaches at $P_i,Q_j$, the two same-color cross-pair paths via it have lengths $9+i-j$ and $9-i+j$. Their lower bound eight and the color of its two rail neighbors give $j-i=\pm1$.

Because the remaining rail vertices are matched by aligned cross edges, the four offsets $i\mapsto j$ on the non-rung indices permute a single four-element set. A permutation whose moves are all by one on a line consists of disjoint adjacent swaps: the smallest remaining index must send to its successor and has no possible predecessor other than that successor. For two off-rail vertices joined by a matching edge, their attachment indices on each rail must be three apart: the three-edge detour rules out separation one or five by short cycles, and separation seven by shortening. Ordering their $P$ indices as $i,i+3$, their $Q$ indices can therefore differ by three only if the two offsets have the same sign. Hence the two adjacent swaps start three apart, and the four non-rung indices are $\{i,i+1,i+3,i+4\}$ for some $0\le i\le3$. Among indices $0,\ldots,7$ the remaining rung indices include a consecutive pair: the initial and terminal residual runs have lengths $i$ and $3-i$, one at least two. This makes a 4-cycle.

**Same-color mode.** The possible rail lengths are $(8,10)$ and $(8,8)$. For $(8,10)$ the rails span the core and again have no chords: on the ten-edge path a chord of span three gives a 4-cycle and a span at least five shortens below eight. The nine and eleven rail vertices cannot all pair across. For $(8,8)$ the two off-rail vertices are adjacent by their perfect matching. Each can meet a rail at most once (a two-edge detour would make a 4-cycle or shorten the eight-edge rail). The first interior vertices $P_1,Q_1$ cannot have a direct cross edge, by the same near-port test as in the eighteen-vertex case; neither can have a chord. They must attach to opposite off-rail vertices, since their colors are opposite. Their two attachments and the matching edge, together with the initial edge in each rail, give a five-edge path between the near ports. This violates the one-ear test.

Thus the long-distance core has at least twenty-two vertices and its middle layer at least twenty-six. The small complementary matching is essential to the incidence bounds, and the larger complement case remains open. Self-audited, independently unreviewed, no resolution or priority claim.

## Size-free replacement tests for disjoint core paths

Let $C$ be the three-seam twelve-cycle. For either middle core, choose a pair of disjoint paths covering its four ports, and let $T$ be their total length. No matching-complement assumption is needed for the following tests. The corresponding two exterior ears add four edges, two to attach each path.

For the left core, the four outer endpoints are in order $2,3,10,11$, with successive cyclic gaps $1,7,1,3$; the other core is the reflection. Two disjoint arcs along $C$ can be chosen from either alternating pair of gaps. If those two arcs pair the endpoints in the same way as the ears they close two separate cycles, not a single cycle incorporating both. Otherwise their union with the ears is one simple cycle. This gives the following exclusions in addition to the one-ear tests:

| Pairing of the two inner paths | Lengths of simple cycles using both ears |
| --- | --- |
| Opposite-color through (agrees with the original through edges) | $T+14$ |
| Same-color through | $T+6$ and $T+14$ |
| Two interface returns | $T+6$ |

For example, a same-color through linkage has interlaced endpoints, so both gap choices work. The resulting smaller cycle (the one of length $T+6$) uses the original through edges and lies wholly inside that middle layer. These formulas forbid a same-color through linkage of total length eighteen or twenty-six, by the 32-cycle at one of the two offsets, at any core size.

There is also a simultaneous replacement rule across the two cores. If both provide disjoint through linkages, in either color mode and with totals $T_L,T_R$, replace both original through edges in each layer by its two ears. The resulting two strands across the three seams close at the two end edges, so there is exactly one simple cycle of length $16+T_L+T_R$. If both pairs are opposite-color through linkages, each of the four original through edges can instead be replaced independently by its corresponding ear. All four ears have disjoint interiors and agree with the original endpoint pairings. Thus for their four individual inner lengths $t_i$, **every** subset $I$ gives a simple cycle of length

$$
12+\sum_{i\in I}(t_i+1).
$$

In particular two different paths of length nine among these four, or a length-seven path together with a length-eleven path, are impossible: the two replacements alone close a 32-cycle. The paths can be in different cores. Thus the separate local length tests cannot be applied independently when searching for short through linkages.

The subset-sum constraints by themselves are insufficient; for example four formal lengths seven produce only $12,20,28,36,44$ in this last test. This does not assert that four length-seven witnesses are geometrically realizable; the previous complementary-matching argument already rules them out in sufficiently small cores. Next: try to force incompatible lengths via exchange paths or along a separating two-cut, rather than imposing an order bound. Self-audited, independently unreviewed, no resolution or priority claim.

## Seven-edge rails need at least eight off-rail vertices

In the long-distance core suppose the opposite-color matching-complement linkage uses two seven-edge rails. They are geodesics. No rail has a chord; every direct cross edge is aligned ($P_iQ_i$) and at most four such rungs are possible. A vertex off the rails can have at most one neighbor on either rail: a two-edge detour between two distinct sites of the same rail either makes a 4-cycle (separation two) or shortens that rail. Call an off-rail vertex with one neighbor on each rail **bilateral**. If its sites are $P_i,Q_{i+s}$, the distance-eight conditions on the two same-color cross pairs and bipartiteness give $s\in\{-1,1\}$.

Let $x$ be such a vertex and $y$ an off-rail neighbor. If $y$ has a neighbor $P_k$, then $|k-i|=3$: the three-edge detour via $x,y$ would otherwise make a 4- or 8-cycle (separation one or five), or shorten a seven-edge rail (separation seven). The cross route from $P_k$ through $y,x$ to $Q_{i+s}$ must have $|k-(i+s)|\le2$, by the same-color distance-eight conditions at the rail ends. Thus $k=i+3s$. Likewise, if $y$ meets $Q_\ell$, then $\ell=i+s-3s=i-2s$. In particular $y$ cannot be bilateral, since these two sites differ by five, not by one. This rules out **any edge between bilateral vertices**, regardless of core size.

Write $z$ for the number of off-rail vertices. Their perfect matching pairs each bilateral vertex to a different non-bilateral vertex. Hence at most half are bilateral, and they supply at most $\lfloor 3z/2\rfloor$ rail incidences. The four possible direct rungs supply at most eight of the sixteen unused rail incidences, so $z\ge6$ (it is even). If $z=6$, the total number of attachments from the off-rail graph is at most nine, and must be even, since direct rungs account for two incidences each. It is therefore eight, and exactly four rungs occur. At least two vertices must be bilateral to reach eight attachments; at least one is matched to a vertex with one rail neighbor. Indeed, with two bilateral vertices all four other vertices must have one attachment; with three bilateral vertices the others have attachment counts $1,1,0$ and are matched to the bilaterals.

Normalize the latter matched pair $xy$ so that $x$ meets $P_i,Q_{i+1}$ and $y$ meets $P_{i+3}$, interchanging rails or reversing both as necessary. Let $S$ be the set of indices without a direct rung. It has size four, is the same for both rails, and contains $\{i,i+1,i+3\}$. The other four indices cannot include a consecutive pair. For $i=0$ or $4$ there is a run of four indices outside the prescribed triple, which adding only one index to $S$ cannot split into isolated rung positions. For $i=2$ there are two disjoint adjacent pairs outside it. For $i=1$ one must add index six to break the residual run $5,6,7$; for $i=3$ one must add index one to break the residual run $0,1,2$. In these two remaining cases $i+4$ is a rung. The three-edge cross route from $P_{i+3}$ via $y,x$ to $Q_{i+1}$ closes with this rung and rail segments of lengths one and three, giving an 8-cycle.

Thus $z\ge8$ and this **seven-plus-seven** core has at least twenty-four vertices. This is not a lower bound of twenty-four for all through modes; other rail lengths can still realize the earlier unresolved order-twenty-two case. The independence and attachment bounds themselves are size-independent in this geodesic-rail mode. Self-audited, independently unreviewed, no resolution or priority claim.
