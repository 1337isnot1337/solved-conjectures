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
