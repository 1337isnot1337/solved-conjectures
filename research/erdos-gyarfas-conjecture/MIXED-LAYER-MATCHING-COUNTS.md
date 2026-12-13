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
