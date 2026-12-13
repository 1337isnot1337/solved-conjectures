# Mixed blue list factors with local repair for two matchings

**Status:** Restricted polynomial algorithm for hard placement lists, not a resolution of unrestricted Bollobás–Eldridge–Catlin. Direct written audit only; no independent review, formal verification, or priority claim.

Work in the grid-list model of the [four-versus-six dichotomy](CYCLE-LIST-COMPLEXITY.md). The red and blue graphs are matchings. Every red allowed component is a singleton edge or an alternating cycle, with no upper bound on length. Allow the following blue components independently:

- singletons and four-cycles;
- complete balanced bipartite factors of any size;
- three-by-three factors with at most one missing pair;
- balanced factors of side size $q\ge3$ with minimum allowed degree at least $\lceil(q+3)/2\rceil+1$.

Then list-respecting packing is decidable and constructible in polynomial time. In particular, arbitrarily large blue factors can coexist with the tractable four-cycles, even with edges running between different types. Thus the cycle-size dichotomy does not extend to a threshold based merely on the number of slots in a general list factor.

## Local repair after freezing the outside placements

Fix a red placement and the blue placements outside one blue factor. For every blue source whose blue mate is outside, forbid at most one target: the red mate of the outside blue vertex's current cell, if that red mate is a target of this factor. These forbidden source-target pairs form a matching. The sources have at most one forbidden target. For different sources the outside blue mates are distinct, and the red matching cannot give them the same red mate. Choosing a permitted assignment after these deletions eliminates all external collisions at this factor. We must also avoid collisions of its internal blue edges with the internal red matching.

### Dense factors

After deleting the newly forbidden matching, the allowed graph $A$ has minimum degree at least $\lceil(q+3)/2\rceil$. This implies Hall's condition: a left set of size at most $\lceil q/2\rceil$ has at least that many neighbors by the degree bound, and a larger left set meets every right neighborhood. Find any perfect matching of $A$, and let $u,v$ be the sources of a colliding internal blue edge. Let their assigned cells be $a,b$, so $ab$ is a red edge.

There are at least $2\delta(A)-q\ge3$ candidates $w$ with both allowed pairs $u$ to the current cell of $w$, and $w$ to $a$: these membership conditions define two source sets of size at least $\delta(A)$ each. Pick a candidate other than $u$ and $v$. Swap the cells of $u,w$, preserving all allowed pairs and all external constraints built into $A$. The edge incident with $u$ now avoids red since $b$ has only the red mate $a$, and $u$ left $a$. An internal blue edge incident with $w$, if any, now has one endpoint at $a$, whose unique red mate is $b$; its other endpoint cannot be $b$, occupied by $v$, since $v$ is already paired to $u$ in the blue matching. No other internal blue edge moved. The number of collisions strictly decreases, proving a polynomial repair algorithm.

Every complete factor with $q\ge5$ meets this degree bound. A complete factor with $q=4$ also admits a repair: if it has no internal blue edge, remove the forbidden matching and use Hall. If there is an internal blue edge $uv$ at a collision, its two matched red cells have no red edges to the outside. Thus no external deletion touches either of these cells. Also $u$, having an internal mate, has no forbidden target from outside. In a complete factor every source can therefore swap with $u$ at such a collision, and the same argument applies for any $w$ other than $u,v$. In fact this argument also works in the complete case $q=3$.

### Three-by-three factors with one missing pair

If there is no internal blue edge, the removed pairs are one matching, plus at most one originally missing pair. This cannot destroy Hall: a row or column cannot lose all three pairs, and a two-by-two rectangle cannot lose all four. If there is an internal blue edge and no internal red edge, the same reasoning applies. If both internal matchings have an edge, each has exactly one. The internal collision occurs precisely when the one non-internal blue source is assigned to the one cell outside the internal red edge. If that blue source has an external collision, it can only be at that same cell, since neither endpoint of the internal red edge has any other red neighbor. Thus both types of collision together delete at most one additional pair, and Hall still holds.

## Global algorithm

Take the blue singletons and four-cycles as the small factors. Temporarily discard all blue edges touching a larger factor. The small-factor graph is still a matching. By the disjoint-transposition lemma, a red placement can be extended to these small-factor edges exactly when it avoids the fixed-image edges (both endpoints in singleton factors or both endpoints in a common four-cycle factor). This is a 2-SAT problem on red allowed cycles, by the same endpoint enumeration as in the dichotomy. A fixed-image obstruction is also necessary for the full instance.

After solving 2-SAT, place the small blue factors by the lemma. Give every larger factor any legal initial placement, and visit them one at a time to repair all collisions incident with that factor, freezing the current outside placements. Its repair creates no collision with any outside factor or inside itself. A later repair can change a previously fixed outside neighbor, but it also checks every edge incident with the later factor and creates no new collision. At the end all edges touching a large factor are safe and the small-only edges were never disturbed. All repairs use polynomial-time matching and switches. No independence of the blue graph across factors is assumed.

The [sharp degree refinement](DENSE-FACTOR-SHARP-REPAIR.md) lowers the fourth bullet by one and shows that the new bound is best possible for universal local repair. This extends the polynomial side only. The six-cycle hardness construction uses factors with missing-pair patterns not covered here. The earlier [list packing formulation](https://arxiv.org/abs/1501.02488) imposes forbidden pairs on a single bijection; the bounded comparison does not establish priority for this mixed-factor result.
