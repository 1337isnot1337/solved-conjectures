# Meyniel’s conjecture

## Research checkpoint: jump one and bipartite first-turn thresholds

For a finite connected simple unit-edge graph \(J\), fix an integer metric jump \(p\ge1\) and a roster \(k\). A first-turn win is a cover by \(k\) closed radius-\(p\) balls. Let the mesh have \(a\) equal segments per edge, so the discrete graph is \((S_aJ)^{ap}\).

- **Jump one, all simple graphs:** for \(k\ge2\) the exact universal mesh threshold is \(2k-1\). For \(k=1\) it is 2.
- **Bipartite simple graphs, every integer jump:** the exact threshold is \(k\) for \(k\ge2\), and 1 for \(k=1\).

Here “threshold” means that all factors at or above it decide first-turn capture, and at every smaller factor some such seed gives a false positive. The previous checkpoint gave the all-graphs threshold \(2k\) for \(p\ge2\) and the upper bound \(2k-1\) at \(p=1,k\ge2\). These are deadline statements, not unlimited play or a resolution of Meyniel.

### Jump one: sharpness using a triangle

Put \(I=k-2\). At a hub attach \(k+1\) unit pendant edges and a stem of length \(L=2I+1\) ending at a junction. Attach a unit-edge triangle at the junction. One cop must stand at the hub in any continuous cover, since the \(k+1\) leaves are pairwise distance 2, with the hub the only point within one of any two.

Assume a continuous cover. With no cop on the closed triangle, all coverage in it enters through the junction and reaches distance at most 1 there, missing the triangle's antipode. With at least one cop on the triangle, reserve one such cop. Project every location onto the stem, taking each off-stem location to its attachment. Sorted projected positions, including the hub and junction, cannot have a consecutive gap exceeding 2, because the projected radius-one intervals must cover the stem. If two or more cops stand on the triangle, there are at most \(I-1\) other cops besides the hub, so at most \(I\) gaps between the hub and junction. This contradicts \(L=2I+1\). There is therefore exactly one triangle cop. The remaining \(I\) centers have stem projections at most \(2I\), by the same gap argument along the sorted prefix before the junction. Hence they cover **no point of the triangle other than possibly the junction**. The triangle cop's unit ball has arc length 2 on the length-three triangle. Even with the junction added it cannot cover the triangle.

Now take \(a=2I+2\). Keep the hub cop and put stem cop \(i\) at \(i(2+1/a)\), for \(1\le i\le I\). Their radius-one intervals cover consecutive mesh vertices, with centers separated by \(2+1/a\). The last such ball (the hub ball if \(I=0\)) reaches distance \(I/a\) into the triangle from the junction, so it covers \(2I+1\) consecutive triangle vertices. Precisely \(3a-(2I+1)=2a+1\) consecutive vertices remain, which are covered from the middle of that block by the final cop. The stem through the junction and every pendant leaf are covered. This gives a false positive at \(2k-2\). Monotonicity from the earlier note gives the same false positive at every smaller factor. For one cop the triangle itself suffices at factor one. The previous upper bounds complete the jump-one result.

### Bipartite upper bound: only one signed offset per cop

Fix the two colors. When an external interior cop gives a partial positive reach from a target old vertex, the shortest witness goes through a cop-edge endpoint at seed distance \(p-1\) from the target. The witness shore therefore depends only on the target shore and the parity of \(p-1\). Assign each interior cop a single coordinate \(t_i\): its reach \(1-s_i\) when the witnessing endpoint has the shore corresponding to a black target, where \(s_i\) is the cop's offset from that endpoint. The analogous reach for a white target is \(1-t_i\). Former full reaches remain full when moving any interior cop along its own edge (there was slack from a seed distance at most \(p-2\)), and any edge hosting a cop remains covered by that cop. A seed cop reaching an old endpoint at distance at most \(p-1\) covers its entire incident edge; a distance-\(p\) encounter may only provide zero reach.

First suppose all seed cops, if any, lie in one shore. Choose the shore of target endpoints **not** at distance \(p\) from that shore (using bipartite distance parity); if there are no seed cops choose either shore. For every edge, its endpoint of that target shore was covered on the mesh. It either has a full reach from a seed cop, a full reach from an interior cop via an endpoint of seed distance at most \(p-2\), or a witness at seed distance \(p-1\). In the last case round the interior cop toward the shore of the witness. That shore is the same for all target vertices of the chosen color, so one simultaneous rounding satisfies every such endpoint. Their incident edges are now fully covered. This works at any factor and includes \(k=1\).

Otherwise there are seed cops on both shores, so at most \(k-2\) interior cops. The list of their \(t_i\) values, together with 0 and 1, has at most \(k-1\) gaps. At \(a\ge k\) at least one gap is at least \(2/a\). Round \(t_i\) to \(H(t_i)\in\{0,1\}\) using a cut inside that gap. For an edge not already fully covered, write its left (black) reach and right (white) reach as \(t_i\) and \(1-t_j\), selecting maximizers; allow constants 0 or 1 for zero reaches at the respective ends. A previously covered mesh has \(t_j\le t_i+1/a\), so \(H(t_j)\le H(t_i)\). Indeed, a strict reverse inequality requires crossing the full gap. Consequently the rounded reaches sum to at least one. No symmetry condition on \(H\) is needed: black and white reaches are deliberately complementary for the same cop. This rounds each cop consistently to one endpoint of its own edge. Every edge is covered, and the isolated one-vertex graph is immediate. The prior continuous-to-mesh comparison supplies the other direction on either mesh parity.

### Bipartite sharpness

For \(k\ge2\) use the path of metric length \(2pk+1\). Its continuous length exceeds what \(k\) balls of radius \(p\) can cover. At factor \(a=k-1\) the number of mesh vertices is
\[
a(2pk+1)+1=k(2ap+1).
\]
Partition them into \(k\) consecutive blocks of size \(2ap+1\) and center a cop in each. This false positive also applies at smaller factors by the matched-refinement comparison.

### Audit and provenance

The first construction uses unrestricted placement and forces the hub via equal-distance pendant leaves. Its only end-of-path overlap is the deliberately counted triangle arc. The bipartite proof uses parity of the **integer seed distance**, not parity of the subdivision factor. The discrete block equalities were checked for \(2\le k\le1000\), with \(1\le p\le20\) for the bipartite path.

[Previous first-turn threshold and upper bounds](https://github.com/1337isnot1337/solved-conjectures/blob/e3fa22194e7efefd2e20b3f26f41c7e84b51e2a8/research/meyniel-exact-first-turn-mesh-threshold.md); [deadline-preserving mesh comparison](https://github.com/1337isnot1337/solved-conjectures/blob/78f92e42b070dbd5d1b402b00b29009b2ef2fd6c/research/meyniel-matched-refinement-monotonicity.md); [Hartmann, Lendl and Woeginger](https://link.springer.com/article/10.1007/s10107-021-01646-x) on continuous facility covering. Priority not established. [Erde v2](https://arxiv.org/abs/2611.36721v2) addresses the weak conjecture. Self-audited only; independent review and main-publication gates are not complete.
