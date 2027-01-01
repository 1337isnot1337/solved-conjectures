# Gallai’s path decomposition conjecture: uniform independent blow-ups

The written self-audit dates from 14 December 2026. The later [partial Lean formalization](FORMALIZATION.md) checks path lifting and the cycle lower bound for positive fibre size. The construction attaining the bound is formalized for even cycle length or odd fibre size. The unrestricted Gallai conjecture remains open. No independent review or priority claim.

## Statements

For a simple graph Q let Q[m] replace every vertex with an independent fiber of m vertices and every edge with a complete bipartite interface. Write p(G) for the minimum number of nonempty simple paths partitioning the edges of G.

1. For every m≥1, p(Q[m])≤m·p(Q).
2. For every simple cycle C of length at least three, p(C[m])=m+1.
3. A path–cycle decomposition of Q using p paths and c simple cycles gives p(Q[m])≤m(p+c)+c. In particular, if Q is any connected odd-order template on q≥3 vertices, Q[m] satisfies Gallai’s conjectured bound as soon as m≥q−2. This does not assume that Q satisfies the conjecture, or that Q is bipartite. More precisely it suffices that m≥2c−1 for one Lovász decomposition of Q.

These are uniform independent blow-ups, not Cartesian products.

## 1. Lifting a simple path

It suffices to lift the individual paths of a supplied partition: distinct template edges give edge-disjoint bipartite interfaces.

For m=2h+1 odd, label every fiber by Z/mZ. One simple path on a single interface uses the left vertices −j and right vertices j, j=0,…,h, in the order
```
left 0, right 0, left −1, right 1, …, left −h, right h.
```
Its edge differences “right label minus left label” run through 0,…,m−1 exactly once. Hence the m simultaneous translates partition that interface. When m is odd, this also certifies the exact path number m for a nonempty template path by parity: the 2m vertices in its two end fibers have odd degree and each must be a path endpoint. Traverse the template path in order, using the displayed path on one interface and its reflection (negate both labels) on the next, alternating. Translate the next local path so its starting endpoint is the preceding endpoint in the common fiber. At that fiber one local path uses the endpoint and h labels just before it in cyclic order, and the other uses the endpoint and h labels just after it. They meet only at that endpoint. Nonconsecutive interfaces share no fiber because the template path is simple. Therefore each concatenated path is simple. As its initial label ranges over every residue, the translate on each interface also ranges over every residue, since its shift differs from the initial label by a fixed offset. The m concatenated paths partition all lifted edges. The case m=1 is immediate as well.

For m=2, select one distinguished vertex in each fiber. Each complete bipartite interface splits into the single edge joining its two distinguished vertices and the complementary three-edge path, with the same endpoints. Build two lifted paths by alternating short and long pieces in one and reversing the choice in the other. At every common fiber a short piece and a long piece meet just at the distinguished vertex. This gives two simple paths. Every even m is an odd factor times a power of two, and an independent blow-up followed by another independent blow-up multiplies the fiber sizes. Applying the two constructions successively proves statement 1 for all m.

## 2. A Hamilton decomposition with one clean interface

We first build a Hamilton decomposition of C[m] with the following extra property: on one fixed interface, each of its m Hamilton cycles uses the matching of a single difference d from left to right modulo m, and distinct cycles have distinct differences. Hamilton decomposability of lexicographic products is earlier work; the extra interface property makes the subsequent cut possible.

For an even cycle length, orient the template cycle cyclically. In cycle color d use matchings of shifts d,−d on successive pairs of template edges; add 1 to the last shift. Within every interface the shifts form a permutation as d ranges. After one full lap a level label changes by 1 modulo m, so the union of these matchings in each color is one Hamilton cycle. Use the first interface as clean. For an odd cycle length and odd m, use shifts d,d,1−2d on the first three edges, then alternating pairs d,−d on the remainder. The map d↦1−2d is a permutation modulo odd m, and the total shift is again 1. The first interface is again clean.

For an odd cycle length and m=2, take an initial factor U consisting of the two separate identically labeled cycles using each interface’s identity matching, and the factor V using each interface’s swap matching, which is Hamiltonian because the cycle length is odd. In three successive fibers take x with label 0, then u with label 0 and v with label 1, then y with label 1. The four-cycle x,u,y,v,x alternates between U and V. Switch its colors. This merges the two cycles of U, since its two removed edges were in distinct components. In V, orient the original Hamilton cycle in the forward template direction. Its two removed arcs are x→v and u→y, leaving the path from v to u and the path from y to x. The new edges x–u and v–y join the two paths into a Hamilton cycle. Both factors are now Hamiltonian and an interface not touched by the switch remains clean. Such an interface exists even for a triangle.

To handle even m on an odd template cycle, apply the following dilation to the clean m₀=2 construction, with f=m/2. More generally start from a clean even-m₀ construction and replace each old level x by levels x+m₀z, z∈Z/fZ. For each old Hamilton cycle of clean difference d, take f descendants indexed by a∈Z/fZ. On an old edge of the clean interface directed from left to right with left label x, prescribe the shift on high digits as
```
z_right − z_left = a + floor((x+d)/m₀)  modulo f.
```
The descendant’s difference in the new global labels is exactly d+m₀a. Along an orientation of the old Hamilton cycle, these prescribed edges contribute a total coefficient of a between −m₀ and m₀. There are (ℓ−1)m₀ other edges, where ℓ is the template cycle length, and their number has the same parity as that coefficient because the old Hamilton cycle length is even. Choose coefficients +1 or −1 on those other edges to cancel the prescribed total. Choose additive constants on them so the complete lap has shift 1 modulo f. There is at least one such edge. Each shift is a permutation of descendant indices on each old edge, so the matchings partition all lifted edges. Each descendant visits every high digit through the unit lap shift and is Hamiltonian. Its clean difference is d+m₀a, giving precisely all desired differences.

## 3. Turn the Hamilton cycles into an optimal path decomposition

On the clean interface, use the zigzag path whose edge differences are 0,…,m−1 in order: left positions −j and right positions j as in the odd-m path construction, but stop after m edges for either parity. No position repeats within its own fiber; the lists have at most m entries, including m=1. This path has exactly one edge in each Hamilton cycle. Delete that edge from its cycle, leaving a simple Hamilton path, and use the deleted edges as one additional path. Thus there are m+1 paths. At least that many are necessary, since C[m] has ℓm² edges and a single simple path has at most ℓm−1 edges.

## 4. Consequences for the named conjecture

Combining statements 1 and 2 over the partition gives statement 3. [Lovász, Theorem 1](https://www.researchgate.net/profile/Laszlo-Lovasz/publication/268652766_On_covering_of_graphs/links/5e1465b7299bf10bc3967731/On-covering-of-graphs.pdf) gives a partition of a q-vertex graph into at most floor(q/2) paths and cycles. For odd q, the resulting count is at most m(q−1)/2+c, which is at most ceil(mq/2) when c≤ceil(m/2). Since c≤(q−1)/2, m≥q−2 suffices. More sharply, if Q has g vertices of even degree, then every odd-degree vertex must be a path endpoint in any path–cycle partition. Thus a Lovász partition uses at least (q−g)/2 paths and at most floor(g/2) cycles. For odd q, the sufficient threshold improves to m≥g−2. If m≥2c the stronger floor(mq/2) holds in this class. For even-order Q that already has the Gallai path bound, statement 1 directly preserves the bound for every m. More generally, an even-order template with one unit of slack in its Lovász decomposition has the conjectured bound on its m-blow-up whenever m≥c.

## Prior work and scope

Lovász’s theorem is an earlier input, not part of the claimed novelty. [Baranyai–Szász and subsequent Hamilton-decomposition literature](https://doi.org/10.1016/0095-8956(81)90028-9) study lexicographic products; the single clean interface and its zigzag path are supplied explicitly here to convert m Hamilton cycles into m+1 paths. Published results on [Cartesian products](https://www.global-sci.com/aam/article/view/24810) address a different product. [Zhang–Liu–Hong](https://arxiv.org/abs/2611.21673) treat K₅-minor-free graphs; the [December 45n/68 preprint](https://doi.org/10.5281/zenodo.25068900) improves the general bound but does not reach Gallai’s target; [Kim’s proof of the Erdős–Gallai cycle-decomposition conjecture](https://arxiv.org/abs/2610.07840) is a distinct statement. The present work puts exact path bounds on an unbounded family of uniform independent blow-ups. It does not assume or claim a full Gallai proof. Priority beyond the cited inputs is unestablished.
