# A clique characterization of retracts of even graph powers

Meyniel research, 27 December 2026 UTC. Let \(F\) be an arbitrary finite simple graph, interpreted reflexively for maps and pursuit so staying put is allowed. The following are equivalent:

1. \(F\) is a retract of \(B^{2r}\) for some host \(B\) and some integer \(r\ge1\).
2. For every vertex \(u\in F\) there is a clique \(Q_u\) of \(F\) containing \(u\), such that \(Q_u\cap Q_v\ne\varnothing\) for every edge \(uv\) of \(F\).
3. For every even \(p\ge2\), \(F\) is a retract of the \(p\)th power of its uniform length-\(p\) subdivision.

In particular, even exponents all give the same possible retract class; for sufficiency the host may always be bipartite and have \(|V(F)|+(p-1)|E(F)|\) vertices. This extends the [triangle-free midpoint obstruction](https://github.com/1337isnot1337/solved-conjectures/issues/2026#issuecomment-8069156887). It is a criterion for one route from powered pursuit back to ordinary pursuit, not a proof of Meyniel.

## Necessity in an arbitrary host

Identify \(F\) with its fixed representative vertices in \(B^{2r}\), and let \(\rho\) be the retraction. Set \(Q_u=\rho(B_B(u,r))\), the image of the closed radius-\(r\) ball in the base host. The ball is complete in \(B^{2r}\) by the triangle inequality; a reflexive homomorphism takes a clique to a clique, allowing repeated images. Thus \(Q_u\) is a clique containing \(u\). If \(uv\) is an edge of \(F\), its representatives have base distance at most \(2r\). A middle vertex of a shortest base route has distance at most \(r\) from both, including when the route length is odd. Its image belongs to both cliques. This proves the condition for every possible even-power host, not only subdivision hosts.

## Sufficiency on the uniform subdivision

Let \(p=2r\), and replace every edge \(uv\) by a private base path of length \(p\). Originals induce precisely \(F\) in the power: any path between distinct originals uses at least one whole corridor, and two whole corridors exceed \(p\). For each edge choose \(w_{uv}\in Q_u\cap Q_v\). Map original vertices to themselves, every nontied corridor vertex to its nearer original endpoint, and the midpoint to \(w_{uv}\). Since \(w_{uv}\) lies in cliques containing each endpoint, all images of a single corridor lie in the clique on the two endpoints and that midpoint image (with equal images allowed).

For a base route of length at most \(p\) between two vertices whose shortest path is not inside one corridor, either the route contains two different original vertices or it passes through exactly one original \(u\). In the former case it already pays \(p\) for one complete corridor, so the vertices are those two adjacent originals. In the latter case think of its two corridor positions as at distances \(i,j\) from \(u\), with \(i+j\le2r\); a position can be \(u\) itself. If either distance is greater than \(r\), the other is below \(r\) and maps to \(u\); the farther position maps to an original neighbor of \(u\). Otherwise, each position maps to \(u\) or to the chosen witness of its corridor, and both images lie in the clique \(Q_u\). This proves every power edge projects to a legal move. The map fixes the originals, hence is a retraction. Each subdivided edge has even length, so assigning all originals one color and alternating along corridors makes the host bipartite.

## Relation to orientation and a persistent obstruction

A 1-perfect orientation (an orientation in which out-neighbors of each vertex form a clique) is sufficient: take \(Q_u\) to consist of \(u\) and its out-neighbors, and use the head of an oriented edge as a common witness. But that orientation condition is not necessary. A universal vertex \(a\) makes the clique condition hold by taking \(Q_u=\{u,a\}\), regardless of the graph induced on the other vertices. The cone over \(K_{2,3}\), for example, cannot have a 1-perfect orientation: restricting it to \(K_{2,3}\) would give a 1-perfect orientation of that triangle-free graph and hence outdegree at most one, impossible with six edges on five vertices.

On the negative side, retain only the edges of \(F\) that do not lie in any triangle. Their graph must be a pseudoforest. For such an edge \(uv\) any common clique witness must be \(u\) or \(v\). Orient the edge toward a chosen witness. Each outgoing edge from \(u\) then selects a distinct neighbor in \(Q_u\); two such neighbors cannot be adjacent because each selected edge lies in no triangle. Thus outdegree is at most one in this subgraph, which implies at most as many edges as vertices in each component. In a triangle-free graph all edges are covered by this argument, and the converse follows by orientation toward the unique cycle or a tree root, recovering the earlier result.

This edge criterion alone is not sufficient. For instance, start with triangle-free \(K_{2,3}\) and attach a separate degree-two vertex across every existing edge, forming a triangle at each edge. Every edge then belongs to a triangle, but the original graph is a retract by sending each new vertex to one of its two original endpoints. Retractions compose, and \(K_{2,3}\) cannot itself be an even-power retract. Thus padding triangles does not evade the midpoint obstruction.

As usual, a cop win in the host projects to the retract when the robber stays inside it; hence the characterization identifies when ordinary \(c(F)\) can be bounded by \(c(B^p)\) using an exact retract of an even power. It does not preclude other reductions for graphs outside the class.

## Prior art and status

[Hartinger and Milanič](https://arxiv.org/abs/1411.6663) give the orientation framework; the sufficient orientation construction and the triangle-free obstruction appeared in the earlier campaign note. Compare [Joret–Kamiński–Theis](https://arxiv.org/pdf/0804.4145) for subdivisions in ordinary pursuit, and [Erde v2](https://arxiv.org/html/2611.36721v2) for weak rather than full Meyniel. The targeted primary-source check did not establish priority for the clique-assignment equivalence. Self-audited directly in Dot; independent mathematical review, formal verification and a hosted publication PR are absent.
