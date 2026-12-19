# Ordinary smaller decks at bounded neighborhood diversity

December 19, 2026. Kelly–Ulam #1643. Restricted result, written self-audit only. No independent review, formal verification, or priority claim.

**Theorem.** A graph with at most t twin classes is reconstructible against arbitrary graphs from its ordinary K-deck when n≥K, for
`K=2t+max(1,t,binom(t,2))`, t≥1.
A twin class consists of vertices with the same adjacency to every vertex other than the pair being compared; the number of classes is neighborhood diversity. There is no bound on the size of a class. In fact, if the actual number of classes is r and q of them have size at least two, then
`max(2r+1, r+q+max(q,binom(q,2)))`
suffices. The result works for complements as well, since complementation preserves the twin relation.

## Recognize the whole twin partition on a small anchor

Twins form an equivalence relation: transitivity follows by comparing adjacency outside the three vertices and noting that all three internal edges have the same status when two twin equalities hold. Each class is a clique or independent set, and between two classes every edge is present or every edge is absent. Two parent twins stay twins on any induced subset containing them.

If a graph has at least j classes, choose j representatives of distinct classes. In the induced subgraph on the representatives, if some pair of representatives is still twin, adjoin one vertex distinguishing that pair. The partition among representatives only refines, since previous distinguishing vertices remain. Each such step increases its number of parts by at least one, so after at most j−1 steps all representatives are separated. This certifies at least j classes on at most 2j−1 vertices. Thus a deck seeing all orders up to 2r+1 recognizes r against unrestricted mates: it sees a witness for r and would see a witness for r+1 if that existed.

In a parent with exactly r classes, select two vertices from each nonsingleton class and one from each singleton class. They induce exactly r classes. Indeed, any two vertices from different classes have a distinguishing vertex. If its class is a third class, any representative of that class works. If it is in one of the two classes, the second vertex chosen there works by uniform class adjacencies. In every induced subgraph with exactly r classes, all parent classes are represented and the local partition is the restriction of the parent partition: local twins cannot split a parent class, so a merge or a missing class would reduce the count below r.

Choose an observed induced type M on at most 2r vertices with r twin classes and the largest possible number of nonsingleton classes. The preceding selection attains q, while a copy cannot create a new nonsingleton class. Consequently q is deck-visible; M can be chosen of order exactly r+q by the same selection. The relevant types are observable even when the refined card bound is smaller than 2r, since it is at least 2r+1. In every copy the singleton classes of M are full singleton parent classes, and every other class reveals its internal clique or independent-set bit. All between-class edges are visible in M too.

## Recover the sizes in their correct positions

Fix a labeling of M and order its q nonsingleton classes. Each induced labeled embedding f into a parent gives a vector x(f) of total sizes of the corresponding parent classes (not just vertices outside the image). Any one realized vector, together with M, reconstructs the parent by replacing its types with the specified classes. The labeling is bookkeeping only; the deck need never supply labeled cards.

The deck determines the sums over embeddings f of all products of j coordinates of x(f) when |M|+j≤K. For each coordinate factor select one vertex from that parent class. The vertex can be in the copy of M or outside it, and selections may repeat. Its class is recognized already on the induced union of that vertex and f(M): all r classes are represented and no merge or split is possible. Count the configurations by exact union size and its induced type; for each type the number of configurations spanning it is isomorphism invariant. Ordinary smaller induced counts are obtained from the K-deck by division by binom(n−s,K−s) at order s. The degree-zero sum is the positive number of embeddings.

For j=1 through q, sum the monomials x_i^j over i as well as over embeddings. In each embedding, this inner sum is the same power sum of the q actual nonsingleton class sizes. Divide by the number of embeddings. Newton identities recover their multiset T, so both parents of an equal deck have the same T.

Now take a candidate ordering z of T. At position i let T_i be the multiset remaining after removing z_1 through z_(i−1). Use the polynomial
`P_z(X)=prod_i prod_{u in distinct(T_i), u≠z_i} (X_i−u)/(z_i−u)`.
It equals 1 at z and is 0 at any other ordering of T, since the first disagreement uses a different remaining size. Its degree is at most sum_i(q−i)=binom(q,2). Thus the deck determines the number of embeddings with size vector exactly z. Any positive value provides a valid reconstruction. If q=0 the empty vector suffices. This argument distinguishes assignments of sizes on the quotient rather than just the multiset of sizes.

## Scope, audit, and prior art

This includes bounded vertex-cover graphs (a cover of size d gives at most d+2^d twin classes) and complements, and is independent of residual component size. It does not give a universal bounded-card theorem. Linear dependence on t cannot be avoided: for b≥2 the Spinoza–West equal-b-deck pair P_(2b) and C_(b+1) plus P_(b−1) has at most 2b classes before padding, and at most 2b+1 after padding by any number of isolated vertices. Adding the same isolated vertices preserves all counts through b by the disjoint-union formula, while the cycle still distinguishes the graphs. No quadratic lower bound is claimed.

[Lampis](https://doi.org/10.1007/s00453-011-9554-x) introduced neighborhood diversity and its type partition; [Ganian](https://arxiv.org/abs/1201.3091) uses the quotient of a given graph in parameterized algorithms. [Spinoza–West](https://dwest.web.illinois.edu/pubs/krecon.pdf) cover the complete multipartite and complementary special cases with smaller bounds, and [their maximum-degree-two theorem](https://arxiv.org/abs/1609.00284) supplies the lower-bound pair above. Bounded searches for induced-deck reconstruction of twin partitions, neighborhood diversity, and blow-ups did not establish the exact general theorem here; this is not a novelty or priority determination.

Audit checked recognition in arbitrary mates, the possibility that local twins merge without a witness, internal-edge flags for nonsingletons, labeled-embedding counts from ordinary induced types, repeated test vertices, and the first-disagreement argument with repeated sizes. No general Kelly–Ulam resolution. Supporting research only; no main PR absent independent review of a consolidated package.
