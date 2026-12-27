# Finding child regions for a fixed transit guard

Meyniel research checkpoint, 2026-12-27. The problem studied here is finding a child partition for a given path and a given guard map, not deciding the cop number. Self-audited; not independently reviewed or formally verified. No novelty, priority, or general Meyniel resolution claimed.

## Prescribed-label partition problem

Use the ordinary endpoint game on \(H^p\), with jumps of at most \(p\) in the base. Let \(U\) be a connected region, \(P=(v_0,\ldots,v_L)\) a specified path in \(H[U]\), and \(f:U\to\{0,\ldots,L\}\) the specified static guard labels. Verify the tracking inequalities \(|f(x)-f(y)|\le p\) on all intrinsic powered adjacencies of \(U\) separately. Call an ordered pair \(x\in U,\ y\in V(H)\) **dangerous** if
\[
 d_H(x,y)\le p\quad\text{and}\quad d_H(v_{f(x)},y)>p.
\]
A certified partition must give each dangerous pair a single common child containing an \(x\)-to-\(y\) path of length at most \(p\). No child contains a path vertex. This is precisely the readiness condition in the [regional path sweep](https://github.com/1337isnot1337/solved-conjectures/blob/0bbbb7209eacd87417c81e6c4936ef5e62fc12cc/research/meyniel-transit-ready-regional-path-sweeps.md): a jump is allowed intrinsically in a child or is punishable in one ambient move. In particular any dangerous pair meeting \(P\) or leaving \(U\) causes rejection. Otherwise the question is whether the partition can have all children connected and of size at most \(b\).

## Unique short routes: a canonical finest partition

Suppose every dangerous pair has a unique simple ambient path of length at most \(p\) (a staying pair uses its one-vertex path). This holds when the ambient girth exceeds \(2p\): two distinct simple paths of length at most \(p\) between the same distinct vertices would contain a cycle of length at most \(2p\). Reject if any requisite path meets \(P\) or exits \(U\). Otherwise make every path's vertex set a hyperedge on \(U\setminus V(P)\), retaining unused vertices as singletons. The connected components of this hypergraph are exactly the blocks of the canonical finest certified partition.

Indeed, a certified child for a dangerous pair must contain its short path, since no alternative path works. Hence any feasible partition is coarser than the hypergraph component partition. Conversely each component contains every required path whose endpoints it includes. It is connected in \(H[U]\), since the union of its connected path hyperedges is connected (or it is a singleton). This certifies the entire partition and minimizes its maximum block size. Under the girth promise find the paths by BFS and merge their vertices by disjoint sets. More generally, without the promise, the same algorithm works if each dangerous pair has a unique short simple path *in the allowable region* \(U\setminus V(P)\); uniqueness and paths can be tested by finding one short path, then deleting each of its edges in turn to check for a short alternative. A distinct simple path between the same distinct endpoints must omit some edge of the first, since containing every edge of a simple path between the same endpoints would give precisely that path. If the allowed arena yields no short path, reject.

## NP-completeness with a three-vertex path and \(p=2\)

Without uniqueness, the decision problem is NP-complete even when \(U=V(H)\), the ambient graph is bipartite with radius at most two, and the fixed guard path has just three vertices. In particular, the complexity is about imposing a prescribed guard map, not about the actual cop number (the square of every reduction graph is cop-win).

Membership in NP follows by verifying connected parts, their sizes, and the bounded-distance condition for every ordered dangerous pair. For hardness reduce Set Cover. Let \(E\) have \(m\ge1\) elements and let \((S_j)_j\) be the sets, with union \(E\). Instances failing the union check are already known NO and can be mapped to any fixed NO instance. Take the path \(a-c-b\), and outside it introduce:
- terminals \(s,w\) and \(t_e\) for each \(e\in E\);
- a mandatory helper \(h\), adjacent to \(c,w\) and all \(t_e\);
- a selector \(z_j\) for each \(S_j\), adjacent to \(c,s\) and to precisely the \(t_e\) with \(e\in S_j\).

These are all edges besides the path, and the graph is connected and bipartite. Every vertex is within two of \(c\). Fix path vertices at their own labels; label all terminals by \(a\), and the helper and selectors by \(c\). The path has length two so **all** tracking inequalities hold. Distances from \(a\) to every terminal are exactly three, and all nonterminals are within two of \(a\). The only dangerous pairs are thus ordered pairs of terminals at distance at most two, including harmless stays. In particular:
- \(w\) and each \(t_e\) force \(w,h,t_e\) into one child because their only length-two route is through \(h\).
- \(s\) and each \(t_e\) force \(s\) into the same child, plus at least one selector \(z_j\) with \(e\in S_j\). These are exactly their possible common neighbors. The selected selectors in this child must therefore cover \(E\).

The resulting mandatory child contains at least \(m+3+\tau\) vertices, where \(\tau\) is the Set Cover optimum. Conversely put all terminals, \(h\), and selectors from any minimum cover in a common child; place all other selectors in singleton children. The large child is connected: \(h\) joins \(w\) and each \(t_e\), and some selected selector joins \(s\) to a covered \(t_e\). A minimum cover on a nonempty universe has no empty selected sets, so all selected selectors lie in that connected child. All dangerous pairs among non-\(s\) terminals have an internal two-edge route through \(h\); the pairs \(s,t_e\) have an internal route through a selected selector. The pair \(s,w\) is not within two in the ambient graph. This is a valid partition with maximum child size \(m+3+\tau\). Setting \(b=m+3+k\) proves the reduction from the threshold \(k\). The construction is linear in the size of the input incidence lists.

The loss of a canonical finest partition occurs already at girth four for \(p=2\). Give the one-element universe two selectors covering it (two distinct selector vertices with the same neighborhood). There are valid partitions using either selector in the large child and leaving the other a singleton. Any common refinement separates both selectors from \(s,t_e\), destroying the required short route. The graph has a four-cycle through \(c\), either two selectors, and \(s\), and has no triangles.

## Audit and prior art

- Direct two-neighborhood checks on all 115 covering families of distinct nonempty sets on universes of sizes 1 to 3, and all 2,138 subfamilies proposed for their large child, verified that readiness holds exactly for the covers. The necessity argument above applies to every partition; the enumeration only checks the constructed form.
- [Karp, Reducibility Among Combinatorial Problems](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf), Set Covering, is the classical hardness input. This reduction does not establish difficulty when the label map is itself freely selectable or when adaptive captures replace readiness.
- [Bonato et al., tree decompositions and cop number](https://arxiv.org/pdf/1308.2839) develop retract covers and handoffs; [González Hermosillo de la Maza and Mohar](https://arxiv.org/abs/2406.01068) study guardability of isometric subgraphs. The present problem concerns partition optimization after the guard labels are fixed, not those guardability questions. [Erde v2](https://arxiv.org/abs/2611.36721) concerns weak Meyniel and is weaker than the universal square-root bound. The targeted primary-source check was not an exhaustive priority search.
