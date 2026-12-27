# Child-partition hardness with freely chosen path-guard labels

Meyniel research checkpoint, 2026-12-27. This concerns the static transit certificate on a **given path**, not the unrestricted cop number. The labels and child partition are both decision variables. Self-audited; no independent review, formal verification, novelty, priority, or conjecture resolution claimed.

## Statement

For the ordinary endpoint game with \(p=2\), it is NP-complete to decide whether a prescribed five-vertex guard path of the whole connected ambient graph admits a static regional certificate with every child of size at most \(b\). Every graph in the reduction has ordinary cop number **exactly two on its square**; indeed, two cops can capture on their first turn. This is a hardness result for the certificate, not for pursuit on the constructed graph class.

Recall from the [fixed-label checkpoint](https://github.com/1337isnot1337/solved-conjectures/blob/bfa2300412c508aaa2619524984e6b3baaf67bcb/research/meyniel-fixed-label-child-partition-complexity.md): labels \(f(x)\) name vertex positions on the prescribed path. They must change by at most two along every ambient square edge. A pair \(x,y\) with \(d_H(x,y)\le2\) but \(d_H(f(x),y)>2\) must have a route of length at most two inside one common child; no child contains guard-path vertices. Membership in NP follows by supplying the labels and connected parts and checking all pairs by BFS.

## Reduction

Start with a Set Cover instance on \(E\), \(|E|=m\ge1\), with nonempty sets \(S_j\) covering \(E\) in union (preprocess empty sets and uncovered elements). Let \(\tau\) be its optimum. Guard path \(P\) is \(0-1-2-3-4\). Outside \(P\) put terminals \(\{s,w\}\cup\{t_e:e\in E\}\), a helper \(h\) and a vertex \(d\). Add these edges:
- \(h\) to 3, \(w\), and every \(t_e\);
- each selector \(z_j\) to 3, \(s\), and to the \(t_e\) with \(e\in S_j\);
- \(d\) to 3;
- for each terminal \(t\), two private connectors \(u_t,v_t\); \(u_t\) has neighbors \(0,d,t\) and \(v_t\) has neighbors \(4,d,t\).

These are all the edges beyond the path. The construction is linear in the set incidence size. The path positions able to catch 0 in a single powered move are \(\{0,1,2\}\) and those able to catch 4 are \(\{2,3,4\}\). In particular the added connectors and their hub do not put vertex 3 within two of 0 or vertex 1 within two of 4. Each terminal, and also \(d\), can jump to both 0 and 4. These endpoints are forbidden from every child, so the readiness condition forces **label 2** at every terminal and at \(d\), regardless of the remaining labels.

The distance from 2 to each terminal and each connector is three. Therefore \(d\) and each terminal must share a child (they are two steps apart via a connector), and each terminal and its own connectors must share it as well. The pair \(w,t_e\) has only the two-step route via \(h\), so the same child contains \(h\). The only two-step routes \(s\to t_e\) use a selector whose set contains \(e\); private connectors do not create new common neighbors of distinct terminals. Thus the child contains selectors covering \(E\). Before counting any selectors this child has \(3(m+2)+2=3m+8\) vertices, so the maximum child size is at least \(3m+8+\tau\).

Conversely use labels \(0,\ldots,4\) on the path itself, 2 on the terminals, \(d\) and all connectors, and 3 on \(h\) and the selectors. Put all terminals, connectors, \(d,h\), and selectors from a minimum cover in one connected child; put each other selector alone. The large child is connected through \(d\) and the private connectors, and the included selectors and helper are attached to terminals. Tracking holds: label difference greater than two could only occur between path vertex 0 and a vertex labeled 3 or 4, or between 1 and 4; none of these pairs is at ambient distance at most two. With label 3 the only out-of-reach vertex is 0, and neither \(h\) nor any selector can jump to 0. The path labels trivially cover their possible replies. With label 2 the only out-of-reach vertices are terminals and connectors, all in the large child. To see that every required jump between vertices of that child remains intrinsic, take an ambient route of length at most two. If it leaves the child it has one interior vertex. Via path 0 or 4 the endpoints must both be connectors of the corresponding type and can instead route via \(d\). Via path 3 it cannot end at a terminal or connector, since none is adjacent to path 3. Path vertices 1 and 2 have no neighbors outside \(P\). Via a discarded selector the endpoints must be terminals: two non-\(s\) terminals can route via \(h\), and \(s,t_e\) can route via a chosen selector containing \(e\). No selector is adjacent to \(w\). This proves readiness. Hence the optimum is exactly \(3m+8+\tau\), including when labels are unrestricted. Testing \(b=3m+8+k\) encodes Set Cover with budget \(k\).

## The graph squares are easy to play on

Path vertex 3 sees every vertex but 0 in the square (\(s\) uses an existing selector). One cop on 3 and one on 0 thus catch any robber immediately. To see that one cop does not suffice, dismantle the square as follows, always taking induced subgraphs of the **original** square:
1. Fold 4 onto 3: 3 has every vertex except 0 in its closed neighborhood, and 4 does not see 0.
2. Fold each terminal onto \(d\): the latter sees everything except 1, and no terminal sees 1.
3. Fold \(h\), all selectors, and all right connectors \(v_t\) onto 3: none sees 0.
4. The remaining left connectors \(u_t\) have identical closed neighborhoods, so fold them into one representative \(u\).

The graph left on \(0,1,2,3,d,u\) is \(K_6\) with the matching \(03,1d,2u\) removed. The six closed neighborhoods have the same size and distinct omissions, so it has no corners. The dismantling criterion gives cop number greater than one. Together with the dominating pair this proves exact two for all the reduction graphs.

## Audit and attribution

I independently recomputed both ambient and child square adjacency from adjacency lists and checked the construction on all 115 covering families of distinct nonempty subsets on 1 to 3 elements. All 2,138 proposed selector subsets passed verification exactly when they cover the universe; every tested ambient square dismantled to a six-vertex core. The necessity proof covers arbitrary labels and partitions, not just those enumerated. This is a cross-check within the self-audit, not independent review.

- [Karp, Reducibility Among Combinatorial Problems](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf) supplies Set Covering hardness; [Nowakowski and Winkler](https://www.sciencedirect.com/science/article/pii/0012365X83901607) supply the dismantling criterion.
- [González Hermosillo de la Maza and Mohar](https://arxiv.org/abs/2406.01068) study one-cop guarding via wide shadows for isometric subgraphs. [Fomin et al., How to Guard a Graph?](https://cris.maastrichtuniversity.nl/en/publications/how-to-guard-a-graph-2/) study a related guarding game; that question does not identify certificate partition size with ordinary cop number. This reduction concerns the specified path, and does not address freely choosing the path or replacing the static protocol by an adaptive one.
- [Erde v2](https://arxiv.org/abs/2611.36721) gives a weak Meyniel bound, not the universal square-root bound. The targeted literature check did not establish exhaustive priority.
