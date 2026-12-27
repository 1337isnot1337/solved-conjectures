# Transit-ready regional path sweeps for graph powers

Research checkpoint for Meyniel's conjecture, 2026-12-27. Ordinary visible equal-speed endpoint game on a graph power; a cop or robber may stay. Self-audited only. No independent mathematical review, formal verification, exact publication checks, or priority claim. This does not resolve Meyniel or claim an efficient search for a decomposition.

## Regional certificate and bound

Let \(H\) be connected and \(p\ge1\). Write \(d_U\) for the intrinsic distance in \(H[U]\), infinite with an endpoint outside \(U\). A rooted finite recursion begins at \(V(H)\). A leaf \(U\) is connected and is assigned \(c(H[U]^p)\) (or any proved upper bound). An internal connected region \(U\) specifies an actual simple path \(P=(v_0,\dots,v_L)\) in \(H[U]\), and partitions \(U\setminus V(P)\) into nonempty connected children. These need not be the components: a certified guard may catch inter-child moves even when the base graph has edges between children. Call the child containing \(x\) \(W(x)\); on \(P\), take \(W(x)=\varnothing\).

For each \(x\in U\) define
\[
 F_x=\{y\in V(H):d_H(x,y)\le p,\ d_{W(x)}(x,y)>p\},
 \qquad
 J_x=\{i\in[0,L]:d_H(v_i,y)\le p\ \text{for all }y\in F_x\}.
\]
A label map \(f:U\to[0,L]\) certifies this split if \(f(x)\in J_x\) and \(|f(x)-f(z)|\le p\) whenever \(d_U(x,z)\le p\). Identity on \(P\) is not required. The cops use only path moves to track but an ambient move for the terminal capture. In particular \(F_x\) includes exits from the entire current region, even if their base routes do not meet \(P\). It also includes jumps with endpoints in the same child that have no sufficiently short route contained in that child. Both clauses are essential to the handoff proof; this rule places no condition on a move's actual interior.

**Claim.** If all internal splits are certified and the largest leaf cost is \(k\ge1\), then \(c(H^p)\le k+1\). When there are no leaves because all branches end at a path filling its region, two suffice. A recursion consisting of just a leaf uses its leaf cost.

**Proof.** The active parent guard maintains the invariant that the robber must act through the current intrinsic powered arena or be caught on the next cop turn. More precisely, once the parent guard is at its label for the preceding robber location, inspect the latest robber move first: if it was forbidden, capture immediately. Otherwise the chosen child has not changed and that move had a short route contained entirely in the child. At the root there is no parent guard and every legal move is intrinsic.

A free cop walks to the indicated path, then chases the shadow \(v_{f(x)}\) along the path power. During setup the previous guard is still active (including on any turn when the free cop relocates). If the robber survives, the shadow moves by at most \(p\) path edges. The cop moves greedily toward the shadow by up to \(p\) edges each cop turn; before succeeding, the cop cannot pass the shadow and advances \(p\) edges in the same direction each such turn. Thus the cop reaches the current label after at most \(\max(1,\lceil L/p\rceil)\) turns from the path. If robber and cop coincide physically, the game is already over. Otherwise the new guard is now at \(f(x)\) before the robber replies. Every reply in \(F_x\) can be taken in one ambient-powered cop move, so the old guard is no longer needed, even for replies leaving \(U\). On every allowed reply \(y\) the new guard may instead advance to \(f(y)\) and repeat the invariant. If \(x\in P\), every reply is forbidden, so there is no child to pursue and capture is guaranteed. Otherwise every unpunished reply stays in \(W(x)\), with an intrinsic legal move there. Iterate the finite recursion. At a leaf, one guard is kept active while \(k\) free cops relocate and use a winning strategy in its intrinsic power. Their moves are legal ambient moves and any attempted violation of the intrinsic arena is caught by the guard. This proves the bound. At a path-only terminal split the same acquisition works with a single free cop, so two suffice for a recursion with only such terminals.

## Exact polynomial test for the prescribed static path split

Compute distances by BFS in the ambient graph, region, and children. The guard list \(J_x\) need not be an interval. For the directed arcs of \(H[U]^p\), start \(f(x)=\min J_x\), rejecting any empty list. When an arc \(zx\) violates \(f(x)\ge f(z)-p\), raise \(f(x)\) to the smallest list value at least \(f(z)-p\), rejecting if no such value exists. Initially every feasible vector dominates the current vector; a raise preserves this fact since every feasible \(g\) satisfies \(g(x)\ge g(z)-p\ge f(z)-p\). There are at most \(|U|L\) strict raises. At termination without rejection all inequalities hold, so the returned vector is feasible and coordinatewise least. This is a finite ordered-domain propagation rule, not an algorithm for general adaptive guarding or choosing paths/partitions. I compared it with brute force on all 64 graphs on four labeled variables and all \(8^4\) list assignments over \(\{0,1,2\}\), with \(p=1\) in the binary constraints: 262,144 agreeing feasibility and least-vector checks.

## Explicit separation from intrinsic powered retraction

Take \(p=2\), path \(0,1,2,3,4\), and these additional edges:
\[
 0\,10;\ 1\,14;\ 2\,11;\ 3\,10;\ 4\,5;\ 5\,8;\ 5\,12;\
 6\,11;\ 7\,10;\ 8\,11;\ 9\,10;\ 9\,11;\ 10\,11;\
 10\,14;\ 11\,13.
\]
The only child is \(\{5,\ldots,14\}\). The labels in order \(0,\ldots,14\) are
\[
(3,1,2,3,4,2,0,1,2,1,2,1,2,0,1).
\]
For audit, the lists in the same order computed directly by closed two-neighborhood intersections are
\[
03,\ 0123,\ 2,\ 3,\ 4,\ 234,\ 01234,\ 0123,\ 234,\
0123,\ 23,\ 0123,\ 234,\ 01234,\ 0123,
\]
where each digit is one allowed index. Every label satisfies its list and every ambient square edge has label difference at most two, verified by enumerating neighbors and neighbors of neighbors. In particular \(J_0=\{0,3\}\) is disconnected on the path. No constant map is possible since \(J_2=\{2\}\) and \(J_3=\{3\}\). The ambient square edge \(03\) (via 10) makes an identity-on-path map to the intrinsic path square impossible. This comparison is for the specified path and intrinsic path power, not for every possible powered guard of the graph.

In the intrinsic child square, the following successive corner folds are valid (vertex to dominator):
\[
5\to8,\ 6\to8,\ 7\to9,\ 9\to10,\ 10\to11,\ 12\to8,\
8\to11,\ 13\to11,\ 11\to14.
\]
All folds are in the successive induced subgraphs of the original child square, not powers recomputed after deletions. Thus the upper bound is two. For the lower bound, in the ambient square fold \(0\to3,\ 1\to2,\ 2\to10,\ 6\to8,\ 7\to3,\ 9\to10,\ 12\to4,\ 13\to8,\ 14\to3\). The residual induced graph on \(3,4,5,8,10,11\) is \(K_6\) minus the matching \(38,4\,11,5\,10\). It has no dominated vertex, since the closed neighborhoods all have equal size and distinct missing vertices. The classical dismantling criterion gives that the ambient square is not cop-win, so it needs exactly two. All listed folds were cross-checked against their corresponding two-neighborhood matrices within this self-audit, not by an independent reviewer.

## Prior art and boundaries

- [Bonato, Clarke, Finbow, Fitzpatrick and Messinger, A note on bounds for the cop number using tree decompositions](https://arxiv.org/pdf/1308.2839): ordinary-game retract-cover guards and reusable handoffs. The shadow and guard-reuse ideas are classical.
- [González Hermosillo de la Maza and Mohar, Guarding isometric subgraphs and Cops and Robber in planar graphs](https://arxiv.org/abs/2406.01068): wide-shadow characterization of one-cop guards for isometric subgraphs. Here the certified outcomes are forbidden powered endpoints, including shortcut endpoints, and the indicated path need not be isometric even in the intrinsic powered-move comparison.
- [Jeavons and Cooper, Tractable constraints on ordered domains](https://ora.ox.ac.uk/objects/uuid%3A2afa1264-e1fe-42d3-a113-aeb147f7a02f): ordered-domain constraint tractability already covers the propagation ingredient.
- [Nowakowski and Winkler, Vertex-to-vertex pursuit in a graph](https://www.sciencedirect.com/science/article/pii/0012365X83901607): classical dismantling criterion.
- Earlier local work on [regional retract sweeps](https://github.com/1337isnot1337/solved-conjectures/issues/2026#issuecomment-8121915924) and [adaptive two-corridor transit guards](https://github.com/1337isnot1337/solved-conjectures/issues/2026#issuecomment-8122856286) used stronger retraction or more specific geometry. The present bound depends on finding a certified path recursion; it gives no general existence claim. [Erde v2](https://arxiv.org/abs/2611.36721) states a weaker general upper bound than the square-root conjecture. The targeted literature check did not establish novelty or exhaustive priority.
