# Nonclique cores and prescribed ends in the rotation method

14 December 2026. A continuation of [rotation–matching closure](ROTATION-MATCHING-CLOSURE.md) for [Chvátal’s toughness conjecture #390](https://github.com/1337isnot1337/solved-conjectures/issues/390). This note gives sufficient conditions in a restricted setting. [Chen, Folz and Shan](https://arxiv.org/abs/2612.22466v3) report a proof of Chvátal’s toughness conjecture for general graphs. Direct written self-audit and finite state checks, no independent review or priority claim.

## A connectivity certificate for virtual edges

Let J be a graph of order at least three, with independence number alpha and vertex connectivity kappa, and let M be a matching of p prescribed edges. If kappa is at least alpha+p, J has a Hamilton cycle using M. The argument adapts the [Chvátal–Erdős longest-cycle proof](https://combinatorica.hu/~p_erdos/1972-02.pdf); the starting cycle comes from [Häggkvist–Thomassen’s common-cycle theorem](https://www.sciencedirect.com/science/article/pii/0012365X82900784) for p independent edges in a (p+1)-connected graph. For p=0 this is the classical theorem; a complete graph is immediate.

Choose a longest cycle C that contains M, and suppose D is a component of J-C. Let A be the neighbors of D on C. Call a vertex a of A eligible when its forward edge aa+ on C is not prescribed. The successor of an eligible a cannot belong to A, since otherwise a path through D could replace that unprescribed edge and extend the cycle. At least one edge on C is not prescribed, so A cannot be all of C. Consequently deleting A separates D from some vertex of C and |A| is at least kappa.

The successors of the eligible vertices are pairwise nonadjacent. Otherwise two eligible a,b with adjacent successors admit the standard splice: remove the eligible edges at a,b, join their successors directly, and join a,b by a path with its interior in D. Because neither successor belongs to A, the two cut edges are disjoint, and the splice gives one larger cycle retaining all prescribed edges. The successor set has no neighbor in D, by being disjoint from A. Together with a vertex in D it therefore gives an independent set of size at least |A|-p+1, contradicting the bound. This proves the certificate.

The additive p term is sharp for this general matching assertion. For p≥1 and s≥2p, take the join of an s-clique with an independent set of s-p+1 vertices. The connectivity is s and alpha=s-p+1. Prescribe p disjoint clique edges. Any Hamilton cycle has exactly p-1 clique-to-clique edges by comparing the degrees spent at its independent vertices, so it cannot use the matching. This does not give a tough-graph counterexample to Chvátal.

The same sufficient condition with p the **number of edges** applies to any prescribed linear forest (not necessarily a matching). Delete all internal vertices of its nontrivial paths, and replace each path by a virtual edge. If h internal vertices are deleted, the remaining graph has connectivity at least kappa-h and independence number no larger than before. There are p-h prescribed independent edges now, so the matching certificate applies. The bound kappa≥alpha+p ensures at least three vertices remain. Lift the virtual edges back to their paths.

## Stitching through a nonclique core

Let S be any vertex subset of order at least three, and H=G-S. Suppose H is k-colorable, and t-tough G meets
```math
t\ge 3(k-1)+6/(t+1).
```
The marked-rotation proof of allocating matched path endpoints never uses edges inside S, so it works unchanged for this S. Let p be the minimum size of a spanning vertex-disjoint path cover of H. In the successful allocation each path induces a disjoint virtual terminal pair on S, with the actual two boundary edges and the entire path available for expansion. The selected p pairs are a matching M. Every initial path cover of minimum size supplies an independent set of size p by choosing one endpoint per path (an edge across two paths would merge them), so p≤alpha(H); the successful allocation also gives 2p≤|S|.

It is therefore enough that the induced core J=G[S] has connectivity at least alpha(J)+p, or that after adding the virtual pairs every remaining nonedge in the core has degree sum at least |S|+p. The first follows from the matching certificate since adding edges only helps connectivity and independence, and the second is the [matching-preserving closure criterion](SEPARATOR-ATTACHMENTS.md). Expand each virtual edge on the resulting Hamilton cycle. This gives genuine integral Hamiltonicity without making the core a clique. The stronger but directly parameterized conditions with alpha(H) in place of p also suffice. No claim is made that high toughness alone forces such a core.

## One reserved port and paths between core vertices

If the displayed inequality on t is strict, one chosen vertex x of S can be reserved from the endpoint allocation. To see this, apply the same rotations with assignments only to S minus x; at any hypothetical failure let r=|R|, let s be the initial slot count at R, and let u≥1 count initially unmatched slots there. The bound on the separator neighbor union is now s-u+1, the internal exterior bound stays 2r-s, and the earlier inequalities become
```math
(t+1)\alpha(G[R])\le 3r+1-u,\qquad
tr\le 3(k-1)r+s+k(1-u).
```
The proof that s≤2 alpha(G[R]) is unchanged; combining the bounds contradicts strictness. In fact for integer k≥2 the relevant positive root is irrational (if its discriminant were a square, two equal-parity factors of 24 would have difference 2(3k-2), which is impossible for integer k≥2). Noncomplete finite graphs have rational toughness, so the non-strict threshold measured at the graph's actual toughness suffices for this reserved step when k≥2.

For any other core vertex y, add the virtual edge xy and ask the core cycle to use M and xy. Since x was reserved, these edges form a linear forest with p+1 edges. The connectivity condition kappa(J)≥alpha(J)+p+1 or the degree-sum condition |S|+p+1 ensures the cycle. For the latter, the closure proof with p+1 protected edges is the same: a complete graph has a cycle containing a prescribed linear forest, and opening an unprotected closing edge leaves at most p+1 forbidden breaks. In a clique no strengthened inequality is needed beyond the clique itself. Now expand the exterior paths and delete the edge xy to obtain a Hamilton path with ends x,y. This gives Hamilton-connectedness between the specified core vertices only, not arbitrary outside vertices.

## Prior art and replay

The ordinary closure operation is [Bondy–Chvátal (1976)](https://doi.org/10.1016/0012-365X(76)90078-9); [Chiba–Tsugaki–Yamashita](https://doi.org/10.1016/j.disc.2023.113633) detail prescribed-matching degree conditions. The initial common-cycle theorem above is distinct from the sharper Lovász–Woodall conjecture at p-connectivity; no use is made of a general solution to that conjecture. Searches for connectivity–independence matching extensions and tough low-colour complements located related results but do not certify priority, particularly for the standalone longest-cycle corollary.

The [rotation replay](check_rotation_matching.py) independently enumerates minimum path covers and maximizes initial endpoint assignments before exploring marked states. It checks 500 generated graphs, including 357 with an unmatched closure and 737 reachable states, and validates the physical external-neighbor bound and the initial-slot independence charge. The finite cases are not used as a premise of any theorem.
