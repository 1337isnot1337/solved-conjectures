# Bounded interfaces and terminal linkage in quintic bipartite pieces

Let $`H`$ be a simple bipartite graph with labelled ports and degree five at every vertex when ports are counted. Its response is the set of nonzero signed port tuples extending to an orientation with ordinary outdegrees one or four. Fix $`W\ge\max(8,p)`$ where $`p`$ is the initial number of ports.

**There is an effective reduction with no interface larger than $`W`$, even after arbitrarily many splits.** The number of pieces after shortening is bounded in terms of $`W`$. Each remaining piece is a single vertex or has $`q\in\{W-2,W-1,W\}`$ ports. In the latter case every nonempty proper vertex set $`X`$ with $`t`$ ports satisfies
```math
 |\delta_H(X)|\ \ge\ \min(t,q-t)+(W-q)+1.                    \tag{WL1}
```
Here cuts within a piece count only its internal edges. Every owner has at most two ports, and at most one when $`q<W`$. Consequently all sufficiently large leaves without a bounded-width cyclic bond have every balanced boundary response. Full leaves have bounded physical replacements preserving the rooted quintic cut bounds.

## Splitting with a fixed ceiling

At a node with $`q`$ ports, split on any proper nonempty vertex set with cut size $`k`$ and $`t`$ of its ports whenever $`k+\max(t,q-t)\le W`$. Each cut edge gives opposite ports on the children. Their arities are $`k+t`$ and $`k+q-t`$, establishing the ceiling. Vertex counts strictly decrease, so exhaustive splitting terminates. A disconnected node always splits at width zero. Each terminal nonsingleton satisfies (WL1). A vertex with $`a`$ ports has internal cut size $`5-a`$. If $`a>q/2`$ then (WL1) gives $`5-a>W-a`$. Otherwise $`5-2a>W-q`$. This proves the owner bounds and gives $`q\ge W-2`$ at any active port. A portless nonsingleton splits at a single vertex.

After deleting any $`W-q+1`$ internal edges, any two disjoint equally numerous sets of ports can still be linked by edge-disjoint paths with the pairing to be chosen. Attach separate leaves for the distinct incidences. Across any owner partition, the number of source ports on one side minus the number of target ports there is at most the smaller of the two total port counts. By (WL1) the remaining internal capacity suffices, and integral max flow joins the leaves, including at coincident owners.

## Bounding the number of leaves

Use the [signed-support and cut-profile splice](FOUR-CUT-CHAIN-PUMPING.md#5-concrete-splice-of-equal-signatures) at every width up to $`W`$. Choose any order on the $`q`$ ports of each node. Store their bipartition colors and partition by common owner, the complete signed response, and the following cut table. For each bit pattern giving the memberships of the $`q`$ port owners, also record independently the two shore sizes truncated at two. At that index store the minimum internal cut truncated at eight, with value eight also used for unattainable indices. Including arity, there are at most
```math
 S(W)=\sum_{q=0}^W 2^q\max(1,q)^q\,2^{2^q}\,9^{9\cdot 2^q}
```
states. The two truncated sizes have nine ordered possibilities. Every value below eight is exact and attained.

If a state repeats on a root-to-leaf path, replace the earlier fragment by the existing later fragment and attach its ordered slots to the earlier exterior. The owner partition prevents new parallel edges in a simple host, and the colors preserve its bipartition wherever required. The labelled exterior, including its prescribed root edges, is fixed. Matching signed supports preserves every exterior completion in both directions. For any host cut below eight, its width is the sum of the two internal cuts and the Hamming distance of the port memberships. A matching entry gives a cut no wider with the same two shore sizes truncated at two. Thus the conditions that all proper cuts have width at least five and that all cuts with two vertices on both sides have width at least eight survive in either direction. The same argument for each ancestor's table preserves its state.

Retain the expression below the substituted node and discard the intervening nodes and their other branches. Surviving leaves keep their internal graph and port incidences; at the earlier exterior the original slot labels are retained. Recompute states and repeat. There remain at most $`S(W)`$ nodes on any path and at most $`2^{S(W)}`$ leaves, even when both children repeatedly attain the ceiling. The replacement uses actual descendant fragments. It need not preserve an embedding.

## A matching test on all the irreducible leaves

Write $`A,B`$ for the classes. Select an $`A`$ port directed out and a $`B`$ port directed in. Let $`r_A,r_B`$ be the counts selected. Suppose the selected ports have distinct owners within each class and $`r_A-r_B=|A|-|B|`$. Try to give each vertex exactly one selected incidence, by taking a perfect matching after deleting the selected owners. Direct matching edges from $`A`$ to $`B`$ and all other internal edges in reverse. If this test fails on a nonsingleton leaf, some proper $`X`$ satisfies
```math
 |\delta_H(X)|-\min(t,q-t)\ \le\ 3\max(r_A,r_B)-5.          \tag{WL2}
```
Every such prescription with at most one port selected in each class extends. When $`q<W`$, all such prescriptions with at most two in each class extend. The conclusions also hold after reversing all port signs.

Indeed, take a deficient nonempty Hall set $`U`$ of remaining $`A`$ vertices. Put $`X=U\cup N_H(U)`$ and $`d=|N_H(U)|-|U|`$. If $`b'`$ selected $`B`$ owners lie in $`N_H(U)`$ then $`d\le b'-1`$. The set $`X`$ is proper: if $`U=A`$ and $`N_H(U)=B`$, there are no selected $`A`$ owners and $`d=r_B`$ by size balance. Write $`a,b`$ for the counts of all ports on $`U,N_H(U)`$ and $`m_A,m_B`$ for the total class port counts. Then $`b\ge b'`$, $`m_A-a\ge r_A`$ and $`m_A-m_B=5(|A|-|B|)`$. All internal boundary edges run from $`N_H(U)`$ to $`A\setminus U`$. Subtracting internal degree sums gives
```math
 |\delta_H(X)|=5d+a-b,\qquad
 |\delta_H(X)|-\min(t,q-t)
 =\max\{5d-2b,\ 5(d+r_A-r_B)-2(m_A-a)\}.
```
The entries are at most $`3r_B-5`$ and $`3r_A-5`$, proving (WL2). If both counts are two and $`q=W`$, a failed matching requires $`d=1`$, both selected $`B`$ owners in $`N_H(U)`$ and $`\min(b,m_A-a)=2`$. Its cut attains (WL1) with equality. A failure of this matching still permits other orientations.

## Bounded physical replacements for full leaves

For every pair of color counts $`q_A,q_B`$ with $`q_A-q_B`$ divisible by five and $`2\le q=q_A+q_B\le W`$, there is an effectively findable bounded simple bipartite replacement with these counts, distinct owners and full balanced support. It applies to an unmarked full piece with at least two vertices even if its ports share owners. Require all new owners to be at mutual distance greater than $`q+8`$, the order to be at least $`N(q)=45(q(4q+16)+5q+16)`$, and no cyclic internal bond to have width at most $`C(q)=15q(4q+16)+4q`$. The [exact forest theorem](EXACT-FOREST-BOUNDARY-RESPONSE-FOR-BIPARTITE-PIECES.md) then gives full support.

To see existence, start with arbitrarily large simple five-regular bipartite graphs of fixed positive edge expansion and arbitrarily large prescribed girth. For example, the random-lift proof of [bound RG1 in the five-flow block-direction note, PR #1236](https://github.com/1337isnot1337/solved-conjectures/pull/1236/files#diff-f84ae9636ddcf519582beb22134737e1c189d71df7246de8bb2ce7f544cced37) applies to the five-regular base $`K_{5,5}`$: its new adjacency cutoff is $`2\sqrt4+\epsilon<5`$, and avoiding all cycles up to any fixed length has positive limiting probability. With expansion lower bound $`h>0`$, a cut with cycles on both sides has width at least $`h`$ times the girth, since each side contains at least that many vertices. [Bordenave, Corollary 24](https://arxiv.org/pdf/1502.04482#page=32). [Greenhill, Janson and Ruciński, Lemma 5.1](https://arxiv.org/pdf/0907.0958#page=18).

Interchange colors to take $`q_A\ge q_B`$. Delete $`(q_A-q_B)/5`$ vertices in $`B`$ and $`q_B`$ ordinary edges, taking all these sites sufficiently far apart. Place a port at each surviving cut incidence. The two ends of a deleted edge and the neighbors of a deleted vertex are far apart in the remainder by girth. Its minimum internal degree is at least four. Every cut with cycles on both sides extends to such a cut in the original graph of width at most its new width plus $`q`$ by replacing the deleted vertices on either side and restoring the deleted edges. Choose the initial cyclic width greater than $`C(q)+q`$. The remainder is connected, since otherwise its minimum degree forces cycles on both sides of a zero cut. For effectiveness, enumerate finite graphs until the required order, distances and cyclic widths have been checked. Taking the maximum over the finitely many color counts bounds the representative order in terms of $`W`$.

To check physical cut bounds in a rooted host, consider a cut of width at most seven after replacement. Inside the new piece at least one side must be a forest, since cycles on both sides imply a cyclic bond of no greater width. Reverse the whole cut to take the forest as its chosen trace $`X`$. Its internal boundary is $`3|X|+2c-q_X`$, where $`c`$ counts its components and $`q_X`$ its ports. Hence $`|X|\le(7+q)/3`$ and each tree component meets at most one port by their separation. Let $`Z`$ be the chosen shore outside the new piece. Adding a nonempty tree of order $`s`$ to $`Z`$ increases the physical cut by at least $`3s+2-2\ge3`$, since it sends at most one edge into $`Z`$. If both $`Z,X`$ are nonempty, the old width of $`Z`$ alone was at least five, giving at least eight now. If $`Z`$ is empty, two or more forest vertices have physical width at least eight. If $`X`$ is empty, the cut is the old cut of $`Z`$ and both the old and new whole pieces are nonsingletons. Thus all required lower bounds persist. The new owners are distinct so simplicity also persists. This construction preserves the response and the cut lower bounds, while the descendant splice preserves the entire truncated table.

## Remaining finite-core question

Apply $`W=68`$ to each connected exceptional component of the [nine-port triangle reduction](FINITE-INTERFACES-IN-ALL-THREE-TRIANGLE-PATTERNS.md). Every unbounded nonfull leaf now has 66, 67 or 68 ports, satisfies (WL1), and has a cyclic bond of width at most $`C(q)`$ by the forest theorem and the owner bound. The smaller port count on that bond is strictly less than its internal width. There are boundedly many such leaves, and full leaves can be replaced even in the physical graph. The order and signed responses of the strictly linked nonfull leaves remain to be controlled.
