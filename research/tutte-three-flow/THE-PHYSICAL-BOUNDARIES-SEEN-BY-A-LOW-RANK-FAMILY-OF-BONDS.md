# The physical boundaries seen by a low-rank family of bonds

Let $G$ be a quintic graph of globally minimum order among four-edge-connected graphs without a nowhere-zero three-flow. Let $\mathcal H$ be a family of distinct physical bonds of widths at most $w$. A bond has two connected shores. Call a connected bipartite shore **homogeneous** if all its boundary edges meet one bipartition class inside the shore. Singletons are allowed.

Let $s$ be the real affine rank of the load vectors $(|M\cap Q|)_{Q\in\mathcal H}$ as $M$ runs over the perfect matchings tight on every five-cut. At most $A(w,s)$ tests lack a homogeneous bipartite shore, for an explicit bound below independent of graph order. This counts distinct physical bonds, including bonds with identical matching loads. Every other bond passes simultaneously under every bisection giving opposite signs to the ends of each edge of one perfect matching. Consequently only a bounded set of actual edges matters in searching for such a bisection. If the tests refute every bisection and $w\le9$, the order of $G$ is itself bounded in terms of $w,s$.

## Removing the edges accounting for the rank

By the real rank formula for the tight matching face, choose $s$ test rows such that each tested indicator is in their real span together with the site and five-cut rows. Let $F$ consist of the edges of the chosen bonds, those of all nontrivial original five-cuts, and one fixed edge. There are at most eight such five-cuts. Put $f=|F|\le sw+41$ and mark every endpoint of $F$. The trivial five-cut rows are site rows. Thus for each tested bond $Q$ there is a real-valued site function $p$ satisfying
```math
        \mathbf{1}_{e\in Q}=p(u)+p(v)\qquad(e=uv\in E(G)\setminus F).
```
The potential may depend on $Q$. [Native real rank formula](THE-NATIVE-MATCHING-LATTICE-OF-A-MINIMUM-THREE-FLOW-COUNTEREXAMPLE.md). [Count of nontrivial five-cuts](UNIFORM-BOUND-ON-ORIGINAL-FIVE-CUTS.md).

Let $B_h$ be the order-independent bound on the number of bonds of width at most $h$ separating two given sites of $G$. Every edge therefore belongs to at most $B_h$ such bonds. A bond of width at most $w$ crosses at most $\Delta_w=\binom w2 B_w$ bonds of width at most $w$. Indeed, each connected shore of a crossing split contains an edge of the first boundary. The second bond separates fixed representative endpoints of the two chosen edges. [Physical terminal-bond bound](BOUNDED-CONTRACTION-MINORS-FOR-TERMINAL-BONDS.md).

Any bond of a component $K$ of $G-F$ of internal width at most $h$ extends to a physical bond of width at most $h+f$. Attach all other components whole, using a spanning tree of the component graph rooted at $K$. Assign each child to the side containing the attachment point on its parent. Both shores stay connected and every edge of the original internal boundary still crosses.

At most $(2f-1)B_w$ tests separate two marks, by comparing a reference mark to each other one. For any remaining test let $S$ be its unique shore without marks. All of $S$ lies in one component $K$ of $G-F$, and all edges of $\partial S$ lie in $K$. If $K-S$ has multiple components, each contains a mark, since a component without one could not reach any other in the connected graph $G-S$. Any such component gives a bond of $K$ of width at most $w$ separating two marks, since all the other components meet $S$ by an edge. Its physical extension shares an edge with $\partial S$. There are at most $(2f-1)B_{w+f}$ extensions separating marks and at most $(w+f)B_w$ tests meeting the boundary of each along an edge.

## Potentials force a bipartite bank

For every test left, $S$ and $T=K-S$ are connected. Within each bank $p$ alternates sign along edges. Its absolute value is constant there, and a nonzero magnitude makes its signs a bipartition. If $p$ on $S$ has magnitude $a>0$, and both signs occur among its boundary owners, $T$ has owners with values $1-a,1+a$. Their absolute values differ. Thus when $S$ is not homogeneous bipartite, $p$ vanishes throughout $S$. On $T$ it takes values in $`\{-1,1\}`$, with all owners at $+1$. In this case $K$ is nonbipartite. A bipartition of $K$ would restrict on $T$ to its unique bipartition up to reversal, placing all the $S$ owners in one color class.

In a component $K$ admitting the latter case, choose a mark-free shore $S_0$ of minimum order among such tests. Fix a mark in $K$ outside all these shores. A shore containing $S_0$ separates that mark from a fixed site of $S_0$, so there are at most $B_w$ such tests. An intersecting incomparable shore crosses the split of $S_0$ since both shores avoid the mark. There are at most $\Delta_w$ of those. A disjoint adjacent shore contains one of at most $w$ neighbors of $S_0$, giving at most $wB_w$ tests. Minimum order rules out strict containment in $S_0$.

Suppose $S,S_0$ are disjoint and nonadjacent. Their common exterior in $K$ is nonempty and disconnected. If connected, the bipartitions of $K-S$ and $K-S_0$ could be made to agree on it. Their union covers all edges of $K$, contradicting nonbipartiteness. Each component of the common exterior has a neighbor in each shore by connectivity of the two complements. Any one component gives a bond of $K$ whose other shore is connected through a second component. Its internal width is at most $2w$, it meets $\partial S$ along an edge, and it separates two neighbors of $S_0$. Its physical extension is among at most $\binom w2 B_{2w+f}$ options. Each shares an edge with at most $(2w+f)B_w$ tests.

There are at most $f+1$ components of $G-F$. Summing proves that the number of tests lacking a homogeneous bipartite shore is at most
```math
\begin{aligned}
 A(w,s)={}&(2f-1)B_w+(2f-1)B_{w+f}(w+f)B_w
 \\ &+(f+1)\left[(w+1)B_w+\Delta_w+
              \binom w2 B_{2w+f}(2w+f)B_w\right],
 \qquad f=sw+41 .
\end{aligned}
```
The expression replaces $|F|$ by its upper bound throughout. The [exact graph check](verify_physical_bond_potentials.py) tests the potential dichotomy and common-exterior assertions independently of counterexample minimality.

## A bounded set of original edges for the matching and signing decisions

Let $S$ have a homogeneous bipartition $U,V$ with all boundary edges at $U$. Summing physical degrees gives $5(|U|-|V|)=|\partial S|$. Any physical perfect matching uses precisely $|V|$ internal edges of $S$ and $|U|-|V|$ boundary edges. Giving matched sites opposite signs therefore implies $|\sigma(S)|\le |\partial S|/5$, which passes the three-flow inequality $3|\sigma(S)|\le|\partial S|$.

Let $D$ be the union of the boundaries of all remaining tests. Thus $|D|\le wA(w,s)$. For a physical perfect matching $M$, record $M\cap D$ and direct those edges from positive to negative. On each remaining test the signed sum is exactly the sum of its oriented crossing contributions. Extending the directions arbitrarily to the rest of $M$ thus gives a passing bisection exactly when these inequalities hold. This retains the identity of matched edges participating in several cuts.

There are at most $3^{|D|}$ directed partial traces. An unsigned trace is attainable by requiring its chosen edges in a perfect matching and forbidding the other edges of $D$. To restrict to the five-cut-tight face, minimize the total of the nontrivial five-cut loads under those requirements and check for equality with the number of those odd cuts. Every perfect matching crosses each at least once.

Finally suppose the tests exclude **every** bisection. At each physical edge the punctured-flow theorem supplies two distinct tested bonds containing that edge of widths congruent to one modulo three, singling it out on one common diagonal. Outside $D$ both witnesses have homogeneous bipartite shores. Their widths are divisible by five, hence congruent to ten modulo fifteen. If the family contains no homogeneous bonds of that residue, every physical edge has two witness incidences among the exceptional tests. In particular, whenever $w\le9$ we obtain
```math
                          5|V(G)|\le wA(w,s).
```
At higher widths the argument permits homogeneous witnesses of widths $10,25,40,\ldots$. The existence of a passing assignment on the exceptional edges also remains open. [The two private witnesses of a punctured edge](PRIVATE-DIAGONALS-IN-A-REFUTING-FAMILY-OF-THREE-FLOW-CUTS.md).
