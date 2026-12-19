# Many independent cycles in the crossing graph of a bounded-width refutation

Let $G$ be a simple quintic graph of minimum order $n$ among all four-edge-connected multigraphs without a nowhere-zero three-flow. Suppose the inequalities $3|\sigma(S)|\le|\delta_G(S)|$ on bonds of width at most $w$ rule out every bisection $\sigma$ of $V(G)$. Keep an inclusion-minimal refuting subfamily and form its crossing graph $H$. Its vertices are the retained physical bonds, and two bonds are adjacent when all four intersections of their shores are nonempty.

The order of $G$ is at most $C_w\mu(H)$, where $\mu(H)=|E(H)|-|V(H)|+1$ is the cycle rank of the connected crossing graph. In particular $n=O_w(t\log(t+1))$ if $t$ is the maximum number of vertex-disjoint cycles of $H$. Every induced path in $H$ with no branching vertices has bounded length at fixed $w$. More generally a long induced path requires linearly many additional tests adjacent to the path.

Write $B_w$ for the uniform bound on the number of width-at-most-$`w`$ bonds separating two specified sites of $G$, and $\Delta=\binom w2 B_w$. The separator theorem gives connectedness and maximum degree at most $\Delta$ for $H$. Every nontrivial split is crossed by some retained test, and an even split is crossed at least twice. Finally $5n\le w|V(H)|$: each of the $5n/2$ physical edges belongs to at least two distinct retained bonds. [Rooted bond bound](BOUNDED-CONTRACTION-MINORS-FOR-TERMINAL-BONDS.md#enumerating-every-bond-at-fixed-terminals). [Separator theorem](A-REFUTATION-OF-ALL-THREE-FLOW-SIGNINGS-MUST-CROSS-EVERY-SEPARATOR.md). [Private edge incidences](PRIVATE-DIAGONALS-IN-A-REFUTING-FAMILY-OF-THREE-FLOW-CUTS.md#two-opposite-signs-at-a-missing-edge).

## A physical edge charged to a test outside an induced path

Take an induced path $C_1,\ldots,C_m$ in $H$. Mark both endpoints of one physical cut edge of $C_1$ and both endpoints of one cut edge of $C_m$. At most $3B_w$ retained bonds separate any mark from a fixed first mark. For each remaining index $3\le i\le m-2$, let $A_i$ be the shore of $C_i$ containing no mark.

No shore of a nonneighbor $C_j$ on the path is contained in $A_i$. For $j\ge i+2$, suppose $A_i$ contains a shore of $C_j$. Both shores of $C_{j+1}$ meet that shore because the two consecutive cuts cross. Compatibility with $C_i$ then puts one shore of $C_{j+1}$ entirely inside $A_i$. Propagation gives a whole shore of $C_m$ in $A_i$, impossible since both its shores contain marks. The endpoint case $j=m$ is immediate. The argument toward $C_1$ is identical. Thus every nonneighbor on the path keeps $A_i$ intact. The unmarked shores at nonconsecutive indices are disjoint: their splits are compatible, their complements contain all the marks and neither shore can contain the other.

The two neighbor cuts $C_{i-1},C_{i+1}$ are compatible, so they divide $A_i$ into at most three nonempty membership classes. It has at least four sites: in a simple quintic graph a shore of order $s\le3$ has cut width at least $5s-s(s-1)\ge3s$ and cannot be needed in a minimal refutation. Choose a class $U\subseteq A_i$ of size at least two. Its split is nontrivial. A retained test $D$ must cross it. Every path test keeps $U$ intact by the preceding paragraph or the definition of the class, so $D$ is outside the path.

This $D$ crosses at least one of $C_{i-1},C_i,C_{i+1}$. Otherwise, since $D$ splits $U$, compatibility with $C_i$ places one shore of $D$ inside $A_i$. Each neighbor cut has both shores meeting the complement of $A_i$. Compatibility with both neighbors therefore puts that shore of $D$ entirely in the class $U$ that it meets, contradicting crossing the split of $U$.

The physical shore $A_i$ is connected because $C_i$ is a bond. Since $D$ splits $U$, some edge of $\delta_G(D)$ is internal to $A_i$. Shores charged from indices of one parity are pairwise disjoint, so $D$ receives at most $2w$ charges across both parities. Write $L=4+3B_w$, and let $b_P$ count path vertices of degree at least three in $H$. This proves
```math
 |N_H(P)\setminus P|\ge (m-L)/(2w),
 \qquad m\le L+3b_P .
```
For the second bound each charged index is within one step of a path vertex adjacent to its off-path witness. Since $3\le i\le m-2$, that vertex already has two neighbors on the path.

## Two odd cycles at the neighbor of each leaf

Two classes of pairwise compatible splits on an even ground set admit one bisection of discrepancy at most one on every member. In each class root the shores away from one site. They form a laminar family. From the bottom up pair the remaining sites of each shore, leaving at most one site unmatched there, and finish the matching at the top. Its pairs cross any shore in that class at most once. The union of the two perfect matchings consists of even alternating circuits, allowing doubled edges. Alternate signs to make both matchings opposite. [The two-matching argument](PAIRING-THE-ODD-VERTICES-ACROSS-MINIMUM-ODD-CUTS.md#protecting-a-second-set-of-cuts).

Let $Q$ be the sole test crossing a nontrivial split $A\mid B$. Both shores are odd by the separator theorem. For either side, say $A$, consider the tests having a shore strictly inside $A$, together with $Q$. Their crossing graph must contain an odd cycle.

Suppose this graph is bipartite and take its two color classes. Use the shores of the local tests contained in $A$. Within each color these are laminar, since their complements all meet $B$. Local members of $Q$'s color lie wholly in $A\cap Q$ or $A\setminus Q$: the outside $B$ meets both sides of $Q$. In that class replace $Q$ by these two sets, preserving laminarity. Add a dummy site to $A$ and apply the two-matchings construction to its even augmented ground set. Restrict back to $A$ and reverse all signs if necessary to get $\sigma_A(A)=1$. All local tests pass. The two parts of $A$ have opposite parities. Their sums have magnitudes at most one, so the odd part has sign sum one and the even part zero.

On $B$ contract the two parts of $A$ to caps. Completely split the even cap and reduce the odd one to degree five, giving a smaller four-edge-connected graph. In a lifted flow choose the odd cap's divergence $+3$. The two cap divergences agree exactly with the threefold sign sums on the two parts of $A$. On combining with $\sigma_A$, every test internal to either shore passes, the total is balanced, and on $Q$ the cap contribution is reproduced exactly. This contradicts refutation. The same argument on $B$ gives a second odd cycle using its own local tests and possibly $Q$.

## Bounding order by the cycle rank

Put $k=|V(H)|$, $`b=|\{v:\deg_H(v)\ge3\}|`$ and let $\ell$ count the leaves of $H$. We have $\mu(H)\ge1$ because a bipartite crossing graph could not refute the bisections. Take a vertex set $Z$ meeting all cycles of $H$, with $1\le z=|Z|\le\mu(H)$ by taking one endpoint of each edge off a spanning tree. Mark the endpoints of one physical cut edge of each test in $Z$.

For a leaf test with unique neighbor $Q\notin Z$, apply the odd-cycle conclusion to the leaf's split. Its two sides each contain a shore of a test from $Z$: in each of the two cycles the only possible nonlocal test is $Q$. Each such shore contains a marked endpoint. Therefore every such leaf separates the fixed set of at most $2z$ marks. Counting against a fixed first mark and adding leaves adjacent to $Z$ gives
```math
 \ell\le(2z-1)B_w+\Delta z,\qquad
 b\le 2\mu(H)-2+\ell\le(2+2B_w+\Delta)\mu(H).
```
The middle inequality sums $\deg_H(v)-2$. When $b>0$, deleting the branching vertices leaves at most $\Delta b$ components, each an induced path, possibly a single site. Each path has at most $L$ vertices, since none is branching in $H$. Hence $k\le(1+L\Delta)b$. When $b=0$, $H$ is a cycle and deleting one vertex gives an induced path of order $k-1\le L$. In either case one may take
```math
 C_w=\frac w5\bigl(L+1+(1+L\Delta)(2+2B_w+\Delta)\bigr).
```

By the Erdős–Pósa theorem $H$ has a feedback vertex set of order $O(t\log(t+1))$ when its maximum number of vertex-disjoint cycles is $t$. Deleting a vertex of degree at most $\Delta$ removes at most $\Delta$ from the total cycle rank. Hence $\mu(H)=O_w(t\log(t+1))$. These cycles use disjoint sets of physical bonds; their shores and cut edges may overlap in $G$. The argument gives no unconditional bound on their number or the refuting width. [Erdős and Pósa, *On Independent Circuits Contained in a Graph*](https://doi.org/10.4153/CJM-1965-035-8).
