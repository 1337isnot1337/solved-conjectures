# Recovering two arbitrary missing sites of a triangle wing

**Partial theorem for [Conway's problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352), 12 December 2026.** The 70-vertex graph in [the modular overlap theorem](WINGS.md) determines the full marked graph. For this reconstruction the two omitted wing sites may even be nonmates. This is a uniqueness and recognition result. It leaves existence open.

**Theorem.** Suppose $G$ is $k$-regular, $k\ge14$, with exactly one common neighbor per adjacent pair and two per nonadjacent pair. Choose an edge $pq$, and let $o$ be its common neighbor. Delete $N[p]\cup N[q]$ and any two further neighbors $u,v$ of $o$ outside that union. Every isomorphism of the remaining induced graphs extends uniquely to an isomorphism of the original graphs respecting the two unordered pairs, in their given roles. Recovery takes polynomial time.

In particular no labels of the surviving points need be supplied. The proof recovers the two missing sites and applies [the common exterior reconstruction](README.md). In the setting of [two intersecting triangles](https://github.com/1337isnot1337/solved-conjectures/blob/ace6a50b1ad87cce022f73ba5ccd1652ac9fde1f/research/conway-99-triangle/OVERLAP.md), the mate case supplies one whole triangle exterior and ten individual wing sites, with their induced edges. The inputs of [the simultaneous forty-row results](https://github.com/1337isnot1337/solved-conjectures/pull/1961) differ.

## Identifying the visible parts

Let $X,Y,Z$ be the private neighbors of $o,p,q$ relative to their triangle. Each of these wings is internally matched, with a perfect matching between each two. Let $U$ be the triangle exterior. Its vertices carry the nonmate pairs of $X$, each once, as their $X$ contacts. The same holds with $Y$ or $Z$. Each wing point occurs in $k-4$ such pairs. The visible graph $F$ is on $U$ and the surviving $X$ sites. Its order $k^2/2-2k$ determines $k$. Put $`D=\{u,v\}`$.

* The $X$ sites whose mates also survive are precisely the degree $k-3$ sites, called ordinary here. Their number is $k-4$ for deleted mates and $k-6$ otherwise. In fact an $X$ site sees its mate and its $k-4$ pairs in the edge exterior, and each point of $U$ has degree $k-4$ there.
* If the deletions are nonmates, two surviving $X$ sites have lost their mates. Call these two sites dangling. Among the sites of degree $k-4$ with no ordinary neighbor are exactly the two dangling sites and the $U$ site with their pair. They induce a path on three vertices with the dangling sites as endpoints. Indeed a point of $U$ of degree $k-4$ has both its $X$ contacts visible.
* This recovers $U$ and the subset $Q$ of $U$ avoiding $D$. The latter has degree $k-4$ in $F$. In the mate case $Q$ consists of the 40 common exterior sites when $k=14$. In the nonmate case there are 41.

For the visible vertices compute
```math
K=(k-2)I+2J-F-F^2.
```
Here and below we also use $F$ for adjacency. This matrix counts shared neighbors among the deleted sites, including the diagonal counts. For a wing site $i$ let $b_i$ denote its incidence row on $U$. Thus
```math
K[U,U]=\sum_{i\in Y\cup Z\cup D} b_i^{\mathsf T}b_i .
```

## Recovering the ordinary rows

For each ordinary $x$ write $i,j$ for its partners on $Y,Z$. Then $K[x,U]=b_i+b_j$. The entries equal to two identify their common part. On entries equal to one, join two sites when the corresponding entry of $K$ is zero. This graph is bipartite with sides the two private parts of the rows, each of size $m\ge k-5\ge9$ because $i,j$ already share $x$.

A private part contains at least $m-4\ge5$ sites of $Q$. Indeed each of $u,v$ can appear with the corresponding wing site at most twice. A site on one side misses at most four sites of the opposite side in the zero-entry graph when counting comparisons for which **at least one endpoint is in** $Q$. For example a point with $i$ and without $j$ can share its other $Y$ contact with at most two points containing $j$. Its two $Z$ contacts each occur at most once with $j$ since they already have $q$ in common with $j$. An overlap in $D$ is excluded in these comparisons.

Two sites of $Q$ on the same side have a common opposite neighbor since $m>8$. There is an edge between the two $Q$ parts since each has size at least five. Every other site also has an opposite neighbor in $Q$. Hence the graph is connected and its bipartition recovers the two rows up to order.

Subtract the outer products of all recovered rows from $K[U,U]$ to obtain $H$. The remaining rows on $Y,Z$ are exactly the partners of the deleted and dangling sites. Call their matrix $B$. The rows of $H$ at $Q$ equal the corresponding rows of $B^{\mathsf T}B$ since the two rows for $D$ are zero there.

## Finishing the two cases

**Mates.** Four rows of $B$ remain. Each has at least $k-8\ge6$ contacts in $Q$. Each intersects the other three rows in at most five sites altogether, counting multiplicity. Indeed the other row in its own wing meets it at most once and each opposite row at most twice. Thus each has a private $Q$ coordinate. The distinct rows of $H$ at $Q$ coordinates with diagonal one are precisely the four rows of $B$. Subtract their outer products. What remains is the Gram matrix for $b_u,b_v$, whose supports are disjoint because the two sites are mates. Its nonzero rows give these two supports, and the edge $uv$ is known. This restores the edge exterior.

**Nonmates.** Now $B$ has four rows per wing. Write $B_Q$ for its restriction to $Q$. We claim
```math
\ker_{\mathbb R} B_Q^{\mathsf T}
\subseteq \langle\mathbf1_{Y\text{ rows}}-\mathbf1_{Z\text{ rows}}\rangle.
```
Every row of $B$ has at least $k-7\ge7$ contacts in $Q$. Of the four possible common neighbors counted with the two removed sites, at least one is already used up by adjacency to a removed partner or by a common dangling partner. Hence at most three row entries are outside $Q$.

Consider a nonzero real relation. Every site in the $Q$ support of a positive row needs a negative row, and conversely. Each pair of rows meets in at most two positions, so each sign occurs on at least four rows. There must be four of each. If $a$ positive rows are in $Y$, a positive $Y$ row can meet the four negatives in at most $4+a$ positions since same-wing intersections have size at most one. A positive $Z$ row can meet them in at most $8-a$. If both kinds occurred these bounds would require both $a\ge3$ and $a\le1$. Hence the signs separate the wings.

For any row of $B$ one of the four opposite-wing rows shares its $X$ partner, so the four opposite intersections have sum at most $1+2+2+2=7$. Equality is necessary, in both directions. Thus every opposite pair meets, and each occupied $Q$ coordinate meets exactly one row of each wing. This forces equal absolute coefficients throughout and proves the claim.

For a dangling site $x$, denote its deleted mate by $d$ and its $Y,Z$ partners by $i,j$. Then
```math
K[x,U]=b_i+b_j+b_d,\qquad K[x,Q]=(b_i+b_j)|_Q .
```
The selector of the two rows $i,j$ is perpendicular to the possible kernel line, so lies in the column span of $B_Q$. Solve
```math
H[Q,Q]\alpha=K[Q,x].
```
A solution exists and any solution has $B_Q\alpha$ equal to that selector, by $\ker(B_Q^{\mathsf T}B_Q)=\ker B_Q$. Thus $\alpha^{\mathsf T}H[Q,U]=b_i+b_j$ recovers the full sum. Subtract it to obtain $b_d$. This works for each dangling site. The two restored sites are nonadjacent. The edge exterior is now known in both cases.

The recovered sites have distinct contact sets, so pointwise fixation of the input fixes them both. The earlier uniqueness theorem on the edge exterior then gives the required unique extension. The rational solves and the remaining operations take polynomial time. On a proposed input one can reject any failure and verify the final adjacency matrix and the deletion pattern.

[Implementation](recover_wing.py) · [Control test](check_wing.py) · [Checks and scope](SOURCES.md)
