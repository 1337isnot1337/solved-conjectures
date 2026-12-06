# Uncrossing the Hall witnesses forces a marked eleven-edge cut

Let $`G`$ be a smallest five-flow counterexample with a maximum cut leaving nine uncut edges. If $`G`$ has no cyclic edge cut of size at most nine, then **it has a cyclic eleven-edge cut**. On one shore this cut meets exactly four of the nine uncut edges and wholly contains at least one of those four. The remaining five lie wholly on the other shore. Every cross edge on the boundary has its $`W`$ end on the first shore. If no two uncut edges have a common cross neighbor, there are **at least six distinct** such eleven-edge cuts.

The [previous matching construction](CAPACITATED-BIPARTITE-FLOW-AND-MARKED-SEPARATORS.md) gave cyclic eleven- or twelve-edge cuts even in the presence of cyclic ten-edge cuts. Here the eleven-edge conclusion holds for the whole family, independently of the existence of cyclic ten-edge cuts. The argument bounds how often submodular equality can hold by counting actual incidences near a single edge.

Use the bipartite cross graph $`H`$ with classes $`U,W`$. The nine uncut edges $`F`$ all lie in $`U`$, and form a matching with eighteen ends $`P`$. Set $`U_0=U\setminus P`$. Then $`|W|-|U_0|=12`$. Every $`W`$ vertex has at most two neighbors in $`P`$. For $`i\in F`$ its two ends have a set $`L_i`$ of four distinct $`W`$ neighbors. The simple contact graph on $`F`$ joins $`i,j`$ when $`L_i\cap L_j\ne\varnothing`$. It is triangle-free by girth. In what follows, assume throughout that no cyclic cut of size at most nine exists. [Nine-edge terminal structure](NINE-UNCUT-EDGES-FORCE-TERMINAL-MATCHINGS.md).

## The terminal rank and the actual cut attaining it

For $`B\subseteq F`$ let $`L(B)=\bigcup_{i\in B}L_i`$. Define the integer function

```math
 r(B)=\min_{Z\subseteq U_0}\left(|N_H(Z)\cup L(B)|-|Z|\right).       \tag{UC1}
```

Each rank takes one ordinary bipartite matching computation. If $`\nu_B`$ is the maximum matching size between $`U_0`$ and $`W\setminus L(B)`$, the Hall deficiency formula gives

```math
 r(B)=|L(B)|-|U_0|+\nu_B.
```

Indeed $`|N_H(Z)\setminus L(B)|`$ is the available neighborhood in the smaller graph. A minimum cut in its matching network recovers a minimizing bulk set. The rank is monotone and submodular. Indeed take minimizing bulk sets $`Z_1,Z_2`$ for label sets $`B_1,B_2`$. The union of their neighbor sets is the one for $`(Z_1\cup Z_2,B_1\cup B_2)`$, and their intersection contains the neighbor set for $`(Z_1\cap Z_2,B_1\cap B_2)`$. Subtract $`|Z_1|+|Z_2|`$ and minimize. Moreover, if the rank submodular inequality is an equality, $`Z_1\cap Z_2`$ must be a minimizing bulk set for $`B_1\cap B_2`$.

For each choice of minimizer $`Z`$ the original shore with $`U`$-part $`A=Z\cup V(B)`$ and $`W`$-part $`N_H(A)`$ has boundary

```math
                 d_G(A\cup N_H(A))=3r(B)-4|B|.                      \tag{UC2}
```

No uncut edge crosses it. All edges of $`H`$ at $`A`$ end on the inside, and there are $`3|A|-2|B|`$ such edges. Subtract this from the total $`W`$ degree $`3|N_H(A)|`$ to obtain UC2. A nonempty forest shore of boundary $`b`$ in a cubic graph has order at most $`b-2`$.

The following bounds also apply when labels in $`B`$ are in contact:

```math
 \begin{array}{c|ccccc}
 |B|&1&2&3&4&6\\ \hline
 r(B)&4&\ge6&\ge8&\ge9&12.
 \end{array}                                                       \tag{UC3}
```

For sizes one through four, a smaller rank would give boundary at most five, seven, nine, or eight, respectively. The first shore contains the $`2|B|`$ marked ends and at least four $`W`$ neighbors. The opposite shore contains at least $`18-2|B|`$ marked ends. In each case both shores are too large to be forests, violating the assumed absence of small cyclic cuts. A single label has rank at most four by the empty bulk set. This is its **unique** minimizer since adding any bulk vertex gives at least seven vertices on its shore, too many for a forest shore of boundary eight.

For $`|B|=6`$, using $`Z=U_0`$ bounds $`r(B)\le |W|-|U_0|=12`$. If the rank were at most eleven, the boundary would be at most nine. The inside contains twelve marked vertices. The outside contains the six remaining marked ends. Its $`U`$ surplus is $`6-(12-r(B))\le5`$, so it must also contain a $`W`$ vertex. A forest outside would therefore have to consist of the six marked ends and one $`W`$ vertex. All three neighbors of that vertex lie outside, which would give it three marked neighbors. Thus both shores would be cyclic, proving the last column of UC3.

## A local capacity bound from uncrossing

Write $`d_i`$ for the contact degree of label $`i`$. Then

```math
 2\,\#\{j\ne i:L_j\cap L_i=\varnothing,\ r(\{i,j\})=6\}
                   \le 8-d_i.                                      \tag{UC4}
```

For each partner $`j`$ counted here choose a minimizing bulk set $`Z_j`$ for $`\{i,j\}`$. For distinct partners $`j,k`$ the two pair ranks sum to twelve. Their intersection label has rank four and their union has rank at least eight by UC3. Submodularity is therefore an equality. By UC1, $`Z_j\cap Z_k`$ minimizes the singleton $`\{i\}`$, so it is empty.

For the same $`Z_j`$, the expression in UC1 for $`\{j\}`$ is at least four, whereas adding $`i`$ gives exactly six. Hence at least two of the four neighbors in $`L_i`$ already lie in $`N_H(Z_j)\cup L_j`$. The two labels are not in contact, so these are neighbors of $`Z_j`$. This requires at least two distinct physical incidences from $`L_i`$ to $`Z_j`$. The bulk sets for different partners are disjoint. At each member of $`L_i`$ one of the three incidences already belongs to an end of $`i`$. Among the eight other incidences at least $`d_i`$ lead to marked ends belonging to the distinct contact neighbors of $`i`$. This proves UC4.

## Why twelve-edge witnesses cannot cover the whole family

For an independent triple $`S`$ of contact labels with $`r(S)\ge9`$, the [two matching tests CB2–CB4](CAPACITATED-BIPARTITE-FLOW-AND-MARKED-SEPARATORS.md#first-matching-choosing-the-three-larger-endpoints) supply the claimed marked eleven-cut. Indeed failure of the first test, in the absence of cyclic cuts of size at most nine, requires a shore containing exactly the six ends of $`S`$ among the marked vertices, with $`|N_H(A)|-|A|=2`$. Its bulk set would give $`r(S)\le6+2=8`$. Thus the first test succeeds, and failure of the second test gives the eleven-cut since a successful second test would produce a five-flow.

For an independent quadruple $`Q`$ with $`r(Q)=9`$, UC2 itself gives a marked eleven-cut with all four uncut edges wholly inside and five wholly outside. Both shores are cyclic: the first contains eight marked ends and at least four $`W`$ neighbors, and the second contains ten marked ends. Both orders exceed nine.

Suppose no claimed eleven-cut exists. Then every independent triple has rank eight, and every independent quadruple has rank at least ten. Take any pair $`\{i,j\}`$ belonging to an independent quadruple $`\{i,j,k,l\}`$. Submodularity with its two triples gives

```math
 r(\{i,j\})+r(\{i,j,k,l\})\le r(\{i,j,k\})+r(\{i,j,l\})=16.
```

Thus $`r(\{i,j\})=6`$ by UC3. In particular UC4 would allow at most half of the $`8-d_i`$ nonneighbors of any $`i`$ to occur with it in an independent quadruple.

This is impossible. A triangle-free graph on six vertices has an independent triple: if some vertex has three neighbors, take them, and otherwise a vertex has three nonneighbors of which two are nonadjacent. A triangle-free graph on nine vertices therefore has an independent quadruple. Otherwise every vertex would have degree at most three, and also at least three since six nonneighbors would give an independent triple disjoint and nonadjacent to it. Nine vertices cannot all have odd degree three.

Fix a vertex $`i`$ of such a quadruple and look at the triangle-free graph on its $`m=8-d_i`$ nonneighbors. It contains an independent triple $`T`$. Any vertex which lies in no independent triple must touch at least two vertices of $`T`$. Any two such vertices therefore share a neighbor in $`T`$ and cannot be adjacent. There are at most two of them, since three would themselves form an independent triple. At least $`\max(3,m-2)>m/2`$ nonneighbors of $`i`$ thus occur together with $`i`$ in independent quadruples. This contradicts UC4 and forces the marked eleven-cut.

## Six distinct eleven-edge cuts when the contact graph is empty

In this case UC4 gives at most eighteen pairs of rank six, so at least eighteen of the thirty-six pairs have rank at least seven. For such a pair of rank $`a\ge7`$, at most three third labels can give a rank-eight triple. Otherwise take four distinct ones. Monotonicity requires $`a\le8`$ in this situation. Adding those four to the pair increases rank by at most $`8-a`$ each by submodularity, giving rank at most $`a+4(8-a)\le11`$ for six labels. This contradicts UC3. Every such pair therefore belongs to at least four triples with rank at least nine. There are at least $`18\cdot4/3=24`$ distinct rank-at-least-nine triples.

Every one of these triples produces the eleven-cut from the second matching test. Each unordered cut determines its inside since all cross-boundary edges of $`H`$ have their $`W`$ endpoints inside and at most three uncut edges cross. Its inside meets four defect labels, hence it can serve at most four triples. Thus at least six distinct cyclic eleven-edge cuts are necessary, in addition to the earlier bound requiring twenty-one cuts of sizes eleven or twelve together. A reduction of these odd-cut shores to smaller bridgeless five-flow instances remains open.

## Closing both shores gives incompatible supports of at least 45 types each

Keep the absence of cyclic cuts of size at most nine. The following consequence of minimum order applies to **each** cyclic eleven-cut above. Giving every boundary edge its outward sign on a shore, write its support for the nonzero eleven-tuples of $`\mathbb F_5`$ currents extending to nowhere-zero flows on the shore. Identify tuples under multiplication by a common nonzero scalar. Each shore supports at least **45 projective types**, and at least **49** if its ordinary interior has no bridge. These are two disjoint sets of types on the same eleven labels: opposite outward traces would glue to a five-flow of $`G`$, and global negation is already projective scaling.

The cut is a bond. Indeed a disconnected shore would have a cyclic component using at most eight boundary edges, since another component has boundary at least three. The original opposite shore contains a cycle. Both shores are therefore connected. In a connected cubic shore of boundary eleven, its order is $`9+2g`$ where $`g`$ is its cycle rank, by summing degrees. Each shore has order at least eleven.

Any bridge in a shore separates a cyclic component from a single leaf owning two original boundary ends. To prove this, removing the bridge leaves two connected components with $`k`$ and $`11-k`$ old ports. If both were cyclic, one would have original boundary at most $`1+5`$. Otherwise let the acyclic component have $`k`$ ports. Its cyclic partner has original boundary $`1+11-k`$, which must be at least ten because the opposite original shore contains a cycle. Thus $`k\le2`$, and the cubic tree formula $`1+k=|V|+2`$ forces $`k=2`$ and a single vertex. There can be at most one such leaf: deleting two leaves from the connected shore would leave its cycle in a shore of original boundary nine, while the original opposite cycle survives. Distinct leaves cannot be adjacent in this cyclic connected shore.

Partition eight ports into four unordered pairs, join each pair as an ordinary edge, and join the remaining three ports to a single new cubic vertex. When a leaf is present, exclude direct pairing of the two ports it owns. Every other closure is a connected bridgeless cubic graph, with parallel edges allowed. Every old nonbridge remains on a cycle. For the possible pendant bridge the component of the cap incident to a leaf port also contains a port elsewhere, restoring a cycle through the bridge. Each new direct edge has two distinct old owners connected within the shore. Each new spoke at the trivalent cap vertex has an alternative route through another spoke and the connected old shore. This adds one vertex in place of the opposite shore of order at least eleven, so original minimality gives a nowhere-zero five-flow on every allowed closure. Thus **for every allowed choice** of four pairs and a triple, at least one tuple accepted by that choice belongs to the shore support.

There are $`11!/(2^4 4!3!)=17{,}325`$ partitions. Direct pairing of the two ports at a leaf excludes $`9!/(2^3 3!3!)=1{,}260`$. Each trace can account for at most 360 partitions. Indeed the paired entries must be opposites, so the three remaining entries are nonzero and sum to zero. Such a triple has the unique multiset form $`(a,a,-2a)`$: three distinct nonzero residues would sum to the negative of the fourth, and three equal entries cannot sum to zero. The imbalance between the counts of $`a`$ and $`-a`$ in the full tuple is two, and that between the counts of $`-2a`$ and $`2a`$ is one. Thus the full tuple determines $`a`$ uniquely whenever it is accepted at all. If $`k`$ opposite pairs have magnitude $`\{a,-a\}`$, its number of accepted partitions is

```math
 \binom{k+2}{2}(5-k)\,k!(4-k)!,\qquad 0\le k\le4.
```

Choose the three unpaired positions, then choose bijections among the remaining opposite values in each magnitude. The five counts are $`120,72,72,120,360`$. Projective scaling preserves the accepted partitions. The covering count gives at least $`\lceil17{,}325/360\rceil=49`$ types without a leaf and at least $`\lceil16{,}065/360\rceil=45`$ with one. In particular these two disjoint supports contain at least ninety projective types in total. The pair-and-triple tests guarantee separate extensions on each shore. Showing that the two original shore supports overlap would be needed to obtain a five-flow.
