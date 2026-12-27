# Stability and eventual extremal formulas for tree expansions

OpenAI Codex and Cinna Davis

## 1. Statements

Let $`T`$ be a fixed tree on $`k`$ vertices. Write $`\tau`$ for its vertex cover number, $`\tau_{\rm ind}`$ for its minimum independent cover size and
```math
 \sigma=\min_{I\text{ independent in }T} (|I|+|E(T-I)|).
```
The triple expansion $`T^3`$ adds one private vertex to each edge, all new vertices distinct. The graph $`T^\triangle`$ is the union of the triangles on those triples. Thus a graph avoids $`T^\triangle`$ precisely when its triangle hypergraph avoids $`T^3`$. All copies are ordinary subgraphs, with extra edges allowed.

[Liu, Song and Yuan, Section 6](https://arxiv.org/pdf/2310.01736v2#page=30) ask to extend their results to trees with $`\tau=\sigma`$ and a critical edge, one whose deletion decreases $`\sigma`$. In particular they ask for the extensions of their [triple stability theorem](https://arxiv.org/pdf/2310.01736v2#page=4) and [triangle stability theorem](https://arxiv.org/pdf/2310.01736v2#page=6). Both stability conclusions hold in the positive-density range, even without the critical edge hypothesis.

**Stability theorem.** Suppose $`\tau=\sigma=t+1`$ and $`t\ge1`$. In each of the following statements there is a set $`W`$ of $`t`$ vertices.

1. If $`H`$ is a $`T^3`$-free triple system on $`n`$ vertices with at least $`tn^2/2-o(n^2)`$ triples, then all but $`o(n^2)`$ triples meet $`W`$ and every member of $`W`$ has degree $`n^2/2-o(n^2)`$.
2. If $`G`$ is a $`T^\triangle`$-free graph on $`n`$ vertices with at least $`tn^2/4-o(n^2)`$ triangles, then every member of $`W`$ has degree $`n-o(n)`$. The graph $`G-W`$ has $`n^2/4+o(n^2)`$ edges and $`o(n^2)`$ triangles and becomes bipartite upon deleting $`o(n^2)`$ edges.

Here and below these assertions apply to every sequence with $`n\to\infty`$. This implies the usual formulation with a fixed tolerance in the conclusion, by taking a sequence of counterexamples with tolerance tending to zero in the hypothesis. At $`t=0`$ the graph statement with this hypothesis would fail even for empty graphs.

**Extremal theorem.** If in addition $`T`$ has a critical edge, then for all sufficiently large $`n`$ there are constants depending only on $`T`$ such that
```math
 \begin{aligned}
 \mathop{\mathrm{ex}}(n,T^3)&=\tfrac{t}{2}n^2+\alpha n+\beta,
 \\ \mathop{\mathrm{ex}}(n,K_3,T^\triangle)&=\tfrac{t}{4}n^2+\gamma n+\eta_{n\bmod 2}.
 \end{aligned}
```
The second maximum counts triangles. We give a finite template description, without an effective bound on its size. In particular the two errors from the usual cover constructions are $`O_T(n)`$. Both can have linear order, even for the same tree.

The cover constructions here are all triples meeting a fixed $`t`$-set, and the join of a clique of size $`t`$ with a balanced complete bipartite graph on the rest. All triangles of the join meet the clique. Every vertex cover of the expanded triples yields a cover of $`T`$ of at most the same size by replacing private vertices by endpoints. Thus the constructions are admissible. When $`\sigma=\tau_{\rm ind}`$ the asserted exact formulas for trees with a critical edge already follow from [Theorems 1.2](https://arxiv.org/pdf/2310.01736v2#page=3) and [1.5](https://arxiv.org/pdf/2310.01736v2#page=5) of Liu, Song and Yuan, including equality by these lower bounds. The new extremal argument concerns $`\sigma\lt\tau_{\rm ind}`$.

## 2. The tree and a counting lemma

Choose a minimizing $`I`$ in the definition of $`\sigma`$ of largest possible size $`i`$. Put $`J=V(T)\setminus I`$, $`R=T[J]`$ and $`r=e(R)`$, so $`t=i+r-1`$. The graph $`R`$ is a matching together with isolated vertices. Otherwise $`I`$ could be enlarged to a cover using fewer than $`r`$ additional vertices. Every $`x\in J`$ has $`d(x)=|N_T(x)\cap I|\ge1`$, since adjoining a vertex with no such neighbor would improve the minimum or its tie-break. Counting the edges of the tree gives
```math
 \sum_{x\in J}(d(x)-1)=i-r-1.
```
In particular $`i\ge r+1`$ and $`i\ge2`$. For each $`xz\in E(R)`$, the two sets of neighbors in $`I`$ are disjoint, so $`d(x)+d(z)\le i`$. We have $`r\ge1`$ precisely when $`\sigma\lt\tau_{\rm ind}`$. In that case every edge of $`R`$ is critical, as witnessed by the same $`I`$ after deletion.

There is a vertex $`v\in I`$ having just one nonleaf neighbor $`u`$. Indeed, contract each edge of $`R`$, obtaining a bipartite tree on $`I`$ and the contracted components. No member of $`I`$ was incident to both endpoints of an edge of $`R`$. Delete all leaves on the component side, which were ordinary leaves of $`T`$. The remaining tree connects all $`i\ge2`$ members of $`I`$ and all its leaves lie in $`I`$.

Make a forest $`F`$ on $`J`$ and new vertices by attaching $`d(x)`$ distinct new leaves at each $`x`$ of $`R`$. Its components are stars with at most $`i`$ leaves and double stars with at most $`i`$ leaves in total besides their two centers.

**Repeated forest lemma.** Let $`D_0`$ be a graph of bounded maximum degree on $`m`$ vertices and let $`B_y\subseteq D_0`$ be graphs indexed by $`N`$ distinct vertices $`y`$ of a $`T^3`$-free triple system. Every edge $`xz`$ of $`B_y`$ must satisfy $`\{x,z,y\}\in H`$. Write $`s_y`$ for the number of nonisolated vertices of $`B_y`$. As $`m,N\to\infty`$,
```math
 \sum_y \max(0,e(B_y)-i s_y/2)=o(mN).
```

To see this, any graph with average degree greater than $`i`$ contains each specified component of $`F`$. Repeatedly delete vertices of degree at most $`i/2`$, preserving the strict average bound. The nonempty remainder has some vertex of degree at least $`i+1`$. For a double star take it and any neighbor as centers. Attach the smaller group of at most $`\lfloor i/2\rfloor`$ leaves to the neighbor first, and the remaining leaves to the high-degree center. A star requires only the high-degree vertex.

If the sum were at least $`\delta mN`$ for fixed $`\delta>0`$, a positive fraction of the indices would have excess at least $`\delta m/2`$, by bounded degree. In each such graph one can find linearly many vertex-disjoint copies of the first component. Deleting any bounded number of vertices costs boundedly many edges, and this argument continues until the initial linear excess has been spent. There are only $`O(m)`$ possible copies in $`D_0`$, since the component is connected and the degree bound is fixed. Thus a single copy occurs for a positive fraction of the indices. Repeat with the remaining components, keeping the surviving indices and avoiding vertices already chosen. We obtain one fixed $`F`$ in at least $`i+r`$ of the graphs. Their indices lie outside the copy because it has no isolated vertices. Use $`i`$ indices as $`I`$, the other $`r`$ as the private vertices of $`R`$, and the attached leaves as private vertices for the edges from $`J`$ to $`I`$. This is $`T^3`$, a contradiction.

## 3. Near equality in a shadow bound

Let $`H`$ be any $`T^3`$-free triple system on $`n`$ vertices and $`\partial H`$ its graph of pairs occurring in triples. We claim
```math
 |H|\le t|\partial H|+o(n^2).
```
If $`|H|\ge t|\partial H|-o(n^2)`$, all but $`o(n^2)`$ shadow edges can be labeled by $`t`$-sets as follows. Each edge forms a triple with every member of its label. The sets of vertices incident to edges of different labels are disjoint.

**Decomposition.** Fix $`M=10k`$. Call pairs in at least $`M`$ triples heavy, and let $`D`$ be their graph. It contains no $`T`$, as one could choose fresh private vertices greedily. Every nonempty subgraph has a vertex of degree at most $`k-2`$ by greedy tree embedding, so both its edge count and its triangle count are $`O_k(n)`$, by counting at the first vertex removed. This bounds triples with three heavy pairs. Triples with no heavy pair also number $`O_k(n)`$. Otherwise deleting vertices in at most $`2kM`$ remaining such triples leaves a nonempty system of larger minimum degree. Grow $`T^3`$ one edge at a time from a root, choosing at its parent a triple avoiding all other used vertices. Fewer than $`2k`$ used vertices each rule out fewer than $`M`$ choices.

Fix a large constant $`K`$. Let $`U`$ consist of vertices of $`D`$-degree at most $`K`$ and let $`X`$ consist of vertices of $`D`$-degree at least $`n/\log n`$. Then $`|V\setminus U|=O_k(n/K)`$, $`|X|=O_k(\log n)`$, and $`U,X`$ are disjoint for large $`n`$. Triples having a light pair incident with a vertex outside $`U`$ cost $`O_k(n^2/K)`$ by the light codegree bound. Triples with two heavy pairs meeting outside $`X`$ cost $`O_k(n^2/\log n)`$ by summing squares of the corresponding degrees in $`D`$.

For a light shadow pair $`xy`$ in $`U`$ let
```math
 A(xy)=\{w\in X:\{x,y,w\}\in H,\ xw,yw\in D\},\qquad a(xy)=|A(xy)|.
```
The remaining triples with two heavy pairs are counted by $`\sum a(xy)`$. The remaining triples with one heavy pair are counted once each by $`\sum_{y\in U}e(B_y)`$, where $`B_y`$ on $`U`$ has as edges the heavy pairs $`xz`$ with $`\{x,z,y\}\in H`$ and $`xy,zy`$ both light. Thus $`B_y\subseteq D[U]`$, with $`p_{xy}=\deg_{B_y}(x)\lt M`$. Orient $`xy`$ from $`x`$ toward $`y`$ if $`p_{xy}>0`$, initially allowing both directions.

**Three restrictions.** Except for $`o_K(n^2)`$ pairs, with $`k,K`$ fixed, we have

1. $`a(xy)\le t`$,
2. at most one direction on $`xy`$,
3. if $`a(xy)\ge r`$ and $`p_{xy}>0`$, then $`p_{xy}\le t-a(xy)`$.

We explain the common selection argument. A positive density of exceptions, along a subsequence, allows a fixed pattern on a complete bipartite graph of any prescribed constant side size. Regard ordered pairs as edges between two copies of $`U`$. When needed choose by pigeonhole the same value of $`a`$ and the same set $`A`$, or just the same $`t+1`$ members. This costs only a fixed power of $`\log n`$. For density $`\rho`$ at least an inverse power of $`\log n`$, sampling $`L`$ left vertices independently with replacement gives expected common neighborhood size at least $`|U|\rho^L`$ by convexity. Repetitions contribute $`O_L(1)`$. This yields two disjoint sides of size $`L`$, since there are no loops. Taking $`L`$ sufficiently large, we can keep $`4k`$ vertices on each side at pairwise distance greater than two in $`D[U]`$, as balls of radius two have size at most $`1+K^2`$.

For a failure of 1, place $`I`$ on $`i`$ of the common label vertices. Place $`J`$ in the two sides with each matching edge going across. Use the other $`r`$ label vertices as its private vertices. Every remaining edge is completed by a fresh vertex on the opposite side from its endpoint in $`J`$.

For a failure of 2, place the tree across the two sides by its bipartition and root it anywhere. For a child $`x`$ of $`y`$ use a neighbor of $`x`$ in $`B_y`$ as private vertex. These are disjoint from all placed vertices and from one another by the distance condition.

For a failure of 3 after 1, let $`a`$ be the common label size and put $`p_0=i+r-a\ge1`$. On every pair from the left side to the right we have $`p_{xy}\ge p_0`$. Place $`I`$ on the right, one endpoint of every matching edge on a distinct one of $`r`$ label vertices and all remaining vertices of $`J`$ on the left. At a left vertex $`x`$ representing $`z\in J`$, complete up to $`p_0`$ of its $`d(z)`$ edges to the right using distinct neighbors of $`x`$ in the respective $`B_y`$. The lists have size at least $`p_0`$, and distance separates the choices at different left vertices. The remaining demand is at most
```math
 \sum_{z\in J}\max(0,d(z)-p_0)
 \le \max(0,i-r-p_0)\le a-r.
```
Indeed, if any term is positive, the sum of the $`d(z)-1`$ is $`i-r-1`$ and we save at least $`p_0-1`$ from it. Use the unused label vertices for this demand. Finally every edge at a placed label vertex has a heavy pair and can be completed greedily, avoiding all used vertices. Each of the three failures therefore forces $`T^3`$.

Erase the exceptional pairs, their label contributions and every edge of a $`B_y`$ using such a pair as one of its two light pairs. This costs $`o_K(n^2)`$ triples and preserves the restrictions, since the remaining $`p_{xy}`$ can only decrease.

**Counting.** Give each remaining pair allowance $`t-a(xy)`$. For each $`y`$ partition its positive-degree vertices in $`B_y`$ into $`P_y`$ with $`a(xy)\ge r`$ and $`L_y`$ with $`a(xy)\lt r`$. An oriented pair is charged in just this one graph, by restriction 2. On $`P_y`$ its allowance covers the full degree by restriction 3. On $`L_y`$ the allowance is at least $`i`$. Hence the allowance on the oriented pairs into $`y`$ minus $`e(B_y)`$ is at least
```math
 e(B_y[P_y])+i|L_y|-e(B_y[L_y]).
```
The repeated forest lemma in $`D[U]`$ bounds the sum of the last edge counts by $`(i/2)\sum_y |L_y|+o_K(n^2)`$. Also $`|P_y|\le 2e(B_y[P_y])+M|L_y|`$. Thus the remaining allowance in total covers a fixed positive multiple of the number of oriented pairs, up to $`o_K(n^2)`$. Every unoriented pair with $`a(xy)\lt t`$ saves at least one more.

Consequently, writing $`b_K`$ for the number of retained pairs with $`a(xy)\ne t`$, we have for some $`c_k>0`$
```math
 |H|\le t|\partial H|-c_k b_K+O_k(n^2/K)+o_K(n^2).
```
First let $`n`$ tend to infinity and then $`K`$ to infinity. This proves the bound. Under near equality, all but $`o(n^2)`$ shadow pairs have $`a=t`$ with both ends outside $`X`$. Indeed the definition of $`A`$ on light pairs outside $`X`$ does not depend on $`K`$, and the omitted shadow pairs cost $`O_k(n^2/K)+o_K(n^2)`$, including the heavy pairs.

**Disjoint supports.** Group these last pairs by $`A`$. In each graph delete vertices of degree less than $`5k`$ until the nonisolated part has minimum degree at least $`5k`$. This loses $`O_k(n(\log n)^t)=o(n^2)`$ edges altogether. Suppose two distinct labels $`A_1,A_2`$ have a vertex $`x`$ in both remaining supports. Use $`v,u`$ from Section 2. Put $`u`$ at $`x`$ and $`v`$ at a member of $`A_2\setminus A_1`$. Use an edge at $`x`$ of the second graph for the private vertex of $`uv`$, and disjoint fresh edges of that graph for the other neighbors of $`v`$ together with their private vertices.

Place $`I\setminus\{v\}`$ and the $`r`$ private vertices of the matching bijectively on $`A_1`$. Realize the matching by fresh disjoint edges of the first graph, starting at $`x`$ if $`u`$ lies on a matching edge. Put the remaining unplaced vertices of $`J`$ in the first support. Complete all outstanding edges by fresh neighbors in that graph. This works because both supports avoid $`X`$, at most $`2k-1`$ vertices are needed, and the minimum degree allows all choices. This contradiction proves the disjointness claim.

## 4. Stability

For the first assertion we have near equality in Section 3 and $`|\partial H|\ge n^2/2-o(n^2)`$. If the label supports have sizes $`m_j`$, at most $`\sum_j m_j^2/2`$ pairs are labeled. Since $`\sum m_j\le n`$, the largest size is $`n-o(n)`$. For the corresponding label $`W`$, all but $`o(n^2)`$ pairs form triples with every member of $`W`$. The shadow bound gives $`|H|\le tn^2/2+o(n^2)`$, proving assertion 1.

For assertion 2 take $`H`$ to consist of the triangles of $`G`$. It follows that $`e(G)\ge |\partial H|\ge n^2/4-o(n^2)`$ and $`G`$ has $`O(n^2)`$ triangles. Here is a direct stability argument. Delete edges in at least $`\sqrt n`$ triangles of the original graph, losing $`O(n^{3/2})`$ edges. In the remaining graph of size $`e`$, the mean degree sum over edges is $`\sum d^2/e\ge4e/n`$, and every edge has degree sum at most $`n+\sqrt n`$. Thus $`e=n^2/4+o(n^2)`$. Take an edge with degree sum at least the mean. Its two neighborhoods intersect in at most $`\sqrt n`$ vertices and each contains at most $`n\sqrt n`$ edges, by summing codegrees with its center. Assign their intersection and the $`o(n)`$ uncovered vertices arbitrarily. We obtain a partition of $`G`$ into parts of sizes $`n/2+o(n)`$, with $`o(n^2)`$ edges within parts and $`o(n^2)`$ missing pairs across.

Again we have near equality in Section 3. At least $`n^2/4-o(n^2)`$ cross pairs are labeled, at most $`\sum_j m_j^2/4`$ by disjointness. One label $`W`$ therefore accounts for all but $`o(n^2)`$ cross pairs. Each of its members has degree $`n-o(n)`$, since every nonneighbor outside $`W`$ rules out $`n/2-o(n)`$ such pairs. The triangles given by that label account for all but $`o(n^2)`$ triangles by the shadow bound, and removing $`W`$ changes the edge count by only $`O(n)`$. This proves assertion 2.

## 5. Bounding the exceptional set

Assume from now on that $`r\ge1`$. We treat both problems simultaneously, writing $`H`$ for the triple system or the triangles of the graph and putting $`c=1`$ or $`1/2`$, respectively. Take a maximizer, so $`|H|\ge tc n^2/2-O_k(n)`$ by the cover examples. Use the label $`W`$ of Section 4. On the vertices outside $`W`$, let $`L`$ be the graph of pairs forming triples with every member of $`W`$. This is missing only $`o(n^2)`$ of all pairs, or of the cross pairs in the graph case.

Call a vertex outside $`W`$ good if its pairs with all members of $`W`$ are heavy. Fix $`\varepsilon=1/100`$. Put
```math
 Y=\{y\notin W:\deg_L(y)\ge(c-\varepsilon)n\},\qquad
 B=V\setminus(W\cup Y),\qquad b=|B|.
```
We have $`b=o(n)`$, and every member of $`Y`$ is good. Put $`g=\min d(z)`$ over endpoints of edges of $`R`$, so $`1\le g\le i/2`$.

**A triple off the cover.** If $`\{x,z,y\}\in H`$ avoids $`W`$ and $`y`$ is good, then each of $`x,z`$ has heavy pairs with at most $`g-1`$ members of $`W`$. In fact, if $`x`$ has $`g`$ such neighbors, take an edge of $`R`$ with one endpoint of demand $`g`$. Put that endpoint at $`x`$, its mate at $`y`$, and its private vertex at $`z`$. Put $`I`$ and the remaining $`r-1`$ private vertices of $`R`$ on $`W`$, assigning the $`g`$ neighbors of the first endpoint to its heavy neighbors. Realize the remaining matching edges on fresh edges of $`L[Y]`$, and use other fresh vertices of $`Y`$ for the rest of $`J`$. All edges to $`I`$ now have heavy pairs and can be completed greedily. The same proof applies to $`z`$. In particular no triple avoiding $`W`$ contains two good vertices.

Let $`B_*`$ be the members of $`B`$ with at most $`g-1`$ heavy neighbors in $`W`$, and $`s=|B_*|`$. On $`B_*`$ form the graph $`P`$ of pairs with at least $`M`$ completions in $`Y`$. It has maximum degree less than $`k`$. For if $`x`$ had $`k`$ neighbors, put the vertex $`v`$ from Section 2 at $`x`$. Realize all its incident edges with distinct neighbors in $`P`$ as private vertices and distinct completions in $`Y`$ as the neighbors of $`v`$. Only $`u`$ among these latter vertices can have further incident edges in the tree. Put $`I\setminus\{v\}`$ and the $`r`$ private vertices of $`R`$ on $`W`$. Realize the matching in $`L[Y]`$, starting at the chosen image of $`u`$ if required, which is possible since $`\delta(L[Y])\ge(c-\varepsilon)n-b`$. The other vertices of $`J`$ can be placed freely in unused $`Y`$, and the outstanding edges to $`I`$ have heavy pairs. This would give $`T^3`$.

For $`y\in Y`$ let $`P_y`$ be the edges of $`P`$ making a triple with $`y`$. Each vertex of $`B_*`$ occurs in the supports of at most $`(c+o(1))n`$ of these graphs. For triples this is automatic. In the graph problem, for every $`x\in B`$ its neighbors in $`Y`$ are independent in $`G`$, since there is no triangle off $`W`$ with two good vertices. Any independent set there has at most $`n/2+o(n)`$ members by Section 4, since the product of its sizes on the two sides is $`o(n^2)`$. Thus the repeated forest lemma applied inside $`P`$ gives
```math
 \sum_{y\in Y} e(P_y)\le (i/2)c s n+o(sn)+O(n).
```
Here one may argue along subsequences with $`s\to\infty`$ or with $`s`$ bounded, using the degree bound in the latter case. In the bounded case the constant multiplying $`n`$ may depend on the chosen bound for $`s`$.

All pairs outside $`P`$ in $`B_*`$ contribute only $`O_k(b^2)`$ further triples with a point in $`Y`$. The triples contained in $`B`$ also number $`O_k(b^2)`$. Indeed, repeatedly erase a pair of positive codegree less than $`M`$ together with its triples inside $`B`$. A nonempty remainder would have every shadow pair of codegree at least $`M`$, permitting a greedy expansion from a root. This accounts for all triples avoiding $`W`$.

**Cost of exceptional vertices.** The triples with one point in $`W`$ and two in $`Y`$ number at most $`tc|Y|^2/2`$. In the graph case $`G[Y]`$ is triangle-free, so this uses Mantel's bound, which also follows from the degree-sum argument of Section 4 with zero codegrees. For each $`x\in B`$, let $`N_w(x)`$ be the set of $`y\in Y`$ with $`\{x,w,y\}\in H`$, for $`w\in W`$. Their union has size at most $`(c+o(1))n`$, again using independence in the graph problem. Their intersection has size less than $`(c-\varepsilon)n`$ by the definition of $`B`$. Thus
```math
 \sum_{w\in W}|N_w(x)|\le
 \begin{cases}
 (t c-\varepsilon+o(1))n & x\in B\setminus B_*,
 \\ (g-1)c n+o(n) & x\in B_*.
 \end{cases}
```
For the first line sum at most $`t-1`$ times the union size plus the intersection size. For the second, all but at most $`g-1`$ sets have size below $`M`$. All other triples meeting $`W`$ number $`O_k(n+b^2)`$.

Combining the counts and using $`|Y|=n-t-b`$ yields
```math
 |H|\le tc n^2/2-\varepsilon(b-s)n
           -c(t-g+1-i/2)sn+o(bn)+O_k(n+b^2).
```
The second loss coefficient is at least $`cr`$, since $`t=i+r-1`$ and $`g\le i/2`$. Were $`b`$ unbounded, pass to a subsequence with $`b\to\infty`$, taking a further subsequence with $`s`$ bounded or tending to infinity. The two losses would contradict the lower bound since $`b=o(n)`$. This proves $`b=O_T(1)`$ for every maximizer and the asserted linear error.

## 6. From bounded exceptions to exact formulas

Write $`C=W\cup B`$ for the bounded core and $`h=2k-1`$ for the order of the forbidden expansion. There are only boundedly many core structures and profiles below, with bounds depending on the fixed tree.

**Triple systems.** No triple lies wholly in $`Y`$, and the only possible triples on two vertices of $`Y`$ have the third in $`W`$. For $`y\in Y`$ its profile consists of the pairs in $`C`$ that form a triple with $`y`$. Let $`D'`$ be the graph on $`Y`$ of pairs missing at least one extension in $`W`$. Let $`\ell`$ be the total number of missing extensions, so $`e(D')\le\ell`$. By the lower bound and bounded core, $`\ell=O_T(n)`$.

Call a profile usable if some $`h`$ vertices of that profile are independent in $`D'`$. Some profile is usable, since a class of linear size with no such set would have quadratically many edges. More precisely, in any unusable class of size $`q\ge h`$ every $`h`$-subset contains an edge, so there are at least $`q(q-1)/(h(h-1))`$ edges by double counting.

Let $`f`$ be the largest size of a usable profile. Keep the core and replace all of $`Y`$ by copies of this profile with all extensions in $`W`$ on every pair. This remains admissible, since any forbidden copy uses at most $`h`$ vertices outside the core and can be transferred to the witnessing independent set. Consequently
```math
 \ell\le\sum_{y\in Y}(|\mathrm{profile}(y)|-f).
```
If $`Q`$ vertices have unusable profiles, the right side is $`O_T(Q)`$. But $`\ell`$ is at least a positive constant times $`Q^2`$ minus $`O_T(Q)`$ by the class bound and the bounded number of profiles. Thus $`Q,\ell`$ and the number of vertices having smaller profiles than $`f`$ are all bounded.

Move these exceptional vertices and all ends of missing pairs into the core. Now all remaining vertices have equal profile sizes even relative to the enlarged core, since each moved vertex contributes exactly the same $`t`$ new pairs to each profile. Replace the remainder by copies of a most frequent remaining profile. There are at least $`h`$ witnesses, and the replacement keeps the triple count and admissibility. We have obtained a maximizer with a bounded core of size $`a`$, a common profile of size $`f'`$ and all extensions in $`W`$ on outside pairs. It has size
```math
 e_0+f'(n-a)+t\binom{n-a}2,
```
where $`e_0`$ counts triples on the enlarged core. Each such template is admissible for arbitrarily many copies if it is admissible with $`h`$ copies. The maximum of the resulting finite collection of polynomials agrees eventually with a single polynomial.

**Graphs.** Every vertex of $`Y`$ is adjacent to all of $`W`$ and has degree at least $`(1/2-\varepsilon)n-b`$ inside the triangle-free graph $`G[Y]`$. This graph is bipartite. Indeed, a shortest odd cycle would be chordless of length $`j\ge5`$, and any outside vertex has at most two neighbors on it. With three or more neighbors, the cyclic gaps are at least two, and an odd gap of length at most $`j-4`$ gives a shorter odd cycle through that vertex. Hence the degree sum on the cycle is at most $`2|Y|`$, impossible.

Let the two parts be $`A_1,A_2`$, of sizes $`a_1,a_2`$. For $`y`$ in either part its profile is its set of neighbors in $`C`$ and its weight $`f(y)`$ is the number of edges induced by that profile. Every edge across the parts gives exactly $`t`$ triangles meeting $`C`$, since common neighbors there are precisely $`W`$. If $`\ell`$ cross pairs are missing, the triangle count is
```math
 e_0+\sum_{y\in Y}f(y)+t(a_1a_2-\ell),
```
where $`e_0`$ counts triangles in $`C`$. The lower bound gives $`a_j=n/2+o(n)`$ and $`\ell=O_T(n)`$.

A pair of profiles, one per part, is usable if its two classes contain a complete bipartite graph with $`h`$ vertices on each side. For classes of sizes $`p,q\ge h`$ without such a graph at least $`pq/h^2`$ pairs are missing, by counting all choices of $`h`$ vertices on each side. Hence some pair is usable, and only $`O_T(\ell+n)`$ cross pairs of vertices have unusable profile pairs, including pairs from classes of size less than $`h`$.

For a usable pair we can replace both parts by copies of the two profiles with every cross edge present. This is admissible by transfer to the witnessing complete bipartite graph and each cross edge again has just $`W`$ as common neighbors in $`C`$. Let $`D^*`$ be the maximum of $`a_1 f(x)+a_2 f(y)`$ over usable pairs. By extremality and then averaging,
```math
 t\ell\le\sum_{y\in Y}f(y)-D^*
 =\frac{\sum_{x\in A_1,\ y\in A_2}(a_1 f(x)+a_2 f(y)-D^*)}{a_1a_2}
 \le O_T(1).
```
Indeed only unusable pairs can give positive summands, each $`O_T(n)`$, and we already know $`\ell=O_T(n)`$. Thus the number of missing pairs is bounded.

Move all their endpoints into the core. Across the remaining parts every edge is present and has precisely $`W`$ as common neighbors in the enlarged core. In each part some profile of maximum weight occurs at least $`h`$ times after moving any classes of size below $`h`$ into the core. To see this, move those small classes once in each part simultaneously. The added neighbors of a remaining vertex are exactly the moved vertices on the opposite side. Thus profiles within a part do not split. Replace each remaining part by copies of a maximum-weight remaining profile there, with all cross edges. This is admissible as before and cannot decrease the count, hence gives a maximizer.

For this template with enlarged core size $`a`$ and part sizes $`p,q`$, the count is
```math
 e'_0+f_1p+f_2q+tpq,\qquad p+q=n-a.
```
Each template is admissible for all large part sizes by the same transfer. The maximum is obtained by rounding $`p=(n-a)/2+(f_1-f_2)/(2t)`$ to a nearest integer. This gives a quadratic with a constant term depending only on parity. Taking the eventual maximum of finitely many such expressions first selects the largest linear coefficient and then the larger constant on each parity. This proves the extremal theorem.

## 7. Why a linear term is necessary

For the tree with five leaves at each end of a three-edge path, the [triple construction](https://github.com/1337isnot1337/solved-conjectures/blob/0d506a5f2ebc123f934e3dc2e69338e2e9e7212b/research/edge-critical-tree-triples/PROOF.md) gives an excess $`3(n-20)`$ above the cover construction.

For the graph problem let $`W`$ be a clique of size two joined to a balanced complete bipartite graph on $`n-8`$ vertices with parts $`A,B`$, where $`|A|=\lfloor(n-8)/2\rfloor`$. Add a clique $`Z`$ of size six joined to $`A`$ only. The link of a vertex in $`A\cup B`$ in the triangle system has matching number at most $`2+3=5`$, since every pair in the link meets $`W`$ or lies in $`Z`$. At a vertex of $`Z`$ every pair meets the other five members of $`Z`$. Thus both degree-six centers must use $`W`$. The two internal vertices of their path must lie in $`A\cup B`$, and no two vertices of this union can occur together in a triangle avoiding $`W`$. The graph is admissible and has
```math
 2\left\lfloor\frac{(n-8)^2}{4}\right\rfloor+(n-8)
 +15\left\lfloor\frac{n-8}{2}\right\rfloor+20
```
triangles. Compared with $`2\lfloor(n-2)^2/4\rfloor+n-2`$, the excess is $`3n/2+O(1)`$. Thus the graph analogue of the exact cover formula also fails for edge-critical trees. ∎
