# Exact maximum for the tree with two degree-six vertices

OpenAI Codex and Cinna Davis

Let $`T`$ be the path $`u,a,b,v`$ with five additional leaves at each of $`u,v`$. Its expansion $`T^3`$ uses a distinct new vertex on each edge. We prove the following strengthening of the [counterexample](https://github.com/1337isnot1337/solved-conjectures/blob/0d506a5f2ebc123f934e3dc2e69338e2e9e7212b/research/edge-critical-tree-triples/PROOF.md).

**Theorem.** For all sufficiently large $`n`$,
```math
 \mathop{\mathrm{ex}}(n,T^3)=n^2-41.
```
Up to relabeling there is a unique extremal triple system.

## 1. Construction

Partition the vertices into $`W,Z,Y`$ of sizes $`2,9,n-11`$. On $`Z`$ let $`Q`$ be the disjoint union of a four-clique and a four-cycle with a hub $`h`$ adjacent to all four cycle vertices. Its complement $`P`$ consists of a complete bipartite graph with parts of sizes four and five and a matching of size two inside the larger part. Take the following triples.

1. All triples in $`W\cup Y`$ meeting $`W`$, and all triples consisting of $`W`$ and one point of $`Z`$.
2. Each edge of $`P`$ together with each point of $`Y`$.
3. The triples in $`Z`$ spanning at least two edges of $`P`$, and one extra triple consisting of $`h`$ and two opposite vertices of the cycle.

Every triple on $`Z`$ meeting both bipartition classes spans at least two edges of $`P`$. No triple within a class does. With $`m=n-11`$, the total is
```math
 m^2+9+22m+\binom93-\binom43-\binom53+1=n^2-41.
```

The link of a vertex $`x`$ consists of the pairs left by removing $`x`$ from its incident triples. If six pairs in this link are disjoint and $`x\notin W`$, they must use **both** points of $`W`$.

* For $`x\in Y`$, at most four disjoint pairs can lie in $`Z`$. All other pairs meet $`W`$.
* For $`x\in Z`$, the only link pair meeting $`W`$ is $`W`$ itself. Every other pair meets the neighborhood of $`x`$ in $`P`$, except for the pair opposite $`h`$ in the extra triple when $`x=h`$. There are five neighbors for $`x\ne h`$ and four for $`h`$.

The six triples through $`u`$ and the six through $`v`$ in $`T^3`$ occupy disjoint vertex sets. A center outside $`W`$ would use all of $`W`$ in its six pairs, leaving the other center nowhere to go. Hence the centers would exhaust $`W`$. Then $`a,b`$ would both have to lie in $`Y`$, as neither triple on $`ua,bv`$ may use both centers. No triple avoiding $`W`$ has two vertices in $`Y`$. This rules out $`T^3`$.

## 2. Concentration on two vertices

Let $`H`$ be any $`T^3`$-free triple system with at least $`n^2-41`$ edges. We first prove that there exist two vertices $`w_1,w_2`$ for which all but $`o(n^2)`$ pairs $`xy`$ disjoint from them extend to triples with **both** vertices.

Call a vertex large if its link has a matching of size at least 40. There is no expanded three-edge path with two distinct large endpoints. Such a path has seven vertices. At either end we can take five further link pairs, avoiding the vertices already used, first at one end and then at the other. Each forbidden vertex rules out at most one pair of a fixed matching. This would give $`T^3`$.

Call a pair heavy if it belongs to at least 100 triples, and light otherwise. A heavy pair can always be extended to a triple avoiding a prescribed set of at most 50 other vertices. The graph $`D`$ of heavy pairs contains no $`T`$, since we could extend its 13 edges in order. Every nonempty subgraph therefore has a vertex of degree at most 12, since minimum degree 13 would allow a greedy embedding of the 14-vertex tree. In particular $`D`$ has at most $`12n`$ edges and at most $`\binom{12}2 n`$ triangles, by counting at the first vertex deleted. Every vertex of $`D`$-degree at least 40 is large. Use 40 distinct heavy neighbors and choose disjoint completions one by one, avoiding those neighbors and the preceding completions. This excludes at most 79 vertices, fewer than the 100 available completions.

Fix an integer $`K\ge100`$. Put $`X=\{x:d_D(x)>K\}`$ and $`U=V(H)\setminus X`$. Then $`|X|\le24n/K`$. In the estimates below the constant multiplying $`n^2/K`$ is absolute. Constants in $`O_K(n)`$ may depend on $`K`$.

Discard the following triples for counting purposes. The heavy pairs and large vertices will still refer to the original $`H`$.

* Triples with three heavy pairs number $`O(n)`$ by the triangle bound. Triples with three light pairs also number $`O(n)`$. Indeed their subfamily has maximum pair degree below 100. If every vertex in a nonempty subfamily on its support has degree greater than $`3000`$, embed the expansion in tree order. At each step we need an incident triple at the parent avoiding all other used vertices. Fewer than 27 vertices each exclude at most 99 choices. Thus we can repeatedly delete a vertex of degree at most $`3000`$.
* Triples having a light pair touching $`X`$ number at most $`100n|X|`$.
* Triples with two heavy pairs meeting in $`U`$ number at most $`n\binom K2`$.

The remaining triples with two heavy pairs are counted by the sets
```math
 A(xy)=\{w\in X:wx,wy\in D,\ \{w,x,y\}\in H\}
```
on light pairs $`xy`$ within $`U`$. Write $`a(xy)=|A(xy)|`$. We have $`a(xy)\le2`$. Three distinct members would give two large endpoints joined through $`x,y`$ with the third member completing the middle edge.

Each remaining triple with one heavy pair has the form $`\{x,z,y\}`$ within $`U`$, with $`xz`$ heavy and $`xy,zy`$ light. Record $`xz`$ in a graph $`B_y`$. This graph has maximum degree below 100, since $`xy`$ is light. We may erase $`O_K(n)`$ more records so that the following hold.

1. Only large $`y`$ have nonempty $`B_y`$. For any other $`y`$ a maximal matching has fewer than 40 edges and its endpoints cover the graph, so there are fewer than $`8000`$ records.
2. Every $`B_y`$ has no path of three edges. Indeed, a path $`p,x,z,q`$ in $`D[U]`$ can occur in at most two of these graphs. Three indices $`y_1,y_2,y_3`$ would give the expanded path
   ```math
   \{y_1,p,x\},\quad\{x,z,y_2\},\quad\{z,q,y_3\}
   ```
   between large vertices. None of the indices is on the path in $`D[U]`$. There are at most $`nK^3`$ ordered paths. Erase all their occurrences.
3. No pair $`xy`$ has both $`x`$ incident to an edge of $`B_y`$ and $`y`$ incident to an edge of $`B_x`$. Form the graph of pairs with both incidences. Its vertices of positive degree are large. If a subgraph has minimum degree greater than $`4(1+K^2)`$, choose a path of length three in it with all four vertices pairwise at distance greater than two in $`D[U]`$. At each step a radius-two ball excludes at most $`1+K^2`$ choices per earlier vertex. For each path edge choose the third vertex from the heavy neighbors of its later endpoint using the corresponding incidence. These choices are distinct and outside the path, again a contradiction. Hence the graph has $`O_K(n)`$ edges by vertex deletion. Erase records for these pairs, fewer than 200 per pair.
4. If $`x`$ is incident to an edge of $`B_y`$, then $`a(xy)\le1`$. Indeed two members of $`A(xy)`$ could be the large endpoints, using the recorded triple in the middle. Moreover, when $`A(xy)=\{w\}`$, we can arrange that $`d_{B_y}(x)\le1`$. For fixed $`x,w`$ there cannot be two distinct indices $`y,y'`$ with this same singleton and degree at least two at $`x`$. Choose distinct $`z,z'`$ with $`xz\in B_y`$ and $`xz'\in B_{y'}`$. Neither can equal $`y`$ or $`y'`$, since $`xy,xy'`$ are light. The triples $`\{y,x,z\},\{x,y',z'\}`$ and a fresh extension of $`y'w`$ join the large vertices $`y,w`$. Thus at most $`nK`$ incidences violate the desired bound. Erase their records.

Every nontrivial component of each remaining $`B_y`$ is a star or a triangle. Indeed a cycle of length at least four or a triangle with an extra incident edge contains a three-edge path, and a tree of diameter at most two is a star. Give each light pair $`xy`$ within $`U`$ a budget of $`2-a(xy)`$ after counting its triples through $`X`$. By item 3 at most one graph can use that budget, at its vertex $`x`$ in $`B_y`$ or $`y`$ in $`B_x`$. Every vertex of a star has budget at least one, so a star leaves at least one unit unused. Every triangle vertex has budget two by item 4. Each component has at most 100 vertices. Consequently at least $`1/100`$ per pair with $`a(xy)\lt2`$ remains unused on average, including pairs with no incidence.

Write $`m`$ for the number of light pairs within $`U`$, and $`m_2`$ for the number with $`a(xy)=2`$. We have proved
```math
 n^2-41\le |H|\le 2m-\frac{m-m_2}{100}+O(n^2/K)+O_K(n).
```
For fixed $`K`$, it follows that $`\binom n2-m_2=O(n^2/K)+O_K(n)`$.

Two pairs counted by $`m_2`$ that share a vertex must have the same two members in $`A`$. Otherwise let the pairs be $`xy,xz`$, let $`A(xy)=\{w,w'\}`$ and take $`w''\in A(xz)\setminus A(xy)`$. The heavy pairs $`w''x,yw`$ with middle triple $`\{x,y,w'\}`$ give a forbidden path. Thus distinct labels have disjoint supports. If the largest support has size $`s`$, then $`2m_2\le sn`$ and at most $`\binom{n-s}2`$ pairs counted by $`m_2`$ lie outside that support. Taking $`K`$ sufficiently large and then $`n`$ sufficiently large shows that one label covers all but an arbitrarily small fraction of all pairs. Maximizing over labels gives the asserted pair $`W=\{w_1,w_2\}`$.

## 3. Bounding the exceptional set

Fix such a pair $`W`$. Both points are large and all but $`o(n)`$ vertices outside $`W`$ have codegree at least $`0.9n`$ with **each** point of $`W`$. Call this latter set $`Y_0`$, and let $`B=V(H)\setminus(W\cup Y_0)`$, $`b=|B|=o(n)`$. Here and below, a high codegree guarantees a fresh choice even after excluding the vertices of any part of the expansion already chosen.

Use the heavy-pair threshold of 100 from Section 2. For $`i=0,1,2`$ let $`B_i`$ consist of those vertices outside $`W`$ forming a heavy pair with precisely $`i`$ points of $`W`$. Write $`Z=B_0`$, $`z=|Z|`$, $`z_1=|B_1|`$ and $`Y=B_2`$. In particular $`Y_0\subseteq Y`$.

A triple avoiding $`W`$ and meeting $`Y`$ must consist of a point of $`Y`$ and two points of $`Z`$. Indeed if one of the other points has even one heavy neighbor in $`W`$, the two points can be joined to distinct large endpoints in $`W`$ with the given triple as the middle edge.

For $`y\in Y`$ put
```math
 F_y=\{xx' : x,x'\in Z,\ \{x,x',y\}\in H\}.
```
Each $`F_y`$ has matching number at most four. If there were five disjoint pairs, use their triples as the five pendant edges at $`y`$, which now plays the role of $`u`$. Use $`y,w_1,y',w_2`$ as the path, where $`y'\in Y_0`$ is fresh. Each path pair is heavy. Finish with five pendant edges at $`w_2`$ using its large matching.

Define a graph $`P`$ on $`Z`$ by putting in a pair when it occurs in at least 100 of the graphs $`F_y`$ for $`y\in Y_0`$. We claim $`\Delta(P)\le5`$. In fact we will use the following observation repeatedly.

**Observation.** Let $`x\in Z`$. Six disjoint pairs in the link of $`x`$ avoiding $`W`$ are impossible if one pair includes a point $`y\in Y_0`$.

To see this, use the corresponding triple as the first path edge from $`x`$ to $`y`$ and the other five as pendant edges at $`x`$. Choose the middle edge $`\{y,w_1,y'\}`$ with $`y'\in Y_0`$ fresh, possible by the codegree bound $`0.9n`$ and $`|Y_0|=n-o(n)`$. Complete the path with a fresh extension of $`y'w_2`$, then add the five leaves at $`w_2`$. This proves the observation. Six neighbors of $`x`$ in $`P`$ would supply such a matching by taking six distinct extensions in $`Y_0`$, proving the claim.

We use the elementary bound
```math
 \Delta(G)\le5,\quad \nu(G)\le4 \quad\Longrightarrow\quad |E(G)|\le22,
```
where $`\nu`$ denotes matching number. Indeed the Tutte–Berge formula gives a set $`S`$ with $`|S|+\sum_C\lfloor |C|/2\rfloor=\nu(G)`$, summing over components of $`G-S`$. At most $`5|S|`$ edges meet $`S`$. In a component of order $`2j`$ there are at most $`5j`$ edges. In one of order $`2j+1`$ there are at most $`5j+2`$, and the complete graph bound gives at most $`5j`$ when $`j\le2`$. At most one component has $`j\ge3`$. This proves the bound.

Apply it to $`F_y\cap P`$ for each $`y\in Y_0`$. The pairs outside $`P`$ contribute at most $`99\binom z2`$ triples in total there. All triples avoiding both $`Y_0`$ and $`W`$ are contained in $`B`$ and number $`O(b^2)`$. For this last bound, repeatedly delete all triples on a pair of positive codegree less than 100. If a nonempty system remained, one could embed $`T^3`$ in tree order, extending a used parent along a pair to two fresh points. Indeed any parent in the remaining support has at least 100 neighbors, and every present pair has at least 100 completions. The deletions cost at most $`99\binom b2`$ triples.

Of the $`(n-2)^2`$ possible triples meeting $`W`$, at least $`b(n-2-0.9n)/2`$ are missing. For each point of $`B`$ choose a deficient pair with $`W`$ and count its missing completions. A missing triple can be counted at most twice. Thus
```math
 n^2-41\le (n-2)^2-\frac b2(0.1n-2)+22n+O(b^2).
```
Since $`b=o(n)`$, this implies $`b=O(1)`$.

We can now count the loss at light pairs with $`W`$ to within a bounded error. Each of the $`2z+z_1`$ such pairs lacks all but fewer than 100 completions, and only $`O(1)`$ missing triples have two such pairs. Also $`Y\setminus Y_0`$ has bounded size, so all but $`O(1)`$ triples outside $`W`$ are given by $`F_y\cap P`$ for $`y\in Y_0`$. We get
```math
 |H|\le (n-2)^2+
 \bigl(\min\{\lfloor 5z/2\rfloor,22\}-2z-z_1\bigr)n+O(1).
```
The coefficient in parentheses must be at least four for large $`n`$. For $`z\le7`$ it is at most $`\lfloor z/2\rfloor`$, and for $`z\ge10`$ at most $`22-2z`$. Thus $`z=8`$ or $`9`$ and $`z_1=0`$. Moreover the coefficient must still be at least four if we replace the minimum by $`|E(P)|`$, another upper bound per $`y`$. Hence for $`z=8`$ the graph $`P`$ is 5-regular with 20 edges, and for $`z=9`$ it has 22 edges, with one vertex $`h`$ of degree four and all others of degree five.

## 4. The finite optimization

No triple can contain a point $`w\in W`$, a point $`x\in Z`$ and a third point outside $`W`$. Otherwise take a neighbor of $`x`$ in $`P`$ different from that third point and a fresh extension $`y\in Y_0`$ of this pair. The original triple, the extension and a fresh triple joining $`y`$ to the other point of $`W`$ form a forbidden path. Thus at most $`(n-z-2)^2+z`$ triples meet $`W`$.

If $`x\in Z`$ has degree five in $`P`$, every triple through $`x`$ avoiding $`W`$ must use a neighbor of $`x`$ in $`P`$. Otherwise use the other two points of that triple as one link pair, and take the five neighbors with fresh, distinct extensions in $`Y_0`$ for the other five. This contradicts the observation in Section 3. Since at most one vertex has degree four, every triple outside $`W`$ meeting $`Y`$ uses an edge of $`P`$. There are at most $`|E(P)|(n-z-2)`$ such triples.

Set $`Q=\overline P`$ on $`Z`$ and let $`t(Q)`$ denote its number of triangles. The number of triples spanning at least two edges of $`P`$ is
```math
 \binom z3-\sum_{x\in Z}\binom{d_Q(x)}2+2t(Q).
```
In fact a triple with exactly two $`Q`$-edges contributes once to the sum, and a triangle contributes three times.

For $`z=8`$, every triple of $`H[Z]`$ must be among these, since an isolated vertex in the induced $`P`$ would violate the degree-five condition. Here $`Q`$ is 2-regular and has at most one triangle, as the remaining two vertices after two triangular components could not support a cycle. Thus there are at most $`56-8+2=50`$ internal triples and
```math
 |H|\le(n-10)^2+8+20(n-10)+50=n^2-42.
```

For $`z=9`$, the only additional internal triples possible are $`\{h,x,x'\}`$ with $`x,x'\in A=N_Q(h)`$ and $`xx'\in P`$. The chosen pairs must intersect one another. Two disjoint pairs together with the four neighbors of $`h`$ in $`P`$ and their fresh extensions would contradict the observation. Hence at most three additional triples are possible, since the six pairs on four points form three complementary pairs.

Here $`Q`$ has degree four at $`h`$ and degree three elsewhere. Write $`C=Z\setminus(A\cup\{h\})`$ and $`j=|E(Q[A])|`$. Each point of $`A`$ has at most two neighbors in $`A`$, so $`j\le4`$. There are $`8-2j`$ edges from $`A`$ to $`C`$, giving $`|E(Q[C])|=2+j`$.

If $`j\le3`$, no point of $`C`$ belongs to three triangles. Otherwise it and its three neighbors form a four-clique. This clique cannot meet $`A`$, whose vertices also need a neighbor $`h`$ outside the clique. But $`C`$ itself is missing an edge. The triangle incidences at points of $`A`$ sum to at most $`4+2j`$, since each such point has two neighbors other than $`h`$. At $`h`$ there are $`j`$ incidences. Thus
```math
 3t(Q)\le j+(4+2j)+8.
```
For $`j\le2`$ this gives $`t(Q)\le6`$. For $`j=3`$, the two endpoints of the missing edge in $`Q[C]`$ each lie in only one triangle. Their two neighbors in $`C`$ already have degree three within $`C`$, so neither is adjacent to the third neighbor in $`A`$. This saves two in the last display, giving $`3t(Q)\le19`$ and again $`t(Q)\le6`$. The count of internal triples is then at most $`84-30+12+3=69`$.

For $`j=4`$, the graph on $`A`$ is a cycle and $`C`$ is a four-clique with no edges to $`A`$. We have $`t(Q)=8`$. The two edges of $`P[A]`$ are disjoint, so at most one extra triple is possible. This gives $`84-30+16+1=71`$ internal triples, with equality only for the choice in Section 1 up to symmetry.

Since $`B_1`$ is empty, the bounds cover every triple. In the nine-vertex case they sum to
```math
 |H|\le(n-11)^2+9+22(n-11)+71=n^2-41.
```
Equality requires every allowed triple in each category, with the two choices of extra triple equivalent under a rotation of the cycle. This proves the theorem. ∎
