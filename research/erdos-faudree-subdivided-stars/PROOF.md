# Matchings versus stars with one edge subdivided

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The exact minimum

All graphs are finite, simple and undirected. Copies are ordinary subgraphs, so extra edges between their vertices are allowed. Write $`e(F)`$ for the number of edges of $`F`$. We write $`F\to(tK_2,G)`$ if every red–blue coloring of the edges of $`F`$ contains a red matching of size $`t`$ or a blue copy of $`G`$. The size Ramsey number $`\hat r(tK_2,G)`$ is the minimum of $`e(F)`$ over these hosts. The host may be disconnected and may have isolated vertices.

Subdivide one edge of $`K_{1,d}`$ once to obtain $`T_d`$. Its center has $`d`$ neighbors. One of them has a further neighbor outside this set and distinct from the center. Thus $`T_d`$ has $`d+2`$ vertices and $`d+1`$ edges.

**Theorem.** For all integers $`d\ge3`$ and $`t\ge1`$,

```math
\hat r(tK_2,T_d)=(d+1)t.
```

Lortz and Mengersen tabulate $`\hat r(2K_2,T_3)=8`$ in [Table 1, p. 11](https://ajc.maths.uq.edu.au/pdf/18/ocr-ajc-v18-p3.pdf#page=9), where $`S_{1,3}=T_3`$. Yuan Si proved the formula in the theorem for $`t=2,\ d\ge4`$ and for $`t\ge2,\ d\ge t(t+3)/2`$. In Si's notation $`T_d=D(1,d-1)=B(2,d-1)`$. See *Size Ramsey Numbers Involving Double Stars and Brooms* (2021), Theorems 2.2.4 and 2.2.6, <https://scholarworks.gsu.edu/server/api/core/bitstreams/1ab1d631-9abb-4c4c-8304-7c4b646fc347/content#page=25> and <https://scholarworks.gsu.edu/server/api/core/bitstreams/1ab1d631-9abb-4c4c-8304-7c4b646fc347/content#page=26>. Si uses adjacency and common neighbors to handle two possible centers together. We use both ideas without a bound on the number of possible centers. The precise overlap with Si's later article <https://doi.org/10.1142/S1793557124501365> is unverified.

Here is the reduction we will use twice. Let $`G`$ have $`q\ge1`$ edges and no isolated vertices. Suppose that in each host $`F`$ some vertex set $`S`$ meets every copy of $`G`$ and satisfies $`q|S|\le e(F)`$. If $`e(F)\lt qt`$, color the edges incident with $`S`$ red and all remaining edges blue. Disjoint red edges use distinct vertices of $`S`$, so there are at most $`|S|\le t-1`$ in a matching. A blue copy would avoid $`S`$ because each of its vertices must have a blue incident edge. This proves the lower bound $`qt`$. For attainment, take $`t`$ vertex-disjoint copies of $`G`$. If none is all blue, a red edge from each gives the matching. This also covers $`t=1`$.

The difficulty is that a possible center may have just $`d`$ incident edges, one short of the $`d+1`$ needed per selected vertex. We can often deal with several centers at once. A center that keeps all $`d`$ neighbors can also survive harmlessly if those neighbors become leaves.

## 2. A dominating set with prescribed vertices

Fix $`d\ge3`$ and put $`W(Q)=d|V(Q)|-e(Q)`$. A set dominates a graph if every vertex outside the set has a neighbor in it. A leaf is a vertex of degree one.

**Lemma.** Let $`Q`$ have no isolated vertices and maximum degree at most $`d`$. Prescribe one endpoint of each component consisting of a single edge. There is a dominating set $`D`$ containing those endpoints and all nonleaves adjacent to leaves, with

```math
(d+1)|D|\le W(Q).
```

**Proof.** We use the following domination theorem of E. F. Shan, M. Y. Sohn, X. D. Yuan and M. A. Henning, *Domination number in graphs with minimum degree two*, Theorem 2, p. 1254, <https://doi.org/10.1007/s10114-009-7617-6>. A graph on $`n`$ vertices of minimum degree at least two, with $`n_2`$ vertices of degree exactly two, has a dominating set of size at most $`(3n+n_2)/8`$.

Give a vertex of degree $`k`$ in $`Q`$ weight $`w_k=(d-k/2)/(d+1)`$. The total weight is $`W(Q)/(d+1)`$. Since $`d\ge3`$,

```math
w_1\ge\frac58,\qquad w_2\ge\frac12,\qquad
w_k\ge\frac{d}{2(d+1)}\ge\frac38\quad(3\le k\le d).
```

Select all required vertices. In a single-edge component the two weights sum to at least one. In every other component pair each selected vertex with one of its leaf neighbors. These pairs are disjoint and each has weight at least one.

Remove the selected vertices and all leaves to form the induced graph $`J`$. Mark the vertices of $`J`$ adjacent in $`Q`$ to a selected vertex. Each unmarked vertex retains all its neighbors, since a neighbor that was a leaf would have forced its selection. Its degree is at least two. If $`J`$ is empty, we are done.

Take four disjoint copies of $`J`$. For each marked vertex join its four copies pairwise. Each marked copy now has degree at least three, even if isolated in $`J`$. Each unmarked copy still has its degree in $`Q`$. Thus the theorem applies. Its bound counts $`1/2`$ per vertex of degree two and $`3/8`$ per other vertex. This is at most four times the total original weight of $`V(J)`$.

By averaging, the intersection of the dominating set with some copy has size at most the original weight of $`V(J)`$. This intersection dominates every unmarked vertex there, since such vertices have no neighbors in other copies. Add the corresponding vertices of $`J`$ to our initial selection. The marked vertices and all leaves were already dominated. This proves the lemma, including the empty graph. $`\square`$

## 3. Counting the possible centers

**Deletion proposition.** Every graph $`F_0`$ has a vertex set $`S_0`$ with $`(d+1)|S_0|\le e(F_0)`$ such that every component of $`F_0-S_0`$ is a star $`K_{1,d}`$ or has maximum degree less than $`d`$.

**Proof.** Repeatedly delete a vertex of current degree at least $`d+1`$. If $`P`$ is the set deleted and $`F`$ is the graph left, then

```math
(d+1)|P|+e(F)\le e(F_0).
```

From now on keep $`F`$ fixed and accumulate a set $`S`$ of vertices to delete at the end. Call a vertex **safe** if it is in $`S`$ or has a neighbor in $`S`$. A safe vertex cannot survive with degree $`d`$.

Let $`A`$ consist of the vertices of degree $`d`$ in $`F`$, and put $`B=V(F)\setminus A`$. Let $`U`$ be the isolated vertices of $`F[A]`$, put $`X=A\setminus U`$ and let $`H=F[X]`$. Then $`H`$ has no isolates. Summing degrees on $`A`$ counts the edges of $`H`$ twice and misses precisely the edges within $`B`$. Hence

```math
e(F)=W(H)+d|U|+e(F[B]).
```

### Centers with common neighbors

Form a graph $`L`$ on $`U`$ by joining two vertices when they have a common neighbor in $`F`$. All such neighbors lie in $`B`$. Take a maximum matching of $`L`$ with $`m`$ edges. For each matched pair select one common neighbor for $`S`$. Also select the $`p`$ unmatched vertices of $`L`$ that have a matched neighbor in $`L`$.

We claim $`p\le(d-1)m`$. Unmatched vertices are independent in $`L`$, so their neighborhoods in $`F`$ are pairwise disjoint. Consider one matched edge $`vw`$ of $`L`$. If both ends have unmatched neighbors in $`L`$, the union of these two sets of neighbors has size one. Otherwise we could match $`v`$ and $`w`$ to different unmatched vertices, increasing the matching size. If only $`v`$ has unmatched neighbors, each requires a different witness in $`N_F(v)\setminus N_F(w)`$. This set has size at most $`d-1`$ because $`v,w`$ share a neighbor. The same argument applies with the ends interchanged. Summing over matched edges proves the claim, even if a vertex is counted several times.

All $`2m+p`$ vertices just handled are safe, and

```math
(d+1)(m+p)\le d(2m+p).
```

Call the remaining vertices of $`U`$ active and write $`R`$ for their set. They are exactly the isolates of $`L`$. Each has its entire neighborhood in $`B`$ and shares no neighbor with any other vertex of $`U`$.

### Edges within the lower-degree set

Process every edge of $`F[B]`$ once. If either endpoint is adjacent to a currently active vertex, select one such endpoint for $`S`$ and remove its active neighbor from $`R`$. That neighbor is unique and becomes safe. Each such step decreases $`d|R|`$ by $`d`$ and uses one distinct edge of $`F[B]`$. With $`Q=H`$ we now have

```math
(d+1)|S|+d|R|+W(Q)\le e(F). \qquad (1)
```

For any $`u`$ still active, every edge of $`F[B]`$ incident with a neighbor of $`u`$ meets $`S`$. Indeed, $`u`$ was active when that edge was processed, even if we chose the opposite endpoint. A path $`u,b,z`$ of length two in $`F-S`$ therefore has $`z\notin B`$. Also $`z\notin U`$, by the disjointness just proved. Thus $`z\in X`$.

## 4. The remaining two-edge paths

Say that $`u\in R`$ contacts $`x\in X`$ if there is a path $`u,b,x`$ in the fixed graph $`F`$ with $`b\in B`$. Call $`b`$ a witness. To rule out an arm of a surviving star, we must interrupt the path itself. Merely reducing the degree of $`x`$ need not do this.

We now shrink $`R`$ and the induced subgraph $`Q`$ of $`H`$, keeping (1). Removing a vertex from $`Q`$ makes no change to $`F`$. Throughout, $`Q`$ has no isolated vertices, all vertices of $`U\setminus R`$ and $`X\setminus V(Q)`$ are safe, and every vertex contacted by an active vertex belongs to $`Q`$. These conditions hold initially by Section 3.

**A contacted vertex with no leaf neighbor.** While such a vertex $`x`$ exists in $`Q`$, put $`k=\deg_Q(x)`$ and let $`h`$ be the number of active vertices contacting it. Select one witness at $`x`$ for each of these $`h`$ vertices and remove them from $`R`$. The witnesses are distinct, since no two active vertices share a neighbor. They lie outside $`Q`$, so $`1\le h\le d-k`$. The selections make $`x`$ and all $`h`$ vertices safe.

Remove $`x`$ from $`Q`$. No isolate is created, and no remaining active vertex contacts $`x`$. Since $`W(Q)-W(Q-x)=d-k`$, the decrease in the last two terms of (1) is $`dh+d-k\ge(d+1)h`$. This proves (1) for the next step. The procedure terminates because each step removes a vertex.

**A single edge contacted at both ends.** Consider any component $`xy`$ of $`Q`$ consisting of one edge with both endpoints currently contacted. Let $`h`$ count the distinct active vertices contacting at least one endpoint. There are at most $`d-1`$ at either end by the witness count, so $`h\le2(d-1)`$. We will remove the component and these $`h`$ active vertices. The decrease in $`d|R|+W(Q)`$ is $`dh+2d-1`$.

If $`h\ge2`$, we can assign different active vertices to $`x`$ and $`y`$, each contacting its assigned endpoint. Indeed, the two sets are nonempty and their union has at least two members. Select one witness per active vertex in this union, respecting the two assignments and using either available end for the others. Both endpoints and all $`h`$ vertices become safe. The cost is at most $`(d+1)h\le dh+2d-1`$.

If $`h=1`$, select the unique active vertex and $`x`$ itself. This makes $`y`$ safe as well. Here

```math
2(d+1)\le d+2d-1
```

holds exactly for $`d\ge3`$, with equality at $`d=3`$. In both cases the removals preserve all conditions. Continue as long as such a component exists, using the current $`R`$ each time. Removing whole components does not change other degrees, and shrinking $`R`$ can only remove contacts.

**Final selection.** Every remaining contacted vertex has a leaf neighbor. If it is itself a leaf, it belongs to a single-edge component whose other endpoint has no active contact. In each such component prescribe the contacted endpoint. Prescribe either endpoint in single-edge components with no contacts. By Section 2 there is a dominating set $`D`$ of $`Q`$ containing all these prescribed vertices and all nonleaves adjacent to leaves. In particular, it contains every remaining contacted vertex.

Add $`D`$ to $`S`$. By (1) and $`(d+1)|D|\le W(Q)`$ we have $`(d+1)|S|\le e(F)`$. All vertices of $`X`$ are safe. Any vertex of degree $`d`$ in $`F-S`$ must therefore belong to $`R`$. Every two-edge path from it in $`F-S`$ would end at a contacted vertex by Section 3, and all such vertices were selected. Hence its neighbors are leaves and its component is $`K_{1,d}`$. Taking $`S_0=P\cup S`$ proves the proposition. $`\square`$

A component of maximum degree below $`d`$ cannot contain the center of $`T_d`$, and a star $`K_{1,d}`$ has too few vertices for $`T_d`$. Thus $`S_0`$ meets every copy. Section 1 with $`q=d+1`$ proves the theorem.

## 5. The connected examples and the first orders

For a graph $`G`$ with at least one edge put $`a_t=\hat r(tK_2,G)`$. Erdős and Faudree's parameter is

```math
\hat r_\infty(G)=\lim_{t\to\infty}\frac{a_t}{t\,e(G)}.
```

Indeed $`a_1=e(G)`$ by the all-blue coloring and the host $`G`$. Disjoint unions of hosts give $`a_{s+t}\le a_s+a_t`$. For fixed $`s`$ write $`t=js+r`$ with $`0\le r\lt s`$, setting $`a_0=0`$. Then $`a_t\le ja_s+a_r`$, so the upper limit of $`a_t/t`$ is at most $`a_s/s`$ for every $`s`$. The limit is therefore the infimum. In particular $`\hat r_\infty(G)=1`$ exactly when $`a_t=t\,e(G)`$ for every $`t\ge1`$. See P. Erdős and R. J. Faudree, *Size Ramsey numbers involving matchings* (1984), Theorem 14 and the question after Theorem 15, <https://users.renyi.hu/~p_erdos/1984-20.pdf#page=13> and <https://users.renyi.hu/~p_erdos/1984-20.pdf#page=14>.

They ask for an infinite family with $`n`$ vertices, maximum degree below $`n-1`$ and parameter one. Yaping Mao gives the answer allowing isolated vertices, $`K_2\cup(n-2)K_1`$ for $`n\ge3`$, and a connected family whose parameters tend to one with the order. See Corollaries 2.7 and 3.6 of *The Erdős–Faudree Problems and the Isolate-Free Core*, <https://arxiv.org/pdf/2604.16012#page=6> and <https://arxiv.org/pdf/2604.16012#page=11>.

**Corollary.** For every $`n\ge4`$ there is a connected bipartite graph $`G_n`$ of order $`n`$ with $`\Delta(G_n)=n-2`$ and $`\hat r_\infty(G_n)=1`$. Take $`G_n=T_{n-2}`$ for $`n\ge5`$ and $`G_4=C_4`$.

For $`n\ge5`$ the theorem gives the required equality for each fixed graph, starting with $`\hat r(tK_2,T_3)=4t`$. At order four Erdős and Faudree already give $`C_4`$ in Theorems 3 and 15. We include a vertex deletion proof following their reductions, <https://users.renyi.hu/~p_erdos/1984-20.pdf#page=5>.

We show by induction on $`e(F)`$ that at most $`e(F)/4`$ vertices meet every four-cycle. The edgeless case is immediate. Discard edges on no four-cycle, or select and delete a vertex of degree at least four, applying induction to what remains. These steps suffice whenever available. Isolates can be ignored. In the remaining graph choose a component with edges. Every degree there is two or three.

If all its degrees are two, the component is a four-cycle, since every edge lies on one. Select a vertex and discard the component. If both degrees occur, select a degree-three vertex adjacent to one of degree two. After deleting the selected vertex we may discard the remaining edge of its now pendant neighbor. This removes four edges.

In a cubic component choose a four-cycle. If it has a chord, select and delete a cycle vertex off that chord. Each chord endpoint now has only the other endpoint and the fourth cycle vertex as neighbors. No four-cycle can use the chord, so discard it as a fourth edge. If the cycle has no chord, select and delete two opposite vertices. This removes six edges. The other two vertices are now leaves, and their remaining edges are distinct. Discard both edges. In every case induction applies with at least four edges removed per selection. Section 1 gives $`\hat r(tK_2,C_4)=4t`$.

The tree construction stops at five vertices for a reason. At $`d=2`$ it gives the four-vertex path $`P_4`$. Already $`C_5\to(2K_2,P_4)`$. In the absence of two disjoint red edges all red edges of the cycle meet a common vertex, since two intersecting edges and a third meeting both away from their common vertex would form a triangle. Removing that vertex, or any vertex if there are no red edges, leaves a blue path on four vertices. Hence $`\hat r_\infty(P_4)\le5/6`$. Erdős and Faudree prove the exact value $`\hat r(tK_2,P_4)=\lceil5t/2\rceil`$ in Theorem 2, <https://users.renyi.hu/~p_erdos/1984-20.pdf#page=4>.

Finally, $`T_1=P_3`$ has a universal vertex, as does every connected graph on two or three vertices. A one-vertex graph has no edge and the ratio is undefined. This accounts for every feasible connected order.
