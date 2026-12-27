# An explicit range for directed self-packing

OpenAI Codex and Cinna Davis, 27 December 2026

**Theorem.** If $`n\ge10^{40}`$, every loopless digraph $`D`$ of order $`n`$ with no repeated arcs and at most $`2n-4`$ arcs has a permutation taking every arc to a nonarc. Opposite arcs are allowed. Thus the largest universally sufficient number of arcs is $`2n-4`$ in this range, by [Jandhyala’s obstruction with one more arc](https://hexagonmath.org/pdf/2612.06178v1#page=3).

[Jandhyala, Theorem 1](https://vamshij.com/research/self-packing-digraphs/) gives the sharp result starting at $`J^{20}`$ with $`J=2^{10^{2100}}`$. The proof below replaces the harmonic degree estimate in that argument. We allow many small contributions to a single restriction, measuring their sum as we make the assignments. A two-coloring handles paths between high-degree vertices without needing many copies of each ordered pair. We use the earlier paper’s completion lemma, its distinct-centers argument, and its approach of treating nearly full neighborhoods separately. The result is still partial on [the all-orders question](https://home.agh.edu.pl/~zakandrz/Publikacje/size_maxdegree.pdf#page=11).

## 1. Completing assignments with overlapping neighborhoods

By our [large total degree theorem](https://github.com/1337isnot1337/solved-conjectures/blob/749bf5741729b21a17791d4474295642ec512e07/research/digraph-self-packing/README.md) we may assume every total degree is at most $`n`$ and every indegree and outdegree at most $`n-3`$. Counts of missing neighbors always exclude the vertex itself. A double means two opposite arcs. For brevity we use the numbers
```math
\delta=10^{-20},\qquad L=4\cdot10^{20}.
```

An assignment $`u\mapsto v`$ of a permutation forbids the two rectangles
```math
N^+(u)\times N^+(v),\qquad N^-(u)\times N^-(v)
```
within the unassigned rows and columns. This accounts for every arc with one assigned end. We keep the assignments free of collisions on arcs with both ends assigned.

We use [Jandhyala, Lemma 4](https://hexagonmath.org/pdf/2612.06178v1#page=3). Suppose the unassigned rows and columns are partitioned into corresponding parts of equal sizes at least $`rn`$, with $`rn\ge10`$. Inside the corresponding products there are at most $`fn`$ forbidden cells in each row or column. If both remaining induced digraphs have maximum total degree at most $`dn`$, one can finish within those products provided
```math
2f/r+8d/r^2\lt 1/10.
```
This is the local lemma for independent uniform bijections on the parts. Its proof uses only the stated parameters and the bound $`2n`$ on the arc count. Our uses have $`d=\delta`$ or $`10^{-11}`$.

### Selecting partners

Let $`D_0`$ be $`D`$ or an induced subdigraph obtained by removing at most four vertices already assigned among themselves. Let $`H`$ be the vertices of degree greater than $`\delta n`$ in $`D_0`$, called hubs. Put $`j=|H|\le L`$ and $`R=D_0-H`$. Degrees at hubs in this section are in $`D_0`$.

Each hub $`i`$ receives assignments
```math
y_i\mapsto i\mapsto x_i.
```
We take either all $`2j`$ partners distinct or transpositions $`x_i=y_i`$ with distinct partners for distinct hubs. Candidates lie in $`R`$. We will specify pools for each choice which take care of the arcs between hubs and partners. In $`R`$ demand that all selected partners be independent.

Here are the bounds for three applications. The minimum pool size is after excluding large degrees and any case-specific exclusions. A pool of at least $`2j`$ vertices isolated in $`R`$ may always replace a listed pool. The number $`M`$ bounds the degree in $`D_0`$ of each partner.
```math
\begin{array}{c|ccc}
 & M & \lambda & \text{minimum pool size}
\\\mathrm{A}&4&10^{-3}&10^{-14} n
\\\mathrm{B}&10^8&10^{-3}&4\cdot10^{-8} n
\\\mathrm{C}&10^5&10^{-7}&0.005 n
\end{array}
```

First select partners for hubs of degree above $`\lambda n`$, requiring that their closed neighborhoods in $`R`$ be disjoint. There are at most $`8/\lambda`$ such choices. Call the union of their open neighborhoods $`X`$. For the other choices, keep the entire closed neighborhood of a new partner disjoint from those first closed neighborhoods. At every vertex $`v`$ of $`R`$ record the sum of degrees of the later hubs for which $`v`$ is adjacent in $`R`$ to the selected partner. Count a hub twice if two of its partners contribute. The total of these sums is at most $`8Mn`$. Avoid choosing a partner adjacent in $`R`$ to a vertex where the sum already reaches $`\lambda n`$. At the end every such sum is at most $`2\lambda n`$.

For clarity set $`s=8M/\lambda`$, so $`|X|\le s`$. The previously chosen partners and their neighbors rule out at most $`2L(M+1)`$ candidates. Avoiding neighbors of $`X`$ and of the vertices at the sum threshold rules out at most $`2s\delta n`$ more, since there are at most $`s`$ threshold vertices. The same estimate suffices when the first choices are still in progress. The excluded counts divided by $`n`$ are below $`10^{-15}`$, $`2\cdot10^{-8}`$ and $`10^{-6}`$ in A, B and C, respectively. For a pool of isolated vertices only earlier choices matter. Thus the selection is possible.

### Resolving the largest restrictions

For a row or column outside $`X`$, the hub assignments forbid at most $`2\lambda n+jM`$ positions. Indeed an incidence with a partner contributes at most its hub degree, and an incidence with a hub contributes at most $`M`$. At a vertex of $`X`$ just one partner contributes. The corresponding large restriction on a row comes from a neighbor of $`y_i`$ in $`R`$, on a column from a neighbor of $`x_i`$. For a single arc it excludes the relevant signed neighborhood of $`i`$. For a double it excludes both neighborhoods. All hub incidences together still exclude at most $`jM`$ other positions.

We give the details for completing these exceptional rows and columns. In the case of distinct partners, at most $`s`$ positions, counting rows and columns together, need this treatment. In the symmetric case we use at most $`s`$ transpositions. It suffices that each affected position has at least $`\eta n`$ possible partners after the initial restrictions, with the following parameters.
```math
\begin{array}{c|ccc}
 & \eta & M' & s
\\\mathrm{A}&9\cdot10^{-16}&10^{17}&32000
\\\mathrm{B}&0.005&10^8&8\cdot10^{11}
\\\mathrm{C}&0.005&10^5&8\cdot10^{12}
\end{array}
```

For each such position choose a fresh vertex of degree at most $`M'`$ in $`D_0`$. Avoid all hubs and initial partners, $`X`$ and its neighbors in $`R`$, and previous fresh vertices and their neighbors in $`R`$. In addition to the initial restrictions these discard at most
```math
4n/M'+3L+s(1+\delta n)+s(1+M')\lt \eta n.
```
The previous display holds in each line at $`n\ge10^{40}`$. The new choices cannot collide with one another. Adjacent exceptional vertices go to independent partners, and these partners are nonadjacent to the exceptional vertices. The transpose assignment for a column works the same way. When we make transpositions, all previously forbidden cells are symmetric.

Every remaining row and column gains at most $`s(\delta n+M')`$ forbidden cells, since each choice has one endpoint of degree at most $`\delta n`$ and the other of degree at most $`M'`$. The only remaining restrictions from the hub assignments themselves are bounded by $`2\lambda n+jM`$. Together these bounds are less than $`0.003n`$ in A and B, and less than $`4\cdot10^{-7}n`$ in C. The fraction of vertices assigned in all these steps is less than $`10^{-12}`$ on each side.

For A and B we start with $`D_0=D`$. If the assignments on the hubs are internally good and the exceptional positions have the specified numbers of choices, the completion lemma now applies with one part, $`r=1/2`$, $`f=0.003`$, $`d=\delta`$. In C we shall also have initial restrictions from the deleted vertices and will use several parts.

## 2. Two directions with room

Assume every vertex misses at least $`10^{-8}n`$ neighbors in each direction. We use A with distinct partners. The exact checks on hub incidences are that no indices $`i,k`$ have
```math
i\to y_k\ \text{ and }\ x_i\to k,\qquad
\text{or}\qquad y_k\to i\ \text{ and }\ k\to x_i. \tag{1}
```
Arcs between hubs are sent between independent partners. The two patterns above cover all other potential internal collisions. They are impossible when all the partners meet the hubs in just one common direction. For an exceptional row or column a single arc to its partner leaves at least $`10^{-8}n-3j-jM`$ choices. A double is also harmless if its hub has at least $`10^{-15}n`$ nonneighbors, which leaves at least $`10^{-15}n-3j-jM`$ choices. Both bounds exceed the requirement in A. Call a vertex with fewer than $`10^{-15}n`$ nonneighbors close.

### A two-color choice for paths

A path through a vertex $`v`$ of $`R`$ means here that its entire incidence is $`a\to v\to b`$ for hubs $`a,b`$, allowing $`a=b`$. Give hubs bits $`c(i)\in\{0,1\}`$. If two complementary ordered bit patterns of $`(c(a),c(b))`$ each occur on at least $`2j`$ such paths, choose partners using just these patterns. Let $`t`$ be the common sum modulo two of the bits of either pattern. Choose $`x_i`$ with starting bit $`c(i)`$, and $`y_k`$ with starting bit $`1+c(k)+t`$ modulo two. Then the first forbidden configuration in (1) would imply $`c(k)=c(i)+t`$ and $`c(i)=1+c(k)+t`$. The second would imply $`c(k)=c(i)`$ and $`c(i)=1+c(k)`$. Thus neither occurs. These vertices are isolated in $`R`$.

Suppose $`j\ge1`$, there are $`m\ge32j`$ paths, and every hub misses at least $`8j`$ paths as starting vertex and at least $`8j`$ as ending vertex. Such a bit assignment exists. Give the hubs independent fair bits. With probability at least one half, both colors account for at least $`4j`$ starts. Indeed if a hub accounts for at least $`4j`$, the opposite color has at least half the remaining starts with probability at least one half by symmetry. Otherwise the count for color zero has variance at most $`jm`$, so the probability of failure is at most $`jm/(m/2-4j)^2\lt 1/2`$. This holds for ends as well. Both failures include the constant coloring, so their union has probability strictly below one. For a successful coloring the two-by-two table of patterns has all its row and column sums at least $`4j`$. The entries of size at least $`2j`$ meet every row and column, hence contain a complementary pair.

### Counting the candidates

If $`H`$ is empty, use the completion lemma directly. For each nonhub let its cost be the number of its incidences with hubs plus half its degree in $`R`$. Their total is at most $`2n-4`$. If $`u`$ vertices have cost below two, those with cost above two have total excess at most $`2u+2j`$, number at most $`4u+4j`$ and total cost at most $`10u+10j`$, by half-integrality.

First suppose there is no close vertex. If at least $`10^{-11}n`$ nonhubs have at most one hub incidence, at least a fifth of this number less $`j`$ have cost at most two. Indeed all $`u`$ are in this group and at most $`4u+4j`$ can have cost above two. Choose those of cost at most two, restricting to a common direction at the hubs. Vertices with no such incidence fit either direction. The resulting pool has degree at most four and size greater than $`10^{-14}n`$. Apply A.

Otherwise fewer than $`10^{-11}n`$ vertices have cost below two. All but at most $`10^{-10}n`$ vertices have two hub incidences and no others, using the count above. If at least $`2j`$ of these have both arcs pointing in, or at least $`2j`$ have both pointing out, this gives a pool isolated in $`R`$. Otherwise more than $`(1-2\cdot10^{-10})n`$ vertices give paths. No start or end can account for more than $`(1-10^{-8})n`$ of them. The two-color choice applies.

### A close vertex

For a vertex $`h`$ use the sets
```math
\begin{array}{ll}
P=\{v:h\to v,\ v\not\to h\}, & Q=\{v:v\to h,\ h\not\to v\},
\\B=\{v:h\leftrightarrow v\}, & Z=\{v:v\text{ nonadjacent to }h\},
\end{array}
```
all excluding $`h`$. Denote the sizes by $`p,q,b,z`$ respectively, and put $`F=D-h`$. We have
```math
b\le z+1,\qquad m(F)\le p+q+2z-2=n-3-b+z. \tag{2}
```
The first inequality uses $`d_D(h)\le n`$. Now let $`h`$ be close, so $`z\lt 10^{-15}n`$, $`h\in H`$ and $`p,q>9\cdot10^{-9}n`$.

First take $`\Delta(F)\le10^{-11}n`$ for total degree. Let $`t`$ count the vertices of $`P\cup Q`$ incident to no double in $`F`$. There are at least $`p+q-t`$ arcs in doubles. If $`t\ge z`$, the number of single arcs is at most $`3t-2`$, so $`t\ge1`$ and one of these $`t`$ vertices, say $`v`$, has degree at most five in $`F`$. Swap $`h,v`$. The arc between them reverses. Each neighbor of $`v`$ in $`F`$ needs its image and preimage outside one signed neighborhood of $`h`$, so has at least $`10^{-8}n-12`$ choices accounting for both directions of the swap. Transpose each with a different vertex of degree at most $`10^{10}`$ in $`F`$, avoiding $`h,v`$, all the neighbors being treated, their neighbors and the closed neighborhoods of preceding choices. At most
```math
4n/10^{10}+2+5(1+10^{-11}n)+5(1+10^{10})
```
vertices are excluded, so this succeeds. The independent new partners ensure no collisions. The first swap imposes no further restrictions, and the remaining forbidden count per position is at most $`5(10^{-11}n+10^{10})`$. Use one part with $`r=1/2,f=0.003,d=10^{-11}`$.

If $`t\lt z`$, consider the ordinary undirected graph of doubles in $`F`$. The sum of its degrees in excess of one at nonisolated vertices is less than $`3z`$, by (2). At most $`6z`$ of its incidences are therefore at vertices of degree at least two. The number of single arcs in $`F`$ is less than $`3z`$, so these touch fewer than $`6z`$ vertices. Together with the at most $`2z+1`$ vertices outside $`P\cup Q`$, this excludes fewer than $`20z+2`$ edges of the graph of doubles from being isolated edges on $`P\cup Q`$ with no other incident arcs. There are at least $`(p+q-t)/2`$ edges, so take such a pair $`v,w`$ and $`z_0\in Z`$. Transpose $`h,v`$ and $`w,z_0`$. The double maps to the absent pair $`h,z_0`$ and the arcs at $`h`$ meeting $`v,w`$ are safe. There are no restrictions left since $`v,w`$ have no outside neighbors. Complete as before.

Suppose instead $`\Delta(F)>10^{-11}n`$. If at least $`10^{-13}n`$ nonhubs have one hub incidence and residual degree at most two with no residual double, take the larger direction class and apply A. Otherwise discard these candidates, all nonhubs of cost above two, and all nonhubs in $`Z\cup B`$. Every nonhub of cost less than two is either in $`Z`$ or among the candidates. The discarded total cost is thus below $`2\cdot10^{-12}n`$. Each remaining nonhub has one incidence at $`h`$, together with either a residual double or one incidence at a different hub.

Take $`g`$ of degree above $`10^{-11}n`$ in $`F`$. This is another hub. At most $`2j`$ arcs at $`g`$ meet hubs, so more than $`7\cdot10^{-12}n`$ of the remaining nonhubs have two hub incidences. Among all remaining vertices of that kind, a common inward or outward direction on at least $`2j`$ suffices as before. If at least $`2j`$ paths start at $`h`$ and at least $`2j`$ end there, give $`h`$ bit zero and all other hubs bit one. This works by (1) and the two-color construction.

In the remaining case reverse the graph if needed so fewer than $`2j`$ paths end at $`h`$. More than $`2j`$ start there. Use two paths starting at $`h`$ for $`x_h,y_h`$. For every other hub use vertices of $`Q`$ with a residual double and just one hub incidence, at $`h`$. There are more than $`8\cdot10^{-9}n`$ such candidates. They force at least $`8\cdot10^{-9}n`$ nonneighbors at every other hub, so their residual doubles are allowed. For (1), a partner of $`h`$ receives from $`h`$ and sends only to a different hub. All other partners send to $`h`$ and receive from no hub. These incidences preclude both forbidden patterns. This completes A.

## 3. A nearly full direction

After reversal suppose $`h`$ has fewer than $`10^{-8}n`$ missing outneighbors. Use (2) at $`h`$ and put
```math
K=Q\cup Z,\quad k=q+z\lt 10^{-8}n,\quad S=P\cup Q\cup Z.
```
In particular $`p\ge n-2-2k`$ and $`b+q\le k+1`$.

If some $`g`$ has fewer than $`0.01n`$ missing inneighbors, the total degree bound gives $`g\ne h`$. Apply [Jandhyala, Section 5.1, pages 8–10](https://hexagonmath.org/pdf/2612.06178v1#page=8) for distinct centers. We specify the numerical hypothesis used here. On the vertices other than the centers, take $`A`$ missing an arc from $`h`$ and $`C`$ missing an arc to $`g`$. The sum of the arc count off the centers, the reverse incidences into $`h`$ and out of $`g`$ there, and the arcs between centers is at most $`|A|+|C|`$ by subtracting the two forward stars. Thus at least $`n-2-3(|A|+|C|)>0.9n`$ vertices have exactly the two arcs from $`h`$ and into $`g`$. These are the two inputs to that argument. Its local tests and the counting that follows Lemma 9 use the budget inequality just given. Its exchanges require distinct ordinary partners for the remaining exceptional vertices on either side of the permutation, supplied by this majority. No degree threshold or degree gap from the other sections is used.

Henceforth every vertex misses at least $`0.01n`$ inneighbors. For the rest of the proof, degrees and arcs away from $`h`$ refer to $`F`$ unless indicated otherwise.

If $`P`$ contains at least $`10^{-7}n`$ sinks of $`F`$, they are also sinks of $`D`$. At most $`4\cdot10^{-8}n`$ vertices have degree above $`10^8`$ in $`D`$. Use B, transposing each hub with a remaining nonhub sink in $`P`$. Since all partners are sinks the assignments are internally good. An exceptional position needs to avoid one inneighborhood and at most $`jM`$ other positions. More than $`0.005n`$ choices remain. Thus B applies.

Otherwise define
```math
E=\sum_{v\in S}(d_F^+(v)-1)_++\sum_{v\in B}d_F^+(v).
```
For $`s_0`$ the number of sinks in $`S`$, (2) yields
```math
E\le z-2+s_0\lt 1.3\cdot10^{-7}n. \tag{3}
```
Indeed $`s_0\lt 10^{-7}n+k`$. Any set of $`a`$ vertices sends at most $`a+E`$ arcs, and vertices of outdegree at least two together send at most $`2E`$ arcs.

### Three possible initial assignments

We adapt [Jandhyala, Section 6](https://hexagonmath.org/pdf/2612.06178v1#page=11), using the total degree bound to simplify the last cases. Call $`u\in P`$ suitable if its outdegree is one, its total degree is at most $`10^8`$, and each of its inneighbors in $`F`$ has outdegree one. Write $`a`$ for its successor. We show that any one of the following suffices.

1. There is a sink $`u\in S`$ with indegree at most $`0.6n`$. Transpose $`h,u`$.
2. Some $`t\in K`$ has indegree between $`10^{-4}n`$ and $`0.49n`$ inclusive. Choose a suitable $`u`$ sending to $`t`$ with $`t\not\to u`$. Transpose $`h,u`$ and fix $`t`$.
3. There is $`t\in K`$ of indegree below $`10^{-4}n`$, and a suitable $`u`$ such that $`t\not\to u`$, the pair $`a,t`$ is not doubled, and $`a\to u`$ is allowed only for $`t\in Z`$. Transpose $`h,u`$ and transpose $`a,t`$, fixing the latter vertex if they coincide.

For 2, the number of incoming arcs at $`t`$ excluded by the restrictions on $`u`$ is at most $`k+E+2E+2E+4n/10^8+1+E`$. This counts senders outside $`P`$, arcs from multiple senders, single senders reached by multiple senders, vertices of high degree and outneighbors of $`t`$. It is less than $`10^{-4}n`$.

These assignments pack their vertices. In 1 there is no double since $`u\in S`$. In 2 the arc to $`t`$ maps into the gap at $`h`$ and a possible arc $`t\to h`$ maps to a missing arc. In 3 the arc $`u\to a`$ maps to $`h\to t`$, absent. A reverse arc $`a\to u`$ maps to $`t\to h`$, absent when needed. The other incidences of $`h`$ with $`a,t`$ are safe since $`t\not\to u`$ and $`a`$ is the sole successor of $`u`$ in $`F`$. A single arc on $`a,t`$ reverses.

Remove the assigned vertices to obtain $`D_0`$, and restrict all the following sets to its vertices. Isolate a symmetric set $`\Gamma`$ of forbidden positions, including the transpose of each rectangle.
```math
\begin{array}{c|ccc}
 & I&T&\Gamma\text{ before transposing}
\\1& N_F^-(u)& B\cup Q & I\times T
\\2& N_F^-(t)& I & I\times I
\\3& N_F^-(t)& N_F^-(a)& I\times T
\end{array}
```
In 2 and 3 the other restrictions come from $`N_F^-(u)`$ against $`B\cup Q`$ and the outgoing neighborhoods of $`a,t`$ against one another, with $`a=t`$ in 2. Since $`u`$ is suitable, these extra restrictions occupy at most
```math
10^8+k+1+2+E
```
cells in any row or column. In 1 there are no extra restrictions.

We now use C on $`D_0`$. Transpose each hub with a nonhub partner outside all of the following sets.

* Exclude $`I`$, and in 1 also $`T`$. In 3 exclude $`T`$ for any hub belonging to $`I`$.
* Exclude $`B\cup Q`$, $`N_F^-(u)`$, and in 2 and 3 all outneighbors of $`a,t`$.
* Exclude every outneighbor in $`F`$ of a hub or of a vertex of $`I`$, and in 1 every outneighbor of $`T`$.

The first exclusions leave at least $`0.009n`$ choices. In 1 use $`|I|\le0.6n`$ and $`|T|\le k+1`$. In 2 use $`|I|\le0.49n`$, and in 3 use $`|I|\lt 10^{-4}n`$ and the missing inneighbors of $`a`$. The exclusion of $`N_F^-(u)`$ is already included in the first line in 1. In the last line $`I`$ sends at most $`E`$ arcs to remaining vertices, since each member already sends to a removed vertex. The hubs send at most $`j+E`$ arcs, and $`T`$ in 1 sends at most $`k+1+E`$. Thus even after excluding the other sets, the hubs and degrees above $`10^5`$, well over $`0.005n`$ choices remain.

These transpositions respect all initial restrictions. No hub sends to any partner and the partners are independent, proving internal compatibility. Only exceptional positions at inneighbors of partners can lose many choices in the hub step. Such an unassigned vertex lies outside $`I`$ and in 1 also outside $`T`$. Its additional exclusions from $`\Gamma`$ thus have size at most $`10^{-4}n`$ in 3 and zero otherwise. Avoiding its hub's inneighborhood leaves at least $`0.01n`$ before the other exclusions. The bound on the extra restrictions and the $`jM`$ contribution from hub incidences leave more than $`0.005n`$ choices. Apply C, treating $`\Gamma`$ as forbidden throughout. Outside $`\Gamma`$ the final number of forbidden cells per row or column is below $`10^{-6}n`$.

Restrict the sets once more to the vertices still unassigned. We describe corresponding parts avoiding $`\Gamma`$, each of size at least $`m_0=\lceil10^{-4}n\rceil`$.

* In 2 enlarge $`I`$ to size $`\max(|I|,m_0)`$ and take a disjoint set of that same size. Exchange the two sets and send the rest to itself. The remainder has size above $`0.01n`$.
* In 1 and 3 we have $`|I\cap T|\le m_0`$ and at least $`0.009n`$ vertices outside $`I\cup T`$. Enlarge $`I\cap T`$ with outside vertices to size $`m_0`$ and exchange this set with $`m_0`$ other outside vertices. Add $`m_0`$ fresh outside vertices to $`I\setminus T`$ and send this part to itself. The remainder, also sent to itself, misses $`I`$ and has size at least $`m_0`$.

The completion lemma with $`r=10^{-4}, f=10^{-6}, d=\delta`$ proves all three claims.

### Finding an assignment

Suppose none of 1–3 applies. At most one vertex of $`S`$ can be a sink, by (2). If there is one, say $`g`$, its indegree exceeds $`0.6n`$. Pick $`t\in K\setminus\{g\}`$, possible since $`k\ge2`$. Its indegree is below $`0.49n`$ by the remaining budget and hence below $`10^{-4}n`$ by 2. There is a suitable $`u`$ sending to $`g`$ with $`t\not\to u`$, by the same exclusion count as for 2. Since $`g`$ is a sink this gives 3.

There is thus no sink in $`S`$, so $`z\ge2`$ and $`E\le z-2`$. Call a vertex of $`Z`$ large if its indegree exceeds $`0.49n`$. There are at most two large vertices, and the rest have indegree below $`10^{-4}n`$.

Suppose first there are two large vertices $`t,g`$ in order of increasing indegree. Call a vertex pure if it belongs to $`P`$, has indegree zero in $`F`$, and sends exactly one arc, to $`t`$ or $`g`$. Fewer than $`0.021n`$ arcs of $`F`$ have another head. Apart from $`h,t,g`$ fewer than $`0.05n`$ vertices are not pure. Indeed we exclude the vertices outside $`P`$, the multiple senders, and the two ends of every arc with another head. Each of $`t,g`$ receives more than $`0.43n`$ arcs from pure vertices by (3).

If the indegree of $`t`$ exceeds $`(n-1)/2`$, at least $`n`$ arcs enter the two large vertices. By (2) at most $`z-3`$ arcs have other heads. Thus $`z\ge3`$ and some other vertex of $`Z`$ has indegree zero. Use it in 3, with a pure sender that it misses. Such a sender exists by (3).

Otherwise choose a pure $`u`$ sending to $`t`$, transpose $`h,u`$ and fix $`t`$. The other inneighbors $`I`$ of $`t`$ number at most $`(n-3)/2`$. On the remaining $`n-3`$ vertices, transpose each nonpure vertex of $`I`$ with a different pure vertex outside $`I`$, and each nonpure vertex outside $`I`$ with a different pure vertex of $`I`$. The two large classes guarantee room. Match the rest of $`I`$ by transpositions into the remaining complement and fix all others. No arc entering $`t`$ survives since $`I`$ misses its image and $`h`$ does not send to $`t`$. An arc of $`F`$ with head other than $`t`$ has nonpure head which goes to a vertex of indegree zero in $`F`$. Here the head cannot be $`u`$ and the tail cannot be $`u`$, whose only arc in $`F`$ ends at $`t`$. The arcs at $`h`$ are safe because $`u`$ is pure, $`t`$ is fixed and $`h,t`$ are nonadjacent.

Finally suppose there is at most one large vertex. More than $`0.999n`$ vertices $`u\in P`$ are suitable and receive no arc from $`Z`$. Indeed from $`p`$ we discard at most $`4n/10^8+4E+z+E`$ by (3). For every such $`u`$, failure of 3 forces its successor $`a`$ to be distinct from and doubled to every small member of $`Z`$, where small means not large. There must be a large vertex, since $`d_F^+(a)\le1+E\le z-1`$. With one large vertex, each successor sends at least $`z-1`$ arcs. For $`z\ge3`$ this uses all $`z-2`$ available excess in (3), so there is only one possible successor. For $`z=2`$, the unique small vertex has just one outgoing arc, which must go to that successor. In either case the common successor has indegree above $`0.999n`$, contradicting the missing inneighborhood assumption. This proves the theorem.
