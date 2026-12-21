# The sharp exponent for the incident-edge condition

**Theorem.** In a simple graph with $`n`$ vertices and $`m`$ edges, set $`d=m/n`$. If $`d\ge32\sqrt n`$, there is a bipartite subgraph with at least

```math
\frac{d^5}{64(d^3+2304n^2)}
```

edges in which every two distinct edges lie on a common simple cycle of length at most eight, and any two incident edges lie on one of length at most six. All the cycles use only edges of this subgraph.

Consequently the quadratic guarantee for **strong** eight-cycle connectivity holds for exactly the fixed exponents $`0\lt\beta\le1/3`$ among $`0\lt\beta\lt1`$, where $`m=\lceil n^{2-\beta}\rceil`$. Indeed, in this range $`d^3\ge n^2`$, so the bound is at least $`d^2/147520`$ for large $`n`$. Taking the floor instead affects only the constant. For every larger exponent the [ordinary obstruction](polynomial.md) already rules out the guarantee. This does not determine whether the strong and ordinary optimal orders agree below the quadratic scale.

## Why one more vertex matters

[Fox and Sudakov, Theorem 1.2](https://people.math.ethz.ch/~sudakovb/cycle-connected.pdf) proved the strong assertion for $`\beta\lt1/5`$. [Li, Section 2](https://arxiv.org/abs/2606.06522v1) reached $`1/3`$ for ordinary connectivity by selecting a set of anchors with many common neighbors in pairs. We use that idea. The difficulty for the strong assertion is at the vertex $`w`$ adjacent to the entire right side. Two edges there may use opposite ends of a path of length six after $`w`$ is deleted.

We first keep a large set of right vertices that all have a good pair with a single right vertex $`z`$. Then we include $`z`$ among the anchors and keep **all** eligible left vertices, including ones with just two neighbors. This gives paths of length at most four between right vertices after deleting $`w`$, even with one further left vertex forbidden. A bound on the maximum number of bad partners after pruning suffices for the anchor selection.

## 1. Routing inside the retained graph

Let the right side be $`B`$, the left side $`\{w\}\cup P`$, and suppose the following statements hold.

* The vertex $`w`$ is adjacent to all of $`B`$.
* Each $`u\in P`$ has at least two neighbors and at least one neighbor in $`S\subseteq B`$.
* There is a $`z\in S`$ such that every $`b\in B\setminus\{z\}`$ has at least two common neighbors with $`z`$ in $`P`$.
* Any two distinct members of $`S`$ have a common neighbor in $`P`$.

First, between two distinct right vertices there is a path of length at most four avoiding $`w`$ and any one prescribed member of $`P`$. Join each endpoint to $`z`$ by a two-edge path through a permitted common neighbor, using the empty path at $`z`$. If both paths use the same left vertex, go directly through it.

For two incident edges at $`w`$, this closes a cycle of length at most six. At a vertex of $`P`$, use a square through $`w`$. At a right vertex $`a`$, if one of the two left endpoints is $`w`$, use a second neighbor of the other endpoint to form a square. Otherwise choose a neighbor other than $`a`$ at each left endpoint. If these neighbors coincide they give a square, and if distinct join them through $`w`$ for a six-cycle.

Consider disjoint edges $`wa,vb`$ with $`v\in P`$. If $`a`$ is adjacent to $`v`$, use the square through $`a,v,b,w`$. Otherwise take $`c\in N(v)\setminus\{b\}`$. Starting at $`a`$, take a path of length at most four to $`b`$ avoiding $`w,v`$, and stop at the **first** visit to $`\{b,c\}`$. Traverse the two-edge path with endpoints $`b,c`$ through $`v`$ and return to $`a`$ through $`w`$. Stopping at the first visit makes this cycle simple. Its length is at most eight.

Finally consider disjoint edges $`ua,vb`$ with $`u,v\in P`$.

* If $`v`$ is adjacent to $`a`$, close $`u,a,v,b`$ by the edge $`bu`$ if present. Otherwise choose a second neighbor $`c`$ of $`u`$ other than $`a`$ and close the path via $`w,c`$. This gives a six-cycle. Interchanging the two edges covers the other cross edge.
* If there is no cross edge but $`u,v`$ share a neighbor $`c`$, use $`u,a,w,b,v,c,u`$.
* If $`N(u)`$ and $`N(v)`$ are disjoint, take $`s\in S\cap N(u)`$ and $`t\in S\cap N(v)`$. Take a two-edge path through $`u`$ with endpoint $`s`$ containing $`ua`$. If $`s=a`$, its other endpoint may be any second neighbor of $`u`$. Do the same at $`v`$ with $`t`$ and $`vb`$. Join $`s,t`$ through a common neighbor in $`P`$. It is neither $`u`$ nor $`v`$ by disjointness. Join the other two endpoints through $`w`$. These four two-edge paths form a simple eight-cycle.

This proves the routing assertion.

## 2. Pruning the bad pairs

Put $`D=d/2`$. Take a nonempty subgraph maximizing the ratio of edges to vertices. It has minimum degree at least $`d`$, since otherwise deleting a vertex of smaller degree would increase the ratio. Take a maximum cut of that graph. Each vertex has at least half its incident edges across the cut, so we have a bipartite graph $`J`$ of minimum degree at least $`D`$ on $`N\le n`$ vertices. Write its parts as $`A,B_0`$ with $`|A|\ge N/2`$.

Call two distinct right vertices bad partners if they have fewer than three common neighbors in $`J`$. For each $`w\in A`$ count the unordered bad pairs contained in $`N_J(w)`$. The sum is at most $`2\binom{|B_0|}{2}\le N^2`$, so choose $`w`$ with at most $`2N`$ such pairs. In its neighborhood discard vertices with more than

```math
\Delta=\lceil 8N/D\rceil
```

bad partners there. At most $`4N/\Delta\le D/2`$ vertices are discarded. Choose any remaining vertex $`z`$ and discard its remaining bad partners. The surviving right set $`B`$ contains $`z`$ and satisfies

```math
|B|\ge D/2-\Delta\ge 3D/8.
```

Indeed $`D\le N`$, $`\Delta\le9N/D`$ and $`D^2\ge256N`$. The graph $`R`$ of bad pairs on $`B`$ has maximum degree at most $`\Delta`$, with $`z`$ isolated.

For $`u\in A\setminus\{w\}`$ let $`X_u=N_J(u)\cap B`$ and put $`L=\lceil D^2/(32N)\rceil\ge 8`$. Each right vertex has at least $`D-1`$ neighbors besides $`w`$. Hence

```math
\sum_{u:\,|X_u|\ge L} |X_u|
 \ge |B|(D-1)-D^2/32
 \ge D^2/4.
```

Here the discarded left vertices each contribute strictly less than $`D^2/(32N)`$, and $`D\ge4`$.

## 3. Selecting anchors and keeping their witnesses

Sample each vertex of $`B`$ independently with probability $`1/(L+\Delta)`$. Keep only sampled vertices with no sampled neighbor in $`R`$, and adjoin $`z`$. The resulting set $`S`$ is independent in $`R`$.

For each $`u`$ with $`|X_u|\ge L`$, fix any $`L`$-element subset of $`X_u`$. For a specified member of this subset to be sampled while all other members and its bad partners are unsampled, at most $`L-1+\Delta`$ exclusions are needed. These events for different specified members are disjoint. Thus, writing $`h=L+\Delta`$,

```math
\Pr(S\cap X_u\ne\varnothing)
 \ge \frac Lh (1-1/h)^{h-1}
 \ge \frac{L}{4(L+\Delta)}
 \ge \frac{D^3}{4(D^3+288N^2)}.
```

The second inequality follows from $`(1+1/(h-1))^{h-1}\le e`$. The last uses $`L\ge D^2/(32N)`$ and $`\Delta\le9N/D`$.

Choose an outcome attaining at least the expected total weight $`|X_u|`$ of the hit sets of size at least $`L`$. Now let

```math
P=\{u\in A\setminus\{w\}: |X_u|\ge2,\ X_u\cap S\ne\varnothing\}.
```

Keep precisely the edges of $`J`$ between $`P\cup\{w\}`$ and $`B`$. For each pair $`z,b`$ with $`b\ne z`$ in $`B`$, and for every distinct pair in $`S`$, there are at least three common neighbors in $`J`$. Every one besides $`w`$ belongs to $`P`$, since it sees both members of the pair and one is an anchor. All the hypotheses of Section 1 follow. The number of edges is at least

```math
\frac{D^2}{4}\frac{D^3}{4(D^3+288N^2)}
 \ge \frac{d^5}{64(d^3+2304n^2)}.
```

This proves the theorem.

## Scope, sources and checks

The [original 1984 question, Section 3](https://users.renyi.hu/~p_erdos/1984-09.pdf#page=6) concerns the effect of a shorter witness for incident edges. The exact assertion here is the eight-cycle **quadratic threshold**. [Fox and Sudakov](https://doi.org/10.1016/j.jctb.2007.12.003) already handle small positive exponents with the incident-edge condition. Credit for the ordinary endpoint and the anchor method belongs to [Eric Li](https://arxiv.org/abs/2606.06522v1). The present proof uses a separate degree trimming step, a universal partner among the anchors and a new routing argument.

To see why the extra argument is needed, in the setting of Li's Lemma 2.6 use right vertices $`b,s,t,c`$, a universal left vertex $`w`$, two left vertices with respective neighborhoods $`\{b,s\}`$ and $`\{t,c\}`$, and a hundred further left vertices each with neighborhood $`\{s,t\}`$. The anchors $`s,t`$ have ample connectors. Yet after removing $`w`$ the distance from $`b`$ to $`c`$ is six, so $`wb,wc`$ require an eight-cycle. This example concerns the hypotheses of that routing lemma alone. It does not contradict the lemma or assert that the large graph in Li's theorem must produce this configuration.

For the [incident-edge claim](https://github.com/1337isnot1337/solved-conjectures/issues/1391#issuecomment-7637498169) I refreshed the search on 11 December 2026. The [1992 paper](https://doi.org/10.1016/0012-365X(92)90680-E) is described by Fox and Sudakov on p. 1057 in the fixed-density setting. [Gao and Zhao](https://arxiv.org/abs/2610.34307v1) address other lengths. The [Erdős 584 forum](https://www.erdosproblems.com/forum/thread/584), unrestricted objections and [JSP-000473 formalization](https://github.com/Drag0ndddd1118/jsp-000473-formalization) do not give this threshold for internal incident witnesses. I checked both branch catalogues and issue and PR records, the primary sources, current arXiv versions, indexed author pages, forward citations, DOI deposits, public proof projects, formal libraries and the AI catalogues used for the ordinary result. Semantic Scholar returned the two recent papers for the 2008 article. Some OpenAlex lookups were rate-limited and large trees were truncated. This bounded search did not find a previous proof.

The [routing checker](strong.py) enumerates right sides of sizes two through five and up to five left vertices besides $`w`$. It labels the anchors first with $`z`$ first among them and sorts the remaining left neighborhoods as a multiset. It tests 67,835 qualifying anchor configurations, sharing the cycle test across identical row lists. For each pair of edges it looks for an eligible cycle contained in the graph among all simple cycles of the complete bipartite host. It also detects the failed six-cycle test in the four-right-vertex example with just one connector. These finite checks do not establish the counting or probability estimates.

[`EightCycle.strong`](../../lean/Conjectures/EightCycleStrong.lean) proves the finite bound above for every positive n. The [selection argument](../../lean/Conjectures/EightCycleSelection.lean) averages over vertex orders, keeping a vertex if it precedes each of its bad partners. [`EightCycle.incident_threshold`](../../lean/Conjectures/EightCycleThreshold.lean) gives the exponent classification with the edge count rounded up. See the [Lean checks](audit.md#lean-checks).
