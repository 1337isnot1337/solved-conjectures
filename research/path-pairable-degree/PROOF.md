# The least possible maximum degree of a path-pairable graph

A simple undirected graph on an even number of vertices is **path-pairable** if every pairing of all its vertices can be realized by pairwise edge-disjoint paths joining the paired vertices. Paths may share vertices. Let $`\Delta_{\min}(n)`$ denote the smallest maximum degree of such a graph of order $`n`$.

**Theorem.** As $`n`$ tends to infinity through even integers,

```math
\Delta_{\min}(n)=(1+o(1))\frac{\log n}{\log\log n}.
```

Equivalently at the level of the leading exponent, the maximum order $`f(k)`$ at maximum degree $`k`$ satisfies $`\log f(k)\sim k\log k`$.

[Faudree, Gyárfás and Lehel, Theorem 4 and the problem following it](https://users.renyi.hu/~gyarfas/Cikkek/91_FaudreeGyarfasLehel_PathPairableGraphs.pdf#page=11) give the lower bound on degree and ask about $`f(k)`$. The sharpness conjecture is stated in [Győri, Mezei and Mészáros, p. 1](https://arxiv.org/pdf/1606.06826#page=1) and [Mészáros, p. 744](https://www.dmgt.uz.zgora.pl/publish/pdf.php?doi=1888#page=2). All logarithms here are natural.

## 1. Plan and parameters

Write

```math
D=\frac{\log n}{\log\log n},\quad u=\log D,\quad
\delta=u^{-2},\quad k_0=\lceil 20\delta n\rceil .
```

We construct two simple graphs on the same $`n`$ vertices.

* The first has maximum degree at most $`(1+o(1))D`$. For every pairing, it routes all but at most $`k_0`$ pairs.
* The second has maximum degree $`o(D)`$. It routes **every** matching of at most $`k_0`$ pairs.

A relabelling makes their edge sets disjoint. All vertices, including the internal vertices of both networks, are terminals.

The main graph changes one coordinate of a word at each stage. Routing a pair through two fixed words would give the adversary too much control over which edges must be used. We give each terminal short lists of possible words at the entrance and exit. A uniform estimate on the two lists against all assignments of costs to the resources lets us choose routes **after** seeing the pairing. The number of coordinates is asymptotic to $`D`$, without a second pass through those coordinates. The second graph can afford a second pass because it serves few pairs.

Here are two elementary tools used below.

1. A bipartite multigraph of maximum degree at most $`b`$ has a proper edge coloring with $`b`$ colors. Equalize the sizes of the parts using isolated vertices, then fill deficits with edges, allowing repetitions, until it is $`b`$-regular. A positive regular degree gives Hall's condition by counting edges. Repeatedly remove perfect matchings.
2. Given a target product $`P`$ and integer $`Q`$, take $`d=\lceil\log P/\log Q\rceil`$ and $`R=P^{1/d}`$. Starting with $`d`$ copies of $`\lfloor R\rfloor`$, round factors up one at a time to $`\lceil R\rceil`$ until the product is at least $`P`$. It is at most $`P(1+1/\lfloor R\rfloor)`$, and every factor is at most $`Q`$. In both applications $`P=n/u^{O(1)}`$ up to constant factors and $`\log Q\sim u`$. Hence $`d\sim D`$ and $`0\le\log(Q/R)\le(\log Q)/d`$. In particular the factors are all $`(1-o(1))Q`$.

## 2. The main network

Set

```math
b=\lceil u^{20}\rceil,\qquad
r=\lfloor D/u^{30}\rfloor,\qquad
Q=\left\lceil\frac{D}{2b}\left(1+\frac{100\log u}{u}\right)\right\rceil,
\qquad P=\frac{(1+8/u)n}{2b^2}.
```

All statements below are for sufficiently large $`n`$. Use tool 2 to choose $`d`$ factors $`q_1,\ldots,q_d`$. Let $`\mathcal W=\prod_{i=1}^d [q_i]`$ be the word space, of size $`W=\prod_i q_i`$. In particular

```math
P\le W=P(1+o(1/u)),\qquad
d=D\left(1+(21+o(1))\frac{\log u}{u}\right).
\tag{1}
```

Indeed $`\log\log n=u+\log u+o(1)`$ by the definition of $`D`$, while $`\log Q=u-20\log u-\log 2+o(1)`$. The relative error in replacing any $`q_i`$ by $`Q`$ is $`O(u/D+1/Q)=o(1/u)`$.

Make the following disjoint groups of vertices, each of size $`b`$. The members of a group are numbered from 1 through $`b`$.

* For each word $`w`$, make an entrance group $`I(w)`$, a penultimate group $`T(w)`$ and an exit group $`O(w)`$.
* At stage $`i`$, make one group $`S_i(w_{-i})`$ for each word with position $`i`$ omitted. There are $`W/q_i`$ such groups.

For each $`w`$ put a complete bipartite graph between each consecutive pair in

```math
I(w),\ S_1(w_{-1}),\ \ldots,\ S_d(w_{-d}),\ T(w),\ O(w).
```

Call such a connection a bundle. Within a transition between two successive stages the two group names recover the full word, since the two omitted positions are different. Thus different bundles use disjoint sets of edges. An internal stage vertex has degree $`2bq_i`$ and the other vertices have degree at most $`2b`$.

There is room for these groups. Their vertex count is

```math
bW\left(3+\sum_{i=1}^d\frac{1}{q_i}\right)
=n\left(1-(79+o(1))\frac{\log u}{u}\right)\lt n
\tag{2}
```

by (1). Add isolated vertices up to $`n`$. At this point the maximum degree is at most $`2bQ=(1+o(1))D`$.

### Routing through the groups

An entrance port is a vertex of some $`I(x)`$ and an exit port a vertex of some $`O(y)`$. Given a choice of both ports, use word $`x`$ at the entrance and replace its coordinates by those of $`y`$ in order. After $`j`$ replacements the bundle is indexed by

```math
(y_1,\ldots,y_j,x_{j+1},\ldots,x_d).
```

Here $`j=0`$ denotes entrance to stage 1 and $`j=d`$ denotes stage $`d`$ to $`T`$. The last step goes from $`T(y)`$ to $`O(y)`$. The route is specified at group level, with the individual entrance and exit vertices already fixed.

**Capacity rule.** It suffices that each port is used at most $`b`$ times and each of the $`(d+1)W`$ bundles indexed by $`j=0,\ldots,d`$ is used at most $`b^2`$ times. We call the individual ports and these bundles the resources. The final $`T`$ to $`O`$ bundle at each word is automatically used at most $`b^2`$ times.

To prove the rule, process stages from left to right. For a group at stage $`i`$, the actual preceding vertex of each visit is known. No preceding vertex sends more than $`b`$ visits into this group, initially by the port bound. For each outgoing bundle of this group, split its visits into at most $`b`$ batches of size at most $`b`$. Make a bipartite multigraph with one edge per visit, joining its preceding vertex to its outgoing batch. By tool 1, color the edges properly in $`b`$ colors and use the colors as the vertices visited within the group. No incoming edge is repeated. Each of these vertices sends at most one visit per batch, hence at most $`b`$ to any one next group. This proves the induction invariant. At each $`T(y)`$ color once more using the preceding vertices on one side and the specified exit vertices on the other. Both degrees are at most $`b`$. This resolves both last transitions with no repeated edge.

## 3. Giving the terminals choices

Let $`\mathcal I,\mathcal O`$ be the sets of entrance and exit ports, each of size $`bW`$. Give each vertex $`v`$ two lists $`X_v,Y_v`$, each of length $`r`$. Sample all entries independently with replacement, uniformly from $`\mathcal I`$ and $`\mathcal O`$ respectively. The lists designate potential access edges. Some vertices will be excluded from the main routing.

### A uniform two-list estimate

Consider any fixed family $`\mathcal H`$ of functions $`h:\mathcal I\times\mathcal O\to[0,1]`$ with

```math
\log|\mathcal H|=o(\delta^3rn).
\tag{3}
```

Write $`\bar h`$ for the mean over independent uniform ports. With probability tending to one, for **every** $`h\in\mathcal H`$ and every oriented matching of any subset of the vertices, all but at most $`3\lceil\delta n\rceil`$ pairs $`(v,w)`$ satisfy

```math
\frac1{r^2}\sum_{a\in X_v}\sum_{c\in Y_w}h(a,c)
\le\bar h+3\delta.
\tag{4}
```

List entries are counted with multiplicity.

Fix $`h`$, expose just the entrance lists and set $`g(c)={\mathbb E}_{a} h(a,c)`$. For any $`v`$, call a port $`c`$ bad for $`v`$ if the average of $`h(a,c)`$ over $`X_v`$ exceeds $`g(c)+\delta`$. By Hoeffding's inequality the expected fraction of such ports is at most $`e^{-2\delta^2r}`$. Call $`v`$ exceptional at the entrance if that fraction exceeds $`e^{-\delta^2r}`$. By Markov's inequality its probability of being exceptional is at most $`e^{-\delta^2r}`$. Independence across $`v`$ bounds the probability of at least $`s=\lceil\delta n\rceil`$ exceptional vertices by $`2^n e^{-s\delta^2r}`$.

We must also account for exit lists whose average of $`g`$ exceeds $`\bar h+\delta`$. The same argument directly by Hoeffding bounds the probability of at least $`s`$ such lists by $`2^n e^{-2s\delta^2r}`$.

Now condition on the entrance lists. For a nonexceptional $`v`$ and fixed $`w`$, the probability that more than a $`\delta`$ fraction of $`Y_w`$ is bad for $`v`$ is at most

```math
2^r \exp(-\delta^3r^2)\le \exp(-\delta^3r^2/2).
```

For any prescribed matching of $`s`$ such pairs these events are conditionally independent since their exit lists are distinct. The probability that there exists such a matching is at most $`n^{2s}\exp(-s\delta^3r^2/2)`$. Here $`\delta^3r^2/\log n\to\infty`$. All three probability bounds remain negligible after multiplying by $`|\mathcal H|`$, by (3). Outside these events the excess in (4) is at most $`3\delta`$, from the entrance average, the exit average and the bad fraction. The union of the three kinds of exceptions has size at most $`3s`$ pairs in any matching.

### Prices and access edges

Give resource $`i`$ any price $`p_i\ge0`$. Write $`\mathcal R(a,c)`$ for the $`d+3`$ resources of the route with ports $`a,c`$, namely its two ports and its $`d+1`$ indexed bundles. Define

```math
h_p(a,c)=\min\left(1,\sum_{i\in\mathcal R(a,c)}p_i\right).
```

Truncating all prices at one leaves this function unchanged. Round those prices down to a mesh of step $`\delta/(d+3)`$. Each function value goes down by at most $`\delta`$. For these rounded functions

```math
\log|\mathcal H|
\le ((d+1)W+2bW)\log(2+(d+3)/\delta)
=O(nD/u^{39})=o(\delta^3rn),
```

since $`W=O(n/u^{40})`$, $`\log d\sim u`$ and $`\delta^3r\sim D/u^{36}`$. Thus (4) holds simultaneously for all price functions with $`4\delta`$ in place of $`3\delta`$, by comparison with the rounded functions.

To keep degrees small, exclude any terminal with a list entry at a port occurring over $`D/u`$ times among all lists. Conditional on any one entry, the number of other occurrences of its port is binomial with mean at most $`nr/(bW)=O(D/u^{10})`$. The binomial upper tail bound gives probability at most $`\exp(-cD/u)`$ of exclusion due to that entry, for an absolute $`c>0`$. Thus the expected number excluded is at most $`2nr\exp(-cD/u)=o(\delta n)`$. With high probability at most $`\delta n`$ are excluded this way. Fix lists with this property and the simultaneous price estimate.

Additionally exclude all vertices of the groups $`I,O,T,S_1`$. By (1) these total $`O(n/b+n/D)=o(\delta n)`$. The combined excluded set has size at most $`2\delta n`$. For every other vertex join it to its listed ports by single edges, ignoring repetitions. The exclusions prevent loops and coincidences with the network edges, since the only neighbors of ports so far are in $`S_1`$ or $`T`$. Added degrees are at most $`2r`$ at ordinary vertices and at most $`D/u`$ at ports. Both are $`o(D)`$. The maximum degree bound is preserved. Access edges for different endpoints of any matching are automatically distinct.

## 4. Choosing the routes

Take any pairing of the $`n`$ vertices. Set aside pairs meeting an excluded vertex and orient the remaining $`m`$ pairs arbitrarily. For each $`e=(v,w)`$ allow all routes through ports in $`X_v\times Y_w`$. Let $`C_i`$ be the capacity of resource $`i`$, equal to $`b`$ or $`b^2`$. We claim a fractional assignment of total mass at least $`m-6\delta n`$, placing at most one unit on the routes of each pair and using each resource to load at most $`C'_i=(1-2/u)C_i`$.

For arbitrary prices, (4) with its rounding allowance gives

```math
\sum_{e=(v,w)} \min_{a\in X_v,\ c\in Y_w} h_p(a,c)
\le m\bar h_p+4\delta m+3\lceil\delta n\rceil
\le m\bar h_p+6\delta n.
\tag{5}
```

For uniform independent ports each indexed bundle is used with probability $`1/W`$, since the mixed word is uniform. Each particular port is used with probability $`1/(bW)`$. Thus the probability for any resource $`i`$ is $`C_i/(b^2W)`$. By $`m\le n/2`$ and (1),

```math
m\bar h_p\le\frac{m}{b^2W}\sum_i C_i p_i
\le\sum_i C'_i p_i.
\tag{6}
```

To see the claim, maximize the sum of nonnegative route variables under the stated pair and resource constraints. In the dual, once the nonnegative resource prices are fixed, the least nonnegative price for pair $`e`$ is one minus its minimum clipped route cost. Indeed the pair price plus the sum of resource prices must be at least one on every route. The dual objective is therefore at least $`m-6\delta n`$ by (5) and (6). Finite linear programming duality proves the claim.

Independently for each pair choose a route with the probabilities supplied by its variables, choosing no route with the remaining probability. Discard every chosen route using a resource with load exceeding its original capacity. Conditional on one pair choosing a given route, the number of other visits to any resource on it is a sum of independent indicators of mean at most $`(1-2/u)C_i`$. To overload that resource requires at least $`C_i`$ other visits. A Chernoff bound gives probability at most $`\exp(-c' C_i/u^2)`$ with some absolute $`c'>0`$. The chance of discarding this route is at most

```math
(d+3)\exp(-c'b/u^2)=o(\delta).
```

Some outcome therefore keeps at least $`m-7\delta n`$ pairs. Apply the capacity rule and add the access edges. Even when a terminal is also used as an internal vertex, erasing closed portions of the resulting walks yields paths without any new edge use. Including the pairs initially set aside, at most $`9\delta n\le k_0`$ remain. This proves the assertion about the main graph.

## 5. A reserve graph for every small matching

We construct a simple graph on $`n`$ vertices of maximum degree $`o(D)`$ that routes every matching of size at most $`k_0`$.

### A recursive network

Use tool 2 with target $`8k_0`$ and maximum factor $`Q'=\lceil D/\sqrt u\rceil`$. Write the product as $`M=\prod_{i=1}^{l}t_i`$, where $`M=(8+o(1))k_0`$, $`l\sim D`$ and $`t_i\sim Q'`$ uniformly. We use the [Beneš recursion](https://doi.org/10.1002/j.1538-7305.1964.tb04103.x). Here are the details to specify both vertex and edge costs.

Use distinct input and output vertices for every word of this product. Make internal layers with omitted positions in order

```math
1,2,\ldots,l-1,l,l-1,\ldots,2,1.
```

Each occurrence of $`i`$ gives a new layer with one vertex per word omitting coordinate $`i`$. Join consecutive layers by one edge for each full word, between the vertices it names, including the input and output transitions. There are no parallel edges since consecutive omitted positions are distinct. The maximum degree is at most $`2Q'`$. The vertex count, including ports, is

```math
2M+O(lM/Q')=O(k_0\sqrt u)=o(n).
```

Every bijection between the input and output sets is routable. For one position all paths pass through the same central vertex on distinct edges. For more positions, form the bipartite multigraph of demands between the first and last internal layers. Both degrees are $`t_1`$. By tool 1 use a proper coloring in $`t_1`$ colors. Send each demand through the inner network whose first coordinate is its color. Each such network sees a bijection on the shorter words because every color occurs exactly once at every outer vertex. Induction applies, with the first and last internal layers serving as the input and output vertices of each inner network. Distinct colors use disjoint edges. An injection between subsets extends to a bijection and is also routable.

### Access to the reserve

Take seven such networks on disjoint vertex sets $`V_i`$ indexed by $`i\in\mathbb Z/7\mathbb Z`$, which fit by the preceding count. A vertex in $`V_i`$ may access the networks with indices in $`i+\{1,2,4\}`$. A vertex outside all seven may access every network. Every two vertices have a common allowed network, since differences of members of $`\{1,2,4\}`$ cover all residues. No two networks have reciprocal access, since this set is disjoint from its negative. This will prevent an access edge from being used from both ends.

For each input or output port set of size $`M`$ choose $`h=\lceil 10\log u\rceil`$ maps from the entire vertex set to that set of ports. Each map has fibers of sizes $`\lfloor n/M\rfloor`$ or $`\lceil n/M\rceil`$. They can be chosen so any set of at most $`k_0`$ vertices admits distinct representatives among the corresponding port choices.

Indeed, independently for each map randomly permute the domain of a fixed balanced map. Hall's condition could fail for a set of $`a`$ vertices, $`2\le a\le k_0`$, only if every choice lands in a set of $`a-1`$ ports. For one map the probability for given sets is at most $`(2a/M)^a`$, by sampling without replacement from at most $`(a-1)\lceil n/M\rceil`$ preimages. Thus the failure probability for a port set is at most

```math
\sum_{a=2}^{k_0}\binom na\binom M{a-1}(2a/M)^{ha}
\le
\sum_{a=2}^{k_0}\left[
4e^2\frac nM (2a/M)^{h-2}
\right]^a=o(1).
```

Here $`\binom M{a-1}\le\binom Ma`$, $`2a/M\le1/4`$, $`n/M=O(u^2)`$ and the bracket tends uniformly to zero. Singletons have choices. Fix successful maps for the fourteen port sets.

Join each vertex by edges to its designated ports in each allowed network, suppressing repetitions. These edges have no loops, are external to the network they enter, and cannot occur in opposite roles by the nonreciprocal access rule. The maximum degree of the reserve graph is at most

```math
2Q'+14h+h\lceil n/M\rceil=o(D).
```

For any matching of at most $`k_0`$ pairs, orient it arbitrarily and assign each pair to a common allowed network. Within each network choose distinct input representatives for the starts and distinct output representatives for the ends. Route the resulting partial bijection by the recursion. The access edges are distinct, even if terminals in one network are used in paths through another network. Erase cycles as needed.

## 6. Putting the graphs together

One can relabel the reserve graph to avoid all edges of the main graph. Here is the elementary packing argument. Among relabellings minimize the number of common edges. If $`xy`$ is a common edge, choose $`z\ne x,y`$ for which

```math
N_{\rm main}(x)\cap N_{\rm res}(z)
=N_{\rm res}(x)\cap N_{\rm main}(z)=\varnothing.
```

At most $`2+2\Delta_{\rm main}\Delta_{\rm res}=o(n)`$ vertices are forbidden. Exchange $`x,z`$ in the reserve graph. The pair $`xz`$ is unchanged, no new common edge appears, and the overlap at $`xy`$ is removed. This contradicts minimality.

The union is simple of maximum degree at most $`(1+o(1))D`$. For every pairing, Section 4 leaves at most $`k_0`$ pairs, which Section 5 then serves using only disjoint reserve edges. This gives the upper bound for every sufficiently large even $`n`$.

For completeness the lower bound also follows by pairing distant vertices. In a graph of maximum degree $`\Delta\ge 2`$ a ball of radius $`s`$ has at most $`2\Delta^s`$ vertices. Take $`s=\lfloor\log(n/4)/\log\Delta\rfloor`$. The graph joining vertices at distance greater than $`s`$ has minimum degree at least $`n/2`$, so it has a perfect matching, for instance by Dirac's theorem. Its routing requires at least $`n(s+1)/2`$ edges. Hence $`\Delta\ge s+1`$ and $`\Delta\log\Delta\ge\log(n/4)`$, giving $`\Delta\ge(1-o(1))D`$.

Finally the same lower bound gives $`\log f(k)\le k\log k+O(1)`$. For every fixed $`0\lt\epsilon\lt1`$, take the largest even integer at most $`\exp((1-\epsilon)k\log k)`$. The construction there has maximum degree below $`k`$ for large $`k`$. If equality of the degree parameter is required, add edges incident to one vertex until its degree reaches $`k`$, stopping earlier if another vertex reaches it. This preserves path-pairability. Letting $`\epsilon`$ tend to zero proves the claim about $`f(k)`$.
