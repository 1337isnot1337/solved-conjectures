# Retaining a prescribed Sidon set in a cyclic three-basis

This is a finite extension theorem toward [simultaneous minimality](README.md). The [earlier cyclic model](cyclic.md) gives long intervals of ordinary triple sums but does not retain a specified prefix. Here the priority is to retain the prefix. The [ordinary extension](interval.md) separately handles the interval and prefix together.

## Statement

Let $`E`$ be any finite Sidon set of integers containing zero. Sidon means that all unordered pair sums, including doubles, are distinct. Let $`q=t^2`$ for an odd prime power $`t`$ of characteristic at least seven, and put

```math
M=q^4+q^3+q^2+q+1,\qquad G=\mathbb Z/M\mathbb Z .
```

**Theorem.** For all sufficiently large such $`q`$ there is a Sidon set $`A\subset G`$ with the following properties.

* $`E\bmod M\subseteq A`$, $`|A|=\Theta(M^{3/8})`$ and $`3A=G`$.
* Every zero sum of four nonzero members of $`A`$ uses only members of $`E\bmod M`$.
* Each nonzero member of $`A`$ belongs to a zero sum of three nonzero members.

The added residues can avoid any fixed finite set of integers outside $`E`$. Repetitions are allowed. In particular if $`0\notin4(E\setminus\{0\})`$ in the integers, deleting zero loses the residue zero from the four-term sumset. A designated member $`b`$ of an arbitrary finite Sidon set can be translated to zero. Translating back then protects $`4b`$ modulo $`M`$ from new representations avoiding $`b`$.

The ingredients are the [projective labels](labels.md) and the [oriented graph](triangles.md). We give the probabilistic and additive steps here.

## Preparing the prefix

Enlarge $`E`$ to a fixed finite Sidon set $`K`$ of integers so that every nonzero member is in a zero-sum triple of nonzero members. If $`e\ne0`$ lacks such a triple, add $`u,-e-u`$ with $`u`$ a sufficiently large positive integer. Their sum $`-e`$ cannot be an old pair sum, since $`-e`$ is not an old element by uniqueness at $`0+0`$. In other collisions compare the coefficients of $`u`$. Equal nonzero coefficients give only identical unordered pairs. This proves the Sidon assertion. In a zero sum of four nonzero members involving the new pair, coefficient balance forces one copy of each or two copies of each. The first would require an old representation of $`e`$ by two nonzero members and the second would require $`2e=0`$. Both are impossible. The new members are themselves in the required triple. Iterate finitely, avoiding the fixed excluded integers.

We will first embed $`\lambda K`$ in $`G`$ where $`\lambda`$ is a unit, then multiply the entire answer by its inverse. All equalities with at most four terms on either side from $`K`$ reduce faithfully for large $`M`$.

## Labelling the graph

Choose the graph from the [graph lemma](triangles.md) and a uniform random bijection from its vertices to $`\mathbb P^1(\mathbb F_q)`$. Write $`[v]`$ for the label at $`v`$. The value of the directed edge $`v\to w`$ will be $`[v]-[w]`$. Temporarily use either direction on an edge. Independently choose a uniform unit $`\lambda`$ modulo $`M`$. Put

```math
B=\{-\lambda k:k\in K\setminus\{0\}\}.
```

We establish several properties of the random choices with probability tending to one. In particular they will hold together.

### Avoiding short mixed equations

For every fixed nonzero integer $`d`$, the chance that $`\lambda d`$ hits any given residue is at most $`|d|/\varphi(M)=O_d(q^{-4+o(1)})`$. Here $`\varphi(M)=M^{1-o(1)}`$ follows directly from its product formula, bounding each factor for sufficiently large primes below by $`p^{-\varepsilon}`$ for any fixed $`\varepsilon\gt0`$.

Thus, for every nonzero signed sum $`d`$ of at most four elements of $`K`$, and also for every fixed nonzero excluded integer, $`\lambda d`$ is not short and is not a sum of at most two directed edges in either direction. Indeed there are $`O(q^2)`$ short values and $`O(q^3)`$ edge sums to avoid.

Call three directed edges summing to any $`g\in B`$ a constraint. With high probability each constraint uses three vertex-disjoint nonspecial triangles. There are $`O(q^{3/2})`$ triangles, with $`O(\sqrt q)`$ at any vertex. Hence $`O(q^{7/2})`$ ordered triples have intersecting triangles, counting repetitions. Those with a special triangle number $`O(q^{7/2}\log q)`$. Each triple gives only boundedly many possible sums. Apply the same unit estimate, conditioning on the labelling.

### No triangle in two constraints

Now condition only on the unit, assuming the members of $`B`$ are nonshort. A label tuple is an ordered solution of the equation in the [label estimates](labels.md), with the three pairs matched to form directed edges. There are $`O(q^2)`$ such tuples per target. The probability that three disjoint pairs are all edges is $`O(q^{-3/2})`$, by exposing a uniform permutation and the maximum degree bound. All counts below are uniform in the unit. We only have to consider constraints on three vertex-disjoint nonspecial triangles.

Two tuples with no common labels cannot share a triangle. For one shared label there are $`O(q^3)`$ pairs of tuples by the one-label estimate. The two edges meeting at that label must be in the same triangle to cause an overlap. The probability is $`O(q^{-3/2})`$ for those three vertices to occupy a triangle and $`O(q^{-2})`$ for the four remaining disjoint edges, conditionally. The expected number of overlaps of this kind tends to zero.

For two or three shared labels there are $`O(q^2)`$ pairs of tuples by the two-label estimate. The union of the matchings has at least five distinct edges and is a forest, since an alternating cycle would require four shared vertices. The probability of realizing this forest is $`O(q^{-5/2})`$, by exposing each tree from a root.

For four or more shared labels the overlap estimate leaves just $`O(q)`$ possible first tuples except for the sign coincidences. Even realizing such a first tuple has total probability $`O(q^{-1/2})`$. Opposite signs throughout are impossible since $`K`$ has no pair of opposite nonzero members. With the same signs throughout, different matchings on the same labels would give an alternating four-cycle or six-cycle. A four-cycle on nonspecial edges is impossible in the base graph. There are $`O(q^3)`$ six-cycles, by choosing alternate vertices and using uniqueness of common neighbors. For the $`O(q^2)`$ tuples the union bound gives $`O(q^2 q^3/q^6)=o(1)`$. Identical matchings with the same signs are the same constraint, regardless of enumeration. This proves the assertion.

### Many ways of hitting all other nonshort values

For a fixed nonshort $`g`$, consider triples of vertex-disjoint nonspecial triangles, with one directed edge specified in each, giving a sum $`g`$. Let $`Y`$ count these configurations, and let $`T`$ be the largest subfamily using disjoint sets of vertices, counting all nine vertices per configuration. We claim that, with high probability simultaneously for all nonshort $`g`$,

```math
T\ge c\sqrt q
```

for some absolute $`c\gt0`$.

There are $`\Theta(q^{9/2})`$ possible configurations before testing the labels, since only $`O(\sqrt q)`$ triangles meet a given one. Each succeeds with probability $`\Theta(q^{-4})`$ by the ordered-solution count. Thus $`\mathbb E Y=\Theta(\sqrt q)`$.

Let $`Z`$ count intersecting pairs of successful configurations. Expose the labels of all nine vertices of a first success. For a second configuration meeting this vertex set, let $`s`$ be the number of its six tested endpoints already exposed. With $`s=0,1`$ there are $`O(q^{7/2})`$ choices of the second configuration, and the conditional probability is $`O(q^{-4})`$ by the counts with zero or one prescribed label. For $`s=2,3,4,5,6`$ the respective bounds on the numbers of choices are

```math
O(q^3),\quad O(q^2),\quad O(q^{3/2}),\quad O(q^{1/2}),\quad O(1).
```

Indeed an edge with zero, one or two fixed endpoints has respectively $`O(q^{3/2}),O(q^{1/2}),O(1)`$ choices and determines its triangle. For each of these configurations the conditional probability is $`O(q^{s-6})`$ by the two-label estimate. This gives $`\mathbb E Z=O(\sqrt q)`$. Counting disjoint pairs as well gives $`\mathbb E Y^2=O(q)`$.

By the second moment inequality and Markov's inequality, with probability bounded below we have $`Y\gg\sqrt q`$ and $`Z=O(\sqrt q)`$ together. The intersection graph of the configurations has an independent set of size at least $`Y^2/(Y+2Z)`$, by taking the vertices preceding all their neighbors in a random order. It follows that $`T\ge m`$ with probability bounded below for $`m=\lfloor c_1\sqrt q\rfloor`$ and a sufficiently small absolute $`c_1\gt0`$.

For the lower tail apply [Talagrand's permutation inequality, as stated in Theorem 3.2 here](https://arxiv.org/pdf/1402.3660#page=9). A permutation with $`m`$ disjoint successes differs from every permutation in $`\mathcal A=\{T\lt m/2\}`$ in at least $`m/2`$ of the $`6m`$ tested positions of those successes. The same lower bound on the sum of these coordinates holds for every convex combination of the disagreement indicators. Its squared Euclidean norm is at least $`m/24`$. The inequality gives

```math
\Pr(\mathcal A)\Pr(T\ge m)\le \exp(-m/384).
```

This permits a union bound over the whole group.

### Other edges in constrained triangles

A prescribed parity can affect the probability of a configuration only if its three triangles are exactly those of one constraint. For $`g\notin B\cup(-B)`$, we bound how often this happens in a vertex-disjoint family.

First suppose the same undirected edges are used. If some but not all directions are reversed, the two sums or their difference determine twice the value of one directed edge. Since $`M`$ is odd and label differences between distinct points are unique, this fixes an edge. Thus only constantly many configurations in a disjoint family can be affected, as $`B`$ has bounded size. If the directions all agree or all differ then $`g\in B\cup(-B)`$.

Suppose instead some other edge of a triangle is used. Count a constraint and a second configuration on those same triangles with the new sum $`g`$. Condition on the unit as before. For each choice of three vertex-disjoint triangles and edges and directions, first testing the constraint costs probability $`O(q^{-4})`$. At least one vertex of the second set of edges has not been used by the first. After exposing all but one such vertex, its required label is determined by the sum $`g`$, giving a further factor $`O(q^{-1})`$. These bounds remain valid conditionally after exposing any bounded number of disjoint configurations. Consequently the expected number of ordered lists of twelve vertex-disjoint such occurrences for a fixed $`g`$ is at most

```math
O\big((q^{9/2}q^{-5})^{12}\big)=O(q^{-6}).
```

Summing over $`g`$ proves that no such list exists with high probability. We have proved that, simultaneously for each nonshort $`g\notin B\cup(-B)`$, a family of $`\gg\sqrt q`$ vertex-disjoint successful configurations remains after omitting the ones on full constraint triples.

## Orienting and checking the set

Fix labels and a unit with all the stated properties. For each constraint impose the parity that **an odd number** of its three edges are reversed from their indicated directions. Each is a parity prescription on three cyclic triangle bits. The disjointness just proved allows the [graph lemma](triangles.md) to be applied.

Each surviving configuration for $`g`$ has probability $`1/8`$ of receiving all its indicated directions. Indeed any two bits in one prescribed triple are independent and fair. The three bits here do not make a full prescribed triple. From a vertex-disjoint family one can select a constant fraction of independent trials since each prescribed triple meets at most three configurations of the family. The failure probability is exponentially small in $`\sqrt q`$, permitting a union bound. We may therefore require this coverage along with all the short paths in the graph lemma.

Write $`U`$ for the values of the oriented edges. Take $`A_0=U\cup\lambda K`$. Every short difference telescopes along a directed path of length at most three, and zero pads shorter representations. All other values have been covered except possibly $`B\cup(-B)`$, which are covered by $`\lambda K`$ and its pair sums. This proves $`3A_0=G`$.

For relations involving only edges, the projective uniqueness property says that a zero sum of up to four signed edge values requires balanced incoming and outgoing multiplicities at every vertex, reversing edges with negative sign. Such a list decomposes into directed cycles. There is no directed two-cycle. A directed four-cycle is forbidden by odd forward parity. An equality of two pairs, after common terms have been cancelled, would also give an even-parity four-cycle. A collision between one edge and a sum of two edges would require a noncyclic triangle. Thus $`U\cup\{0\}`$ is Sidon and $`0\notin4U`$. Each edge belongs to a cyclic triangle, as required for the three-term assertion.

Mixed equations with one or two edge terms and nonzero old contribution were excluded by the unit choice. A zero old contribution in a mixed pair equality would require either equal old terms across the equality or a pair summing to zero. The former cancels and the latter consists of zeros. In a four-term zero sum of nonzero elements, one or two edges cannot sum to zero. Finally, with three edges and a nonzero $`\lambda k`$, move terms and reverse the whole equation if needed to give $`\lambda k`$ positive sign. An all-positive zero sum or a pair equality then has respectively zero or two negative edge signs. Both are excluded by the odd reversal prescription at $`-\lambda k`$. The assertion for four old terms holds by construction of $`K`$.

Now multiply by $`\lambda^{-1}`$. The graph has $`\Theta(t^3)=\Theta(M^{3/8})`$ edges with distinct values. This proves all assertions. Taking representatives and retaining a prefix does not by itself ensure that triple sums cover an interval of ordinary integers.
