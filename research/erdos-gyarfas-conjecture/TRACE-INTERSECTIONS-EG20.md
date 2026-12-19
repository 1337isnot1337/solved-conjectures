# Testing dyadic cycle claims by intersections of paths and closed walks

Working note for [Erdős 64](https://github.com/1337isnot1337/solved-conjectures/issues/296), 12 December 2026. See the [audit](EXTERNAL-CLAIMS-EG20.md) for the failure of the proposed trace argument and the [source register](EG20-SOURCES.md) for overlap. All host graphs here are finite, undirected and simple. The criteria apply without a regularity hypothesis. I do not know that every graph of minimum degree three satisfies them.

## A first-moment test that counts connected pieces of intersection

Let $x,y$ be distinct. For a simple path $P$ from $x$ to $y$ of length at least two let $P^-$ be the path after removing $x,y$ and their incident edges, retaining even an isolated vertex. For distributions on such paths of respective lengths $a,b$, write $p_v,q_v$ and $p_e,q_e$ for the marginal probabilities that the two interior paths contain vertex $v$ or unoriented edge $e$.

**Path test.** If

```math
\sum_v p_vq_v-\sum_e p_eq_e\lt 1,
```

then there is a simple cycle of length $a+b$.

Indeed, for independent samples the left side is the expected number of vertices minus the expected number of edges of the intersection of the interior paths. This is a forest, so the expression is its expected number of components. It can fall below one only if some pair has disjoint interiors. This applies in particular to two independent samples from the same half-length distribution at a dyadic target. A long common subpath is charged just once. The test requires actual paths. Independent samples from a measure on arbitrary walks need not have this property.

## An exact zero test on a closed walk

Let $W$ be a cyclically nonbacktracking closed walk of length $L$. Write $n_v$ for the number of visits to $v$ in cyclic order and $m_e$ for the number of traversals of an unoriented edge $e$. At a position $i$ write $v_i$ for the current vertex and $T_i$ for the unordered pair of incident edges used by the walk there. For ordered positions set

```math
K(i,j)=\mathbf 1_{v_i=v_j}
\left(1-\tfrac12\lvert T_i\cap T_j\rvert\right).
```

**Lemma 1.** The integer

```math
D(W)=\sum_v\binom{n_v}{2}-\sum_e\binom{m_e}{2}
    =\sum_{0\le i\lt j\lt L}K(i,j)
```

is nonnegative. It is zero precisely when $W$ is a repetition of one simple cycle, including a single traversal. In particular, if $L$ is a power of two and $D(W)=0$, the host has a simple dyadic cycle.

**Proof.** Each pair of traversals of the same edge contributes one pair of visits using this edge at each of its two ends. Nonbacktracking makes the visits at either end distinct. Thus the subtracted half-intersections count each edge pair exactly once. All summands are nonnegative. If all vanish, at each visited vertex all visits have the same incident pair, so the support is connected and 2-regular. A nonbacktracking walk on it follows one direction. Conversely, a repeated traversal has identical turns at every visit to a given vertex. The supporting cycle length divides $L$ and is at least three. This proves the last assertion.

The distinction between a cycle and a proper power matters. For example, the twice-traversed square has $D=0$ at length eight. At length eight on a graph already known to have no square, zero would force a simple 8-cycle.

## An exact second-moment formula below three times girth

**Lemma 2.** If the girth is $g$ and $`L\lt3g`$, then $`D(W)\le2`$.

**Proof.** Every positive segment between two equal vertices has length at least $g$. To see this, take a shortest positive subsegment with equal endpoints. Loops and immediate reversals are excluded, so it is a simple cycle. Hence no vertex occurs three times. Suppose the support is not a cycle, the other case following from Lemma 1.

Form the graph on twice-visited vertices with exactly the edges traversed twice. The multiplicity of an edge cannot exceed the number of visits at either endpoint. The new graph has maximum degree two, since two visits supply four incidences. If it contained a cycle, the repeated edges would consume all incidences of its vertices and the whole support would be this cycle. Therefore its components are paths, possibly singletons. Their number is $D(W)$. Each such path occurs as two contiguous copies in the walk, possibly in opposite directions. Indeed at an internal vertex both visits use both repeated edges, and an endpoint with one repeated edge uses it at both visits.

Two different components have their two occurrences alternating in cyclic order. Otherwise take one vertex $u$ of the first and one $v$ of the second. After rotation, the walk is the concatenation of a positive closed segment at $u$, a segment $P$ to $v$, a positive closed segment at $v$, and a segment $Q$ to $u$. The two closed segments use at least $2g$ steps. Thus $P$ and $Q$ together have fewer than $g$ steps. Their union is a forest, so the nonbacktracking segments follow the same path in reverse directions. This connects $u,v$ by repeated edges, a contradiction.

Suppose there are $d\ge2$ components. Pairwise alternation forces the component sequence to be two copies of the same cyclic order. For example, cut at the two occurrences of the first component. Each other component occurs once in either arc and a reversal of any pair's relative order would contradict alternation. For each of the $d$ consecutive pairs in this order, use the two intervening gaps of the walk, one from each copy of the order. Their interiors consist of singly visited vertices. Connect their endpoints inside each of the two repeated paths, using the empty subpath when the endpoints coincide. This forms a simple cycle. The sole possible degeneracy would be two identical one-edge gaps, which would be a repeated edge and merge the components. Summing over the $d$ cycles uses each gap once and each repeated path at most twice, so $`dg\le L\lt3g`$. This proves the bound.

For **any** nonnegative weighting of rooted closed walks of this kind, the weighted sum on cycle supports is consequently

```math
Z-\tfrac32 M_1+\tfrac12 M_2,\qquad
Z=\sum_W w(W),\qquad M_j=\sum_W w(W)D(W)^j.
```

Indeed $`(D-1)(D-2)/2`$ is the zero indicator on the three possible values. With unit weights, the sum on cycle supports is $`\sum_{b\mid L}2b\,C_b`$, where $C_b$ counts unoriented simple cycles. This extends the automatic simplicity for $`L\lt 2g`$ to a correction using two moments. The first-moment lower bound $`Z-M_1`$ always holds, with no girth restriction.


## Evaluating the correction with a transition matrix

Let $P$ be a finite nonnegative matrix whose states each specify a turn $`(u,v,w)`$ of the host, meaning that $u,v,w$ are distinct and consecutive vertices of a two-edge path. A positive transition can only go from $`(u,v,w)`$ to $`(v,w,z)`$. Multiple states may specify one turn. In particular this is compatible with storing longer path histories. Let $K(a,b)$ be the kernel of Lemma 1 on the turns of states $a,b$. Weight a cyclic state sequence by the product of its transition entries, counting rooted sequences. Then

```math
Z=\mathop{\mathrm{tr}}P^L,\qquad
M_1=\frac{L}{2}\sum_{d=1}^{L-1}\sum_{a,b}
K(a,b)(P^d)_{ab}(P^{L-d})_{ba}.
```

Indeed, rotating a closed state sequence is weight-preserving and cutting at two positions leaves the two indicated matrix powers. The factor $1/2$ removes ordering of the cuts. An analogous expression evaluates $M_2$. Sum over two ordered pairs of distinct positions, allowing the pairs to overlap each other, and divide by four. At the two to four different positions thus marked, sum over the chosen states. Multiply the two kernel values by the product of entries of the matrix powers for the cyclic gaps between consecutive distinct marks. This follows by cutting at the marks.

For $`L=2^k`$, $`k\ge2`$, the inequality $`M_1\lt Z`$ certifies a dyadic cycle in the projection. If all shorter dyadic lengths are absent it certifies a simple $L$-cycle. This explicitly charges the error in using a positive trace alone. With all turns and all permitted entries one, each projected cyclically nonbacktracking walk has one state representation for its fixed starting position.

## Suppressing conflicting turns in a cyclic random walk

Here is a sufficient condition for the matrix method using short returns and mixing. It still applies when the sum of the probabilities of individual conflicts exceeds one. The converse gives necessary constraints on **every** such transition process in a hypothetical counterexample.

Suppose $P$ is stochastic and irreducible with stationary law $`\pi`$ and period $p$. Let $C_c$ denote its cyclic classes, with subscripts taken modulo $p$, ordered so transitions advance one class. Write $`\pi_c`$ for the conditional stationary distribution on $C_c$, equal to $`p\pi`$ on that class. For some positive integer $t$ and $`0\le\varepsilon\lt1`$ assume the entrywise estimate

```math
(1-\varepsilon)\pi_{c+t}(b)
\le (P^t)_{ab}
\le(1+\varepsilon)\pi_{c+t}(b)
\quad(a\in C_c,\ b\in C_{c+t}).
```

The same inequalities hold at every time at least $t$ with the corresponding terminal class, by averaging the last $t$ steps. Put $`A=(1+\varepsilon)^2/(1-\varepsilon)`$.
Let $F(a,b)$ indicate that two states have the same central vertex and **different unordered turns** there, equivalently $`K(a,b)>0`$. Define

```math
H=\sum_{a,b}\pi(a)\pi(b)F(a,b),\qquad
R=\sum_{d=1}^{2t-1}\sum_{a,b}\pi(a)(P^d)_{ab}F(a,b).
```

Thus $H$ compares independent stationary states and $R$ counts conflicts at short positive offsets along a single stationary trajectory.

**Theorem 3.** For any integer $`L\ge4t`$ divisible by $p$, if

```math
16tp(2AR+A^2LH)\le1,
```

the graph contains a simple cycle whose length divides $L$. For a dyadic $L$ this supplies the target. If $F$ is instead the indicator of any equality of central vertices, including equal turns, the conclusion strengthens to a simple cycle of length exactly $L$.

**Proof.** Use the probability law on closed state sequences of length $L$ proportional to their product weights, with position zero in $C_0$. Its normalizer is at least $`1-\varepsilon`$ by the diagonal estimate. On the circle of positions, let $B_{ij}$ be the conflict event at unordered pair $i,j$. Join two events if some position of one is at circular distance less than $t$ from some position of the other. The following bounds $b_{ij}$ hold even conditional on any fixed states outside the open radius-$`t`$ neighbourhoods of $i,j$, whenever that conditioning has positive probability.

* If the shorter circular distance is $`d\lt2t`$, order the pair so $j=i+d$ modulo $L$. The two neighbourhoods form one arc of interior positions. Conditional on the states $x,y$ at its boundaries $i-t,j+t$, the joint probability for $a,b$ is

```math
\frac{(P^t)_{xa}(P^d)_{ab}(P^t)_{by}}{(P^{2t+d})_{xy}}
\le A\pi_{i}(a)(P^d)_{ab}.
```

  Use $b_{ij}$ equal to the sum of this upper bound over conflicting $a,b$.

* At distance at least $2t$, the two interiors are disjoint, possibly sharing fixed boundary states. They are conditionally independent since the product of transition weights splits at the boundaries. A single interior centre $a$ has conditional probability at most $`A\pi_i(a)`$ by the same calculation with the two $t$-step pieces. Use

```math
b_{ij}=A^2\sum_{a,b}\pi_i(a)\pi_j(b)F(a,b).
```

The short-distance argument includes $d=2t-1$, when the two interiors are contiguous. The diagonal case of a single interval running once around the circle also obeys the same bridge formula.

For fixed $i$ the sum of the short-distance bounds is at most $2ApR$, by $`\pi_c\le p\pi`$ and treating the two orientations separately. Summing the long-distance bounds costs at most $`A^2pLH`$ since $`\sum_{j=0}^{L-1}\pi_j=L\pi`$. Thus $`Q=\max_i\sum_{j\ne i}b_{ij}\le1/(16t)`$.

For completeness, the local lemma here uses only conditioning on avoidance of non-neighbours. This conditioning is a mixture of exterior assignments, so each such conditional probability is at most its $b_{ij}$. Put $`x_{ij}=2b_{ij}`$. The sum of $x$ over neighbours of any event is at most $`2(4t-2)Q\le1/2`$. The product of one minus those $x$ values is therefore at least one half. By induction on the number of events conditioned away, each conditional probability given avoidance of any other events is at most its $x$ value. Indeed first condition away the non-neighbours. Avoiding the remaining neighbours costs a denominator bounded below by the product of their one-minus-$`x`$ factors, by the induction hypothesis applied successively. This also proves positivity of every conditioning event by the chain rule, starting with the empty condition. The probability of avoiding all conflicts is positive.

The projection of such a sequence is a closed nonbacktracking walk of zero defect, so Lemma 1 applies. Under the stronger conflict definition it visits distinct vertices before closing. This proves the theorem.

**Consequence.** If the period is a power of two and the host avoids all simple dyadic cycles, the least power of two at least $`\max(4t,p)`$ violates the displayed criterion. For example, for $p=1$ or $p=2$ the necessary inequality is

```math
16tp(2AR+8A^2tH)>1.
```

There is an obstruction even to applying this to every good expander. A graph with a long core in which all cycle lengths are divisible by three and small blocks attached by bridges can have a rapidly mixing walk with frequent returns near those blocks. Suppressing all such returns can leave a period divisible by three. See [the expander amplification](https://github.com/thatnealpatel/proofs/blob/afa799f87b988ef63afd469bfe66a9ae2bda07fb/Documents/erdos64-expander-amplification.md) for a concrete version of this issue. The common-endpoint path test, the moment identities and the local lemma do not give a general construction of a transition process meeting the hypotheses.


## Two comparisons

The [finite checker](verify_eg20_traces.py) independently enumerates simple cycles and cyclically nonbacktracking walks, and computes the trace and first correction by cutting matrix powers. For the triangle expansion of Petersen at length eight, all 480 rooted walks have defect one. For four internally disjoint paths of lengths 3, 3, 3 and 7 between the same two vertices, the girth is six. At length 16 there are 192 rooted walks of defect one and 192 of defect two, with none on cycle supports. Thus even below three times the girth the quadratic term can be needed for the exact formula.

The local lemma can succeed when the first-moment test fails by a large factor. Here is an explicit test of its range. Use vertices $`(c,w)`$ with phase $c$ modulo four and binary word $w$ of length $r$. From each vertex move forward one phase and shift the word left, appending a fair independent bit. Take the underlying undirected graph. The phase makes every forward trajectory nonbacktracking. Use consecutive triples as turn states. Their period is four and $`t=r+2`$ steps give exact mixing in the terminal phase, since the new turn reads $r+2$ fresh bits. This also proves irreducibility.

For the stronger conflict indicator (any repeated vertex), $`H=1/(4\cdot2^r)`$. In stationarity at each positive lag divisible by four the two words agree with probability $`2^{-r}`$. For lag $`d\lt r`$ the $r+d$ bits must be periodic with period $d$, leaving just $d$ free bits. This gives $`R=\lfloor(2t-1)/4\rfloor\,2^{-r}`$. For example take $r=30$ and $`L=2^{20}`$. The criterion holds even for this stronger indicator.

On the other hand a closed sequence of this length with phase fixed is a uniform cyclic binary string. For any pair of different positions in the same phase, rotate so that the shorter separation comes first. The two windows of $r+1$ bits fit in one linear segment of length at most $L$. Equality of middle words has probability $`2^{-r}`$, and equality of incoming, respectively outgoing, edges has probability $`2^{-r-1}`$. The phase prevents reversal of the edge. Consequently the average defect is

```math
\frac L2 (L/4-1)2^{-r-1}>63.
```

This example compares the tests on a sparse graph. It is not an extremal claim about the host, which already has short cycles.
