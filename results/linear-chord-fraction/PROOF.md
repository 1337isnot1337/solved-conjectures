# Large minimum degree need not force a positive fraction of chords

**Written disproof, 11 December 2026.** See [issue 1434](https://github.com/1337isnot1337/solved-conjectures/issues/1434) and the [source and scope record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/linear-chord-fraction/REVIEW.md). A [later Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/linear-chord-fraction/FORMALIZATION.md) verifies the theorem below. The author checks are separate from independent review.

**Theorem.** For every integer $d\ge1$, every real $\varepsilon\gt0$ and every integer $g_0\ge3$, there are arbitrarily large finite simple bipartite graphs of minimum degree at least $d$ and girth greater than $g_0$ in which every cycle $C$ has fewer than $\varepsilon |C|$ chords.

Here $|C|$ is the number of vertices, and a chord joins two nonconsecutive vertices of $C$. This gives a negative answer to the constant-fraction question of [Draganić and Girão](https://arxiv.org/pdf/2601.08769), raised in their introduction and Section 5. Their theorem with a polylogarithmic loss remains intact, as does the separate question about a degree threshold growing with the graph order.

### Credit and idea

[Shubham Milind Phal and Gemini](https://github.com/shubhamphal/erdos-642/blob/c5de51e822b34a7128a7620ee8d7655c32449dd3/paper/erdos_642.pdf) disproved the coefficient-one conjecture of Hamburger and Szegedy. They explicitly left the constant-fraction question open on page 2. We use their construction by adding a neighbor to every vertex on one side, their distance coloring and their random matching idea. We give all details.

The key is to keep the local sparsity radius of **the whole prefix** when choosing the size of the next piece. Given a cycle, choose a critical piece by comparing its left side with the **total length** of the cycle. All earlier pieces, including their attachment edges, are then sparse together on the vertices used. All later pieces occupy very few of the cycle's vertices. The cutting argument at the critical piece works with an arbitrarily small error per vertex. We induct on a bound for sets covered by disjoint paths, allowing arbitrary endpoints.

## 1. Joining two locally sparse graphs

Write $e_H(W)$ for the number of edges of $H$ with both endpoints in $W$. Say that $H$ is locally sparse with parameters $(a,\sigma)$ if
```math
 e_H(W)\le (1+\sigma)|W|-1
 \qquad(1\le |W|\le a).
```

**Matching lemma.** Let $H$ and $G$ be disjoint graphs with at most $L m$ vertices in total and maximum degree at most $\Delta$, both locally sparse with parameters $(\alpha m,\sigma)$. Fix a set in each graph of the same size $b\ge\theta m$, where $\alpha,\theta\gt0$. Given $\sigma'\gt\sigma\ge0$, one can join the two sets by a perfect matching and then delete a bounded number of vertices of the designated set in $G$ so that the result is locally sparse with parameters $(\beta m,\sigma')$. The positive $\beta$ and deletion bound depend only on $L,\Delta,\alpha,\theta,\sigma,\sigma'$.

**Proof.** Choose a uniform bijection. Take $w\le\beta m$ with $\beta\le\min(\alpha,\theta,1)$, and consider a $w$-set $W$ inducing $k$ connected components before adding the matching. Its original edge count is at most $(1+\sigma)w-k$. Therefore a violation after joining requires at least
```math
 t=k+\lfloor(\sigma'-\sigma)w\rfloor
```
matching edges inside $W$.

There are at most
```math
 \binom{\lfloor Lm\rfloor}{k} 2^w \max(2,\Delta)^{2w}
```
choices of such a set. Choose a root in each component, put the roots in a fixed order, specify the positive component sizes summing to $w$, and record a traversal of a spanning tree of each component from its root. A traversal of a tree of order $u$ uses $2(u-1)$ steps.

For fixed $W$, the probability of at least $t$ matching edges is at most $2^w(w/b)^t$. Choose $t$ endpoints on one side and expose their images without replacement. At each step conditional on the previous successes the remaining fraction inside $W$ is at most $w/b$. Impossible choices have probability zero.

Multiplying and summing over $k\le w$, the expected number of violating $w$-sets is at most
```math
 A^w (w/m)^{\lfloor(\sigma'-\sigma)w\rfloor}
```
for a constant $A$ independent of $m,\beta,w$. Indeed the factors $\binom{\lfloor Lm\rfloor}{k}(w/b)^k$ are bounded by $(eLw/(\theta k))^k$, and $(w/k)^k\le e^w$. Choose $\beta$ so small that $A\beta^{(\sigma'-\sigma)/2}\le1/2$. The expectation is summable uniformly in $m$, using the geometric bound for $w\ge2/(\sigma'-\sigma)$ and a constant for the remaining finitely many sizes. Fix a matching with at most a bounded number of violations. From each violating set delete a designated vertex of $G$ incident with one of its internal matching edges. Every remaining set retains exactly its former induced edges. This proves the lemma.

## 2. The deterministic estimate

A path cover of $W$ means vertex-disjoint simple paths with union of vertex sets $W$. Singletons are allowed. The paths need not be induced. Write $P(\tau,C)$ for the assertion that every $W$ with a cover by $p$ paths satisfies
```math
 e(W)\le (1+\tau)|W|+Cp. \tag{1}
```
We allow $W$ empty with $p=0$.

Start with an independent set $Z$. Attach pairwise disjoint bipartite pieces $G_i$ on $A_i,B_i$, in chronological order $1,\ldots,q$. The only edges added between a piece and the rest of the graph form a matching from $B_i$ into a set $Z_i\subseteq Z$. Different pieces can use the same members of $Z$. Let $H_i$ be the graph after $i$ attachments, $H_0$ the graph on $Z$, and let $u_i=|A_i|\ge1$. Assume every vertex of $B_i$ has at most $r$ neighbors inside its piece.

Fix $0\lt\tau\le1$, $C\ge1$, and take an integer
```math
 K\ge100(C+r+1)/\tau .
```
Suppose that

1. each $G_i$ has $P(\tau/2,C)$,
2. $u_{i+1}\le u_i/2$ whenever both indices occur,
3. $H_{i-1}$ is locally sparse with parameters $(K u_i,\tau/2)$,
4. distinct elements of $Z_i$ have distance greater than $K$ in $H_{i-1}$, allowing infinite distance.

**Claim.** Then $H_q$ has $P(\tau,10(C+r+1))$.

**Proof.** Fix a nonempty $W$, $n=|W|$, and a path cover $F$ of $W$ with $p$ components. Let $j$ be the last index with $K u_j\ge n$, using $j=0$ if none exists. Write $U=\sum_{i\gt j}u_i$. Geometric decay gives $U\le2n/K$.

**Removing the tail.** Among the vertices of $W$ in $B_i$ for $i\gt j$, at most $2U$ use an internal edge of their piece in $F$, since their neighbors in the $A_i$ have cover degree at most two. Every other such vertex has cover degree at most one, so there are at most $2p$ of them. Consequently removing the tail takes away at most $3U+2p$ vertices and at most $(r+1)(2U+2p)$ induced edges. The edge bound holds because every edge incident to a tail piece has an endpoint in its right side. The remaining cover has at most
```math
 p'\le 3p+3U
```
paths, since deleting one vertex increases the path count by at most one. If $j=0$ the remaining graph is independent and the tail bound alone suffices.

**Cutting at the critical piece.** For $j\ge1$, split the remaining vertices between $H=H_{j-1}$ and $G=G_j$, with counts $n_H,n_G$. Delete the $t$ matching edges used by the remaining path cover between $H$ and $G$. This gives covers by $p_H,p_G$ paths with $p_H+p_G=p'+t$, taking $p'$ now to be the actual remaining path count.

Each path in $H$ has at most two incidences with the cut edges. A path with two has distinct attachment vertices by the matching property and hence has more than $K$ edges. A path with just one uses one unit of the deficiency $2-\deg$ in the cover before cutting. Indeed a path on $s$ vertices with $h$ cut incidences has degree sum $2(s-1)+h$ before cutting. The total deficiency over the remaining cover is $2p'$. Thus
```math
 t\le2p'+2n_H/K,\qquad p_H+p_G\le3p'+2n_H/K .
```
This also treats singleton paths. To count **all** induced edges between $H$ and $G$, a path in $H$ with $v$ vertices meets at most $1+v/K$ members of $Z_j$ by the distance condition. The matching therefore gives at most
```math
 p_H+n_H/K\le3p'+3n_H/K
```
such edges.

The entire prefix contributes at most $(1+\tau/2)n_H$ since $n_H\le n\le K u_j$. The piece contributes at most $(1+\tau/2)n_G+Cp_G$. Including the matching and the tail gives
```math
 \begin{aligned}
 e(W)&\le(1+\tau/2)n+3(C+1)p'+(2C+3)n/K+(r+1)(2U+2p)
 \\ &\le(1+\tau/2)n+\big(9(C+1)+2(r+1)\big)p
 \\ &\qquad+\big(18(C+1)+2C+3+4(r+1)\big)n/K .
 \end{aligned}
```
The coefficient of $p$ is at most $10(C+r+1)$ and the last term is at most $\tau n/2$. This proves the claim.

## 3. Producing the pieces and the separation

We prove the following by induction on $r\ge1$. Put $C_1=1$ and $C_{r+1}=10(C_r+r+1)$.

For every integer $R\ge2$ and reals $0\lt\tau,\eta\le1$, there exist constants $\Delta,\gamma\gt0$ such that for every sufficiently large integer $M$ there is a simple bipartite graph on $A,B$ with all the following properties.

* $|B|=M$, $|A|\le M/R$, every vertex of $B$ has degree $r$, and the maximum degree is at most $\Delta$.
* The graph is locally sparse with parameters $(\gamma M,\eta)$.
* It has $P(\tau,C_r)$.

For $r=1$ use disjoint stars, grouping the $M$ vertices in $B$ into groups of at most $2R$ with one center per group. Taking $\lceil M/(2R)\rceil$ groups suffices. A forest has the required estimates.

Suppose the assertion holds at $r$. Fix the parameters for $r+1$ and put $K=\lceil100(C_r+r+1)/\tau\rceil$. We give the construction along sequences to keep track of uniformity. If the assertion failed, there would be a sequence $M\to\infty$, indexed by $a=1,2,\ldots$, for which the conclusion fails with $\Delta=a$ and $\gamma=1/a$. Indeed failure would hold at arbitrarily large orders for each such pair of constants. We will pass to a subsequence and construct the desired graphs with fixed bounds on it, a contradiction.

For each $M$ start with an independent set $Z$ of size $m=\lceil M/(2R)\rceil$. We perform $6R$ rounds. Within each round the designated subsets of $Z$ used for attachments are disjoint and cover all but $o(m)$ vertices of $Z$. There will be only a bounded number of attachments, independent of $M$ on the final subsequence.

### One attachment

Suppose the next designated subset $S\subseteq Z$ has size $b\ge\theta m$ along our sequence, with $\theta\gt0$ fixed. Before attachment $i$ we have a uniform maximum degree bound and local sparsity of the prefix with parameters $(\gamma_{i-1} m,\sigma_{i-1})$ for some fixed $\gamma_{i-1}\gt0$, where
```math
 \sigma_i=\min(\eta,\tau/2)(1-2^{-i}).
```
Initially take $\gamma_0=1$ and $\sigma_0=0$.

Use the induction hypothesis with right size $b$, parameters $\tau/2,\sigma_1/2$ and a sufficiently large fixed ratio $R_i$. Take $R_i\ge24R$ so large that the new left size $u_i\le b/R_i$ satisfies
```math
 K u_i\le\gamma_{i-1}m,\qquad
 u_i\le u_{i-1}/2\quad(i\gt1).
```
This choice is possible because $b\le m$ and each previous left size is bounded below by a positive constant times $m$. In fact the new left size has the same property by counting the $rb$ internal edges against the uniform maximum degree in the new piece. This lower bound is available for choosing the following piece.

Match its right side bijectively to $S$, using the matching lemma with target $\sigma_i$ and initial exponent $\max(\sigma_{i-1},\sigma_1/2)\lt\sigma_i$. Both input sparsity radii are at least a fixed positive multiple of $m$ since $b\ge\theta m$. Total order is also bounded by a constant times $m$, as all rounds together use at most $6Rm$ matched vertices and at most $6Rm/(24R)$ new left vertices. Delete the bounded number of designated right vertices supplied by the lemma, keeping the whole left side. The new prefix has the required local sparsity for some $\gamma_i\gt0$ and bounded maximum degree. Restricting the piece to its surviving vertices preserves (1) and every surviving right vertex now has degree $r+1$.

### One round

Begin a recursive partition with root $Z$ and depth $K$. On entry to a node that is not a leaf, color its set so that distinct vertices of each color are at distance greater than $K$ in the **current graph**. This requires only a bounded number of colors, by greedy coloring of the graph joining pairs at distance at most $K$ and the current maximum degree bound. Make the color classes the children, processing them in order, completing a child before starting the next.

Along a subsequence every child size divided by $m$ converges. Skip children with limit zero. All retained children have size at least a fixed positive multiple of $m$ after dropping finitely many terms. At a retained leaf perform one attachment using its vertex set as $S$. This recursion is legitimate by induction on remaining depth. At entry each node has a fixed finite list of children after a subsequence choice. Each retained child takes only finitely many further subsequences and attachments by the induction on depth. All previously obtained bounds persist, and all skipped sets in a round together have size $o(m)$. In particular the maximum degree used to form a later partition is always bounded independently of $M$ on the current sequence.

**Separation on entry.** At entry to any node of depth $j$, its distinct vertices are at distance greater than $j$ in the graph then present. This holds at depth zero. Consider a child of a node at depth $j\lt K$. At the time its parent was entered its same-color pairs were at distance greater than $K$. A path between such a pair at child entry either uses only edges already present then or uses an edge added by an earlier sibling's subtree. In the latter case its first new edge must leave a vertex $z$ of that earlier sibling in $Z$, since all new pieces are disjoint and touch the old graph only at those attachment sites. The initial segment up to $z$ connects two distinct vertices of the parent in the old graph, so it has length greater than $j$. The next edge makes the length greater than $j+1$. This proves the separation, in particular the required distance greater than $K$ at every leaf.

### Completion of the induction

All hypotheses of the deterministic estimate now hold. The left side, including $Z$, has size at most $5m/4\le M/R$ for large $M$. The surviving right side has size at least $6Rm-o(m)$, which exceeds $M$. Trim it to any $M$ vertices. All retained right degrees are $r+1$, both sparsity properties persist under vertex deletion, and the final local radius is at least a fixed positive multiple of $M$. The maximum degree is bounded by a fixed constant. This contradicts the chosen failure sequence and finishes the induction.

## 4. Cycles and minimum degree

Take $0\lt\tau\lt\min(1,\varepsilon/2,1/g_0)$, $\eta=\tau$, $R=2$, and $r=2d+1$. For large $M$ apply the induction with $\gamma M\ge\max(g_0,C_r/\tau)$. If a cycle has length $\ell\le\gamma M$, its vertices induce at most $(1+\tau)\ell-1$ edges. This excludes $\ell\le g_0$ and bounds the number of chords by less than $\varepsilon\ell$. If $\ell\gt\gamma M$, deleting a cycle edge gives a spanning path on the same vertices. By (1) those vertices induce at most $(1+\tau)\ell+C_r\lt(1+2\tau)\ell$ edges. Subtracting the $\ell$ cycle edges gives the desired strict inequality.

There are $rM$ edges and at most $3M/2$ vertices. Repeatedly delete vertices of degree less than $d$. At most $(d-1)3M/2$ edges are deleted, leaving a positive constant times $M$ edges. The surviving graphs have unbounded order and minimum degree at least $d$. Neither girth nor the chord condition is harmed. This proves the theorem.
