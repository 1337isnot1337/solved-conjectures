# Mutually distant repeats at diameter three

[Garbe's question, p. 21](https://arxiv.org/pdf/2611.26037v1#page=21) · [Earlier estimates](README.md) · [Issue 1499](https://github.com/1337isnot1337/solved-conjectures/issues/1499) · [Finite tests](check_transport.py)

**Partial theorem, 12 December 2026.** In a simple graph of diameter at most three and maximum degree at most $`d`$, write $`f=1+d+d(d-1)+d(d-1)^2-n`$ for its defect. A repeat of $`x`$ is an endpoint of at least two nonbacktracking walks from $`x`$ of length at most three. Let $`\alpha_x`$ be the largest number of its repeats at pairwise distance three. If $`f=o(d)`$ along a sequence with $`d\to\infty`$, then at all but $`o(n)`$ vertices

```math
\alpha_x\ \ge\ (1-o(1))\frac{s}{f}\ \ge\ (1/8-o(1))\frac{d}{f},
\qquad s=\frac1n\sum_{x,y}E_{xy}^2 .
```

Here $`E_{xy}`$ is the number of the indicated walks less one. In particular a **linear defect** follows if a positive proportion of vertices have bounded $`\alpha_x`$. The same holds if, at those vertices, a bounded number of sets of diameter at most two cover their repeats.

The [local estimates](LOCAL.md) force many close pairs among the repeats. The new restriction forces large sets with **no** close pairs. It uses exact adjacency commutation. We also exclude the [projective-plane pattern with $`q^2`$ blocks per vertex](LOCAL-LIMIT.md), even allowing short cycles of length seven and above to run between blocks.

## Transferring a set of repeats

Work for now with a regular graph of degree $`d`$, girth at least five and diameter at most three. Denote its adjacency matrix by $A$, the set of neighbors of $`x`$ by $`N(x)`$ and the set of repeats of $`x`$ by $`R_x`$. By the [walk identity](TRACE-NORM.md#1-the-setting), $`E`$ is nonnegative, symmetric, has row sums $`f`$ and commutes with $A$. Every walk under consideration is simple. Two different ones with common endpoints have disjoint interiors and form a five- or six-cycle.

Call an edge bad if it lies on a five- or six-cycle. At most $`2f`$ bad edges meet a vertex. Indeed, going around such a cycle from the vertex in the specified direction gives a walk to a repeat, and the total number of walks to repeats is $`f+|R_x|\le2f`$.

Fix $`x`$. For each $`y\in R_x`$, declare $`q\in N(y)`$ exceptional if $`yq`$ is bad or if $`q`$ is the first step on a shortest path of length at most two from $`y`$ to some other member of $`R_x`$. There are at most $`3f`$ exceptions for each $`y`$, by uniqueness of a shortest path of length at most two.

For $`p\in N(x)`$, we can carry $`y`$ to any nonexceptional neighbor $`q`$ of $`y`$ belonging to $`R_p`$. Put $`e=E_{xy}`$. The block of $`E`$ on $`N(x)\times N(y)`$ has row and column sums at least $`e`$ and total at most $`de+f`$. For the rows and total this follows from

```math
\sum_{q\sim y} E_{pq}=(AE)_{py}\ge e,\qquad
(AEA)_{xy}=(A^2 E)_{xy}\le de+f
```

since the off-diagonal entries of $`A^2`$ are at most one. Interchanging $`x,y`$ proves the column bound. If $`h`$ columns are exceptional, they contain mass at most $`he+f`$. Thus the number of $`p`$ to which $`y`$ cannot be carried is at most $`h+f/e\le4f`$.

Carrying any available members of $`R_x`$ simultaneously gives **distinct** images. A shared image would have been an exceptional common neighbor. Moreover if $`y,z`$ are distinct and at distance at most two, their images $`q,r`$ have distance three. Indeed $`q,y,\ldots,z,r`$ is a simple path of length three or four. The two outer edges are not bad. If $`q,r`$ had distance at most two, joining by a shortest path would give a cycle of length at most six through an outer edge. To see the possible overlap, a two-edge return sharing its first or last edge would already give a cycle of length at most four using the remaining edges. Sharing an interior vertex of the long path without sharing an edge would give a triangle. Both are impossible.

Let $`\omega_x`$ denote the largest number of members of $`R_x`$ at pairwise distance at most two. Carry a largest such set and count the unavailable members over all neighbors. We obtain the finite inequality

```math
\sum_{p\sim x}(\omega_x-\alpha_p)_+\le 4 f\omega_x . \tag{1}
```

## Most vertices have a large packing

Use the involution of [the local proof](LOCAL.md#an-involution-on-pairs-of-paths). For each ordered pair of different walks from $`x`$ to the same endpoint, let $`a`$ be the first neighbor on the first walk and $`c`$ the last neighbor on the second. Write $`e'=E_{ac}`$. Then

```math
e'\le |N(c)\cap R_x|\le\omega_x .
```

In fact one walk from $`a`$ to $`c`$ starts through $`x`$. Pair it in first position with each of the $`e'`$ alternatives. The involution makes the last neighbor before $`c`$ on each alternative a repeat of $`x`$. These neighbors are distinct.

There are $`B_x+f`$ ordered pairs from $`x`$, where $`B_x=\sum_y E_{xy}^2`$. Summing $`1/(1+e')`$ over all ordered pairs at all roots gives $`nf`$ by the involution. With $`b=\min B_x`$ this proves

```math
\frac1n\sum_x\frac1{1+\omega_x}\le \frac{f}{b+f}. \tag{2}
```

Now take $`f=o(d)`$. By [the reduction](TRACE-NORM.md#1-the-setting) and [the spreading estimate](LOCAL.md#spreading-the-second-moment), the finite hypotheses hold eventually and $`b=(1-o(1))s\ge(1/8-o(1))d`$. In particular $`f\gt0`$ and $`u=b/f\to\infty`$.

Fix $`0\lt\eta\lt1/2`$. By (2) the set $`U`$ with $`\omega_x\ge (1-\eta)u`$ has density at least $`\eta u/(1+u)`$. On the set $`V`$ with $`\alpha_p\lt(1-2\eta)u`$, every neighbor $`x\in U`$ loses at least $`\eta\omega_x`$ in (1). Thus the directed edge count from $`U`$ to $`V`$ is at most $`4f|U|/\eta`$. The [root estimate](TRACE-NORM.md#4-the-shifted-determinant) gives $`O(\sqrt d)`$ for the nonprincipal eigenvalues of $A$. Applying it to the two indicator vectors after subtracting their means gives

```math
d|U|\,|V|/n\le 4f|U|/\eta + O\big(\sqrt{d|U|\,|V|}\big).
```

Hence $`|V|/n=O(f/(\eta d)+1/(\eta d))`$, and one may take $`\eta=\sqrt{f/d}`$ eventually. This proves the stated bound.

## Keeping the multiplicities

There is also an almost complete matching result. For each edge $`xp`$, keep a pair $`y\in R_x,q\in R_p`$ if $`y\sim q`$, $`q`$ is nonexceptional for $`x,y`$ and $`y`$ is nonexceptional for $`p,q`$. This is a matching since a second neighbor in the opposite set would make the first step exceptional. Its paired weights are equal. Indeed $`q`$ is the only member of $`R_p`$ adjacent to $`y`$, so the block row bound gives $`E_{pq}\ge E_{xy}`$, and the reverse gives the other inequality.

For $`j=1,2`$ put $`Z_{j,x}=\sum_y E_{xy}^j`$. Write $`m_j(x,p)`$ for the sum of the $`j`$-th powers of the matched weights. Then

```math
\sum_x\sum_{p\sim x}\big(Z_{j,x}-m_j(x,p)\big)
\le 8 f\sum_x Z_{j,x}. \tag{3}
```

To prove this, consider all $`x,p,y,q`$ as in the matching rule before the two exception tests. Give each quadruple weight $`\min(e,e')`$ for $`j=1`$, or $`ee'`$ for $`j=2`$, with $`e=E_{xy},e'=E_{pq}`$. For fixed $`x,p,y`$ the sum over $`q`$ is at least $`e^j`$ by the row bound. The kept weight sums to the matching contribution. For fixed $`x,y`$, exceptional columns in the block have total mass at most $`3fe+f\le4fe`$. The first exception test therefore removes at most $`4fe^j`$ in weight over all $`p,q`$. The second costs the same globally by symmetry.

As a consequence, under $`f=o(d)`$, choose two repeats of $`x`$ independently, each with probabilities proportional to $`E_{xy}^j`$. For all but $`o(n)`$ vertices $`x`$, the probability of **distinct repeats at distance at most two** is at most $`1/2+o(1)`$, for both choices of $`j`$.

Indeed $`Z_{1,x}=f`$, and $`Z_{2,x}\ge(1-o(1))s`$. By (3), along all but $`o(nd)`$ directed edges the matching covers a fraction $`1-o(1)`$ of the weight at both ends. On the matched part the distributions agree after normalization, and a distinct close pair at either end is carried to a distant pair at the other. Thus the two probabilities sum to at most $`1+o(1)`$ on those edges. For any fixed $`\delta\gt0`$, the set where the probability exceeds $`1/2+\delta`$ spans only $`o(nd)`$ directed edges. The same eigenvalue estimate as above gives $`o(n)`$ vertices in this set.

## Excluding the equal plane pattern

Suppose the graph of the finite setting contains blocks which are incidence graphs of projective planes of order $`q\ge2`$, any two meeting in at most one vertex. Suppose every five- or six-cycle is contained in a block. Other edges are allowed. Then **each vertex in at least two blocks belongs to at least $`q^2+1`$ blocks**.

First take any incident pair of vertices $`p,x`$ in a block $`R`$ such that $`x`$ also belongs to a different block $`P`$. We show that $`p`$ lies in at least $`q^2+1`$ blocks, regardless of its initial count. Each block is induced, as a new edge would close a cycle of length at most four. Two vertices are repeated endpoints exactly when they are a nonincident point and line of a block. In that case all their walks of length at most three lie in that block, and their multiplicity is $`q`$. Indeed two walks form a short cycle and the two endpoints determine its block.

Take the $`q^2`$ vertices $`y`$ opposite in type to $`x`$ and nonincident to it in $`P`$. By the block row bound each has a neighbor $`v`$ repeated at $`p`$, belonging with $`p`$ to some block $`Q`$. We cannot have $`Q=R`$. Otherwise $`v`$ and $`x`$ are distinct vertices of the same type in $`R`$, giving a two-edge path in $`R`$ from $`x`$ to $`v`$. Appending $`vy`$ gives a walk from $`x`$ to $`y`$ outside $`P`$, impossible.

The chosen blocks $`Q`$ are distinct for distinct $`y`$. Here are the intersection details. If $`P,Q`$ meet at $`t`$, then $`t`$ differs from $`x,p`$. The paths to $`t`$ within the two blocks together with $`xp`$ make a cycle, which cannot have length at most six, since it uses edges from different blocks. Thus $`t`$ is nonincident and opposite in type to both $`x`$ in $`P`$ and $`p`$ in $`Q`$. In particular $`t`$ equals neither $`y`$ nor $`v`$, as those are adjacent. Paths of length two from $`y`$ and $`v`$ to $`t`$ would now give a five-cycle with $`yv`$. So $`P,Q`$ are disjoint. If two choices $`y,y'`$ in $`P`$ give the same $`Q`$, the vertices $`v,v'`$ in $`Q`$ must differ, since otherwise there is a four-cycle. Joining $`y,y'`$ in $`P`$ and $`v,v'`$ in $`Q`$ by their two-edge paths gives a six-cycle crossing the blocks, again impossible.

We have found $`q^2`$ distinct blocks through $`p`$ besides $`R`$. Now start with any $`p`$ belonging to two blocks. Applying what we just proved with roles reversed gives at least $`q^2+1`$ blocks through a neighbor $`x`$ in one of them, so we can apply it back to $`p`$. In particular the pattern of $`q^2`$ blocks per vertex in the local example cannot occur in a diameter-three graph, even without the large girth assumption on its auxiliary incidence system.

## Scope and checks

The packing, matching and block restrictions leave the general linear bound open. The [local example](LOCAL-LIMIT.md) uses a truncated matrix on graphs of greater diameter. The argument excluding its pattern here uses commutation for the actual diameter-three defect.

Written argument by OpenAI Codex for Cinna Davis's collection. The [check](check_transport.py) uses the exact finite graph routines in [the earlier tests](check_local.py). Run `python3 -B check_transport.py` from this directory. It tests ten graphs of diameter at most three, including a twenty-vertex cubic example with twenty directed matched transfers and five transported close pairs. Six auxiliary commuting relations on larger-diameter graphs exercise 1,496 matched transfers with unequal weights present and 136 close pairs, using distance at least three for the images. The order 2, 3 and 5 planes supply 19,620 same-side pair checks. These tests do not enumerate hypothetical graphs with overlapping plane blocks.

The [claim and priority screen](https://github.com/1337isnot1337/solved-conjectures/issues/1499#issuecomment-7652903533) and [earlier sources](README.md#sources-and-priority) record the problem, literature and repository checks. No independent review, external refereeing or Lean verification.
