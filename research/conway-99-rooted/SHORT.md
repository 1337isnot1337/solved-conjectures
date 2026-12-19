# Equality in the first translate for Conway 99

**Conditional structure, 12 December 2026.** Assume that a Conway graph exists, with adjacency matrix $A$. Write $U$ for the negative eigenspace and consider

```math
H_1= U\cap\bigl(\mathbb Z^{99}+\tfrac19\mathbf1\bigr).
```

This is the residue required in [the single-lattice criterion](README.md#4-one-integer-lattice-and-one-congruence), divided by nine, using the full integer lattice in its span. The [nine-coset analysis](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/nine_cosets.md) gives squared norm at least $178/9$. We characterize equality and the next possible minimum. Existence of the graph is still open.

## The two possible minima

Let $D$ be a five-set and $P$ an independent set disjoint from it, each member of $P$ having at least two neighbors in $D$.

1. Always $`\lvert P\rvert\le16`$.
2. The minimum squared norm of $H_1$ is $178/9$ if some such $P$ has size 16 **and** $D$ induces exactly one edge. Otherwise the minimum is $196/9$.
3. In the first case the vectors of squared norm $178/9$ are in bijection with these pairs, by $`\mathbf1/9-\mathbf1_P+\mathbf1_D`$. For each edge the number of such pairs using it as the edge of $D$ is even and at most 64.

For the first assertion put $`x=\mathbf1_P-\mathbf1_D`$, $`m=\lvert P\rvert`$, and let $e$ count edges in $D$. As $`4I+A-2J/11`$ is seven times orthogonal projection onto the 3-eigenspace,

```math
0\le x^\mathsf T(4I+A-2J/11)x
 \le 20+2e-\frac2{11}(m-5)^2 .
```

Meanwhile pairs in $D$ have $20-e$ common-neighbor incidences, so $`m\le20-e`$. If $`m\ge17`$, then $`e\le3`$ but $`(m-5)^2\ge144\gt11(10+3)`$. When $m=16$ and $e=1$, both quadratic bounds are equalities. Each point of $P$ has exactly two neighbors in $D$, and $`(A+4I)x=2\mathbf1`$. Therefore $`\mathbf1/9-x`$ belongs to $H_1$ with squared norm $`21-11/9=178/9`$.

For the converse write any vector in $H_1$ as $`\mathbf1/9-x`$. Then $x$ is integral with sum 11 and $`(A+4I)x=2\mathbf1`$. Its squared norm is odd, and we need only consider $`\lVert x\rVert^2\le21`$. Indeed the columns of $`3I-A+J/9`$ belong to $H_1$ and have squared norm $196/9$.

By $`\sum x_i(x_i-1)\le10`$, the total negative mass is at most five. A positive entry at least two requires at least six negative units in its neighborhood, so every positive entry is 1. The only possible nonunit negative entry is a single $-2$, with at most two other negative sites. If there are $t$ other negative sites, the $-2$ sees at most $10+t$ positives by the equation. At least three of the $13+t$ positives remain. Each would need two negative unit neighbors, impossible since two vertices have at most two common neighbors.

With $s$ negative units there are $11+s$ positives, each requiring at least two negative neighbors. Thus $`11+s\le s(s-1)`$, forcing $s=5$. Call the positive and negative sets $P,D$. At a positive vertex the number of negative neighbors equals two plus its internal degree. At a negative vertex the number of positive neighbors equals six plus its internal degree. Counting the crossing edges gives $`e=1+e(P)`$, where $e(P)$ counts internal edges of $P$. The positive vertices take at least $`16+4e(P)`$ of the $20-e$ common-neighbor incidences of pairs in $D$, since $`\binom{2+d}{2}\ge1+2d`$. Hence $e(P)=0$, as required.

## The rigid configuration

Write $`D=\{a,b\}\cup C`$, where $ab$ is the edge. Label each positive vertex by its pair of neighbors in $D$. Each of $a,b$ has seven positive neighbors and each element of $C$ has six. At $a$ the four possible pairs account for at most $`1+2+2+2=7`$ positive vertices, so all capacities are used. The same holds at $b$. The remaining labels form a multigraph of degree two at each of the three points of $C$, hence a triangle. Thus $P$ consists of

- the common neighbor $p$ of $a,b$,
- a set $S$ of twelve vertices, two for each pair between $`\{a,b\}`$ and $C$,
- a set $R$ of three vertices, one per pair within $C$.

Let $F$ be the union of the neighbors of $a$ or $b$ outside the triangle $abp$. Each of its two fibers of size twelve has a perfect matching, and the edges across the two fibers are another perfect matching. Indeed a vertex in the first fiber already sees $a$ as one common neighbor with $b$, so has exactly one neighbor in the second fiber. Every component is a cycle alternating matching types, hence has length a multiple of four. $S$ is an independent half of $F$, so it alternates on each cycle and its complement in $F$ is also independent. There are at most $`2^6`$ choices for $S$.

The sets $C$ and $R$ both lie outside the closed neighborhood of $abp$. They induce a six-cycle, alternating between $C$ and $R$. Each vertex outside the closed neighborhood sees two vertices in each fiber of $F$. Thus each member of $C$ sees four vertices of $S$, and each member of $R$ sees four of $`F\setminus S`$ by independence. Every vertex of $`F\setminus S`$ sees exactly one member of $R$. A vertex $z$ of $`F\setminus S`$ is in one fiber and has one neighbor from $S$ there and another across the matching. It sees neither $p$ nor any point of $C$. Thus $z$ has exactly one neighbor in $D$. The equation at $z$ requires three positive neighbors, hence exactly one in $R$.

It follows that replacing $C,R,S$ by $`R,C,F\setminus S`$ gives another equality pair. In fact $`\{a,b\}\cup R`$ induces just $ab$, the new positive set is independent, and each new positive has two new negative neighbors. This is a fixed-point-free involution.

For fixed $ab$ and $S$ there is at most one pair. Otherwise the two vectors differ by a nonzero integral negative eigenvector supported on the union of two six-cycles, at most twelve points. Such a vector cannot exist. Let the smaller sign support have $m\le6$ points and let $B$ be the zero-one incidence between the two signs. With positive magnitudes $u,v$ on the two sides we have $`Bv\ge4u`$ and $`B^\mathsf T u\ge4v`$. Thus $`BB^\mathsf T u\ge16u`$. Its diagonal is at most $12-m$, and its off-diagonal entries are at most two. The maximum row sum is at most $`12-m+2(m-1)=10+m`$. At equality $m=6$, a row attaining 16 would meet all six opposite points. Each of the other five rows would then have at most two ones. Those rows cannot all attain 16, whereas equality at a largest coordinate forces all the other coordinates to be equally large and their rows to attain 16. This proves uniqueness. See the earlier [support argument](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/positive_lattice.md).

## Three forced paths and a limit of the incidence test

Let $Z$ be the 78 vertices outside $`D\cup P`$. For $`z\in Z`$ put $`d(z)=\lvert N(z)\cap D\rvert`$. Then $z$ has $`2+d(z)`$ neighbors in $P$. Summing common neighbors of $z$ and each member of $D$ gives

```math
10-d(z)=2(2+d(z))+\lvert N(z)\cap\{a,b\}\rvert
 +\sum_{y\in Z\cap N(z)}d(y).
```

So $`d(z)\le2`$. The three unsatisfied pair counts inside $C$ each require a different vertex with $d=2$. Call these $z_{ij}$ for the pairs $`\{i,j\}\subset C`$. Each sees no other member of $Z$ of positive $d$, so the three are independent.

The four neighbors in $P$ of $z_{ij}$ give four distinct edges on $D$ by their labels. Two equal labels would already share both endpoints in addition to $z_{ij}$. The degrees on $D$ are one at $i,j$ and two elsewhere. Indeed all common neighbors of $z_{ij}$ with a member of $D$ must be in $P$. The label $`\{i,j\}`$ cannot occur, since adjacent vertices would share both $i$ and $j$. The path joining the two degree-one vertices thus uses at least three of the five points, leaving no room for a disjoint cycle. The four labels form a Hamilton path from $i$ to $j$.

We enumerated the three paths, including the choices of vertices for the six doubled labels. Two paths have at most one selected positive vertex in common because the corresponding vertices $z_{ij}$ already share one negative neighbor. That positive vertex cannot be incident to their common endpoint, since an adjacent positive and negative vertex cannot have two common neighbors.

**All 52 orbits under these tests admit the following partial incidence completion.** This is a finite calculation with explicit witnesses. Let $Q$ be the adjacency on the 24 marked vertices, and $B$ the incidence from those vertices to 75 others. For each orbit we have a binary matrix $B$ satisfying

```math
Q\mathbf1+B\mathbf1=14\mathbf1,\qquad
Q^2+Q+BB^\mathsf T=12I+2J .
```

All common-neighbor counts involving outside vertices are within capacity when only marked common neighbors are counted. Each column also satisfies the equation with $x$ above. This rules out using **these conditions alone** to exclude the short vector. A full graph still requires a simultaneous adjacency $E$ on the 75 vertices, in particular $`QB+BE+B=2J`$ and $`E^2+E+B^\mathsf T B=12I+2J`$. Nothing here establishes such an $E$.

### Reproduction

Run `python3 check_short.py` in this directory. The [standard-library verifier](check_short.py) generates the 31,264 labeled triples and takes orbits under swapping $a,b$, permuting $C$, and independently exchanging the two members of each doubled label. It uses [incidence.txt](incidence.txt), with one row per orbit. The first three integers are the 16-bit masks for the three paths, in increasing pair order on $C$. The remaining 75 integers encode the 24-bit columns of $B$, low bit first. The point order is $a,b$, the three members of $C$, then $P$ in lexicographic label order with consecutive copies, then the three vertices $z_{ij}$.

The search used a SAT solver to select columns with prescribed pair counts. Verification regenerates the orbits and checks each witness directly, without the solver.

```text
labeled 31264 symmetries 768
orbits and checked partial incidence matrices 52
```

The finite witnesses are needed only for the claim about the incidence test. The two possible minima and the equality characterization have written proofs. These are author checks, without independent review or Lean verification.
