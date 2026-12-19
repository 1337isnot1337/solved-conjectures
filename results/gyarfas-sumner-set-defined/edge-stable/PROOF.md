# Induced trees in edge-stable graphs of large chromatic number

## Quantifiers and rank

**Theorem.** For every finite forest $`F`$ and nonnegative integer
$`D`$ there is a polynomial $`p_{D,F}`$ such that every finite simple
graph $`G`$ of neighborhood Littlestone dimension at most $`D`$ and
with no induced copy of $`F`$ satisfies

```math
 \chi(G)\le p_{D,F}(\omega(G)).
```

Consequently the **polynomial Gyárfás–Sumner conjecture** holds on
every edge-stable class. The hypothesis on the class is a uniform bound on the length
of semi-induced half-graphs. There is no requirement on edges within
the sides. The equivalence with bounded neighborhood Littlestone
dimension is the classical order-property and tree-bound equivalence,
for example [Malliaris and Shelah, *Notes on the stable regularity
lemma*, Definition 1.5 and Fact 1.7](https://doi.org/10.1017/bsl.2021.69).
We only need the implication from edge stability to a tree bound for
this consequence. The theorem in terms of $`D`$ is proved directly.

For $`A\subseteq V(G)`$ use the following rank $`\rho(A)`$. The
empty set has rank $`-1`$. A nonempty set has rank at least zero,
and for $`r\ge0`$ it has rank at least $`r+1`$ if some vertex $`z`$
of the ambient graph satisfies

```math
 \rho(A\cap N(z))\ge r,\qquad \rho(A\setminus N(z))\ge r.
```

Here $`N(z)`$ is the open neighborhood. Equivalently one can make
$`r+1`$ successive binary membership tests, the next test allowed to
depend on previous answers, so that every answer sequence is realized
by an element of $`A`$. This is Littlestone dimension on the
neighborhood indicators of vertices in $`A`$. Rank is monotone under
inclusion. All ranks below can be measured with tests in the original
graph, even on passing to a smaller vertex set.

A rank of at least $`r`$ is witnessed inside the set by at most
$`2^r`$ vertices. Keep one vertex realizing each root-to-leaf answer
sequence, with the same tests in the ambient graph. This observation
will control how predictions can interact.

It suffices to prove the theorem for a rooted tree $`T`$ on
$`t\ge2`$ vertices, of height $`h`$ in edges. A nonempty forest is
induced in a tree by joining its components along fresh paths of
length two, extending a singleton to an edge if necessary. Write $`w=\omega(G)`$. Assume
$`w\ge1`$ and that the ambient graph is induced-$`T`$-free.

## Induction on the rank of pieces covering each neighborhood

Let $`X\subseteq V(G)`$. Suppose that for each $`x\in X`$ the set
$`N(x)\cap X`$ is a union of $`b\ge1`$ sets $`Y_i(x)`$, each of
rank at most $`r`$. Allow empty sets. We will bound $`\chi(G[X])`$
by $`C(r,b)`$, a polynomial in $`w`$ with $`D,T`$ understood. Initially take $`X=V(G)`$,
$`r=D`$ and $`b=1`$.

At $`r=0`$, any two members of a nonempty covering set have identical
neighborhoods, since a distinguishing test would give rank at least one.
Identify vertices of $`X`$ with identical neighborhoods in the ambient
graph. Each class is independent and between classes adjacency is
uniform. The quotient has maximum degree at most $`b`$. Thus we may
take $`C(0,b)=b+1`$.

Fix $`r\ge1`$. A **small** set is a set of rank less than $`r`$.
Write $`\nu(A)`$ for the minimum number of small sets covering $`A`$.
This number is finite because singletons are small. It is monotone
and subadditive. We use

```math
 L=2^r,\qquad M=(b+1)L.
```

In particular $`M\ge2b+1`$. Call a covering piece $`Y=Y_i(x)`$ large when $`\nu(Y)\gt M`$.
For each large piece put

```math
 P(Y)=\{z\in X:\rho(Y\setminus N(z))\lt r\}.
```

Thus $`P(Y)`$ predicts adjacency to a member of $`Y`$ up to small
exceptions. For each $`z\in X`$ exactly one of $`Y\setminus N(z)`$
and $`Y\cap N(z)`$ is small. If neither were small then $`Y`$ would
have rank at least $`r+1`$. If both were small then $`\nu(Y)\le2`$.
In particular, $`Y\cap N(z)`$ is small whenever $`z\notin P(Y)`$.
Also $`x\in P(Y_i(x))`$ for every large piece at $`x`$.

## Two bounds on the predictions

Let $`\mathcal P`$ consist of the **distinct** sets $`P(Y)`$.

**Incidence bound.** Each $`z\in X`$ belongs to at most $`b`$
members of $`\mathcal P`$.

To see this, suppose $`z\in P(Y)`$. Outside one small set, $`Y`$
lies in $`N(z)\cap X`$. Some $`j`$ therefore satisfies

```math
 \nu(Y\cap Y_j(z))\gt2,
```

since otherwise $`\nu(Y)\le1+2b`$. If two different predictions
use the same $`j`$, take a vertex distinguishing them. On the first
intersection one side of the test at this vertex is small and hence
the other is not small, by the displayed strict inequality. On the
second intersection the reverse holds. The test thus splits $`Y_j(z)`$
into two sets both of rank at least $`r`$, which is impossible.
This proves the bound.

**Interaction bound.** For **distinct** $`P,Q\in\mathcal P`$, draw
an arc $`P\to Q`$ if
there exists a large $`Y`$ with $`P(Y)=P`$ and
$`\rho(Y\cap Q)=r`$. This directed graph is loopless with
indegree at most $`b`$.

Indeed, an arc implies that for **every** large $`W`$ with
$`P(W)=Q`$ one has

```math
 \nu(W\setminus P)\le L .
```

Take $`U\subseteq Y\cap Q`$ of rank $`r`$ with $`|U|\le L`$.
Every vertex of $`U`$ is in $`Q`$ and hence misses only a small set
of $`W`$. On the other hand, a common neighbor in $`W`$ of every
vertex of $`U`$ must be in $`P`$. Otherwise its neighborhood in
$`Y`$ would be small despite containing $`U`$. Thus

```math
 W\setminus P\subseteq\bigcup_{u\in U}\big(W\setminus N(u)\big),
```

which gives the claimed cover. The argument uses the tests witnessing
the rank of $`U`$ in the ambient graph. They need not belong to
$`Y`$ or $`W`$.

If $`b+1`$ different predictions point to $`Q`$, fix one large
$`W`$ predicting $`Q`$. The union of their complements in $`W`$
costs at most $`(b+1)L`$ small sets, so some vertex belongs to all
of them. This contradicts the incidence bound.

Consequently we can properly color the underlying graph of predictions
with $`2b+1`$ colors. Every induced subgraph has at most $`b`$ times
as many edges as vertices, so we can repeatedly remove a vertex of
degree at most $`2b`$ and color in reverse order. For a large piece $`Y`$, if a
prediction $`Q`$ has the color of $`P(Y)`$ but $`Q\ne P(Y)`$,
then no arc goes from $`P(Y)`$ to $`Q`$. Thus

```math
 \nu(Y\cap Q)\le1 .
```

## Control of a prediction's intersection with its own piece

So far we have a bound only between distinct predictions. We now
handle the diagonal, paying a polynomial factor depending on $`w`$.

For every $`P\in\mathcal P`$, choose a maximal clique in $`G[P]`$
and number its vertices from one, separately for each prediction.
For every $`u\in P`$ record the index of one clique member nonadjacent
to $`u`$. It exists by maximality, with $`u`$ itself an option when
it belongs to the clique.

For a vertex $`u`$, take the sorted list of indices recorded for it
over all predictions containing it, padding with zeros to length $`b`$.
This is possible by the incidence bound. Partition by this list, using
at most $`(w+1)^b`$ parts. For one part $`B`$ and one fixed $`P`$,
the indices recorded for $`P`$ by vertices of $`B\cap P`$ all lie
in the same list of at most $`b`$ positive numbers. We need not know
which list position corresponds to $`P`$.

If $`Y`$ predicts $`P`$, then each of those clique members belongs
to $`P`$ and hence misses only a small subset of $`Y`$. Together
these exceptions cover $`Y\cap P\cap B`$. Therefore

```math
 \nu(Y\cap P\cap B)\le b.
```

## Tree growth in one coordinate of a color vector

Refine the partition of $`X`$ by a vector with $`b`$ entries. The $`i`$th entry
at $`x`$ is the color of $`P(Y_i(x))`$ when $`Y_i(x)`$ is large,
and a special symbol otherwise. This gives at most
$`(w+1)^b(2b+2)^b`$ parts. Fix a part $`B`$ and an index $`i`$. Put

```math
 K=\max\{M,t(2b+1)\}.
```

We will partition $`B`$ into at most $`h`$ sets $`A`$ such that
$`\nu(Y_i(x)\cap A)\le K`$ for every $`x\in A`$. This needs only
one part if the entry is the special symbol.

In the other case abbreviate $`Y_x=Y_i(x)`$ and $`P_x=P(Y_x)`$.
The $`P_x`$ for $`x\in B`$ have one common color. Define

```math
 Z_0=B,\qquad
 Z_{j+1}=\{x\in Z_j:\nu(Y_x\cap Z_j)\gt K\}.
```

If $`Z_h`$ is empty, the differences $`Z_j\setminus Z_{j+1}`$,
$`0\le j\lt h`$, give the required partition by monotonicity of $`\nu`$.

Suppose then that $`Z_h`$ contains a vertex. Use it as the image of
the root of $`T`$. Place children after parents in any order, using
$`Z_{h-j}`$ at depth $`j`$. Maintain both inducedness and the condition
that for any two distinct placed vertices $`u,v`$,

```math
 u\notin P_v .
```

To place a child of $`x`$ at depth $`j`$ we have the candidates
$`Y_x\cap Z_{h-j}`$ of cover number greater than $`K`$ by the
parent's membership. They are all neighbors of $`x`$.

For each placed vertex $`u`$, exclude every prediction $`Q`$ in
the common color that contains $`u`$. There are at most $`b`$ of
these by incidence. Each $`Q\ne P_x`$ costs at most one small set
inside $`Y_x`$ by the interaction bound. The case $`Q=P_x`$ costs
at most $`b`$ small sets since we are working in $`B`$. The total
for this vertex is at most $`2b`$ small sets. In particular we
excluded $`P_u`$, which contains $`u`$. A surviving candidate $`y`$ therefore
differs from $`u`$ and lies outside $`P_u`$. Conversely $`u\notin P_y`$,
because $`y\in P_y`$ and that prediction would have been excluded.

For every placed $`u\ne x`$ also exclude its actual neighbors.
By the invariant $`u\notin P_x`$, so these cost at most one more
small set inside $`Y_x`$. Altogether the forbidden part of the
candidate set can be covered by at most $`t(2b+1)\le K`$ small sets.
A candidate remains. It preserves the invariant and is adjacent
to exactly its parent among earlier vertices. This finishes the
induced tree, contrary to assumption. Hence the required partition
exists.

## Finish the induction

Intersect these partitions of $`B`$ for the $`b`$ indices. Each of
the at most $`h^b`$ resulting sets $`A`$ has the property that for
$`x\in A`$,

```math
 \nu(N(x)\cap A)\le
 \sum_{i=1}^b \nu(Y_i(x)\cap A)\le bK.
```

By intersecting the covering sets with the neighborhood being covered,
we obtain a cover by $`bK`$ pieces of rank at most $`r-1`$, padding
with empty pieces as necessary. The rank induction applies. Giving
disjoint palettes to all parts, we may take

```math
 C(r,b)=\big((w+1)(2b+2)h\big)^b C(r-1,bK),
 \qquad C(0,b)=b+1,
```

where $`K`$ is evaluated at the current $`r,b`$. In particular,
neither $`K`$ nor the next cover size $`bK`$ depends on $`w`$.
After $`D`$ steps we have the desired polynomial $`C(D,1)`$.

## Relation to the equality-test result

For clarity, a fixed-dimensional test of cross-coordinate equalities
has bounded half-graph length. Otherwise take long lists witnessing
a half-graph and color each index pair $`i\lt j`$ by the two full
equality matrices on $`(x_i,y_j)`$ and $`(x_j,y_i)`$. Take the two lists disjoint, as in the semi-induced half-graph
definition. There are boundedly many colors. On a homogeneous set
of four indices the two matrices must differ because the adjacency
answers differ. If a coordinate equality holds above the diagonal and
fails below, write its two labels as $`a_i,b_j`$. In increasing
index order we have $`a_3=b_4=a_1=b_2`$, a contradiction.
The opposite direction follows by reversing the indices. Finite Ramsey
therefore gives the bound.

This recovers polynomial χ-boundedness in the set-defined setting
from the edge-stable theorem. The separate equality-test argument
gives a smaller explicit exponent directly in the tuple dimension. The rank proof
requires no equality representation, and does not assume model-theoretic stability of all definable relations.
Without an a priori rank bound it gives no uniform solution of the
general Gyárfás–Sumner conjecture.
