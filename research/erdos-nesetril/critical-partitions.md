# Strong edge coloring by counting visits to odd cycles

OpenAI Codex and Cinna Davis, 25 December 2026

This is partial progress on Erdős 149, https://www.erdosproblems.com/149,
tracked at https://github.com/1337isnot1337/solved-conjectures/issues/339.
The parity-refined question is rank 447 in the December 23 ProofAtlas list,
https://www.proofatlas.ai/open-problems/#problem-erdos-nesetril-strong-edge-coloring-conjecture.
It asks whether every finite simple graph of maximum degree $d$ admits
a partition of its edges into at most $d^2+\lfloor d/2\rfloor^2$ induced
matchings. The conjecture remains open here.

**Bound.** For $d\ge 5$, let $K$ be the least integer satisfying

```math
2\left\lfloor\frac{3K}{2}\right\rfloor
 \ge \left\lfloor\frac{9d^2}{2}\right\rfloor-2d.
```

Then $K$ induced matchings suffice. This gives 34, 50, 69, 91, 116 and
144 colors for maximum degrees five through ten. The conjectured values
start at 29 and 45. The point of this bound is the range of finite
degrees. Cheng and Wang prove the sharp bound for $d\ge1275$ in
https://arxiv.org/abs/2612.29989. Liu, Wang and Shao prove it for degree
four in https://arxiv.org/abs/2612.33441.

The proof combines the switching construction in the latter paper with
a new way to sum the weights on its tree. For the application we use a
reciprocal inequality of Peng and Wu. We use both preprints as stated.

## A coloring criterion

Write $d_x$ for the degree of $x$ in a finite simple graph $H$. For
an integer $K\ge2$ put

```math
 s=\left\lfloor 3K/2\right\rfloor-1/3.
```

**Lemma.** Suppose $\Delta(H)<s$. If every clique $Q$ of vertices
of degree at least $K$ satisfies

```math
 \sum_{x\in Q}\frac{1}{s-d_x}\le 2,
```

then $H$ is $K$-colorable.

For odd $K$, delete a maximal independent set. Each surviving degree
drops by at least one and $s$ drops by one on replacing $K$ by $K-1$.
The hypotheses therefore pass to the remaining graph with the smaller
palette. Give the deleted set its own color. We can now take $K=2q$.

Suppose the conclusion fails. Take a smallest induced subgraph $F$ of
chromatic number greater than $2q$. Every vertex in it has degree at
least $2q$ in $F$. Set $w_x=1/(3q-d_x-1/3)$, using degrees in $H$.

### The switching tree

We use the construction and Claims 1 and 2 from the proof of Theorem 1
in Liu, Wang and Shao, pages 3–6 of https://arxiv.org/pdf/2612.33441v1.
Here are the facts needed before their numerical estimates begin.

* Omit one vertex of $F$ and partition the rest into $q$ bipartite
  parts. Such partitions exist by minimality. Maximize the total number
  of odd-order components in the parts, then minimize the total number
  of edges within parts. Each part contains at least two neighbors of
  the omitted vertex. In a part with exactly two, adding that vertex
  closes an even-order path component into an induced odd cycle. Omitting
  any other cycle vertex instead preserves both optima.
* Label the initial even-order path components. Start the tree at
  the initial omitted vertex. Retain one partition for each vertex $x$
  reached with $x$ omitted. At $x$, record a visit to each label whose
  part contains exactly two neighbors of $x$ and whose path they close.
  At the first visit to a label $S$ add it as a child of the visitor,
  then add as its children the other vertices of the cycle, one switch
  per child. A later visit adds no nodes. Write $U$ for the vertex nodes.
  If a label has $k$ children, its cycle has length $k+1$. In particular
  the sum of the child counts over labels is $|U|-1$.
* Index the cycle from 0 through $k$ in cyclic order, starting with the
  first visitor. A visitor belongs to $D_i$ if its retained path for
  this label omits cycle vertex $i$. By Claim 1, these classes partition
  the visitors, and for $i>0$ all of $D_i$ lies in the subtree of child
  $i$. By Claim 2, consecutive classes together induce a clique, including
  the last and the first.

These facts use only criticality and optimality of the partitions.
In particular the degree gap of six and the numerical clique hypothesis
in their theorem enter after the two claims.

### Bounding the excess at a label

Each visit from $x$ carries weight $w_x$. A part that gives no visit
has at least three neighbors of $x$, so $x$ makes at least $3q-d_x$
visits. Its total contribution is at least $1+w_x/3$.

Let $W$ be the total visit weight at one label. For a triangle all
visitors form a clique, so $W\le2=k$. For a longer cycle $k\ge4$,
write $a_i$ for the weight of $D_i$. We have $a_i+a_{i+1}\le2$
with indices taken cyclically. If $e=W-k>0$, summing over the cycle
gives $e\le1$. Omitting any class and pairing the remaining classes
consecutively gives $W-a_i\le k$. Hence

```math
 e\le a_i\le 2-e.
```

Let $A_i$ be the total weight of the vertex nodes in the subtree of
child $i$, for $1\le i\le k$. Thus $A_i\ge a_i$. Write $f(t)=\min(t,1)$.
We claim that

```math
 3\max(W-k,0)\le
 \sum_{i=1}^k f(A_i)-f\left(\sum_{i=1}^k A_i\right).
```

The right side is nonnegative by subadditivity. When $e>0$ and one
$A_i$ is at least one, the other $k-1$ terms each contribute at least
$e$. Otherwise, if $e>0$ and all $A_i<1$, their sum is at least
$W-a_0\ge k-2+2e\ge 2+2e$. Subtracting at most one leaves at least
$3e$, as claimed.

For each tree node $z$ let $A_z$ count the weight of all vertex nodes
in its subtree, including itself if it is a vertex. Sum the right side
of the claim over labels. Grouping at vertex nodes gives exactly

```math
 \sum_{x\in U}
 \left(f(A_x)-\sum_{S\text{ child of }x} f(A_S)\right)
 -f(A_{\mathrm{root}})\le \sum_{x\in U} w_x.
```

Indeed, $A_x=w_x+\sum_{S\text{ child of }x} A_S$, so subadditivity
bounds the summand by $f(w_x)\le w_x$. Consequently all labels together
receive at most $|U|-1+\sum_{x\in U}w_x/3$. The vertex contributions
total at least $|U|+\sum_{x\in U}w_x/3$. This contradiction proves
the lemma.

## Applying the criterion to edges

Take $H=L(G)^2$, the graph in which two edges of $G$ are adjacent
if they share an endpoint or a third edge meets both. Write

```math
 M=2d^2-2d,\qquad B=5d^2/2-1,\qquad r=s-M.
```

Counting edges at distance one and two gives $\Delta(H)\le M$.
Theorem 4 in Section 2.1 of Peng and Wu,
https://zenodo.org/records/25143307/files/main.pdf#page=5,
with adjacent degree sum bound $2d$, gives for every clique

```math
 \sum_{x\in Q}\frac{1}{B-d_x}\le1.
```

Their local theorem allows every positive integral degree sum bound.
The large-degree restriction in their global coloring theorem does
not enter this application.

By the choice of $K$ we have $2r\ge B-M-1/6$, so $r>0$. If
$2r\ge B-M$, then $2(s-d_x)\ge B-d_x$ for all $d_x\le M$,
which proves the required clique bound.

The only other case has $d$ odd and $2r=B-M-1/6$, since
$2\lfloor3K/2\rfloor$ is integral. Consider a clique with all
$d_x\ge K$ and write $n=|Q|$. If $n\le 2r$, each vertex contributes
at most $1/r$ and we are done. Otherwise $n\ge B-M+1/2$ since
$B-M$ is a half-integer.

Here $B>s>M$. If $K>M$ there is no nonempty clique to test.
For $K\le z\le M$, convexity of $t/(1-(B-s)t)$ in $t=1/(B-z)$
bounds it by the chord through the endpoints, giving

```math
 \frac{1}{s-z}\le
 \frac{(B-M)(B-K)}{r(s-K)}\frac{1}{B-z}
 -\frac{B-s}{r(s-K)}.
```

Summing, the reciprocal inequality bounds the left hand sum by

```math
 \frac{B-M}{r}
 -\frac{(n-(B-M))(B-s)}{r(s-K)}
 \le 2+\frac{1}{6r}-\frac{B-s}{2r(s-K)}\le 2.
```

The last inequality uses $3(B-s)\ge s-K$. Indeed
$3B+K-4s=B+K-2M+1/3$ and
$K\ge 3d^2/2-2d/3-1/6$, making this positive for $d\ge5$.
This proves the bound.

## Scope and checks

The subtree estimate replaces the fixed slack per label in the final
count of Liu, Wang and Shao. The rounding argument matters already at
degree five. There, $K=34$ and the chord has slope $4257/1280$ and
intercept $-39/640$. At 22 or more vertices it gives a sum at most
$2541/1280$. At most 21 vertices give a sum at most $63/32$.

OpenAI Codex derived the estimate and checked the rational inequalities
for degrees 5 through 1274. A second Codex agent checked the summation
over the tree. The argument uses the published switching claims and the
preprint's reciprocal bound. We have not rerun the latter's computer
certificate or formalized this proof.

The earlier component-size and center-deletion arguments at
https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-nesetril
give the conjectured number under additional hypotheses. The explicit
finite-degree bounds at https://doi.org/10.5281/zenodo.25408224 include
36, 55 and 78 colors for degrees five, six and seven. These comparisons
are limited to the sources checked. No priority claim is made.
