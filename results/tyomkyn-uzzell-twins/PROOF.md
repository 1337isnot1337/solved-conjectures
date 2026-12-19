# The sharp twin threshold in strong Turán stability

**Written theorem for [Tyomkyn–Uzzell, Problem 5.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf#page=22).**
[Counting lemma](COVERS.md) · [Constructions](CONSTRUCTIONS.md) ·
[Checks and sources](REVIEW.md)

An $`(r+1)`$-saturated graph is a finite simple graph with no
$`K_{r+1}`$ in which adding any missing edge creates one.
Two distinct vertices are twins when their open neighborhoods are
equal. Write $`t_r(n)`$ for the number of edges of the balanced
complete $`r`$-partite graph on $`n`$ vertices. Let $`M_r(n)`$ be the
maximum number of edges of a twin-free $`(r+1)`$-saturated graph
on $`n`$ vertices whenever such a graph exists.

**Theorem.** For each fixed integer $`r\ge2`$ and all sufficiently
large $`n`$ the maximum exists, and

```math
 \begin{aligned}
 t_r(n)-M_r(n)&=c_r n\log_2 n+O_r(n),
 \\ c_2&=1,
 \qquad c_3=\frac{2}{\log_2 6},
 \qquad c_r=\frac{1}{\log_2(r-1)}\quad(r\ge4).
 \end{aligned}
```

Indeed, every coefficient strictly below the one displayed forces
twins for all sufficiently large orders. Every larger coefficient
allows twin-free examples for all sufficiently large orders. This
determines the requested **supremum** without needing to decide
attainment at equality. The corresponding preprint statement is
[Problem 3.12](https://arxiv.org/pdf/1409.8665v1#page=11).

We prove the lower bound on the deficit. The [constructions](CONSTRUCTIONS.md)
prove the reverse bound. We give the lower bound in a form also
covering vertices without twins in a general graph. If $`s(G)`$ is
the number of such vertices, then every $`(r+1)`$-saturated graph satisfies

```math
                t_r(n)-e(G)\ \ge\ c_r\, s(G)\log_2 n-O_r(n).    \tag{1}
```

This inequality is relevant to the separate Question 5.3 in the paper.
It does not determine the exact minimum in that question.

## 1. A large complete core and the cost of missing neighbors

Write $`D=t_r(n)-e(G)`$. We may assume $`0\le D\le 2n\log_2 n`$ by
Turán's theorem and the triviality of (1) at larger deficits. All
estimates below hold for fixed $`r`$.

By [Popielarz, Sahasrabudhe and Snyder, Theorem 1.2](https://arxiv.org/pdf/1608.04675v3#page=2),
a saturated graph with this deficit has a complete $`r`$-partite
subgraph on all but $`O_r(D n^{-1/r})`$ vertices. Use its parts
$`U_1,\ldots,U_r`$, of sizes $`u_i`$, as the core. Let $`Z`$ be the
remaining vertices, and put

```math
          z_0=|Z|=O_r(n^{1-1/r}\log n)=o(n/\log n).
```

The core may be taken induced. The [proof on pp. 9–11](https://arxiv.org/pdf/1608.04675v3#page=10)
starts with an induced $`r`$-partite graph and deletes vertices
covering the missing cross pairs. In particular all parts will be nonempty by the estimate

```math
                   u_i=n/r+o(n/\log n).                  \tag{2}
```

Indeed deleting $`Z`$ from $`G`$ removes at most $`nz_0`$ edges. The identity

```math
 \sum_{i\lt j}u_i u_j
   = \frac{r-1}{2r}(n-z_0)^2
     -\frac12\sum_i \big(u_i-(n-z_0)/r\big)^2
```

bounds each deviation from the core average by
$`O_r(\sqrt{nz_0+D+1})=o(n/\log n)`$, proving (2).

For $`v\in U_i`$ let its profile be $`N_G(v)\cap Z`$. Set $`Z_i`$
equal to the union of the profiles of part $`i`$, and write

```math
 \begin{aligned}
 b_z&=r-1-|\{i:z\in Z_i\}|,\qquad B=\sum_{z\in Z} b_z,
 \\ C_i(v)&=Z_i\setminus N_G(v),\qquad d_i=\mathbb E |C_i(v)|,
 \end{aligned}
```

where the expectation uses a uniform random vertex of $`U_i`$.
Each outside vertex misses at least one entire part, since the core
is complete between parts. Thus $`b_z\ge0`$. Assign every outside
vertex to one part that it misses entirely, choosing arbitrarily
when there is more than one. This extends the core partition to
the whole graph.

**Internal edges are negligible.** Fix $`\eta=1/(10r)`$. There are
$`O_r(\log n)`$ vertices with degree at most
$`(1-1/r-\eta)n`$. Indeed removing any $`h`$ of them gives

```math
 D\ge t_r(n)-t_r(n-h)-h(1-1/r-\eta)n
     \ge \eta hn-h^2/2-O_r(1).
```

Taking $`h=\lceil(4/\eta)\log_2 n\rceil`$ would contradict our bound on
$`D`$. If two outside vertices of higher degree assigned to the same
part were adjacent, each would miss at most $`\eta n+o(n)`$ vertices
of the other core parts in total by (2). They would have a common
neighbor in each other part. These neighbors together with the two
vertices give a forbidden clique. No outside vertex is adjacent to
the core in its assigned part. Hence internal edges number at most
$`O_r(z_0\log n)=o(n)`$.

The total capacity of cross pairs in our partition is at most
$`t_r(n)`$. A vertex of $`Z`$ has $`b_z`$ further entirely missed
parts besides its assigned one. Each remaining missing cross pair
between that vertex and an available core part is counted by the
corresponding $`C_i(v)`$. Ignoring other missing pairs gives

```math
 D\ \ge
 \big(\min_i u_i\big)\left(B+\sum_{i=1}^r d_i\right)-o(n). \tag{3}
```

## 2. Why the missed sets are minimal covers

A part sees an outside clique if some profile there contains it.
A clique of size $`a`$ can be seen in at most $`r-a`$ parts, since
witnesses in different parts are mutually adjacent. This is exactly
the hypothesis of the [counting lemma](COVERS.md).

Let $`\mathcal H_i`$ consist of the inclusion-minimal outside cliques
of size at most $`r`$ contained in $`Z_i`$ and unseen in part $`i`$.
Each $`C_i(v)`$ meets every such clique. To prove minimality take
$`z\in C_i(v)`$. Saturation gives an $`(r-1)`$-clique of common neighbors
of $`v,z`$. Its core members are all in parts other than $`i`$.
Let $`T`$ consist of its outside members together with $`z`$.
Then $`T\subseteq Z_i`$ is a clique and
$`T\cap C_i(v)=\{z\}`$. If a vertex of $`U_i`$ saw $`T`$ it would
also see all the core members of the witness and hence complete a
$`K_{r+1}`$. Thus $`T`$ is unseen. It contains a member of
$`\mathcal H_i`$, which necessarily meets $`C_i(v)`$ just in $`z`$.
This supplies a private hyperedge for each missed vertex.

## 3. Entropy and the deficit

Write $`H_i`$ for the base-two Shannon entropy of $`C_i(v)`$, and
put $`q=q_r`$ as in the [counting lemma](COVERS.md), so
$`1/\log_2(1/q)=c_r`$. If a cover $`C`$ occurs with probability
$`p_C>0`$, apply concavity of the logarithm to
$`q^{|C|}/p_C`$. This gives

```math
 H_i+d_i\log_2 q
   \le \log_2\sum_{C:p_C>0}q^{|C|}
   \le \log_2 W(\mathcal H_i;q).
```

Using the simultaneous bound $`\prod_i W(\mathcal H_i;q)\le q^{-B}`$
and rearranging yields

```math
                     B+\sum_i d_i\ge c_r\sum_i H_i.      \tag{4}
```

Vertices of one core part have identical neighborhoods in the core.
Each vertex there without a twin therefore contributes a probability
atom of mass $`1/u_i`$ to the profile distribution. Write $`s_i`$
for the number of such vertices in that part. We have

```math
 H_i\ge \frac{s_i}{u_i}\log_2 u_i,\qquad
 \sum_i s_i\ge s(G)-z_0 .
```

Since $`\min_j u_j/u_i=1-o(1/\log n)`$ by (2) and
$`z_0\log n=o(n)`$, inserting these bounds into (3) and (4)
gives (1). In a twin-free graph $`s(G)=n`$, as required.
