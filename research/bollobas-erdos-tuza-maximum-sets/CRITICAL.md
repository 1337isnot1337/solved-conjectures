# Dense critical graphs suffice for hitting maximum independent sets

Write $\alpha(G)$ for the independence number of a finite simple graph and
$h(G)$ for the least size of a vertex set meeting every independent set of
size $\alpha(G)$. A graph is **$\alpha$-critical** if deleting any single
edge increases the independence number.

**Reduction.** Fix $0<\varepsilon<1$. The question whether $h(G)=o(n)$
whenever $\alpha(G)\ge cn$, for each fixed $c>0$, is equivalent to its
restriction to $\alpha$-critical graphs having *all* the following properties.

* The vertex connectivity is at least $(1-\varepsilon)n$.
* Some clique has size at least $(1-\varepsilon)n$.
* Some triangle dominates the graph. That is, every vertex outside the triangle
  has a neighbor in it.

The density constant $c$ is allowed to change. For the unrestricted question
see [Alon, Conjecture 1.2](https://arxiv.org/pdf/2103.05998v2#page=2)
and [the tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1631).
This is a reduction, and the unrestricted question remains open.

## Quantitative statement

Let $G$ have $n$ vertices and $a=\alpha(G)\ge4$. For any integer $t\ge4$
there is an $\alpha$-critical graph $H$ on $N$ vertices such that

$$
 n\le N\le (t+2)t^2 n,\qquad \alpha(H)=a,\qquad h(H)\ge h(G).
$$

It contains a clique $X$ of size $t^3n$ such that every vertex outside $X$
sees at least $(t-2)t^2n$ vertices in $X$. The clique splits into $t$ equal
parts, and a vertex from each of any three distinct parts forms a dominating
triangle. All the original maximum independent sets survive. If $G$ is itself
$\alpha$-critical, it survives as an induced subgraph.

The point of the construction is to make **every** edge incident with the
large clique individually necessary. Adding many neighbors and then taking
an edge-minimal graph of the same independence number alone gives no such
guarantee.

## A pair of arrays

Put $L=a-1$ and $q=\lceil n/L\rceil$, so $L\ge3$ and $q\ge2$. An array
has one vertex at each position $(i,u)$ in $[L]\times\mathbb Z/q\mathbb Z$.
Each row is a clique and there are no other internal edges. An array has
independence number $L$.

Use the following rule between a first array and a second array. A vertex
$(i,u)$ of the first and a vertex $(j,v)$ of the second are **nonadjacent**
exactly when

$$
 v=u+\mathbf 1_{i=j}\pmod q.                                      \tag{1}
$$

Every one vertex on either side is compatible with a full independent
$L$-set on the other side, since it allows exactly one value in every row.
Moreover the union of the arrays has independence number $L+1$.

To prove the upper bound, take $s$ vertices on the first side in an
independent set. If $s\le1$, the claim follows from the row bound.
For $s\ge2$ the chosen rows are distinct. If their values are equal, the
only rows on the second side that can be used are the $L-s$ other rows.
If the values are not all equal, an allowed row $j$ on the second side must
be a selected row of the first side. All selected values except the one at
$j$ must be equal, and the value at $j$ must differ from them. For $s=2$
there are at most two such rows, so the total is at most $4\le L+1$.
For $s\ge3$ there is at most one, also giving the bound.

We may replace the first array by $G$ with any injective assignment of its
vertices to the $Lq$ positions, keeping precisely its own edges internally.
The same upper bound applies. Indeed, two vertices in a repeated row have
different values and by (1) have no common nonneighbor on the second side.
With no vertex on that side we use $\alpha(G)=L+1$. With distinct rows the
previous argument applies. Each individual original vertex still allows an
independent $L$-set on the other side.

## The graph before trimming

For every two-element subset $P$ of $[t]$ take two arrays $A_P,B_P$.
Take also $G$ with the assignment just described. Between these disjoint
pieces put all edges, with exactly the following exceptions.

1. Between $G$ and each $A_P$ use (1), with $G$ first.
2. Between $A_P$ and $B_Q$ for $P\cap Q=\varnothing$ use (1), with $A_P$
   first.

Thus an independent set meets at most two pieces. If it meets two, they
are one of the pairs just analyzed. Its size is at most $a$.

Add a clique $X$ with parts $X_1,\ldots,X_t$, each of size $R=t^2n$.
Every vertex of $X_i$ is adjacent to all of $G$ and to all vertices of
both arrays indexed by $P$ if $i\notin P$. It has no neighbors in the
arrays indexed by $P$ if $i\in P$.

An independent set meeting $X_i$ can use only one clique vertex and one
array, since all array indices allowed with it contain $i$. Hence its size
is also at most $1+L=a$. The original graph attains $a$.

## Criticality and size

For each edge incident with $X$ we exhibit $L$ independent vertices
nonadjacent to **both** endpoints. Deleting the edge then gives an
independent set of size $L+2=a+1$.

* For two clique vertices in parts $i,j$, choose any array whose index
  contains both indices. This includes the case $i=j$.
* For a vertex of $X_i$ and a vertex of $G$, choose any $A_P$ with
  $i\in P$ and use the full set permitted by (1).
* For a vertex of $X_i$ and a vertex of an array indexed by $P$, we
  have $i\notin P$. Choose $j$ outside $P\cup\{i\}$, possible since
  $t\ge4$. Take the opposite type of array indexed by $\{i,j\}$.
  It is anticomplete to $X_i$, and (1) in the appropriate direction
  supplies the full set.

Delete edges one at a time whenever this preserves the independence number,
until none can be deleted. Every displayed witness remains valid after
other edges are deleted. Thus every edge incident with $X$ remains. The
same holds for any edge already critical in the original $G$, by its
original witness. The resulting $H$ is $\alpha$-critical. Its family of
maximum sets includes the original one, so any transversal restricts on
$V(G)$ to a transversal there.

Since $Lq<n+L\le2n$,

$$
 N=n+2\binom{t}{2}Lq+tR\le(t+2)t^2n.
$$

Each outside vertex misses at most two parts of $X$, proving the triangle
assertion. After the deletion of fewer than $(t-2)R$ vertices the remaining
clique is nonempty and every remaining outside vertex is adjacent to it.
This proves connectivity at least $(t-2)R$.

Finally, take $t\ge4/\varepsilon$. The connectivity and the clique size
are both at least $(1-4/(t+2))N$. A sequence with $\alpha(G)\ge cn$ and
$h(G)\ge\delta n$ therefore gives one in the stated class with both
constants divided by at most $(t+2)t^2$. This proves the reduction.
In particular the existing [near-linear lower bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bollobas-erdos-tuza-maximum-sets/logarithms.md)
also gives $\alpha(H)=\Omega_\varepsilon(N)$ and
$h(H)=\Omega_\varepsilon(N/(\log N)^{75})$ along unbounded orders in this
restricted class.
