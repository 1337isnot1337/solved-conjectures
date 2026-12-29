# Linial’s path-partition conjecture: directed-cograph packing profiles

**Source update, 29 December 2026.** [Lei, Shi and Yang](https://arxiv.org/abs/2612.28170) report both Linial inequalities for all digraphs. This note records a structural result for the settings below. Berge’s assertion for a specified optimal partition is a separate question. See the [published account of joins and profile transfer](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/linial-path-partition-join-closure/README.md).

**Partial result.** Every directed cograph satisfies the weak Linial inequality, and one explicit path partition realizes every maximum packing size and every truncated-cost optimum. The general conjecture remains open. Direct written audit only; no independent review, formal verification, or priority claim.

Write $\lambda_t(D)$ for the maximum number of vertices covered by at most $t$ disjoint directed simple paths, with $\lambda_0=0$. A path partition with sorted lengths $L_i$ has a **universal profile** if $\lambda_t=\sum_{i\le t}L_i$ for every $t$ (zero padding).

## Packing-profile operations

**Ordered join.** If $A\to B$ adds all arcs from $A$ to $B$ and none back, then $\lambda_t(A\to B)=\lambda_t(A)+\lambda_t(B)$. Each path crosses at most once, so projecting onto either side leaves at most $t$ paths. Conversely concatenate any optimal packs by pairing as many paths as possible; the result has at most $t$ paths. If both factors have universal profiles, pair their full partitions in sorted rank order. The coordinatewise sums stay sorted and give a universal profile.

**Bidirected join.** Let $J=A\vee B$ add both arcs across each pair, with $b=|B|\le |A|+1$. For $t\ge1$, $\lambda_t(J)=b+\lambda_{t+b}(A)$. Deleting the at most $b$ vertices of $B$ from a $t$-pack splits it into at most $t+b$ paths in $A$. For the reverse inequality, take an optimal $(t+b)$-pack of $A$, covering $z\ge b-1$ vertices (singletons suffice for that bound). If this pack has more than $b+1$ paths, join $b+1$ of them using the $b$ vertices of $B$ as separators; the remaining paths bring the total to at most $t$. Otherwise join all the paths with one distinct $B$ vertex per seam and insert unused $B$ vertices into free slots between consecutive $A$ vertices or at either end. There are $z+1\ge b$ slots including the reserved seams. If $A$ is empty this is the immediate empty or singleton case. If $A$ has a universal profile, use its full partition and take the largest $b+1$ paths for the trunk, or all paths if fewer. The trunk is longest, and its first $t$ lengths sum to $b+\lambda_{t+b}(A)$, as required. No internal arcs of $B$ are used.

For disjoint union, allocate a total of at most $t$ paths among the factors. Sorting the union of two universal profiles gives a universal profile, since its first $t$ lengths maximize that sum over all allocations. These are the three standard directed-cograph operations; start from singletons to obtain the universal profile by induction.

## Weak Linial inequalities

For every digraph on $n$ vertices,
```math
\pi_k(D)=\min_{t\ge0}(kt+n-\lambda_t(D)).
```
For a fixed partition the same formula holds with $\lambda_t$ replaced by the sum of its first $t$ lengths; minimize at the number of paths of length greater than $k$. Exchange the two minima. Maximizing the first $t$ lengths over partitions gives $\lambda_t$, since any pack extends by singletons. Thus a universal profile realizes every $\pi_k$ as well.

If $A,B$ have universal profiles with sorted lengths $a_i,b_i$, the ordered join satisfies
```math
\pi_k(A\to B)=\max_{0\le j\le k}(\pi_j(A)+\pi_{k-j}(B)).
```
In fact its universal profile has lengths $a_i+b_i$. For each $i$, $\min(j,a_i)+\min(k-j,b_i)$ equals $\min(k,a_i+b_i)$ precisely when $j$ lies between $x_i=\min(k,a_i)$ and $y_i=\max(0,k-b_i)$, in either order, and is no larger elsewhere. All these intervals meet: $x_i$ decreases and $y_i$ increases, so intervals are nested within each group $x_i\ge y_i$ and $x_i\le y_i$. Across the groups, for an earlier $i$ and later $h$ we have $x_h\le x_i$ and $y_h\ge y_i$, so there is overlap. Pairwise overlap implies a common point, and the endpoints are integers. This proves the equality.

Stable color classes in the ordered join cannot cross the cut, so $\alpha_k$ is the maximum convolution of the factor $\alpha_j$. The ordered join therefore preserves the weak inequality for factors with universal profiles. The bidirected join preserves it by the [large-side closure theorem](linial-path-partition-join-closure.md), and the weak inequality adds under disjoint union. This completes the induction on directed cographs at every parameter.

The weak dual inequality follows as well. If $\chi_t$ is the minimum over colorings of the sum of class sizes truncated at $t$, the same transform yields $\chi_t(D)=\min_{k\ge0}(tk+n-\alpha_k(D))$ because partial colorings extend by singletons. For a universal path profile, $\lambda_t=\min_{k\ge0}(tk+n-\pi_k)$: choose $k$ between $L_{t+1}$ and $L_t$ (take $k=0$ beyond the number of paths and $k$ at least $L_1$ for $t=0$). Hence $\lambda_t\ge\chi_t$. This does not prove any assertion of strong orthogonality.

## The scalar ordered-join shortcut fails without a hypothesis

Consider the eight-vertex digraph specified by these outgoing lists: $0\to6$; $3\to4,6$; $4\to1,3,5$; $5\to3,4,6$; $7\to2,3$; no other arcs. Its packing profile is $(0,5,6,8,8,\dots)$.

A longest path has five vertices ($7,3,4,5,6$): there are at most the three middle vertices $3,4,5$, one source and one sink. A path from $0$ has at most two vertices. Two paths cover six by taking $7,2$ and $3,4,5,6$. If two paths cover seven, the omitted vertex must be one of the three sinks $1,2,6$. Both sources are then included and start their own paths. If $6$ is omitted, $0$ is alone and the other path cannot contain both $1,2$. If $1$ is omitted, the $0$ path must take $6$ (otherwise the other path has two sinks); the $7$ path must then go directly to $2$, missing the middle vertices. If $2$ is omitted, the $0$ path must likewise take $6$, and the other path needs $7,3$ followed by both $4,5$ and then $1$. This is impossible since the last edge must be $4\to1$ and $3\not\to5$. Three paths cover all eight: $0,6$; $7,2$; $5,3,4,1$.

Its sorted profile cannot be universal because successive differences $5,1,2$ increase at the end. The transform gives $\pi_1=3,\pi_2=5,\pi_3=6$. The ordered join of two copies has profile $(0,10,12,16,16,\dots)$, hence $\pi_3=9$, whereas the maximum convolution of the factor $\pi$ values at three equals eight. This is not a counterexample to Linial: the comparison is to a scalar shortcut, not to $\alpha_3$. It shows why the universal-profile hypothesis is substantive.

## Prior work and audit

The decomposition operations are standard; see [Gurski (2017)](https://iapress.org/index.php/soic/article/view/20170303/0). [Gurski et al.](https://doi.org/10.1007/s10878-021-00781-7) give linear-time minimum directed Steiner path covers and a directed Hamilton-path algorithm on cographs. The present statement is about maximum coverage at **every** budget, one common partition, and the resulting weak inequalities; no novelty is claimed for the minimum path count or Hamilton-path test. The [join note](linial-path-partition-join-closure.md) links Linial's original paper and the modern statement. Searched directed cographs, order and series composition, simultaneous truncated path partitions, and Greene–Kleitman formulations. No identical result or unrestricted resolution was verified; no priority claim.

Audit: path projection across a one-way cut uses at most one run per side per path; across a bidirected cut each removed vertex can add only one run; the exceptional budget $t=0$ is always zero; padding does not change a cost; all separator vertices are distinct. The obstruction checks the algebra, not a conjecture restricted to one numerical order.
