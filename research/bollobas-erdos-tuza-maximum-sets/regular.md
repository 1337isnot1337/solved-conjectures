# When does a degree condition force a power saving?

Let $G$ be a finite simple graph with $n$ vertices, independence number $\alpha$, minimum degree $\delta$ and maximum degree $\Delta$. Write $h(G)$ for the least number of vertices hitting all independent sets of size $\alpha$.

**Theorem.** Fix $0<\lambda\le 1$, $0\le\rho<1$ and $c>0$. Consider all graphs with

```math
 \delta\ge\lambda\Delta,\qquad \delta\ge\rho n,\qquad
 \alpha\ge cn.
```

Put

```math
 c_*=\frac12\min\left\{\frac1{1+\lambda},1-\rho\right\}.
```

* If $`c<c_*`$, for every sufficiently large $n$ there are such graphs with $h(G)\gg n/(\log n)^{75}$.
* If $`c\ge c_*`$, all such graphs have $h(G)=O_c((n\log(2n))^{2/3})$. If also $\rho>0$, the bound is $O_{c,\rho}(\sqrt n\log(2n))$.
* If $`c>c_*`$ and $\rho>0$, then $h(G)=O_{c,\lambda,\rho}(1)$.

In particular a power saving from the trivial upper bound $n$ begins **at one quarter** for regular graphs without a minimum density restriction. For dense regular graphs with $0<\rho\le 1/2$, one quarter separates a near-linear lower bound from a constant upper bound, with a square-root times logarithm upper bound at one quarter itself. The lower bound in this range can always be attained at degree at least $n/2$.

This answers both specific questions in [Bai–Chang–Yan, version 1, Problem 7.1](https://arxiv.org/pdf/2608.18963v1#page=16). The constant bound above $1/4$ holds. The proposed square-root bound up to logarithms throughout $2c+\rho\le1$ fails. [That manuscript was withdrawn](https://arxiv.org/abs/2608.18963v2). We prove what we need here. We do not determine the full asymptotic order asked for there. In particular the [Bollobás–Erdős–Tuza question](https://github.com/1337isnot1337/solved-conjectures/issues/1631) about sublinearity at every fixed positive ratio remains open.

## 1. Two counting facts

For a nonempty family $\mathcal F$ of maximum independent sets let $U$ be its union and $D$ its intersection. We use Hajnal's inequality

```math
 |U|+|D|\ge 2\alpha .
```

Indeed start with one maximum set. When adjoining another one $I$, observe that $D\cup(I\cap U)$ is independent, since each old member of the union belongs to a set containing all of $D$. Thus $|D\setminus I|\le |I\setminus U|$. The loss from the intersection is at most the gain in the union.

Suppose $\delta>0$, as otherwise a single isolated vertex meets every maximum set. Write

```math
 s=\frac{\Delta}{\Delta+\delta},\qquad S=sn.
```

For every set $U$ we have

```math
 \sum_{v\in U} d_U(v)
 \ge \delta |U|-\Delta(n-|U|)
 =(\Delta+\delta)(|U|-S),                    \tag{1}
```

where $d_U(v)$ counts neighbors in $U$. Indeed at most $\Delta(n-|U|)$ edges leave $U$.

## 2. A constant bound by counting tuples

Here is the main upper bound. If $\eta=2\alpha/n-s>0$, then with $p=2n/(\Delta+\delta)$,

```math
 h(G)\le 2p(2/\eta)^{p+1}.                    \tag{2}
```

For intuition, consider all maximum sets still avoiding the vertices chosen so far. A tuple contained in one of these sets can be extended by any vertex in the union of its witnesses. When that union is small, many vertices belong to **every** witness. When it is large, (1) guarantees extensions that reduce its size. We count all possible extensions together, so we can choose one vertex that eliminates many tuples.

Let $\mathcal F$ be any nonempty family of maximum sets. Call an ordered tuple $X$ feasible if the family $\mathcal F_X$ of members containing all its entries is nonempty. Allow repetitions and the empty tuple. Denote the union and intersection of $\mathcal F_X$ by $U_X,D_X$. Put $x_X=|U_X|/n-s$. The feasible children are exactly $Xv$ with $v\in U_X$, and

```math
 x_{Xv}\le x_X-d_{U_X}(v)/n.                 \tag{3}
```

In fact the new union lies inside the old one and avoids every neighbor of $v$.

Set $b=\eta/2$ and use the decreasing convex function

```math
 w(x)=
 \begin{cases}
 (b/p)(b/x)^p & x\ge b,
 \\ b/p+b-x      & x\le b .
 \end{cases}
```

The pieces have the same value and derivative $-1$ at $b$. We claim

```math
 w(x_X)\le\frac{|D_X|}{n}
   +\frac1{2n}\sum_{v\in U_X} w(x_{Xv}).     \tag{4}
```

If $x=x_X\le b$, then $p\ge1$ and $w(x)\le\eta-x\le |D_X|/n$ by Hajnal's inequality. If $x>b$, the tangent line and (3) give

```math
 \sum_{v\in U_X} w(x_{Xv})
 \ge w(x)\left(|U_X|+\frac{p}{nx}\sum_{v\in U_X}d_{U_X}(v)\right)
 \ge 2n w(x)
```

by (1) and the definition of $p$. This proves (4).

Iterate (4) from the empty tuple. The total weight at depth $k$ is at most $2^{-k}$ since each tuple there has weight $(2n)^{-k}$. As $w$ is bounded on $[-s,1-s]$, the remainder tends to zero. We get

```math
 \sum_{X\ \mathrm{feasible}} (2n)^{-|X|}\frac{|D_X|}{n}
 \ge w(x_\varnothing)\ge w(1)= b^{p+1}/p.
```

Now define the potential of a family to be the sum of $(2n)^{-|X|}$ over its feasible tuples. This is at most 2. Upon discarding all members containing a vertex $u$, a previously feasible tuple disappears exactly when $u\in D_X$. The last display bounds the **average decrease** over the $n$ choices of $u$. Some vertex achieves at least this decrease. Apply this step repeatedly, starting with all maximum sets, until none remain. Each step adds one vertex to a transversal and the total decrease is at most 2. This proves (2).

For the other strict inequality $2\alpha>n-\delta$, every feasible one-term tuple $v$ has $|U_v|\le n-\delta$, hence $|D_v|\ge 2\alpha-n+\delta$. There are at least $\alpha$ feasible vertices as long as the family is nonempty. Thus each step can destroy at least $\alpha(2\alpha-n+\delta)/n$ feasible vertices by averaging. This gives a constant bound whenever $2c+\rho>1$. See also the sharper counting bound in [Bai–Chang–Yan v1, Theorem 4.1](https://arxiv.org/pdf/2608.18963v1#page=9).

Together these prove the third part of the theorem, since $s\le 1/(1+\lambda)$ and for $\rho>0$ we have $1\le p\le1/\rho$.

## 3. Including the boundary

Here we adapt [Alon's container and deletion argument](https://arxiv.org/pdf/2103.05998v2#page=5). We keep shrinking the excess over $S$ down to less than one, instead of stopping a fixed fraction of $n$ above it.

### Deletion estimate

Suppose $\alpha\ge cn$ and there are $L\ge1$ vertex sets of size at most $2\alpha+g$, $g\ge0$, such that every maximum set is contained in at least one of them. Then

```math
 h(G)=O_c\left(g+\sqrt{n\log(4L)}\right).     \tag{5}
```

Take $t=\lceil(8/c)(g+\sqrt{n\log(4L)})\rceil$. If $t>cn/2$, the trivial bound $n$ suffices. Otherwise take two rounds of $t$ independent uniform draws from $V(G)$ with replacement.

Fix one of the $L$ sets $C$ containing a maximum set. At each draw of the first round the conditional probability of seeing a previously undrawn vertex of $C$ is at least $c/2$. Consequently the chance of fewer than $ct/4$ such distinct vertices is at most $\exp(-ct/16)$ by binomial domination and the Chernoff bound. Off this exceptional event, the union of the maximum sets inside $C$ surviving the first round has size at most

```math
 2\alpha+g-ct/4\le 2\alpha-ct/8 .
```

If any survive, at least $ct/8$ vertices are common to them by Section 1. The conditional chance of missing all these in the second round is at most $\exp(-ct^2/(8n))$. The two failure bounds sum to at most $2\exp(-ct^2/(16n))<1/L$. The union bound proves (5), using the distinct vertices drawn.

### Constructing the sets

For a maximum independent set $I$, start with $U=V(G)$ and an empty record $F$. While $|U|>S$, take a maximum-degree vertex $v$ of $G[U]$, resolving ties by a fixed order.

* If $v\notin I$, delete just $v$ from $U$.
* If $v\in I$, record $v$ in $F$ and delete it and its current neighbors from $U$.

By (1), each recorded step removes at least $1+(\delta/n)(|U|-S)$ vertices. Thus until termination the positive excess shrinks by a factor at most $1-\delta/n$ per record. After $\lceil(n/\delta)\log n\rceil$ records the excess is at most one, so

```math
 |F|\le k=1+\lceil(n/\delta)\log n\rceil .
```

The final $U$ is determined by $F$ alone. Replay the procedure, testing membership in $F$ whenever a vertex comes up. As $I\subseteq U\cup F$, we have at most $(n+1)^k$ containers of size at most $S+k$. Formula (5) gives, with $z_+=\max(z,0)$,

```math
 h(G)=O_c\left((S-2\alpha)_+
              +\frac{n\log(2n)}{\sqrt\delta}\right).       \tag{6}
```

Also $h(G)\le\delta+1$ since the closed neighborhood of any vertex hits every maximum set. If $2\alpha\ge S$, splitting at $\delta=(n\log(2n))^{2/3}$ gives the asserted bound for unrestricted degree. Under $\delta\ge\rho n$ with $\rho>0$ use (6) directly.

For the other possible boundary take $C_v=V(G)\setminus N(v)$ for each $v$, where $N(v)$ is the open neighborhood. Every maximum set lies in $C_v$ for any of its vertices $v$. Thus

```math
 h(G)=O_c\left((n-\delta-2\alpha)_+
              +\sqrt{n\log(2n)}\right) .                  \tag{7}
```

If $`c\ge c_*`$, either $2\alpha\ge S$ or $2\alpha\ge n-\delta$. This proves the second part of the theorem. In fact (6), (7) and the closed-neighborhood bound give $h(G)=o(n)$ along every sequence satisfying the degree conditions and $`\alpha\ge c_* n-o(n)`$.

## 4. Sparse starting graphs

For each fixed $0<a<1/2$ and all sufficiently large $v$ we can take the graphs of the [logarithmic lower bound](logarithms.md) on $v$ vertices with

```math
 \alpha\ge av,\qquad h\gg v/(\log v)^{75},
 \qquad \Delta=o(v).                                      \tag{8}
```

Here is the adjustment for the last property. In the second application in that proof, use $\mu=1-1/\log v$, with $b=Q=\lceil(\log_2 v)^3\rceil$ and $N=\lfloor\mu v/b\rfloor$. Choose the fixed inner density strictly between $a$ and $1/2$. The [order estimate](amplification.md#3-size) $Nb+O(N/Q)$ leaves $o(v)$ vertices to add and does not exceed $v$. The same calculations of independence number and hitting number still apply.

There are no edges between different blocks and only $O(N/Q)$ auxiliary vertices. Each auxiliary vertex has at most one neighbor per block, since only [a test at a single position](assignment.md#3-which-vertices-a-sender-marks) touches blocks. Thus the maximum degree before padding is at most $b+N+O(N/Q)=o(v)$. To pad, take two nonadjacent old vertices and join a new clique of the required size to the union of their closed neighborhoods. An independent set using one clique vertex can replace it by both old vertices and grow. The maximum sets are unchanged, and all degrees are still $o(v)$. This proves (8). The minimum degree tends to infinity by the closed-neighborhood bound.

## 5. A regular completion at every order

Let $1/2\le\theta<1$ be fixed and assume $c<(1-\theta)/2$. We construct regular examples with degree at least $\theta n$. Take the least even integer $m\ge\theta n$ and write $v=n-m$. Apply (8) on a vertex set $A$ of size $v$ with a fixed $a$ satisfying $c/(1-\theta)<a<1/2$. The independence number is already greater than $cn$ for large $n$.

Add $m$ vertices $B$. We want every degree to be exactly $m$. For an old vertex $i$ of old degree $d_i$, join it to all of $B$ except $d_i$ vertices. Choose the exceptions by traversing a cyclic list of $B$ consecutively, always resuming where the preceding vertex stopped. There are no repeats for any one $i$ since $d_i<m$. Write

```math
 \sum_{i\in A}d_i=qm+r,\qquad 0\le r\lt m .
```

Thus $r$ vertices in $B$ were skipped $q+1$ times, the others $q$ times. We have $q\to\infty$ and $q=o(m)$ by (8) and the minimum-degree observation. Also $r$ is even. The required degrees inside $B$ are $\ell+1$ at the first $r$ vertices and $\ell$ elsewhere, with

```math
 \ell=m-v+q .
```

On a cycle of length $m=2u$ join all pairs at cyclic distance at most $k=\lfloor\ell/2\rfloor$. For large $n$ we have $k\to\infty$ and $k<u-2$ because $m-\ell=v-q$ grows linearly. Two disjoint perfect matchings remain available outside this power of a cycle.

1. Pair $i$ with $u+i$ for $0\le i<u$.
2. Pair $i$ with $u+\pi(i)$, where $\pi$ swaps successive pairs of indices, using a 3-cycle on the last three if $u$ is odd. It has no fixed point and $|\pi(i)-i|\le2$, so these distances are at least $u-2$.

If $\ell$ is odd add the first matching. In either case add $r/2$ edges of the second. Relabel this graph on $B$ so their endpoints are the $r$ vertices with extra skips. This completes an $m$-regular graph.

Any independent set meeting $B$ uses at most $q+1$ vertices of $A$ by considering a single chosen vertex of $B$. It uses at most $m/(k+1)$ of $B$ by cyclic spacing. The sum is $o(n)$. Thus every maximum set lies in $A$ and the old hitting number is preserved.

## 6. Finishing the lower bound

Set $`\tau=\max\{\lambda/(1+\lambda),\rho\}`$, so $`c_*=(1-\tau)/2`$. If $\tau\ge1/2$, use Section 5 with $\theta=\tau$. If $\tau<1/2$ and $c<1/4$, Section 5 with $\theta=1/2$ still works.

In the remaining case choose $\tau<\theta<1/2$ with $c<(1-\theta)/2$. Take $v=\lfloor(1-\theta)n\rfloor$ old vertices as in Section 5. Join them completely to $n-v$ new vertices, with the latter inducing a disjoint union of cliques of size $\lceil\sqrt n\rceil$ and possibly one smaller clique. Every maximum independent set is old, since the independence number on the new side is $O(\sqrt n)$. We have $\delta/n\to\theta$ and $\Delta/n\to1-\theta$ by (8). Thus $\delta\ge\rho n$ and $\delta\ge\lambda\Delta$ for large $n$. This proves the theorem. $\square$

See the [source comparison, review and tests](regular-review.md).
