# Testing a palette with linearly many shadows

The [palette test](palette.md) works with **at most $2r-2$ shadows per selected vertex** for $r\ge2$. The auxiliary graph can be shared by all the selected vertices. A second construction uses $O_\epsilon(r)$ shadows per selected vertex and only $O_\epsilon(r^{2+\epsilon})$ auxiliary vertices for any fixed $\epsilon>0$. Both estimates hold regardless of the number of colors available to an adversary.

## Statement for the order problem

Fix a triangle-free $k$-chromatic graph $G$ of order $n$. Take $1\le r<k$. Let $\tau_r(G)$ be the minimum size of a set meeting

```math
 W(f,A)=\{x:[k]\setminus f(N_G(x))\subseteq A\}
```

for every proper coloring $f$ into $[k]$ and every $r$-set $A$ of labels. Each such set is nonempty. In fact, for any color in $A$, some vertex of that color sees all other colors. Otherwise its whole independent color class can move one vertex at a time to other colors.

**Theorem.** With $h$ as in [Erdős 1013](https://www.erdosproblems.com/1013), for $2\le r<k$ we have

```math
\begin{aligned}
 h(k+1)&\le n+(2r-2)\tau_r(G)+O(r^4\log^2 r),
 \\ h(k+1)&\le n+O_\epsilon\!\left(r\tau_r(G)+r^{2+\epsilon}\right).
\end{aligned}
```

There is also a bound $`n+O(r\log^2 r\,\tau_r(G)+r^2\log^3 r)`$ with an absolute constant. Consequently, on minimum graphs, it suffices for the ratio limit to have $r\tau_r(G)=o(n)$ for some $r\le k^{1-\delta}$, with fixed $\delta>0$. Choose $\epsilon$ so that $(1-\delta)(2+\epsilon)<2$ and use the known order $h(k)=\Theta(k^2\log k)$ [recalled here](PRIOR.md). The argument permits different graphs and different $r$ at every $k$. **We have not proved the needed transversal estimate.**

## Two costs

Use a triangle-free graph $D$ with independent sets $B_1,\dots,B_q$ such that in **any** proper coloring of $D$, at least one $B_i$ sees $r$ or more colors. For each selected $x$ and each $i$, add one new vertex with neighborhood $N_G(x)\cup B_i$ in the disjoint union of $G$ and $D$. No two new vertices are adjacent. The result is triangle-free. In a proposed $k$-coloring choose $r$ colors $A$ seen on one $B_i$, then a selected $x\in W(f,A)$. The corresponding new vertex has no available color. Taking an induced subgraph of minimum order still requiring at least $k+1$ colors gives the claimed chromatic number exactly. This implication does not need $\chi(D)=r$.

The number of added vertices is $q\tau_r(G)+|V(D)|$. The dependence of both coefficients on $r$ matters when $r$ grows. In this model one must have $q\ge r$. Otherwise color every vertex belonging to some set by the first such index and extend arbitrarily with fresh colors outside the union. Also $|V(D)|\ge h(r)$ since $\chi(D)\ge r$. These are lower bounds on the two costs of **this test**, not on general chromatic lifts.

Both constructions use the following observation. On $m$ vertices take any set of permissible edges. Independently sample them with probability $p=1/(2\sqrt m)$ and condition on the absence of all triangles. For any $b$ specified permissible edges the conditional probability of missing them all is at most

```math
 \exp(-pb/2).
```

To prove this, forbid any of the edges already tested, and fix a remaining permissible edge $uv$. Condition first on there being no triangle among the other edges. For any third vertex, the chance that its two edges to $u,v$ are both present is at most $p^2$. Indeed the conditioning event is decreasing, so its likelihood given both present is no greater than its unconditional likelihood, by coupling. The probability $a$ that adding $uv$ is safe under this conditioning is at least $1-mp^2=3/4$. Thus after conditioning on triangle-freeness the chance of $uv$ is $pa/(1-p+pa)\ge p/2$. Multiplying successive miss probabilities proves the bound. All the conditioning events have positive probability.

## Fewer than twice as many tests as colors

Take $q=2r-2$. There is a triangle-free graph $F$ on $m=O(r^2\log^2 r)$ vertices with an edge between every two subsets of size at least $m/(r-1)$, even when they overlap. Indeed, sample as above on the complete graph. From any two such sets pick disjoint subsets of size $b=\lfloor m/(2r)\rfloor$, choosing the first one arbitrarily. The chance of an empty rectangle between two disjoint $b$-sets is bounded in total by

```math
 \binom mb^2\exp(-pb^2/2)<1
```

for $m=\lceil C r^2\log^2(2r)\rceil$ and a sufficiently large absolute $C$. Here $2\log(em/b)=O(\log(2r))$ and $pb/2$ exceeds that quantity by increasing $C$.

Index groups of $m$ vertices by the singletons and unordered pairs of $[q]$. In each group index the vertices by $V(F)$. Join $(S,u)$ and $(T,v)$ if $S\cap T=\varnothing$ and $uv\in E(F)$. Projection to $F$ excludes triangles. The set $B_i$ of vertices whose index set contains $i$ is independent.

Suppose every $B_i$ sees at most $r-1$ colors. Pick a most frequent color for each group. It occurs on at least $m/(r-1)$ vertices. Disjoint groups cannot pick the same color by the property of $F$. Thus the index sets picking any given color form a pairwise intersecting family of singletons and pairs.

Such a family has size at most the size of its union. If it has a common point, it consists of a subfamily of a star and possibly its central singleton. Otherwise it consists of the three edges on three points. Counting the incidences of indices and picked colors now gives

```math
 q(r-1)\ \ge\ \sum_{i=1}^q |\{\text{picked colors at }i\}|
 \ \ge\ q+\binom q2=\frac{q(q+1)}2,
```

which is impossible. This proves the first bound. For $r=2$ one can simply use the three-vertex construction in [the original note](palette.md).

## Nearly quadratic auxiliary order

Here is a second construction, using random sets before sampling the edges. The proof includes explicit parameters to allow $s$ to vary. Take an integer $s\ge2$ and put

```math
 q=16s^2r,\qquad
 a=r(16r)^{1/(s-1)},\qquad
 L=\log(qr+1),\qquad
 m=\left\lceil 4096a^2L^2+16qrL\right\rceil .
```

Give each of $m$ vertices $v$ an independent, uniform $s$-subset $S_v$ of $[q]$. Later we permit only edges between disjoint sets, so the stars $`B_i=\{v:i\in S_v\}`$ are independent. We want to defeat every assignment of labels to the vertices for which each star sees fewer than $r$ labels. Such an assignment uses at most $qr$ labels, so rename them in $[qr]$.

### A simultaneous estimate

Consider any lists of at most $r$ labels per index. For each label $c$ let $T_c$ be its set of indices and let $x_c=|T_c|/q$. We have $\sum_c x_c\le r$. Call a label small if $x_c<(16r)^{-1/(s-1)}$. For each remaining label take an arbitrary $s$-set $R_c$ of indices. There are at most $a$ remaining labels.

We can choose the $S_v$ so that for **every** such choice of lists and sets, fewer than half the vertices satisfy at least one of these tests:

* $S_v\subseteq T_c$ for some small label $c$.
* $S_v\subseteq T_c$ and $S_v\cap R_c\ne\varnothing$ for some remaining $c$.

For fixed lists and sets the first probability is at most $\sum_{\text{small }c}x_c^s\le 1/16$. For a specified element of $R_c\cap T_c$, its chance of being chosen is $s/q$. Conditional on choosing it, the chance of all other choices lying in $T_c$ is at most $x_c^{s-1}$ by sampling without replacement. Thus the second probability is at most

```math
 \frac{s^2}{q}\sum_c x_c^{s-1}\le \frac1{16}.
```

The chance at least half the vertices pass either test is at most $2^m(1/8)^{m/2}$. We can encode all lists by $qr$ slots, with blanks allowed, and all remaining sets by at most $sa\le qr$ further slots since $a\le16r^2$. The number of choices is at most $\exp(2qrL)$. The union bound is strictly less than one by the choice of $m$.

### Defeating all assignments

Fix sets with that simultaneous property. For a proposed assignment use its actual star lists. A vertex labeled $c$ has $S_v\subseteq T_c$. In each nonempty remaining label class choose a representative whose set $R_c$ meets the largest number $b_c$ of sets in the class. For an empty class use any set and $b_c=0$. If $n_c$ is the size of the class, the simultaneous estimate gives

```math
 \sum_{\text{remaining }c}(n_c-b_c)>m/2.
```

Every vertex of that class has at least $n_c-b_c$ permissible neighbors of its own label. The number of permissible monochromatic pairs, by Cauchy–Schwarz, is at least

```math
 \frac12\sum_{\text{remaining }c} n_c(n_c-b_c)
 \ \ge\ \frac12\sum_{\text{remaining }c}(n_c-b_c)^2
 \ \gt\ \frac{m^2}{8a}.
```

Use the triangle-free sampling observation on the permissible edges. The probability that even one of the assignments is proper is at most

```math
 (qr)^m\exp\!\left(-\frac{m^{3/2}}{32a}\right)<1.
```

This gives the required auxiliary graph. Taking $s$ fixed with $2/(s-1)<\epsilon$ gives $q=O_\epsilon(r)$ and $m=O_\epsilon(r^{2+\epsilon})$. Taking $s=1+\lceil\log(16r)\rceil$ gives $a\le er$, $q=O(r\log^2 r)$ and $m=O(r^2\log^3 r)$.

## Scope

These are written research results for [issue 1368](https://github.com/1337isnot1337/solved-conjectures/issues/1368). The cost bounds replace the earlier $b^r$ independent tests on $r$ copies of a graph of order $b$. The lower bound on $q$ uses the requirement for arbitrary colorings of the auxiliary graph. The order bounds for $G$ need only test colorings with $k$ available colors. See the [source check and finite tests](screen.md). No independent mathematical review or Lean verification.
