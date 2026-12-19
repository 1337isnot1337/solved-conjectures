# A local condition for the one-edge subdivision of the tetrahedron

Written partial result for [Erdős 567(iii)](https://www.erdosproblems.com/567), [issue 1390](https://github.com/1337isnot1337/solved-conjectures/issues/1390). The question of [Erdős, Faudree, Rousseau and Schelp, Question 2](https://doi.org/10.1017/S096354830000078X) concerns ordinary two-colour Ramsey numbers. The host restriction below is additional.

Let $`F=H_5=K_4^*`$ be obtained from $`K_4`$ by subdividing exactly one edge once. Equivalently, start with $`K_{2,3}`$ and add an edge **in the part of size three**. All graphs are finite and simple. Copies need not be induced.

Let $`G`$ be the red graph on $`n`$ vertices, with maximum degree $`\Delta`$. Write $`N(x)`$ and $`N[x]`$ for the open and closed neighbourhoods of $`x`$, and $`d_x=|N(x)|`$. For each ordered edge $`xy`$ put

```math
\begin{aligned}
 P(x,y)&=N(x)\cap N(y),\qquad b(x,y)=|P(x,y)|,
 \\ A(x,y)&=N(x)\setminus N[y],
 \\ u(x,y)&=\left|\left\{z\in A(x,y):N(z)\cap A(y,x)=\varnothing\right\}\right|.
\end{aligned}
```

Thus $`u(x,y)`$ counts those neighbours exclusive to $`x`$ with no edge across to the neighbours exclusive to $`y`$.

## Theorem

Suppose $`G`$ is $`F`$-free. For some integer $`K\ge0`$, suppose

```math
 u(x,y)\le b(x,y)+2+K
 \qquad\text{whenever }xy\in E(G)\text{ and }d_x\le d_y.
 \tag{1}
```

Then every vertex $`v`$ of maximum degree has a $`(K+5)`$-degenerate neighbourhood. In particular every graph $`H`$ on $`h`$ vertices with $`m`$ edges occurs in the complement of $`G`$ if

```math
 n\ge h+2(K+6)m.
 \tag{2}
```

This applies with $`K=0`$ to graphs of nonnegative Lin–Lu–Yau curvature, including irregular graphs. For opponents without isolates the sufficient order is then $`14m`$. More generally, curvature at least $`-K/\min(d_x,d_y)`$ on every edge suffices. The full problem is to obtain a constant independent of the red graph.

## Why the neighbourhood has bounded degeneracy

Two facts about $`F`$ give both directions of the counting argument.

* If $`b(x,v)\ge3`$, the set $`P(x,v)`$ is independent. An edge inside it and any third member would give $`F`$.
* Two distinct members of $`P(x,v)`$ for an edge $`xv`$ have exactly the two common neighbours $`x,v`$. A third would give $`F`$, using $`xv`$ as the extra edge.

Take any nonempty $`S\subseteq N(v)`$. Choose $`x\in S`$ of minimum degree **in the whole graph among members of** $`S`$. Put $`T=S\cap N(x)`$, $`k=|T|`$, $`P=P(x,v)`$ and $`b=|P|`$. Suppose for a contradiction that $`k\ge K+6`$. Then $`b\ge k`$ and $`P`$ is independent.

Fix $`y\in T`$. All $`b-1`$ other members of $`P`$ contribute to $`u(x,y)`$. Indeed they are nonadjacent to $`y`$ and their only common neighbours with $`y`$ are $`x,v`$, both in $`N[x]`$. As $`d_x\le d_y`$, (1) gives

```math
 b(x,y)\ge b-3-K.
 \tag{3}
```

Now reverse the roles of $`y`$ and $`v`$. Every $`z\in P(x,y)\setminus\{v\}`$ contributes to $`u(x,v)`$. If it were adjacent to $`v`$, it and $`y`$ would be adjacent members of $`P`$. Also $`z`$ and $`v`$ have exactly the common neighbours $`x,y`$ by the second fact applied to $`xy`$. This last identity recovers $`y`$ from $`z`$ with $`x,v`$ fixed, so the contributions for different $`y`$ are disjoint. Since $`d_x\le d_v`$, (1) and (3) imply

```math
 b+2+K\ \ge\ u(x,v)
 \ge\sum_{y\in T}(b(x,y)-1)
 \ge k(b-4-K).
```

This is impossible. At $`b=K+6`$ the right side is at least $`2K+12`$ and the left side is $`2K+8`$. The right side increases faster as $`b`$ increases. Hence $`x`$ has at most $`K+5`$ neighbours in $`S`$, as required.

## Embedding the opponent

The following version of the [degree split](common-pages.md#3-embed-the-core-first) also records the dependence on the number of vertices of the opponent. If $`\Delta>0`$ and $`\alpha(G)\ge \Delta/L`$ for some $`L>0`$, then $`n\ge h+2Lm`$ suffices.

Indeed, repeatedly delete from $`H`$ a vertex of current degree at most $`(n-h)/\Delta`$ while possible. If a nonempty graph remains, its order is strictly less than $`2m\Delta/(n-h)\le\Delta/L`$ by the degree sum. Embed this graph on a red independent set. Reinsert the deleted vertices in reverse order. At each step at most $`h-1`$ vertices are occupied and at most $`n-h`$ vertices are forbidden by red adjacency to placed neighbours. The cases $`m=0`$ or $`\Delta=0`$ are immediate.

Colour the maximum-degree neighbourhood greedily in the reverse of a degeneracy order. One of the $`K+6`$ colours contains at least $`\Delta/(K+6)`$ vertices. This proves (2).

## Curvature implication

For an edge $`xy`$ let $`\mu_x^p`$ put mass $`p`$ at $`x`$ and split the remaining unit mass $`1-p`$ equally among its neighbours. Use graph distance in the component of $`xy`$ as transportation cost. The Lin–Lu–Yau curvature is

```math
 \kappa(x,y)=\lim_{p\uparrow1}
 \frac{1-W_1(\mu_x^p,\mu_y^p)}{1-p}.
```

For the convention and the idleness limit see [Bourne, Cushing, Liu, Münch and Peyerimhoff](https://arxiv.org/abs/1704.04398). The following estimate uses only a test function. Let $`f`$ be distance to $`\{y\}\cup A(y,x)`$, truncated at two. Its values at $`x,y`$ are one and zero. On $`P(x,y)`$ it is one. On $`A(x,y)`$ it is one except at the $`u(x,y)`$ vertices where it is two.

Since moving unit mass by distance $`r`$ changes its $`f`$-value by at most $`r`$, every transport plan has cost at least the difference in expectations. Writing $`b=b(x,y)`$ and $`u=u(x,y)`$ gives

```math
\begin{aligned}
 W_1(\mu_x^p,\mu_y^p)
 &\ge p+(1-p)\left(\frac{d_x-1+u}{d_x}-\frac{1+b}{d_y}\right),
 \\ \kappa(x,y)&\le \frac{1-u}{d_x}+\frac{1+b}{d_y}.
\end{aligned}
```

For $`d_x\le d_y`$ the assumed curvature bound gives
$`u\le1+K+(1+b)d_x/d_y\le b+2+K`$. This proves the implication. In fact the same conclusion follows from the corresponding lower bound on $`(1-W_1)/(1-p)`$ at any one idleness $`0\le p\lt1`$ per edge.

## Scope and checks

The estimate is local in the original graph. We never assume that deleting vertices preserves curvature or (1). For a sequence of counterexamples with $`n/m\to\infty`$ and no isolated opponent vertices, the maximum of $`u(x,y)-b(x,y)`$ over the indicated orientations must tend to infinity. Consequently $`-\min(d_x,d_y)\kappa(x,y)`$ is unbounded as well. These conditions do not rule out such sequences.

The [source and status notes](README.md) distinguish the unrestricted [earlier bound](common-pages.md) from these special cases. The [short finite check](check_local.py) tests the set inclusions and disjointness used above. Written proof and self-check only, with no independent review or Lean verification.
