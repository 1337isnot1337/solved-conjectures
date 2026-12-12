# Balanced rainbow copies of the complete bipartite graph with parts of sizes two and three

**Partial results for [issue 1827](https://github.com/1337isnot1337/solved-conjectures/issues/1827).** Let $n=6d+1$ and give every vertex of $K_n$ exactly $d$ incident edges of each of the colors $0,\dots,5$, for a positive integer $d$. Must a rainbow $`K_{2,3}`$ occur for all sufficiently large admissible orders? We prove restrictions on any counterexample, including a reduction to samples in which the two central vertices may also be used as common neighbors. The full question remains open.

This is a case of [Erdős–Tuza, Problem 1](https://doi.org/10.1016/S0167-5060(08)70377-7) and [Erdős 811](https://www.erdosproblems.com/811). The [6 December 2026 deposit by 6l5uar](https://doi.org/10.5281/zenodo.24894621) gives the [affine-plane exception on 25 vertices, the obstruction to lexicographic squaring and the positive monochromatic-triangle density requirement](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/paper/erdos811.tex#L384-L421). It [retains the six-color problem explicitly](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/paper/erdos811.tex#L734-L741). The [source and prior-work screen](https://github.com/1337isnot1337/solved-conjectures/issues/1827) distinguishes the other six-edge graphs.

## A product bound for missing colors

A *book* on spine $xy$ consists of the edge $xy$ and the four edges from $x,y$ to two further distinct vertices. Write $U_i(x)$ for the set of $y$ for which there is a rainbow book on $xy$ missing color $i$. Put $b_i(x)=\lvert U_i(x)\rvert$. We count possible spine partners, regardless of how many choices there are for the other two vertices.

**Proposition 1.** Every coloring without a rainbow $`K_{2,3}`$, even without a balance assumption, satisfies

```math
\sum_x\prod_{i=0}^5 b_i(x)\le (5n)^6.
```

For each $x$ and $i$ form the set of pairs $(y,c(xy))$ for $y\in U_i(x)$, where $c$ denotes the coloring. This has size $b_i(x)$ and is contained in a universe of size $5n$ since $c(xy)\ne i$.

If $xx'$ has color $i$, the sets for $x$ and $x'$ at coordinate $i$ are disjoint. In fact, a common pair gives a book on $xy$ missing $i$ and $c(x'y)=c(xy)$. Neither wing vertex can be $x'$ since $c(xx')=i$. Replace the spine edge by the path through $x'$. This yields the forbidden copy with all six colors. Therefore the sixfold Cartesian products for different $x$ are pairwise disjoint, proving the bound.

Choose a minimizing color $\ell(x)$ at each vertex. By the sixth-power mean inequality,

```math
\sum_x b_{\ell(x)}(x)^6\le(5n)^6,\qquad
\sum_x b_{\ell(x)}(x)\le 5n^{11/6}.
```

### A necessary condition at every fixed sample size

Give $x$ a loop of color $\ell(x)$. For a pair $x,y$ consider the graph on the six colors whose edges are the unordered pairs of **distinct** colors seen from $x,y$ to a common vertex $z$. Now permit $z=x$ or $z=y$ using a loop.

All but at most $5n^{11/6}$ unordered vertex pairs have a color graph **without a perfect matching** even with these loops. Indeed three disjoint color pairs have distinct witnesses. They cannot use both endpoints as witnesses, since those two pairs both contain $c(xy)$. If neither endpoint occurs, there is already a rainbow copy. If $x$ occurs, the other two witnesses give a rainbow book on $xy$ missing $\ell(x)$. The other endpoint is symmetric. The displayed bound counts all such exceptions.

Consequently, if counterexamples have unbounded order, then for every fixed integer $k\ge 2$ there is a probability distribution on loop-colored copies of $K_k$ with the following properties.

1. The distribution is invariant under permuting vertices. At every pair, even the color graph allowing the two endpoints as witnesses has no perfect matching.
2. Omit any vertex. Conditional on the remaining coloring including its loops, the color from any specified remaining vertex to the omitted vertex is uniform on all six colors.

To see this, sample $k$ distinct vertices uniformly in order. The probability of including a bad pair is at most $`5\binom{k}{2}n^{11/6}/\binom{n}{2}`$, tending to zero. Given the identities of the retained vertices, an edge to the omitted vertex has probability $(d-a)/(n-k+1)$ of a specified color, where $a$ counts retained ordinary edges of that color at the specified vertex. This converges uniformly to $1/6$. Along a subsequence all the finitely many pattern probabilities converge. The limiting joint probabilities of each retained pattern and edge color are one sixth of the retained pattern probabilities. This proves both assertions. No independence of the edges from the omitted vertex is asserted.

## An estimate from the five other neighborhood classes

Fix $v$ and a color $i$. Let $A_j$ be the $d$ neighbors in color $j$ and $J$ the five colors other than $i$. Write $e_c(y,S)$ for the number of neighbors of $y$ in $S$ in color $c$. Put

```math
P_i(v)=\sum_{j\in J}\sum_{y\in A_j}
       \bigl(d-1-e_j(y,A_i)\bigr).
```

Each term is nonnegative since $yv$ is already in color $j$. This counts how many of the remaining color-$`j`$ edges from each $y$ go outside $A_i$.

**Proposition 2.** In any completely balanced coloring,

```math
2P_i(v)+d b_i(v)\ge\frac{\sqrt3-1}{2}d^2.
```

For $y\in A_j$, $j\in J$, define

```math
p_y=d-1-e_j(y,A_i),\qquad
q_y=\sum_{k\in J\setminus\{j\}}e_k(y,A_k),\qquad
a_y=p_y+q_y+d\,\mathbf1_{\{y\in U_i(v)\}}.
```

In the sum of the $q_y$, each edge counted from $y$ to a vertex in $A_k$ is counted from its other end in $p$. Thus $\sum_y a_y\le 2P_i(v)+db_i(v)$, with all sums here over the five classes.

We assign each $y\in A_j$ a preference # Balanced rainbow copies of the complete bipartite graph with parts of sizes two and three

**Partial results for [issue 1827](https://github.com/1337isnot1337/solved-conjectures/issues/1827).** Let $n=6d+1$ and give every vertex of $K_n$ exactly $d$ incident edges of each of the colors $0,\dots,5$, for a positive integer $d$. Must a rainbow $`K_{2,3}`$ occur for all sufficiently large admissible orders? We prove restrictions on any counterexample, including a reduction to samples in which the two central vertices may also be used as common neighbors. The full question remains open.

This is a case of [Erdős–Tuza, Problem 1](https://doi.org/10.1016/S0167-5060(08)70377-7) and [Erdős 811](https://www.erdosproblems.com/811). The [6 December 2026 deposit by 6l5uar](https://doi.org/10.5281/zenodo.24894621) gives the [affine-plane exception on 25 vertices, the obstruction to lexicographic squaring and the positive monochromatic-triangle density requirement](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/paper/erdos811.tex#L384-L421). It [retains the six-color problem explicitly](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/paper/erdos811.tex#L734-L741). The [source and prior-work screen](https://github.com/1337isnot1337/solved-conjectures/issues/1827) distinguishes the other six-edge graphs.

## A product bound for missing colors

A *book* on spine $xy$ consists of the edge $xy$ and the four edges from $x,y$ to two further distinct vertices. Write $U_i(x)$ for the set of $y$ for which there is a rainbow book on $xy$ missing color $i$. Put $b_i(x)=\lvert U_i(x)\rvert$. We count possible spine partners, regardless of how many choices there are for the other two vertices.

**Proposition 1.** Every coloring without a rainbow $`K_{2,3}`$, even without a balance assumption, satisfies

```math
\sum_x\prod_{i=0}^5 b_i(x)\le (5n)^6.
```

For each $x$ and $i$ form the set of pairs $(y,c(xy))$ for $y\in U_i(x)$, where $c$ denotes the coloring. This has size $b_i(x)$ and is contained in a universe of size $5n$ since $c(xy)\ne i$.

If $xx'$ has color $i$, the sets for $x$ and $x'$ at coordinate $i$ are disjoint. In fact, a common pair gives a book on $xy$ missing $i$ and $c(x'y)=c(xy)$. Neither wing vertex can be $x'$ since $c(xx')=i$. Replace the spine edge by the path through $x'$. This yields the forbidden copy with all six colors. Therefore the sixfold Cartesian products for different $x$ are pairwise disjoint, proving the bound.

Choose a minimizing color $\ell(x)$ at each vertex. By the sixth-power mean inequality,

```math
\sum_x b_{\ell(x)}(x)^6\le(5n)^6,\qquad
\sum_x b_{\ell(x)}(x)\le 5n^{11/6}.
```

### A necessary condition at every fixed sample size

Give $x$ a loop of color $\ell(x)$. For a pair $x,y$ consider the graph on the six colors whose edges are the unordered pairs of **distinct** colors seen from $x,y$ to a common vertex $z$. Now permit $z=x$ or $z=y$ using a loop.

All but at most $5n^{11/6}$ unordered vertex pairs have a color graph **without a perfect matching** even with these loops. Indeed three disjoint color pairs have distinct witnesses. They cannot use both endpoints as witnesses, since those two pairs both contain $c(xy)$. If neither endpoint occurs, there is already a rainbow copy. If $x$ occurs, the other two witnesses give a rainbow book on $xy$ missing $\ell(x)$. The other endpoint is symmetric. The displayed bound counts all such exceptions.

Consequently, if counterexamples have unbounded order, then for every fixed integer $k\ge 2$ there is a probability distribution on loop-colored copies of $K_k$ with the following properties.

1. The distribution is invariant under permuting vertices. At every pair, even the color graph allowing the two endpoints as witnesses has no perfect matching.
2. Omit any vertex. Conditional on the remaining coloring including its loops, the color from any specified remaining vertex to the omitted vertex is uniform on all six colors.

To see this, sample $k$ distinct vertices uniformly in order. The probability of including a bad pair is at most $`5\binom{k}{2}n^{11/6}/\binom{n}{2}`$, tending to zero. Given the identities of the retained vertices, an edge to the omitted vertex has probability $(d-a)/(n-k+1)$ of a specified color, where $a$ counts retained ordinary edges of that color at the specified vertex. This converges uniformly to $1/6$. Along a subsequence all the finitely many pattern probabilities converge. The limiting joint probabilities of each retained pattern and edge color are one sixth of the retained pattern probabilities. This proves both assertions. No independence of the edges from the omitted vertex is asserted.

## An estimate from the five other neighborhood classes

Fix $v$ and a color $i$. Let $A_j$ be the $d$ neighbors in color $j$ and $J$ the five colors other than $i$. Write $e_c(y,S)$ for the number of neighbors of $y$ in $S$ in color $c$. Put

```math
P_i(v)=\sum_{j\in J}\sum_{y\in A_j}
       \bigl(d-1-e_j(y,A_i)\bigr).
```

Each term is nonnegative since $yv$ is already in color $j$. This counts how many of the remaining color-$`j`$ edges from each $y$ go outside $A_i$.

**Proposition 2.** In any completely balanced coloring,

```math
2P_i(v)+d b_i(v)\ge\frac{\sqrt3-1}{2}d^2.
```

For $y\in A_j$, $j\in J$, define

```math
p_y=d-1-e_j(y,A_i),\qquad
q_y=\sum_{k\in J\setminus\{j\}}e_k(y,A_k),\qquad
a_y=p_y+q_y+d\,\mathbf1_{\{y\in U_i(v)\}}.
```

In the sum of the $q_y$, each edge counted from $y$ to a vertex in $A_k$ is counted from its other end in $p$. Thus $\sum_y a_y\le 2P_i(v)+db_i(v)$, with all sums here over the five classes.

We assign each $y\in A_j$ a preference f(y)\in J\setminus\{j\}`$ satisfying

```math
e_i(y,A_{f(y)})\ge d-a_y,\qquad
e_{f(y)}(y,A_j)\ge d-1-a_y.
```

If $a_y\ge d$ any choice works. Otherwise $y$ is not a spine partner for a book missing $i$. For $z\in A_k$ with $`k\in J\setminus\{j\}`$, record the pair $`\{k,c(yz)\}`$ when these are two different members of $`J\setminus\{j\}`$. No two recorded pairs can be disjoint, since that would give such a book. At least $4d-d-p_y-q_y>2d$ edges are recorded, counting multiplicity. The discarded edges have color $i$, $j$ or $k$. A star can account for at most $2d$ records, since its center color can occur at most $d$ times from each of $v,y$. An intersecting graph of pairs without a common vertex is a triangle. Indeed two meeting edges force any edge avoiding their common vertex to join their other endpoints, and every edge then lies on those three vertices.

Let $f=f(y)$ be the fourth color outside this triangle in $`J\setminus\{j\}`$. Every edge to $A_f$ has color $i,j$ or $f$, so at least $d-p_y-q_y$ have color $i$. Edges of color $f$ from $y$ to another one of the four classes would make a recorded pair containing $f$. At most $q_y$ go to $A_f$ and at most $1+p_y$ go to $A_i$ since $d-1-p_y$ of the latter edges have color $j$. This proves the second preference bound too.

For $j,k\in J$, $j\ne k$, put $`u_{jk}=\lvert\{y\in A_j:f(y)=k\}\rvert/d`$ and let $w_{jk}$ be the fraction of edges between $A_j,A_k$ in color $i$. Set both diagonals to zero. Then $u$ is row stochastic and $w$ is symmetric. Put $`D_j=d^{-2}\sum_{y\in A_j} a_y`$ and $D=\sum_jD_j$.

* Two vertices of $A_j$ with different preferences cannot both get their preferred color on their common edge. The second preference bound gives $`1-\sum_k u_{jk}^2\le 2D_j`$ by counting unordered pairs with different preferences.
* The first bound gives $`\lvert u_{jk}-w_{jk}\rvert\le D_j`$ and $`\sum_k\lvert u_{jk}-w_{jk}\rvert\le 2D_j`$. Each $y$ lacks at most $a_y$ color-$`i`$ edges to its preferred class, and sends at most $a_y$ in that color to all other classes combined.

Thus $`\max_{j,k}\lvert u_{jk}-u_{kj}\rvert\le D`$ and $`\sum_{j\lt k}\lvert u_{jk}-u_{kj}\rvert\le 2D`$. Have each of the five indices choose another independently according to its row of $u$. Mutual choices form disjoint pairs, leaving at least one index out. Taking expectations gives

```math
1\le 5-\sum_{j,k}u_{jk}u_{kj}
=\sum_j\Bigl(1-\sum_k u_{jk}^2\Bigr)
 +\sum_{j\lt k}(u_{jk}-u_{kj})^2
\le 2D+2D^2.
```

Solving the quadratic proves Proposition 2.

## A restriction on homogeneous blocks

Call a block homogeneous if its internal edges all have one color and every exterior vertex sends just one color to it. A partition into such blocks has monochromatic interfaces between blocks.

**Corollary.** In a counterexample, every homogeneous block has size at most $`(1-(\sqrt3-1)/20)d`$. Every partition into homogeneous blocks has at least thirteen blocks.

For a block of size $s\ge2$ choose $v$ in the block and write $i$ for its internal color. A rainbow book missing $i$ on a spine from $v$ could use another member of the block to replace the spine edge by a two-edge path, as in Proposition 1. Thus $b_i(v)=0$. Each $y\in A_j$ with $j\ne i$ sends color $j$ to all $s-1$ other block members. Hence $P_i(v)\le5d(d-s)$. Proposition 2 gives the size bound. Singletons satisfy it as well since $d$ must be even by the degree sum in any color.

In a partition, assign a color to each diagonal block, arbitrarily for a singleton. For each row of blocks, all blocks in a given color have total size $d$, except the color of the diagonal which has total size $d+1$. Every color therefore needs at least two blocks. If there were just twelve blocks, each row would pair them.

Write $s_j$ for block sizes and $x_j=2s_j-d$. In row $j$ the pair containing $j$ has sum of $x$ values equal to two, and every other pair has sum zero. Therefore

```math
\sum_k x_k^3=x_j^3+(2-x_j)^3=2+6(x_j-1)^2.
```

All values are at the same distance from one. Two distinct possible values sum to two, so a zero-sum pair must have both values zero. It follows that every value is zero or two, and exactly one is two by the total order. Thus one exceptional block has size $d/2+1$ and all others have size $d/2$. The exceptional block is paired with the diagonal in every row, since it cannot belong to a zero-sum pair.

Take $v$ in that exceptional block and let $i$ be its color. Each $A_j$ for $j\ne i$ consists of two ordinary blocks. For $y\in A_j$ its own block has diagonal color $j$, since it is paired with the exceptional block. There are no edges of color $j$ from $y$ to any other ordinary block. For each of the four other classes $A_k$ with $k\ne i,j$, edges from $y$ to $A_k$ avoid $j$ and $k$. Therefore at least $3d$ of the $4d$ edges give recorded pairs in the proof above. The star bound forces a triangle, with a fourth color $f(y)$ omitted. All edges to $A_{f(y)}$ must have color $i$, exhausting that degree. Edges in color $f(y)$ can go only to the ordinary partner of the exceptional block in the row of $v$ and to the other half of $A_j$. These two blocks have total size $d$, so all those edges have color $f(y)$.

The edges between halves of $A_j$ therefore force a single choice $f_j$ throughout $A_j$. The color-$`i`$ edges between $A_j$ and $A_{f_j}$ imply $`f_{f_j}=j`$. This pairs the five indices without a fixed point, a contradiction.

These are written partial results by Cinna Davis and GPT-6.3 Astra, 12 December 2026. No independent mathematical review or Lean verification.
