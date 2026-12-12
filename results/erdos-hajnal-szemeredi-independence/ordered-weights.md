# Monotone weights on a tree of separators

This is a necessary condition for a positive answer to [Erdős, Hajnal and Szemerédi, Problem 2, p. 120](https://users.renyi.hu/~p_erdos/1982-11.pdf). The [problem discussion](https://www.erdosproblems.com/forum/thread/75) distinguishes the weaker near-linear problem. The theorem here does not give an unrestricted fractional coloring.

## Statement

Let $G$ have vertex set $\omega_1$, uncountable chromatic number and $\alpha(G[X])\ge c|X|$ for every finite $X$. There is an induced subgraph $H$ of uncountable chromatic number with the following property.

Take any finite subgraph $F$ of $H$, retaining the ordinal order. Construct its elimination forest by rooting every connected component at its least vertex, deleting that root and making the trees for the resulting components children of the deleted root. Every edge joins ancestor and descendant. Assign nonnegative real weights $w(v)$ nondecreasing down every root-to-leaf path. Then

```math
\max_{I\text{ independent in } F}\sum_{v\in I}w(v)
\ \ge\ \frac{c}{2\log 2}\sum_{v\in F}w(v),
```

where the logarithm is natural. The constant improves to $c$ if the positive weights are a common positive constant times positive integers and the integer at each child is divisible by the integer at its parent, assuming all weights are positive. In particular, all globally nondecreasing weights satisfy the first bound.

## A single transversal for all patterns

For each finite ordered graph pattern, take its elimination forest. For each node $v$ with ordered ancestor list $a$, excluding the node itself, define a relation $R_v(x,y)$ on an assignment $x$ of ordinals to $a$ and an ordinal $y$. Require $y$ to exceed all members of $x$ and to be adjacent in $G$ to the assigned ancestors prescribed by the edges from $v$. In addition, for each child $u$ require unboundedly many ordinals $z$ with $R_u((x,y),z)$. This is a finite recursion from the leaves. Extra edges impose no restrictions.

For each such relation let $b_v(x)$ be a strict countable ordinal upper bound on its set of choices for $y$ when that set is bounded, and zero otherwise. There are countably many functions, all of finite arity. Take a continuous strictly increasing cofinal sequence of countable ordinals $\delta_i$ for $i\lt\omega_1$ closed under all these functions, including constants. Such closure points are unbounded by taking the supremum of countably many successive closures of any countable starting ordinal. They are closed under increasing limits by finite arity.

Discard the countable initial segment below $\delta_0$ and partition the rest into countably many transversals, using an injection of each interval $[\delta_i,\delta_{i+1})$ into the natural numbers. One transversal induces a graph $H$ of uncountable chromatic number. Otherwise, disjoint countable palettes for these countably many pieces would color $G$ countably.

For any finite pattern $F$ as in the statement with its actual vertices in $H$, the assignments of the actual ancestors of $v$ admit unboundedly many choices in $R_v$. Indeed assume the claim for the children. The actual $v$ satisfies the relation by the induction hypothesis and the required edges. Its interval starts above all assigned ancestors, so a strict bound obtained by applying $b_v$ to those ancestors would lie below the start of that interval. This is impossible. The argument starts at leaves and includes roots with empty ancestor lists.

## Replication and projection

Suppose first the weights are positive integers $m_v$ with the stated divisibility. Realize $m_v$ distinct copies of each $v$ in $G$, growing trees from their roots. Use $m_r$ copies of each root $r$. At any copy of $v$, attach exactly $m_u/m_v$ copies of each child $u$ with the current assignment along its ancestor path. The relations permit arbitrarily high fresh choices at each step. Thus all prescribed ancestor edges are present between copies on a common branch. No constraints are imposed across branches.

Take an independent set on these copies of size at least $c\sum_v m_v$. For each root choose a uniformly random copy and at each chosen copy choose one uniform copy of each child attached to it. Every vertex $v$ is represented by a uniformly chosen one of its $m_v$ copies. Every edge of $F$ is preserved, so the vertices whose representatives belong to the independent set form an independent set in $F$. Its expected weight is exactly the number of copies in the original independent set. This proves the stronger bound, which also survives a common rescaling.

For positive real weights take $s$ uniform in $[0,1)$ and round down to

```math
 d_s(v)=2^{s+\lfloor\log_2 w(v)-s\rfloor}.
```

After scaling by the smallest rounded weight, this has the required integer divisibility. The optimum for $w$ is at least the optimum for $d_s$, hence at least $c\sum_v d_s(v)$ for every $s$. The logarithmic loss has uniform fractional part, giving

```math
 \mathbb E d_s(v)=w(v)\int_0^1 2^{-u}\,du=\frac{w(v)}{2\log 2}.
```

Average and then allow zeros by adding a common positive constant and taking it to zero.

## Consequence for every bad fractional coloring witness

For a finite subgraph $F$ of this $H$ and arbitrary positive weights, let $r$ be the longest sequence in which each term after the first is a proper descendant of the preceding one, starting anywhere in the elimination forest, along which $\lfloor\log_2 w\rfloor$ strictly decreases. Count vertices in the sequence. Color each vertex by the longest such sequence ending there. Within any color, comparable vertices in ancestor order have nondecreasing dyadic exponents. Passing to an induced subgraph cannot create a new ancestor relation. Indeed, $x\le y$ in ordinal order are ancestor and descendant precisely when they are connected in the graph induced by vertices at least $x$. Hence the rounded integer bound with $s=0$ applies separately to each color. Choosing a color with at least $1/r$ of the total weight shows

```math
 \max_{I\text{ independent in } F} w(I)\ \ge\ \frac{c}{2r}\sum_{v\in F}w(v).
```

Consequently a finite dual witness with total weight $K$ and every independent set of weight at most one needs $r\ge cK/2$. Such witnesses of arbitrarily large $K$ must occur on this same $H$, by [the repository's vector-coloring obstruction](README.md) for graphs of size at most the continuum and finite fractional coloring duality. Zero-weight vertices may be omitted first.

The gap is that an earlier heavy vertex can have many lighter descendants. Replicating the earlier vertex separately from its descendants would require simultaneous extensions to several unrelated branches. The unbounded extension predicates used here guarantee only single-branch choices.
