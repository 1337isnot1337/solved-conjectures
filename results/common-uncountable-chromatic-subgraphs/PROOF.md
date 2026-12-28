# Uncountably chromatic graphs on ω₁ without a common uncountably chromatic subgraph

All graphs are simple. For a graph $`G`$ on $`\omega_1`$ let $`\overline G`$ be its complement. A *common subgraph* of $`G_0`$ and $`G_1`$ is a graph that is isomorphic to a subgraph of $`G_0`$ and to a subgraph of $`G_1`$. The subgraphs need not be induced. The product $`G_0\times G_1`$ has vertex set $`V(G_0)\times V(G_1)`$, and $`(x,y)`$ is adjacent to $`(x',y')`$ if $`xx'\in E(G_0)`$ and $`yy'\in E(G_1)`$.

The [list of D. T. Soukup](https://danieltsoukup.github.io/academic/norwich_handout.pdf#page=2) (2015) contains these two problems.

**Problem 4.2** (L. Soukup). Construct $`G_0`$ and $`G_1`$ such that $`\chi(G_0\times G_1)=\omega_1`$ but $`G_0`$ and $`G_1`$ have no common $`\omega_1`$-chromatic subgraph.

**Problem 4.3** (D. T. Soukup). Suppose $`G`$ is a graph on $`\omega_1`$ such that both $`G`$ and its complement have uncountable chromatic number. Is there a common $`\omega_1`$-chromatic subgraph of $`G`$ and its complement?

One graph answers both in ZFC. The answer to Problem 4.3 is no.

**Theorem.** There is a graph $`G`$ on $`\omega_1`$ such that

1. $`\chi(G)=\chi(\overline G)=\omega_1`$,
2. every common subgraph of $`G`$ and $`\overline G`$ has countable chromatic number,
3. $`\chi(G\times\overline G)=\omega_1`$.

## The graph

A *Countryman line* is an uncountable linear order $`(C,\prec)`$ such that $`C\times C`$ is a union of countably many chains in the coordinatewise order. Here $`(x,y)`$ and $`(x',y')`$ are comparable if $`x\preceq x'`$ and $`y\preceq y'`$, or $`x'\preceq x`$ and $`y'\preceq y`$. Shelah proved in ZFC that Countryman lines exist [1]. See also [2]. A subset of a Countryman line of size $`\aleph_1`$ is again a Countryman line, so we may take $`C=\omega_1`$ as a set. Fix such an order $`\prec`$ on $`\omega_1`$ and chains $`K_0,K_1,\dots`$ with $`\omega_1\times\omega_1=\bigcup_kK_k`$. We write $`\lt`$ for the usual order of the ordinals. Let

```math
E(G)=\{\{x,x'\}:\ x\lt x'\text{ and }x\prec x'\}.
```

So a pair is an edge of $`G`$ if the two orders agree on it, and an edge of $`\overline G`$ if they disagree.

**Lemma.** There is no sequence $`(z_\xi)_{\xi\lt\omega_1}`$ that is strictly increasing in $`\prec`$, and none that is strictly decreasing in $`\prec`$.

*Proof.* If $`\prec`$ is a Countryman order with chains $`K_k`$, then so is its reverse, with the same chains. So it is enough to consider increasing sequences. For each $`\xi`$ there is $`k_\xi`$ such that $`(z_\xi,z_\eta)\in K_{k_\xi}`$ for uncountably many $`\eta`$. Choose $`\xi\lt\xi'`$ with $`k_\xi=k_{\xi'}=k`$. Choose some $`\eta'`$ with $`(z_{\xi'},z_{\eta'})\in K_k`$, and then $`\eta\gt\eta'`$ with $`(z_\xi,z_\eta)\in K_k`$. Since $`z_\xi\prec z_{\xi'}`$ and $`z_{\eta'}\prec z_\eta`$, these two elements of $`K_k`$ are incomparable, a contradiction. $`\square`$

## Proof of the Theorem

**(1)** A set of vertices that is independent in $`\overline G`$ is a clique of $`G`$, so on it the two orders agree. If it were uncountable, its increasing enumeration in type $`\omega_1`$ would contradict the Lemma. Therefore every colour class of a proper colouring of $`\overline G`$ is countable, and $`\chi(\overline G)=\omega_1`$. An independent set of $`G`$ is a set on which the orders disagree, and $`\chi(G)=\omega_1`$ follows in the same way.

**(2)** Let $`F`$ be a graph with injective homomorphisms $`a:F\to G`$ and $`b:F\to\overline G`$. We colour $`V(F)`$ with countably many colours.

The set $`V(F)`$ has size at most $`\aleph_1`$. By a standard closing-off argument there is a closed unbounded set $`E\subseteq\omega_1`$ with $`0\in E`$ such that for all $`\delta\in E`$ and $`v\in V(F)`$ we have $`a(v)\lt\delta`$ if and only if $`b(v)\lt\delta`$. For $`\delta\in E`$ let $`\delta^+`$ be the next element of $`E`$. The intervals $`[\delta,\delta^+)`$, $`\delta\in E`$, partition $`\omega_1`$ into countable sets, and $`a(v)`$ and $`b(v)`$ always lie in the same interval. For every $`\delta\in E`$ fix an injection of the countable set $`\{v:a(v)\in[\delta,\delta^+)\}`$ into $`\omega`$, and let $`n(v)`$ be the value at $`v`$. Let $`k(v)`$ be the least $`k`$ with $`(a(v),b(v))\in K_k`$. We claim that $`v\mapsto(n(v),k(v))`$ is a proper colouring of $`F`$.

Let $`v\ne w`$ have the same colour. Since $`n(v)=n(w)`$, they belong to different intervals. As $`a(v),b(v)`$ lie in one interval and $`a(w),b(w)`$ in another,

```math
a(v)\lt a(w)\iff b(v)\lt b(w).
```

Since $`(a(v),b(v))`$ and $`(a(w),b(w))`$ lie in the same chain, and $`a,b`$ are injective,

```math
a(v)\prec a(w)\iff b(v)\prec b(w).
```

So the two orders agree on $`\{a(v),a(w)\}`$ if and only if they agree on $`\{b(v),b(w)\}`$. That is, $`a(v)a(w)\in E(G)`$ if and only if $`b(v)b(w)\in E(G)`$. If $`vw`$ were an edge of $`F`$, then $`a(v)a(w)\in E(G)`$ and $`b(v)b(w)\notin E(G)`$. So $`vw`$ is not an edge.

**(3)** Since $`\chi(G\times\overline G)\le\chi(G)=\omega_1`$, we have to exclude a proper colouring $`c:\omega_1\times\omega_1\to\omega`$ of $`G\times\overline G`$. Suppose that $`c`$ is one. For every $`y\lt\omega_1`$ choose $`n_y`$ such that $`A_y=\{x:c(x,y)=n_y\}`$ is uncountable. We show that $`yy'\in E(G)`$ whenever $`y\ne y'`$ and $`n_y=n_{y'}`$. Then each set $`\{y:n_y=n\}`$ is a clique of $`G`$, so it is countable by the proof of (1). As there are only countably many $`n`$, this contradicts the uncountability of $`\omega_1`$.

Suppose that $`n_y=n_{y'}`$ and $`yy'\in E(\overline G)`$. If $`x\in A_y`$, $`x'\in A_{y'}`$ and $`xx'\in E(G)`$, then $`(x,y)`$ and $`(x',y')`$ are adjacent and have the same colour, which is impossible. So $`xx'\in E(\overline G)`$ for all $`x\in A_y`$ and $`x'\in A_{y'}`$ with $`x\ne x'`$. Choose ordinals $`z_\xi`$, $`\xi\lt\omega_1`$, by recursion, each larger than all earlier ones, with $`z_\xi\in A_y`$ for even $`\xi`$ and $`z_\xi\in A_{y'}`$ for odd $`\xi`$. Limit ordinals count as even. If $`\xi\lt\eta`$ have different parity, then $`z_\xi\lt z_\eta`$ and $`z_\xi z_\eta\in E(\overline G)`$, so $`z_\eta\prec z_\xi`$. If they have the same parity, then $`\xi+1\lt\eta`$ and $`z_\eta\prec z_{\xi+1}\prec z_\xi`$. So the sequence is strictly decreasing in $`\prec`$, contrary to the Lemma. $`\square`$

## Remarks

The proofs of (1) and (3) use only that $`\prec`$ has no uncountable increasing or decreasing sequence. So $`\chi(G\times\overline G)=\omega_1`$ holds for the graph of every Aronszajn line and for Sierpiński's graph of an uncountable set of reals. The Countryman property is used in (2).

If $`G\times\overline G`$ is countably chromatic, then $`G`$ and $`\overline G`$ have no common $`\omega_1`$-chromatic subgraph, because such a subgraph would map to the product. L. Soukup constructed graphs of this kind on $`\omega_1`$ under $`\diamondsuit`$ and by ccc forcing [3], and they give a negative answer to Problem 4.3 in those models. ZFC does not prove that such graphs exist ([Problem 1.4 of [3]](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/soukup-complementary-graph-product/INDEPENDENCE.md)). By (3) the graph above is of a different kind, and it needs no additional axiom.

## References

1. S. Shelah, *Decomposing uncountable squares to countably many chains*, J. Combin. Theory Ser. A 21 (1976), 110–114.
2. S. Todorcevic, *Walks on ordinals and their characteristics*, Progress in Mathematics 263, Birkhäuser, 2007.
3. L. Soukup, [*Hedetniemi's conjecture for uncountable complementary graphs*](https://arxiv.org/abs/2610.08027), 2026.
