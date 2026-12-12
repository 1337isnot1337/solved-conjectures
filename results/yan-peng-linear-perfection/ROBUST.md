# Embedding arbitrary linear triple systems with spare vertices

[Overview](README.md) · [Initial choices](SEED.md) · [Lists](LISTS.md) · [Conflict counts](COUNTS.md) · [Repair](REPAIR.md) · [Matching lemma](MATCHING.md)

## Theorem

Fix $`C\ge2`$ and $`0\lt \xi\lt1/20`$. For sufficiently large $`t`$, let $`J`$ be a simple 3-graph with

* between $`(1+10\xi)t`$ and $`Ct`$ vertices,
* at most $`Ct`$ missing triples through any vertex, and
* at least $`10\xi t`$ edges through every pair.

Then **every linear triple system on $`t`$ vertices embeds into $`J`$**. In particular there is no edge-count restriction on the system beyond linearity.

The third hypothesis permits a pair to have very few completions compared with the host order, as long as it has a fixed positive fraction. Merely counting missing edges does not give this. In particular this theorem alone leaves open the Lagrangian question for general linear systems.

## How the proof works

Call the vertices of the pattern $`F`$ positions and those of $`J`$ colors. For each position $`u`$ the other pairs in the triples of $`F`$ through $`u`$ form a matching, called its link. For positions $`u,v`$ there is at most one position completing the pair to a triple of $`F`$.

We construct a bipartite graph of possible assignments. An injection is then a matching covering all positions. Three assignments on an edge of $`F`$ forming a missing triple are a conflict. When two assignments are fixed there may be too many choices for the third that would cause a conflict. The main point is to deal separately with pairs of colors having a large number of missing completions.

Start by assigning a small random set $`S`$ of positions. For each such difficult color pair, require that whenever its two colors occur on two positions of a pattern triple, the third position was assigned in $`S`$ and the triple is already guaranteed to work. To implement this rule we choose a list of positions for each color. A bounded number of other colors constrain each list. The random initial choices supply many common options for each list, though their fraction may tend to zero. We show that individual position probabilities are nevertheless close to uniform.

We discard assignments causing too many conflicts. A few positions may now lack options. We give those positions new options from a reserve of colors chosen to have very few missing completions with any retained color. This separation makes the estimates for the exceptional positions stronger than those needed on average. Finally we use a matching theorem with forbidden submatchings.

## Parameters and notation

Throughout $`t`$ tends to infinity. All constants implicit in asymptotic bounds may depend on $`\xi,C`$ and on fixed constants selected below. A statement holding with high probability has probability tending to one. We say that a probability is superpolynomially small if it is $`o(t^{-a})`$ for every fixed $`a>0`$.

Take

```math
B=10^6(C+1)^4/\xi^2,\qquad K_0=10^6B.
```

Let $`0\lt\gamma\lt 1/10`$ be as in the [matching lemma](MATCHING.md) for $`\xi,K_0`$, and let $`\theta=\gamma/10^4`$. Use the following scales, with natural logarithms.

```math
q=\lceil(\log t)^{19/20}\rceil,\qquad
\sigma=(\log t)^{-100},\qquad
b=\exp(-q^{0.92}),\quad T=\exp(-q^{0.90}),\quad L=q^{1/2}.
```

In particular $`q\log\log t=o(\log t)`$, $`q^{1.15}/\log t\to\infty`$ and $`b=o(T)`$. Both $`b`$ and $`T`$ are $`t^{-o(1)}`$ and decay faster than every inverse power of $`q`$.

For colors $`x,y`$, write $`M(x,y)`$ for the set of colors completing them to a missing triple of $`J`$, and put $`p(x,y)=|M(x,y)|/t`$. These sets count only distinct colors. We put $`M(x,x)=\varnothing`$. For any nonempty color set $`W`$ write $`p_W(x,y)=|M(x,y)\cap W|/|W|`$. The normalization of $`p`$ by $`t`$ is convenient even when it exceeds one. We have $`\sum_y p(x,y)\le 2C`$.

## Construction and conclusion

1. [Initial choices](SEED.md) gives an embedding $`f`$ on a set $`S`$ of positions with $`|S|\le2\sigma t`$. Write $`U=V(F)\setminus S`$. Besides the colors used there we have primary colors $`X`$, with $`|X|\ge(1+7\xi)t`$, and reserve colors $`W`$, with $`|W|\ge bt/3`$. These sets are disjoint. We have $`p(x,y)\le T`$ whenever one of the two remaining colors is in $`W`$. On $`X`$ join $`x,y`$ in a graph $`A`$ if $`p(x,y)>\theta`$.
2. [Lists](LISTS.md) gives each $`x\in X`$ a list $`V_x`$ of $`q`$ positions in $`U`$. Denote the resulting options at $`u`$ by $`P_u=\{x:u\in V_x\}`$. If $`xy\in A`$, $`u\in V_x`$ and $`v\in V_y`$, the pair of positions either has no completion in $`F`$ or has its completion in $`S`$ with the required triple present. Thus any triple entirely in $`U`$ can only use pairs with $`p\le\theta`$.
3. [Conflict counts](COUNTS.md) shows that we can delete primary options so that every remaining one is legal with the fixed positions, lies in at most $`\gamma q`$ size-two conflicts from triples meeting $`S`$ once, and lies in at most $`1000 Bq^2`$ size-three conflicts. Each assignment pair lies in at most $`\gamma q`$ size-three conflicts. Apart from a set $`Z`$ of at most $`t\exp(-c q)`$ positions for a constant $`c>0`$, every position has at least $`(1+\xi)q`$ retained options. We remove all options on $`Z`$ and trim lists at the other positions to $`\lceil(1+\xi)q\rceil`$.
4. [Repair](REPAIR.md) supplies $`2q`$ options in $`W`$ at each position of $`Z`$ and verifies all final bounds. Each color appears at most $`q`$ times. All options are legal with two fixed positions. The only size-two conflicts are retained primary ones. The size-three bounds are $`K_0 q^2`$ and $`\gamma q`$ per assignment and per pair, respectively.

Formally, the bipartite graph has parts $`U`$ and $`X\cup W`$ and edges given by these options. Conflicts need only be counted for assignments with different positions and different colors. The [matching lemma](MATCHING.md) now gives an injection on $`U`$ avoiding all conflicts. Together with $`f`$ this embeds $`F`$. $`\square`$
