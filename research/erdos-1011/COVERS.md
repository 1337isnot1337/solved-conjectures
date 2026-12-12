# Vertex covers and the cost of computing the correction

**Partial theorem for [Erdős 1011](https://www.erdosproblems.com/1011).** Fix $`r=k+2\ge3`$. Let $`h=h(k)`$ be the smallest order of a triangle-free graph of chromatic number at least $`k`$. Let $`s=g(r)`$ be the minimum number of vertices one must delete to leave a bipartite graph, minimized over triangle-free graphs requiring $`r`$ colors. The [general proof](PROOF.md) gives $`s\in\{h,h+1\}`$ and defines the eventual correction $`C_r`$ by

```math
 M_r(n)=\lfloor(n-s)^2/4\rfloor+C_r
 \qquad\text{for all sufficiently large }n.
```

Here $`M_r(n)`$ is the maximum edge count, one less than the forcing threshold.

1. The number $`s`$ is also the smallest vertex cover number of a triangle-free graph requiring $`r-1`$ colors. One can compute $`s`$ in time $`2^{O(h^2)}`$.
2. For any integer $`B\ge0`$, in time $`2^{O(s^3+sB)}`$ one can compute $`C_r`$ if it is at least $`-B`$, and detect otherwise. In particular, if $`s=h+1`$, one can always compute the exact correction in time $`2^{O(h^3)}`$. This includes $`r=7`$.

These are bounds on deterministic running time as the color parameter varies. They give no guarantee of a practical search at seven colors. Testing all pairs of arbitrary families of independent sets directly would allow doubly exponentially many choices in the deletion size. The cost bound comes from describing large families by their small exceptional parts.

## 1. Deletions and covers

For every $`1\le t\lt r`$, let $`b_t(r)`$ be the least number of vertices that can be deleted to leave a $`t`$-colorable graph, over the same class of triangle-free graphs of chromatic number at least $`r`$. Then

```math
 b_t(r)=b_1(r-t+1).
```

For $`t\ge2`$, remove one color class from the remainder. The graph still requires $`r-1`$ colors and the same deletion leaves at most $`t-1`$ classes. This gives $`b_t(r)\ge b_{t-1}(r-1)`$. In the other direction, apply the [Mycielski construction](PROOF.md#1-a-one-vertex-interval-for-the-linear-coefficient) to a witness for $`b_{t-1}(r-1)`$. Delete the same original vertices. Give all shadows, including shadows of deleted vertices, one new color. Give the apex any of the $`t-1`$ old colors. This proves the reverse inequality. Iterate and note that the complement of an independent set is a vertex cover.

For a triangle-free graph $`F`$ on $`S`$, take a family $`P`$ of independent sets of $`F`$. We identify a label $`A\in P`$ with a vertex adjacent to precisely $`A`$ in $`S`$. There are no edges inside $`P`$. Say that $`P`$ **hits** the colorings if every proper coloring of $`F`$ from $`k`$ colors has a label in $`P`$ seeing all $`k`$ colors. This is equivalent to $`\chi(F+P)\ge k+1`$, since otherwise one can extend a coloring by choosing a missing color at each label. The condition is vacuous when $`F`$ needs more than $`k`$ colors.

Thus $`s`$ is exactly the least order of a triangle-free $`F`$ admitting a hitting family. It suffices to test all independent sets as the family. This also explains the [rainbow criterion](SEVEN.md#a-criterion-at-arbitrary-chromatic-number). Given $`r`$, find $`h`$ by enumerating graphs in increasing order and testing colorings. At order $`h`$, test each triangle-free graph of chromatic number $`k`$ for the criterion. For each graph at most $`k^h`$ colorings and $`2^h`$ subsets per coloring suffice, and $`k\le h`$. Together with the one-unit interval for $`s`$, this proves the first time bound.

In fact a hitting family with the empty label can always be used as one side of a graph requiring $`r`$ colors. Take the Mycielski graph of $`F+P`$, identifying the new apex with the empty vertex of $`P`$ after first omitting that isolated vertex from $`F+P`$. All shadows form the other side. Their labels are the original neighborhoods in $`F`$ and the nonempty labels from $`P`$. Complete the cross edges allowed by disjointness and merge equal labels on the shadow side. The chromatic lower bound is preserved. Conversely, in any such graph with two independent sides, removing either side leaves a graph requiring at least $`k+1`$ colors. So **each** side hits the colorings. Two separately chosen hitting families need not be compatible. For $`k=2`$ take one edge $`ab`$ and an isolated vertex $`z`$. On each side take the empty label and $`\{a,z\},\{b,z\}`$. These hit every two-coloring, but we can give all four nonempty labels color three, use colors one and two on the two empty vertices and properly two-color the original graph. We still test the chromatic number of the whole graph below.

## 2. Consequences at the minimum size

From now on $`|S|=s`$. For an independent $`I\subseteq S`$ let $`N_P(I)`$ denote the labels meeting it. Every hitting family $`P`$ satisfies

```math
 |N_P(I)|\ge |I|.
```

Indeed, $`(P\setminus N_P(I))\cup I`$ is independent in $`F+P`$. A violation gives a vertex cover smaller than $`s`$. In an equality case each label in $`N_P(I)`$ belongs to **every** hitting subfamily of $`P`$. Deleting even one such label violates the inequality.

One useful relaxation of the correction problem is to impose only the two hitting conditions. When maximizing this relaxed objective one may assume that each side is inclusion-minimal among hitting families after setting the empty label aside. One may also assume that no two nonempty labels on a side have independent union. For the first reduction, deleting a redundant label $`A`$ gains $`|N_Q(A)|-|A|\ge0`$ in the correction. For the second, replace $`A,A'`$ on one side by their union. This preserves hitting and gains

```math
 |N_Q(A)\cap N_Q(A')|-|A\cap A'|\ge0,
```

by the inequality for $`A\cap A'`$. If the union was already present, removing the duplicate can only increase the correction. Both reductions decrease the family size. They are upper-bound reductions only.

## 3. Describing a full record

Use the [records with expansion](SUPPORT.md#1-records-with-expansion-on-independent-sets). Thus each side has distinct labels including the empty one, and opposite vertices are joined precisely for disjoint labels. For a record write $`c`$ for its correction

```math
 c=e(F)+\sum_{A\in P}|A|+\sum_{D\in Q}|D|
 -\#\{(A,D)\in P\times Q:A\cap D\ne\varnothing\}.
```

Take a maximum matching from $`S`$ into each side and retain the matched endpoints in the two sides together with their empty labels. Denote these retained parts by $`P_0,Q_0`$. Each has at most $`s+1`$ vertices. By the [matching argument](PROOF.md#3-sharp-vertex-stability), each retained part still satisfies the neighborhood inequality for every independent subset of $`S`$. The reduced graph may have smaller chromatic number. Let $`c_0`$ be its correction. As in the [support estimate](SUPPORT.md#2-the-number-of-necessary-labels), with $`\alpha=\alpha(F)`$,

```math
 c_0\le e(F)+e(S,P_0)\le s^2-(s-\alpha)^2\le s^2.
```

For a remaining label $`A\in P\setminus P_0`$ charge $`|N_{Q_0}(A)|-|A|`$, and symmetrically on the other side. Each charge is a nonnegative integer. Also charge one for each intersecting pair between the two remaining families. The total of all charges is **exactly** $`c_0-c`$, by the displayed formula for the correction.

Mark every remaining label with a positive individual charge, and both endpoints of every charged pair. If $`c\ge-B`$, at most $`s^2+B`$ labels per side are marked. Put them with the retained parts to make $`P_1,Q_1`$. For every still unlisted label $`A`$ on the first side we have

```math
 |N_{Q_1}(A)|=|A|.
```

There is a symmetric equality on the second side. Moreover the unions $`U,V`$ of the unlisted labels on the two sides are disjoint, since an intersection would have been charged.

This gives a completion rule from $`F,P_1,Q_1,U,V`$ alone. On the first side add **every** independent subset of $`U`$ that satisfies the last equality and is not already present. Do the same on the second side with $`V`$. No added pair intersects. Every added label costs zero against the listed part, so the correction stays equal to $`c`$. The resulting graph includes the original graph as an induced subgraph and is triangle-free. Hence it still needs at least $`r`$ colors.

## 4. The algorithm

Enumerate triangle-free $`F`$ of order $`s`$, disjoint subsets $`U,V`$ of its vertex set and two lists of at most $`s+1+s^2+B`$ distinct independent labels each, including the empty labels. Apply the completion rule. Only keep graphs requiring $`r`$ colors and take the largest correction. Every kept graph witnesses its correction at all sufficiently large orders by duplicating the empty labels. Conversely Section 3 shows the optimum is represented if it is at least $`-B`$. If no kept graph reaches the requested lower bound, then $`C_r\lt-B`$.

The list descriptions require $`O(s^3+sB)`$ bits. It remains to test colorability without enumerating colorings of the potentially exponential completion. Enumerate the assignments of $`r-1`$ colors on the listed graph, including $`S`$, and all pairs of disjoint palettes from these colors for the two added families. Check the listed edges. For every added label, test whether some color in its palette is missing on its listed neighbors. These individual tests suffice because the added families are independent and complete to one another. They are necessary for some palette pair in every coloring, by taking the colors actually used on the two families. Each test of the two families takes $`2^{O(s)}`$ times a polynomial in the list size. Since $`r-1=k+1\le s+1`$, enumerating listed colorings and palettes stays within $`2^{O(s^3+sB)}`$ time. This proves the claimed bound.

When $`s=h+1`$, the double Mycielski construction gives $`C_r\ge-2h^2`$. Take $`B=2h^2`$. At seven colors the [43-vertex base](SMALL-LIFT.md) instead permits $`B=191`$ and the [order-23 estimate](DELETIONS.md#2-applying-both-bounds) gives $`c_0\le276`$. Consequently at most $`24+276+191=491`$ labels need be listed on either side. This counts explicit choices in the algorithm, not the vertices needed to realize an optimum at a specified order.

For $`s=h`$ this argument alone supplies no polynomial bound on a sufficient budget. The [general lower bound](SUPPORT.md#4-where-the-last-transition-can-occur) gives a finite one. The dichotomy for $`s`$ in general and the exact value of $`C_7`$ remain open here.

## Scope and attribution

Cinna Davis and GPT-6.3 Astra, 12 December 2026. This continues the [earlier threshold proof](PROOF.md) and its [support bound](SUPPORT.md). [Tyomkyn and Uzzell, Remark 4.6](https://arxiv.org/pdf/1409.8665#page=15) already credit Simonovits for the existence of an exact algorithm. The bounds here concern the cost of computing the two eventual coefficients. See the [source audit](PRIOR.md). This is a written argument with no independent review or Lean verification.
