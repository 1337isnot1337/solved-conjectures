# Odd cycles forced by an unsuccessful coloring attempt

OpenAI Codex and Cinna Davis, 27 December 2026

For [Erdős 1013(ii)](https://www.erdosproblems.com/1013), write $`h(k)`$ for the least order of a triangle-free graph with chromatic number $`k`$. The [earlier cost bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1013-chromatic-ratio/plateaus/README.md) concerns two sufficient conditions on shared neighborhood tests. Here we derive necessary conditions from the chromatic number of the extension itself. We let the two colorings interact and allow the original coloring to change.

Suppose a successful extension uses $`o(h(k))`$ new vertices. If the auxiliary graph has chromatic number $`o(\sqrt{k/\log k})`$, almost $`k`$ cycles through a prescribed vertex must survive a restriction to selected vertices with at most two available colors. Their first and last selected vertices can be required to have distinct colors at each end. On an induced subgraph of chromatic number $`k-o(k)`$, the first selected vertices can all be chosen among vertices unable to change color. The consecutive ratio remains open.

## The extension

All graphs are finite and simple. Take a triangle-free graph $`G`$ of order $`n=h(k)`$ and chromatic number $`k`$. Take a disjoint triangle-free graph $`D`$ with chromatic number $`t`$, where $`1\le t\le k-2`$. For each index $`i`$ choose a vertex $`v_i`$ of $`G`$ and an independent set $`I_i`$ of $`D`$. Add one vertex with neighborhood $`N_G(v_i)\cup I_i`$ for each index, with no edges between these new vertices. Call these vertices shadows, and write $`S`$ for the set of distinct selected vertices $`v_i`$. The extension is triangle-free. A successful extension is one that cannot be colored with $`k`$ colors.

The special case with a single test on each member of a selected set is included. The argument allows arbitrarily many repetitions and test sizes. The auxiliary graph and the incidence pattern need not have any symmetry.

## Changing the colors of an entire set

Fix a proper coloring $`f`$ of $`G`$ from $`[k]`$ and a nonempty set $`T`$ of $`r`$ colors. Put $`X=f^{-1}(T)`$ and fix any proper coloring $`p`$ of $`D`$ from $`[k]\setminus T`$ when such a coloring exists. At each $`z\notin X`$ put
```math
 B_z=([k]\setminus T)\setminus f(N_G(z)).
```
In particular $`f(z)\in B_z`$. Mark $`z\in S\setminus X`$ if some index at $`z`$ has $`B_z\subseteq p(I_i)`$. Build a graph $`J`$ from $`G[X]`$ by adding one independent copy of each marked $`z`$, adjacent to $`N_G(z)\cap X`$.

**Restriction lemma.** If the extension succeeds, $`\chi(J)=r+1`$. In particular $`|X|`$ plus the number of distinct marked vertices is at least $`h(r+1)`$.

Indeed, $`J`$ is triangle-free and the extra vertices are independent, giving the upper bound. In a proposed coloring of $`J`$ from $`T`$, transfer its coloring of $`X`$ back to $`G`$ and keep $`f`$ elsewhere. Give each shadow based in $`X`$ the new color of its base. For marked bases give the shadows the colors of their copies. For all remaining shadows choose a color of $`B_{v_i}\setminus p(I_i)`$. These choices, together with $`p`$, color the whole extension, a contradiction.

## A path for each choice of auxiliary colors

Fix any $`x\in V(G)`$ and any proper coloring $`g`$ of $`G-x`$ from $`[k-1]`$. Minimum order gives such a coloring. Every color occurs in $`N_G(x)`$, since otherwise $`g`$ extends. For $`z\ne x`$ write
```math
 A_z=[k-1]\setminus g(N_G(z)\setminus\{x\}).
```
These are the available colors with all other vertices of $`G-x`$ fixed. Fix one color $`a`$, let $`C=g^{-1}(a)`$ and put $`Y=N_G(x)\cap C`$. Write $`K=k-2`$ and $`U=[k-1]\setminus\{a\}`$.

**Path lemma.** For every $`t`$-subset $`P`$ of $`U`$, a successful extension forces a simple path
```math
 x,z_1,c_1,z_2,c_2,\ldots,z_j,c_j,\qquad j\ge2,
```
where $`c_j\in Y`$, all earlier $`c_i\in C\setminus Y`$, and the $`z_i`$ are distinct members of $`S\setminus(C\cup\{x\})`$ with $`A_{z_i}\subseteq P`$. We may require that only $`z_1`$ sees $`x`$ and only $`z_j`$ has a neighbor in $`Y`$. Closing the path by $`c_jx`$ gives an odd cycle in $`G`$.

**Proof.** Give $`x`$ a new color $`k`$ and apply the restriction lemma with $`T=\{a,k\}`$ and any coloring $`p`$ of $`D`$ from $`P`$. The graph on $`X=\{x\}\cup C`$ is a star with center $`x`$, leaves $`Y`$ and possibly isolated vertices. In the incidence graph between $`X`$ and the marked copies, $`x`$ must be connected to $`Y`$. Otherwise give $`x`$ and the members of $`C`$ in its incidence component one color and the rest of $`C`$ the other color. Color each marked copy opposite its neighbors, arbitrarily if isolated. This colors $`J`$ with two colors.

Take a shortest incidence path to $`Y`$. The two end conditions follow by shortening. A common neighbor of $`x`$ and any member of $`Y`$ would give a triangle, so $`j\ge2`$. Replace the copies by their distinct bases. Every such base sees a vertex of $`C`$, so $`A_z=B_z\subseteq P`$. This proves the lemma.

## Many cycles using short lists

Fix integers $`1\le e\le d`$, and let $`b_x=|S\cap N_G(x)|`$ and $`q=|S|`$. Suppose the integer $`s`$ satisfies $`2t\le s\le K`$ and
```math
 b_x(2t/s)^{e+1}+q(2t/s)^{d+1}\lt t. \tag{1}
```
**Packing theorem.** For every choice of $`x,g,a`$ satisfying (1), there are at least $`K-s+1`$ paths of the displayed shape and with the end conditions of the path lemma, satisfying the following properties.

* No selected position $`z_i`$ on any path occurs as a selected position on another. Vertices of $`C`$ may be shared.
* The first selected vertices have pairwise distinct $`g`$-colors. The last selected vertices also have pairwise distinct $`g`$-colors, with no restriction between the two ends.
* Each first vertex $`z_1`$ has $`|A_{z_1}|\le e`$. All selected vertices have $`|A_{z_i}|\le d`$.

Here a packed path need not use just $`t`$ colors on its selected positions. Separately there are at least $`\lfloor(K-s)/t\rfloor+1`$ paths for which the selected positions on each path use a single palette of size $`t`$ and those palettes are pairwise disjoint. These paths satisfy all three conditions as well.

**Proof.** Any set of at least $`s`$ colors of $`U`$ contains a $`t`$-set $`P`$ that forces a path meeting the list bounds. Take a uniform $`2t`$-subset of the given colors. For each $`z\in S\setminus(C\cup\{x\})`$ with $`|A_z|>d`$, the chance of containing its whole list is at most $`(2t/s)^{d+1}`$. Apply the analogous estimate with $`e`$ on $`S\cap N_G(x)`$ outside $`C`$. The expected number of offending lists contained in the sample is less than $`t`$. Choose a sample with fewer than $`t`$ and remove one color per contained offending list. Take any remaining $`t`$ colors and apply the path lemma. Repeatedly removing the resulting palettes until fewer than $`s`$ colors remain gives the separate assertion.

For the larger packing, use the incidence graph on $`X`$ and copies of all $`z\in S\setminus X`$ passing the list bounds, using the stricter bound at neighbors of $`x`$. Discard copies with no neighbor in $`C`$. A copy adjacent to $`x`$ can only be used first. A copy adjacent to $`Y`$ can only be used last. These two types are disjoint. Direct a network as follows.

1. From a source go to one initial node per color of $`U`$, then to copies of the first type of that color. Give these copies outgoing arcs to their neighbors in $`C\setminus Y`$.
2. For copies of neither type use arcs both ways to their neighbors in $`C\setminus Y`$.
3. From $`C\setminus Y`$ go to adjacent copies of the last type, then to a final node for their color and from there to a sink.

Give each copy and each initial or final color node capacity one. Give every other vertex and arc capacity $`K+1`$. A path from the source to the sink gives the required path by restoring $`x`$ and appending any neighbor in $`Y`$ at the last copy.

If a cut had capacity at most $`K-s`$, its deleted unit nodes would forbid at most $`K-s`$ colors, using $`g(z)`$ for a deleted copy. This leaves at least $`s`$ colors. The sampling argument gives a path avoiding the cut, since every selected vertex has its own color in its list. This is impossible. Splitting the vertices into input and output nodes and applying integral max-flow min-cut gives the asserted packing.

## A consequence at sublinear cost

Suppose $`k\to\infty`$, $`q=o(n)`$ and $`t=o(\sqrt{k/\log k})`$. We use $`h(k)=\Theta(k^2\log k)`$, from [Davies and Illingworth, Theorem 1](https://arxiv.org/pdf/2107.12288) and [Hefty, Horn, King and Pfender, Theorem 1.3](https://arxiv.org/pdf/2510.19718) as in the [order estimates](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1013-chromatic-ratio/plateaus/README.md). The following conclusions hold for **every** choice of $`g`$ and $`a`$ at the indicated vertices of a successful extension.

1. At every $`x`$ the packing has size $`k-o(k)`$ using just $`|A_z|\le2`$ at all selected positions.
2. There is a set $`V_0`$ with $`\chi(G-V_0)=o(k)`$ and hence $`\chi(G[V_0])=k-o(k)`$, chosen before $`g`$ and $`a`$, on which one can also require $`|A_{z_1}|=1`$ at every first position.

For the first assertion take $`e=d=2`$. We have $`qt^2=o(k^3)`$. Thus (1) holds with $`s=o(k)`$ and $`s\ge2t`$, for example by taking
```math
 s=\left\lceil 2t+4(qt^2)^{1/3}+4\sqrt{k t\log k}\right\rceil .
```
The same choice works for $`e=1`$, $`d=2`$ whenever $`b_x\le k\log k`$. Indeed the two terms of (1) are then at most $`t/4`$ and $`t/8`$.

Take $`V_0=\{x:b_x\le k\log k\}`$. If $`q\le k\log k`$ there is nothing to prove about its complement. Otherwise draw $`j=\lceil\sqrt{q/\log k}\rceil=o(k)`$ vertices independently and uniformly from $`S`$. The expected number of vertices outside $`V_0`$ missed by all their neighborhoods is at most
```math
 n\exp(-jk\log k/q)=o(n),
```
since $`k\sqrt{\log k/q}\to\infty`$. Choose a draw realizing this bound. Its neighborhoods are independent sets, and the missed set has chromatic number $`o(k)`$ by the order lower bound. This proves the assertion.

In particular on $`V_0`$ the first positions give $`k-o(k)`$ distinct colors on selected neighbors unable to change color in $`G-x`$. For each prescribed target color $`a`$, the other ends of the paths give just as many distinct colors on selected vertices **outside** $`N_G(x)\cup\{x\}`$ seeing $`Y`$, each with at most two options. The paths relate the two requirements.

## Scope

The [earlier private-color test](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1013-chromatic-ratio/private.md) finds odd paths between sets of neighbors using pairs of colors in a fixed optimum on $`G-x`$. Here the paths alternate between one color class and selected vertices. Their odd closures use $`x`$. We do not require optimum choices on the selected neighbors or a separate assumption on omissions in the auxiliary graph.

The theorem is necessary for these shared tests, including the model in [the construction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1013-chromatic-ratio/extensions/README.md). It does not show that a graph satisfying the path conditions has a successful extension. Nor does it exclude success with sublinear cost. A small auxiliary order alone gives only $`t=o(k)`$, which need not meet the additional hypothesis in the last section. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1368) concerns the full consecutive-order limit.
