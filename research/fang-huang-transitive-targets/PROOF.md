# Vertex-transitive graphs whose intersecting families beat the canonical density

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3644)

## 1. Statement

Graphs are finite and simple. A family $`\mathcal F`$ of graphs on the vertex set $`[n]`$ is *$`H`$-intersecting* if for all $`G_1,G_2\in\mathcal F`$ the graph $`G_1\cap G_2`$ has a subgraph isomorphic to $`H`$. Its *density* is $`\lvert\mathcal F\rvert/2^{\binom n2}`$. All graphs that contain one fixed copy of $`H`$ form an $`H`$-intersecting family of density $`2^{-e(H)}`$.

**Question ([Fang and Huang, Question 7.1](https://arxiv.org/pdf/2611.27793v1#page=21)).** For a connected graph $`H`$, is it true that the maximum density of an $`H`$-intersecting family of graphs on vertex set $`[n]`$ for every $`n\ge\lvert V(H)\rvert`$ is precisely $`2^{-e(H)}`$, if and only if $`H`$ is vertex-transitive?

For $`m\ge3`$ let $`R_m=C_m\mathbin{\square}K_2`$ be the prism with vertex set $`\mathbb Z_m\times\{0,1\}`$. Its edges are $`\{(i,0),(i,1)\}`$ and $`\{(i,a),(i+1,a)\}`$ for $`i\in\mathbb Z_m`$ and $`a\in\{0,1\}`$. It is cubic and has $`3m`$ edges. Let $`H_m`$ be the complement of $`R_m`$ on the same $`2m`$ vertices, so

```math
e(H_m)=\binom{2m}2-3m .
```

Let $`I(k)`$ be the number of matchings in the complete graph $`K_k`$, the empty matching included.

**Theorem 1.** *Let $`m\ge7`$. The graph $`H_m`$ is connected and vertex-transitive, and for every $`n\ge2m`$ there is an $`H_m`$-intersecting family of graphs on $`[n]`$ with density*

```math
\frac{I(2m)}{8^m}\,2^{-e(H_m)}\gt2^{-e(H_m)} .
```

*Moreover $`I(2m)/8^m\ge(m/4e)^m`$, so the ratio to the canonical density is unbounded.*

**Corollary 2.** *The answer to Question 7.1 is no: being connected and vertex-transitive does not imply that the maximum density is $`2^{-e(H)}`$.*

For $`m=7`$ the graph $`H_7`$ has 14 vertices and 70 edges. Here $`I(14)=2390480`$ and $`8^7=2097152`$, so the ratio is about $`1.14`$.

## 2. Two matchings fit in a prism

**Lemma 3.** *Let $`m\ge3`$ and let $`M_1,M_2`$ be matchings on the same set $`V`$ of $`2m`$ vertices. There is a bijection $`\sigma:V\to V(R_m)`$ that maps every edge of $`M_1\cup M_2`$ to an edge of $`R_m`$.*

*Proof.* Let $`U`$ be the graph $`(V,M_1\cup M_2)`$. Each vertex has degree at most 2 in $`U`$, so each component of $`U`$ is a path, possibly with a single vertex, or a cycle. Along a cycle the edges alternate between $`M_1`$ and $`M_2`$, so every cycle is even, with at least 4 vertices.

We only use the edges of $`R_m`$ in the ladder on the columns $`0,1,\dots,m-1`$, where column $`i`$ is $`\{(i,0),(i,1)\}`$. We place the components on consecutive blocks of columns, from left to right. Let $`c`$ be the first free column.

1. *A component with $`2\ell`$ vertices, a path or a cycle.* Use the columns $`c,\dots,c+\ell-1`$ and the order

   $`(c,0),(c+1,0),\dots,(c+\ell-1,0),(c+\ell-1,1),(c+\ell-2,1),\dots,(c,1).`$

   Consecutive vertices are adjacent in the ladder. The last vertex is adjacent to the first, which closes the cycle when there is one.
2. *Two paths with an odd number of vertices, $`2i+1`$ and $`2j+1`$, where $`i,j\ge0`$.* Use the columns $`c,\dots,c+i+j`$. Place the first path along

   $`(c+i,0),(c+i-1,0),\dots,(c,0),(c,1),(c+1,1),\dots,(c+i-1,1)`$

   and the second along

   $`(c+i,1),(c+i+1,1),\dots,(c+i+j,1),(c+i+j,0),(c+i+j-1,0),\dots,(c+i+1,0).`$

   For $`i=0`$ the first path is the single vertex $`(c,0)`$, and for $`j=0`$ the second is the single vertex $`(c+i,1)`$. Consecutive vertices are adjacent in the ladder, and the two paths together use every vertex of the block exactly once.

The number of components with an odd number of vertices is even, because $`\lvert V\rvert=2m`$ is even. All of them are paths. Pair them up and use step 2 for each pair, and use step 1 for every other component. Each block has half as many columns as it has vertices, so the blocks fill exactly $`m`$ columns. $`\square`$

## 3. Counting matchings

**Lemma 4.** *$`I(2m)\gt8^m`$ for every $`m\ge7`$, and $`I(2m)\ge(2m/e)^m`$ for every $`m\ge1`$.*

*Proof.* A fixed vertex is either unmatched or matched to one of the others, so $`I(k)=I(k-1)+(k-1)I(k-2)`$ with $`I(0)=I(1)=1`$. The values for $`k=2,\dots,14`$ are

```math
2,\ 4,\ 10,\ 26,\ 76,\ 232,\ 764,\ 2620,\ 9496,\ 35696,\ 140152,\ 568504,\ 2390480 .
```

So $`I(14)=2390480\gt2097152=8^7`$. Since $`I(2m+1)\ge I(2m)`$, the recurrence gives $`I(2m+2)\ge(2m+2)I(2m)\ge16\,I(2m)`$ for $`m\ge7`$, and the first claim follows by induction.

For the second claim count only perfect matchings. There are $`(2m)!/(2^mm!)=\prod_{i=1}^m(2i-1)`$ of them. Put $`a_m=\prod_{i=1}^m(2i-1)`$ and $`b_m=(2m/e)^m`$. Then $`a_1=1\ge2/e=b_1`$, and

```math
\frac{b_{m+1}}{b_m}=\frac{2(m+1)}e\Bigl(1+\frac1m\Bigr)^m\le2m+1=\frac{a_{m+1}}{a_m} .
```

The inequality says $`(1+\tfrac1m)^m(1+\tfrac1{2m+1})\le e`$, because $`\tfrac{2m+2}{2m+1}=1+\tfrac1{2m+1}`$. To prove it take logarithms. With $`x=\tfrac1{2m+1}`$ we have $`1+\tfrac1m=\tfrac{1+x}{1-x}`$ and $`m=\tfrac{1-x}{2x}`$, so the left side has logarithm

```math
\frac{1-x}{2x}\ln\frac{1+x}{1-x}+\ln(1+x)=\frac{(1+x)\ln(1+x)-(1-x)\ln(1-x)}{2x}.
```

The derivative of $`(1+x)\ln(1+x)-(1-x)\ln(1-x)`$ is $`2+\ln(1-x^2)\le2`$ and its value at $`0`$ is $`0`$, so the logarithm is at most $`1`$. $`\square`$

## 4. Proof of Theorem 1

The maps $`(i,a)\mapsto(i+s,a+b)`$ are automorphisms of $`R_m`$ and act transitively on its vertices. A graph and its complement have the same automorphisms, so $`H_m`$ is vertex-transitive. It is regular of degree $`2m-4\ge m`$. If it were disconnected, its smallest component would have at most $`m`$ vertices and hence degree at most $`m-1`$. So $`H_m`$ is connected.

Fix a set $`V\subseteq[n]`$ of $`2m`$ vertices and let $`K_V`$ be the complete graph on $`V`$. Let $`\mathcal F`$ be the family of all graphs $`G`$ on $`[n]`$ for which the pairs inside $`V`$ that are not edges of $`G`$ form a matching. The pairs not contained in $`V`$ are free, so the density of $`\mathcal F`$ is

```math
\frac{I(2m)}{2^{\binom{2m}2}}=\frac{I(2m)}{2^{3m}}\,2^{-e(H_m)} .
```

Let $`G_1,G_2\in\mathcal F`$, and let $`M_1,M_2`$ be the matchings of their missing pairs inside $`V`$. Inside $`V`$, the graph $`G_1\cap G_2`$ is $`K_V`$ minus $`M_1\cup M_2`$. Take $`\sigma`$ from Lemma 3. Every edge $`xy`$ of $`H_m`$ is a non-edge of $`R_m`$, so $`\sigma^{-1}(x)\sigma^{-1}(y)`$ is not in $`M_1\cup M_2`$ and is an edge of $`G_1\cap G_2`$. Hence $`\sigma^{-1}`$ embeds $`H_m`$ in $`G_1\cap G_2`$, and $`\mathcal F`$ is $`H_m`$-intersecting.

Lemma 4 gives $`I(2m)\gt8^m`$ for $`m\ge7`$ and $`I(2m)/8^m\ge(2m/8e)^m=(m/4e)^m`$. $`\square`$

Corollary 2 follows, because $`H_7`$ is connected and vertex-transitive, but for every $`n\ge14`$ the maximum density of an $`H_7`$-intersecting family on $`[n]`$ is larger than $`2^{-e(H_7)}`$.

## 5. Remarks

**Size of the gap.** Write $`h=2m`$. The ratio in Theorem 1 is $`h^{(1/2+o(1))h}`$. The lower bound is in the theorem. For the upper bound, there are $`\binom h{2j}(2j-1)!!`$ matchings with $`j`$ edges, where $`(2j-1)!!\le h^{h/2}`$, so $`I(h)\le2^hh^{h/2}`$. When $`n=\lvert V(H)\rvert=h`$, no graph $`H`$ allows a ratio above $`h!`$. Every member of an $`H`$-intersecting family contains one of the at most $`h!`$ copies of $`H`$ on $`[h]`$, and each copy lies in $`2^{\binom h2-e(H)}`$ graphs. So for $`n=h`$ the exponent $`h\log h`$ has the right order.

**What stays open.** Theorem 1 refutes one of the two implications. It does not decide whether $`C_4`$ has maximum density $`2^{-4}`$ for every $`n\ge4`$, or whether some connected graph that is not vertex-transitive has maximum density $`2^{-e(H)}`$ for every $`n\ge\lvert V(H)\rvert`$. Fang and Huang raise both points after the question.
