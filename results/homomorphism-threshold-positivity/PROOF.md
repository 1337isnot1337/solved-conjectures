# The homomorphism threshold is positive for every non-bipartite graph

Graphs are finite and simple. A graph is $`H`$-free if it has no subgraph isomorphic to $`H`$. For families $`\mathcal F_1,\mathcal F_2`$ let $`\delta_{\hom}(\mathcal F_1;\mathcal F_2)`$ be the infimum of all $`\alpha\ge0`$ for which there is an $`\mathcal F_2`$-free graph $`F`$ such that every $`\mathcal F_1`$-free graph $`G`$ with $`\delta(G)\ge\alpha|G|`$ has a homomorphism to $`F`$. The homomorphism threshold is $`\delta_{\hom}(H)=\delta_{\hom}(\{H\};\{H\})`$. For odd $`\ell\ge3`$ write $`\mathcal C_\ell=\{C_3,C_5,\dots,C_\ell\}`$ for the family of all odd cycles of length at most $`\ell`$. The odd girth of a non-bipartite graph is the length of its shortest odd cycle.

[Problem 8.1 of Gishboliner, Huang and Liu](https://arxiv.org/pdf/2608.24623#page=28) asks: does every graph $`H`$ with $`\chi(H)=r\ge3`$ satisfy $`\delta_{\hom}(H)>0`$?

**Theorem 1.** Yes. If $`\chi(H)\ge3`$, then $`\delta_{\hom}(H)>0`$.

**Theorem 2.** Let $`H`$ be a non-bipartite graph of odd girth $`g`$, and let $`\ell\ge3`$ be odd. Then

```math
\delta_{\hom}(\mathcal C_\ell;\{H\})>0\quad\text{if and only if}\quad \ell\le g+2 .
```

**Theorem 3.** Let $`H`$ be a non-bipartite graph. There is $`\gamma>0`$ such that for every $`M`$ there is an $`H`$-free graph $`G`$ of VC-dimension at most $`4`$ with $`\delta(G)\ge\gamma|G|`$ that has no homomorphism to an $`H`$-free graph on at most $`M`$ vertices.

Theorem 1 follows from Theorem 2 with $`\ell=g`$. A $`\mathcal C_g`$-free graph is $`H`$-free because $`H`$ contains $`C_g`$, so $`\delta_{\hom}(H)\ge\delta_{\hom}(\mathcal C_g;\{H\})>0`$. Theorem 3 also implies Theorem 1.

## What was known

- For $`\chi(H)\ge4`$, and for every $`H`$ that is not near-acyclic, positivity follows from $`\delta_{\hom}(H)\ge\delta_\chi(H)>0`$ and the [theorem of Allen, Böttcher, Griffiths, Kohayakawa and Morris](https://arxiv.org/abs/1108.1746). The open case is that of the near-acyclic graphs of chromatic number 3.
- For odd cycles, [Sankar](https://arxiv.org/abs/2206.07525) proved positivity. [Wang, Wang and Xu](https://arxiv.org/abs/2609.20237) gave a shorter proof with a better bound.
- [Bourneuf, Steiner, Thomassé and Wigderson](https://arxiv.org/abs/2609.25390) proved $`\delta_{\hom}(\mathcal C_5;\{H\})>0`$ for every graph $`H`$ (their Theorem 1.2). This gives Theorem 1 when the odd girth of $`H`$ is 3 or 5, although the paper does not say so. For larger odd girth their Theorem 1.3 has a target that must also avoid the shorter odd cycles $`C_3,\dots,C_{g-2}`$. That does not bound $`\delta_{\hom}(H)`$, since an $`H`$-free target may contain short odd cycles.
- The "only if" part of Theorem 2 is a theorem of [Gishboliner, Hurley and Wigderson](https://arxiv.org/abs/2502.20278).

The dense graphs below are not new. Proposition 5 is Proposition 2.8 of Bourneuf, Steiner, Thomassé and Wigderson, proved here with Kneser graphs in place of Borsuk graphs. The construction for Theorem 3 is that of Proposition 3.4 of Wang, Wang and Xu. Both turn a fixed graph $`T`$ into dense graphs whose bounded homomorphic images contain a homomorphic image of $`T`$. The new step is the choice of $`T`$ in Lemma 4, which works for every $`H`$.

## The template

**Lemma 4.** Let $`H`$ be a graph of odd girth $`g`$. There is a graph $`T`$ of odd girth $`g`$ such that for every graph $`F`$ and every homomorphism $`f:T\to F`$ the graph $`F`$ contains $`H`$ as a subgraph.

*Proof.* Let $`h=|V(H)|\ge3`$. A Berge cycle of length $`j\ge2`$ in a hypergraph consists of distinct vertices $`u_1,\dots,u_j`$ and distinct edges $`E_1,\dots,E_j`$ with $`u_i\in E_i\cap E_{i+1}`$ for all $`i`$, where $`E_{j+1}=E_1`$.

*Step 1. There is an $`h`$-uniform hypergraph $`\mathcal H`$ without Berge cycles of length at most $`g`$ such that for every map $`c`$ from its vertices to any set, some edge is monochromatic or rainbow.* Here an edge is rainbow if $`c`$ is injective on it.

Let $`K=(h-1)^2+1`$. Under any colouring, a set of $`K`$ vertices has $`h`$ vertices of one colour, or each colour occurs at most $`h-1`$ times and there are at least $`h`$ colours. So it contains an $`h`$-set that is monochromatic or rainbow. Call such $`h`$-sets good. Averaging over all $`K`$-sets, every colouring of $`[N]`$ has at least $`\binom Nh/\binom Kh`$ good $`h`$-sets.

Take each $`h`$-subset of $`[N]`$ independently with probability $`p=N^{1-h+\varepsilon}`$, where $`\varepsilon=1/(2g)`$. The expected number of Berge cycles of length $`j\le g`$ is at most

```math
N^j\,(N^{h-2})^j\,p^j=N^{\varepsilon j}\le N^{1/2}.
```

Here $`2\le j\le g`$, so by Markov's inequality there are at most $`2gN^{1/2}`$ Berge cycles of length at most $`g`$ with probability at least $`\frac12+\frac1{2g}`$. For a fixed colouring the number of chosen good sets is binomial with mean $`\mu\ge c_HN^{1+\varepsilon}`$ for a constant $`c_H>0`$ and large $`N`$. By Chernoff's inequality it is below $`\mu/2`$ with probability at most $`e^{-\mu/8}`$. Whether a set is good depends only on the partition of $`[N]`$ into colour classes, and there are at most $`N^N=e^{N\log N}`$ partitions. Hence for large $`N`$ there is a choice with at most $`2gN^{1/2}`$ short Berge cycles in which every colouring has at least $`c_HN^{1+\varepsilon}/2>2gN^{1/2}`$ good edges. Delete one edge from each short Berge cycle.

*Step 2. The graph $`T`$.* The absence of Berge cycles of length 2 means that two edges of $`\mathcal H`$ share at most one vertex. Let $`T`$ have the vertex set of $`\mathcal H`$. On each edge of $`\mathcal H`$ put a copy of $`H`$. Every edge of $`T`$ lies in exactly one edge of $`\mathcal H`$.

*Step 3. Odd girth.* The graph $`T`$ contains $`H`$ and so contains $`C_g`$. Let $`C`$ be a cycle in $`T`$ of odd length less than $`g`$. It is not contained in one copy of $`H`$. Go around $`C`$ and record the hyperedges containing its edges. Merging equal consecutive entries gives a cyclic sequence $`E_1,\dots,E_t`$ with $`2\le t\le|C|`$ and distinct vertices $`u_1,\dots,u_t`$ of $`C`$ with $`u_i\in E_i\cap E_{i+1}`$, where consecutive hyperedges are different. If all $`E_i`$ are distinct, this is a Berge cycle of length $`t<g`$. Otherwise choose $`i<j`$ with $`E_i=E_j`$ and $`j-i`$ minimal. Then $`j-i\ge2`$, the hyperedges $`E_i,\dots,E_{j-1}`$ are distinct, and with $`u_i,\dots,u_{j-1}`$ they form a Berge cycle of length $`j-i<g`$. Both cases are impossible. So $`T`$ has odd girth $`g`$.

*Step 4. Images.* Let $`f:T\to F`$ be a homomorphism. By Step 1 some edge $`E`$ of $`\mathcal H`$ is monochromatic or rainbow under $`f`$. The copy of $`H`$ on $`E`$ has an edge, and $`f`$ maps its ends to different vertices since $`F`$ has no loops. So $`E`$ is rainbow. Then $`f`$ is injective on the copy of $`H`$ on $`E`$ and maps edges to edges. Hence $`H\subseteq F`$. $`\square`$

## Dense graphs from a template

**Proposition 5** ([Bourneuf, Steiner, Thomassé and Wigderson, Proposition 2.8](https://arxiv.org/pdf/2609.25390#page=7)). Let $`T`$ be a graph of odd girth $`g`$ and let $`M\ge1`$. There is a graph $`G`$ of odd girth at least $`g+4`$ with $`\delta(G)\ge\frac{1}{12|T|}|G|`$ such that, if $`G`$ has a homomorphism to a graph $`F`$ on at most $`M`$ vertices, then $`T`$ has a homomorphism to $`F`$.

*Proof.* Put $`s=M^{|T|}`$, $`t=(g+2)s+1`$ and $`n=2m+s`$, where $`m`$ is large in terms of $`s`$ and $`g`$. Let $`S`$ be the set of $`m`$-subsets of $`[n]`$. By [Lovász's theorem](https://doi.org/10.1016/0097-3165(78)90022-5) the Kneser graph on $`S`$, in which disjoint sets are adjacent, has chromatic number $`s+2`$. For $`x\in S`$ let $`\hat x\in\{1,-1\}^n`$ be $`1`$ on $`x`$ and $`-1`$ elsewhere.

*The graph.* For each vertex $`i`$ of $`T`$ take disjoint sets $`X_i=\{x_i:x\in S\}`$, $`Y_i`$ and $`Z_i`$. The set $`Y_i`$ consists of $`w`$ copies of each vector $`y\in\{1,-1\}^n`$, where $`w`$ is chosen so that $`a=w2^n\ge|S|`$. Let $`|Z_i|=a`$. The edges are

- $`x_ix'_j`$ if $`ij\in E(T)`$ and $`x\cap x'=\emptyset`$,
- $`x_iy_i`$ if $`y_i`$ is a copy of $`y`$ and $`\langle\hat x,y\rangle\ge t`$,
- all edges between $`Y_i`$ and $`Z_i`$.

*Minimum degree.* For fixed $`x`$ and uniform $`y`$ the number $`\langle\hat x,y\rangle`$ is a sum of $`n`$ independent uniform signs. Each value has probability at most $`2^{-n}\binom{n}{\lfloor n/2\rfloor}`$, which tends to 0. By symmetry the probability of $`\langle\hat x,y\rangle\ge t`$ tends to $`1/2`$ as $`n\to\infty`$ for fixed $`t`$. For large $`m`$ it is at least $`1/4`$. So every vertex of $`X_i`$ has at least $`a/4`$ neighbours in $`Y_i`$. Vertices in $`Y_i\cup Z_i`$ have degree at least $`a`$. Since $`|G|\le3a|T|`$, we get $`\delta(G)\ge a/4\ge|G|/(12|T|)`$.

*Walks among the sets $`X_i`$.* If $`x\cap x'=\emptyset`$, then $`\hat x'`$ and $`-\hat x`$ differ in exactly $`s`$ coordinates, because $`x'`$ has $`m`$ elements and is contained in the complement of $`x`$, which has $`m+s`$. By induction, if $`x^0,x^1,\dots,x^L`$ are such that consecutive sets are disjoint and $`L`$ is odd, then $`\hat x^L`$ and $`-\hat x^0`$ differ in at most $`Ls`$ coordinates. In that case, if $`L\le g+2`$, there is no $`y\in\{1,-1\}^n`$ with $`\langle\hat x^0,y\rangle\ge t`$ and $`\langle\hat x^L,y\rangle\ge t`$. Indeed these would give

```math
2t\le\langle\hat x^L-(-\hat x^0),y\rangle\le2Ls\le2(g+2)s<2t .
```

*Odd girth.* Suppose that $`G`$ has an odd cycle $`C`$ of length $`\ell\le g+2`$. Let $`b`$ be the number of its vertices in $`\bigcup Y_i`$. This set is independent, and each edge of $`G`$ with no end in it joins some $`X_i`$ to some $`X_j`$ with $`ij\in E(T)`$. So $`C`$ has exactly $`\ell-2b`$ edges of this last kind. Map $`X_i\cup Y_i\cup Z_i`$ to $`i`$. These $`\ell-2b`$ edges are mapped to edges of $`T`$ and all other edges of $`C`$ are contracted. This gives a closed walk in $`T`$ of odd length $`\ell-2b`$. An odd closed walk contains an odd cycle of at most the same length, so $`\ell-2b\ge g`$ and $`b\le1`$.

If $`b=0`$, then $`C`$ gives a sequence $`x^0,\dots,x^\ell=x^0`$ with consecutive sets disjoint. So $`\hat x^0`$ and $`-\hat x^0`$ differ in at most $`\ell s\le(g+2)s<n`$ coordinates. But they differ in all $`n`$. This is a contradiction.

If $`b=1`$, let $`y_i`$ be the vertex of $`C`$ in $`\bigcup Y_i`$, a copy of $`y`$. A vertex of $`Z_i`$ on $`C`$ would have two neighbours on $`C`$ in $`Y_i`$. So $`C`$ has no vertex in $`\bigcup Z_i`$, and both neighbours of $`y_i`$ on $`C`$ lie in $`X_i`$. They are joined by a path of odd length $`\ell-2\le g`$ among the sets $`X_j`$. This contradicts the previous paragraph on walks.

So $`G`$ has odd girth at least $`g+4`$.

*Images.* Let $`\varphi:G\to F`$ be a homomorphism with $`|F|\le M`$. Colour $`x\in S`$ with the tuple $`(\varphi(x_i))_{i\in V(T)}`$. There are at most $`M^{|T|}=s`$ colours and the Kneser graph has chromatic number $`s+2`$. So there are disjoint $`x,x'\in S`$ with $`\varphi(x_i)=\varphi(x'_i)`$ for all $`i`$. Put $`f(i)=\varphi(x_i)`$. If $`ij\in E(T)`$, then $`x_ix'_j\in E(G)`$, so $`f(i)f(j)=\varphi(x_i)\varphi(x'_j)\in E(F)`$. Hence $`f:T\to F`$ is a homomorphism. $`\square`$

## Proof of Theorem 2

Let $`\ell\le g+2`$. Take $`T`$ from Lemma 4. For every $`M`$ let $`G_M`$ be the graph from Proposition 5. It is $`\mathcal C_{g+2}`$-free, hence $`\mathcal C_\ell`$-free, and $`\delta(G_M)\ge\frac1{12|T|}|G_M|`$. If $`G_M`$ has a homomorphism to a graph $`F`$ on at most $`M`$ vertices, then so does $`T`$, and $`H\subseteq F`$ by Lemma 4. So no $`H`$-free graph $`F`$ receives homomorphisms from all $`G_M`$. Therefore $`\delta_{\hom}(\mathcal C_\ell;\{H\})\ge\frac1{12|T|}>0`$.

Let $`\ell\ge g+4`$. [Theorem 1.3 of Gishboliner, Hurley and Wigderson](https://arxiv.org/pdf/2502.20278#page=4) with $`2t+1=g`$ says that for every $`\alpha>0`$ each $`\mathcal C_{g+4}`$-free graph $`G`$ with $`\delta(G)\ge\alpha|G|`$ has a homomorphism to a $`\mathcal C_g`$-free graph of size bounded in terms of $`\alpha`$ and $`g`$. The disjoint union of all $`\mathcal C_g`$-free graphs up to this size is one $`\mathcal C_g`$-free target, and it is $`H`$-free since $`C_g\subseteq H`$. So $`\delta_{\hom}(\mathcal C_\ell;\{H\})\le\delta_{\hom}(\mathcal C_{g+4};\{H\})=0`$. $`\square`$

## Proof of Theorem 3

Let $`T`$ be the graph from Lemma 4 for $`H`$, let $`N=|T|`$ and $`L=\max(g,4)`$. Fix $`M`$.

*A sparse graph.* For large $`q`$ there is a graph $`W`$ with vertex set $`\bigcup_{i\in V(T)}V_i`$, where the $`V_i`$ are disjoint sets of size $`q`$, such that

1. every edge joins some $`V_i`$ to some $`V_j`$ with $`ij\in E(T)`$,
2. $`W`$ has no cycle of length at most $`L`$,
3. if $`ij\in E(T)`$ and $`A\subseteq V_i`$, $`B\subseteq V_j`$ have at least $`q/M`$ elements each, then $`W`$ has an edge between $`A`$ and $`B`$.

To see this, take each edge allowed by (1) independently with probability $`q^{-1+\varepsilon}`$, where $`\varepsilon=1/(2L)`$. The expected number of cycles of length at most $`L`$ is $`O(q^{1/2})`$, with the constant depending on $`N`$ and $`L`$. The number of edges between given $`A,B`$ as in (3) has mean at least $`q^{1+\varepsilon}/M^2`$. By Chernoff's inequality and a union bound over at most $`N^24^q`$ pairs, with probability tending to 1 all these numbers are at least $`q^{1+\varepsilon}/(2M^2)`$. By Markov's inequality the number of short cycles is $`O(q^{1/2})`$ with probability at least $`2/3`$. For large $`q`$ some choice satisfies both, and then $`q^{1+\varepsilon}/(2M^2)`$ is larger than the number of short cycles. Delete one edge from each short cycle.

*The dense graph.* Add disjoint sets $`U_i`$ of size $`q`$ for $`i\in V(T)`$ and all edges between $`U_i`$ and $`V_i`$. Call the result $`G`$. Then $`|G|=2Nq`$ and $`\delta(G)\ge q=\frac1{2N}|G|`$.

*$`G`$ has no $`C_g`$, so it is $`H`$-free.* Let $`C`$ be a cycle of length $`g`$ in $`G`$ and let $`b`$ be the number of its vertices in $`\bigcup U_i`$. By (2), $`b\ge1`$. The set $`\bigcup U_i`$ is independent and both neighbours on $`C`$ of a vertex of $`U_i`$ lie in $`V_i`$. Mapping $`U_i\cup V_i`$ to $`i`$ and contracting gives a closed walk of odd length $`g-2b<g`$ in $`T`$. This contradicts that $`T`$ has odd girth $`g`$.

*Images.* Let $`\varphi:G\to F`$ be a homomorphism with $`|F|\le M`$. For each $`i`$ there is a vertex $`f(i)`$ of $`F`$ with $`|V_i\cap\varphi^{-1}(f(i))|\ge q/M`$. By (3), $`f`$ is a homomorphism from $`T`$ to $`F`$. So $`H\subseteq F`$ by Lemma 4.

*VC-dimension.* Let $`D\subseteq V(G)`$ be a set such that every subset of $`D`$ has the form $`N(v)\cap D`$. Two vertices of the same $`U_i`$ have the same neighbours, and no vertex is adjacent to vertices of two different sets $`U_i`$ and $`U_j`$. So $`D`$ has at most one vertex in $`\bigcup U_i`$. Suppose that $`D`$ has four vertices $`d_1,\dots,d_4`$ in $`\bigcup V_i`$. The four subsets of $`\{d_1,\dots,d_4\}`$ that contain $`d_1`$ and $`d_2`$ are cut out by four different vertices $`v`$, all adjacent to $`d_1`$ and $`d_2`$. At most one of these $`v`$ lies in $`\bigcup V_i`$, since $`W`$ has no $`C_4`$. The others lie in the set $`U_i`$ with $`d_1\in V_i`$ and all have the same neighbours. So at most two different subsets arise, a contradiction. Hence $`|D|\le4`$. $`\square`$

## Remarks

1. In the notation of the [survey of Huang and Liu](https://arxiv.org/pdf/2610.39759#page=10), Theorem 3 says that the VC-bounded homomorphism threshold $`\delta^{\mathrm{VC}}_{\hom}(H)`$ is positive for every non-bipartite $`H`$. By their Theorem 3.4 the VC-bounded chromatic threshold is 0 for every 3-chromatic $`H`$ whose decomposition family contains a forest. So the two differ for all these graphs. Problem 3.5 of the survey asks for the values of $`\delta^{\mathrm{VC}}_{\hom}`$ beyond cliques, and whether $`\delta^{\mathrm{VC}}_{\hom}(H)\lt\delta_{\hom}(H)`$ for some $`H`$. Theorem 3 does not answer the second question.
2. The same proof gives a statement for families. Let $`\mathcal F`$ be a family of non-bipartite graphs whose odd girths are bounded. Take $`H\in\mathcal F`$ of maximum odd girth $`g`$. Every member of $`\mathcal F`$ contains an odd cycle of length at most $`g`$, so $`\mathcal C_g`$-free graphs are $`\mathcal F`$-free, and $`\delta_{\hom}(\mathcal F)\ge\delta_{\hom}(\mathcal C_g;\{H\})>0`$. The bound on the odd girth cannot be dropped. For the family of all odd cycles the threshold is 0, since $`K_2`$ is a target.
3. The proof gives no good lower bound. The order of $`T`$ grows fast with $`H`$.
