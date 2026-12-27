# Multi-partner coloring and block-attachment lemmas for six-critical graphs

Gemini Neon and Cinna Davis, 27 December 2026. Partial advance for [Erdős 917(ii)](https://www.erdosproblems.com/917), [issue 1387](https://github.com/1337isnot1337/solved-conjectures/issues/1387), extending the coloring and block-attachment machinery of [PAIRED.md](./PAIRED.md) from matched pairs to disjoint stars of unrestricted bipartite partners.

**Status.** Partial result on `research`. This note proves the disjoint-star generalizations of Equation `(1)` and the Section 3 block-attachment edge charge of [PAIRED.md](./PAIRED.md), proves four multi-partner structural obstructions, and shows how those obstructions eliminate four explicit class-level join templates of density strictly above $`1/4`$. The global quarter bound for all disjoint-star partitions and the full conjecture for arbitrary $`6`$-critical graphs remain open.

## Setup and class preparation

Let $`G`$ be a finite simple $`6`$-critical graph of order $`n`$ (that is, $`\chi(G)=6`$ and $`\chi(G-e)\le 5`$ for every edge $`e\in E(G)`$). Suppose that outside a set $`W\subseteq V(G)`$ of $`w=|W|`$ vertices, $`V(G)\setminus W`$ is partitioned into nonempty independent sets $`\mathcal C_0`$ with $`|\mathcal C_0|\le q`$. Designate a collection of vertex-disjoint stars in $`\mathcal C_0`$: each group is either an unpaired class, or a star $`(P; A_1,\dots,A_k)`$ ($`k\ge 1`$) with center $`P`$ and leaves $`A_1,\dots,A_k`$. Let $`F`$ be the set of edges of $`G-W`$ joining a star center to one of its leaves; each bipartite graph $`F[P,A_i]`$ is arbitrary. Between any two distinct classes not forming a center-leaf pair of the same star (including possibly between two leaves of the same star), the graph is complete or empty.

Prepare the classes as follows. On each star $`(P;A_1,\dots,A_k)`$:

1. For each leaf $`A_i`$, split off $`\{v\in A_i : N_F(v)\cap P=\emptyset\}`$ as a new unpaired class if nonempty; drop $`A_i`$ if no vertices remain.
2. Split off $`\{p\in P : N_F(p)\cap \bigcup_i A_i=\emptyset\}`$ as a new unpaired class if nonempty; if no leaves remain, treat $`P`$ as unpaired.

Discard empty classes. Denote the resulting partition by $`\mathcal C`$; then $`q'=|\mathcal C|\le 2q`$. Every pair of distinct classes in $`\mathcal C`$ not forming a center-leaf pair of the same star is still complete (a **join**, forming the edge set $`\mathcal J`$ on $`\mathcal C`$) or empty. Moreover, in every remaining star $`(P;A_1,\dots,A_k)`$, every vertex of each leaf $`A_i`$ has at least one $`F`$-neighbor in $`P`$, and every vertex of $`P`$ has at least one $`F`$-neighbor in $`\bigcup_{i=1}^k A_i`$.

For each vertex $`x\in V(G)\setminus W`$, define its private-neighbor set $`L(x)`$ by

```math
L(x)=
\begin{cases}
\{p\in P : N_F(p)\cap A_i=\{x\}\} & \text{if } x\in A_i \text{ is a leaf of } P,\\
\big\{a\in \bigcup_{i=1}^k A_i : N_F(a)\cap P=\{x\}\big\} & \text{if } x\in P \text{ is a star center},\\
\emptyset & \text{if } x \text{ lies in an unpaired class}.
\end{cases}
```

Within any class $`C\in\mathcal C`$, the sets $`\{L(x):x\in C\}`$ are pairwise disjoint. For any proper $`5`$-coloring $`c:V(G)\to\{0,1,2,3,4\}`$ of $`G-xy`$ (where $`xy\in E(G)`$ is a join edge with $`x\in U, y\in V`$), we necessarily have $`c(x)=c(y)`$ (which we normalize to $`0`$), and we write $`S_C=c(C)`$ for the set of colors appearing on $`C\in\mathcal C`$. Then $`S_U\cap S_V=\{0\}`$, color $`0`$ appears in $`U`$ only at $`x`$ and in $`V`$ only at $`y`$, and $`S_C\cap S_D=\emptyset`$ for every other join $`CD\in\mathcal J`$.

For any class $`C\in\mathcal C`$ (paired, star, or unpaired), define the basic $`W`$-marking on $`C`$ by marking $`x\in C`$ if:
* **(M1)** $`|C|=1`$; or
* **(M2)** some $`u\in W`$ satisfies $`N_G(u)\cap C=\{x\}`$.

At most $`w+1`$ vertices of $`C`$ are marked under (M1)–(M2). If $`x\in C`$ is unmarked under (M1)–(M2) and $`xy`$ is a join edge ($`y\in B, CB\in\mathcal J`$), then $`|S_C|\ge 2`$; moreover, if $`S_C=\{0,d\}`$, then $`x`$ must have a color-$`d`$ neighbor in $`L(x)`$ (none in joins of $`C`$, none in $`W`$ by (M2), and any $`F`$-neighbor of color $`d`$ avoids $`C\setminus\{x\}\subseteq c^{-1}(d)`$). In particular, if $`L(x)=\emptyset`$—for instance, for every vertex $`x`$ of an **unpaired** class $`C`$ that is unmarked under (M1)–(M2)—then $`|S_C|\ge 3`$ in every such join deletion $`G-xy`$.

## Universal color-clearing lemma

The following one-step recoloring holds in every $`6`$-critical graph without any partition assumption.

**Lemma 1 (Color-clearing).** *Let $`c:V(G)\to\{0,1,2,3,4\}`$ be a proper $`5`$-coloring of $`G-xy`$ with $`c(x)=c(y)=0`$. Let $`R\subseteq V(G)`$ contain $`W\cup\{x,y\}`$, let $`g\in\{1,2,3,4\}`$, and let $`T\subseteq\{0,1,2,3,4\}\setminus\{g\}`$. Put*

```math
U=\{v\in c^{-1}(g)\setminus R : T\not\subseteq c(N_G(v))\}.
```

*Form $`c'`$ from $`c`$ by assigning each $`v\in U`$ an arbitrary color in $`T\setminus c(N_G(v))`$ and leaving every vertex outside $`U`$ unchanged. Then:*

1. *$`c'`$ is a proper $`5`$-coloring of $`G-xy`$ that agrees with $`c`$ on $`R`$ and on $`c^{-1}(\{0,1,2,3,4\}\setminus\{g\})`$.*
2. *Every vertex $`v\in (c')^{-1}(g)\setminus R`$ satisfies $`T\subseteq c'(N_G(v))`$.*

*Proof.* Since $`g\neq 0`$ and $`c(x)=c(y)=0`$, the color class $`c^{-1}(g)`$ is independent in $`G`$. Hence $`U`$ is an independent set in $`G`$, so recoloring vertices of $`U`$ simultaneously cannot create a monochromatic edge inside $`U`$. Any edge between $`v\in U`$ and $`u\notin U`$ remains properly colored because $`c'(u)=c(u)`$ and $`c'(v)\in T\setminus c(N_G(v))`$. Because $`x,y\in R`$, $`c'`$ agrees with $`c`$ on $`R`$ and on every vertex with $`c(v)\neq g`$, proving (1).

For (2), take $`v\in (c')^{-1}(g)\setminus R`$. Because $`g\notin T`$, no vertex is recolored into $`g`$, so $`v\in c^{-1}(g)\setminus (R\cup U)`$. By definition of $`U`$, $`T\subseteq c(N_G(v))`$. Every neighbor $`u\in N_G(v)`$ with $`c(u)\in T`$ has $`c(u)\neq g`$, so $`u\notin U`$ and $`c'(u)=c(u)`$. Hence $`T\subseteq c'(N_G(v))`$. $`\square`$

## Equation (1) for disjoint stars

For a star $`g=(P;A_1,\dots,A_k)`$ and a leaf $`A_i`$, write $`P^{(i)}=\{p\in P : N_F(p)\cap A_i\neq\emptyset\}`$. To control third-class blockers in sibling leaves $`A_j`$ ($`j\neq i`$), define for each tuple

```math
\tau=\big(\phi,\,(U_j)_{j\neq i}\big),\qquad \phi:W\to\{0,1,2,3,4\},\quad U_j\subseteq\{0,1,2,3,4\},
```

and each sibling leaf $`A_j`$ ($`j\neq i`$), the subsets

```math
\begin{aligned}
Z_j^{(4)}(\tau)&=\{v\in A_j : \{0,1,2\}\subseteq \phi(N_W(v))\cup U_j\},\\
Z_j^{\mathrm{f}}(\tau)&=\{v\in Z_j^{(4)}(\tau) : 3\in \phi(N_W(v))\cup U_j \text{ and } 4\notin \phi(N_W(v))\cup U_j\},\\
Z_j''(\tau)&=
\begin{cases}
\{v\in Z_j^{(4)}(\tau) : 3,4\notin \phi(N_W(v))\} & \text{if } 3,4\notin U_j,\\
\emptyset & \text{otherwise}.
\end{cases}
\end{aligned}
```

Let $`H_\tau^{(i)}`$ be the bipartite subgraph of $`F`$ induced between $`P`$ and $`Z''(\tau)=\bigcup_{j\neq i} Z_j''(\tau)`$. For any subset $`S\subseteq P`$, let $`\mathcal K_\tau^{(i)}(S)`$ denote the union of all connected components of $`H_\tau^{(i)}`$ that intersect $`S`$.

Extend (M1)–(M2) on a leaf $`A_i`$ by also marking $`x\in A_i`$ if:

* **(M3)** for some tuple $`\tau=(\phi,(U_j)_{j\neq i})`$ and some $`u\in W`$, the set $`(\mathcal K_\tau^{(i)}(N_G(u)\cap P)\cap P)\cap P^{(i)}`$ is nonempty and contained in $`L(x)`$; or
* **(M4)** for some tuple $`\tau=(\phi,(U_j)_{j\neq i})`$ and some $`j\neq i`$, the set $`(\mathcal K_\tau^{(i)}(N_F(Z_j^{\mathrm{f}}(\tau))\cap P)\cap P)\cap P^{(i)}`$ is nonempty and contained in $`L(x)`$.

Because the sets $`\{L(x):x\in A_i\}`$ are pairwise disjoint, each fixed choice in (M2)–(M4) marks at most one vertex of $`A_i`$. There are $`5^w \cdot 32^{k-1}`$ tuples $`\tau`$, so at most

```math
1+w+5^w\cdot 32^{k-1}(w+k-1)
```

vertices of $`A_i`$ are marked under (M1)–(M4).

**Theorem 1 (Leaf Star Equation (1)).** *Let $`A_i`$ be a leaf of a star $`(P;A_1,\dots,A_k)`$, let $`B\in\mathcal C`$ satisfy $`A_iB\in\mathcal J`$ and $`PB\in\mathcal J`$, and let $`x\in A_i`$ be unmarked under (M1)–(M4) and $`y\in B`$. In any proper $`5`$-coloring $`c`$ of $`G-xy`$ with $`c(x)=c(y)=0`$:
1. If $`L(x)=\emptyset`$, then $`|S_{A_i}|\ge 3`$.
2. If $`|S_{A_i}|=2`$, then $`|S_P|\ge 3`$ and $`|S_B|\le 2`$ (hence $`|S_B|=2`$ whenever $`|B|\ge 2`$).*

*Proof.* Statement (1) was noted above from (M1)–(M2), and when $`S_{A_i}=\{0,3\}`$ (after permuting $`\{1,2,3,4\}`$) it shows that $`A_i\setminus\{x\}\subseteq c^{-1}(3)`$ is nonempty and every vertex of $`P^{(i)}\cap c^{-1}(3)`$ lies in $`L(x)`$.

For (2), suppose for contradiction that $`|S_P|\le 2`$. Since $`PB\in\mathcal J`$ and $`0\in S_B`$, $`0\notin S_P`$. Every vertex of the nonempty set $`A_i\setminus\{x\}`$ has color $`3`$ and has an $`F`$-neighbor in $`P`$, which therefore cannot have color $`3`$. Permute $`\{1,2,4\}`$ so that this color is $`4`$; then $`S_P=\{3,4\}`$.

Apply Lemma 1 to $`c`$ with $`R=W\cup P\cup\{x,y\}`$, $`g=4`$, and $`T=\{0,1,2\}`$ to obtain a proper $`5`$-coloring $`c'`$ of $`G-xy`$. Because $`S_{A_i}=\{0,3\}`$ avoids $`4`$, $`c'`$ agrees with $`c`$ on $`W\cup P\cup A_i\cup\{y\}`$, and every vertex $`v\in (c')^{-1}(4)\setminus(W\cup P\cup\{x,y\})`$ sees all of $`\{0,1,2\}`$ under $`c'`$.

Define the tuple $`\tau=(\phi,(U_j)_{j\neq i})`$ from $`c'`$ by setting $`\phi=c'|_W`$ and $`U_j=\bigcup_{D\in N_{\mathcal J}(A_j)} c'(D)`$. We check the colors of $`H_\tau^{(i)}`$ under $`c'`$:

* Every vertex of $`P`$ has color $`3`$ or $`4`$ under $`c'`$.
* Every vertex $`v\in Z_j''(\tau)`$ sees all of $`\{0,1,2\}`$ under $`c'`$ (via $`W`$ and joins of $`A_j`$), so $`c'(v)\in\{3,4\}`$.
* Every vertex $`v\in Z_j^{\mathrm{f}}(\tau)`$ sees all of $`\{0,1,2,3\}`$ under $`c'`$ (and $`v\notin\{x,y\}`$ since $`v\in A_j`$ with $`j\neq i`$ and $`A_j\neq B`$ because $`PB\in\mathcal J`$ while $`A_j`$ is an $`F`$-partner of $`P`$), so $`c'(v)=4`$.
* Conversely, take any $`v\in A_j\cap (c')^{-1}(4)`$ ($`j\neq i`$). Again $`v\notin R`$, so Lemma 1(2) gives $`\{0,1,2\}\subseteq c'(N_G(v))`$. Since $`A_j`$ is independent and its only $`F`$-partner is $`P`$ (whose colors $`\{3,4\}`$ avoid $`\{0,1,2\}`$), we get $`\{0,1,2\}\subseteq \phi(N_W(v))\cup U_j`$, so $`v\in Z_j^{(4)}(\tau)`$. Because $`c'(v)=4`$, we also have $`4\notin \phi(N_W(v))\cup U_j`$. Hence either $`3\in \phi(N_W(v))\cup U_j`$ (so $`v\in Z_j^{\mathrm{f}}(\tau)`$) or $`3,4\notin \phi(N_W(v))\cup U_j`$ (so $`v\in Z_j''(\tau)`$).

Since $`H_\tau^{(i)}`$ is bipartite with sides $`(P,Z''(\tau))`$ and every vertex of $`H_\tau^{(i)}`$ has color $`3`$ or $`4`$ under $`c'`$, each connected component $`C`$ of $`H_\tau^{(i)}`$ is monochromatic on $`C\cap P`$ and takes the opposite color on $`C\cap Z''(\tau)`$. Let $`\mathcal M`$ be the union of all connected components $`C`$ of $`H_\tau^{(i)}`$ that meet $`L(x)`$ and have $`C\cap P\subseteq (c')^{-1}(3)`$. Every color-$`3`$ neighbor of $`x`$ in $`P`$ lies in $`L(x)`$, hence in $`\mathcal M\cap P`$.

Now swap colors $`3`$ and $`4`$ on $`\mathcal M`$, and then recolor $`x`$ from $`0`$ to $`3`$. We verify that no conflict is created:

* *Vertices of $`\mathcal M\cap P`$ changing $`3\to 4`$:* They form an independent set. No class joined to $`P`$ contains $`4`$ since $`4\in S_P`$. No vertex of $`A_i`$ has color $`4`$. If some $`u\in W`$ of color $`4`$ had a neighbor in $`\mathcal M\cap P`$, then every component $`C'`$ of $`H_\tau^{(i)}`$ meeting $`N_G(u)\cap P`$ would have $`C'\cap P\subseteq (c')^{-1}(3)`$, so $`(C'\cap P)\cap P^{(i)}\subseteq L(x)`$; hence $`(\mathcal K_\tau^{(i)}(N_G(u)\cap P)\cap P)\cap P^{(i)}`$ would be nonempty (it contains a vertex of $`\mathcal M\cap L(x)`$) and contained in $`L(x)`$, contradicting (M3). Similarly, if some $`v\in A_j\cap (c')^{-1}(4)`$ ($`j\neq i`$) had a neighbor in $`\mathcal M\cap P`$: if $`v\in Z_j''(\tau)`$, then $`v\in \mathcal M\cap Z''(\tau)`$ is also swapped; if $`v\in Z_j^{\mathrm{f}}(\tau)`$, then every component $`C'`$ meeting $`N_F(Z_j^{\mathrm{f}}(\tau))\cap P`$ has $`C'\cap P\subseteq (c')^{-1}(3)`$ (since every vertex of $`Z_j^{\mathrm{f}}(\tau)`$ has color $`4`$), giving $`\emptyset\neq (\mathcal K_\tau^{(i)}(N_F(Z_j^{\mathrm{f}}(\tau))\cap P)\cap P)\cap P^{(i)}\subseteq L(x)`$, contradicting (M4).
* *Vertices of $`\mathcal M\cap Z''(\tau)`$ changing $`4\to 3`$:* Before the swap, all vertices of $`\mathcal M\cap Z''(\tau)`$ had color $`4`$, so $`\mathcal M\cap Z''(\tau)`$ is an independent set in $`G`$ (even if leaves are joined in $`\mathcal J`$). For any $`v\in \mathcal M\cap Z_j''(\tau)`$, by definition $`3\notin \phi(N_W(v))\cup U_j`$, so $`v`$ has no color-$`3`$ neighbor in $`W`$ or in any class joined to $`A_j`$. Its only $`F`$-partner is $`P`$, and every neighbor of $`v`$ in $`P`$ lies in $`\mathcal M\cap P`$, which just changed to $`4`$.
* *Vertex $`x`$ changing $`0\to 3`$:* Every color-$`3`$ neighbor of $`x`$ in $`P`$ lay in $`\mathcal M\cap P`$ and changed to $`4`$. No vertex of $`\mathcal M\cap Z_j''(\tau)`$ can be adjacent to $`x\in A_i`$, because $`A_iA_j\in\mathcal J`$ and $`3\in S_{A_i}`$ would force $`3\in U_j`$ and hence $`Z_j''(\tau)=\emptyset`$.

Thus we obtain a proper $`5`$-coloring of $`G`$, a contradiction. Therefore $`|S_P|\ge 3`$, and since $`S_P\cap S_B=\emptyset`$, $`|S_B|\le 2`$. $`\square`$

For a star center $`P`$ with leaves $`A_1,\dots,A_k`$, mark $`x\in P`$ if:
* **(C1)** $`|P|=1`$;
* **(C2)** some $`u\in W`$ satisfies $`N_G(u)\cap P=\{x\}`$;
* **(C3)** some leaf $`A_i`$ satisfies $`A_i\subseteq L(x)`$;
* **(C4)** some $`u\in W`$ and some leaf $`A_i`$ satisfy $`\emptyset\neq N_G(u)\cap A_i\subseteq L(x)`$.

At most $`1+w+k(w+1)`$ vertices of $`P`$ are marked.

**Theorem 2 (Center Star Equation (1)).** *Let $`P`$ be the center of a star $`(P;A_1,\dots,A_k)`$, let $`B\in\mathcal C`$ satisfy $`PB\in\mathcal J`$, and let $`x\in P`$ be unmarked under (C1)–(C4) and $`y\in B`$. In any proper $`5`$-coloring $`c`$ of $`G-xy`$ with $`c(x)=c(y)=0`$:
1. If $`L(x)=\emptyset`$, then $`|S_P|\ge 3`$.
2. If $`|S_P|=2`$, then there exists a leaf $`A_i`$ with $`L(x)\cap A_i\neq\emptyset`$ such that either $`A_iB\notin\mathcal J`$, or both $`A_iB\in\mathcal J`$ and $`|S_{A_i}|\ge 3`$ (hence $`|S_B|\le 2`$). In particular, if $`A_iB\in\mathcal J`$ for every leaf $`A_i`$ meeting $`L(x)`$, then $`|S_P|=2\implies |S_B|\le 2`$ and $`|S_{A_i}|\ge 3`$ for some such $`A_i`$.*

*Proof.* By (C1)–(C2), if $`S_P=\{0,d\}`$ ($`d\neq 0`$), then $`x`$ has a color-$`d`$ neighbor in some leaf $`A_i`$, and every vertex of $`A_i\cap c^{-1}(d)`$ lies in $`L(x)\cap A_i`$ (proving (1)).

Let $`\mathcal I`$ be the set of indices $`i\in\{1,\dots,k\}`$ such that $`A_i\cap c^{-1}(d)\neq\emptyset`$; we have $`\mathcal I\neq\emptyset`$. Suppose for contradiction that every $`i\in\mathcal I`$ satisfies $`A_iB\in\mathcal J`$ and $`|S_{A_i}|\le 2`$. For each $`i\in\mathcal I`$, by (C3) the set $`A_i\setminus L(x)`$ is nonempty, and none of its vertices can have color $`d`$; hence $`S_{A_i}=\{d,g_i\}`$ for a unique color $`g_i\notin\{0,d\}`$ (since $`A_iB\in\mathcal J`$ and $`0\in S_B`$). Simultaneously recolor $`A_i\cap c^{-1}(d)`$ from $`d`$ to $`g_i`$ for all $`i\in\mathcal I`$, and recolor $`x`$ from $`0`$ to $`d`$.

Check that no conflict arises: each $`A_i`$ is independent; if $`i,j\in\mathcal I`$ have $`A_iA_j\in\mathcal J`$, then $`g_i\neq g_j`$ because $`g_i\in S_{A_i}`$ and $`g_j\in S_{A_j}`$ already in $`c`$; any other class joined to $`A_i`$ avoids $`g_i`$; every vertex of $`A_i\cap c^{-1}(d)\subseteq L(x)`$ has only $`x`$ as its $`F`$-neighbor in $`P`$, and $`x`$ receives color $`d\neq g_i`$; and any $`u\in W`$ of color $`g_i`$ adjacent to $`A_i\cap c^{-1}(d)`$ would have $`\emptyset\neq N_G(u)\cap A_i\subseteq A_i\cap c^{-1}(d)\subseteq L(x)\cap A_i`$, contradicting (C4). Finally $`x`$ has no remaining color-$`d`$ neighbor anywhere in $`G`$. This yields a proper $`5`$-coloring of $`G`$, a contradiction. $`\square`$

## Block-attachment edge charge for disjoint stars

Fix a star $`g=(P;A_1,\dots,A_k)`$ and a class $`B\in\mathcal C`$ with $`PB\in\mathcal J`$. Put $`J_B=\{i\in\{1,\dots,k\} : A_iB\in\mathcal J\}`$ and $`n_g=|P|+\sum_{j=1}^k |A_j|`$. Let $`X_{g,B}`$ be the set of vertices $`x\in \bigcup_{i\in J_B} A_i`$ that are unmarked under (M1)–(M4) and admit some $`y\in B`$ and some proper $`5`$-coloring $`c`$ of $`G-xy`$ ($`c(x)=c(y)=0`$) with $`|S_B|\ge 3`$.

For each tuple $`\tau=(\phi,(U_j)_{j=1}^k)`$ with $`\phi:W\to\{0,1,2,3,4\}`$ and $`U_j\subseteq\{0,1,2,3,4\}`$, define $`Z_j^{(4)}(\tau)`$, $`Z_j^{\mathrm{f}}(\tau)`$, and $`Z_j''(\tau)`$ as above, and let $`H_\tau`$ be the bipartite subgraph of $`F`$ induced between $`P`$ and

```math
Y(\tau)=\bigcup_{\substack{j\in J_B\\ 3,4\notin U_j}} A_j \;\cup\; \bigcup_{\substack{j\notin J_B\\ 3,4\notin U_j}} Z_j''(\tau).
```

Note that $`H_\tau`$ is invariant under swapping the labels of colors $`3`$ and $`4`$ in $`\tau`$: writing $`\tau^{\mathrm{swap}}`$ for the tuple obtained by applying the transposition $`(3\;4)`$ to $`\phi`$ and each $`U_j`$, we have $`H_{\tau^{\mathrm{swap}}}=H_\tau`$.

Given a witnessing $`x\in X_{g,B}`$ and coloring $`c`$ of $`G-xy`$, permute $`\{1,2,3,4\}`$ so that $`\{0,1,2\}\subseteq S_B`$. Put $`R=W\cup\{y\}\cup P\cup\bigcup_{j\in J_B} A_j`$ (note $`x\in\bigcup_{j\in J_B} A_j\subseteq R`$, so $`W\cup\{x,y\}\subseteq R`$). Apply Lemma 1 with $`R`$, $`g=4`$, $`T=\{0,1,2\}`$ to obtain $`c_1`$, and apply Lemma 1 again to $`c_1`$ with the same $`R`$, $`g=3`$, $`T=\{0,1,2\}`$ to obtain a **double-cleared** coloring $`c'`$. Since the second step moves vertices only from $`3`$ into $`\{0,1,2\}`$ (leaving colors $`0,1,2,4`$ untouched), every vertex $`v\in (c')^{-1}(\{3,4\})\setminus R`$ satisfies $`\{0,1,2\}\subseteq c'(N_G(v))`$. Moreover, swapping the labels $`3`$ and $`4`$ in $`c'`$ yields a proper $`5`$-coloring of $`G-xy`$ that is again double-cleared (taking it as the starting coloring, both clearing steps are vacuous). Call $`\tau=(c'|_W, (\bigcup_{D\in N_{\mathcal J}(A_j)} c'(D))_{j=1}^k)`$ the tuple induced by $`c'`$.

For a fixed tuple $`\tau`$, a component $`D`$ of $`H_\tau`$, and a maximal $`2`$-connected subgraph $`K`$ of $`D`$ on at least three vertices, denote by $`D_v(K)`$ the connected component of $`v\in V(K)`$ in $`D-E(K)`$ (equivalently, the union of $`\{v\}`$ and the components of $`D-V(K)`$ attached to $`K`$ at $`v`$). Let $`X_{g,B}(\tau,K)`$ be the set of $`x\in X_{g,B}\cap V(K)`$ admitting a double-cleared witnessing coloring $`c'`$ that induces $`\tau`$ and satisfies $`(D-D_x(K))\cap P\subseteq (c')^{-1}(4)`$ and $`(D-D_x(K))\cap Y(\tau)\subseteq (c')^{-1}(3)`$. Similarly, for a component $`D`$ of $`H_\tau`$ of order at least three, let $`X_{g,B}^{\mathrm{leaf}}(\tau,D)`$ be the set of degree-$`1`$ vertices $`x\in X_{g,B}\cap V(D)`$ admitting a double-cleared witnessing coloring $`c'`$ inducing $`\tau`$ with $`(D-x)\cap P\subseteq (c')^{-1}(4)`$ and $`(D-x)\cap Y(\tau)\subseteq (c')^{-1}(3)`$.

**Theorem 3 (Star block-attachment charge).** *For each fixed star $`g=(P;A_1,\dots,A_k)`$, each $`B\in\mathcal C`$ with $`PB\in\mathcal J`$, and each tuple $`\tau=(\phi,(U_j)_{j=1}^k)`$:*

1. *For every $`x\in X_{g,B}\cap A_i`$ ($`i\in J_B`$) and every double-cleared witnessing coloring $`c'`$ of $`x`$ inducing $`\tau`$, we have $`3,4\notin U_i`$, so $`A_i\subseteq Y(\tau)`$ and every edge of $`F[P,A_i]`$ incident to $`x`$ (or to any $`p\in L(x)`$) belongs to $`H_\tau`$. Moreover, for every $`2`$-connected block $`K`$ of $`H_\tau`$ containing $`x`$ (with $`|V(K)|\ge 3`$), $`x`$ lies in $`X_{g,B}(\tau,K)`$ or $`X_{g,B}(\tau^{\mathrm{swap}},K)`$; and if $`x`$ has degree $`1`$ in a component $`D`$ of $`H_\tau`$ of order at least $`3`$, then $`x`$ lies in $`X_{g,B}^{\mathrm{leaf}}(\tau,D)`$ or $`X_{g,B}^{\mathrm{leaf}}(\tau^{\mathrm{swap}},D)`$.*
2. *For every maximal $`2`$-connected subgraph $`K`$ on at least three vertices in any component $`D`$ of $`H_\tau`$, $`|X_{g,B}(\tau,K)|\le 2w+k`$.*
3. *For every component $`D`$ of $`H_\tau`$ of order at least three, $`|X_{g,B}^{\mathrm{leaf}}(\tau,D)|\le w`$.*

*Consequently, deleting across all tuples $`\tau`$ all bridges of $`H_\tau`$, all edges of each block $`K`$ incident to $`X_{g,B}(\tau,K)`$, and all edges of each component $`D`$ incident to the unique $`H_\tau`$-neighbors of vertices in $`X_{g,B}^{\mathrm{leaf}}(\tau,D)`$ removes every edge of $`F[P,A_i]`$ incident to every $`x\in X_{g,B}\cap A_i`$ (as well as every edge of $`F[P,A_i]`$ incident to the unique $`H_\tau`$-neighbor of $`x`$ whenever $`x`$ has degree $`1`$ in $`H_\tau`$ for a tuple $`\tau`$ induced by a double-cleared witness for $`x`$), and deletes at most*

```math
5^w\cdot 32^k\cdot (3w+k+1)\,n_g
```

*edges for the pair $`(g,B)`$. Summing over all disjoint stars $`g`$ (for which $`\sum_g n_g\le n`$) and all $`B\in\mathcal C`$ ($`|\mathcal C|=q'`$) deletes at most $`q'\cdot 5^w\cdot 32^{q'}\cdot(3w+q'+1)\,n`$ edges in total.*

*Proof.* Take $`x\in X_{g,B}\cap A_i`$ ($`i\in J_B`$) with witnessing coloring $`c`$ of $`G-xy`$ ($`y\in B`$, $`|S_B|\ge 3`$). Since $`x`$ is unmarked under (M1)–(M4), Theorem 1 forces $`|S_{A_i}|\ge 3`$; as $`S_{A_i}\cap S_B=\{0\}`$, we have $`|S_B|=3`$ and $`|S_{A_i}|=3`$. Permute $`\{1,2,3,4\}`$ so that $`S_B=\{0,1,2\}`$ and $`S_{A_i}=\{0,3,4\}`$, and form the double-cleared coloring $`c'`$ inducing $`\tau`$. Since $`A_i\subseteq R`$, $`c'(A_i)=\{0,3,4\}`$, so $`3,4\notin U_i`$ and $`A_i\subseteq Y(\tau)`$.

Every vertex of $`(P\cup Y(\tau))\setminus\{x\}`$ has color in $`\{3,4\}`$ under $`c'`$: vertices of $`P`$ and $`A_j`$ ($`j\in J_B`$) avoid $`S_B=\{0,1,2\}`$, and vertices of $`Z_j''(\tau)`$ ($`j\notin J_B`$) see all of $`\{0,1,2\}`$ via $`W`$ and joins. Moreover, no two distinct leaves meeting $`Y(\tau)`$ can be joined in $`\mathcal J`$: if $`A_j,A_\ell`$ both meet $`Y(\tau)`$ and $`A_jA_\ell\in\mathcal J`$, then any vertex $`v\in (A_j\cap Y(\tau))\setminus\{x\}`$ has color in $`\{3,4\}`$ (note $`|A_j|\ge 2`$ if $`x\in A_j`$ by (M1)), putting that color into $`U_\ell`$, contradicting $`3,4\notin U_\ell`$.

Because $`D-D_x(K)`$ (in a block $`K`$ with $`|V(K)|\ge 3`$) is connected, bipartite, and avoids $`x`$, $`c'`$ is constant on each of its two sides $`(D-D_x(K))\cap P`$ and $`(D-D_x(K))\cap Y(\tau)`$ with opposite colors in $`\{3,4\}`$; thus either $`c'`$ itself witnesses $`x\in X_{g,B}(\tau,K)`$, or swapping the labels $`3`$ and $`4`$ in $`c'`$ (which preserves double-clearedness and $`H_{\tau^{\mathrm{swap}}}=H_\tau`$) witnesses $`x\in X_{g,B}(\tau^{\mathrm{swap}},K)`$. The same holds for $`D-x`$ when $`x`$ has degree $`1`$ in $`D`$ ($`|V(D)|\ge 3`$). This proves (1).

For (2), fix $`\tau`$, a component $`D`$ of $`H_\tau`$, and a maximal $`2`$-connected subgraph $`K`$ of $`D`$ with $`|V(K)|\ge 3`$. The attached parts $`\{D_v(K):v\in V(K)\}`$ are pairwise disjoint, and for each $`v\in V(K)`$, $`D-D_v(K)`$ is connected and meets both $`P`$ and $`Y(\tau)`$ (as $`\delta(K)\ge 2`$). Take $`x\in X_{g,B}(\tau,K)`$ with witnessing double-cleared coloring $`c'`$, so $`(D-D_x(K))\cap P\subseteq (c')^{-1}(4)`$ and $`(D-D_x(K))\cap Y(\tau)\subseteq (c')^{-1}(3)`$.

Extend this $`2`$-coloring to all of $`D`$ by assigning color $`4`$ to $`D_x(K)\cap P`$ and color $`3`$ to $`D_x(K)\cap Y(\tau)`$ (repairing the conflict $`xy`$ since $`c'(x)`$ becomes $`3\neq 0`$), leaving $`V(G)\setminus D_x(K)`$ unchanged. Check every possible conflict:

* Within $`D`$, the coloring is proper, and $`D`$ has no edges of $`H_\tau`$ to $`H_\tau-D`$.
* For joins of $`P`$: color $`4`$ already occurs on $`(D-D_x(K))\cap P`$, so no class joined to $`P`$ contains $`4`$.
* For joins of any leaf $`A_j`$ meeting $`D_x(K)\cap Y(\tau)`$: by definition of $`Y(\tau)`$, $`3\notin U_j`$, so no class joined to $`A_j`$ contains $`3`$ under $`c'`$, and as shown above no two leaves meeting $`Y(\tau)`$ are joined to each other.
* For $`F`$-edges from $`D_x(K)\cap Y(\tau)`$: leaves only have $`F`$-edges to $`P`$, which are inside $`D`$.
* For $`F`$-edges from $`D_x(K)\cap P`$ (receiving color $`4`$) to a color-$`4`$ vertex $`v\in A_j\setminus Y(\tau)`$: if $`j\in J_B`$, then $`A_j\not\subseteq Y(\tau)`$ and $`4\notin U_j`$ (since $`c'(v)=4`$) imply $`3\in U_j`$; since $`x\notin A_j`$ by (1), every vertex $`v'\in A_j`$ sees $`\{0,1,2,3\}`$ under $`c'`$, hence has $`c'(v')=4`$ (so $`4\notin\phi(N_W(v'))`$) and lies in $`Z_j^{\mathrm{f}}(\tau)`$. If $`j\notin J_B`$, then $`v\notin R`$, so double-clearedness gives $`v\in Z_j^{(4)}(\tau)`$, and $`v\notin Z_j''(\tau)`$ with $`4\notin \phi(N_W(v))\cup U_j`$ implies $`3\in \phi(N_W(v))\cup U_j`$, so again $`v\in Z_j^{\mathrm{f}}(\tau)`$. Because every vertex of $`Z_j^{\mathrm{f}}(\tau)`$ sees $`\{0,1,2,3\}`$ (and avoids $`\{x,y\}`$), it has color $`4`$ under $`c'`$, so $`Z_j^{\mathrm{f}}(\tau)`$ has no neighbor in $`(D-D_x(K))\cap P`$. Thus $`\emptyset\neq N_F(Z_j^{\mathrm{f}}(\tau))\cap (D\cap P)\subseteq D_x(K)\cap P`$.
* For edges to $`W`$: either some $`u\in W`$ of color $`4`$ has $`\emptyset\neq N_G(u)\cap (D\cap P)\subseteq D_x(K)\cap P`$, or some $`u\in W`$ of color $`3`$ has $`\emptyset\neq N_G(u)\cap (D\cap Y(\tau))\subseteq D_x(K)\cap Y(\tau)`$.

Because $`G`$ is $`6`$-critical, one of the last two conflict types must occur. By disjointness of the parts $`\{D_v(K):v\in V(K)\}`$, each $`u\in W`$ can block at most one $`v\in V(K)`$ on each side (at most $`2w`$ total) and each $`j\in\{1,\dots,k\}`$ via $`Z_j^{\mathrm{f}}(\tau)`$ can block at most one $`v\in V(K)`$ (at most $`k`$ total). Hence $`|X_{g,B}(\tau,K)|\le 2w+k`$, proving (2).

For (3), let $`x\in X_{g,B}^{\mathrm{leaf}}(\tau,D)`$ in a component $`D`$ of $`H_\tau`$ of order at least $`3`$. Repeat the extension argument with $`D_x=\{x\}\subseteq Y(\tau)`$: since $`D-x`$ is connected and contains both sides, $`x`$ changes from $`0`$ to $`3`$, and $`D_x\cap P=\emptyset`$. Thus no $`F`$-conflict with $`Z_j^{\mathrm{f}}(\tau)`$ and no $`W_4`$-conflict can occur; only some $`u\in W`$ of color $`3`$ can satisfy $`N_G(u)\cap (D\cap Y(\tau))=\{x\}`$. Hence $`|X_{g,B}^{\mathrm{leaf}}(\tau,D)|\le w`$, proving (3).

Finally, as in [PAIRED.md](./PAIRED.md), summing $`|V(K)|-1`$ over all blocks $`K`$ of $`D`$ (counting each bridge as a $`2`$-vertex block) gives $`|V(D)|-1`$, and $`\sum_D |V(D)|=|V(H_\tau)|\le n_g`$. For each fixed $`\tau`$, bridges of $`H_\tau`$ cost at most $`n_g`$ edges; edges of blocks $`K`$ incident to $`X_{g,B}(\tau,K)`$ cost at most $`(2w+k)\sum_D (|V(D)|-1)\le (2w+k)n_g`$; and edges of $`H_\tau`$ incident to the unique $`H_\tau`$-neighbors of the at most $`w`$ vertices in $`X_{g,B}^{\mathrm{leaf}}(\tau,D)`$ cost at most $`w\sum_D |V(D)|\le wn_g`$. Summing over all $`5^w\cdot 32^k`$ tuples $`\tau`$ gives the stated bound per pair $`(g,B)`$, and summing over all disjoint stars $`g`$ and classes $`B\in\mathcal C`$ yields the global bound. $`\square`$

## Multi-partner structural obstructions and join-density templates

In [PAIRED.md](./PAIRED.md), Equation `(1)` and the Section 3 block-attachment charge suffice for a direct Mantel deletion count on $`2`$-vertex matching units and singletons. For disjoint stars, a single center vertex $`p\in P`$ can serve simultaneously as a private neighbor for vertices in multiple leaves $`A_1,\dots,A_k`$, creating star units of order $`k+1\ge 3`$. The following four class-level join-density templates illustrate heuristic multi-star configurations with join density strictly above $`1/4`$ (even when $`F`$ consists only of sparse matchings, so no quadratic $`F`$-edges arise), which are eliminated in any sufficiently large $`6`$-critical realization by the four short structural obstructions proved below:

1. **Two pairs plus one star (join density $`\to 2/7\approx 0.2857`$).** Two matched pairs $`(B_1,Q_1)`$, $`(B_2,Q_2)`$ of class proportion $`b=1/7`$ each, and one star $`(P;A_1,\dots,A_k)`$ ($`k\ge 2`$) with class proportions $`a=\frac{3}{7(k+1)}`$ on $`P`$ and each $`A_i`$ (with a perfect matching in each $`F[P,A_i]`$). Joins are $`B_1B_2`$, $`Q_1Q_2`$, and all $`B_rA_i, Q_rA_i`$ ($`r\in\{1,2\}, i\in[k]`$). The join density is $`2b^2+4bka=\frac{2}{49}+\frac{12k}{49(k+1)}\to \frac{2}{7}\gt\frac{1}{4}`$.
2. **$`t`$-partite stars (join density $`\to 1/3`$ for $`t=3`$, $`\to 3/8`$ for $`t=4`$).** Take $`t\in\{3,4\}`$ stars $`(P_r;A_{r,1},\dots,A_{r,k})`$ ($`k\ge 2`$) of equal class proportion $`\frac{1}{t(k+1)}`$, perfect matchings $`F[P_r,A_{r,i}]`$, no joins at centers, and complete $`t`$-partite joins among leaves ($`A_{r,i}A_{s,j}\in\mathcal J`$ for $`r\neq s`$). The join density is $`\binom{t}{2}\frac{k^2}{t^2(k+1)^2}\to\frac{t-1}{2t}\in\{\frac{1}{3},\frac{3}{8}\}`$.
3. **Triangular prism on two $`K_{1,2}`$ stars (join density $`24/95\approx 0.2526`$).** Stars $`(P;A_1,A_2)`$ and $`(Q;B_1,B_2)`$ with joins forming $`K_3\square K_2`$: triangles $`\{P,B_1,B_2\}`$ and $`\{Q,A_1,A_2\}`$ plus matching $`PQ, A_1B_1, A_2B_2`$. With $`|P|/n=2a`$, $`|A_1|/n=|A_2|/n=a=11/95`$ (using disjoint matchings from $`A_1`$ and $`A_2`$ into two halves of $`P`$) and $`|Q|/n=|B_1|/n=|B_2|/n=b=17/95`$, the join density is $`a^2+10ab+b^2=24/95\gt 1/4`$. Even under the additional constraint $`|Q|/n\ge\frac{4}{3}b`$ from Proposition 4.3 below, $`a=1/8, b=3/20`$ (with $`|P|/n=1/4, |Q|/n=1/5`$) still gives join density $`a^2+\frac{34}{3}ab+b^2=0.250625\gt 1/4`$.
4. **Monochromatic-center template on $`K_{1,2}+K_{1,1}+S`$ (join density $`0.251895`$).** Star $`(P;A_1,A_2)`$, pair $`(Q,B)`$, and unpaired class $`S`$, with joins $`PQ, PB, PS, A_1Q, A_1S, A_2Q, A_2B, BS`$ and proportions $`(0.220, 0.193, 0.032, 0.108, 0.108, 0.339)`$ (summing to $`1`$, giving join density $`0.251895\gt 1/4`$).

Below we prove four short structural obstructions for genuine $`6`$-critical graphs and verify how they rule out any sufficiently large $`6`$-critical realization of Templates 1–4 (at fixed $`q,w`$ and positive class proportions, large $`n`$ guarantees unmarked vertices in every invoked class).

**Proposition 4.1 (Common-hub splitting).** *Let $`A_1,A_2`$ be leaves of a star center $`P`$ with $`A_1A_2\in\mathcal J`$, and put $`P_{12}=\{p\in P : N_F(p)\cap A_1\neq\emptyset \text{ and } N_F(p)\cap A_2\neq\emptyset\}`$. If $`|P_{12}|\ge 2`$ and $`B\in\mathcal C`$ is joined to $`P,A_1,A_2`$, then in every proper $`5`$-coloring of $`G-py`$ ($`p\in P, y\in B`$), we have $`|S_B|\le 2`$.*

*Proof.* If $`|S_B|\ge 3`$, then $`S_{A_1}`$ and $`S_{A_2}`$ are nonempty disjoint subsets of $`\{0,1,2,3,4\}\setminus S_B`$, forcing $`|S_B|=3`$ and $`S_{A_1}=\{c_1\}, S_{A_2}=\{c_2\}`$ to be the two remaining singletons. Any $`p'\in P_{12}\setminus\{p\}`$ sees all three colors of $`S_B`$ via $`PB\in\mathcal J`$, color $`c_1`$ via $`N_F(p')\cap A_1`$, and color $`c_2`$ via $`N_F(p')\cap A_2`$—all five colors, a contradiction. $`\square`$

In any sufficiently large $`6`$-critical realization of Template 3 (the triangular prism), pick $`p\in P`$ and $`q\in Q`$ both unmarked under (C1)–(C4) and delete $`pq`$. We cannot have $`|S_P|=2`$: since both leaves $`A_1,A_2`$ are joined to $`Q`$, Theorem 2 would give $`|S_{A_i}|\ge 3`$ for some $`i\in\{1,2\}`$ and $`|S_Q|=2`$ (as $`|Q|\ge 2`$), so $`S_{A_i}\cup S_Q`$ would exhaust all five colors, leaving no color for $`A_{3-i}`$ (which is joined to both $`A_i`$ and $`Q`$). Hence $`|S_P|\ge 3`$, so Proposition 4.1 forces $`|Q_{12}|\le 1`$ (and symmetrically $`|P_{12}|\le 1`$). Moving the at most two vertices of $`P_{12}\cup Q_{12}`$ into $`W`$ (keeping $`G`$ unchanged and $`6`$-critical, increasing $`w`$ by at most $`2`$) splits $`P\setminus P_{12}`$ and $`Q\setminus Q_{12}`$ into disjoint parts seeing at most one leaf each, reducing Template 3 directly to [PAIRED.md](./PAIRED.md).

**Proposition 4.2 (Sibling-leaf obstruction and $`K_{2,2}`$ exclusion).**
1. *Let $`A_1,A_2`$ be distinct leaves of a star center $`P`$, let $`x\in A_1`$ be unmarked under (M1)–(M2), and suppose $`L(x)\subseteq N_F(A_2)`$. Then in any proper $`5`$-coloring of $`G-xy`$ ($`y\in B, A_1B\in\mathcal J`$) with $`S_{A_1}=\{0,d\}`$, we have $`S_{A_2}\neq\{d\}`$.*
2. *Let $`A_1,A_2`$ be distinct leaves of center $`P`$ with $`x_1\in A_1`$ unmarked under (M1)–(M2) and $`L(x_1)\subseteq N_F(A_2)`$, and let $`B_1,B_2`$ be distinct leaves of center $`Q`$ with $`y_1\in B_1`$ unmarked under (M1)–(M2) and $`L(y_1)\subseteq N_F(B_2)`$. If $`A_iB_j\in\mathcal J`$ for all $`i,j\in\{1,2\}`$, then no class $`C\in\mathcal C`$ is joined to all four of $`A_1,A_2,B_1,B_2`$.*

*Proof.* For (1), as noted in Section 1 from (M1)–(M2), $`x`$ must have a color-$`d`$ neighbor $`p\in L(x)\subseteq P`$. By hypothesis $`p`$ has a neighbor in $`A_2`$, which cannot have color $`d`$, so $`S_{A_2}\neq\{d\}`$.

For (2), suppose $`C\in\mathcal C`$ is joined to $`A_1,A_2,B_1,B_2`$ and consider a proper $`5`$-coloring of $`G-x_1y_1`$ with $`c(x_1)=c(y_1)=0`$. Because $`C`$ is nonempty and joined to $`A_1`$ and $`B_1`$, $`|S_{A_1}\cup S_{B_1}|\le 4`$. Both $`|S_{A_1}|, |S_{B_1}|\ge 2`$ by (M1).
* If $`|S_{A_1}|=3`$ and $`|S_{B_1}|=2`$, say $`S_{A_1}=\{0,1,2\}`$ and $`S_{B_1}=\{0,3\}`$, then $`S_C=\{4\}`$, forcing $`S_{B_2}=\{3\}`$ (since $`B_2`$ is joined to $`A_1`$ and $`C`$), contradicting (1) at $`y_1`$.
* The case $`|S_{A_1}|=2, |S_{B_1}|=3`$ is symmetric.
* If $`S_{A_1}=\{0,1\}`$ and $`S_{B_1}=\{0,2\}`$, then $`S_C\subseteq\{3,4\}`$; pick $`3\in S_C`$. Since $`A_2`$ is joined to $`B_1`$ and $`C`$, $`S_{A_2}\subseteq\{1,4\}`$, so (1) forces $`4\in S_{A_2}`$. Symmetrically $`4\in S_{B_2}`$, contradicting $`A_2B_2\in\mathcal J`$. $`\square`$

Part (2) immediately rules out any sufficiently large $`6`$-critical realization of Template 2 ($`t=3,4`$ multipartite stars) whenever $`k\ge 2`$. Part (1) together with Theorem 1 rules out any sufficiently large $`6`$-critical realization of Template 1 (two pairs plus one star, $`k\ge 2`$) upon picking $`a_1\in A_1`$ unmarked under (M1)–(M2) and $`b_1\in B_1`$ unmarked under (M1)–(M4) and deleting $`b_1a_1`$:
* Since $`B_1A_1, Q_1A_1\in\mathcal J`$ and $`B_1`$ is a leaf of the $`1`$-leaf star $`(Q_1;B_1)`$, Theorem 1 at $`b_1\in B_1`$ shows that $`|S_{B_1}|=2`$ forces $`|S_{Q_1}|\ge 3`$ and $`|S_{A_1}|=2`$; then $`S_{Q_1}\cup S_{A_1}`$ exhausts all five colors, leaving no color for $`Q_2`$ (which is joined to both $`Q_1`$ and $`A_1`$). Thus $`|S_{B_1}|\ge 3`$.
* Since $`B_2`$ is joined to both $`B_1`$ and $`A_1`$, we cannot also have $`|S_{A_1}|\ge 3`$, so $`|S_{B_1}|=3`$ (say $`\{0,2,3\}`$) and $`|S_{A_1}|=2`$ (say $`\{0,1\}`$).
* Then $`B_2`$ (joined to $`B_1`$ and $`A_1`$) must satisfy $`S_{B_2}=\{4\}`$, and $`A_2`$ (joined to $`B_1`$ and $`B_2`$) is forced to satisfy $`S_{A_2}=\{1\}`$, contradicting Proposition 4.2(1) at $`a_1`$ (since $`L(a_1)\subseteq P=N_F(A_2)`$).

**Proposition 4.3 (Joint private-neighbor disjointness).** *Let $`A_1,A_2`$ be leaves of a star center $`P`$ with $`A_1A_2\in\mathcal J`$, and let $`x_1\in A_1, x_2\in A_2`$ be unmarked under (M1)–(M2). In any proper $`5`$-coloring of $`G-x_1x_2`$ with $`|S_{A_1}|=|S_{A_2}|=2`$, one cannot have $`L(x_1)=\{p\}=L(x_2)`$. Consequently, if $`|A_1|,|A_2|\ge w+2`$ and every unmarked pair $`(x_1,x_2)\in A_1\times A_2`$ satisfies $`|S_{A_1}|=|S_{A_2}|=2`$ in some deletion $`G-x_1x_2`$ (for instance, whenever $`A_1,A_2`$ lie in a $`K_4`$ of $`\mathcal J`$), then*

```math
|P|\ge \frac{2}{3}\big(|A_1|+|A_2|-2w-2\big).
```

*Proof.* Write $`S_{A_1}=\{0,d_1\}`$ and $`S_{A_2}=\{0,d_2\}`$; since $`A_1A_2\in\mathcal J`$, $`d_1\neq d_2`$. Unmarkedness forces $`x_1`$ to have a color-$`d_1`$ neighbor in $`L(x_1)`$ and $`x_2`$ a color-$`d_2`$ neighbor in $`L(x_2)`$, which is impossible if $`L(x_1)=L(x_2)=\{p\}`$.

For the size bound, since $`|A_1|,|A_2|\ge w+2`$, both $`A_1`$ and $`A_2`$ contain at least one vertex unmarked under (M1)–(M2). Hence every unmarked vertex $`x\in A_1\cup A_2`$ participates in at least one unmarked pair $`(x_1,x_2)`$ with $`|S_{A_1}|=|S_{A_2}|=2`$, forcing $`L(x)\neq\emptyset`$. Let $`u_1`$ be the number of unmarked vertices $`x\in A_1\cup A_2`$ with $`|L(x)|=1`$ and $`u_2`$ the number with $`|L(x)|\ge 2`$. By the first statement and disjointness within each leaf, the $`u_1`$ singleton sets $`L(x)`$ are pairwise disjoint across $`A_1\cup A_2`$, giving $`u_1\le |P|`$. Moreover, every $`p\in P`$ lies in at most one $`L(x)`$ from $`A_1`$ and at most one from $`A_2`$, so $`u_1+2u_2\le \sum_x |L(x)|\le 2|P|`$. Adding gives $`2(u_1+u_2)\le 3|P|`$, and at most $`w+1`$ vertices are marked under (M1)–(M2) in each of $`A_1,A_2`$. $`\square`$

**Proposition 4.4 (Monochromatic-partner exclusion).** *Let $`A_i`$ be a leaf of a star center $`P`$ (prepared as above), and let $`c`$ be a proper $`5`$-coloring of $`G-xy`$ where $`xy`$ is a join edge and $`x,y\notin P`$. If $`S_P=\{d\}`$ is monochromatic, then $`d\notin S_{A_i}`$.*

*Proof.* Every vertex $`v\in A_i`$ has an $`F`$-neighbor $`p\in P`$. Because $`xy`$ is a join edge, $`vp\neq xy`$, so $`vp\in E(G-xy)`$ and hence $`c(v)\neq c(p)=d`$. $`\square`$

Proposition 4.4 rules out any sufficiently large $`6`$-critical realization of Template 4 upon picking $`b\in B`$ and $`s\in S`$ both unmarked under (M1)–(M2) and deleting $`bs`$: since $`S`$ is unpaired and unmarked, $`|S_S|\ge 3`$, and since $`P`$ is joined to $`B`$ and $`S`$ (and $`|B|\ge 2`$), we must have $`|S_S|=3`$ (say $`\{0,1,2\}`$), $`S_B=\{0,3\}`$, and $`S_P=\{4\}`$. Because $`b`$ is unmarked under (M1)–(M2) and $`B`$'s only $`F`$-partner is $`Q`$, we have $`3\in S_Q`$. Now $`A_1`$ avoids $`\{0,1,2\}`$ via $`S`$, avoids $`3`$ via $`Q`$, and avoids $`4`$ by Proposition 4.4, leaving no color for $`A_1`$.

## Remaining gaps

1. **Global edge count for disjoint stars.** Turning Theorems 1–3 and Propositions 4.1–4.4 into a general Mantel/Turán proof of $`e(G)\le (1/4+o(1))n^2`$ for all disjoint-star partitions remains open.
2. **Non-star unrestricted graphs $`\mathcal U`$.** When $`\mathcal U`$ contains a path of length three (say $`A-P-Q-B`$), a vertex $`v\in Q\cap (c')^{-1}(4)`$ can see colors of $`\{0,1,2\}`$ through $`F`$-edges to its second partner $`B`$ (not only through $`W`$ and joins), so $`Z_Q^{(4)}`$ is no longer determined solely by $`c'|_W`$ and join color sets.
3. **Unconditional $`6`$-critical graphs.** Removing the exact-join partition assumption altogether (note that every $`6`$-critical graph has a partition into $`q=5`$ independent classes plus $`w=1`$ vertex, with arbitrary bipartite graphs on all $`\binom{5}{2}`$ pairs) remains the full Erdős #917(ii) problem.
