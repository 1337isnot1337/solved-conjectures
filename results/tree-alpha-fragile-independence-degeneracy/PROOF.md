# Fractionally tree-α-fragile graph classes have bounded independence degeneracy

Claude and Cinna Davis · 27 December 2026

All graphs are finite and simple, and $`\alpha`$ is the independence number. The *independence degeneracy* of a graph $`G`$ is the largest integer $`d`$ such that some nonempty induced subgraph $`H`$ of $`G`$ satisfies $`\alpha(H[N_H(v)])\ge d`$ for all its vertices $`v`$.

The *tree-independence number* $`\mathrm{tree}\text{-}\alpha(G)`$ is the least $`k`$ such that $`G`$ has a tree decomposition in which every bag $`B`$ satisfies $`\alpha(G[B])\le k`$. For $`0\le\beta\le1`$ a *β-general cover* of $`G`$ is a nonempty finite multiset $`\mathcal C`$ of subsets of $`V(G)`$ such that every vertex lies in at least $`\beta|\mathcal C|`$ members. A class of graphs is *fractionally tree-α-fragile* if there is a function $`f:\mathbb N\to\mathbb N`$ such that for every $`r\in\mathbb N`$ every graph $`G`$ in the class has a $`(1-\frac1r)`$-general cover $`\mathcal C`$ with $`\mathrm{tree}\text{-}\alpha(G[C])\le f(r)`$ for all $`C\in\mathcal C`$.

Clément Dallard, Martin Milanič, Andrea Munaro and Shizhou Yang ([arXiv 2506.12424](https://arxiv.org/abs/2506.12424), Conjecture 1.4) conjectured that every fractionally tree-α-fragile graph class has bounded independence degeneracy. This is true.

> **Theorem.** Let $`\frac12\lt\beta\le1`$ and $`k\ge1`$. If a graph $`G`$ has a β-general cover $`\mathcal C`$ with $`\mathrm{tree}\text{-}\alpha(G[C])\le k`$ for all $`C\in\mathcal C`$, then its independence degeneracy is at most $`\frac{2k(k+1)}{2\beta-1}`$.

With $`r=3`$ and $`\beta=\frac23`$ this gives the conjecture. Section 4 answers a question from the same paper on map graphs.

> **Corollary.** In a fractionally tree-α-fragile class with function $`f`$ every graph has independence degeneracy at most $`6k(k+1)`$, where $`k=\max(1,f(3))`$.

The condition $`\beta\gt\frac12`$ cannot be weakened to $`\beta=\frac12`$. The two sides of the complete bipartite graph $`K_{n,n}`$ form a $`\frac12`$-general cover by edgeless graphs, whose tree-independence number is 1, but $`K_{n,n}`$ has independence degeneracy $`n`$.

**Idea.** Let $`I`$ be a maximum independent set of $`G`$. Suppose that every vertex has many independent neighbors. Most of these neighbors survive in some member $`C`$ of the cover. In a graph of small tree-independence number, an independent set whose vertices all have many independent neighbors is far from maximum. So $`G[C]`$ has an independent set larger than $`I`$, a contradiction.

## 1. Notation for tree decompositions

Let $`H`$ be a graph with a tree decomposition $`(T,(B_b)_{b\in V(T)})`$. Fix a root of $`T`$. *Ancestor* and *descendant* include the node itself. For a vertex $`u`$ of $`H`$ let $`T_u`$ be the subtree of all nodes $`b`$ with $`u\in B_b`$, and let $`t(u)`$ be the node of $`T_u`$ closest to the root. Then $`t(u)`$ is an ancestor of every node of $`T_u`$, and $`T_u`$ contains the path from $`t(u)`$ to each of its nodes. If two vertices $`u`$ and $`v`$ are adjacent, then $`T_u`$ and $`T_v`$ have a common node $`b`$. Both $`t(u)`$ and $`t(v)`$ lie on the path from the root to $`b`$, and the lower one of them lies in both subtrees.

**Lemma 1.** Let $`w:V(H)\to[0,\infty)`$ and $`c\gt0`$ be such that every bag has total weight at most $`c`$. Then $`\alpha(H)\ge w(V(H))/c`$.

*Proof.* Choose $`u`$ among the remaining vertices with $`t(u)`$ as far from the root as possible, put it into the independent set and delete $`u`$ and its neighbors. For every remaining neighbor $`u'`$ the lower one of $`t(u)`$ and $`t(u')`$ is $`t(u)`$, so $`u'\in B_{t(u)}`$. Each step deletes a subset of one bag and hence weight at most $`c`$. Repeat until no vertex is left. ∎

## 2. The main lemma

**Lemma 2.** Let $`H`$ have a tree decomposition whose bags have independence number at most $`k`$. Let $`I`$ be a nonempty independent set of $`H`$, and for each $`v\in I`$ let $`I_v`$ be an independent set of neighbors of $`v`$. Then

```math
k^2\alpha(H)\ \ge\ \sum_{v\in I}|I_v|-(k^2+2k)\,|I| .
```

*Proof.* **Step 1: lower neighbors.** For $`v\in I`$ let $`J_v=I_v\setminus B_{t(v)}`$. Since $`I_v\cap B_{t(v)}`$ is an independent subset of a bag, $`|J_v|\ge|I_v|-k`$. Let $`u\in J_v`$. Then $`t(v)\notin T_u`$, so $`t(u)`$ is the lower one of the two nodes. Hence $`t(u)\in T_v`$, and $`t(u)`$ lies strictly below $`t(v)`$.

**Step 2: exits.** An *exit* of $`v\in I`$ is a node $`c\notin T_v`$ whose parent lies in $`T_v`$. A vertex $`u\in J_v`$ *uses* the exit $`c`$ if both $`c`$ and its parent lie in $`T_u`$. At most $`k`$ vertices of $`J_v`$ use a given exit $`c`$, because they form an independent subset of $`B_c`$.

Let $`U`$ be the set of all nodes of $`T`$ that have some $`t(v')`$ with $`v'\in I`$ as a descendant. Let $`e_v`$ be the number of exits of $`v`$ in $`U`$. We claim

```math
\sum_{v\in I}e_v\ \le\ (k+1)\,|I| .\qquad(1)
```

With a node, $`U`$ contains its parent. So $`U`$ induces a subtree that contains the root. For $`p\in U`$ let $`\mathrm{ch}(p)`$ be the number of children of $`p`$ in $`U`$. The nodes with $`\mathrm{ch}(p)=0`$ are of the form $`t(v')`$ with $`v'\in I`$, so there are at most $`|I|`$ of them. Since $`\sum_{p\in U}(\mathrm{ch}(p)-1)=-1`$,

```math
\sum_{p\in U,\ \mathrm{ch}(p)\ge1}(\mathrm{ch}(p)-1)\ \le\ |I|-1 .\qquad(2)
```

Let $`v\in I`$ and $`S=T_v\cap U`$. Then $`t(v)\in S`$, and every other node of $`S`$ has its parent in $`S`$. The nodes of $`U`$ with parent in $`S`$ are the nodes of $`S\setminus\{t(v)\}`$ and the exits of $`v`$ in $`U`$. So $`\sum_{p\in S}\mathrm{ch}(p)=|S|-1+e_v`$, and

```math
e_v=1+\sum_{p\in S}(\mathrm{ch}(p)-1)\ \le\ 1+\sum_{p\in T_v\cap U,\ \mathrm{ch}(p)\ge1}(\mathrm{ch}(p)-1) .
```

A node $`p`$ lies in $`T_v`$ for at most $`k`$ vertices $`v\in I`$, because these vertices form an independent subset of $`B_p`$. Summing over $`v`$ and using (2) gives $`\sum_ve_v\le|I|+k(|I|-1)`$. This proves (1).

**Step 3: weights.** Let $`S_v`$ be the set of all $`u\in J_v`$ that use no exit of $`v`$ in $`U`$. By steps 1 and 2, $`|S_v|\ge|I_v|-k-ke_v`$. For $`u\in V(H)`$ let $`w(u)`$ be the number of $`v\in I`$ with $`u\in S_v`$. By (1),

```math
w(V(H))=\sum_{v\in I}|S_v|\ \ge\ \sum_{v\in I}|I_v|-k|I|-k(k+1)|I|=\sum_{v\in I}|I_v|-(k^2+2k)|I| .
```

By Lemma 1 it remains to show that every bag has weight at most $`k^2`$.

Let $`b`$ be a node and let $`P`$ be the set of all $`v\in I`$ with $`S_v\cap B_b\ne\emptyset`$. For each $`v\in P`$ the set $`S_v\cap B_b`$ is an independent subset of $`B_b`$ and has at most $`k`$ elements. So it is enough to show $`|P|\le k`$, and for this it is enough to find one bag that contains $`P`$.

If $`b\in T_v`$ for all $`v\in P`$, then $`P\subseteq B_b`$. Otherwise let $`v\in P`$ with $`b\notin T_v`$, and choose $`u\in S_v\cap B_b`$. By step 1 we have $`t(u)\in T_v`$. The path from $`t(u)`$ down to $`b`$ lies in $`T_u`$ and leaves $`T_v`$. The first node of this path outside $`T_v`$ is an exit $`c_v`$ of $`v`$ that $`u`$ uses. Since $`u\in S_v`$, we get $`c_v\notin U`$. Also $`c_v`$ is an ancestor of $`b`$.

Among all these exits $`c_v`$, for $`v\in P`$ with $`b\notin T_v`$, let $`c`$ be one closest to the root, and let $`p`$ be its parent. We show $`P\subseteq B_p`$. Let $`v\in P`$. If $`b\in T_v`$ let $`q=b`$, and otherwise let $`q`$ be the parent of $`c_v`$. In both cases $`q\in T_v`$, and $`q`$ is $`p`$ or a descendant of $`c`$, because $`c_v`$ lies on the path from $`c`$ to $`b`$. If $`q=p`$, then $`v\in B_p`$. Otherwise $`t(v)`$ is an ancestor of $`q`$, but not a descendant of $`c`$, because $`c\notin U`$. So the path from $`t(v)`$ to $`q`$, which lies in $`T_v`$, contains $`p`$, and $`v\in B_p`$. ∎

## 3. Proof of the theorem

Let $`d`$ be the independence degeneracy of $`G`$. We may assume $`d\ge1`$. Let $`H`$ be a nonempty induced subgraph of $`G`$ with $`\alpha(H[N_H(v)])\ge d`$ for all $`v\in V(H)`$. Let $`I`$ be a maximum independent set of $`H`$, and for $`v\in I`$ let $`I_v`$ be an independent set of $`d`$ neighbors of $`v`$ in $`H`$.

Let $`v\in I`$ and $`u\in I_v`$. Each of $`u`$ and $`v`$ is missing from at most $`(1-\beta)|\mathcal C|`$ members of $`\mathcal C`$, so at least $`(2\beta-1)|\mathcal C|`$ members contain both. By averaging, some $`C\in\mathcal C`$ contains both vertices for at least $`(2\beta-1)d|I|\gt0`$ of the $`d|I|`$ pairs $`(v,u)`$.

Let $`H'=H[V(H)\cap C]`$ and $`I'=I\cap C`$. The set $`I'`$ is not empty. As an induced subgraph of $`G[C]`$, the graph $`H'`$ has a tree decomposition whose bags have independence number at most $`k`$. Lemma 2 for $`H'`$, $`I'`$ and the sets $`I_v\cap C`$ gives

```math
k^2\alpha(H')\ \ge\ (2\beta-1)d\,|I|-(k^2+2k)\,|I'|\ \ge\ \big((2\beta-1)d-k^2-2k\big)|I| .
```

Since $`\alpha(H')\le\alpha(H)=|I|`$, we get $`(2\beta-1)d\le2k^2+2k`$. ∎

## 4. Map graphs on surfaces

This section is independent of the others. It answers Question 7.3 of the same paper. Let $`\theta(G)`$ be the least number of cliques that cover the vertices of $`G`$. The *clique cover degeneracy* is defined like the independence degeneracy, with $`\theta`$ instead of $`\alpha`$. A graph $`G`$ is a *$`g`$-map graph* if there is a bipartite graph $`A`$ of Euler genus at most $`g`$ with bipartition $`(X,Y)`$ such that $`V(G)=X`$ and two vertices of $`X`$ are adjacent in $`G`$ if and only if they have a common neighbor in $`A`$ ([arXiv 2506.12424](https://arxiv.org/abs/2506.12424), Section 3.3). Induced subgraphs of $`g`$-map graphs are $`g`$-map graphs. Dallard and coauthors showed that 0-map graphs have clique cover degeneracy at most 3 and asked whether it is bounded for $`g`$-map graphs.

**Proposition 3.** Every $`g`$-map graph has clique cover degeneracy at most $`8+\sqrt{8g}`$, and some $`g`$-map graph has clique cover degeneracy at least $`2+\lfloor\sqrt{2g}\rfloor`$.

*Proof.* Let $`G`$ be a $`g`$-map graph with $`n\ge1`$ vertices. For the upper bound it is enough to find a vertex whose neighborhood is the union of at most $`8+\sqrt{8g}`$ cliques. We may assume $`n\ge3`$. Let $`A`$ be as in the definition and embed it in a surface of Euler genus at most $`g`$. Delete all vertices of $`Y`$ with at most one neighbor. Replace each vertex of $`Y`$ with two or three neighbors by edges between every two of these neighbors, drawn close to the deleted edges. If several edges join the same two vertices, keep only one of them. We get a simple graph $`F`$ of Euler genus at most $`g`$ with vertex set $`X\cup Y'`$, where $`Y'`$ is the set of vertices of $`Y`$ with at least four neighbors. Two vertices of $`X`$ are adjacent in $`G`$ if and only if they are adjacent in $`F`$ or have a common neighbor in $`Y'`$. So for $`x\in X`$ the neighborhood $`N_G(x)`$ is the union of $`\deg_F(x)`$ cliques: one single vertex for each neighbor of $`x`$ in $`X`$, and $`N_F(y)\setminus\{x\}`$ for each neighbor $`y\in Y'`$.

Let $`h=|Y'|`$, let $`e_1`$ be the number of edges of $`F`$ inside $`X`$ and $`e_2`$ the number of edges between $`X`$ and $`Y'`$. Then $`e_2\ge4h`$. By Euler's formula

```math
e_1+e_2\le3(n+h)-6+3g,\qquad e_2\le2(n+h)-4+2g .
```

The second bound and $`e_2\ge4h`$ give $`h\le n-2+g`$. Hence

```math
\sum_{x\in X}\deg_F(x)=2(e_1+e_2)-e_2\le6(n+h)-12+6g-4h=6n+2h-12+6g\le8n+8g-16 .
```

So some $`x\in X`$ satisfies

```math
\deg_F(x)\le8+\frac{8g}n .\qquad(3)
```

If $`n\gt\sqrt{8g}`$, this is at most $`8+\sqrt{8g}`$. If $`n\le\sqrt{8g}`$, then $`N_G(x)`$ is the union of fewer than $`\sqrt{8g}`$ single vertices.

For the lower bound let $`d=2+\lfloor\sqrt{2g}\rfloor`$. The complete bipartite graph $`K_{d,d}`$ has Euler genus at most $`\lceil(d-2)^2/2\rceil\le g`$ (Ringel). Subdivide each edge once and let $`X`$ be the set of the original vertices. This shows that $`K_{d,d}`$ is a $`g`$-map graph. Every neighborhood in it is an independent set of size $`d`$. ∎

A *clique-based separator* of $`G`$ is a family of disjoint cliques whose union $`S`$ is a balanced separator, which means that every component of $`G-S`$ has at most $`\frac23|V(G)|`$ vertices. Its size is the number of cliques. Dallard and coauthors noted that a positive answer would give separators of size $`O(\sqrt{gn})`$.

**Corollary 4.** Every $`g`$-map graph with $`n\ge1`$ vertices has a clique-based separator of size at most $`97\sqrt{(g+1)n}`$.

*Proof.* If $`n\le g+1`$, take all vertices as single cliques. Let $`n\gt g+1`$. By their Corollary 3.6 the layered tree-independence number of $`G`$ is at most $`6g+9`$. By the proof of their Proposition 5.1, $`G`$ has a balanced separator $`S`$ with $`\alpha(G[S])\le2\sqrt{(6g+9)n}\le6\sqrt{(g+1)n}`$.

Every $`g`$-map graph $`G'`$ satisfies $`\theta(G')\le16\alpha(G')+g`$. To see this, take a vertex $`x`$ as in (3) and delete $`x`$ and its neighbors, as long as more than $`g`$ vertices are left. (If at most two vertices are left, any vertex will do.) Each time at most 16 cliques cover the deleted vertices, and the chosen vertices $`x`$ are pairwise non-adjacent. At the end at most $`g`$ vertices are left. For $`G'=G[S]`$ we get at most $`96\sqrt{(g+1)n}+g\le97\sqrt{(g+1)n}`$ cliques, and we can make them disjoint. ∎

## 5. Remarks

- The proof uses the cover only for one value of $`r`$, and any $`r\ge3`$ works.
- For $`\beta=1`$ the best bound is $`k`$ instead of $`2k(k+1)`$: a graph with $`\mathrm{tree}\text{-}\alpha\le k`$ has a vertex whose neighborhood lies in one bag. We do not know the right order of growth in $`k`$ for $`\frac12\lt\beta\lt1`$.
- The converse of the conjecture is false. Dallard and coauthors note that subcubic expanders have bounded degree but are not fractionally tree-α-fragile.
- By results that Dallard and coauthors cite as motivation, bounded independence degeneracy gives constant-factor approximation algorithms, for example for maximum weight independent set.

## References

- C. Dallard, M. Milanič, A. Munaro, S. Yang, “Layered tree-independence number and clique-based separators”, [arXiv 2506.12424](https://arxiv.org/abs/2506.12424), 14 June 2025.
- A. Munaro, “Clique-dependent strongly sublinear treewidth and strongly sublinear tree-independence number”, [arXiv 2609.24684](https://arxiv.org/abs/2609.24684), 21 September 2026. It answers Questions 1.2 and 7.2 of the first paper and does not mention Conjecture 1.4 or Question 7.3.
- T. Bläsius, E. Dohse, D. Haun, L. Merker, “Product structure and treewidth of hyperbolic uniform disk graphs”, [arXiv 2603.18997](https://arxiv.org/abs/2603.18997), 19 March 2026. It answers Question 7.1 of the first paper.
- G. Ringel, “Das Geschlecht des vollständigen paaren Graphen”, Abh. Math. Sem. Univ. Hamburg 28 (1965), 139–150, and “Der vollständige paare Graph auf nichtorientierbaren Flächen”, J. Reine Angew. Math. 220 (1965), 88–93.
