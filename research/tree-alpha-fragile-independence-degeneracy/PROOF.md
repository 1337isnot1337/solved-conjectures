# Fractionally tree-α-fragile graph classes have bounded independence degeneracy

27 December 2026

All graphs are finite and simple, and $`\alpha`$ is the independence number. The *independence degeneracy* of a graph $`G`$ is the largest integer $`d`$ such that some nonempty induced subgraph $`H`$ of $`G`$ satisfies $`\alpha(H[N_H(v)])\ge d`$ for all its vertices $`v`$.

The *tree-independence number* $`\mathrm{tree}\text{-}\alpha(G)`$ is the least $`k`$ such that $`G`$ has a tree decomposition in which every bag $`B`$ satisfies $`\alpha(G[B])\le k`$. For $`0\le\beta\le1`$ a *β-general cover* of $`G`$ is a nonempty finite multiset $`\mathcal C`$ of subsets of $`V(G)`$ such that every vertex lies in at least $`\beta|\mathcal C|`$ members. A class of graphs is *fractionally tree-α-fragile* if there is a function $`f:\mathbb N\to\mathbb N`$ such that for every $`r\in\mathbb N`$ every graph $`G`$ in the class has a $`(1-\frac1r)`$-general cover $`\mathcal C`$ with $`\mathrm{tree}\text{-}\alpha(G[C])\le f(r)`$ for all $`C\in\mathcal C`$.

Clément Dallard, Martin Milanič, Andrea Munaro and Shizhou Yang ([arXiv 2506.12424](https://arxiv.org/abs/2506.12424), Conjecture 1.4) conjectured that every fractionally tree-α-fragile graph class has bounded independence degeneracy. This is true.

> **Theorem.** Let $`\frac12\lt\beta\le1`$ and $`k\ge1`$. If a graph $`G`$ has a β-general cover $`\mathcal C`$ with $`\mathrm{tree}\text{-}\alpha(G[C])\le k`$ for all $`C\in\mathcal C`$, then its independence degeneracy is at most
>
> ```math
> \frac{2k(k+1)}{2\beta-1}.
> ```

With $`r=3`$ and $`\beta=\frac23`$ this gives the conjecture.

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

## 4. Remarks

- The proof uses the cover only for one value of $`r`$, and any $`r\ge3`$ works.
- For $`\beta=1`$ the best bound is $`k`$ instead of $`2k(k+1)`$: a graph with $`\mathrm{tree}\text{-}\alpha\le k`$ has a vertex whose neighborhood lies in one bag. We do not know the right order of growth in $`k`$ for $`\frac12\lt\beta\lt1`$.
- The converse of the conjecture is false. Dallard and coauthors note that subcubic expanders have bounded degree but are not fractionally tree-α-fragile.
- By results that Dallard and coauthors cite as motivation, bounded independence degeneracy gives constant-factor approximation algorithms, for example for maximum weight independent set.

## References

- C. Dallard, M. Milanič, A. Munaro, S. Yang, “Layered tree-independence number and clique-based separators”, [arXiv 2506.12424](https://arxiv.org/abs/2506.12424), 14 June 2025.
- A. Munaro, “Clique-dependent strongly sublinear treewidth and strongly sublinear tree-independence number”, [arXiv 2609.24684](https://arxiv.org/abs/2609.24684), 21 September 2026. It answers other questions of the first paper and does not mention this conjecture.
