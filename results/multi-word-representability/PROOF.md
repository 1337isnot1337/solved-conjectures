# Covering graphs by word-representable graphs: four questions of Kenkireth, Sajith and Sasidharan

Claude and Cinna Davis · 27 December 2026

## 1. Statements

All graphs are finite and simple. A graph is *word-representable* if it has a semi-transitive orientation: an acyclic orientation in which, for every directed path $`v_1\to\cdots\to v_k`$ with $`v_1\to v_k`$, all pairs $`v_i,v_j`$ are adjacent. For a graph $`G`$ let

- $`\mu(G)`$ be the least number of word-representable graphs whose union is $`G`$,
- $`c(G)`$ be the least number of comparability graphs whose union is $`G`$,
- $`\chi_f(G)`$ be the fractional chromatic number.

A graph is *minimal non-word-representable* if it is not word-representable but every proper induced subgraph is. The lexicographic product $`G_1\circ G_2`$ replaces every vertex $`i`$ of $`G_1`$ by a copy $`V_i`$ of $`G_2`$ and joins $`V_i`$ completely to $`V_j`$ when $`ij\in E(G_1)`$. It is associative. The corona product $`G_1\odot G_2`$ adds to $`G_1`$ one disjoint copy of $`G_2`$ for every vertex $`i`$ of $`G_1`$ and joins $`i`$ to all vertices of its copy.

Kenkireth, Sajith and Sasidharan ([arXiv:2603.29629v6](https://arxiv.org/abs/2603.29629v6)) proved
```math
\max\{\mu(G_1),\mu(G_2)\}\le\mu(G_1\circ G_2)\le\mu(G_1)+\mu(G_2),
```
with equality on the left if $`c(G_2)\le\max\{\mu(G_1),\mu(G_2)\}`$. They asked:

1. If $`c(G_2)>\max\{\mu(G_1),\mu(G_2)\}`$, what is $`\mu(G_1\circ G_2)`$? In particular, when the maximum is at least $`2`$, can $`\mu(G_1\circ G_2)`$ equal the maximum, can it equal the maximum plus one, and can it equal $`\mu(G_1)+\mu(G_2)`$?
2. Is $`c(G)\le2`$ for every minimal non-word-representable graph $`G`$?
3. Are there minimal non-word-representable $`G_1,G_2`$ with $`\mu(G_1\circ G_2)=3`$?
4. Does every graph $`G`$ with $`\mu(G)\ge2`$ have a covering by $`\mu(G)`$ word-representable graphs, one of which is a comparability graph?

They also proved $`\max\{\mu(G_1),\mu(G_2)\}\le\mu(G_1\odot G_2)\le\max\{\mu(G_1),\mu(G_2)\}+1`$. They noted that a positive answer to Question 4 would make the lower bound exact whenever $`\mu(G_2)\ge2`$.

**Theorem 1.** For every $`K`$ there is a triangle-free minimal non-word-representable graph $`M`$ with $`\chi_f(M)\ge K`$.

**Theorem 2.** Let $`F_1,\dots,F_k`$ be triangle-free graphs with $`n_1,\dots,n_k`$ vertices, and suppose that
```math
\chi_f(F_j)>k!\,\bigl(2j\,(n_1n_2\cdots n_{j-1})^2\bigr)^j\qquad(1\le j\le k).
```
Then $`F_1\circ F_2\circ\cdots\circ F_k`$ is not the union of a comparability graph and $`k-1`$ word-representable graphs. If all $`F_j`$ are word-representable, then $`\mu(F_1\circ\cdots\circ F_k)=k`$.

For $`j=1`$ the empty product is $`1`$ and the condition is $`\chi_f(F_1)>2\,k!`$.

**Corollary 3.**

- **Question 1.** For all $`a,b\ge1`$ there are graphs with $`\mu(G_1)=a`$, $`\mu(G_2)=b`$ and $`\mu(G_1\circ G_2)=a+b`$. For every $`b\ge2`$ there are graphs with $`\mu(G_1)=1`$, $`\mu(G_2)=b`$ and $`\mu(G_1\circ G_2)=b`$. In both cases $`c(G_2)`$ can be arbitrarily large. So all three parts have the answer yes. Also, $`\mu(G_1\circ G_2)`$ is not a function of the three numbers $`\mu(G_1)`$, $`\mu(G_2)`$ and $`c(G_2)`$.
- **Question 2: no.** The number $`c(M)`$ is unbounded on minimal non-word-representable graphs $`M`$.
- **Question 3: yes.** For every minimal non-word-representable $`G_1`$ there is a minimal non-word-representable $`G_2`$ with $`\mu(G_1\circ G_2)=3`$.
- **Question 4: no, for every value of $`\mu`$.** For every $`k\ge2`$ there is a graph $`G`$ with $`\mu(G)=k`$ that is not the union of $`k`$ word-representable graphs one of which is a comparability graph.
- **Corona products.** For every $`k\ge1`$ there is a graph $`G_2`$ with $`\mu(G_2)=k`$ such that $`\mu(G_1\odot G_2)=k+1`$ for every nonempty graph $`G_1`$ with $`\mu(G_1)\le k`$.

### Facts used

- **(F1)** If $`H`$ is word-representable, the neighbours of any vertex induce a comparability graph in $`H`$ (Kitaev and Pyatkin). Induced subgraphs and disjoint unions of word-representable graphs are word-representable, and so are comparability graphs.
- **(F2)** A triangle-free comparability graph is bipartite. In a transitive orientation without triangles there is no directed path with two edges, so every vertex is a source or a sink.
- **(F3)** If $`G_1`$ is word-representable and $`G_2`$ is a comparability graph, then $`G_1\circ G_2`$ is word-representable. Orient the edges between copies as in a semi-transitive orientation of $`G_1`$ and the edges inside copies transitively.
- **(F4)** If $`\chi(G)`$ is smaller than the girth of $`G`$, then $`G`$ is word-representable. Orient every edge towards the larger colour in a proper colouring with colours $`1,\dots,\chi(G)`$. A directed path $`v_1\to\cdots\to v_k`$ with $`k\ge3`$ and $`v_1\to v_k`$ would give a cycle of length $`k\le\chi(G)`$.
- **(F5)** $`\chi_f`$ is subadditive over vertex partitions, monotone under induced subgraphs, and at most $`\chi`$. By linear programming duality every graph $`G`$ with at least one vertex has a probability measure $`\nu`$ on $`V(G)`$ with $`\nu(I)\le1/\chi_f(G)`$ for every independent set $`I`$. Hence $`\nu(S)\le\chi_f(G[S])/\chi_f(G)`$ for every $`S\subseteq V(G)`$, because $`S`$ has a fractional cover by independent sets of total weight $`\chi_f(G[S])`$.
- **(F6)** If $`G`$ is triangle-free, then $`c(G)\ge\log_2\chi(G)\ge\log_2\chi_f(G)`$. By (F2), $`c(G)`$ comparability graphs with union $`G`$ are bipartite, and their 2-colourings together give a proper colouring with $`2^{c(G)}`$ colours.
- **(F7)** For a vertex $`v`$ of $`G`$ let $`S_v`$ be the graph on $`V(G)`$ formed by the edges at $`v`$. It is a star with isolated vertices, so it is a comparability graph, and $`G=(G-v)\cup S_v`$. Hence $`\mu(G)\le\mu(G-v)+1`$ and $`c(G)\le c(G-v)+1`$.

We add isolated vertices to the graphs of a covering when needed, so that they are spanning.

## 2. Proof of Theorem 2

**Lemma A.** *Let $`\Gamma'`$ be a graph with $`N\ge1`$ vertices and let $`r\ge1`$. Let $`\Gamma`$ be obtained from $`\Gamma'`$ by replacing every vertex $`i`$ by a triangle-free graph $`Q_i`$ with $`\chi_f(Q_i)>(2rN^2)^r`$ and joining $`Q_i`$ completely to $`Q_j`$ when $`ij\in E(\Gamma')`$. Suppose $`\Gamma=H_1\cup\cdots\cup H_r`$ with all $`H_c`$ word-representable. Then there are vertices $`x_i\in Q_i`$ and colours $`c_i\in\{1,\dots,r\}`$ such that for every edge $`ij`$ of $`\Gamma'`$ the edge $`x_ix_j`$ lies in some $`H_d`$ with $`d\ne c_i`$ and $`d\ne c_j`$. If $`H_1`$ is a comparability graph, we can also have $`c_i\ne1`$ for all $`i`$.*

*Proof.* Put $`\lambda=rN^2`$. For $`B\subseteq V(Q_i)`$ write $`\chi_f(B)`$ for $`\chi_f(Q_i[B])`$. Fix $`i`$ and consider pairs $`(S,B)`$ with $`S\subseteq\{1,\dots,r\}`$ and $`B\subseteq V(Q_i)`$ such that

- $`H_c[B]`$ is bipartite for every $`c\in S`$, and
- $`\chi_f(B)\ge\chi_f(Q_i)/\lambda^{|S|}`$.

The pair $`(\emptyset,V(Q_i))`$ has these properties. If $`H_1`$ is a comparability graph, then $`H_1[V(Q_i)]`$ is a triangle-free comparability graph, so it is bipartite by (F2). In this case we consider only pairs with $`1\in S`$, and $`(\{1\},V(Q_i))`$ is one. Choose a pair $`(S_i,B_i)`$ with $`|S_i|`$ as large as possible.

We have $`S_i\ne\{1,\dots,r\}`$. Otherwise every edge of $`Q_i[B_i]`$ lies in one of $`r`$ bipartite graphs, so $`\chi_f(B_i)\le\chi(Q_i[B_i])\le2^r`$. But $`\chi_f(B_i)\ge\chi_f(Q_i)/\lambda^r>2^r`$. So we can choose $`c_i\notin S_i`$, and $`c_i\ne1`$ if $`H_1`$ is a comparability graph.

For every edge $`e`$ between different graphs $`Q_i`$ choose one colour $`c(e)`$ with $`e\in H_{c(e)}`$. Let $`ij\in E(\Gamma')`$, $`x\in Q_j`$ and $`c\notin S_i`$, and let $`A=\{v\in B_i:c(xv)=c\}`$. All vertices of $`A`$ are neighbours of $`x`$ in $`H_c`$. By (F1) and (F2) the graph $`H_c[A]`$ is a triangle-free comparability graph, so it is bipartite. The graphs $`H_d[A]`$ with $`d\in S_i`$ are bipartite too. Since $`|S_i|`$ is maximal, the pair $`(S_i\cup\{c\},A)`$ is not allowed, so
```math
\chi_f(A)<\frac{\chi_f(Q_i)}{\lambda^{|S_i|+1}}\le\frac{\chi_f(B_i)}\lambda.
```

Let $`\nu_i`$ be the measure of (F5) for the graph $`Q_i[B_i]`$. Choose the vertices $`x_i\in B_i`$ independently, $`x_i`$ according to $`\nu_i`$. Let $`ij\in E(\Gamma')`$. For fixed $`x_j`$ and $`c\notin S_i`$ the probability that $`c(x_ix_j)=c`$ is less than $`1/\lambda`$. So $`c(x_ix_j)\notin S_i`$ has probability less than $`r/\lambda=1/N^2`$, and the same holds for $`S_j`$. The graph $`\Gamma'`$ has at most $`N(N-1)/2`$ edges. So with positive probability $`c(x_ix_j)\in S_i\cap S_j`$ for all edges $`ij`$ of $`\Gamma'`$. Then $`d=c(x_ix_j)`$ is different from $`c_i`$ and $`c_j`$. $`\square`$

**Levels.** A *1-level graph* is a triangle-free graph with at least one vertex. A *$`k`$-level graph* is obtained from a $`(k-1)`$-level graph $`\Gamma'`$ by replacing every vertex $`i`$ by a triangle-free graph $`Q_i`$ with at least one vertex and joining $`Q_i`$ completely to $`Q_j`$ when $`ij\in E(\Gamma')`$. The graphs $`Q_i`$ are its constituents of level $`k`$. Its constituents of level $`j<k`$ are those of $`\Gamma'`$. For example, $`F_1\circ\cdots\circ F_k`$ is a $`k`$-level graph whose constituents of level $`j`$ are copies of $`F_j`$.

**Lemma B.** *Let the vertices of a $`k`$-level graph $`\Gamma`$ be partitioned into $`p`$ classes, and let $`s_1,\dots,s_k\ge0`$ be such that every constituent $`Q`$ of level $`j`$ has $`\chi_f(Q)>p\,s_j`$. Then one class contains the vertex set of an induced subgraph of $`\Gamma`$ that is a $`k`$-level graph, and every constituent of level $`j`$ of this subgraph is an induced subgraph of a constituent of level $`j`$ of $`\Gamma`$ and has fractional chromatic number greater than $`s_j`$.*

*Proof.* By subadditivity every constituent $`Q`$ of level $`k`$ has a class $`P`$ with $`\chi_f(Q[Q\cap P])\ge\chi_f(Q)/p>s_k`$. For $`k=1`$ this is the claim. For $`k\ge2`$ let $`\Gamma`$ come from $`\Gamma'`$ and the graphs $`Q_i`$. Label every vertex $`i`$ of $`\Gamma'`$ with such a class for $`Q_i`$. By induction there is a class $`P`$ and an induced $`(k-1)`$-level subgraph $`\Gamma''`$ of $`\Gamma'`$ with the required constituents, all of whose vertices have the label $`P`$. Replace every vertex $`i`$ of $`\Gamma''`$ by $`Q_i[Q_i\cap P]`$. $`\square`$

**Proposition C.** *Let $`k\ge1`$ and let $`n_1,\dots,n_{k-1}\ge1`$ be integers. Let $`\Gamma`$ be a $`k`$-level graph such that every constituent of level $`j`$ has at most $`n_j`$ vertices if $`j<k`$, and has fractional chromatic number greater than*
```math
t_j^{(k)}=k!\,\bigl(2j\,(n_1\cdots n_{j-1})^2\bigr)^j .
```
*Then $`\Gamma`$ is not the union of a comparability graph and $`k-1`$ word-representable graphs.*

*Proof.* We use induction on $`k`$. For $`k=1`$ the graph $`\Gamma`$ is triangle-free with $`\chi_f(\Gamma)>2`$, so it is not a comparability graph by (F2).

Let $`k\ge2`$ and suppose $`\Gamma=H_1\cup\cdots\cup H_k`$, where $`H_1`$ is a comparability graph and the other graphs are word-representable. Let $`\Gamma`$ come from the $`(k-1)`$-level graph $`\Gamma'`$ and the graphs $`Q_i`$. The number $`N`$ of vertices of $`\Gamma'`$ is at most $`n_1\cdots n_{k-1}`$, so $`\chi_f(Q_i)>t_k^{(k)}\ge(2kN^2)^k`$. Lemma A with $`r=k`$ gives vertices $`x_i\in Q_i`$ and colours $`c_i\in\{2,\dots,k\}`$. The vertices $`x_i`$ induce a copy of $`\Gamma'`$ in $`\Gamma`$. We identify it with $`\Gamma'`$.

Partition the vertices of $`\Gamma'`$ into $`k-1`$ classes by the colour $`c_i`$. Since $`t_j^{(k)}\ge(k-1)\,t_j^{(k-1)}`$, Lemma B gives a colour $`c\ge2`$ and an induced $`(k-1)`$-level subgraph $`\Gamma''`$ of $`\Gamma'`$ on which all colours $`c_i`$ are equal to $`c`$. Its constituents of level $`j`$ have fractional chromatic number greater than $`t_j^{(k-1)}`$ and at most $`n_j`$ vertices. By Lemma A every edge of $`\Gamma''`$ lies in some $`H_d`$ with $`d\ne c`$. So $`\Gamma''`$ is the union of its intersections with the $`k-1`$ graphs $`H_d`$, $`d\ne c`$. One of them is the comparability graph $`H_1`$ and the others are word-representable. This contradicts the induction hypothesis. $`\square`$

**End of the proof of Theorem 2.** The first claim is Proposition C for $`\Gamma=F_1\circ\cdots\circ F_k`$. A graph without edges is a comparability graph, so $`\mu(F_1\circ\cdots\circ F_k)\ge k`$. Conversely, sort the edges of the product by level. The edges of level $`j`$ form disjoint copies of $`F_j\circ E_j`$, where $`E_j`$ is a graph without edges. If $`F_j`$ is word-representable, this is a word-representable graph by (F3) and (F1). So $`\mu(F_1\circ\cdots\circ F_k)\le k`$. $`\square`$

## 3. Proof of Theorem 1

Let $`g`$ be a large integer. Put
```math
D=g^6,\qquad n=4D^{g-1},\qquad p=D/n,\qquad m=4g+1,
```
and let $`G`$ be the random graph $`G(n,p)`$. Write $`e(S)`$ for the number of edges inside $`S`$ and $`e(X,Y)`$ for the number between disjoint sets. For real $`\tau`$ with $`2\le\tau\le D`$ let
```math
\sigma_\tau=\Bigl(\frac1{4\mathrm e}\Bigr)^{1/(\tau-1)}\Bigl(\frac{2\tau}{\mathrm eD}\Bigr)^{\tau/(\tau-1)} .
```

**Lemma 4.** For all large $`g`$, with positive probability all of the following hold.

- **(R1)** For $`\tau=(g-1)/2`$ and for $`\tau=4000g`$, every nonempty $`S`$ with $`|S|\le\sigma_\tau n`$ has $`e(S)<\tau|S|`$.
- **(R2)** If $`X`$ and $`Y`$ are disjoint and $`|X||Y|\ge16n^2/D`$, then $`e(X,Y)>D|X||Y|/(2n)`$.
- **(R3)** Every independent set has fewer than $`3n\ln D/D`$ vertices.
- **(R4)** There are fewer than $`n/2`$ cycles of length less than $`g`$.

*Proof.* (R1) Fix $`s\le\sigma_\tau n`$ and let $`q=\lceil\tau s\rceil`$. The expected number of sets $`S`$ of size $`s`$ with $`e(S)\ge\tau s`$ is at most
```math
\binom ns\binom{s(s-1)/2}{q}p^q\le\Bigl(\frac{\mathrm en}s\Bigr)^s\Bigl(\frac{\mathrm es^2p}{2q}\Bigr)^q\le\Bigl(\frac{\mathrm en}s\Bigr)^s\Bigl(\frac{\mathrm esD}{2\tau n}\Bigr)^{\tau s}=\Bigl(\mathrm e\Bigl(\frac{\mathrm eD}{2\tau}\Bigr)^\tau\Bigl(\frac sn\Bigr)^{\tau-1}\Bigr)^s\le4^{-s}.
```
The second inequality uses $`q\ge\tau s`$ and $`\mathrm esD/(2\tau n)\le1`$. The latter holds because $`2\tau\le\mathrm eD`$ gives $`\sigma_\tau\le2\tau/(\mathrm eD)`$. The last inequality is the definition of $`\sigma_\tau`$. A set with $`e(S)\ge2|S|`$ has at least five vertices, so the total over $`s`$ is at most $`\sum_{s\ge5}4^{-s}<1/700`$.

(R2) The number $`e(X,Y)`$ is binomial with mean $`\lambda=p|X||Y|\ge16n`$. By Chernoff's bound it is at most $`\lambda/2`$ with probability at most $`\mathrm e^{-\lambda/8}\le\mathrm e^{-2n}`$. There are at most $`3^n`$ pairs $`(X,Y)`$, and $`(3/\mathrm e^2)^n\to0`$.

(R3) Let $`s=\lceil3n\ln D/D\rceil`$. The expected number of independent sets of size $`s`$ is at most
```math
\binom ns(1-p)^{s(s-1)/2}\le\Bigl(\frac{\mathrm en}s\,\mathrm e^{-p(s-1)/2}\Bigr)^s\le\Bigl(\frac{\mathrm eD}{3\ln D}\cdot\mathrm e^{p/2}D^{-3/2}\Bigr)^s\to0 .
```

(R4) The expected number is at most $`\sum_{l=3}^{g-1}D^l/(2l)\le D^{g-1}/3=n/12`$. By Markov's inequality there are at least $`n/2`$ such cycles with probability at most $`1/6`$.

The failure probabilities add up to less than one. $`\square`$

Fix such a graph $`G`$. Delete one vertex from every cycle of length less than $`g`$. The remaining set $`W`$ has $`|W|\ge n/2`$, and $`G'=G[W]`$ has girth at least $`g`$. In particular $`G'`$ is triangle-free.

**Lemma 5.** $`G'`$ is not word-representable.

*Proof.* Suppose it has a semi-transitive orientation. The orientation is acyclic, so there is a linear order of $`W`$ in which every edge points upwards. We look for vertices $`u<z<v`$ with an increasing path from $`u`$ through $`z`$ to $`v`$ and with $`uv\in E(G)`$. This gives a directed path with at least three vertices whose ends are joined by an edge, so all its vertices are pairwise adjacent. Then $`G'`$ contains a triangle, a contradiction.

*Layers.* Cut an initial part of $`W`$ into $`m=4g+1`$ consecutive intervals $`Y_1<\cdots<Y_m`$ of equal size $`y`$, where $`n/(3m)\le y\le n/m`$. Put $`h=2g`$, so $`Y_{h+1}`$ is the middle one. Let $`Z_m=Y_m`$ and for $`i=m-1,\dots,h+1`$ let $`Z_i`$ be the set of $`v\in Y_i`$ with at least $`D|Z_{i+1}|/(2n)`$ neighbours in $`Z_{i+1}`$. We claim that $`|Y_i\setminus Z_i|<y/2`$, and hence $`|Z_i|>y/2\ge n/(6m)`$, for all these $`i`$. For $`i=m`$ this is clear. If it holds for $`i+1`$, let $`X=Y_i\setminus Z_i`$. If $`X`$ is nonempty, then $`e(X,Z_{i+1})<D|X||Z_{i+1}|/(2n)`$, so (R2) gives $`|X||Z_{i+1}|<16n^2/D`$ and $`|X|<96mn/D\le n/(6m)\le y/2`$. The middle inequality is $`D\ge576m^2`$, which holds for large $`g`$.

Do the same from the other end. Let $`Z'_1=Y_1`$ and for $`i=2,\dots,h+1`$ let $`Z'_i`$ be the set of $`v\in Y_i`$ with at least $`D|Z'_{i-1}|/(2n)`$ neighbours in $`Z'_{i-1}`$. Again $`|Y_i\setminus Z'_i|<y/2`$. So $`Z_{h+1}\cap Z'_{h+1}`$ is not empty. Fix $`z`$ in it.

*Growth.* Let $`R_0=\{z\}`$ and let $`R_j`$ be the set of vertices of $`Z_{h+1+j}`$ with a neighbour in $`R_{j-1}`$, for $`1\le j\le h`$. Every vertex of $`R_j`$ is the end of an increasing path from $`z`$. Each vertex of $`R_{j-1}`$ has at least
```math
d=\frac D{2n}\cdot\frac n{6m}=\frac D{12m}
```
neighbours in $`Z_{h+1+j}`$, and all of them are in $`R_j`$. Let $`\tau=4000g`$ and $`\sigma=\sigma_\tau`$. If $`|R_{j-1}|+|R_j|\le\sigma n`$, then (R1) gives $`d|R_{j-1}|\le e(R_{j-1}\cup R_j)<\tau(|R_{j-1}|+|R_j|)`$, so $`|R_j|>(d/\tau-1)|R_{j-1}|`$. Here $`d/\tau-1\ge D^{1/2}`$ for large $`g`$, because $`m\le5g`$ and so $`d/\tau\ge g^6/(240000g^2)`$. If this were the case for all $`j\le2g-1`$, then $`|R_{2g-1}|\ge D^{g-1/2}>4D^{g-1}=n`$, which is impossible. So some $`j\le2g-1`$ has $`|R_{j-1}|+|R_j|>\sigma n`$, and one of the two sets has more than $`\sigma n/2`$ vertices. Call it $`R_k`$, where $`0\le k\le2g-1`$.

There are no edges between $`R_k`$ and $`Z_{h+2+k}\setminus R_{k+1}`$. By (R2) the latter set has fewer than $`32n/(\sigma D)`$ vertices. We have
```math
\sigma D\ge(4\mathrm eD)^{-1/(\tau-1)}\cdot\frac{2\tau}{\mathrm e}\ge1920g\ge384m
```
for large $`g`$, since the first factor tends to $`1`$ and $`8000/\mathrm e>2900`$. So fewer than $`n/(12m)`$ vertices are missing, and $`X^+=R_{k+1}`$ has more than $`n/(12m)`$ vertices. Every vertex of $`X^+`$ is larger than $`z`$ and is reached from $`z`$ by an increasing path.

The same argument with the sets $`Z'_i`$ gives a set $`X^-`$ of more than $`n/(12m)`$ vertices smaller than $`z`$, each joined to $`z`$ by an increasing path that ends in $`z`$. Now $`|X^-||X^+|>n^2/(144m^2)\ge16n^2/D`$ for large $`g`$, so by (R2) there is an edge $`uv`$ with $`u\in X^-`$ and $`v\in X^+`$. The increasing paths from $`u`$ to $`z`$ and from $`z`$ to $`v`$ form the path we wanted. $`\square`$

**End of the proof of Theorem 1.** By Lemma 5 the graph $`G'`$ has an induced subgraph $`M`$ that is minimal non-word-representable. It has girth at least $`g`$, so $`\chi(M)\ge g`$ by (F4). Hence $`M`$ contains a $`g`$-critical subgraph, whose minimum degree is at least $`g-1`$. Its vertex set $`S`$ satisfies $`e(S)\ge\frac{g-1}2|S|`$. By (R1) with $`\tau=(g-1)/2`$ we get $`|M|\ge|S|>\sigma_\tau n`$. By (R3)
```math
\chi_f(M)\ge\frac{|M|}{\alpha(M)}>\frac{\sigma_\tau D}{3\ln D}\ge(4\mathrm eD)^{-1/(\tau-1)}\cdot\frac{g-1}{18\,\mathrm e\ln g}.
```
Since $`D=g^6`$ and $`\tau=(g-1)/2`$, the first factor tends to $`1`$, so the right side tends to infinity with $`g`$. $`\square`$

## 4. Proof of Corollary 3

**Building blocks.** For every $`K`$ there is a triangle-free word-representable graph $`F`$ with $`\chi_f(F)\ge K`$. Suk and Tomon ([Bull. Lond. Math. Soc. 53 (2021), 747–758](https://doi.org/10.1112/blms.12457), Theorem 1 and its proof) construct Hasse diagrams from points and lines in the plane with $`n`$ vertices and independence number $`O(n^{3/4})`$, so $`\chi_f\ge n/\alpha`$ is at least a constant times $`n^{1/4}`$. A Hasse diagram has no triangle, and its natural orientation is semi-transitive because no directed path with at least three vertices has adjacent ends. The graphs $`M-v`$ with $`M`$ as in Theorem 1 are another choice. Therefore we can choose word-representable graphs $`F_1,F_2,\dots,F_k`$ one after the other that satisfy the condition of Theorem 2, and each $`\chi_f(F_j)`$ can be as large as we like. The condition for $`k`$ implies the condition for every block $`F_{i+1},\dots,F_{i+l}`$ of consecutive graphs, with $`k`$ replaced by $`l`$, since the bounds only become smaller. So $`\mu(F_{i+1}\circ\cdots\circ F_{i+l})=l`$ for every block.

**Question 1, the sum.** Let $`k=a+b`$, $`G_1=F_1\circ\cdots\circ F_a`$ and $`G_2=F_{a+1}\circ\cdots\circ F_{a+b}`$. Then $`\mu(G_1)=a`$, $`\mu(G_2)=b`$ and $`\mu(G_1\circ G_2)=a+b`$. The graph $`G_2`$ contains $`F_{a+1}`$ as an induced subgraph, so $`c(G_2)\ge\log_2\chi_f(F_{a+1})`$ by (F6), which can be arbitrarily large. For $`b=1`$ or $`a=1`$ the sum is the maximum plus one.

**Question 1, the maximum.** Let $`b\ge2`$ and let $`X`$ be a minimal induced subgraph of some $`F_1\circ\cdots\circ F_b`$ with $`\mu(X)\ge b`$. For a vertex $`v`$ of $`X`$ we have $`\mu(X-v)\le b-1`$, so $`\mu(X)=b`$ by (F7). Let $`F`$ be any word-representable graph, and let $`G_2`$ be the disjoint union of $`X`$ and $`F`$. Then $`\mu(G_2)=b`$ and $`c(G_2)=\max\{c(X),c(F)\}`$. Let $`G_1`$ be a word-representable graph with at least one vertex, so $`\mu(G_1)=1`$. Let $`S_v`$ be the star at $`v`$ in $`X`$, with all other vertices of $`G_2`$ as isolated vertices. Then $`G_1\circ G_2`$ is the union of

- $`G_1\circ S_v`$, which is word-representable by (F3) and contains all edges between copies, and
- one copy of the disjoint union of $`X-v`$ and $`F`$ for every vertex of $`G_1`$, which is a union of $`b-1`$ word-representable graphs because $`b-1\ge1`$.

So $`\mu(G_1\circ G_2)\le b`$. It contains $`G_2`$, so $`\mu(G_1\circ G_2)=b=\max\{\mu(G_1),\mu(G_2)\}`$. By (F6), $`c(F)`$ can be arbitrarily large.

**Question 1, no formula in three numbers.** Let $`b\ge2`$ and fix $`X`$ as above. By the first construction with $`a=1`$ there are $`G_1=F_1`$ and $`G_2`$ with $`\mu(G_1)=1`$, $`\mu(G_2)=b`$, $`\mu(G_1\circ G_2)=b+1`$ and $`C=c(G_2)>\max\{b,c(X)\}`$. By (F6) there is a word-representable triangle-free graph $`F`$ with $`c(F)\ge C`$. Deleting a vertex lowers $`c`$ by at most one by (F7), so some induced subgraph $`F'`$ of $`F`$ has $`c(F')=C`$. Let $`G_2'`$ be the disjoint union of $`X`$ and $`F'`$. Then $`\mu(G_2')=b=\mu(G_2)`$ and $`c(G_2')=C=c(G_2)`$, but $`\mu(G_1\circ G_2')=b`$ by the second construction and $`\mu(G_1\circ G_2)=b+1`$.

**Question 2.** Let $`M`$ be the graph of Theorem 1. By (F6), $`c(M)\ge\log_2K`$.

**Question 3.** Let $`G_1`$ be a minimal non-word-representable graph with $`N`$ vertices. It is connected, because disjoint unions of word-representable graphs are word-representable. Let $`G_2=M`$ be the graph of Theorem 1 with $`K>(4N^2)^2`$. Suppose $`G_1\circ M=H_1\cup H_2`$ with word-representable $`H_1`$ and $`H_2`$. Apply Lemma A with $`\Gamma'=G_1`$ and $`r=2`$. For every edge $`ij`$ of $`G_1`$ there is a colour $`d\in\{1,2\}`$ different from $`c_i`$ and $`c_j`$, so $`c_i=c_j`$. Since $`G_1`$ is connected, all $`c_i`$ are equal, and all edges $`x_ix_j`$ lie in the same $`H_d`$. The vertices $`x_i`$ induce a copy of $`G_1`$ in $`G_1\circ M`$, so they also induce a copy of $`G_1`$ in $`H_d`$. This is impossible because $`H_d`$ is word-representable. So $`\mu(G_1\circ M)\ge3`$.

Theorem 15 of the source gives $`\mu(G_1\circ M)\le3`$. Here is a direct covering. Let $`u`$ be a vertex of $`G_1`$ with star $`S_u`$ and let $`v`$ be a vertex of $`M`$ with star $`S_v`$, both as in (F7). Take

- $`(G_1-u)\circ S_v`$ together with a copy of $`M-v`$ on $`V_u`$,
- $`S_u\circ S_v`$,
- a copy of $`M-v`$ on each $`V_i`$ with $`i\ne u`$.

These graphs are word-representable by (F3) and (F1). The first two cover all edges between copies. Every copy of $`M`$ is covered because $`M=(M-v)\cup S_v`$.

**Question 4.** For $`k\ge2`$ let $`G=F_1\circ\cdots\circ F_k`$. By Theorem 2, $`\mu(G)=k`$ and $`G`$ is not the union of a comparability graph and $`k-1`$ word-representable graphs.

**Corona products.** Let $`k\ge1`$ and choose the word-representable triangle-free graphs $`F_j`$ with $`\chi_f(F_j)>k\,t_j^{(k)}`$, where $`t_j^{(k)}`$ is the bound of Theorem 2. Let $`G_2=F_1\circ\cdots\circ F_k`$, so $`\mu(G_2)=k`$. Suppose $`G_1\odot G_2`$ is the union of word-representable graphs $`H_1,\dots,H_k`$. Let $`x`$ be a vertex of $`G_1`$. It is joined to all vertices of a copy of $`G_2`$. Partition this copy into $`k`$ classes such that $`xv\in H_c`$ for all $`v`$ in class $`c`$. By Lemma B some class $`c`$ contains an induced $`k`$-level graph $`\Gamma`$ that satisfies the conditions of Proposition C. By (F1) the graph $`H_c`$ induces a comparability graph on $`V(\Gamma)`$. So $`\Gamma`$ is the union of a comparability graph and $`k-1`$ word-representable graphs. This contradicts Proposition C, so $`\mu(G_1\odot G_2)\ge k+1`$. If $`\mu(G_1)\le k`$, the upper bound from the source gives equality. $`\square`$

## 5. Remarks

- Question 2 is a consequence of published results. For triangle-free graphs, word-representable graphs are exactly the cover graphs (undirected Hasse diagrams) of finite posets. Theorem 6 of Hefty, Horn, Muir and Owens ([Electron. J. Combin. 31(4) (2024), P4.2](https://doi.org/10.37236/12806)) gives graphs of every girth without a semi-transitive orientation, from random graphs. Rödl and Thoma ([Combin. Probab. Comput. 14 (2005), 585–617](https://doi.org/10.1017/S0963548305006760)) had studied how far sparse random graphs are from cover graphs. A minimal non-word-representable induced subgraph of such a graph has large girth, hence large chromatic number by (F4), hence large $`c`$ by (F6).
- Theorem 1 adds that the minimal examples can have large fractional chromatic number. Among the answers above only the one to Question 3 uses this. The answers to Questions 1 and 4 and the result on corona products need only Theorem 2 and the explicit graphs of Suk and Tomon.
- Question 1 also asks for the exact value of $`\mu(G_1\circ G_2)`$. We show that it is not determined by $`\mu(G_1)`$, $`\mu(G_2)`$ and $`c(G_2)`$. We do not describe it in terms of other invariants. For $`\mu(G_1)\ge2`$ we do not decide which values below the sum occur.
- The proof of Theorem 1 is probabilistic, and all graphs in our answers are very large. We do not give small examples.
- The proof has not been formalized in Lean and has not been refereed.
