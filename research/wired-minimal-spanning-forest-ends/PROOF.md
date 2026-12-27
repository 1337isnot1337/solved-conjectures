# One end in the wired minimal spanning forest without unimodularity

## 1. Statement

Let $`G`$ be an infinite connected locally finite graph. Give the edges independent uniform labels $`U(e)\in[0,1]`$. Almost surely all labels are different and lie in $`(0,1)`$. An *extended path* between two vertices $`x,y`$ is a simple path from $`x`$ to $`y`$, or the union of two disjoint simple infinite paths that start at $`x`$ and at $`y`$. The *wired minimal spanning forest* (WMSF) consists of the edges $`e`$ such that every extended path between the endpoints of $`e`$ that does not contain $`e`$ has an edge with a label larger than $`U(e)`$. It is a forest, and all its trees are infinite. A tree has *one end* if it contains no two-sided infinite simple path but is infinite.

For $`p\in[0,1]`$ let $`G[p]`$ be the graph of the edges with label at most $`p`$, let $`K_p(x)`$ be the vertex set of the component of $`x`$ in $`G[p]`$, and let $`p_c=p_c(G)`$ be the critical value for infinite components.

Question 11.13 in the book of Lyons and Peres (Question 6.5 in Lyons, Peres and Schramm 2006) asks:

> Let $`G`$ be a transitive graph whose automorphism group is not unimodular. Does every tree of the WMSF on $`G`$ have one end a.s.? Are there reasonably general conditions to guarantee one-ended trees in the WMSF without any homogeneity of the graph?

**Theorem 1.** Let $`G`$ be a connected quasi-transitive graph that is nonamenable. Then almost surely every tree of the WMSF on $`G`$ has one end. In particular this holds if $`G`$ is transitive, or only quasi-transitive, and its automorphism group is not unimodular.

For unimodular graphs this was known (Lyons, Peres and Schramm 2006). The following theorem has no homogeneity assumption. The *Cheeger constant* of $`G`$ is the infimum of $`|\partial W|/|W|`$ over the finite nonempty sets $`W`$ of vertices, where $`\partial W`$ is the set of edges with exactly one endpoint in $`W`$.

**Theorem 2.** Let $`G`$ be an infinite connected graph with bounded degrees and positive Cheeger constant. Suppose that

* (A) $`G[p_c]`$ has no infinite component almost surely, and
* (B) for every $`p\in(p_c,1)`$ there are $`c,C\gt0`$ with $`P(n\le|K_p(x)|\lt\infty)\le Ce^{-cn}`$ for all vertices $`x`$ and all $`n\ge1`$.

Then almost surely every tree of the WMSF on $`G`$ has one end.

*Proof of Theorem 1 from Theorem 2.* A quasi-transitive graph has bounded degrees. Nonamenable means that the Cheeger constant is positive, and then $`G`$ has exponential growth. (A) is a theorem of Hutchcroft (2016) for quasi-transitive graphs of exponential growth. In the nonunimodular case it goes back to Timár (2006). (B) is a theorem of Hermon and Hutchcroft (2021, Theorems 1.1 and 4.1) for nonamenable quasi-transitive graphs. They count the edges that touch $`K_p(x)`$, of which there are at least $`|K_p(x)|/2`$, and the constants can be chosen uniformly in $`x`$ because there are finitely many orbits of vertices. If the automorphism group of $`G`$ is not unimodular, then $`G`$ is nonamenable (Soardi and Woess 1990 for transitive graphs, Salvatori 1992 for quasi-transitive graphs). $`\square`$

## 2. Finite components after a small increase of $`p`$

Let $`d`$ be the maximal degree of $`G`$. For $`q\in(0,1)`$ let $`D_q`$ be the set of vertices $`x`$ for which $`K_q(x)`$ is finite. For $`q\lt q'\le1`$ let $`D_q[q']`$ be the graph with vertex set $`D_q`$ that contains all edges between vertices of $`D_q`$ with label at most $`q'`$. Its components are unions of finite components of $`G[q]`$, joined by edges with labels in $`(q,q']`$.

**Lemma 1.** Let $`0\lt q\lt q'\le1`$ and suppose that for every vertex $`x`$

```math
\sum_{m\ge1}\Bigl(\frac{q'}{q}\Bigr)^{dm/2}P\bigl(|K_q(x)|=m\bigr)\lt\infty .\tag{1}
```

Then almost surely $`D_q[q']`$ has no infinite component.

*Proof.* Suppose that $`x`$ is in an infinite component of $`D_q[q']`$, and let $`n\ge1`$. Put $`W_0=K_q(x)`$. If $`W_j`$ is a finite union of components of $`G[q]`$ inside this infinite component, then some edge $`e_j`$ of $`D_q[q']`$ joins $`W_j`$ to a vertex $`y_j\in D_q\setminus W_j`$. Its label is in $`(q,q']`$, since $`y_j`$ is in another component of $`G[q]`$. Put $`W_{j+1}=W_j\cup K_q(y_j)`$. Let $`W=W_n`$ and $`S=\{e_0,\dots,e_{n-1}\}`$. Then $`|W|\gt n`$, $`S`$ is a set of edges inside $`W`$, and the following event $`\mathcal A(W,S)`$ occurs:

* all edges in $`\partial W`$ have labels larger than $`q`$,
* the graph on $`W`$ that consists of $`S`$ and the edges inside $`W`$ with label at most $`q`$ is connected, and
* all edges in $`S`$ have labels in $`(q,q']`$.

The first two conditions depend only on the labels of edges that are not in $`S`$. Let $`\mathcal B(W,S)`$ be the event that the first two conditions hold and all edges in $`S`$ have labels at most $`q`$. Then

```math
P(\mathcal A(W,S))=\Bigl(\frac{q'-q}{q}\Bigr)^{|S|}P(\mathcal B(W,S)),\qquad \mathcal B(W,S)\subset\{K_q(x)=W\}.
```

There are at most $`d|W|/2`$ edges inside $`W`$. Summing over all sets $`S`$ of such edges we get, for fixed $`W\ni x`$,

```math
\sum_SP(\mathcal A(W,S))\le\Bigl(1+\frac{q'-q}{q}\Bigr)^{d|W|/2}P(K_q(x)=W)=\Bigl(\frac{q'}{q}\Bigr)^{d|W|/2}P(K_q(x)=W).
```

Summing over the finite sets $`W\ni x`$ with $`|W|\gt n`$, we see that $`x`$ is in an infinite component of $`D_q[q']`$ with probability at most $`\sum_{m\gt n}(q'/q)^{dm/2}P(|K_q(x)|=m)`$. By (1) this tends to 0 as $`n\to\infty`$. $`\square`$

**Lemma 2.** Let $`G`$ be as in Theorem 2. For every $`r\in(p_c,1)`$ there are $`q,q'`$ with $`p_c\lt q\lt r\lt q'\lt1`$ that satisfy (1). There is also a $`q\in(p_c,1)`$ that satisfies (1) with $`q'=1`$.

*Proof.* Let $`r\in(p_c,1)`$ and let $`c,C`$ be the constants from (B) for $`p=r`$. Let $`q\lt r`$. For a finite set $`W\ni x`$ the event $`K_q(x)=W`$ depends only on the at most $`d|W|`$ edges that have an endpoint in $`W`$. For each of them the probability to be open changes from $`r`$ to $`q`$, and the probability to be closed from $`1-r`$ to $`1-q`$. As $`q/r\lt1\lt(1-q)/(1-r)`$,

```math
P(K_q(x)=W)\le\Bigl(\frac{1-q}{1-r}\Bigr)^{d|W|}P(K_r(x)=W).
```

So the sum in (1) is at most $`\sum_m\bigl[(q'/q)^{1/2}\,\tfrac{1-q}{1-r}\bigr]^{dm}\,Ce^{-cm}`$. The number in square brackets tends to 1 as $`q\uparrow r`$ and $`q'\downarrow r`$. So the sum is finite if $`q`$ and $`q'`$ are close enough to $`r`$.

For the second statement let $`h\gt0`$ be the Cheeger constant. There are at most $`(ed)^m`$ connected sets of $`m`$ vertices that contain $`x`$, and $`K_q(x)=W`$ implies that the at least $`h|W|`$ edges in $`\partial W`$ have labels larger than $`q`$. So the sum in (1) with $`q'=1`$ is at most $`\sum_m\bigl[ed\,(1-q)^hq^{-d/2}\bigr]^m`$, which is finite if $`q`$ is close to 1. In particular $`P(|K_q(x)|=\infty)\gt0`$ for $`q`$ close to 1, because the last sum tends to 0 as $`q\to1`$. So $`p_c\lt1`$, and $`q`$ can be chosen larger than $`p_c`$. $`\square`$

## 3. Proof of Theorem 2

By Lemma 2 the intervals $`(q,q')`$ for the pairs $`p_c\lt q\lt q'\lt1`$ that satisfy (1) cover $`(p_c,1)`$. Countably many of them cover it as well. Together with one pair $`(q,1)`$ from the second part of Lemma 2 we get a countable set $`\mathcal P`$ of pairs $`(q,q')`$ such that

```math
(p_c,1]=\bigcup_{(q,q')\in\mathcal P}(q,q'].\tag{2}
```

By Lemma 1 the following holds almost surely: for all $`(q,q')\in\mathcal P`$ the graph $`D_q[q']`$ has no infinite component. We also assume that all labels are different and in $`(0,1)`$, and that $`G[p_c]`$ has no infinite component. We show that then every tree of the WMSF has one end.

Suppose that a tree of the WMSF contains a two-sided infinite simple path $`\gamma`$. Let $`M`$ be the supremum of the labels on $`\gamma`$.

**(a) All labels on $`\gamma`$ are smaller than $`M`$.** Suppose that $`U(e)=M`$ for an edge $`e`$ of $`\gamma`$. Then $`\gamma`$ without $`e`$ is an extended path between the endpoints of $`e`$ on which all labels are smaller than $`U(e)`$. This contradicts that $`e`$ is in the WMSF.

So the edges $`e`$ of $`\gamma`$ with $`U(e)\gt M-\delta`$ are infinitely many for every $`\delta\gt0`$. Hence $`\gamma`$ contains a one-sided infinite path $`\varrho`$ such that for every $`q\lt M`$ there are infinitely many edges with label larger than $`q`$ on $`\varrho`$.

**(b) $`M\gt p_c`$.** Otherwise $`\varrho`$ is an infinite path in $`G[p_c]`$.

**(c) For every $`q\in(p_c,M)`$ all but finitely many vertices of $`\varrho`$ are in $`D_q`$.** Suppose not. Then there are two vertices $`v,w`$ of $`\varrho`$ that are not in $`D_q`$ such that the part of $`\varrho`$ between $`v`$ and $`w`$ contains an edge with label larger than $`q`$. Let $`e`$ be the edge with the largest label between $`v`$ and $`w`$, and let $`x`$ and $`y`$ be its endpoints on the side of $`v`$ and on the side of $`w`$. Let $`H`$ be the graph of all edges with label smaller than $`U(e)`$. The component $`K'`$ of $`x`$ in $`H`$ contains $`v`$, and it contains $`K_q(v)`$, because $`q\lt U(e)`$. So $`K'`$ is infinite. In the same way the component $`K''`$ of $`y`$ in $`H`$ is infinite. If $`K'=K''`$, there is a simple path from $`x`$ to $`y`$ in $`H`$. If $`K'\ne K''`$, there are disjoint simple infinite paths in $`H`$ that start at $`x`$ and at $`y`$. In both cases we have an extended path between $`x`$ and $`y`$ on which all labels are smaller than $`U(e)`$. This contradicts that $`e`$ is in the WMSF.

**(d) Conclusion.** By (b) and (2) there is a pair $`(q,q')\in\mathcal P`$ with $`q\lt M\le q'`$. By (c) an infinite part of $`\varrho`$ lies in $`D_q`$. By (a) all its labels are smaller than $`M\le q'`$. So $`D_q[q']`$ has an infinite component, a contradiction. $`\square`$

## 4. Remarks

1. The known proof for unimodular graphs uses the mass transport principle and only assumption (A). It also covers amenable graphs that satisfy (A). The proof above does not use mass transport and needs (B) instead.
2. Theorem 2 answers the second part of the question with one set of conditions. (B) is used only through the sums (1). It would be enough that $`(p_c,1]`$ is covered by countably many intervals $`(q,q']`$ that satisfy (1).
3. By a theorem of Lyons, Peres and Schramm, and since $`G[p_c]`$ has no infinite component, each invasion tree has one end, and invasion trees of vertices in the same tree of the WMSF differ in finitely many edges. So in Theorems 1 and 2 almost surely every vertex $`x`$ has finitely many vertices behind it, that is, vertices whose path to infinity in the WMSF goes through $`x`$.

## References

* J. Hermon, T. Hutchcroft, *Supercritical percolation on nonamenable graphs: isoperimetry, analyticity, and exponential decay of the cluster size distribution*, Invent. Math. 224 (2021), 445–486, https://arxiv.org/abs/1904.10448
* T. Hutchcroft, *Critical percolation on any quasi-transitive graph of exponential growth has no infinite clusters*, C. R. Math. Acad. Sci. Paris 354 (2016), 944–947, https://arxiv.org/abs/1605.05301
* R. Lyons, Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016, and the online edition, https://rdlyons.pages.iu.edu/prbtree/
* R. Lyons, Y. Peres, O. Schramm, *Minimal spanning forests*, Ann. Probab. 34 (2006), 1665–1692, https://arxiv.org/abs/math/0412263
* M. Salvatori, *On the norms of group-invariant transition operators on graphs*, J. Theoret. Probab. 5 (1992), 563–576.
* P. M. Soardi, W. Woess, *Amenability, unimodularity, and the spectral radius of random walks on infinite graphs*, Math. Z. 205 (1990), 471–486.
* Á. Timár, *Percolation on nonunimodular transitive graphs*, Ann. Probab. 34 (2006), 2344–2364.
