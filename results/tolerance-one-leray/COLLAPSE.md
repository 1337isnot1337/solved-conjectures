# Two cases of the collapsibility conjecture for tolerance complexes

This is a second, independent part of the package. It does not use the [main proof](PROOF.md).

Kim and Lew also conjectured (Conjecture 1.4 of [KL]) that $`T_t(K)`$ is $`(\eta(d+1,t+1)-1)`$-collapsible for every $`d`$-collapsible complex $`K`$, where $`\eta`$ is the Erdős–Gallai number. For $`d=1`$ the number is $`2t+1`$. Selvaraja proved this case for $`t\le3`$, for complexes of dimension at most 4, and for a class of chordal graphs that contains all interval graphs and split graphs (Theorem 1.3 and Table 1 of [S]). For $`(d,t)=(2,1)`$ the number is 5. Here both cases are proved in full.

**Theorem A.** If $`K`$ is 1-collapsible, then $`T_t(K)`$ is $`(2t+1)`$-collapsible for every $`t\ge0`$.

**Theorem B.** If $`K`$ is 2-collapsible, then $`T_1(K)`$ is 5-collapsible.

Both numbers are best possible, by the examples in [KL].

## Conventions

A complex on a finite set $`V`$ is a family of subsets closed under taking subsets. It may be void, and points of $`V`$ need not be vertices. This matters because $`T_t(K)=\{F\subseteq V:F\setminus C\in K\text{ for some }C\subseteq F,\ |C|\le t\}`$ depends on $`V`$. For $`\alpha\subseteq\beta`$ let $`[\alpha,\beta]=\{\rho:\alpha\subseteq\rho\subseteq\beta\}`$. If the faces of a complex that contain a face $`\alpha`$ are exactly the sets in $`[\alpha,\beta]`$, and $`|\alpha|\le e`$, then removing them is an *elementary $`e`$-collapse*. A complex is $`e`$-collapsible if a sequence of such steps leads to the void complex. A nonvoid complex whose faces have at most $`e`$ elements is $`e`$-collapsible: remove maximal faces one by one.

For a graph $`G`$ let $`\mathrm{Cl}(G)`$ be the complex of its cliques, including $`\emptyset`$. We use two known facts.

* (F1) A nonvoid complex is 1-collapsible if and only if it is 1-Leray, and if and only if it is $`\mathrm{Cl}(G)`$ for a chordal graph $`G`$ on its vertices (Wegner, see [S, Lemma 5.1]).
* (F2) A nonempty chordal graph has a vertex whose neighbours form a clique (a *simplicial* vertex). Induced subgraphs of chordal graphs are chordal.

## Proof of Theorem A

Let $`H`$ be a chordal graph whose vertices are some of the points of $`V`$, and let $`K=\mathrm{Cl}(H)`$, as a complex on $`V`$. We show by induction on the number of vertices of $`H`$ that $`T_t(K)`$ is $`(2t+1)`$-collapsible. The void complex $`K`$ is trivial. If $`H`$ has no vertices, then $`K=\{\emptyset\}`$, the faces of $`T_t(K)`$ have at most $`t`$ elements, and we are done.

Otherwise let $`v`$ be a simplicial vertex of $`H`$ and $`N`$ the set of its neighbours. Let $`K'=\mathrm{Cl}(H-v)`$, still as a complex on $`V`$. By induction it is enough to reduce $`T_t(K)`$ to $`T_t(K')`$ by elementary $`(2t+1)`$-collapses.

**Step 1, the faces to be removed.** For $`F\subseteq V`$ with $`v\in F`$ write $`F=\{v\}\cup M\cup\nu`$ with $`\nu\subseteq N`$ and $`M\cap(N\cup v)=\emptyset`$. *The faces of $`T_t(K)`$ that are not in $`T_t(K')`$ are the sets $`F`$ of this form with $`|M|=t`$ and the following property.*

> (H) For every $`B\subseteq M`$ that is a clique of $`H`$, at least $`|B|`$ elements of $`\nu`$ are not adjacent to some member of $`B`$.

To see this, let $`F\in T_t(K)\setminus T_t(K')`$, and let $`C\subseteq F`$ with $`|C|\le t`$ and $`F\setminus C\in K`$. Then $`F\setminus C\notin K'`$, so $`v\in F\setminus C`$. As $`F\setminus C`$ is a clique, it lies in $`N\cup v`$, so $`M\subseteq C`$ and $`|M|\le t`$. Conversely, every $`F`$ of the above form with $`|M|\le t`$ is in $`T_t(K)`$ because $`F\setminus M=\{v\}\cup\nu`$ is a clique.

Let $`|M|\le t`$. No set that contains $`v`$ is in $`K'`$. So $`F\in T_t(K')`$ if and only if there is $`C'\subseteq M\cup\nu`$ with $`|C'|\le t-1`$ such that $`(M\cup\nu)\setminus C'`$ is a clique of $`H-v`$. If $`|M|\le t-1`$, take $`C'=M`$. So let $`|M|=t`$. Write $`(M\cup\nu)\setminus C'=B\cup\nu'`$ with $`B\subseteq M`$ and $`\nu'\subseteq\nu`$. Then $`|C'|=t-|B|+|\nu\setminus\nu'|`$. For a given clique $`B`$ the largest possible $`\nu'`$ consists of all elements of $`\nu`$ that are adjacent to all members of $`B`$, since $`N`$ is a clique. So $`F\notin T_t(K')`$ if and only if for every clique $`B\subseteq M`$ the number of elements of $`\nu`$ that are not adjacent to some member of $`B`$ is at least $`|B|`$. This is (H).

**Step 2, matchings.** Fix $`M`$ with $`|M|=t`$. Let $`\mathcal N`$ be the family of all $`\nu\subseteq N`$ with (H). For a clique $`B\subseteq M`$ and $`\alpha\subseteq N`$ say that $`\alpha`$ *serves* $`B`$ if there is an injective map $`f:B\to\alpha`$ such that $`b`$ and $`f(b)`$ are not adjacent for every $`b\in B`$. Subsets of cliques are cliques. So by Hall's theorem $`\nu\in\mathcal N`$ if and only if $`\nu`$ serves every clique $`B\subseteq M`$.

Let $`w_1,\dots,w_s`$ be the vertices of $`H`$ in $`M`$, so $`s\le t`$. By (F2) they can be ordered in such a way that, for every $`i`$, the set $`Q_i`$ of all neighbours of $`w_i`$ among $`w_1,\dots,w_{i-1}`$ is a clique. Then $`B_i=Q_i\cup\{w_i\}`$ is a clique. Every nonempty clique $`B\subseteq M`$ is contained in $`B_i`$, where $`w_i`$ is its last member. Hence $`\nu\in\mathcal N`$ if and only if $`\nu`$ serves $`B_1,\dots,B_s`$.

*Exchange.* Suppose that $`\alpha\subseteq\nu\subseteq N`$, that $`\alpha`$ serves $`B_1,\dots,B_{i-1}`$ and that $`\nu`$ serves $`B_i`$. Then $`\alpha`$ serves $`B_i`$, or there is $`x\in\nu\setminus\alpha`$ such that $`\alpha\cup x`$ serves $`B_i`$. Indeed, $`Q_i`$ is empty or contained in one of $`B_1,\dots,B_{i-1}`$. So there are a matching $`\mu_1`$ of $`Q_i`$ into $`\alpha`$ and a matching $`\mu_2`$ of $`B_i`$ into $`\nu`$, both along non-adjacent pairs. Start at $`w_i`$ and follow edges of $`\mu_2`$ and $`\mu_1`$ in turn. The path cannot stop at an element of $`B_i`$, because $`\mu_2`$ covers $`B_i`$, and it does not return to $`w_i`$, because $`\mu_1`$ does not cover $`w_i`$. So it stops at some $`x\in\nu`$ that $`\mu_1`$ does not cover. All other elements of $`N`$ on the path are covered by $`\mu_1`$, so they are in $`\alpha`$. Exchanging the edges along the path gives a matching of $`B_i`$ into $`\alpha\cup x`$.

**Step 3, a partition of $`\mathcal N`$ into intervals.** Fix a linear order of $`N`$. For $`\nu\in\mathcal N`$ define $`\alpha_0=\emptyset`$ and, for $`i=1,\dots,s`$:

* if $`\alpha_{i-1}`$ serves $`B_i`$, let $`\alpha_i=\alpha_{i-1}`$,
* otherwise let $`\alpha_i=\alpha_{i-1}\cup x_i`$, where $`x_i`$ is the first element of $`\nu\cap W_i`$ and $`W_i=\{x\in N:\alpha_{i-1}\cup x\text{ serves }B_i\}`$.

By the exchange property this is possible, and $`\alpha_i`$ serves $`B_1,\dots,B_i`$. Let $`\alpha(\nu)=\alpha_s`$. Then $`\alpha(\nu)\subseteq\nu`$, $`\alpha(\nu)\in\mathcal N`$ and $`|\alpha(\nu)|\le s\le t`$.

The set $`W_i`$ and the choice between the two cases depend only on $`\alpha_{i-1}`$. Let $`\nu,\nu'\in\mathcal N`$ and $`\alpha(\nu)\subseteq\nu'`$. Suppose that the two procedures differ, and let $`i`$ be the first step at which they do. Then both add an element at this step, $`x_i`$ for $`\nu`$ and $`x'_i`$ for $`\nu'`$. Since $`x_i\in\alpha(\nu)\cap W_i\subseteq\nu'\cap W_i`$, we have $`x'_i\lt x_i`$. This has two consequences.

1. If $`\alpha(\nu)=\alpha(\nu')`$, then the two procedures agree. Otherwise the argument could be used in both directions. So the set $`\alpha=\alpha(\nu)`$ determines all the steps. The sets $`\nu'\in\mathcal N`$ with $`\alpha(\nu')=\alpha`$ are exactly those sets with $`\alpha\subseteq\nu'\subseteq N`$ that contain no element of $`W_i`$ smaller than $`x_i`$, for every step $`i`$ that adds an element. (Such a set is in $`\mathcal N`$ because $`\alpha`$ is.) As $`\alpha`$ is one of them, they form an interval $`[\alpha,\beta]`$.
2. Order the sets $`\alpha(\nu)`$, $`\nu\in\mathcal N`$, by the element added at the first step at which the procedures differ. This is a lexicographic order. If $`\alpha`$ is one of these sets and $`\alpha\subseteq\nu'\in\mathcal N`$, then $`\alpha(\nu')=\alpha`$ or $`\alpha(\nu')`$ comes before $`\alpha`$.

**Step 4, the collapses.** Treat the sets $`M`$ with $`|M|=t`$ and $`M\cap(N\cup v)=\emptyset`$ one after another. For a given $`M`$ go through the sets $`\alpha`$ of Step 3 in increasing order, and remove all remaining faces that contain $`\{v\}\cup M\cup\alpha`$. Let $`F`$ be a face of $`T_t(K)`$ that contains $`\{v\}\cup M\cup\alpha`$. By Step 1 the set $`\{v\}\cup M\cup\alpha`$ is not in $`T_t(K')`$, so $`F`$ is not in $`T_t(K')`$ either. By Step 1 again, $`F=\{v\}\cup M'\cup\nu`$ with $`|M'|=t`$. Hence $`M'=M`$, $`\alpha\subseteq\nu`$ and $`\nu\in\mathcal N`$. In particular the steps for different $`M`$ do not affect each other. By the second consequence, the remaining faces $`F`$ of this kind have $`\alpha(\nu)=\alpha`$. Conversely, a face with $`\alpha(\nu)=\alpha`$ was not removed at an earlier set $`\alpha''`$. Otherwise $`\alpha''\subseteq\nu`$, and $`\alpha(\nu)`$ would be equal to $`\alpha''`$ or come before it. By the first, they are the sets in $`[\{v\}\cup M\cup\alpha,\{v\}\cup M\cup\beta]`$. So this is an elementary collapse at a face with $`1+t+|\alpha|\le2t+1`$ elements. At the end exactly the sets described in Step 1 have been removed, and $`T_t(K')`$ remains. $`\square`$

## Proof of Theorem B

**Lemma.** Let $`G`$ be a chordal graph whose vertices are some of the points of a finite set $`W`$. Then the full simplex $`2^W`$ can be reduced to $`\mathrm{Cl}(G)`$ by elementary 2-collapses.

*Proof.* First remove, for each point $`w\in W`$ that is not a vertex of $`G`$, all faces that contain $`w`$. These are elementary 1-collapses, and the full simplex on the vertices of $`G`$ remains. Let $`v_1,\dots,v_n`$ be the vertices of $`G`$ in an order such that the neighbours of $`v_i`$ among $`v_{i+1},\dots,v_n`$ form a clique. For $`i=1,\dots,n`$ go through all $`w\in\{v_{i+1},\dots,v_n\}`$ that are not adjacent to $`v_i`$, and remove all faces that contain $`\{v_i,w\}`$. We claim that each of these steps is an elementary 2-collapse. A remaining face $`\rho`$ that contains $`v_i`$ and $`w`$ contains no $`v_j`$ with $`j\lt i`$. Otherwise $`v_i`$ and $`w`$ would be later neighbours of $`v_j`$, for the smallest such $`j`$, because the pairs of $`v_j`$ with later points that are not adjacent to it have been removed. Then they would be adjacent. So $`\rho`$ is contained in $`\{v_i,\dots,v_n\}`$ without the points $`w'`$ that were treated before $`w`$ in round $`i`$, and all sets between $`\{v_i,w\}`$ and this set are still present. At the end the sets that contain a non-adjacent pair have been removed. $`\square`$

Let $`K`$ be 2-collapsible. We use induction along a sequence of elementary 2-collapses that leads from $`K`$ to the void complex. Let the first step remove $`[\sigma,\tau]`$ with $`|\sigma|\le2`$, and let $`K'`$ be the result. It is enough to reduce $`T_1(K)`$ to $`T_1(K')`$ by elementary 5-collapses.

If $`\sigma=\emptyset`$, then $`K=2^\tau`$ and $`K'`$ is void. The faces of $`T_1(K)`$ are the sets with at most one point outside $`\tau`$. Remove all faces that contain $`z`$, for each $`z\in V\setminus\tau`$, and then all subsets of $`\tau`$. These are elementary 1-collapses and a 0-collapse.

Let $`\sigma\ne\emptyset`$ and $`U=\tau\setminus\sigma`$. *The faces of $`T_1(K)`$ that are not in $`T_1(K')`$ are the sets $`F=\sigma\cup\{z\}\cup\nu`$ with $`z\in V\setminus\tau`$, $`\nu\subseteq U`$ and $`\nu\notin Z_z`$, where*

```math
Z_z=\bigcup_{s\in\sigma}\{\nu\subseteq U:\ (\sigma\setminus s)\cup\{z\}\cup\nu\in K\}.
```

Indeed, let $`F`$ be such a face. If $`F\in K`$, then $`F\in[\sigma,\tau]`$, and $`F\setminus s\in K'`$ for $`s\in\sigma`$, a contradiction. So $`F\setminus z\in K`$ for some $`z\in F`$, and $`F\setminus z\notin K'`$. Hence $`F\setminus z\in[\sigma,\tau]`$, and $`z\notin\tau`$ because $`F\notin K`$. So $`F`$ has the form $`\sigma\cup\{z\}\cup\nu`$. Conversely, each such $`F`$ is in $`T_1(K)`$. It is in $`T_1(K')`$ if and only if $`F\setminus y\in K'`$ for some $`y\in F`$, since $`F\supseteq\sigma`$ is not in $`K'`$. For the same reason $`y\in\sigma`$. And $`F\setminus s`$ is in $`K'`$ if and only if it is in $`K`$, since it does not contain $`\sigma`$.

**Faces above a removed face.** Let $`z\in V\setminus\tau`$, $`\nu\subseteq U`$ and $`\nu\notin Z_z`$, and let $`F\in T_1(K)`$ contain $`\sigma\cup\{z\}\cup\nu`$. Then $`F\notin K`$, because every face of $`K`$ that contains $`\sigma`$ is a subset of $`\tau`$. So $`F\setminus y\in K`$ for some $`y\in F`$. For the same reason $`F\setminus y`$ does not contain both $`\sigma`$ and $`z`$. If $`y=s\in\sigma`$, then $`(\sigma\setminus s)\cup\{z\}\cup\nu\subseteq F\setminus s\in K`$ and $`\nu\in Z_z`$, a contradiction. So $`y=z`$ and $`F\setminus z\in[\sigma,\tau]`$. Hence $`F=\sigma\cup\{z\}\cup\nu'`$ with $`\nu\subseteq\nu'\subseteq U`$.

Therefore the points $`z`$ can be treated one after another. Suppose that, for a given $`z`$, the full simplex $`2^U`$ can be reduced to $`Z_z`$ by elementary 2-collapses. If one of them removes $`[\alpha,\beta]`$, then we remove $`[\sigma\cup z\cup\alpha,\sigma\cup z\cup\beta]`$. This is an elementary collapse at a face with at most $`2+1+2=5`$ elements. At the end $`T_1(K')`$ remains.

**The complexes $`Z_z`$.** By the lemma it remains to show that $`Z_z`$ is void or $`\mathrm{Cl}(G')`$ for a chordal graph $`G'`$ with vertices in $`U`$. (If $`Z_z`$ is void, remove $`[\emptyset,U]`$.) Let $`\Lambda=\{\rho\subseteq\tau:\rho\cup z\in K\}`$. If $`\Lambda`$ is void, so is $`Z_z`$. Let $`\Lambda`$ be nonvoid. For nonempty $`Y\subseteq\tau`$ the induced complex $`K[Y\cup z]`$ is the union of the full simplex $`2^Y`$ and the cone with apex $`z`$ over $`\Lambda[Y]`$. These two are contractible and meet in $`\Lambda[Y]`$. So $`\tilde H_j(\Lambda[Y])\cong\tilde H_{j+1}(K[Y\cup z])`$, which is zero for $`j\ge1`$ because the 2-collapsible complex $`K`$ is 2-Leray. Thus $`\Lambda`$ is 1-Leray, and by (F1) $`\Lambda=\mathrm{Cl}(G)`$ for a chordal graph $`G`$ with vertices in $`\tau`$. Moreover $`\sigma\notin\Lambda`$.

*One point.* If $`\sigma=\{a\}`$, then $`Z_z`$ consists of the faces of $`\Lambda`$ inside $`U`$. So $`Z_z=\mathrm{Cl}(G[U])`$.

*Two points.* Let $`\sigma=\{a,b\}`$. Then $`Z_z=\{\nu\subseteq U:\nu\cup a\in\Lambda\text{ or }\nu\cup b\in\Lambda\}`$. The points $`a,b`$ are not adjacent in $`G`$. Let $`N_a`$ and $`N_b`$ be their sets of neighbours in $`G`$, which are subsets of $`U`$. If neither $`a`$ nor $`b`$ is a vertex of $`G`$, then $`Z_z`$ is void. If only $`a`$ is, then $`Z_z=\mathrm{Cl}(G[N_a])`$, and similarly for $`b`$. Let both be vertices of $`G`$. The set $`N_a\cap N_b`$ is a clique, since two non-adjacent points $`x,y`$ in it would give the induced cycle $`a,x,b,y`$ of length 4. Let $`G'`$ be the graph with the vertex set $`N_a\cup N_b`$ whose edges are the edges of $`G[N_a]`$ and of $`G[N_b]`$. It has no edges between $`N_a\setminus N_b`$ and $`N_b\setminus N_a`$. So every clique of $`G'`$ lies in $`N_a`$ or in $`N_b`$, and $`Z_z=\mathrm{Cl}(G[N_a])\cup\mathrm{Cl}(G[N_b])=\mathrm{Cl}(G')`$. An induced cycle of $`G'`$ of length at least 4 does not lie in $`N_a`$ or in $`N_b`$. So it contains points of $`N_a\setminus N_b`$ and of $`N_b\setminus N_a`$, and between them on both sides a point of $`N_a\cap N_b`$. These two points of the cycle are not neighbours on the cycle, but they are adjacent in $`G'`$, a contradiction. So $`G'`$ is chordal. $`\square`$

## References

* [KL] M. Kim and A. Lew, *Leray numbers of tolerance complexes*, https://arxiv.org/abs/2109.03030 .
* [S] S. Selvaraja, *Tolerance complexes of chordal graphs and squarefree symbolic powers*, https://arxiv.org/abs/2611.14384 .
