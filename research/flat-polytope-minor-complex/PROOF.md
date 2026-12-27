# Flat polytopes and minor complexes of lattices

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

## 0. Statements

The definitions are those of William Gustafson's [dissertation](https://www.ms.uky.edu/~readdy/Gustafson_dissertation.pdf) ([record](https://doi.org/10.13023/etd.2023.091)) and of his paper [*Lattice minors and Eulerian posets*](https://arxiv.org/abs/2205.01200).

A *generator-enriched lattice* $`(L,G)`$ is a finite lattice $`L`$ with a set $`G\subseteq L\setminus\{\hat0\}`$ whose joins give all of $`L`$. It is *minimally generated* if $`G`$ is the set $`\mathrm{irr}(L)`$ of join-irreducible elements. A *minor* is obtained by deleting and contracting generators. The minors and one extra bottom element $`\emptyset`$ form the *minor poset* $`M(L,G)`$. It is the face poset of a regular CW sphere $`\Gamma(L,G)`$ of dimension $`|G|-1`$, together with a top element (Gustafson). For $`G=\{g_1,\dots,g_n\}`$ the *flat polytope* is

```math
P(L,G)=\mathrm{conv}\{v_\ell:\ell\in L\},\qquad v_\ell=\sum_{g_i\le\ell}e_i\in\mathbb R^n .
```

**Conjecture 6.2.2 of the dissertation.** For any generator-enriched lattice $`(L,G)`$ the boundary complex of $`P(L,G)`$ subdivides $`\Gamma(L,G)`$. That is, there is a realization of $`\Gamma(L,G)`$ such that the closed cells are each a union of faces of $`P(L,G)`$.

**Theorem 3.** The conjecture is false for these two lattices.

* $`L_1=\{\hat0\lt a\lt b,c\lt\hat1\}`$ with $`G=\{a,b,c,\hat1\}`$, that is, all four nonzero elements.
* $`L_2=\{\hat0\lt a\lt b,c,d\lt\hat1\}`$ with $`G=\{a,b,c,d\}=\mathrm{irr}(L_2)`$. This lattice is modular and minimally generated.

In both cases no convex polytope with exactly $`|L|`$ vertices has a boundary complex that subdivides $`\Gamma(L,G)`$.

**Theorem 4.** The conjecture is true for $`(L,\mathrm{irr}(L))`$ when $`L`$ is distributive.

**Question after Proposition 6.8 of the paper.** Is there an $`(L,G)`$ with $`G=L\setminus\{\hat0\}`$ and a coatom $`c`$ for which the $`\mathbf{cd}`$-index of the interval $`[\langle\hat1|c\rangle,(L,G)]`$ of $`M(L,G)`$ is not bounded below by that of the Boolean algebra of rank $`|G|-1`$? Here $`\langle H|z\rangle`$ is the minor with bottom $`z`$ and generators $`H`$.

**Theorem 5.** Yes. Let $`k\gt l\ge1`$ and let $`L_{k,l}`$ consist of $`\hat0`$, atoms $`a_1,\dots,a_k`$, an element $`w`$ above all of them, coatoms $`c_1,\dots,c_l`$ above $`w`$, and $`\hat1`$. With $`G=L_{k,l}\setminus\{\hat0\}`$, every coatom $`c`$ of $`L_{k,l}`$ has this property.

The smallest case is $`L_{2,1}`$, with five generators.

## 1. The cells

For $`m\in L`$ let $`U_m=\{m\vee g:g\in G\}\setminus\{m\}`$.

**Lemma 1.** The minors of $`(L,G)`$ are the pairs $`(m,H)`$ with $`m\in L`$ and $`H\subseteq U_m`$, where $`m`$ is the bottom and $`H`$ the set of generators. The minors of $`(m,H)`$ are the pairs $`(m',H')`$ with $`m'=m\vee\bigvee S`$ for some $`S\subseteq H`$ and $`H'\subseteq\{m'\vee h:h\in H\}\setminus\{m'\}`$.

*Proof.* Contracting $`S`$ in $`(m,H)`$ gives the bottom $`m'`$ and the generators $`\{m'\vee h:h\in H\}\setminus\{m'\}`$, and deletion then leaves any subset. So all pairs of the second sentence are minors of $`(m,H)`$. They are closed under further deletion and contraction, because $`m''\vee(m'\vee h)=m''\vee h`$ when $`m''\ge m'`$. This proves the second sentence. The first is the case $`(m,H)=(\hat0,G)`$, since every $`m`$ is the join of the generators below it. ∎

The cell $`(m,H)`$ has dimension $`|H|`$. In low dimension this gives the following description of $`\Gamma(L,G)`$.

* The 0-cells are the elements of $`L`$.
* The 1-cells are the pairs $`(m,\{p\})`$ with $`p\in U_m`$. Such a cell has ends $`m`$ and $`p`$, and we call $`m`$ and $`p`$ *adjacent*. As $`m\lt p`$, two different 1-cells have different pairs of ends.
* Let $`p,q\in U_m`$ be incomparable and $`j=p\vee q`$. The 2-cell $`(m,\{p,q\})`$ has the four vertices $`m,p,j,q`$, and its boundary is the 4-cycle $`m,p,j,q`$. We call it a *quadrilateral*.
* If $`p\lt q`$ in $`U_m`$, the 2-cell $`(m,\{p,q\})`$ is a triangle with vertices $`m,p,q`$.

## 2. The counting argument

**Lemma 2.** Let $`|G|\ge3`$, let $`P`$ be a convex polytope with exactly $`|L|`$ vertices, and suppose that $`\Gamma(L,G)`$ is realized on the boundary of $`P`$ so that every closed cell is a union of faces of $`P`$. Then one can choose for each quadrilateral $`(m,\{p,q\})`$ one of the pairs $`\{p,q\}`$ and $`\{m,p\vee q\}`$ so that all chosen pairs are different and none of them is adjacent. In particular there are at most as many quadrilaterals as non-adjacent pairs of elements of $`L`$.

*Proof.* A closed 0-cell is a single point and a union of faces, so it is a vertex of $`P`$. There are $`|L|`$ of them, so every vertex of $`P`$ is a 0-cell. Hence the open cells of positive dimension contain no vertex of $`P`$.

*1-cells.* A closed 1-cell is an arc and a union of faces of $`P`$, which must have dimension at most 1. So it is a union of edges of $`P`$. The only vertices of $`P`$ on it are its two ends, so it is a single edge of $`P`$.

*Quadrilaterals.* Let $`D`$ be the closed cell of a quadrilateral $`(m,\{p,q\})`$, let $`U`$ be its open cell and $`j=p\vee q`$. Every point of $`D`$ lies in the relative interior of exactly one face of $`P`$, and this face is contained in $`D`$ and has dimension at most 2. The vertices of $`P`$ in $`D`$ are $`m,p,j,q`$. The boundary of $`D`$ is made of the four edges of $`P`$ along the cycle $`m,p,j,q`$.

Case A: some edge $`e\subseteq D`$ of $`P`$ has a relative interior point in $`U`$. Different edges have disjoint relative interiors, so $`e`$ is none of the four boundary edges and its whole relative interior lies in $`U`$. A polytope has at most one edge between two vertices, so the ends of $`e`$ are not neighbours on the 4-cycle. They are $`\{p,q\}`$ or $`\{m,j\}`$. Choose this pair. It is not adjacent, since otherwise $`e`$ would be a closed 1-cell and its interior would not meet $`U`$.

Case B: there is no such edge. Then $`U`$ is a disjoint union of nonempty sets $`U\cap\mathrm{relint}\,F`$ over 2-faces $`F\subseteq D`$ of $`P`$, and each of them is open in $`U`$. As $`U`$ is connected, there is only one $`F`$, and $`D=F`$. So $`F`$ is a convex quadrilateral with boundary cycle $`m,p,j,q`$. Then $`P`$ has no edge between $`p`$ and $`q`$, because such an edge would lie in $`F`$ and would be an edge of $`F`$. So $`p`$ and $`q`$ are not adjacent. Choose $`\{p,q\}`$.

*The chosen pairs are different.* Suppose that two different quadrilaterals choose the same pair $`\{u,v\}`$. If both are in case A, the interior of the edge $`uv`$ of $`P`$ lies in two different open cells, which are disjoint. If one is in case A and the other in case B, then $`uv`$ is and is not an edge of $`P`$. If both are in case B, two different 2-faces of $`P`$ contain $`u`$ and $`v`$. Their intersection is a common proper face containing $`u`$ and $`v`$, so it is an edge between them, which does not exist. All cases are impossible. ∎

**Proof of Theorem 3.** The points $`v_\ell`$ are different, because $`\ell`$ is the join of the generators below it. They are vectors with entries 0 and 1, so each of them is a vertex of $`P(L,G)`$. Hence $`P(L,G)`$ has exactly $`|L|`$ vertices and Lemma 2 applies to it.

For $`L_1`$ we have $`U_{\hat0}=\{a,b,c,\hat1\}`$, $`U_a=\{b,c,\hat1\}`$ and $`U_b=U_c=\{\hat1\}`$. So all pairs of elements are adjacent except $`\{b,c\}`$. There are two quadrilaterals, $`(\hat0,\{b,c\})`$ and $`(a,\{b,c\})`$. Two quadrilaterals cannot choose different pairs from one.

For $`L_2`$ we have $`U_{\hat0}=\{a,b,c,d\}`$, $`U_a=\{b,c,d\}`$ and $`U_b=U_c=U_d=\{\hat1\}`$. The non-adjacent pairs are $`\{b,c\},\{b,d\},\{c,d\},\{\hat0,\hat1\},\{a,\hat1\}`$. There are six quadrilaterals, $`(\hat0,\{x,y\})`$ and $`(a,\{x,y\})`$ for each pair $`\{x,y\}`$ from $`b,c,d`$. Six quadrilaterals cannot choose different pairs from five. ∎

**Remarks.**

1. The same count works for $`\hat0\lt a\lt b_1,\dots,b_k\lt\hat1`$ with its $`k+1`$ join-irreducible elements and $`k\ge3`$. It has $`k(k-1)`$ quadrilaterals and $`k(k-1)/2+2`$ non-adjacent pairs. So there are minimally generated counterexamples with every number of generators from four on.
2. The dissertation states that the conjecture holds for three generators. Up to isomorphism there are 138 generator-enriched lattices with four generators, and Lemma 2 excludes only $`L_1`$ and $`L_2`$ among them. This is a computer count. It does not show that the conjecture holds for the other 136.
3. Lemma 2 gives nothing for a geometric lattice whose generators are its atoms. There $`p`$ and $`q`$ cover $`m=p\wedge q`$, so the pairs $`\{p,q\}`$ of different quadrilaterals are different, and none is adjacent. We do not decide the conjecture for geometric lattices.

## 3. Distributive lattices

Let $`L`$ be distributive and $`E=\mathrm{irr}(L)`$ with the order of $`L`$. By Birkhoff's theorem the elements of $`L`$ are the down-sets $`I`$ of $`E`$, joins are unions, and $`g\in E`$ corresponds to $`{\downarrow}g`$. Then $`v_I`$ is the indicator vector of $`I`$, and $`P(L,E)`$ is the order polytope (Stanley; noted in the dissertation)

```math
O=\{x\in[0,1]^E:\ x_g\ge x_h\ \text{whenever}\ g\le h\}.
```

For $`g\notin I`$ the sets $`I\cup{\downarrow}g`$ are different for different $`g`$, so $`U_I`$ can be identified with $`E\setminus I`$. By Lemma 1 the minors are the pairs $`(I,H)`$ with $`I`$ a down-set and $`H\subseteq E\setminus I`$. Moreover $`(I',H')\le(I,H)`$ means that $`I'=I\cup{\downarrow}S`$ for some $`S\subseteq H`$ and $`H'\subseteq H\setminus I'`$.

For $`x\in O`$ let

```math
I(x)=\{g:x_g=1\},\qquad H(x)=\{h\notin I(x):\ x_h\gt0\ \text{and}\ x_h\gt x_{h'}\ \text{for all}\ h'\gt h\}.
```

For a minor $`(I,H)`$ let $`C^\circ(I,H)=\{x\in O:I(x)=I,\ H(x)=H\}`$. Let $`C(I,H)`$ be the set of all $`x\in O`$ with $`x_g=1`$ for $`g\in I`$ and

```math
x_g=\max(\{0\}\cup\{x_h:h\in H,\ h\ge g\})\qquad\text{for } g\in E\setminus I. \tag{1}
```

In (1) the inequality $`\ge`$ holds for every $`x\in O`$. The sets $`C^\circ(I,H)`$ are disjoint and cover $`O`$.

**Step 1.** *$`C(I,H)`$ is the union of the sets $`C^\circ(I',H')`$ with $`(I',H')\le(I,H)`$.*

Let $`x\in C(I,H)`$. By (1), $`I(x)=I\cup{\downarrow}S`$ with $`S=\{h\in H:x_h=1\}`$. Let $`g\in H(x)`$. Then $`g\notin I`$ and $`x_g\gt0`$, so by (1) $`x_g=x_h`$ for some $`h\in H`$ with $`h\ge g`$. The definition of $`H(x)`$ forces $`h=g`$. So $`H(x)\subseteq H\setminus I(x)`$ and $`(I(x),H(x))\le(I,H)`$.

Conversely let $`x\in O`$ with $`I(x)=I\cup{\downarrow}S`$, $`S\subseteq H`$ and $`H(x)\subseteq H`$. Then $`x=1`$ on $`I`$. Let $`g\in E\setminus I`$. If $`x_g=1`$, then $`g\le s`$ for some $`s\in S`$, and $`x_s=1`$. If $`0\lt x_g\lt1`$, take a maximal element $`h`$ of $`\{h\ge g:x_h=x_g\}`$. Then $`h\in H(x)\subseteq H`$ and $`x_h=x_g`$. In both cases, and trivially for $`x_g=0`$, (1) holds.

**Step 2.** *Restriction to the coordinates in $`H`$ maps $`C(I,H)`$ homeomorphically onto the order polytope $`O(H)`$ of the poset $`H`$, and $`C^\circ(I,H)`$ onto its interior.*

By (1), $`x\in C(I,H)`$ is determined by its restriction $`y`$ to $`H`$, and depends continuously on it. Conversely, each $`y\in O(H)`$ defines by (1), and $`x=1`$ on $`I`$, a point $`x\in O`$ that restricts to $`y`$: the maximum in (1) does not increase when $`g`$ increases, $`I`$ is a down-set, and for $`g\in H`$ the maximum is $`y_g`$. Finally, $`I(x)=I`$ holds exactly if $`y_h\lt1`$ for all $`h\in H`$. If so, then $`H(x)\subseteq H`$, with equality exactly if $`y_h\gt0`$ for all $`h`$ and $`y_h\gt y_{h'}`$ for all $`h\lt h'`$ in $`H`$, again by (1). These strict inequalities describe the interior of $`O(H)`$.

By Steps 1 and 2 the sets $`C(I,H)`$ are the closed cells of a regular CW decomposition of $`O`$. Its closure order is the order of minors. The cell of $`(\emptyset,E)`$ is $`O`$ itself, so the other cells decompose the boundary of $`O`$. A regular CW complex is determined up to homeomorphism by its face poset, so this is a realization of $`\Gamma(L,E)`$ on the boundary of $`P(L,E)`$.

**Step 3.** *Each $`C(I,H)`$ is a union of faces of $`O`$.*

Let $`x\in C(I,H)`$, let $`F`$ be the smallest face of $`O`$ that contains $`x`$, and let $`z\in F`$. The polytope $`O`$ is given by the inequalities $`x_g\le1`$, $`x_g\ge0`$ and $`x_g\ge x_h`$ for $`g\le h`$. An inequality that is an equality at $`x`$ is an equality on all of $`F`$. So $`z=1`$ on $`I`$. Let $`g\in E\setminus I`$. If $`x_g=0`$, then $`z_g=0`$, and (1) holds for $`z`$ because its right side is at most $`z_g`$ and at least 0. If $`x_g\gt0`$, then $`x_g=x_h`$ for some $`h\in H`$ with $`h\ge g`$, so $`z_g=z_h`$, and (1) holds for $`z`$ at $`g`$. Hence $`F\subseteq C(I,H)`$. This proves Theorem 4. ∎

## 4. The interval question

**Proof of Theorem 5.** Let $`L=L_{k,l}`$, so $`n=|G|=k+l+2`$. Let $`c`$ be a coatom and $`I=[\langle\hat1|c\rangle,(L,G)]`$. The rank of a minor $`(m,H)`$ in $`M(L,G)`$ is $`|H|+1`$. So $`I`$ has rank $`n-1`$, and its elements of corank $`l`$ are the minors $`(m,H)`$ with $`|H|=n-l=k+2`$ that have $`(c,\{\hat1\})`$ as a minor.

Suppose first that $`m\ne\hat0`$. Since $`G=L\setminus\{\hat0\}`$, the set $`U_m`$ consists of the elements above $`m`$. These are among $`w`$, the $`l`$ coatoms and $`\hat1`$. So $`|H|\le l+2\lt k+2`$, which is excluded.

So $`m=\hat0`$ and $`H=G\setminus D`$ with $`|D|=l`$. By Lemma 1, $`(c,\{\hat1\})`$ is a minor of $`(\hat0,H)`$ if and only if $`c`$ is a join of elements of $`H`$ and $`c\vee h=\hat1`$ for some $`h\in H`$. The elements below $`c`$ are all at most $`w`$, so the first condition means $`c\in H`$. The elements $`h`$ with $`c\vee h=\hat1`$ are the other $`l-1`$ coatoms and $`\hat1`$. These are $`l`$ elements, so the second condition fails only if $`D`$ is exactly this set. Hence $`D`$ can be any $`l`$-subset of the $`(n-1)`$-set $`G\setminus\{c\}`$ except one, and $`I`$ has exactly

```math
\binom{n-1}{l}-1
```

elements of corank $`l`$. The Boolean algebra of rank $`n-1`$ has $`\binom{n-1}{l}`$. If the $`\mathbf{cd}`$-index of one Eulerian poset is coefficientwise at least that of another of the same rank, then the same holds for the flag $`f`$-vectors, and in particular for the numbers of elements of each rank. So the $`\mathbf{cd}`$-index of $`I`$ is not bounded below by that of the Boolean algebra. ∎

**Examples.** For $`L_{2,1}`$ the interval has $`\mathbf{cd}`$-index $`c^3+cd+2dc`$, and the Boolean algebra of rank 4 has $`c^3+2cd+2dc`$. A computer check shows that no example has fewer than five generators. For $`L_{3,2}`$, with two coatoms and seven generators, the coefficients of $`ccdc`$ and $`cdd`$ are 8 and 11, and those of the Boolean algebra are 9 and 12.

**What this means for Conjecture 6.4 of the paper.** That conjecture gives a lower bound for the $`\mathbf{cd}`$-indices of all minor posets. Gustafson notes that a negative answer to the question would prove it, while a positive answer does not refute it. The answer is positive, so this way to a proof is closed. The lattices $`L_{k,l}`$ also satisfy none of the other conditions of his Proposition 6.8. The conjecture itself stays open. We checked that it holds for $`L_{2,1}`$, $`L_{3,1}`$, $`L_{3,2}`$ and $`L_{4,1}`$.
