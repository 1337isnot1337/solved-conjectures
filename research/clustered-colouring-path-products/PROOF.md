# Clustered colouring of a bounded-treewidth graph times a path

**Earlier answer for Conjecture 7.** [Zixuan He’s abstract](https://api.datacite.org/dois/10.5281/zenodo.24803536), registered 3 December 2026, announces the same sharp exponent $`c/(c^2-c+1)`$ for every fixed $`c\ge2`$, with treewidth $`2c-2`$. The [27 December correction](https://github.com/1337isnot1337/solved-conjectures/issues/3368#issuecomment-8120968792) records the overlap. [Theorem 1](https://worldresearchstate.com/research/papers/WRS-P002920/v/1/paper.pdf#page=2) states the bound with a path factor. The second remark in our proof explains why the argument here also works for any connected second factor of the same order. We retain this separately developed argument without a priority claim.

Claude and Cinna Davis · 27 December 2026

## Statement

Graphs are finite and simple. In the strong product $`H\boxtimes P`$ two distinct vertices $`(u,s)`$ and $`(v,s')`$ are adjacent if $`u`$ and $`v`$ are equal or adjacent in $`H`$, and $`s`$ and $`s'`$ are equal or adjacent in $`P`$. A colouring has *clustering* $`k`$ if its largest monochromatic component has $`k`$ vertices.

**Theorem.** Let $`c\ge2`$. For every integer $`m\ge2`$ there is a graph $`H`$ of treewidth $`2c-2`$ such that, for the path $`P`$ on $`m`$ vertices, every $`c`$-colouring of $`H\boxtimes P`$ has clustering at least $`m^c/(4c^3)`$, while $`|V(H\boxtimes P)|\le2m^{c^2-c+1}`$.

So with $`n=|V(H\boxtimes P)|`$ the clustering is at least

```math
\frac1{4c^3}\left(\frac n2\right)^{c/(c^2-c+1)}.
```

This proves [Conjecture 7 of Campbell, Gollin, Hendrey, Lesgourgues, Mohar, Tamitegama, Tan and Wood](https://arxiv.org/pdf/2407.21360#page=4). Their Theorem 4 gives a matching upper bound: for fixed $`c`$ and $`t`$, every product of a graph of treewidth at most $`t`$ and a path has a $`c`$-colouring with clustering $`O(n^{c/(c^2-c+1)})`$. The exponent is therefore exact for every $`c`$. They proved the conjecture for $`c=2`$ and $`c=3`$.

## The graph

Let

```math
E=\{cj:0\le j\le c-1\}\cup\{(c-1)j:0\le j\le c\}.
```

Let $`0=e_0\lt e_1\lt\dots\lt e_r=c(c-1)`$ be the elements of $`E`$. Let $`T`$ be the rooted tree with levels $`e_0,\dots,e_r`$ in which the root is the only vertex of level $`e_0`$ and every vertex of level $`e_i`$ with $`i\lt r`$ has exactly $`m^{e_{i+1}-e_i}`$ children, which form level $`e_{i+1}`$. So level $`e`$ has $`m^e`$ vertices, and

> (1) every vertex of level $`e`$ has exactly $`m^{e'-e}`$ descendants of level $`e'`$, for all $`e\le e'`$ in $`E`$.

Every vertex counts as an ancestor and as a descendant of itself. Two vertices of $`T`$ are *comparable* if one of them is an ancestor of the other. Let $`H`$ be the graph on $`V(T)`$ in which two distinct vertices are adjacent if they are comparable.

The vertex sets of the paths from the root to the leaves are the bags of a tree-decomposition of $`H`$. An integer that is $`cj`$ with $`0\le j\le c-1`$ and also a multiple of $`c-1`$ is $`0`$ or $`c(c-1)`$, because $`c`$ and $`c-1`$ are coprime. So $`|E|=c+(c+1)-2=2c-1`$, and $`H`$ has treewidth at most $`2c-2`$. The treewidth is exactly $`2c-2`$, since every bag is a clique. The number of vertices of $`H`$ is $`\sum_{e\in E}m^e\le2m^{c(c-1)}`$, since $`m\ge2`$. So $`|V(H\boxtimes P)|\le2m^{c^2-c+1}`$.

## Notation

Let $`\delta=1/(4c^3)`$ and $`k=\delta m^c`$. Suppose that some colouring $`\varphi`$ of $`H\boxtimes P`$ with $`c`$ colours has only monochromatic components with fewer than $`k`$ vertices. We derive a contradiction. *Component* always means monochromatic component of $`\varphi`$. The vertices of $`P`$ are $`1,\dots,m`$ in this order.

For $`v\in V(T)`$ the *column* of $`v`$ is $`\{v\}\times V(P)`$. It induces a path. If $`u`$ and $`v`$ are comparable, then $`(u,s)`$ is equal or adjacent to $`(v,s')`$ whenever $`|s-s'|\le1`$. We use this all the time.

For a leaf $`x`$ of $`T`$ let $`a_j(x)`$ be its ancestor of level $`cj`$, for $`0\le j\le c-1`$, and let $`b_j(x)`$ be its ancestor of level $`(c-1)j`$, for $`0\le j\le c`$. In particular $`a_0(x)=b_0(x)`$ is the root and $`a_{c-1}(x)=b_c(x)=x`$. For $`1\le j\le c-1`$ we have

```math
c(j-1)\lt(c-1)j\lt cj ,
```

so $`b_j(x)`$ is a proper descendant of $`a_{j-1}(x)`$ and a proper ancestor of $`a_j(x)`$.

Probabilities refer to a uniformly random leaf $`x`$. By (1), $`a_j(x)`$ and $`b_j(x)`$ are then uniformly distributed on their levels, and also on the descendants of $`v`$ of their level if we condition on a given ancestor $`v`$ of $`x`$.

## Step 1. The columns of most vertices $`a_j(x)`$ are monochromatic

Let $`W_1`$ be the set of all leaves $`x`$ with the following property. For all $`0\le i\lt j\le c-1`$ such that the column of $`a_i(x)`$ is monochromatic, its colour does not occur in the column of $`a_j(x)`$.

**Lemma 1.** $`\Pr(x\notin W_1)\le c^2\delta`$.

*Proof.* Fix $`i\lt j`$ and condition on $`a_i(x)=a`$. Suppose that the column of $`a`$ is monochromatic with colour $`\gamma`$. It lies in one component $`Q`$. If $`a'`$ is a descendant of $`a`$ of level $`cj`$ and $`(a',s)`$ has colour $`\gamma`$, then $`(a',s)`$ is adjacent to $`(a,s)`$ and is in $`Q`$. So fewer than $`k=\delta m^c`$ of the $`m^{c(j-i)}\ge m^c`$ descendants of $`a`$ of level $`cj`$ have a vertex of colour $`\gamma`$ in their column. Thus the pair $`i,j`$ fails with probability less than $`\delta`$. There are fewer than $`c^2`$ pairs. ∎

**Lemma 2.** If $`x\in W_1`$, then the columns of $`a_0(x),\dots,a_{c-1}(x)`$ are monochromatic, and their $`c`$ colours are distinct.

*Proof.* If all these columns are monochromatic, then their colours are distinct by the definition of $`W_1`$. Suppose that some column is not monochromatic, and let $`i`$ be the least index for which this happens. Let $`\gamma_0,\dots,\gamma_{i-1}`$ be the colours of the columns of $`a_0(x),\dots,a_{i-1}(x)`$. They are distinct and do not occur in the column of $`a=a_i(x)`$. There is an $`s`$ such that the colours $`\alpha`$ of $`(a,s)`$ and $`\beta`$ of $`(a,s+1)`$ differ. So $`\gamma_0,\dots,\gamma_{i-1},\alpha,\beta`$ are $`i+2`$ distinct colours.

Now let $`y`$ be a uniformly random leaf below $`a`$, and let $`\psi_j`$ be the colour of $`(a_j(y),s)`$ for $`i\lt j\le c-1`$.

- Let $`j\gt i`$, and let $`\gamma`$ be one of the $`i+2`$ colours. One of the vertices $`(a_{0}(x),s),\dots,(a_{i-1}(x),s),(a,s),(a,s+1)`$ has colour $`\gamma`$, and it is adjacent to $`(a',s)`$ for every proper descendant $`a'`$ of $`a`$. So all the vertices $`(a',s)`$ of colour $`\gamma`$, where $`a'`$ is a descendant of $`a`$ of level $`cj`$, are in one component. There are fewer than $`\delta m^c`$ of them, and $`a`$ has at least $`m^c`$ descendants of level $`cj`$. So $`\psi_j=\gamma`$ with probability less than $`\delta`$.
- Let $`i\lt j\lt j'\le c-1`$, and condition on $`a_j(y)=a'`$. All vertices $`(a'',s)`$ with the colour of $`(a',s)`$, where $`a''`$ is a descendant of $`a'`$ of level $`cj'`$, are in the component of $`(a',s)`$. As before, $`\psi_{j'}=\psi_j`$ with probability less than $`\delta`$.

These are at most $`\binom{c+1}2`$ events, one for each pair among $`c+1`$ colours, of which $`i+2`$ are fixed and $`c-1-i`$ are random. Since $`\binom{c+1}2\delta\lt1`$, there is a $`y`$ for which none of them happens. Then the $`c+1`$ colours $`\gamma_0,\dots,\gamma_{i-1},\alpha,\beta,\psi_{i+1},\dots,\psi_{c-1}`$ are distinct. This is impossible. ∎

For $`x\in W_1`$ let $`\gamma_j(x)`$ be the colour of the column of $`a_j(x)`$. By Lemma 2, $`\gamma_0(x),\dots,\gamma_{c-1}(x)`$ are all $`c`$ colours, each once.

## Step 2. The colours between $`a_{j-1}(x)`$ and $`a_j(x)`$

Let $`W_2`$ be the set of all $`x\in W_1`$ such that for every $`1\le j\le c-1`$ only the colours $`\gamma_{j-1}(x)`$ and $`\gamma_j(x)`$ occur in the column of $`b_j(x)`$.

**Lemma 3.** $`\Pr(x\in W_1\setminus W_2)\le c^3\delta`$.

*Proof.* If $`x\in W_1\setminus W_2`$, there are $`1\le j\le c-1`$ and $`i\notin\{j-1,j\}`$ such that $`\gamma_i(x)`$ occurs in the column of $`b_j(x)`$. Fix $`j`$ and $`i`$.

*Case* $`i\le j-2`$. Condition on $`a_i(x)=a`$. We may assume that the column of $`a`$ is monochromatic. Let $`\gamma`$ be its colour. All descendants of $`a`$ of level $`(c-1)j`$ whose column contains the colour $`\gamma`$ have a vertex in the component of this column. So there are fewer than $`\delta m^c`$ of them, out of $`m^{(c-1)j-ci}`$. Here $`(c-1)j-ci\ge(c-1)j-c(j-2)=2c-j\gt c`$. So the probability is less than $`\delta`$.

*Case* $`i\ge j+1`$. Condition on $`b_j(x)=b`$. Let $`\gamma`$ be a colour that occurs in the column of $`b`$, say at $`(b,s)`$. Consider the descendants $`a'`$ of $`b`$ of level $`ci`$ whose column is monochromatic with colour $`\gamma`$. Then $`(a',s)`$ is adjacent to $`(b,s)`$, so $`(a',s)`$ is in the component of $`(b,s)`$. So there are fewer than $`\delta m^c`$ such $`a'`$. Adding this over all colours $`\gamma`$ gives fewer than $`c\delta m^c`$ descendants, out of $`m^{ci-(c-1)j}`$. Here $`ci-(c-1)j\ge c+j\gt c`$. If $`x\in W_1`$ and $`\gamma_i(x)`$ occurs in the column of $`b`$, then $`a_i(x)`$ is one of these descendants. So the probability is less than $`c\delta`$.

There are at most $`c^2`$ pairs $`(j,i)`$. ∎

By Lemmas 1 and 3,

> (2) $`\Pr(x\notin W_2)\le(c^2+c^3)\delta\le2c^3\delta`$.

## Step 3. The colour $`\gamma_{j-1}(x)`$ is rare in the column of $`b_j(x)`$

Let $`s`$ be uniformly distributed on $`V(P)`$ and independent of $`x`$. For $`1\le j\le c`$ let

```math
q_j=\Pr(x\in W_2\text{ and }(b_j(x),s)\text{ has colour }\gamma_{j-1}(x)).
```

**Lemma 4.** $`q_1\le\delta`$, and $`q_{j+1}\le q_j+c\delta`$ for $`1\le j\le c-1`$.

*Proof.* We may assume that $`W_2`$ is not empty. Then the column of the root is monochromatic by Lemma 2. Its colour is $`\gamma_0(x)`$ for every $`x\in W_1`$. All vertices $`(b,s)`$ of this colour, where $`b`$ has level $`c-1`$, are in the component of this column. There are fewer than $`\delta m^c`$ of them, and there are $`m^{c-1}\cdot m=m^c`$ pairs $`(b,s)`$. So $`q_1\le\delta`$.

Let $`1\le j\le c-1`$. Let $`X`$ be the set of all $`x\in W_2`$ such that $`(b_j(x),s)`$ has colour $`\gamma_{j-1}(x)`$ for every $`s`$. Then $`\Pr(x\in X)\le q_j`$. If $`x\in W_2\setminus X`$, then by the definition of $`W_2`$

> (3) there is an $`s'`$ such that $`(b_j(x),s')`$ has colour $`\gamma_j(x)`$.

We show that

> (4) with probability at most $`c\delta`$, we have $`x\in W_2\setminus X`$ and $`(b_{j+1}(x),s)`$ has colour $`\gamma_j(x)`$.

This gives $`q_{j+1}\le\Pr(x\in X)+c\delta\le q_j+c\delta`$.

Condition on $`b_j(x)=b`$. Fix a colour $`\gamma`$, and let $`L`$ be the set of all leaves $`x\in W_2\setminus X`$ below $`b`$ with $`\gamma_j(x)=\gamma`$. Suppose that $`L`$ is not empty. By (3) there is an $`s'`$ such that $`(b,s')`$ has colour $`\gamma`$. For every $`x\in L`$ the column of $`a_j(x)`$ is monochromatic with colour $`\gamma`$, and it contains the vertex $`(a_j(x),s')`$, which is adjacent to $`(b,s')`$. So the columns of $`a_j(x)`$ for all $`x\in L`$ are in one component $`Q`$, the component of $`(b,s')`$.

Now let $`x\in L`$ and let $`(b_{j+1}(x),s)`$ have colour $`\gamma`$. Since $`cj\le(c-1)(j+1)`$, the vertex $`a_j(x)`$ is an ancestor of $`b_{j+1}(x)`$, possibly equal to it. So $`(b_{j+1}(x),s)`$ is equal or adjacent to $`(a_j(x),s)`$, and it is in $`Q`$. Hence the pairs $`(b_{j+1}(x),s)`$ that arise in this way for the colour $`\gamma`$ are distinct vertices of $`Q`$, and there are fewer than $`\delta m^c`$ of them. Adding this over all colours gives fewer than $`c\delta m^c`$ pairs. The pair $`(b_{j+1}(x),s)`$ is uniformly distributed on a set of $`m^{c-1}\cdot m=m^c`$ pairs. This proves (4). ∎

## End of the proof

By Lemma 4, $`q_c\le\delta+(c-1)c\delta\le c^2\delta`$. On the other hand $`b_c(x)=x=a_{c-1}(x)`$. For $`x\in W_2`$ the column of this vertex is monochromatic with colour $`\gamma_{c-1}(x)`$, so $`(b_c(x),s)`$ has this colour for every $`s`$. So $`q_c=\Pr(x\in W_2)\ge1-2c^3\delta`$ by (2). Together

```math
1\le(2c^3+c^2)\delta\lt4c^3\delta=1 .
```

This contradiction proves the theorem. ∎

## Remarks

1. **The two families of levels.** Theorem 4 of the source uses two colourings. The first gives every column one colour and uses all $`c`$ colours on $`H`$. The second uses $`c-1`$ colours in every layer and the last colour to cut the path. The levels $`cj`$ work against the second one (Step 1), and the levels $`(c-1)j`$ work against the first one (Step 3).
2. **Path.** Only the connectedness of $`P`$ and its number $`m`$ of vertices are used. The theorem holds with the same proof for every connected graph $`P`$ on $`m`$ vertices.
