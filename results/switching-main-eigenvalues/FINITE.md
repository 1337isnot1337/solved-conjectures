# A finite reduction for switching

The [conjecture of Akbari, França, Ghasemian, Javarsineh and de Lima](https://doi.org/10.1016/j.laa.2020.04.029) asks whether every finite connected simple graph except $K_2$ and $`K_4-e`$ has a vertex switching making every adjacency eigenvalue main. Throughout, **hit** means have nonzero orthogonal projection, and a **signing** is a vector in $`\{-1,1\}^n`$. We use [rational spectral grouping](KOSZUL.md#applying-the-rank-criterion). For the adjacency matrix $A$, one condition per monic irreducible rational factor $f$ of its characteristic polynomial suffices. A signing hits either all or none of the eigenspaces at the roots of $f$, according as it hits or misses

```math
 W_f=\ker f(A),\qquad r_f=\dim W_f=(\deg f)\,\mathrm{mult}(f).
```

Here $`\mathrm{mult}(f)`$ is the exponent in the characteristic polynomial. Write $S_f$ for the set of coordinates on which this space is nonzero.

**Results.**

1. A condition of dimension greater than the number of one-dimensional conditions can be removed without changing whether a simultaneous signing exists. One-dimensional conditions correspond exactly to simple integer eigenvalues. Combined with the [tree theorem](SQUARES.md) this proves the full switching assertion on any tree except $K_2$ where every factor containing a root of irrational square has dimension larger than the simple integer count.
2. On input a single graph, the decision problem is fixed-parameter tractable in its maximum degree. This includes graphs with cycles and disconnected graphs.
3. There is an algorithm which, given any integer $`\Delta\ge3`$, decides whether the conjecture holds for **all** connected simple graphs of maximum degree at most $`\Delta`$. A separate algorithm decides the same universal question restricted to trees. Neither algorithm requires a conjectural order cutoff.

The third claim addresses an infinite collection of graphs at once for each input bound. The finite tests can be extremely large. We have not run them for a range of degrees or proved that their answers are always positive.

## Adding one condition

**Lemma 1.** Suppose a signing hits the real subspaces $`U_1,\ldots,U_t`$. Include a further space $U_i$ with $i=t+1$. If

```math
 \dim\sum_{j\in S}U_j\ \ge\ 2|S|-1
 \qquad \text{for every }S\subseteq\{1,\ldots,t+1\}\text{ containing }i,
 \tag{1}
```

then some signing hits all $t+1$ spaces. The signing is allowed to change. No rank condition is needed on the groups of old spaces alone.

**Proof.** We modify the [Koszul proof of the rank criterion](KOSZUL.md#the-degree-estimate). Identify each vector with its linear form. Use as coefficients in exterior position $p$ the space of functions on the sign cube of multilinear degree **at most** $p$. Multiplication is pointwise, so $`x_j^2=1`$. The differential $D$ multiplies by each form in the block bases and wedges with its corresponding formal symbol, then sums. It still squares to zero. As before $`K_T(S)`$ denotes the complex on blocks in $S$ using exterior monomials that meet every block in $T$.

In the unrestricted complex $`K_\varnothing(S)`$, cohomology still vanishes at $p$ for $`2p\lt r`$, where $r$ is the rank of the list of forms. Indeed, let a nonzero cocycle have highest coefficient degree $`q\le p`$. The top part is closed for the differential with $`x_j^2=0`$, by taking degree $q+1$. The [chain degree estimate](KOSZUL.md#the-degree-estimate) applies with chain degree at least $`r-p\gt p\ge q`$ after splitting off zero symbols and complementing the others. The top part is thus a boundary with a primitive of coefficient degree $q-1$. If $q=0$ this already rules out a nonzero top part. Otherwise lift the primitive by the same squarefree monomials and subtract its actual differential on the sign cube. The highest degree drops. Iteration proves the claimed vanishing.

For $`i\in S`$ and $`T\subseteq S\setminus\{i\}`$, the [short exact sequence for dropping a block](KOSZUL.md#putting-every-group-into-the-product) gives

```math
 H^{|S|-1}(K_T(S))=0.
```

Indeed the case $`T=\varnothing`$ follows from (1). For $`j\in T`$, project away all exterior monomials using $j$ from the complex requiring only $`T\setminus\{j\}`$. The kernel is $`K_T(S)`$. The two groups needed for the induction are the middle complex in degree $`|S|-1`$ and the quotient in degree $`|S|-2`$. The block $i$ is present in both and remains optional, so (1) suffices throughout.

Take $`T=\{1,\ldots,t\}`$ and $`S=T\cup\{i\}`$. Applying the differentials of the old blocks in succession to $1$ gives a cocycle in position $t$ of $`K_T(T)`$. Its coefficients are signed products with one basis form from each old block. At least one is a nonzero function by the old signing. There are no boundaries into this position since $t$ blocks are required. The connecting map to position $t+1$ of $`K_S(S)`$ is injective by the vanishing just proved. Its representative adds the block $i$ to those products. Some product is nonzero at a signing, which proves the lemma.

## Reducing a given graph

For any remaining set of spectral conditions let $s$ count its one-dimensional members. If $`r_f\gt s`$, any $h$ of the spaces including $W_f$ have total dimension at least $`r_f+2(h-1)-s\ge2h-1`$ by mutual orthogonality. Lemma 1 proves the first assertion. In the tree application, retain all rational-square conditions, which admit a signing by the tree theorem, and add the other spaces one at a time. All added dimensions are at least two.

An **obstruction** is an inclusion-minimal family with no simultaneous signing. A family of $m$ conditions cannot be an obstruction if it contains a member with $`|S_f|\gt2m-2`$, by the [Fourier support bound](SQUARES.md#groups-and-a-support-bound). Thus, in any current family, delete either a member with $`r_f\gt s`$ or a member with $`|S_f|\gt2m-2`$, updating both counts each time. Every obstruction survives. Conditions met by every signing may also be deleted.

For an upper degree bound $`\Delta`$ all eigenvalues have absolute value at most $`\Delta`$ by the eigenvector equation at a largest entry. Thus $`s\le 2\Delta+1`$. After the deletions, the number of factors is bounded by

```math
 M=M(\Delta)=\sum_{j=1}^{2\Delta+1}
      \prod_{a=1}^{j}\left(2\binom ja\Delta^a+1\right).
 \tag{2}
```

Indeed, each remaining degree is at most $`2\Delta+1`$. The coefficient at distance $a$ from the leading term of a degree $j$ factor is an integer of absolute value at most $`\binom ja\Delta^a`$, by expanding in the roots. All remaining conditions together use at most $`K=2M(M-1)`$ vertices. Enumerating the signs there decides existence. A signing of these coordinates that passes this small test need not extend with its signs unchanged.

This gives an algorithm in time $`g(\Delta)n^{O(1)}`$ for a computable function $g$. Even factoring a polynomial of growing degree is unnecessary. Enumerate the bounded list of monic polynomials counted in (2). Retain just those dividing the characteristic polynomial and discard reducible ones by testing monic divisors of smaller positive degree on the list. This works since any monic rational divisor of the characteristic polynomial has integer coefficients and the same bound on roots. Compute the nonzero kernels by rational elimination. Larger-degree factors can be ignored from the start by Lemma 1. Entries of the matrices $f(A)$ have bit length bounded by a function of $`\Delta`$ and $`O(\log n)`$ by the row sum bound. Exact characteristic polynomials and elimination have polynomial bit cost here, for example by determinant interpolation and using ratios of minors for pivots. Thus the exponent of $n$ is independent of $`\Delta`$.

It remains to justify why the universal question also reduces to finite tests. Merely restricting a graph to the supports might enlarge eigenspaces and destroy an obstruction.

## A finite test for all connected graphs at a given degree bound

Here and through the end of the graph construction assume $`\Delta\ge3`$. We first give the test. The realization lemma below proves its sufficiency.

**First test.** Check all connected simple graphs of order at most $`(1+\Delta)K`$ and maximum degree at most $`\Delta`$, with the two exceptions omitted.

**Second test.** Take each simple graph $H$ on $`1\le k\le (1+\Delta)K`$ vertices. Use any collection of at most $`k\Delta`$ nonzero binary rows of length $k$, written as a matrix $B$. Form $J$ from $H$ by adding an independent set of vertices with incidence matrix $B$ to $H$. Require that $J$ have maximum degree at most $`\Delta`$, that every added vertex have degree strictly below $`\Delta`$ and that **every** component contain an added vertex. For every eigenvalue $`\lambda`$ of $H$ keep the space

```math
 E_\lambda=\ker(\lambda I-A_H)\cap\ker B
```

if nonzero. Check whether a single signing of the $k$ vertices hits all kept spaces.

All tests must pass. They are finite. The second test can be made over the rationals by grouping the roots of each monic irreducible factor $f$ of $H$ and using the space

```math
 \ker f(A_H)\ \cap\ \bigcap_{j=0}^{\deg f-1}\ker(BA_H^j).
```

Indeed this is the direct sum of the $E_\lambda$ for those roots by Vandermonde inversion. For a rational signing, nonorthogonality to one of these spaces is equivalent to nonorthogonality to every conjugate space. One can solve the linear equations over the field generated by a root and apply its embeddings to the resulting basis.

**Necessity of finding a failed test in case of a counterexample.** Choose an obstruction and let $X$ be the union of its supports, of size at most $K$. Form $H$ by taking the graph induced on $X$ together with every outside vertex having exactly $`\Delta`$ neighbors in $X$. These extra vertices have no neighbors outside $X$. This gives $`k\le(1+\Delta)K`$. Use one row for each outside vertex with a neighbor in $H$, keeping just its incidences to $H$. Every row now has fewer than $`\Delta`$ ones. The resulting matrix has at most $`k\Delta`$ rows. At every selected eigenvalue the whole eigenspace in the original graph is supported on $H$, so restriction identifies it exactly with $E_\lambda$. The reverse inclusion follows by extension by zero. Thus the test on $H$ fails. If any component of $J$ has no added vertex with degree to spare, its vertices have no neighbors beyond that component even in the original graph. Connectedness puts the original graph within the first size bound.

### Preserving the exact eigenspaces

We show that **any** failed second test gives a connected counterexample with the same degree bound. The construction uses only a path and attached graphs with maximum degree at most three outside $J$.

We will use the following fact twice. Let $M$ be a real symmetric matrix and let $P$ be a set of coordinates on which restriction is an isomorphism from $`\ker M`$ to $`\mathbb R^P`$. Then deleting the rows and columns in $P$ leaves a nonsingular matrix. Indeed any null vector of the smaller matrix extends by zero to $x$ with $Mx$ supported on $P$. Since $Mx$ is orthogonal to $`\ker M`$, the isomorphism forces $Mx=0$ and then $x=0$. Such coordinates can be chosen from any set on which restriction is injective, by selecting independent rows of a kernel basis.

Take all added vertices, say $`b_1,\ldots,b_h`$. They meet every component. Add a path $`t_1,\ldots,t_h`$ and join $b_i$ to $t_i$ through a new vertex $s_i$. Call the resulting graph $L$. It is connected and has room for one extra edge at each vertex of

```math
 Z=\{s_1,\ldots,s_h,t_1\}.
```

For each kept eigenvalue $`\lambda`$, extend $E_\lambda$ by zero to $L$. This gives eigenvectors. Moreover, **every** eigenvector at $`\lambda`$ vanishing on $Z$ is in this space. Starting at $t_1$, the path equations give zero at every $t_i$ and then the equations at the $s_i$ give zero at each $b_i$.

All added vertices are among the $b_i$. Thus the remaining entries indeed belong to $E_\lambda$.

Choose $P_\lambda$ among the vertices of $H$ to give an isomorphism on the extended space $E_\lambda$. Write $M_\lambda$ for the principal submatrix of $`\lambda I-A_L`$ left by deleting $P_\lambda$. Restriction of its kernel to $Z$ is injective. For if a null vector is zero there, extend it by zero on $P_\lambda$. Its residual under $`\lambda I-A_L`$ is supported on $P_\lambda$ and orthogonal to $E_\lambda$, hence zero. The previous paragraph and the choice of $P_\lambda$ now force the vector to be zero.

Consequently the following polynomial in separate real variables indexed by $Z$ is nonzero.

```math
 F_\lambda(x)=\det\!\left(M_\lambda-\sum_{v\in Z}x_v e_v e_v^\top\right).
```

In fact choose a subset of $Z$ giving an isomorphism on $`\ker M_\lambda`$. The coefficient of the product of the corresponding variables is, up to sign, the nonsingular principal minor from the preceding fact.

It suffices to attach, by one edge at each vertex of $Z$, optional rooted graphs that make **all** the resulting principal determinants nonzero at once. Then extension by zero still supplies the $`\dim E_\lambda`$ original eigenvectors and nonsingularity after deleting $P_\lambda$ bounds the multiplicity by $`|P_\lambda|=\dim E_\lambda`$. Thus the failed signing test still fails. A failed test needs $`k\ge2`$, since for $k=1$ the nonzero rows rule out a kept space. The new graph has at least five vertices, avoiding both exceptions.

### Making several principal minors nonsingular at once

For a connected rooted graph $R$ with root $o$, let the column at a real number $`\lambda`$ be

```math
 v_\lambda(R)=(D_\lambda,B_\lambda)^\top
   =\big(\det(\lambda I-A_R),\det(\lambda I-A_{R-o})\big)^\top .
```

The empty choice has column $`(1,0)^\top`$ and adds no edge. Attaching $R$ at $v$ means joining $v$ and $o$ by one edge. The determinant after attachments is the multilinear homogenization of $F_\lambda$ in the pairs $`(D_{\lambda,v},B_{\lambda,v})`$. In each monomial replace each $x_v$ by $B_{\lambda,v}$ and each missing variable by $D_{\lambda,v}$. Indeed, in a permutation term the new bridge is either unused or is a transposition. In the latter case its sign is negative and its endpoints are deleted. This argument works even for singular branches.

Let $`\Lambda`$ be the finite set of kept eigenvalues. We need one auxiliary rooted graph $C$ of maximum degree at most three with root degree at most two such that

```math
 D_\lambda(C)B_\lambda(C)\ne0\qquad(\lambda\in\Lambda).
 \tag{3}
```

We construct it shortly. Set $`c_\lambda=B_\lambda(C)/D_\lambda(C)`$. Starting with the empty choice, form a chain by repeatedly adding a new root above the previous root. At each step optionally attach one copy of $C$ to the new root. The two possible transformations of the column are

```math
 T_\lambda=\begin{pmatrix}\lambda&-1\\1&0\end{pmatrix},
 \qquad
 U_\lambda=\begin{pmatrix}\lambda-c_\lambda&-1\\1&0\end{pmatrix},
```

where the latter also carries the nonzero scalar $D_\lambda(C)$. This follows by the same bridge expansion. All degrees are at most three, including after the chain is joined to $v$.

Consider the real span of the tensors $`\bigotimes_{\lambda\in\Lambda}v_\lambda(R)`$ for these chains, including the empty one. It is invariant under $`T=\bigotimes T_\lambda`$ and $`U=\bigotimes U_\lambda`$ by appending the same step to every factor. The omitted scalar is nonzero. On a finite-dimensional invariant subspace an invertible map is onto. Thus the span is also invariant under $T^{-1}$, hence under

```math
 T^{-1}U=\bigotimes_{\lambda\in\Lambda}
  \begin{pmatrix}1&0\\c_\lambda&1\end{pmatrix}.
```

Applying its powers to the empty choice puts every tensor $`\bigotimes_\lambda(1,jc_\lambda)^\top`$ for $`j\ge0`$ integral into this span.

The product of the desired principal determinants over $`\Lambda`$ is multilinear in those tensor arguments, one per site $`v\in Z`$, by the homogenization formula. At the displayed tensors with independently chosen $j_v$ its value is

```math
 \prod_{\lambda\in\Lambda}F_\lambda\big((j_v c_\lambda)_{v\in Z}\big).
```

This is a nonzero polynomial since every $c_\lambda$ is nonzero. It is nonzero somewhere on the nonnegative integer grid, by repeated univariate interpolation. By multilinearity, some choice of **actual chains** has nonzero product. If desired one need only try chains of length at most $`2^{|\Lambda|}-1`$. The span of tensors of length at most $d$ starts in dimension one, increases until it stabilizes, and then is invariant under both transformations.

### The auxiliary graph

Use a cycle of length $`l\ge3`$, rooted at any vertex, followed by a stalk of $N$ new vertices, always rooting at the new end. Its column is $T_\lambda^N$ times the cycle column. For $`\lambda=z+z^{-1}`$ with $`z\ne\pm1`$ the latter is

```math
 \left(z^l+z^{-l}-2,\ \frac{z^l-z^{-l}}{z-z^{-1}}\right)^\top .
```

For the first entry take the product of $`\lambda-\omega-\omega^{-1}`$ over the $l$-th roots of unity $`\omega`$, the cycle eigenvectors being their successive powers. For the second, deleting the root gives a path, with determinants satisfying the recurrence $`p_j=\lambda p_{j-1}-p_{j-2}`$, $`p_0=1,p_1=\lambda`$.

Choose an even $`N\ge2`$ divisible by all orders of roots of unity $z$ arising this way for the finitely many $`\lambda`$ under consideration. Use $`l\equiv1\pmod N`$.

* For these roots of unity other than $`\pm1`$, $T_\lambda^N$ is the identity by its two distinct eigenvalues, and the cycle column is $`(\lambda-2,1)^\top`$.
* At $`\lambda=2`$ the cycle column is $`(0,l)^\top`$, giving $`(-Nl,-(N-1)l)^\top`$ after the stalk. At $`\lambda=-2`$ the odd cycle has column $`(-4,l)^\top`$ by the same recurrence or limits.

For $z$ of infinite order the ratio of the second cycle entry to the first is

```math
 \frac{z^l+1}{(z-z^{-1})(z^l-1)}.
```

These values are all distinct as $l$ varies.

At $-2$ and in the last case, invertibility of $T_\lambda^N$ implies that at most two lengths are excluded for that $`\lambda`$. Choose any remaining length in the progression. This proves (3), finishing the realization argument and the finite test for graphs. For effectiveness, even a search through cycles and stalks, testing (3) by exact arithmetic, now provably terminates.

## A finite test restricted to trees

We give a separate proof because the construction just used can create cycles. In fact, for a tree counterexample the order needed depends only on the number of conditions in an obstruction, even without a degree bound.

Suppose a tree distinct from $K_2$ has an obstruction with $m$ factors. Choose a smallest such tree with an obstruction of at most $m$ factors and maximum degree no greater than the original one. Decrease $m$ to the size of the chosen obstruction if necessary. Let $X$ be the union of its supports. We have $`|X|\le 2m(m-1)`$. Mark $X$, all neighbors of $X$, and three arbitrary vertices to ensure we stay above order two. There are at most

```math
 a=4m(m-1)+3
```

marks. Indeed each outside neighbor of $X$ has at least two neighbors in $X$. At an incident vertex of $X$ take an eigenvector nonzero there from one of the selected eigenspaces. The eigenvector equation at the outside neighbor needs a second nonzero entry. The bipartite forest of these incidences thus has fewer vertices on the outside than in $X$.

For each selected factor choose one real root $`\lambda`$. Write $`\Lambda`$ for these $m$ choices. For each, select coordinates $P_\lambda$ in $X$ giving an isomorphism on the eigenspace of the whole tree. By the symmetric matrix fact above,

```math
 \prod_{\lambda\in\Lambda}
   \det(\lambda I-A_{T-P_\lambda})\ne0 .
 \tag{4}
```

If we keep the marks, leave all incidences of $X$ unchanged and preserve (4), the selected eigenvectors restrict to eigenvectors with the same coordinates on $X$. The multiplicities cannot increase by (4), so these are the full eigenspaces for the chosen roots. The original failure to hit all of them persists by rational grouping. Indeed any successful signing on the smaller tree would give one on $X$ and thus on the original tree. It suffices to keep one root per factor.

### Shortening paths

Root the tree at a mark. For each descendant subtree rooted at $v$ take the column $`(D_v,B_v)^\top`$ for each chosen $`\lambda`$, where $D_v$ is the determinant at $`\lambda`$ after removing all pivots in $P_\lambda$ in the subtree, and $B_v$ deletes $v$ as well. When $v$ is itself a pivot put $B_v=0$ instead. The indices of the children run over $w$. At an ordinary vertex the recursion is

```math
 D_v=\lambda\prod_w D_w-\sum_w B_w\prod_{u\ne w}D_u,
 \qquad B_v=\prod_w D_w.
```

At a pivot $`D_v=\prod_w D_w`$. The bridge expansion proves both recursions with the indicated convention. Tensor over $`\Lambda`$ to get a state in dimension $2^m$. Each parent state is multilinear in the child states, since the recursion is separately linear in each column at each root. Thus the final product in (4) depends linearly on any one subtree state when the rest is fixed.

On a downward path consider unmarked vertices with a common set of descendant marks. Their states are linearly independent. Otherwise, in a dependence take the highest vertex with nonzero coefficient and express its state in the lower states. By (4) and linearity at least one lower state still gives nonzero product. Replace the higher subtree by that lower one, attaching the lower root to the former parent of the higher one. All marks remain, the parent is outside $X$ since the higher vertex was unmarked, and the new child is unmarked. This gives a smaller tree with no increased degree, contradicting minimality.

There are at most $a+1$ different descendant mark sets on a path, by nesting. Including the marked vertices, each path from the root therefore has at most $`L=a+(a+1)2^m`$ vertices.

### Bounding the branching

At a vertex, at most $a$ child subtrees contain marks. For any $`\lambda`$ at most one of the other children can have $D_w=0$. Two would give $D_v=B_v=0$ and hence zero in (4). Retain every such exceptional child for all roots, costing at most $m$ more children.

For each remaining child use a variable $y_w$ to select its presence. At a fixed $`\lambda`$ replace its column by $`(1,y_w B_w/D_w)^\top`$. Setting $y_w=0$ omits the child, and setting it to one includes it up to a nonzero scalar. The recursion at the parent is affine in all these variables jointly. Thus (4), with this normalization, is a polynomial of degree at most $m$ which is nonzero at the all-ones point. It must be nonzero at some binary point of weight at most $m$. Indeed reduce powers to the first power and recover each multilinear coefficient from the values on subsets of its index set by inclusion-exclusion.

Any discarded subtree has no marks, and the parent of one cannot belong to $X$. Minimality therefore bounds the number of children by $`a+2m`$. We obtain the order bound

```math
 \sum_{d=0}^{L-1}(a+2m)^d .
```

For the universal tree question use $`m=M(\Delta)`$ from (2) in this increasing bound and test all trees up to that order with maximum degree at most $`\Delta`$, except $K_2$. This proves the tree assertion.

## Scope and checks

The [source and earlier searches](KOSZUL.md#scope-and-source-checks) track the switching problem and its special cases. See [Problem 1.6 of Akbari, Kumar, Mohar and Pragada](https://arxiv.org/pdf/2609.27046#page=4) for the emphasis on trees and regular graphs. Follow-up searches for bounded degree, decision procedures, simultaneous switching, rooted adjacency spectra and finite counterexample bounds located no prior statement of these reductions. This is a bounded search. The graph realization step does not preserve regularity.

These are AI-assisted written proofs for [issue #306](https://github.com/1337isnot1337/solved-conjectures/issues/306), with author checks and no independent review, external refereeing or Lean verification. Connected regular graphs and the unrestricted conjecture remain open. General trees are settled by a [later Lean proof by wispiANt](https://github.com/wispiANt/lean-proofs/tree/afef918cc1b99b5afaacbb2136f565436ee8ea82/tree-switching-zero), published on December 21, 2026.
