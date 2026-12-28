# Inverses of cliques in Cayley graphs of primitive groups

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3553)

Let $`G`$ be a primitive permutation group with a regular subgroup $`H`$. Fix a point $`o`$ and identify $`h\in H`$ with the point $`oh`$. Then $`H`$ acts on itself by right multiplication, and every $`G`$-invariant graph is a Cayley graph of $`H`$. Let $`\Gamma`$ be such a graph, not complete or null, with a clique $`A`$ and an independent set $`B`$ with $`|A|\cdot|B|=|H|`$. [Problem 20 on Peter Cameron's page](https://cameroncounts.github.io/web/problems/oldprob_sta.html) asks: "Is it true that $`A^{-1}`$ is also a clique?"

**Theorem.** The answer is no. There are counterexamples with

1. $`G=S_n\wr S_2`$ acting on the $`n^2`$ cells of an $`n\times n`$ grid, for every even $`n\ge4`$,
2. an affine group $`G`$ on the $`2\times2`$ matrices over $`\mathbb F_q`$, for every $`q=2^k\ge4`$. This group is basic, that is, it preserves no Cartesian structure on the points.

## A twisted regular subgroup

Let $`V`$ be a finite abelian group, written additively. Let $`\tau`$ be an automorphism of $`V`$ with $`\tau^2=1`$, and let $`\chi:V\to\mathbb Z/2`$ be a surjective homomorphism with $`\chi\circ\tau=\chi`$. For $`u\in V`$ define a permutation of $`V`$ by

```math
h_u(x)=\begin{cases}x+u&\text{if }\chi(u)=0,\\ \tau(x)+u&\text{if }\chi(u)=1.\end{cases}
```

**Lemma 1.** The set $`H=\{h_u:u\in V\}`$ is a regular permutation group on $`V`$. Take $`o=0`$. Then $`h_u`$ is identified with $`u`$, and $`h_u^{-1}`$ is identified with $`-u`$ if $`\chi(u)=0`$ and with $`-\tau(u)`$ if $`\chi(u)=1`$.

*Proof.* We have $`h_u(x)=\tau^{\chi(u)}(x)+u`$. Hence

```math
h_v(h_u(x))=\tau^{\chi(u)+\chi(v)}(x)+w,\qquad w=\tau^{\chi(v)}(u)+v.
```

Since $`\chi(w)=\chi(u)+\chi(v)`$, this is $`h_w(x)`$. So $`H`$ is a finite set of permutations that is closed under composition, and it is a group. Since $`h_u(0)=u`$, exactly one element of $`H`$ takes $`0`$ to a given point. So $`H`$ is regular. If $`h_u(x)=0`$ then $`x=-\tau^{\chi(u)}(u)`$, and this is the point $`0h_u^{-1}`$. $`\square`$

Let $`S\subseteq V\setminus\{0\}`$ satisfy $`S=-S=\tau(S)`$, and let $`\Gamma`$ be the graph on $`V`$ in which $`x`$ and $`y`$ are adjacent when $`x-y\in S`$. Then $`H`$ consists of automorphisms of $`\Gamma`$.

**Lemma 2.** Let $`A\subseteq V`$ contain $`a`$ and $`b`$ with $`\chi(a)=0`$, $`\chi(b)=1`$ and $`a-\tau(b)\notin S\cup\{0\}`$. Then $`A^{-1}`$, formed in $`H`$, is not a clique of $`\Gamma`$.

*Proof.* By Lemma 1 the set $`A^{-1}`$ contains the points $`-a`$ and $`-\tau(b)`$. They are distinct and not adjacent, because their difference $`\tau(b)-a`$ is not in $`S\cup\{0\}`$. $`\square`$

## The grid

Let $`n\ge4`$ be even, $`V=(\mathbb Z/n)^2`$, $`\tau(x,y)=(y,x)`$ and $`\chi(x,y)=x+y\bmod2`$. Let $`S`$ be the set of all $`(s,0)`$ and $`(0,s)`$ with $`s\ne0`$. In $`\Gamma`$ two distinct cells are adjacent when they lie in the same row or in the same column. The group $`G=S_n\wr S_2`$ of all permutations of rows, permutations of columns and the exchange of the two coordinates preserves $`\Gamma`$ and contains $`H`$. It is primitive, because $`S_n`$ is primitive and not regular on $`n\ge3`$ points ([Dixon and Mortimer, *Permutation Groups*, Lemma 2.7A](https://doi.org/10.1007/978-1-4612-0731-3)).

Let $`A=\{(0,y)\}`$ and $`B=\{(x,x)\}`$. Then $`A`$ is a clique, $`B`$ is an independent set, and $`|A|\cdot|B|=n^2=|H|`$. The cells $`a=(0,2)`$ and $`b=(0,1)`$ of $`A`$ satisfy $`\chi(a)=0`$ and $`\chi(b)=1`$, and $`a-\tau(b)=(-1,2)`$ has two nonzero coordinates because $`n\ge4`$. By Lemma 2, $`A^{-1}`$ is not a clique. This proves part 1.

For $`n=4`$ the group $`H`$ has order 16 and $`A^{-1}`$ consists of the cells $`(0,0)`$, $`(0,2)`$, $`(3,0)`$ and $`(1,0)`$.

## A basic group

Let $`q=2^k\ge4`$ and let $`V`$ be the additive group of the $`2\times2`$ matrices over $`\mathbb F_q`$. Let $`\tau`$ be the transposition, and let $`\chi(X)=\lambda(x_{11})`$, where $`\lambda:\mathbb F_q\to\mathbb F_2`$ is a nonzero additive map. Let $`S`$ be the set of matrices of rank 1. The group

```math
G=\{X\mapsto PXQ+C\}\cup\{X\mapsto PX^{\mathsf T}Q+C\},\qquad P,Q\in GL_2(q),\ C\in V,
```

preserves $`\Gamma`$ and contains $`H`$.

Let $`A`$ be the set of matrices whose second row is zero. The difference of two distinct elements has rank 1, so $`A`$ is a clique with $`q^2`$ elements. The field $`\mathbb F_{q^2}`$ acts on itself by multiplication, which gives a set $`B`$ of $`q^2`$ matrices that is closed under subtraction and whose nonzero elements are invertible. So $`B`$ is an independent set, and $`|A|\cdot|B|=q^4=|H|`$.

Choose $`c\in\mathbb F_q`$ with $`\lambda(c)=1`$. The matrices $`a=\begin{pmatrix}0&1\\0&0\end{pmatrix}`$ and $`b=\begin{pmatrix}c&1\\0&0\end{pmatrix}`$ are in $`A`$, with $`\chi(a)=0`$ and $`\chi(b)=1`$. The matrix

```math
a-\tau(b)=\begin{pmatrix}-c&1\\-1&0\end{pmatrix}
```

has determinant 1. By Lemma 2, $`A^{-1}`$ is not a clique.

**The group is primitive.** Let $`W`$ be a block of $`G`$ that contains $`0`$. Since $`G`$ contains all translations, $`W`$ is a subgroup of $`V`$, and it is invariant under $`X\mapsto PXQ`$ for $`P,Q\in GL_2(q)`$. Every matrix is a sum of invertible ones and their negatives. For example,

```math
\begin{pmatrix}0&c\\0&0\end{pmatrix}=\begin{pmatrix}1&c\\0&1\end{pmatrix}-\begin{pmatrix}1&0\\0&1\end{pmatrix},\qquad
\begin{pmatrix}c&0\\0&0\end{pmatrix}=\begin{pmatrix}c&1\\1&0\end{pmatrix}-\begin{pmatrix}0&1\\1&0\end{pmatrix},
```

and the other two positions are similar. So $`W`$ is a two-sided ideal of the ring of $`2\times2`$ matrices over a field. This ring is simple, so $`W=0`$ or $`W=V`$.

**The group is basic.** An affine primitive group is basic exactly when the stabilizer $`G_0`$ of $`0`$ preserves no decomposition $`V=V_1\oplus\cdots\oplus V_m`$ with $`m\ge2`$, where it may permute the summands ([Araújo, Cameron and Steinberg, Section 2.4.2](https://arxiv.org/abs/1511.03184)). Suppose that it preserves one. The sum of the $`V_i`$ in one orbit of $`G_0`$ is invariant, so it is $`V`$ by the previous paragraph. Hence all $`V_i`$ have the same order $`v`$, with $`v^m=q^4`$. The set $`U`$ of the nonzero elements of $`V_1\cup\dots\cup V_m`$ has $`m(v-1)`$ elements. The function $`x\mapsto(q^{4x}-1)/x`$ is increasing for $`x\gt0`$. With $`x=1/m\le1/2`$ this gives

```math
|U|=m(q^{4/m}-1)\le2(q^2-1).
```

But $`U`$ is invariant under $`G_0`$, and $`G_0`$ is transitive on the matrices of rank 1 and on the matrices of rank 2. So $`U`$ contains all $`(q^2-1)(q+1)`$ matrices of rank 1 or all $`(q^2-1)(q^2-q)`$ matrices of rank 2. Both numbers are greater than $`2(q^2-1)`$ because $`q\ge4`$. This is a contradiction, and part 2 is proved. $`\square`$

## Relation to synchronization

[Bray, Cai, Cameron, Spiga and Zhang](https://arxiv.org/abs/1811.12671) ask in Section 3.2 whether a permutation group with a regular subgroup is synchronizing if and only if it is separating. Their proof for groups that contain both the right and the left multiplications by $`H`$ takes a clique $`A`$ and an independent set $`B`$ as above, shows that $`A^{-1}`$ is a clique, and concludes that every element of $`H`$ is a unique product $`ab`$ with $`a\in A`$ and $`b\in B`$. A positive answer to Problem 20 would have extended this proof to all groups with a regular subgroup.

The conclusion about products can fail too. In the grid replace $`B`$ by the independent set

```math
B'=\{(x,x):0\le x\le n-3\}\cup\{(n-2,n-1),\,(n-1,n-2)\}.
```

For $`b\in B'`$ the set $`Ab`$ is $`h_b(A)`$. This is a row $`\{(x,y):y\in\mathbb Z/n\}`$ for $`b=(x,x)`$ and a column for $`b=(n-2,n-1)`$. A row and a column share a cell, so some element of $`H`$ has two expressions $`ab`$, and $`AB'\ne H`$.

**Scope.** We do not answer the question of Bray and coauthors. Both groups $`G`$ above contain the abelian regular group of translations of $`V`$, so by their Corollary 3.3 each of them is synchronizing if and only if it is separating. Our examples show only that the proposed step fails when it is applied to a given regular subgroup $`H`$ and a given pair $`A,B`$.
