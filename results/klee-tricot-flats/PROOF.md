# Flats in convex tilings: proof

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

All spaces are real Hausdorff topological vector spaces. A **body** in $`X`$ is a closed convex subset with nonempty interior. A **tiling** of $`X`$ is a family of bodies that covers $`X`$ and whose interiors are pairwise disjoint. A **flat** is a translate of a linear subspace, and its codimension is the codimension of that subspace.

For a body $`C`$ and $`p\in C`$ let $`\mathrm{supp}_pC`$ be the convex cone of all linear functionals on $`X`$ whose maximum on $`C`$ is attained at $`p`$. It contains the zero functional, and for $`p\in\mathrm{int}\,C`$ it contains nothing else. Its dimension is the dimension of its linear span. We say that a tiling has **order at most** $`s`$ if $`\dim\mathrm{supp}_pC\le s`$ for every tile $`C`$ and every $`p\in C`$.

**Conjecture (Klee and Tricot, 1987, with the printed "$`\geqq s`$" read as "at most $`s`$").** Let $`s\ge1`$. If a countable tiling of a complete metric linear space $`X`$ with $`\dim X\ge s`$ has order at most $`s`$, then every tile contains a flat of codimension at most $`s`$.

The paper prints "codimension $`\geqq s`$", which is trivially true. The correction is our inference, explained in Remark 1 of Section 5. Below, "the conjecture" always means the "at most" version stated here.

**Theorem 1.** Let $`s\ge1`$, let $`X`$ be a complete metric linear space with $`\dim X\ge s`$, and let $`m\in\{0,1,2,\dots,\infty\}`$ be the dimension of the space $`X^*`$ of continuous linear functionals on $`X`$.

- **(a)** If $`s=1`$ or $`m\le s`$, then the conjecture holds for $`s`$ and $`X`$.
- **(b)** If $`s\ge2`$ and $`m\gt s`$, then the conjecture fails for $`s`$ and $`X`$. More precisely, put $`j=\min(m,s(s+1)/2)`$. Then $`j\ge s+1`$, and $`X`$ has a countable tiling of order at most $`s`$ with a tile in which every flat has codimension at least $`j`$.

In particular the conjecture fails for every $`s\ge2`$ in $`\mathbb R^d`$ with $`d\gt s`$ and in every infinite-dimensional Banach space.

## 1. The simplest example

Let $`G`$ be a closed round disc in $`\mathbb R^2`$. The open set $`\mathbb R^2\setminus G`$ is the union of countably many closed squares $`Q_1,Q_2,\dots`$ with pairwise disjoint interiors. The sets

```math
Q_i\times\mathbb R\quad(i\ge1),\qquad G\times[n,n+1]\quad(n\in\mathbb Z)
```

form a countable tiling of $`\mathbb R^3`$. At a point of $`Q_i\times\mathbb R`$ the cone has dimension at most 2, because every functional in it vanishes on the direction of the line $`\mathbb R`$. At a point of $`G\times[n,n+1]`$ the cone has dimension at most $`1+1=2`$, because the disc is smooth. So the tiling has order at most 2. But the tile $`G\times[n,n+1]`$ is bounded, so it contains no line. Its only flats are points, which have codimension 3.

## 2. Products and squares

**Products.** Let $`C\subset\mathbb R^a`$ and $`C'\subset\mathbb R^b`$ be bodies, $`p\in C`$ and $`p'\in C'`$. A functional $`(g,g')`$ on $`\mathbb R^a\times\mathbb R^b`$ attains its maximum on $`C\times C'`$ at $`(p,p')`$ if and only if $`g`$ attains its maximum on $`C`$ at $`p`$ and $`g'`$ attains its maximum on $`C'`$ at $`p'`$. Hence

```math
\dim\mathrm{supp}_{(p,p')}(C\times C')=\dim\mathrm{supp}_pC+\dim\mathrm{supp}_{p'}C'.\tag{1}
```

This also holds for $`C'=\mathbb R^b`$, where the second term is 0.

**Cubes.** By (1) a cube in $`\mathbb R^a`$ has $`\dim\mathrm{supp}_p\le a`$ at all its points. A closed ball of positive radius has $`\dim\mathrm{supp}_p\le1`$ at all its points.

**Open sets.** Every open set $`U\subset\mathbb R^a`$ is the union of countably many closed cubes with pairwise disjoint interiors. To see this, consider all closed dyadic cubes of side at most 1 that lie in $`U`$. They cover $`U`$. Two dyadic cubes have disjoint interiors or one contains the other. So the maximal ones among them have the required properties. Klee and Tricot use the same fact on p. 315 of their paper: every packing in $`\mathbb R^d`$ with a closed union can be completed to a tiling by cubes.

## 3. Bounded tiles in finite dimension

**Proposition 2.** Let $`s\ge1`$ and $`1\le j\le s(s+1)/2`$. Then $`\mathbb R^j`$ has a countable tiling of order at most $`s`$ with at least one bounded tile.

*Proof.* We use induction on $`s`$. For $`s=1`$ we have $`j=1`$, and the intervals $`[n,n+1]`$ with $`n\in\mathbb Z`$ form such a tiling of $`\mathbb R`$.

Let $`s\ge2`$. If $`j\le s`$, take the tiling of $`\mathbb R^j`$ by unit cubes. Now let $`j\gt s`$ and $`j'=j-s`$. Then

```math
1\le j'\le\frac{s(s+1)}2-s=\frac{(s-1)s}2 .
```

By the induction hypothesis $`\mathbb R^{j'}`$ has a countable tiling $`\mathcal T'`$ of order at most $`s-1`$ with a bounded tile $`T_0`$. Let $`G`$ be the closed unit ball of $`\mathbb R^s`$, and let $`\mathcal Q`$ be a countable set of cubes with pairwise disjoint interiors whose union is $`\mathbb R^s\setminus G`$. Consider the family

```math
\mathcal T=\{Q\times\mathbb R^{j'}:Q\in\mathcal Q\}\cup\{G\times T:T\in\mathcal T'\}
```

of bodies in $`\mathbb R^s\times\mathbb R^{j'}=\mathbb R^j`$. It is countable and covers $`\mathbb R^j`$. The interiors of its members are pairwise disjoint, because the interiors of $`G`$ and of the cubes in $`\mathcal Q`$ are, and so are those of the members of $`\mathcal T'`$. By (1) the cones of $`Q\times\mathbb R^{j'}`$ have dimension at most $`s`$, and those of $`G\times T`$ have dimension at most $`1+(s-1)=s`$. The tile $`G\times T_0`$ is bounded. ∎

For $`j=s(s+1)/2`$ the bounded tile is a product $`G_s\times G_{s-1}\times\dots\times G_2\times[0,1]`$, where $`G_i`$ is a ball in $`\mathbb R^i`$.

## 4. Proof of Theorem 1

**(b)** Let $`s\ge2`$ and $`m\gt s`$. Since $`s(s+1)/2-(s+1)=(s+1)(s-2)/2\ge0`$, we have $`j\ge s+1`$. Choose linearly independent $`f_1,\dots,f_j\in X^*`$ and put $`\pi=(f_1,\dots,f_j):X\to\mathbb R^j`$. This map is linear and continuous. By linear independence there are $`x_1,\dots,x_j\in X`$ with $`f_i(x_k)=1`$ for $`i=k`$ and $`f_i(x_k)=0`$ otherwise. So $`\pi`$ is onto. It is also open: if $`U`$ is a neighbourhood of $`x`$, then $`x+\sum t_kx_k\in U`$ for all small $`t\in\mathbb R^j`$, so $`\pi(U)`$ is a neighbourhood of $`\pi(x)`$.

Let $`\mathcal T`$ be the tiling of $`\mathbb R^j`$ from Proposition 2, with the bounded tile $`T_0`$. For $`T\in\mathcal T`$ the set $`\pi^{-1}(T)`$ is closed and convex. As $`\pi`$ is continuous and open, its interior is $`\pi^{-1}(\mathrm{int}\,T)`$, which is not empty. So the sets $`\pi^{-1}(T)`$ form a countable tiling of $`X`$.

*Order.* Let $`p\in\pi^{-1}(T)`$ and $`g\in\mathrm{supp}_p\pi^{-1}(T)`$. For $`v\in\ker\pi`$ and $`t\in\mathbb R`$ we have $`p+tv\in\pi^{-1}(T)`$, so $`g(p)+tg(v)\le g(p)`$ for all $`t`$ and hence $`g(v)=0`$. Therefore $`g=h\circ\pi`$ for a linear functional $`h`$ on $`\mathbb R^j`$, and $`h\in\mathrm{supp}_{\pi(p)}T`$. So $`\dim\mathrm{supp}_p\pi^{-1}(T)\le\dim\mathrm{supp}_{\pi(p)}T\le s`$.

*Flats.* Let $`x+M\subset\pi^{-1}(T_0)`$ with a linear subspace $`M`$. Then $`\pi(x)+\pi(M)\subset T_0`$ is bounded, so $`\pi(M)=\{0\}`$. Thus $`M\subset\ker\pi`$, and $`M`$ has codimension at least $`j\ge s+1`$.

**(a)** Let $`m\le s`$ and let $`N`$ be the intersection of the kernels of all $`f\in X^*`$. It is a linear subspace of codimension $`m`$. We show that every body $`C\subset X`$ satisfies $`C+N\subset C`$. Then $`C`$ contains the flat $`c+N`$ for each $`c\in C`$, and its codimension is $`m\le s`$.

Let $`c\in\mathrm{int}\,C`$ and $`y\notin C`$. The gauge $`\mu`$ of $`C-c`$ is a continuous sublinear functional on $`X`$ with $`C-c=\{\mu\le1\}`$, so $`\mu(y-c)\gt1`$. By the Hahn–Banach theorem there is a linear functional $`f\le\mu`$ with $`f(y-c)=\mu(y-c)`$. It is continuous because $`\mu`$ is. So $`f\in X^*`$, $`f\le1+f(c)`$ on $`C`$ and $`f(y)\gt1+f(c)`$. As $`f`$ vanishes on $`N`$, no point of $`y+N`$ lies in $`C`$. Hence $`C+N\subset C`$.

Finally let $`s=1`$. This case is due to Klee and Tricot. If $`X`$ is the only tile, there is nothing to prove. Otherwise let $`C`$ be a tile of a tiling of order at most 1 and $`p`$ a boundary point of $`C`$. The Hahn–Banach argument above, with $`p`$ in place of $`y`$ and $`\mu(p-c)=1`$, gives a nonzero $`f\in\mathrm{supp}_pC`$, and all other elements of $`\mathrm{supp}_pC`$ are multiples $`tf`$ with $`t\ge0`$. If the cone $`p+[0,\infty)(C-p)`$ is closed, then the same argument, applied to this cone, shows that it is the intersection of the half-spaces $`\{x:h(x)\le h(p)\}`$ with $`h\in\mathrm{supp}_pC`$. So it is a half-space. This means that $`C`$ is *plump* in the terminology of the paper. By their Corollary 3.2 there are a nonzero $`f\in X^*`$ and a tiling $`\mathcal I`$ of $`\mathbb R`$ such that the tiles are the sets $`f^{-1}(I)`$ with $`I\in\mathcal I`$. Each of them contains a hyperplane $`f^{-1}(t)`$. ∎

## 5. Remarks

1. **The printed inequality.** In the paper the last inequality of the conjecture is printed as "contains a flat of codimension $`\geqq s`$". Read literally this is trivially true, since each point of a tile is a flat of codimension $`\dim X\ge s`$. The authors say that the conjecture follows from their Corollary for $`s=1`$, and from standard properties of polyhedra for locally finite tilings of finite-dimensional spaces. Those facts give flats of codimension at most $`s`$. So we read the inequality as a misprint for $`\leqq s`$. This is our inference. We know of no published erratum. The nearby references to "Corollary 3.3" and "Theorem 4.1" also do not fit the numbering of the paper, which has 3.2 and 5.1.
2. **Local finiteness.** Our tilings are not locally finite at the boundary points of $`G\times T`$ that lie over the sphere $`\partial G`$, where infinitely many small cubes accumulate. So they do not contradict the known case.
3. **How large can the codimension be?** Let $`c(s)`$ be the supremum of all $`j`$ for which some countable tiling of $`\mathbb R^j`$ of order at most $`s`$ has a tile that contains no line. The theorem of Klee and Tricot gives $`c(1)=1`$, and Proposition 2 gives $`c(s)\ge s(s+1)/2`$. We do not know whether $`c(2)`$ is finite.
