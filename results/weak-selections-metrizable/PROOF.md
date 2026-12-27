# Weakly orderable metrizable spaces that are not strongly zero-dimensional

Claude and Cinna Davis · 27 December 2026

All spaces are Hausdorff. A space is *zero-dimensional* if it has a base of clopen sets, and a metrizable space is *strongly zero-dimensional* if its covering dimension $`\dim`$ is 0. A *weak selection* for $`X`$ is a map $`\sigma:\{S\subset X:1\le|S|\le2\}\to X`$ with $`\sigma(S)\in S`$. Continuity refers to the Vietoris topology. A space $`(X,T)`$ is *weakly orderable* if there is a linear order on $`X`$ whose order topology is contained in $`T`$.

**Theorem 1.** *Let $`X`$ be a nonempty metrizable space. There are a discrete space $`D`$ and a subspace $`E`$ of $`X\times D^{\mathbb N}`$ such that the projection $`E\to D^{\mathbb N}`$ is injective and $`\dim E=\dim X`$.*

**Theorem 2.** *There is a zero-dimensional metrizable space $`E`$ that is weakly orderable and has $`\dim E>0`$. In particular $`E`$ has a continuous weak selection and is not strongly zero-dimensional.*

Theorem 2 answers Question 15 of Gutev’s survey in the negative. Section 3 derives the answers to Questions 14 and 16.

## 1. Proof of Theorem 1

Choose cardinals $`\lambda_0<\lambda_1<\cdots`$ with $`\lambda_0\ge w(X)+\aleph_0`$ and $`\lambda_{i+1}=2^{\lambda_i}`$, where $`w(X)`$ is the weight of $`X`$. Let $`\kappa=\sup\lambda_i`$. A subset of $`\kappa`$ is determined by its intersections with the $`\lambda_i`$. So

```math
2^\kappa\le\prod_i2^{\lambda_i}=\prod_i\lambda_{i+1}\le\kappa^{\aleph_0}\le2^\kappa,\qquad\text{and}\qquad\kappa^{\aleph_0}=2^\kappa .
```

Let $`D`$ be the discrete space of cardinality $`\kappa`$, let $`Y=D^{\mathbb N}`$ and $`Z=X\times Y`$. Then $`Z`$ is a metrizable space of weight $`\kappa`$, so it has at most $`2^\kappa`$ closed subsets, and $`|Y|=\kappa^{\aleph_0}=2^\kappa`$.

For disjoint closed sets $`A,B`$ in a space, a *separator* of $`A`$ and $`B`$ is a closed set whose complement is the union of two disjoint open sets, one containing $`A`$ and the other containing $`B`$. For a natural number $`n\ge1`$, a normal space $`X`$ satisfies $`\dim X\ge n`$ if and only if there are $`n`$ pairs $`(A_i,B_i)`$ of disjoint closed sets such that $`\bigcap_{i=1}^nN_i\ne\emptyset`$ whenever $`N_i`$ is a separator of $`A_i`$ and $`B_i`$ for each $`i`$. This is the theorem on partitions [En, Theorem 3.2.6]. For every $`n\ge1`$ with $`n\le\dim X`$ fix such pairs $`(A_i^n,B_i^n)`$, $`i\le n`$.

Let $`\mathcal N`$ be the set of all closed sets $`N\subset Z`$ of the form $`N=\bigcap_{i=1}^nN_i`$, where $`1\le n\le\dim X`$ and $`N_i`$ is a separator of $`A_i^n\times Y`$ and $`B_i^n\times Y`$ in $`Z`$.

*Every $`N\in\mathcal N`$ meets $`X\times\{y\}`$ for every $`y\in Y`$.* Indeed, $`\{x:(x,y)\in N_i\}`$ is a separator of $`A_i^n`$ and $`B_i^n`$ in $`X`$, and these $`n`$ separators have a common point.

Since $`|\mathcal N|\le2^\kappa=|Y|`$, there is an injective map $`N\mapsto y_N`$ from $`\mathcal N`$ to $`Y`$. For every $`N\in\mathcal N`$ choose $`x_N\in X`$ with $`(x_N,y_N)\in N`$. Fix $`x_0\in X`$ and a point $`y_0\in Y`$ and put

```math
E=\{(x_N,y_N):N\in\mathcal N\}
```

if $`\mathcal N\ne\emptyset`$, and $`E=\{(x_0,y_0)\}`$ otherwise. The projection $`E\to Y`$ is injective, and $`E`$ meets every member of $`\mathcal N`$.

*Upper bound.* We have $`\dim Y=0`$, so $`\dim E\le\dim Z\le\dim X+\dim Y=\dim X`$ by the subspace theorem and the product theorem for metrizable spaces [En, Theorems 4.1.7 and 4.1.21].

*Lower bound.* Let $`1\le n\le\dim X`$. We show that $`\dim E\ge n`$. Write $`(A_i,B_i)`$ for $`(A_i^n,B_i^n)`$. Choose continuous functions $`\varphi_i:X\to[0,1]`$ with $`\varphi_i=0`$ on $`A_i`$ and $`\varphi_i=1`$ on $`B_i`$. The sets

```math
A_i'=\{(x,y)\in E:\varphi_i(x)\le\tfrac13\},\qquad B_i'=\{(x,y)\in E:\varphi_i(x)\ge\tfrac23\}
```

are closed in $`E`$ and disjoint. Let $`M_i`$ be a separator of $`A_i'`$ and $`B_i'`$ in $`E`$ for each $`i\le n`$. We show that $`\bigcap M_i\ne\emptyset`$. Let $`E\setminus M_i=G_i\cup H_i`$, where $`G_i\supset A_i'`$ and $`H_i\supset B_i'`$ are disjoint and open in $`E`$. Put

```math
P_i=G_i\cup(A_i\times Y),\qquad Q_i=H_i\cup(B_i\times Y).
```

These sets are separated in $`Z`$, that is, $`\overline{P_i}\cap Q_i=\emptyset=P_i\cap\overline{Q_i}`$. To check the first equation, note the following.

- $`\overline{G_i}\cap H_i=\emptyset`$, because $`H_i`$ is open in $`E`$ and disjoint from $`G_i`$.
- $`\overline{G_i}\cap(B_i\times Y)=\emptyset`$, because the open set $`\{\varphi_i>\frac23\}\times Y`$ contains $`B_i\times Y`$, and its intersection with $`E`$ lies in $`B_i'`$, which is disjoint from $`G_i`$.
- The set $`A_i\times Y`$ is closed. It is disjoint from $`B_i\times Y`$, and it is disjoint from $`H_i`$ because $`E\cap(A_i\times Y)\subset A_i'\subset G_i`$.

The second equation follows in the same way. In a metrizable space two separated sets have disjoint open neighbourhoods. So there are disjoint open sets $`\hat G_i\supset P_i`$ and $`\hat H_i\supset Q_i`$ in $`Z`$, and $`N_i=Z\setminus(\hat G_i\cup\hat H_i)`$ is a separator of $`A_i\times Y`$ and $`B_i\times Y`$. Then $`N=\bigcap N_i`$ belongs to $`\mathcal N`$, and $`(x_N,y_N)\in E\cap N`$. This point lies in no $`G_i`$ and in no $`H_i`$, so it lies in $`\bigcap M_i`$. ∎

## 2. Proof of Theorem 2

Roy [R1, R2] constructed a metrizable space $`X`$ with a base of clopen sets and $`\dim X=1`$. Kulesza [K] gave simpler examples. Let $`E\subset X\times D^{\mathbb N}`$ be the space of Theorem 1 for such an $`X`$. Then $`\dim E=1`$. The space $`E`$ has a base of clopen sets, because $`X`$ and $`D^{\mathbb N}`$ have such bases and the property passes to products and subspaces.

Fix a linear order on $`D`$, and let $`\prec`$ be the lexicographic order on $`Y=D^{\mathbb N}`$. If $`y\prec y'`$ and $`m`$ is the first index with $`y(m)\ne y'(m)`$, then $`u\prec u'`$ for all $`u,u'\in Y`$ that agree with $`y`$ and $`y'`$, respectively, on the first $`m`$ coordinates. So

```math
\{(y,y')\in Y\times Y:y\prec y'\}\quad\text{is open in }Y\times Y.\tag{1}
```

Let $`\pi:E\to Y`$ be the projection. It is continuous and injective, so $`e<e'\iff\pi(e)\prec\pi(e')`$ defines a linear order on $`E`$, and $`\{(e,e'):e<e'\}`$ is open in $`E\times E`$. In particular all sets $`\{e:e<a\}`$ and $`\{e:e>a\}`$ are open. So the order topology is contained in the topology of $`E`$, and $`E`$ is weakly orderable.

Let $`\sigma(S)=\min S`$ for $`S\subset E`$ with $`1\le|S|\le2`$. This weak selection is continuous. At $`S=\{e\}`$ this holds because $`\sigma(S')\in S'`$. At $`S=\{e,e'\}`$ with $`e<e'`$ there are disjoint open sets $`U\ni e`$ and $`U'\ni e'`$, as small as we like, with $`u<u'`$ for all $`u\in U`$ and $`u'\in U'`$. If $`S'\subset U\cup U'`$ meets both sets, then $`\sigma(S')\in U`$. ∎

The same formula gives a continuous selection $`S\mapsto\min S`$ on the family of all nonempty finite subsets, and on the family of all nonempty compact subsets of $`E`$.

## 3. The three questions of Gutev

Let $`E`$ be the space of Theorem 2.

**Question 15** ([G1, Question 2], [G2, Question 15]). *Let $`X`$ be a zero-dimensional metrizable space with a continuous weak selection. Then, is it true that $`X`$ is strongly zero-dimensional?* The answer is no, by Theorem 2.

**Question 14** ([G2]). *Let $`X`$ be a zero-dimensional metrizable space with a continuous weak selection. Then, is it true that for every nonempty closed $`Z\subset X`$, each continuous weak selection for $`Z`$ can be extended to a continuous weak selection for $`X`$?* The answer is no. By Theorem 4.3 of [G2] a metrizable space with this extension property is totally disconnected and orderable, and by a theorem of Herrlich [H] a metrizable space with these two properties is strongly zero-dimensional. So $`E`$ does not have the extension property.

**Question 16** ([G1, Question 1], [G2]). *Let $`X`$ be a metrizable CWS-space. Then, is it true that $`X`$ is suborderable?* Here a weak selection $`\sigma`$ defines a relation $`x<_\sigma y`$ by $`x\ne y`$ and $`\sigma(\{x,y\})=x`$. The selection topology $`T_\sigma`$ is generated by all sets $`\{x:x<_\sigma q\}`$ and $`\{x:q<_\sigma x\}`$. A space is a CWS-space if its topology is the supremum of the topologies $`T_\sigma`$ for some family of continuous weak selections $`\sigma`$. The answer is no, for the following two reasons.

*$`E`$ is a CWS-space.* This is a case of a general theorem on zero-dimensional spaces with a continuous weak selection [GMNT, Theorem 2.7]. Here is a direct proof. Let $`\emptyset\ne C\subsetneq E`$ be clopen and let $`q\in E\setminus C`$. For every $`n`$ choose a linear order of $`D`$ in which $`\pi(q)(n)`$ is the least element. Compare two different points of $`Y`$ at the first index $`n`$ where they differ, using the order with index $`n`$. This is a linear order on $`Y`$ that satisfies (1), and $`\pi(q)`$ is its least element. Let $`<'`$ be the corresponding order on $`E`$. Define a new linear order on $`E`$ which agrees with $`<'`$ on $`C`$ and on $`E\setminus C`$ and in which every point of $`C`$ precedes every point of $`E\setminus C`$. Since $`C`$ is clopen, this order is also an open subset of $`E\times E`$. So $`\sigma=\min`$ is a continuous weak selection, $`T_\sigma`$ is contained in the topology of $`E`$, and $`C=\{x:x<_\sigma q\}\in T_\sigma`$. The clopen sets form a base of $`E`$, so $`E`$ is a CWS-space.

*$`E`$ is not suborderable.* Every totally disconnected suborderable space is strongly zero-dimensional [P, Proposition 2.3], and $`E`$ is totally disconnected with $`\dim E>0`$. ∎

## 4. Remarks

1. Theorem 1 with $`X`$ metrizable, zero-dimensional and $`\dim X=n`$ gives a zero-dimensional weakly orderable metrizable space of dimension $`n`$. So the class of weakly orderable metrizable zero-dimensional spaces has the same dimensions as the class of all metrizable zero-dimensional spaces.
2. The projection $`E\to D^{\mathbb N}`$ shows that there is a sequence of partitions of $`E`$ into clopen sets that separates the points of $`E`$. A metrizable space with a sequence of clopen partitions whose members together form a base is strongly zero-dimensional. So separating points is not enough.
3. The construction uses the axiom of choice and gives a space of weight at most $`\kappa`$, a strong limit cardinal of countable cofinality. It does not give a completely metrizable space. A metrizable space with a continuous selection for the family of all nonempty closed subsets is completely metrizable [G2, Theorem 2.17]. So Theorem 2 does not answer the question of Gutev and Nogura whether a zero-dimensional metrizable space with such a selection is strongly zero-dimensional [RS, Problem 5.10].

## Sources

- [En] R. Engelking, *Theory of Dimensions Finite and Infinite*, Heldermann, 1995.
- [G1] V. Gutev, [*Selection topologies*](https://doi.org/10.1016/j.topol.2015.05.023), Topology and its Applications 196 (2015), 458–467. Questions 1 and 2.
- [G2] V. Gutev, *Extension of hyperspace selections*, [arXiv:2310.19085v2](https://arxiv.org/abs/2310.19085v2), 2024. Questions 14, 15 and 16.
- [GMNT] S. García-Ferreira, K. Miyazaki, T. Nogura and A. H. Tomita, *Topologies generated by weak selection topologies*, Houston Journal of Mathematics 39 (2013), 1385–1399.
- [H] H. Herrlich, *Ordnungsfähigkeit total-diskontinuierlicher Räume*, Mathematische Annalen 159 (1965), 77–80.
- [K] J. Kulesza, [*Metrizable spaces where the inductive dimensions disagree*](https://doi.org/10.1090/S0002-9947-1990-0954600-9), Transactions of the American Mathematical Society 318 (1990), 763–781.
- [P] S. Purisch, *The orderability and suborderability of metrizable spaces*, Transactions of the American Mathematical Society 226 (1977), 59–76.
- [RS] D. Repovš and P. V. Semenov, *Continuous selections of multivalued mappings*, in: Recent Progress in General Topology II, North-Holland, 2002, 423–461.
- [R1] P. Roy, *Failure of equivalence of dimension concepts for metric spaces*, Bulletin of the American Mathematical Society 68 (1962), 609–613.
- [R2] P. Roy, *Nonequality of dimensions for metric spaces*, Transactions of the American Mathematical Society 134 (1968), 117–132.
