# Extreme offsets in the graphs of plateaued APN maps

This note gives partial results for [Mihaila–Thornburgh, Open Problem 8.2](https://arxiv.org/pdf/2509.02280v3#page=26) ([journal version](https://doi.org/10.1007/s12095-026-00908-9)). The general minimum is still open. The [concentration theorem](concentration.md) gives a stronger asymptotic bound outside an exceptional set for quadratic maps.

## Setup

Write $`n=2m`$, $`Q=2^n`$, $`q=2^m`$, $`r=q/2`$. Assume $`m\ge3`$. Let $`F:V\to Y`$ be a map between binary spaces of dimension $`n`$. APN means that for each nonzero $`a`$, the derivative $`F(x+a)+F(x)`$ takes every value at most twice. For each nonzero mask $`v\in Y^\vee`$, the Walsh coefficients are

```math
\sum_{x\in V}(-1)^{v(F(x))+b(x)},\qquad b\in V^\vee .
```

Plateaued means that the nonzero coefficients at each fixed $`v`$ have a common absolute value $`\lambda_v`$. Parseval makes $`\lambda_v^2`$ a power of two at least $`Q`$. Write $`\lambda_v^2=Q2^{k_v}`$, so $`k_v`$ is even. A mask with $`k_v=0`$ is bent. Define

```math
E=\{0\}\cup\{v\ne0:k_v>0\},\quad
w_v=(2^{k_v}-1)/3\ (v\ne0),\quad w_0=0,\quad
T=(Q-1)/3.
```

For $`t\in Y\setminus\{0\}`$ let $`H_t=\{v:v(t)=0\}`$. For a plateaued APN map the number $`\mu_t`$ of unordered triples of distinct graph points summing to $`(x,F(x)+t)`$ is independent of $`x`$. [Mihaila–Thornburgh, Proposition 4.8, Corollary 4.9, Lemma 4.12 and Theorem 4.13](https://arxiv.org/pdf/2509.02280v3#page=12) give

```math
\sum_v w_v=T,\qquad
\mu_t=\sum_{v\in H_t}w_v\ \ge\ |E\cap H_t|-1\ \ge\ r-1.
```

If $`|E\cap H_t|=r`$, this section is an $`(m-1)`$-dimensional linear subspace. The indicator of $`E`$ has algebraic degree at most $`m`$ by [Carlet–Thornburgh, Lemma 5.3](https://arxiv.org/pdf/2608.23888v2#page=26). The first two nonzero binary Reed–Muller weights on $`H_t`$ therefore leave a gap from $`r`$ to $`3r/2`$ for $`m\ge3`$. We use this [earlier reduction in #1753](https://github.com/1337isnot1337/solved-conjectures/issues/1753#issuecomment-7648840193). See also [Rowen, Theorem 2](https://github.com/studio-quire/findings/blob/e56267363312834281aa6634d2108c622455086d/bent-components-rm.md) for the weight argument.

## A common space for all minimal sections

**Theorem 1.** Each of the following sets, if nonempty, is an affine subspace of $`Y`$ avoiding zero.

```math
\mathcal P=\{t\ne0:|E\cap H_t|=r\},
\qquad
\mathcal T=\{t\ne0:\mu_t=r-1\}.
```

If $`|\mathcal P|\ge2`$, there is a unique linear $`m`$-space $`X\subseteq Y^\vee`$ containing all the sections for $`t\in\mathcal P`$. For $`D=E\mathbin{\triangle}X`$ we have

```math
\mathcal P=\{t:v(t)=1\ \text{for every } v\in D\},
\quad
\mathcal T=\{t\in\mathcal P:v(t)=1\ \text{whenever } k_v\ge4\}.
```

In particular $`\mathcal P`$ has at most $`2^{m-1}`$ elements. Outside it the bound improves to $`3r/2-1`$. For quadratic APN maps $`|\mathcal P|\le 2^{m-3}`$.

**Proof.** Every positive $`w_v`$ is 1 modulo 4. Thus $`|E|\equiv T+1\equiv2\pmod4`$. We will use the following elementary divisibility. A Boolean polynomial of degree at most $`b`$ in $`a>2b`$ variables with $`a\ge2`$ has weight divisible by four. Indeed expand its exclusive-or of squarefree monomials modulo four as their integer sum minus twice the sum of pairwise products. Monomials contribute multiples of four when $`a\ge2`$, and pairwise products have even weight.

Consequently $`E`$ cannot lie in a linear hyperplane. Otherwise its indicator would be a linear-coordinate factor $`1+x_1`$ times a polynomial of degree at most $`m-1`$ in $`2m-1`$ remaining coordinates. The factorization follows by expanding the unique multilinear representation in $`x_1`$, and would imply $`4\mid |E|`$.

Take distinct $`s,t\in\mathcal P`$. Put $`W_s=E\cap H_s`$, $`W_t=E\cap H_t`$. If the sections agreed, $`E`$ would lie in $`H_{s+t}`$. They are therefore distinct, and

```math
J=W_s\cap H_t=W_s\cap W_t=W_t\cap H_s
```

has dimension $`m-2`$. Put $`X=W_s+W_t`$, of dimension $`m`$. We have $`X\cap H_s=W_s`$ and likewise at $`t`$. Hence $`D=E\mathbin{\triangle}X`$ lies in $`A=\{v:v(s)=v(t)=1\}`$. Its indicator has degree at most $`m`$, since this holds also for $`X`$. Factoring out the two coordinate functions defining $`A`$ leaves degree at most $`m-2`$ on $`2m-2`$ variables. Thus $`4\mid |D|`$ and

```math
|E|=q+|D|-2|X\cap D|
\quad\Longrightarrow\quad |X\cap D|\ \text{is odd}.
```

Let $`u`$ be any third member of $`\mathcal P`$. Its section $`W_u`$ meets each of $`W_s,W_t`$ in dimension $`m-2`$. If $`W_u`$ is not contained in $`X`$, the two intersections must coincide, since otherwise they span $`W_u`$. So both equal $`J`$, and $`W_u\cap X=J`$. On $`X`$ evaluation at $`u`$ then has the same kernel on each of $`W_s,W_t`$ as evaluation at $`s+t`$. Over the binary field these restrictions agree, so $`X\cap A\subset H_u`$. But $`E\cap H_u\cap X=J`$ is disjoint from $`A`$. This would make $`X\cap D=X\cap A`$ of even size $`2^{m-2}`$, a contradiction.

Thus $`W_u\subset X`$. In fact $`W_u=X\cap H_u`$, since $`W_s`$ is not contained in $`H_u`$. All of $`D`$ therefore evaluates to one at $`u`$. Conversely this condition makes the sections of $`E`$ and $`X`$ agree, and the section of $`X`$ is proper since $`X\cap D`$ is nonempty. This proves the formula for $`\mathcal P`$. The condition for $`\mathcal T`$ follows because each nonzero mask in the section must have weight one. Singletons require no argument.

Write $`d=\dim\langle\mathcal P\rangle`$ for nonempty $`\mathcal P`$, so $`|\mathcal P|=2^{d-1}`$. For $`d\ge2`$ the indicator of $`D`$ is supported on the codimension-$`d`$ affine space requiring evaluation one on a basis chosen from $`\mathcal P`$. Factoring as before shows $`d\le m`$. For $`d=m`$ the remaining factor is constant one. For $`d=m-1`$ it is affine linear and cannot be constant one, since the intersection of that ambient affine space with $`X`$ has even size. In both cases $`D`$ is an affine $`m`$-space meeting $`X`$ in exactly one point by the odd intersection. Then $`|E|=2q-2`$. For quadratic APN maps this is excluded by [Rowen, Theorem 5](https://github.com/studio-quire/findings/blob/e56267363312834281aa6634d2108c622455086d/bent-components-rm.md), counting the extra zero mask in $`E`$. This gives the quadratic bound. The claim outside $`\mathcal P`$ follows from the weight gap above.

**Two consequences.** If $`s,t\in\mathcal T`$ are distinct, then $`\mu_{s+t}=T-r`$. Indeed precisely the symmetric difference of their sections contributes outside $`H_{s+t}`$, all with weight one. Also, if all nonzero masks have $`k_v\le2`$, then $`|\mathcal T|\le1`$. In that case $`|E|=(Q+2)/3`$. Two minimal sections would give $`|E|\le Q/4+3r/2`$ by counting the complement of their union in mask space and the size of their union in $`E`$. This is impossible for $`q\ge16`$. For $`q=8`$, two such sections force $`d\ge m-1`$ and $`|E|=2q-2`$, again impossible.

## Symmetries and the size of a small level

**Theorem 2.** If an odd number $`j`$ of distinct offsets with common value $`\mu`$ sum to zero, then $`\mu\ge T/j`$. In particular, if an invertible linear map $`L`$ of $`Y`$ preserves the multiplicities and has no nonzero fixed vector, then for every nonzero $`t`$,

```math
\mu_t\ge\frac{Q-1}{3(2m+1)}.
```

The symmetry hypothesis holds, for example, if $`F(Px)=LF(x)+R(x)`$ for an affine permutation $`P`$ of $`V`$, an affine $`R:V\to Y`$ and such an $`L`$. In this case the affine graph automorphism $`(x,y)\mapsto(Px,Ly+R(x))`$ takes offset $`t`$ to $`Lt`$ and preserves triple sums.

**Proof.** At least one of the offsets in an odd dependence must annihilate any given mask. Adding the hyperplane sums therefore gives $`j\mu\ge T`$. For the second assertion let $`U`$ be the span of the $`L`$-orbit of $`t`$. If there were no odd dependence in this orbit, taking every orbit member to one would define a linear functional on $`U`$. It would be invariant under $`L`$ and vanish on $`(L-I)U=U`$, a contradiction. A shortest odd dependence is a circuit, since any proper dependence either has odd size itself or can be deleted. Its size is at most $`\dim U+1`$.

More generally, every set of offsets with values strictly below $`T/(2m+1)`$ lies in an affine hyperplane avoiding zero, by the same odd-dependence argument without equal multiplicities. A stronger dimension bound for small values in the quadratic case is proved in the [companion note](concentration.md).

## A six-dimensional obstruction

We give a local calculation explaining the failure of equality in dimension six. The [previous computation](https://github.com/1337isnot1337/solved-conjectures/issues/1753#issuecomment-7648840193) used the known APN representatives. Here it is enough to test alternating forms on the projected output, with no need to enumerate extensions to an APN map.

For quadratic $`F`$ define $`B(a,b)=F(a+b)+F(a)+F(b)+F(0)`$ and $`A_v=v\circ B`$. Each $`A_v`$ is an alternating form with radical of dimension $`k_v`$. For nonzero $`a`$, the map $`B(a,\cdot)`$ has kernel $`\{0,a\}`$ by APN, hence its image is annihilated by exactly one nonzero mask. Thus the radicals for distinct nonzero masks meet trivially.

Suppose $`m=3`$ and equality holds. The five-dimensional space $`H_t`$ contains a plane $`W`$ of masks whose three nonzero forms each have rank four. Every mask outside $`W`$ in $`H_t`$ gives an invertible form. In particular the map to forms is injective. Choose a basis $`A,B`$ of the image of $`W`$, with respective radicals $`R_1,R_2`$, and write $`R_3=\ker(A+B)`$. In the symplectic quotient by $`R_3`$, the images of $`R_1,R_2`$ are orthogonal two-spaces, hence mutual orthogonal complements. Their intersection is the radical of a form on a two-space, of dimension zero or two. Equivalently $`\dim(R_3\cap(R_1+R_2))`$ is zero or two.

* In the first case the three planes are in direct sum. Both forms vanish across distinct planes. For example, on $`R_2\times R_3`$ we have $`B=0`$ and $`A+B=0`$, so $`A=0`$. In bases of these planes, the forms are $`A=34+56`$ and $`B=12+56`$, writing $`ij`$ for the elementary alternating pair of positions $`i,j`$.
* In the second case $`R_3`$ is the graph of an isomorphism between $`R_1,R_2`$. Choose bases so that it is the diagonal. Both forms vanish on $`R_1+R_2`$ by their radicals and the diagonal relation. The pairing of $`R_2`$ with a complementary two-space under $`A`$ is perfect, and in the chosen coordinates it equals the pairing of $`R_1`$ with that two-space under $`B`$. Choose a dual basis of the complement. Adding a vector of $`R_2`$ to its first basis vector kills the remaining alternating entry of $`A`$ there, and adding one of $`R_1`$ does the same for $`B`$. Thus $`A=35+46`$, $`B=15+26`$.

Call a coset modulo this plane good if all four matrices in it are invertible. A three-space in the quotient with every nonzero element good would be necessary. The [exact enumeration](check.py) gives the following counts.

| Radical intersection dimension | Good cosets | Two-spaces with all nonzero cosets good | Three-spaces of this kind |
| --- | ---: | ---: | ---: |
| 0 | 288 | 672 | 0 |
| 2 | 304 | 768 | 0 |

The script determines invertibility by binary row reduction. It tests every pair of good cosets with good sum, then every possible third generator. A dependent triple automatically fails because the zero coset is not good. The two-space counts divide the pair counts by three. Hence the six-dimensional minimum for quadratic APN maps is at least five, using oddness of $`\mu_t`$ from the even cardinality of every section of $`E`$.

This calculation does not settle the larger dimensions. The binary cube map on four variables attains the old bound, as reproduced by the script.
