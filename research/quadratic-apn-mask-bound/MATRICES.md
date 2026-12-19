# Large radicals cannot be dense in a flat

We prove the matrix step in [the non-bent component bound](PROOF.md). All vector spaces are over the binary field.

**Matrix lemma.** Let $`m\to\infty`$ and let $`b\mapsto A_b`$ be a linear family of alternating bilinear forms on a space $`V`$ of dimension $`2m`$, indexed by another vector space. The following three conditions cannot hold together along a sequence.

1. A set $`S`$ of at least $`2^{m-o(m)}`$ indices lies in an affine flat of dimension $`m+o(m)`$.
2. Each $`A_b`$ for $`b\in S`$ has nullity $`m+o(m)`$, uniformly in $`b`$.
3. For $`b,c\in S`$ distinct, $`\ker A_b\cap\ker A_c=0`$.

There is no disjointness hypothesis on any other pair. We argue by contradiction. A matrix estimate up to rank $`o(m)`$ means the difference has that rank bound. Errors add under sums and products, by telescoping. We use only boundedly many operations on each estimate. All little-oh estimates are uniform in the displayed vectors and forms.

## 1. Normalize a pair of forms

Let $`H`$ be the direction space of the flat, with $`k=\dim H=m+o(m)`$. We can choose $`d\in H\setminus\{0\}`$ such that $`E=S\cap(S+d)`$ has density $`\eta=|E|/|H|\ge 2^{-o(m)}`$ in the flat. Indeed the sum of the intersection sizes over nonzero differences is $`|S|(|S|-1)`$.

Call $`u\in H`$ popular if $`|E\cap(E+u)|\ge\eta^2|H|/2`$. At least half of the ordered pairs in $`E^2`$ have popular difference. Fix $`a\in E`$ so that

```math
B=\{u\in H:a+u\in E,\ u\text{ popular}\}
```

has size at least $`|E|/2`$. Thus $`|B|\ge 2^{m-o(m)}`$.

For any two distinct $`b,c\in S`$, the map $`z\mapsto A_b z=A_c z`$ on $`\ker A_{b+c}`$ is injective by disjointness, and takes values in the annihilator of $`\ker A_b+\ker A_c`$. Thus

```math
\dim\ker A_{b+c}=o(m).
\tag{1}
```

In particular this holds for $`d`$. Choose a nonsingular alternating form $`J`$ differing from $`A_d`$ by rank $`o(m)`$, by adding a symplectic form on its even-dimensional radical and extending the addition by zero on a complement. Use $`J`$ to identify $`V^\vee`$ with $`V`$ and write

```math
T_u=J^{-1}A_u .
```

The $`T_u`$ are linear in the index, self-adjoint for $`J`$, and $`J(x,T_u x)=0`$. Further, $`T_d`$ differs from the identity by rank $`o(m)`$.

For $`b\in E`$, $`T_b`$ is zero on $`\ker A_b`$ and agrees with $`T_d`$ on $`\ker A_{b+d}`$. It follows on their sum of codimension $`o(m)`$, and hence on the whole space, that

```math
\mathop{\mathrm{rank}}(T_b^2+T_b)=o(m).
```

Choose a nondegenerate subspace $`V_1\subseteq\ker A_a`$ of dimension $`m+o(m)`$ for $`J`$. This is possible because the restrictions of $`A_d`$ and $`A_{a+d}`$ to $`\ker A_a`$ agree, and the latter has radical there of dimension $`o(m)`$. In fact a vector of that restricted radical maps under $`A_{a+d}`$ into the annihilator of the sum of the two kernels, injectively. The perturbation from $`A_d`$ to $`J`$ loses at most $`o(m)`$ more in rank.

Let $`V_2=V_1^\perp`$ for $`J`$ and $`P`$ be projection onto $`V_2`$ along $`V_1`$. Then $`T_a`$ differs from $`P`$ by rank $`o(m)`$. Indeed $`T_a`$ is zero on $`V_1`$, while $`\ker A_{a+d}`$ meets $`V_2`$ in codimension $`o(m)`$ in each. The last assertion follows because $`A_d`$ pairs the two original kernels to zero, and $`J-A_d`$ has small rank.

Define the block diagonal part and its first block by

```math
L_u=T_u+PT_u+T_uP,\qquad M_u=L_u|_{V_1}.
```

Both families are linear. For every $`u\in E+a`$, expanding the preceding square estimate at $`a+u`$ and $`a`$ gives

```math
\mathop{\mathrm{rank}}(T_u^2+L_u)=o(m).
\tag{2}
```

The restriction to $`E+a`$ matters. We use it only there.

## 2. A subspace for each shift

For $`v,w\in H`$ write $`\beta(v,w)=T_vT_w+T_wT_v`$. This commutator is bilinear, symmetric and zero on the diagonal. Fix $`v\in B`$. For at least $`\eta^2|H|/2`$ choices of $`w\in H`$ both $`w,w+v`$ lie in $`E+a`$. Adding (2) at $`v,w,w+v`$ shows that $`\beta(v,w)`$ has rank $`o(m)`$ for these choices.

Consider the trilinear form

```math
R_v(w,y,x)=J(y,\beta(v,w)x),\qquad (w,y,x)\in H\times V\times V.
```

By averaging over $`y`$ first, its bias satisfies

```math
\mathbb E_{w,y,x}(-1)^{R_v(w,y,x)}
=\mathbb E_w 2^{-\mathop{\mathrm{rank}}\beta(v,w)}\ge 2^{-o(m)}.
```

Thus its analytic rank, the negative binary logarithm of the bias, is $`o(m)`$. By [Lampert, Theorem 1.2](https://arxiv.org/pdf/2404.19704v2#page=2), or [Chen and Ye, Theorem 1.1](https://arxiv.org/pdf/2611.30721v1#page=2), its partition rank is $`o(m)`$. Each term of a partition rank decomposition of a trilinear form is a linear factor in one variable times a bilinear factor in the others. Intersect the kernels of the linear factors separately in each variable. We obtain subspaces $`W_v\le H`$, $`Y_v,X_v\le V`$, each of codimension $`o(m)`$, with

```math
R_v(W_v,Y_v,X_v)=0.
\tag{3}
```

We may include $`v`$ in $`W_v`$ since $`\beta(v,v)=0`$. For every $`w\in W_v`$ the rank of $`\beta(v,w)`$ is $`o(m)`$. Indeed it maps $`X_v`$ into $`Y_v^\perp`$. We use these subspaces separately for each $`v`$.

## 3. Counting equal images

Join distinct $`v,w\in B`$ if $`w\in W_v`$ or $`v\in W_w`$. Let $`\alpha`$ be the independence number of this graph. If $`l=o(m)`$ bounds the codimensions of the $`W_v`$, then

```math
\alpha\le\sum_{j=0}^l\binom{k}{j}=2^{o(m)}.
\tag{4}
```

Indeed the indicators of $`W_v`$ for vertices of an independent set restrict to the identity matrix on that set. Each indicator is a binary polynomial of degree at most $`l`$, a product of one plus each defining linear form. Count the multilinear monomials, using $`\sum_{j\le l}\binom{k}{j}\le(ek/l)^l`$ for $`1\le l\le k/2`$.

On each edge we have

```math
\mathop{\mathrm{rank}} M_{v+w}\ge m-o(m).
\tag{5}
```

To prove this, note that $`a+v,a+w`$ are distinct elements of $`S`$. By (1), $`T_{v+w}`$ has nullity $`o(m)`$, and so does its square, since squaring at most doubles nullity. Now $`T_{v+w}^2=T_v^2+T_w^2+\beta(v,w)`$. By (2) at the two endpoints and the edge condition, this differs from $`L_{v+w}`$ by rank $`o(m)`$. Its first block $`M_{v+w}`$ therefore has nullity $`o(m)`$. This uses no assumption that $`v+w\in E+a`$.

For $`x\in V_1`$ define the linear map $`\phi_x:H\to V_1`$ by $`\phi_x(v)=M_v x`$, and write $`r_x`$ for its rank. Count ordered adjacent pairs in $`B`$ having equal images under $`\phi_x`$, including all diagonal pairs as well. Denote the count by $`D_x`$. In a fiber of size $`t`$ the contribution is at least $`t^2/\alpha`$. Indeed if the graph on the fiber has degrees $`d_i`$, the expected number of vertices preceding all their neighbors in a random ordering is $`\sum_i 1/(1+d_i)\le\alpha`$, since those vertices are independent. Apply Cauchy–Schwarz to $`\sum_i (1+d_i)`$. There are at most $`2^{r_x}`$ fibers, so a second use of Cauchy–Schwarz gives

```math
D_x\ge\frac{|B|^2}{\alpha\,2^{r_x}} .
```

On the other hand (5) bounds the probability of equal images on each edge for uniform $`x`$. Hence

```math
\mathbb E_x D_x\le |B|+|B|^2 2^{-m+o(m)},
\qquad
\mathbb E_x 2^{-r_x}\le 2^{-m+o(m)}
\tag{6}
```

by (4) and the size of $`B`$.

## 4. Two estimates for the same radical

Pull back $`J|_{V_1}`$ by $`\phi_x`$ to the alternating form

```math
g_x(v,w)=J(M_vx,M_wx),\qquad v,w\in H .
```

A nondegenerate form on $`V_1`$ restricts to rank at least $`2r_x-\dim V_1`$ on a subspace of dimension $`r_x`$. The pullback has the same rank as the restriction to the image. By (6) and Markov's inequality, $`r_x\ge 3m/4`$ except with probability at most $`2^{-m/4+o(m)}`$. Thus for uniform independent $`x,v`$,

```math
\Pr_{x\in V_1,\ v\in H}(v\in\mathop{\mathrm{rad}}g_x)
=\mathbb E_x 2^{-\mathop{\mathrm{rank}}g_x}
\le 2^{-m/4+o(m)} .
\tag{7}
```

For the opposite estimate fix any $`v\in B`$. Restrict $`x`$ to the subspace

```math
V_1\cap X_v\cap T_v^{-1}(Y_v)\cap\ker(L_v+T_v^2)
```

of codimension $`o(m)`$ in $`V_1`$, using (2) and (3). For every $`w\in W_v`$ we obtain

```math
\begin{aligned}
g_x(v,w)
&=J(L_v x,T_w x)
\\ &=J(T_v x,T_v T_w x)
\\ &=J(T_v x,T_w T_v x)=0 .
\end{aligned}
```

The first line uses orthogonal projection onto $`V_1`$. The second uses self-adjointness, the third uses (3) with $`y=T_vx`$, and the last equality uses alternation of $`A_w`$.

It remains to impose the equations $`g_x(v,w)=0`$ for at most $`l`$ representatives of a basis of $`H/W_v`$. Each is a polynomial of degree at most two in $`x`$ with zero constant term. On the subspace just obtained, the product of one plus each of those polynomials takes value one at zero. By the [minimum weight bound](PROOF.md) its support has relative size at least $`2^{-2l}`$. Thus for every $`v\in B`$,

```math
\Pr_{x\in V_1}(v\in\mathop{\mathrm{rad}}g_x)\ge 2^{-o(m)} .
```

The density of $`B`$ in $`H`$ is at least $`2^{-o(m)}`$. Averaging contradicts (7), proving the matrix lemma.

## 5. A weaker bound with an elementary matrix step

For comparison, one can still get $`|N_F|\ge c' 2^m m/\log(2m)`$ without invoking a trilinear rank theorem. The rest of the [main proof](PROOF.md), including its additive combinatorics inputs, stays the same. Suppose $`C=|E_{\mathrm{masks}}|/2^m`$ satisfies $`C\log(2m)=o(m)`$, where $`E_{\mathrm{masks}}`$ is the full mask set including zero from that proof. The flat has dimension $`m+O(C)`$, the density is at least $`2^{-O(C)}`$ and the nullities are $`m+O(h)`$ with $`h=\log_2(2C)`$. Every rank error in Section 1 is $`O(h)`$. For a given $`v\in B`$, a proportion $`2^{-O(C)}`$ or more of the $`w\in H`$ satisfy $`\mathop{\mathrm{rank}}\beta(v,w)=O(h)`$. Use the following two facts.

**Dense sums.** If $`B`$ has density at least $`\exp(-O(C))`$ in a binary vector space, sums of $`O(C)`$ elements of $`B`$ contain a subspace of codimension $`O(C)`$.

To see this, take $`x`$ uniform on $`B`$ and write $`f(\chi)=\mathbb E\chi(x)`$. The characters with $`|f|\ge1/2`$ span a space of dimension $`O(\log(1/\delta))`$, where $`\delta`$ is the density. Indeed, extend a maximal independent list of them to a coordinate system. Each listed bit has entropy at most $`H_2(1/4)<1`$, where $`H_2`$ is binary entropy. The sum of the coordinate entropies is at least the entropy $`\log_2|B|`$ of the full vector, proving the claim. Also $`\sum_\chi |f(\chi)|^2=1/\delta`$ by character orthogonality. For even $`l=O(C)`$ large enough, $`2^{-(l-2)}/\delta<1`$. At a point killed by the listed characters, Fourier inversion for the sum of $`l`$ independent samples gives positive probability. The trivial character contributes one before normalization, the other large coefficients contribute nonnegatively, and all remaining terms have absolute sum below one. This gives the required subspace.

**A space of matrices of bounded rank.** Suppose every bilinear form in a linear space of forms on $`X\times Y`$ has rank at most $`r`$. There are subspaces of $`X`$ and $`Y`$ of codimension at most $`2r`$ each on whose product every form vanishes.

Choose a form $`L`$ of maximum rank $`s`$ and restrict to its two kernels. The restricted maximum rank is at most $`s/2`$. In fact if $`N`$ has rank $`b`$ there, choose a nonsingular $`b`$ by $`b`$ submatrix on the kernels and adjoin complements for the two kernels. In this square submatrix of size $`s+b`$, the Schur complements for $`N`$ and $`N+L`$ relative to the common lower block differ by an invertible $`s`$ by $`s`$ matrix. Hence the two ranks add to at least $`2b+s`$ and at most $`2s`$. Iteration costs codimension at most $`s+s/2+\cdots=2s`$ on each side.

Apply the dense sums fact to those $`w`$ of small commutator rank, using linearity in $`w`$. This gives $`W_v`$ of codimension $`O(C)`$ on which that rank is $`O(Ch)=o(m)`$. Apply the bounded rank fact to the linear space of forms $`(y,x)\mapsto R_v(w,y,x)`$ for $`w\in W_v`$. We recover (3) with codimensions $`o(m)`$, so Sections 3 and 4 give the same contradiction.
