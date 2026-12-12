# Large radicals cannot be dense in a flat

This is the matrix step in [the proof of the non-bent component bound](PROOF.md). We give all auxiliary estimates used here. All spaces in this argument are binary.

**Matrix lemma.** Let $`m\to\infty`$, $`C\ge1`$, $`h=\log_2(2C)`$ and $`C^2\log_2(2m)=o(m)`$. Suppose $`b\mapsto A_b`$ is a linear family of alternating forms on a space $`V`$ of dimension $`2m`$, with

```math
\ker A_b\cap\ker A_c=0 \quad \text{for distinct nonzero indices } b,c.
```

There cannot be an affine flat of indices of dimension $`m+O(C)`$ in which a proportion $`\exp(-O(C))`$ or more are nonzero with nullity $`m+O(h)`$. The constants in these hypotheses are uniform along the sequence.

We argue by contradiction. An operator has **rank error** at most $`r`$ from another if their difference has rank at most $`r`$. Rank errors add under addition and under multiplication of approximations, by a telescoping difference. Write $`[X,Y]=XY+YX`$ for the commutator. All estimates below are uniform, including when the subspaces depend on a parameter.

## 1. Two elementary estimates

**Dense sums.** If $`B`$ has density at least $`\exp(-O(C))`$ in a binary vector space, sums of $`O(C)`$ elements of $`B`$ contain a subspace of codimension $`O(C)`$. Every element of the span of $`B`$ is a sum of $`O(C)`$ elements of $`B`$.

To see this, take $`x`$ uniform on $`B`$ and write $`f(\chi)=\mathbb E\chi(x)`$. The characters with $`|f|\ge1/2`$ span a space of dimension $`O(\log(1/\delta))`$, where $`\delta`$ is the density. Indeed, extend a maximal independent list of them to a coordinate system. Each listed bit has entropy at most $`H_2(1/4)<1`$, where $`H_2`$ is binary entropy. The sum of the coordinate entropies is at least the entropy $`\log_2|B|`$ of the full vector, proving the claim. Also $`\sum_\chi |f(\chi)|^2=1/\delta`$ by character orthogonality. For even $`l=O(C)`$ large enough, $`2^{-(l-2)}/\delta<1`$. At a point killed by the listed characters, Fourier inversion for the sum of $`l`$ independent samples gives positive probability. The trivial character contributes one before normalization, the other large coefficients contribute nonnegatively, and all remaining terms have absolute sum below one. This gives the required subspace. Complete a basis in the quotient of the span by that subspace using at most $`O(C)`$ elements of $`B`$.

**A space of matrices of bounded rank.** Suppose every bilinear form in a linear space of forms on $`X\times Y`$ has rank at most $`r`$. There are subspaces of $`X`$ and $`Y`$ of codimension at most $`2r`$ each on whose product every form vanishes.

Choose a form $`L`$ of maximum rank $`s`$ and restrict to its two kernels. The restricted maximum rank is at most $`s/2`$. In fact if $`N`$ has rank $`b`$ there, choose a nonsingular $`b`$ by $`b`$ submatrix on the kernels and adjoin complements for the two kernels. In this square submatrix of size $`s+b`$, the Schur complements for $`N`$ and $`N+L`$ relative to the common lower block differ by an invertible $`s`$ by $`s`$ matrix. Hence the two ranks add to at least $`2b+s`$ and at most $`2s`$. Iteration costs codimension at most $`s+s/2+\cdots=2s`$ on each side.

## 2. Normalize a pair of forms

Let $`S`$ consist of the indicated nonzero indices in the flat, and $`H`$ be its direction space. We can choose $`d\in H\setminus\{0\}`$ such that $`E=S\cap(S+d)`$ has density at least $`\exp(-O(C))`$ in the flat. Indeed the sum of the intersection sizes over nonzero differences is $`|S|(|S|-1)`$. Write $`\eta=|E|/|H|`$.

Call $`u\in H`$ popular if $`|E\cap(E+u)|\ge\eta^2|H|/2`$. At least half of the ordered pairs in $`E^2`$ have popular difference. Fix $`a\in E`$ so that

```math
B=\{u\in H:a+u\in E,\ u\text{ popular}\}
```

has size at least $`|E|/2`$. In particular $`0\in B`$. Set $`U=\langle B\rangle`$, $`k=\dim U=m+O(C)`$ and $`D=B+B`$. The dense sums estimate applies to $`B`$.

For each $`b\in E`$ the two kernels at $`b,b+d`$ are disjoint, each of dimension $`m+O(h)`$. On the full kernel of $`A_d`$, the map $`z\mapsto A_b z=A_{b+d}z`$ is injective and takes values in the annihilator of $`\ker A_b+\ker A_{b+d}`$. Thus $`A_d`$ has nullity $`O(h)`$. Choose a nonsingular alternating form $`J`$ differing from $`A_d`$ by rank $`O(h)`$, by adding a symplectic form on its even-dimensional radical. Use $`J`$ to identify $`V^\vee`$ with $`V`$ and write

```math
T_u=J^{-1}A_u .
```

The $`T_u`$ are linear in the index, self-adjoint for $`J`$, and $`J(x,T_u x)=0`$. Further, $`T_d`$ differs from the identity by rank $`O(h)`$.

For $`b\in E`$, $`T_b`$ is zero on $`\ker A_b`$ and agrees with $`T_d`$ on $`\ker A_{b+d}`$. It follows on their sum of codimension $`O(h)`$, and hence on the whole space, that

```math
\mathop{\mathrm{rank}}(T_b^2+T_b)=O(h).
\tag{1}
```

Choose a nondegenerate subspace $`V_1\subseteq\ker A_a`$ of dimension $`m+O(h)`$ for $`J`$. This is possible because the restrictions of $`A_d`$ and $`A_{a+d}`$ to $`\ker A_a`$ agree, and the latter has radical there of dimension $`O(h)`$. In fact a vector of that restricted radical maps under $`A_{a+d}`$ into the annihilator of the sum of the two kernels, injectively. The perturbation from $`A_d`$ to $`J`$ loses at most $`O(h)`$ more in rank.

Let $`V_2=V_1^\perp`$ for $`J`$ and $`P`$ be projection onto $`V_2`$ along $`V_1`$. Then $`T_a`$ differs from $`P`$ by rank $`O(h)`$. Indeed $`T_a`$ is zero on $`V_1`$, while $`\ker A_{a+d}`$ meets $`V_2`$ in codimension $`O(h)`$ in each. The last assertion follows because $`A_d`$ pairs the two original kernels to zero, and $`J-A_d`$ has small rank.

Define the block diagonal part and its first block by

```math
L_u=T_u+PT_u+T_uP,\qquad M_u=L_u|_{V_1}.
```

Both families are linear. For every $`u\in E+a`$, expanding (1) at $`a+u`$ and $`a`$ gives

```math
\mathop{\mathrm{rank}}(T_u^2+L_u)=O(h).
\tag{2}
```

The restriction to $`E+a`$ matters. We do not assume that (2) holds on the span.

## 3. Commutators on a large subspace for each parameter

Put $`\beta(u,w)=[T_u,T_w]`$, a symmetric bilinear map with zero diagonal. If $`u\in B`$, the set of $`w\in H`$ with $`w,w+u\in E+a`$ has density at least $`\eta^2/2`$. On this set $`\beta(u,w)`$ has rank $`O(h)`$, by adding (2) at $`u,w,u+w`$. The dense sums estimate gives a subspace of codimension $`O(C)`$ in $`H`$ on which that rank is $`O(Ch)`$, by linearity in $`w`$. Intersect with $`U`$.

The same conclusion holds when $`u`$ is a sum of up to four members of $`B`$, by intersecting up to four subspaces. In particular it holds on $`D+D`$. Since $`\beta(u,u)=0`$ we may include $`u`$ itself in the subspace. Fix bounds $`l=O(C)`$ and $`r=O(Ch)`$ so that for each $`u\in D+D`$ there is a subspace $`W_u\le U`$ with

```math
u\in W_u,\qquad \mathop{\mathrm{codim}}_U W_u\le l,
\qquad \mathop{\mathrm{rank}}\beta(u,w)\le r\quad(w\in W_u).
\tag{3}
```

Here $`W_u`$ may vary freely with $`u`$. We next control the values for pairs that do not satisfy the membership condition in (3).

## 4. Approximating the commutators of elements of B

We prove that every $`\beta(b,c)`$ for $`b,c\in B`$ is within rank $`O(C^2 h)`$ of one of at most $`2^{O(C^2)}`$ matrices. Each approximating matrix is a sum of $`O(C)`$ commutators $`\beta(p,q)`$ with $`p,q\in D`$.

Choose a positive integer $`s=O(C)`$ so large that

```math
2^{-s}\sum_{j=0}^l \binom{s}{j}< |B|/|U|.
```

This is possible since the left side is at most $`2^l(3/4)^s`$ and $`|B|/|U|\ge\exp(-O(C))`$.

Start with $`X=U`$ and an empty list. As long as possible choose $`p_i,q_i\in D\cap X`$ such that $`H_i=\beta(p_i,q_i)`$ differs from every matrix in the span of the preceding list by rank greater than $`(2s+1)r`$. Append $`H_i`$ and intersect $`X`$ with $`W_{p_i}\cap W_{q_i}`$.

We cannot make $`s`$ choices. Otherwise there is a vector $`\lambda\in\mathbb F_2^s`$ of weight greater than $`l`$ with $`p=\sum_i\lambda_i p_i\in D`$. Indeed a coset of the span of the $`p_i`$ meets $`B`$ in relative density at least $`|B|/|U|`$. Translating that intersection by one of its elements gives a subset of $`D`$ with that density in the span. The uniform distribution on coefficient vectors maps to the uniform distribution on the span, even for a dependent list.

As $`W_p`$ has codimension at most $`l`$, there is a nonzero $`\mu`$ supported on the ones of $`\lambda`$ with $`q=\sum_i\mu_i q_i\in W_p`$. The expansion of $`\beta(p,q)`$ has diagonal sum $`\sum_i\mu_i H_i`$. The off-diagonal sum is

```math
\sum_i\lambda_i\beta\left(p_i,\sum_{j>i}\mu_j q_j\right)
+\sum_i\mu_i\beta\left(q_i,\sum_{j>i}\lambda_j p_j\right).
```

It has rank at most $`2sr`$, since all later choices were in both subspaces at step $`i`$. By (3) the diagonal sum has rank at most $`(2s+1)r`$. This contradicts the choice at the last index with $`\mu_i=1`$.

At termination $`X`$ has codimension at most $`2sl=O(C^2)`$ and every commutator on $`D\cap X`$ is approximated by the span of the list. For each coset of $`X`$ meeting $`B`$ fix a representative in $`B`$. Write $`b_0,c_0`$ for the representatives of $`b,c`$. Then

```math
\beta(b,c)=\beta(b+b_0,c+c_0)+\beta(b_0,c)+\beta(c_0,b+b_0).
```

The first term uses the terminated list. For the second term keep one representative in $`D`$ for each coset of $`W_{b_0}`$ meeting $`D`$, and replace $`c\in B\subseteq D`$ by its representative. The rank error is at most $`r`$. Do the same with $`W_{c_0}`$ for the third term. There are at most $`2^{2sl}`$ possibilities for each of $`b_0,c_0`$, at most $`2^l`$ choices per further representative and at most $`2^s`$ list sums. This proves all three claims.

## 5. Passing from B to its entire span

Choose a maximal family of disjoint translates $`t+B`$ in $`U`$. There are at most $`|U|/|B|`$ of them and every $`u\in U`$ can be written

```math
u=t+z,\qquad z=b+c,\qquad b,c\in B
```

for one of these $`t`$. Fix one such choice for each $`u`$. From (2) and the preceding section there is a matrix $`G`$ from the approximating list such that

```math
L_u=T_z^2+Z+\text{an error of rank }O(C^2h),\qquad Z=L_t+G .
\tag{4}
```

Indeed $`T_z^2=T_b^2+T_c^2+\beta(b,c)`$. In particular we keep $`t`$ fixed when comparing two formulas (4).

For each fixed $`t,G`$ there is a subspace $`W\le U`$ of codimension $`O(C^2)`$ such that

```math
\mathop{\mathrm{rank}}[Z,T_w]=O(C^2h)\qquad(w\in W).
\tag{5}
```

To see this, write $`t`$ as a sum of $`O(C)`$ elements of $`B`$ by the dense sums estimate. By linearity and (2), $`L_t`$ is a sum of their operator squares up to rank $`O(Ch)`$. Also $`G`$ is a sum of $`O(C)`$ commutators of operators indexed by $`D`$. Intersect the subspaces (3) for all these indices. Each factor commutes with $`T_w`$ there up to rank $`r`$, so (5) follows from $`[XY,T]=X[Y,T]+[X,T]Y`$.

Partition $`U`$ by $`t,G`$ and the coset $`z+W`$ for these choices. This uses at most $`2^{O(C^2)}`$ classes. Within a class $`u\mapsto z`$ is injective. For two members $`u,u'`$, if $`\beta(z,z')`$ has rank at most $`r`$, we get

```math
\begin{aligned}
\mathop{\mathrm{rank}}\big(L_u+L_{u'}+T_{u+u'}^2\big)&=O(C^2h),
\\ \mathop{\mathrm{rank}}[L_u,L_{u'}]&=O(C^2h).
\end{aligned}
\tag{6}
```

For the first line add (4) and use $`z+z'=u+u'`$. For the second, $`[T_z^2,T_{z'}^2]`$ has rank at most $`4r`$, and the mixed term is $`[Z,T_z^2+T_{z'}^2]`$. Replace the sum of the squares by $`T_{z+z'}^2`$ up to rank $`r`$ and apply (5), since $`z+z'\in W`$.

In (6) both errors are $`o(m)`$. Keeping track of the number of classes will let us apply this comparison to any large set of indices.

## 6. Counting low ranks

Two simple observations will be useful.

* For any set of distinct indices in $`D+D`$, join two if either belongs to the other's subspace in (3). On each edge the commutator rank is at most $`r`$. An independent set has size at most $`\sum_{i=0}^l\binom{k}{i}`$. The indicators of its subspaces $`W_u`$ restrict to the identity matrix on the independent set, and each indicator is a polynomial of degree at most $`l`$ on the $`k`$-space $`U`$. Thus for any fixed $`p`$, a set with no $`p`$-clique has size $`2^{O_p(C\log(2m))}`$ by the elementary graph Ramsey bound $`R(p,q)\le\binom{p+q-2}{p-1}`$.
* Suppose $`A_1,\ldots,A_p`$ are endomorphisms of a space of dimension $`n`$, with $`p`$ fixed, pairwise commutators of rank at most $`e`$ and pairwise intersections of kernels of dimension at most $`f`$. Then

```math
\sum_{i=1}^p\dim\ker A_i\ \le\ n+p(p-1)f+O_p(e).
\tag{7}
```

For (7) write $`N_i=\ker A_i`$. Every $`A_j`$ sends $`N_i`$ into $`N_i`$ plus a space of dimension at most $`e`$, by the commutator estimate. In a relation $`\sum_i x_i=0`$ with $`x_i\in N_i`$, apply the product $`Q_i`$ of all $`A_j`$ with $`j\ne i`$ in any fixed order. Each $`Q_i N_j`$ for $`j\ne i`$ has dimension $`O_p(e)`$, by moving $`A_j`$ to the right. On $`N_i`$ the product loses at most $`(p-1)f+O_p(e)`$ dimensions. Indeed after any initial steps the current image lies in $`N_i`$ plus a space of dimension at most $`pe`$. Its intersection with the next kernel has dimension at most $`f+pe`$. So the possible $`x_i`$ in relations occupy at most $`(p-1)f+O_p(e)`$ dimensions. Summing these bounds controls the kernel of the addition map from the external direct sum of the $`N_i`$, proving (7).

First exclude the following exceptional differences:

```math
\mathcal J=\{w\in D+D:\dim\ker T_w\ge m/100\}.
```

The nonzero members cannot contain a clique of size 201. For such a clique the kernels are pairwise disjoint by hypothesis, since $`J`$ is invertible. Equation (7) would give $`201m/100\le 2m+O_{201}(r)`$, impossible for large $`m`$. The first observation gives

```math
|\mathcal J|\le 2^{O(C\log(2m))}.
\tag{8}
```

We now prove

```math
\#\{u\in U:\mathop{\mathrm{rank}}M_u\le 3m/5\}\le 2^{o(m)}.
\tag{9}
```

Within a single class from Section 5, greedily thin the indicated set to ensure that pairwise differences avoid $`\mathcal J`$. Each selection removes at most $`|\mathcal J|`$ indices, including itself. Apply the graph observation to the corresponding distinct $`z\in D`$. There can be no triangle. For in a triangle, for every pair we have (6), and $`u+u'=z+z'\in D+D`$ lies outside $`\mathcal J`$. Its operator square has nullity at most $`2m/100`$. Therefore

```math
\dim(\ker M_u\cap\ker M_{u'})\le
\dim\ker(L_u+L_{u'})\le 2m/100+o(m).
```

Their commutators on $`V_1`$ have rank $`o(m)`$ by the second line of (6), since $`L_u,L_{u'}`$ are block diagonal. Formula (7) for the three first blocks gives a sum of nullities at most

```math
m+6(2m/100)+o(m).
```

The three rank bounds would give at least $`3(m-3m/5)+o(m)`$, a contradiction. Thus the thinned set has size $`2^{O(C\log(2m))}`$. Multiplying by (8) and the number of classes gives (9), since $`C^2+C\log(2m)=o(m)`$.

## 7. The two estimates for the same radical

For $`x\in V_1`$ define $`\phi_x:U\to V_1`$ by $`\phi_x(u)=M_u x`$. Pull the form $`J|_{V_1}`$ back by this map to

```math
g_x(v,w)=J(M_v x,M_w x),\qquad v,w\in U.
```

For uniform $`x\in V_1`$, equation (9) gives

```math
\mathbb E_x|\ker\phi_x|
=\sum_{u\in U}2^{-\mathop{\mathrm{rank}} M_u}
\le 2^{o(m)}+2^{k-3m/5}.
```

Consequently $`\mathop{\mathrm{rank}}\phi_x\ge 11m/20`$ except with probability at most $`2^{-\Omega(m)}`$, by Markov's inequality. The form on $`V_1`$ is nondegenerate, so the rank of its restriction to any subspace of dimension $`j`$ is at least $`2j-\dim V_1`$. The pullback has the same rank as the restriction to the image. Thus

```math
\Pr_{x\in V_1,\ v\in U}(v\in\mathop{\mathrm{rad}} g_x)
=\mathbb E_x 2^{-\mathop{\mathrm{rank}} g_x}
\le 2^{-\Omega(m)}.
\tag{10}
```

For the opposite estimate fix any $`v\in B`$. The bilinear forms

```math
(y,x)\longmapsto J(y,[T_v,T_w]x),\qquad w\in W_v,
```

are a linear space of forms of rank at most $`r`$ by (3). By Section 1 they vanish together on $`Y_0\times X_0`$ for subspaces of codimension at most $`2r`$ each. Restrict $`x`$ to the subspace

```math
V_1\cap X_0\cap T_v^{-1}(Y_0)\cap\ker(L_v+T_v^2)
```

of codimension $`O(Ch)`$ in $`V_1`$, using (2). For every $`w\in W_v`$ we obtain

```math
\begin{aligned}
g_x(v,w)
&=J(L_v x,T_w x)
\\ &=J(T_v x,T_v T_w x)
\\ &=J(T_v x,T_w T_v x)=0 .
\end{aligned}
```

The first line uses orthogonal projection onto $`V_1`$. The second uses self-adjointness, the third the common zero subspaces, and the last equality the alternation of $`A_w`$.

It remains to impose the equations for at most $`l`$ representatives of a basis of $`U/W_v`$. Each is a polynomial of degree at most two in $`x`$ with zero constant term. On the subspace just obtained, the product of one plus each of those polynomials takes value one at zero. By the minimum weight bound its support has relative size at least $`2^{-2l}`$. This proves for every $`v\in B`$ that

```math
\Pr_{x\in V_1}(v\in\mathop{\mathrm{rad}}g_x)\ge 2^{-O(Ch)}.
```

The density of $`B`$ in $`U`$ is at least $`2^{-O(C)}`$. Averaging gives a lower bound $`2^{-O(Ch)}`$ on the probability in (10), impossible because $`Ch=o(m)`$. This proves the matrix lemma.
