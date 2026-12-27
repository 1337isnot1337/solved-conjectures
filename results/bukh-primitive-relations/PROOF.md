# Quadratic growth for a primitive linear relation

OpenAI Codex and Cinna Davis, 27 December 2026

## 1. The statement

This is the conjecture in the last paragraph of Section 2.2 of [Boris Bukh, *Ranks of matrices with few distinct entries*](https://arxiv.org/pdf/1508.00145v5#page=5).

**Theorem.** Let $`L=\{\alpha_1,\ldots,\alpha_k\}`$ be a finite set of nonzero elements of a field $`F`$. Suppose there exist integers $`A_i`$ with

```math
 \sum_i A_i=1,\qquad \sum_i A_i\alpha_i=0.
```

For every $`n`$ there is a symmetric $`n\times n`$ matrix over $`F`$ with diagonal zero, all other entries in $`L`$, and rank $`O_L(\sqrt n)`$. In particular $`N(r,L)=\Omega_L(r^2)`$.

The proof uses a small construction with cubic forms followed by a product of matrices. Both steps work with integer coordinates before assigning them values in $`F`$.

## 2. Matrices of labels

Use an alphabet of formal labels, each identified with a different unit vector in a free abelian group. We call a vector $`a=\sum_i a_i e_i`$ of coordinate sum one **attainable** if, for every $`n`$, there is a symmetric matrix of order $`n`$ with the vector $`a`$ on its diagonal and a single label at every other position, such that every coordinate matrix has rank at most $`C_a\sqrt n`$ over every field. The matrix itself can be chosen independently of the field.

Identifying labels preserves attainability since it adds coordinate matrices. We will prove that for each $`s\ge3`$ the vector with $`s`$ negative units and $`s+1`$ positive units on distinct labels is attainable. This proves the theorem. Indeed split each $`A_i`$ into signed units and if necessary add cancelling pairs until there are at least three negative units. After identifying labels to recover the coefficients $`A_i`$, send $`e_i`$ to $`\alpha_i`$. The resulting matrix is a linear combination of the coordinate matrices and has zero diagonal.

## 3. Two negative coefficients of size two

We first prove that
```math
 e_1+e_2+e_3+e_4+e_5-2e_6-2e_7
```
is attainable. We will color the nonzero binary cubics by seven labels. The word binary refers to the two variables $`X,Y`$. The auxiliary field has characteristic five, independently of $`F`$.

Work over an algebraic closure of $`\mathbb F_5`$. Put $`T=\mathbb P^1(\mathbb F_5)`$, a set of six points. Binary cubic forms constitute a vector space of dimension four. For a set $`S`$ of one or two points write $`D_S`$ for the subspace of cubics vanishing on $`S`$. Its codimension is $`|S|`$. For a subspace $`U`$ write $`[U]`$ for its indicator.

**Pencils of cubics.** For each subgroup $`C`$ of order three of $`\mathrm{PGL}_2(\mathbb F_5)`$ take a generator $`g`$. Let $`W_C`$ consist of zero and the cubics whose roots, counted with multiplicity, are $`x,gx,g^2x`$ for some projective point $`x`$. In coordinates making $`g`$ multiplication by a primitive cube root of unity this is the span of $`X^3,Y^3`$. Such coordinates exist since a representing matrix has scalar cube and is nonscalar, hence has two distinct eigenlines in characteristic five. Neither fixed point is in $`T`$ since the stabilizer of a rational point has order $`5\cdot4`$.

Every triple of distinct points of $`T`$ is an orbit for a unique such subgroup. Indeed exactly one projective transformation cycles them in a given direction, and reversing the cycle gives its inverse. Each subgroup accounts for two triples. There are $`\binom63/2=10`$ pencils.

Distinct pencils meet only at zero. For a common cubic with three distinct roots the groups would induce the same cyclic group of permutations of the roots, so they would be equal. A triple root would be a common fixed point. Its conjugate under fifth powering would be a second common fixed point. In common diagonal coordinates there is only one subgroup of order three.

Define
```math
 B=\sum_{x\in T}[D_{\{x\}}]-\sum_{\{x,y\}\subset T}[D_{\{x,y\}}]+\sum_C[W_C].
```
A nonzero cubic with $`j`$ distinct roots in $`T`$ gets $`j-\binom j2`$ from the first two sums. This is one for $`j=1,2`$ and zero for $`j=0,3`$. A cubic in a pencil with any root in $`T`$ has three distinct roots there, and every such triple belongs to a pencil. Thus $`B`$ takes values zero and one off zero, and equals one on every nonzero cubic with a root in $`T`$. At zero $`B(0)=6-15+10=1`$.

**Removing three pairs.** The involution $`h(x)=2/x`$ partitions $`T`$ into three pairs, since $`2`$ is a nonsquare in $`\mathbb F_5`$. Subtract their three indicators to obtain
```math
 R=B-[D_{\{0,\infty\}}]-[D_{\{1,2\}}]-[D_{\{3,4\}}].
```
A nonzero cubic cannot contain two disjoint pairs. Hence $`R`$ takes values zero and one off zero, and $`R(0)=-2`$.

**Adding five positive units.** For $`z`$ outside $`T`$ take
```math
 V_z=(X-zY)\mathop{\mathrm{span}}\{X^2+2Y^2,XY\}.
```
The roots of a nonzero member are $`z,u,hu`$ counting multiplicities, with zero and infinity paired when the quadratic factor is proportional to $`XY`$. Thus if the cubic has a root in $`T`$, it contains a complete pair and $`R`$ vanishes. Otherwise the only possible contribution to $`R`$ comes from a pencil. Exclude the finitely many $`z`$ fixed by any order-three $`g`$ and those satisfying $`h(gz)=g^2z`$ for any such $`g`$. That equation has only finitely many solutions since $`hg\ne g^2`$. These exclusions prevent membership in a pencil, since the other two roots in it would have to be $`gz,g^2z`$.

For distinct allowed parameters, the spaces $`V_z`$ meet only at zero. Indeed the coefficients of $`(X-zY)(aX^2+bXY+2aY^2)`$ are $`a,b-za,2a-zb,-2az`$. If $`a\ne0`$ the first and last determine $`z`$, and otherwise the middle two do so for a nonzero form.

Choose five distinct allowed parameters $`z_1,\ldots,z_5`$. The function
```math
 f=e_6+(e_7-e_6)R+\sum_{i=1}^5(e_i-e_6)[V_{z_i}]
```
has the required value at zero and is a single label everywhere else.

**Rank.** All the finitely many subspaces used are defined over a common finite field $`\mathbb F_Q`$. For $`q=Q^j`$ index rows and columns by all $`q^4`$ cubics over $`\mathbb F_q`$ and use entries $`f(v-w)`$. For any subspace of codimension $`d`$ the matrix with entries $`[U](v-w)`$ is constant on row cosets and has rank at most $`q^d`$ over every field. Every codimension here is at most two. Thus each coordinate matrix is symmetric of rank $`O(q^2)`$. Restrict to a principal submatrix of order $`n`$ using the smallest $`Q^{4j}\ge n`$ with $`j\ge1`$. This proves attainability.

## 4. A product rule

Let $`a`$ be attainable, with coordinates $`a_i`$ on an alphabet $`I`$. Give the indices in $`I`$ weights $`a_i`$ and an extra index $`*`$ weight $`-1`$. Write a square table $`W`$ on $`I\cup\{*\}`$ whose entries are labels in a new alphabet except at $`(*,*)`$, where the entry is a vector $`b`$ of coordinate sum one. Suppose the weighted sum along **every row and every column** is the same vector $`D`$. Then $`b`$ is attainable.

Indeed take the coordinate matrices $`M_i`$ of a witness of order $`m`$ for $`a`$. Write $`J_m`$ for the all-ones matrix and $`I_m`$ for the identity. On ordered pairs of indices use
```math
 \sum_{i,j\in I} W_{ij}\, M_i\otimes M_j
 - D\,(I_m\otimes J_m+J_m\otimes I_m).
```
When both components differ the entry is the corresponding ordinary table entry. If only the first components agree, it is $`\sum_i a_i W_{ij}-D=W_{*j}`$, and similarly when only the second components agree. On the diagonal it is
```math
 \sum_i a_i(W_{i*}+D)-2D=W_{**}=b,
```
since $`\sum a_i=1`$. Each coordinate matrix is symmetric of rank $`O_a(m)`$, by the rank formula for Kronecker products. The table itself need not be symmetric. Take $`m=\lceil\sqrt n\rceil`$ and restrict to a principal submatrix of order $`n`$.

## 5. Three negative units

Apply the rule to Section 3 with weights $`1,1,1,1,1,-2,-2,-1`$ in that order, the last index being $`*`$. Use seven new labels $`U,V,W,Y,R,S,T`$ and put $`b=Y+R+S+T-U-V-W`$. Here is the table.

```math
 \begin{array}{ccccc|cc|c}
 W&W&U&W&Y&W&Y&U
 \\ W&W&W&V&Y&Y&W&V
 \\ U&W&U&R&Y&U&Y&R
 \\ W&V&Y&V&S&Y&V&S
 \\ Y&Y&T&Y&W&Y&Y&T
 \\ \hline W&Y&U&Y&Y&Y&Y&U
 \\ Y&W&Y&V&Y&Y&Y&V
 \\ \hline U&V&T&R&S&U&V&b
 \end{array}
```
Every weighted row and column sum is $`W-Y`$. For example the third row gives $`2U+W+R+Y-2U-2Y-R`$. The last column gives $`U+V+R+S+T-2U-2V-b`$. Thus $`b`$ is attainable.

## 6. Adding one negative unit

Suppose that $`s\ge3`$ and the vector with $`s`$ negative units and $`h=s+1`$ positive units is attainable. Use the product rule with ordinary positive indices $`P_1,\ldots,P_h`$, ordinary negative indices $`N_1,\ldots,N_s`$, and $`*`$. The new labels are $`X_1,\ldots,X_s,X`$ and $`Z_1,\ldots,Z_h,Y`$. We want
```math
 b=Y+\sum_{i=1}^h Z_i-X-\sum_{j=1}^s X_j .
```
Fill the table with $`Y`$ except for the following entries. Write $`i'`$ for the cyclic shift of $`i`$ by two on $`1,\ldots,h`$.

* Put $`X_j`$ at $`(P_j,P_j)`$, at $`(N_j,P_j)`$ and its transpose, and at $`(N_j,*)`$ and its transpose, for $`1\le j\le s`$.
* Put $`X`$ at $`(N_j,P_{j+1})`$ and its transpose, at $`(P_j,P_{j+1})`$ and its transpose for $`1\le j\le s`$, and at $`(P_h,P_h)`$.
* Put $`Z_i`$ at $`(P_i,P_{i'})`$, $`(P_i,*)`$ and $`(*,P_{i'})`$ for $`1\le i\le h`$. Put $`b`$ at $`(*,*)`$.

There is no conflict, since $`h\ge4`$ and the shift by two gives neither equal nor consecutive indices. The weighted row and column sums all equal $`X-Y`$. For $`N_j`$ the two copies of $`X_j`$ cancel and one $`X`$ remains. At $`P_i`$ the two copies of $`Z_i`$ in its row cancel, as do the two copies of the corresponding shifted label in its column. If $`i\le s`$ the $`X_i`$ terms cancel as well. The first positive row has one positive $`X`$ and no negative $`X`$. Every other positive row has two positive copies and one negative copy, and likewise for columns. The weight sum is zero, so the coefficient of $`Y`$ is $`-1`$. Finally the last row and column give $`\sum Z_i-\sum X_j-b=X-Y`$. This proves the induction and the theorem.
