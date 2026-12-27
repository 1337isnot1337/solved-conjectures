# Counting the terms left by two sign twists

Consider the [two-alphabet formula](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/shuffle.md) at parameter $`v^p`$, for $`p=2,3`$, and the output $`W`$ with multiplicities $`2A,3B`$ of the alphabets $`[2]_v,[3]_v`$. Let $`A,B\ge2`$ and let $`k`$ be a positive number of arrows per pair. We use both sign twists, in either order. We assume the geometric character and numerical hard Lefschetz and duality inputs of the [cyclic quotient](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/cyclic-quotient.md). The objective for [quantum Laurent positivity](https://github.com/1337isnot1337/solved-conjectures/issues/3042) is
```math
 RW\in\mathbb N[v^{\pm1}],\qquad R=v^2-1+v^{-2}.
```

**Result.** For each fixed $`A,B`$ the objective holds for every sufficiently large $`k`$. We give a sufficient test involving just two generating series and a minimum over cuts. It also works for small $`k`$ in some cases.

## The test

Write
```math
 a=2A,\quad b=3B,\quad D=kab-a-b+1,\quad
 \delta=A(A-1)+3B(B-1)/2,\quad
 n=\lfloor D/2\rfloor-\delta .
```
For a tuple $`L`$ of positive integers put
```math
 e_L(u)=\max_{\sum c_i=u,\ 0\le c_i\le L_i}\sum_i c_i(L_i-c_i),
```
using integer choices. Use the two partitions $`L=(A,A)`$ and $`M=(B+1,B,B-1)`$ and put
```math
 C=\min_{\substack{1\le u\le a,\ 1\le w\le b\\ bu+aw\ge ab}}
        \big(kuw-e_L(u)-e_M(w)\big).
```
Let $`h(s)`$ denote an ordinary hook length. Define
```math
 \sum_{t\ge0} U_t z^t
 =\frac{1-z}{\prod_{i=1}^A(1-z^i)\prod_{j=1}^B(1-z^j)},\qquad
 \sum_{t\ge0} V_t z^t
 =\frac{z(1-z)}{\prod_{s\in L}(1-z^{h(s)})\prod_{s\in M}(1-z^{h(s)})}.
```

If $`n\lt0`$ the objective holds. Otherwise the following conditions suffice:
```math
 C\ge1,\qquad
 \text{either }\ C\ge n\quad\text{or}\quad 2V_C\ge U_n .     \tag{1}
```
For the asymptotic assertion, $`C`$ grows linearly with $`k`$, with positive slope for fixed $`A,B`$. The sequence $`U_n`$ is $`O((1+n)^{A+B-2})`$. On cancelling $`1-z`$ a part of size one remains, so the multiplicities of all other parts determine a term. Likewise $`V_C`$ is bounded below by a positive constant times $`C^{2A+3B-2}`$ for large $`C`$. After the cancellation, reserve one part of size one and let every other multiplicity range independently from zero to a sufficiently small constant times $`C`$, filling the balance with the reserved part. This proves the large-$`k`$ conclusion from (1).

## The current operators

Use the polynomial quotient $`H`$ in the cyclic argument after removal of the common mean. It is a quotient of the polynomial ring on $`a+b`$ variables by homogeneous relations. Twist its $`S_a\times S_b`$ action by both signs. In degree $`r`$ let $`\alpha_r,\beta_r,\gamma_r`$ be the multiplicities of these three pairs of Specht modules, respectively:
```math
 ((A,A),(B,B,B)),\qquad
 ((A+1,A-1),(B,B,B)),\qquad
 ((A,A),(B+1,B,B-1)).
```
All multiplicities are zero outside degrees zero through $`D`$. We claim
```math
 \alpha_r\le \beta_{r-1}+\gamma_{r-1}+U_{r-\delta},          \tag{2}
```
where $`U_t=0`$ for negative $`t`$. In particular $`\alpha_r=0`$ below $`\delta`$, since the other two pairs first occur no earlier than $`\delta+1`$ in the polynomial ring.

Use the [current algebra argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/currents.md) simultaneously with $`\mathbb C^2`$ at the sources and $`\mathbb C^3`$ at the sinks. Thus tensor the twisted quotient with the two tensor powers of lengths $`a,b`$ and take permutation invariants. On this space take the quotient by the images of the operators $`X[0],X[1]`$ for $`\mathfrak{sl}_2\oplus\mathfrak{sl}_3`$. Here $`X[j]`$ acts by summing $`X`$ in one slot times the $`j`$-th power of its variable, using the slots on the side where $`X`$ acts. The commutator identity implies that every $`X[j]`$ has zero image in this quotient.

After the constant action the trivial Lie algebra component in degree $`r`$ has dimension $`\alpha_r`$. The projection of the degree-one images to it has dimension at most $`\beta_{r-1}+\gamma_{r-1}`$ by equivariance, Schur–Weyl duality and self-duality of the two adjoint representations. It remains to bound the dimension of the final quotient.

We may do this before imposing any cut relations, by exactness of permutation invariants. For weight zero the coefficient at one fixed basis tensor is alternating separately in two blocks of size $`A`$ and three blocks of size $`B`$, due to the two twists. It is a product of the five Vandermonde determinants, of total degree $`\delta`$, times a separately symmetric polynomial. Diagonal traceless current operators give multiplication by all differences of power sums between equal-sized blocks on the same side. After factoring off the Vandermondes this leaves at most the polynomial ring in the power sums of orders one through $`A`$ on one side and one through $`B`$ on the other. The common translation relation eliminates one generator in degree one. This gives precisely the bound $`U_{r-\delta}`$ and proves (2).

## The free range for the neighbor

We claim
```math
 \gamma_{\delta+t}=V_t\qquad (0\le t\le C).                 \tag{3}
```
Before imposing any cuts the formula follows from the [principal specialization of Schur functions](https://math.berkeley.edu/~mhaiman/ftp/cdm/cdm.pdf#page=14). Indeed, for a polynomial ring in permuted variables the multiplicity series of a Specht module of shape $`\rho`$ is $`s_\rho(1,z,z^2,\ldots)`$ by taking the trace of each permutation cycle. The two signs transpose $`L,M`$. The numerator exponents for the two transposes sum to
```math
 \sum_i\binom{L_i}{2}+\sum_j\binom{M_j}{2}=\delta+1 ,
```
and transposition preserves hook lengths. Removing the common mean contributes the multiplier $`1-z`$.

Every generator for the remaining relations is a forbidden cut product or a linear combination of two balanced cut products. A product involving $`u`$ selected sources and $`w`$ selected sinks on the opposite side of the cut has degree $`kuw`$ and $`bu+aw\ge ab`$. A copy of the untwisted pair $`(L^T,M^T)`$ in the ideal would be detected by alternation within blocks of the row sizes of $`L,M`$. This is the column antisymmetrizer for the two transposes.

Consider a multiple of one product and this alternation. Within each block the product is invariant under permutations of selected variables and of unselected variables separately. If the alternation is nonzero, the multiplier can first be alternated in these smaller blocks, so it must have degree at least
```math
 \delta+1-e_L(u)-e_M(w).
```
Indeed splitting a block of length $`l`$ into lengths $`c,l-c`$ reduces its Vandermonde degree by $`c(l-c)`$. This argument works before setting the mean to zero, hence also afterwards. Thus the ideal has no such constituent below $`\delta+1+C`$, proving (3).

## Checking the central coefficients

All contributions after multiplication by $`R`$ are nonnegative except a deficit of one for every $`\alpha_r`$ at $`v^{p(2r-D)}`$, as in the current algebra argument. By duality we need just $`r\le D/2`$. The $`\beta_r`$ contribution before shifting is $`R[3]_v`$, with central coefficient one. Since $`\beta_r\ge\beta_{r-1}`$ by hard Lefschetz, it accounts for the first summand in (2). For a copy counted by $`\gamma`$ the contribution is $`R([5]_v+[3]_v)`$, with central coefficient two and coefficient one at each of $`v^{\pm4},v^{\pm6}`$. Thus $`\gamma_{r-1}`$ accounts for the second summand, leaving
```math
 2\gamma_r+\gamma_{r+1}
```
available for $`U_t`$, where $`t=r-\delta`$. These comparisons are at a fixed exponent, so there is no double use. In particular the claim for $`n\lt0`$ follows.

At $`t=0`$ we have $`\gamma_{\delta+1}=V_1=1`$ when $`C\ge1`$. For $`1\le t\le C`$ we show $`2V_t\ge U_t`$. Among the hooks in the two diagrams we can select lengths one through $`A`$ and one through $`B`$, with at least two more ones left. Use the bottom rows for one through $`A`$ and one through $`B-1`$. For $`B\ge3`$ the missing length $`B`$ occurs in the second row of $`M`$. For $`B=2`$ use the last box of the first row of $`L`$. Consequently
```math
 V_t\ge U_{t-1}+2U_{t-2}.
```
Also $`U_t\le3U_{t-1}`$ for $`t\ge1`$. After cancelling a unit factor, view $`U_t`$ as counting partitions with one available color for ones and at most two colors per larger size, each color available from size two up to its limit. Remove one unit when there is one. Otherwise decrease a smallest part by one, breaking ties by color and retaining its color unless it becomes a unit. The latter operation has at most two preimages since the decreased part is the unique smallest one. This proves the estimate. Together the inequalities give $`2V_t\ge U_t`$, checking $`t=1`$ directly.

For $`C\lt t\le n`$, hard Lefschetz gives $`\gamma_{\delta+t}\ge V_C`$ and $`U_t\le U_n`$ by adding units. This proves (1) and the result.
