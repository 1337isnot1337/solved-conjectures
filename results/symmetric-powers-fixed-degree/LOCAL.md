# Transferring matrices when roots merge

OpenAI Codex and Cinna Davis, 27 December 2026 · [Issue 3333](https://github.com/1337isnot1337/solved-conjectures/issues/3333)

Let $`F`$ be a finite extension of $`\mathbb Q_p`$, with ring of integers $`O`$ and uniformizer $`\pi`$. For an $`O`$-lattice $`L`$ we call an operator integral if it maps $`L`$ into itself. Congruences of operators are with respect to $`L`$. The maximum entry norm in an $`O`$-basis is independent of that basis and is submultiplicative in every dimension.

## Local transfer lemma

For each $`i`$ let $`g_{i1},\ldots,g_{ib}`$ be distinct monic irreducible polynomials in $`O[X]`$ of fixed positive degrees. Assume coefficientwise convergence $`g_{ij}\to g_j`$ for each $`j`$. The limits may have repeated roots and different limits may share a factor. Set $`g_i^*=\prod_jg_{ij}`$, $`g^*=\prod_jg_j`$ and fix positive integers $`a_1,\ldots,a_b`$.

Let $`T_i`$ be integral on $`L_i`$, with minimal polynomial $`g_i^*`$ and characteristic polynomial
```math
 \prod_j g_{ij}^{a_j m_i}
```
for positive integers $`m_i`$ of arbitrary size. For each precision $`c\ge1`$ the following holds for **every sufficiently large** $`i_0`$.

There is a matrix $`B`$ on $`F L_{i_0}`$ congruent to $`T_{i_0}`$ modulo $`\pi^c`$, with minimal polynomial $`g^*`$. There are matrices $`B_i\to B`$ on this **same** space for all sufficiently large $`i`$, with minimal polynomial $`g_i^*`$ and characteristic polynomial
```math
 \prod_j g_{ij}^{a_j m_{i_0}}.
```
In particular the matrices $`B_i`$ are eventually integral and congruent to $`T_{i_0}`$ at the requested precision. No form or adjoint condition is imposed here.

## 1. A nilpotent approximation independent of dimension

Over any finite extension of $`\mathbb Q_p`$, use $`\varpi`$ for a uniformizer. Suppose $`N`$ is an integral operator on a lattice $`M`$, $`e\ge1`$, $`t\ge1`$ and
```math
 N^eM\subseteq\varpi^{ew}M,\qquad w=et .
```
Then there is $`N'`$ with $`(N')^e=0`$ and $`(N'-N)M\subseteq\varpi^t M`$.

Put
```math
 M'=\sum_{j=0}^{e-1}\varpi^{-wj}N^j M.
```
We have $`M\subseteq M'\subseteq\varpi^{-(e-1)w}M`$ and $`NM'\subseteq\varpi^w M'`$. Take a basis $`v_u`$ of $`M`$ in which $`M'`$ has basis $`\varpi^{-b_u}v_u`$, with $`0\le b_u\le(e-1)w`$. The entry in row $`u`$, column $`v`$ of $`N`$ has valuation at least $`w+b_v-b_u`$. Delete the entries with valuation at least $`t`$. For every remaining entry,
```math
 b_u-b_v\ge w-t+1 .
```
A product along $`e`$ consecutive such entries would increase $`b`$ by at least $`e(w-t+1)>(e-1)w`$. Thus the retained matrix has zero $`e`$-th power.

If the dimension is $`er`$ we can also insist that the approximating nilpotent have exactly $`r`$ Jordan blocks, all of length $`e`$. Indeed a nilpotent killed by the $`e`$-th power admits a basis arranged in $`e`$ levels of size $`r`$, mapping each level into the span of lower levels. To arrange this, assign the vectors of each Jordan chain as a group to consecutive positions of the repeated list $`1,\ldots,e,1,\ldots,e,\ldots`$, continuing across chains. Its labels are distinct since its length is at most $`e`$. Within each chain assign the labels in increasing order starting at the vector killed by the operator. Each level occurs $`r`$ times. Perturb the blocks from level $`j`$ to level $`j-1`$ to invertible matrices, keeping all other blocks fixed. This is possible arbitrarily closely since the field is infinite. Now the $`(e-1)`$-st power has rank $`r`$, which forces the asserted Jordan type. This last perturbation can be as small as needed in the original lattice basis.

## 2. A limit with one irreducible factor

Consider one $`g_{ij}`$, abbreviate it to $`q_i`$, and first work on a space where $`T_i`$ has minimal polynomial $`q_i`$ and characteristic polynomial $`q_i^{r_i}`$. Its limit polynomial $`q`$ is a power $`h^e`$ of a monic irreducible over $`F`$. In fact a factorization into two nonconstant coprime monic polynomials would persist for every sufficiently close polynomial, by the inverse function theorem over $`F`$ applied to multiplication of monic polynomials. Its differential sends $`(u,v)`$ to $`ub+av`$ at factors $`a,b`$ and is invertible by coprimality and the degree bounds. The coefficients of $`h`$ are integral.

We claim that, for all large $`i`$, $`T_i`$ can be changed modulo $`\pi^c`$ to a direct sum, up to similarity over $`F`$, of $`r_i`$ companion matrices of $`h^e`$. We give dimension-independent estimates up to the last, arbitrarily small, perturbation.

In $`F[X]/(h^e)`$ there is a polynomial $`P`$ with
```math
 P\equiv X\pmod h,\qquad h(P)\equiv0\pmod{h^e}.
```
Indeed $`h'(X)`$ is a unit modulo $`h`$ by separability, so Newton iteration starting at $`X`$ doubles the precision in powers of $`h`$. Choose also a polynomial inverse for $`h'(P)`$ modulo $`h^e`$.

As $`q_i(T_i)=0`$ and $`\|T_i\|\le1`$, we have $`\|h(T_i)^e\|\to0`$. Hence
```math
 h(P(T_i))\to0,\qquad (T_i-P(T_i))^e\to0,
```
and $`h'(P(T_i))`$ has a uniformly bounded inverse for large $`i`$. For the last assertion, evaluation of the chosen polynomial inverse gives a bounded operator whose product with the derivative tends to the identity. All convergence with varying dimensions refers to the maximum entry norms.

There is an exact root $`S_i`$ of $`h`$ commuting with $`T_i`$ and satisfying $`S_i-P(T_i)\to0`$. To see this, work in the complete commutative algebra $`F[T_i]`$ and again use Newton iteration. On the unit ball about each bounded starting point the Taylor coefficients of $`h`$ are uniformly bounded. On a sufficiently small fixed ball the derivative inverses remain bounded by the same constant, by the geometric series for inversion. Each Newton correction is therefore bounded in norm by a fixed multiple of the current residual norm and the next residual by a fixed multiple of its square. For large $`i`$ the iterates stay in the ball and converge as claimed.

Use $`S_i`$ to make the space a vector space over $`D=F[X]/(h)`$. The lattice $`M_i=O_D L_i`$, with $`O_D`$ the integers of $`D`$, satisfies
```math
 L_i\subseteq M_i\subseteq\pi^{-u}L_i
```
for a fixed $`u`$. Indeed a fixed integral basis of $`O_D`$ over $`O`$ acts by fixed polynomials in the bounded operators $`S_i`$. The difference $`N_i=T_i-S_i`$ is $`D`$-linear and integral on $`M_i`$, since $`T_i`$ preserves $`L_i`$ and commutes with $`D`$, and $`S_i`$ is an integer of $`D`$. Its $`e`$-th power tends to zero on $`M_i`$ by the preceding estimates and the two inclusions.

Apply §1 with $`t`$ fixed large enough that $`\varpi^t M_i\subseteq \pi^c L_i`$ for a uniformizer $`\varpi`$ of $`D`$. The dimension over $`D`$ is $`er_i`$. We obtain $`N'_i`$ with all $`r_i`$ blocks of length $`e`$, and $`S_i+N'_i`$ is congruent to $`T_i`$ as required. Its value under $`h`$ is $`N'_i`$ times an invertible commuting operator, since $`h'(S_i)`$ is invertible. Thus it is killed by $`h^e`$, and the kernel of $`h`$ evaluated on it has $`F`$-dimension $`r_i\deg h`$. By the elementary divisors over $`F[X]`$ there are precisely $`r_i`$ blocks and every one has polynomial $`h^e`$.

## 3. Restoring the product, including coincident limits

Filter the rational space of $`T_i`$ by the partial sums of the $`g_{ij}`$-primary spaces, in the given order. The intersections with $`L_i`$ are saturated, so an $`O`$-basis of $`L_i`$ respects this flag. The matrix becomes block upper triangular, with integral diagonal blocks of characteristic polynomials $`g_{ij}^{a_jm_i}`$ killed by $`g_{ij}`$. The use of a flag avoids any bound on the denominators of the separate projections.

Fix $`i_0`$ sufficiently large for §2 on every diagonal block. Replace that block by $`a_jm_{i_0}`$ copies of the companion of $`g_j`$ in some $`F`$-basis, within the required congruence. We may alter the strict upper blocks arbitrarily little so that the whole matrix $`B`$ has minimal polynomial $`g^*`$. The product kills every such block matrix by the flag. Having full degree $`\deg g^*`$ is the nonvanishing of some minor of the list of powers through $`\deg g^*-1`$, viewed as vectors. At least one minor is not identically zero as the upper blocks vary. Indeed pick one companion from each block and join the selected companions into the cyclic module $`F[X]/(g^*)`$. It has a flag with successive quotients $`F[X]/(g_j)`$ in the prescribed order, using the ideals generated by $`\prod_{k>j}g_k`$. Use independent companions on the remaining summands. This exhibits the required upper blocks even when the $`g_j`$ share factors. A nonzero polynomial over $`F`$ cannot vanish on an open ball, so the alteration can preserve the congruence.

Now hold these bases and upper blocks fixed. In the diagonal blocks replace each companion of $`g_j`$ by the companion of $`g_{ij}`$. The resulting $`B_i`$ converge to $`B`$. The characteristic polynomial follows from the diagonal blocks, and the minimal polynomial is the product because the factors are once again pairwise coprime. This proves the lemma. $`\square`$
