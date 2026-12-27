# The first frozen degree of a cluster variable

This note treats one layer in [quantum Laurent positivity](https://github.com/1337isnot1337/solved-conjectures/issues/3042). It concerns paths of arbitrary length. The argument uses classical positivity but does not assume quantum positivity in any rank.

Start with principal coefficients at a seed $`S`$ with principal matrix $`B`$, symmetrizer $`D=\mathop{\mathrm{diag}}(d_i)`$, and the standard integral compatible form. Fix $`x=X_{j;S}`$. At a seed $`T`$ along a path from $`S`$ write $`B_T`$ for its principal matrix and $`C`$ for its frozen rows. At the next mutation $`k`$ let $`c=C e_k`$ be the active column, taken **before** the mutation. We use $`v=q^{1/2}`$.

**Theorem.** Suppose that all active columns on the path with $`c_j=0`$ lie on one line. Then at every step the coefficients of $`x`$ at all frozen exponents $`r`$ with $`r_j=1`$ belong to $`\mathbb N[v^{\pm1}]`$.

If there are no such columns, each nonzero coefficient in this layer is exactly
```math
 L(r)=[d_j/g(r)]_{v^{g(r)}},\qquad g(r)=\gcd_i(d_i r_i),
```
where $`[a]_w=w^{a-1}+w^{a-3}+\cdots+w^{1-a}`$. In particular a first failure on this layer requires active columns missing $`j`$ in at least two independent directions. Nothing here excludes failures at higher frozen degrees.

## Coordinates and support

Use normalized Laurent monomials $`M_T(h,r)`$ with mutable exponent $`h`$ and frozen exponent $`r`$. There is at most one $`h`$ for a given $`r`$. Write $`a_T(r)`$ for its coefficient, zero for an absent term. Then
```math
 h=D^{-1} C^T D(e_j+B r),\qquad
 r\ge0,\qquad -C^{-1}r\ge0.
 \tag{1}
```
Here and below inequalities on vectors are coordinatewise. We recall the details since the last inequality is important for signs.

We use sign coherence and classical Laurent positivity from [Gross, Hacking, Keel and Kontsevich, Corollary 5.5 and Theorem 4.10](https://arxiv.org/pdf/1411.1394), and the two identities of [Nakanishi and Zelevinsky, Theorem 1.2](https://arxiv.org/pdf/1101.3736). In particular $`G^T D C=D`$ for the matrix $`G`$ of mutable $`g`$-vectors relative to $`S`$. Each row of $`G`$ has a weak sign, by duality and column sign coherence. The principal grading $`[I,-B]`$ at $`S`$ gives $`Gh-Br=e_j`$, proving the first formula.

Let $`\sigma`$ be the sign of $`c`$ and put $`u=\sigma c`$. In the new seed the reverse exchange has one branch with no frozen powers, and the other adds $`u`$. A term at $`r`$ contributes at $`r+a u`$, $`a\ge0`$, by the coefficient of $`z^a`$ in
```math
 F_m^e(z)=\prod_{l=0}^{m-1}(1+v^{e(2l+1-m)}z)
 \quad(m\ge0),\qquad F_{-m}^e(z)=1/F_m^e(z)\quad(m>0),
 \tag{2}
```
where $`e=d_k`$ and $`m=h_k`$. This is the normalized quantum binomial formula. The two branch orders have identical binomial coefficients. Expand negative powers at zero. Each output index receives finitely many contributions and clearing the denominators gives the Laurent expansion by the [quantum Laurent theorem](https://doi.org/10.1016/j.aim.2004.08.003). This proves $`r\ge0`$ by induction. The term at zero always has coefficient one. It is the only term with $`r_j=0`$, since when $`u_j=0`$ its active exponent is zero.

To see the other inequality promote the frozen variables to mutable variables, without ever mutating them. The full starting principal matrix, symmetrizer and compatible form can be taken as
```math
 \bar B=\begin{pmatrix}B&-I\\ I&0\end{pmatrix},
 \quad \bar D=\mathop{\mathrm{diag}}(D,D),
 \quad \bar\Lambda=\begin{pmatrix}0&-D\\D&B^T D\end{pmatrix}.
```
The variables on our path are unchanged. In this larger pattern
```math
 \bar B_T=\begin{pmatrix}B_T&-D^{-1}C^T D\\ C&0\end{pmatrix},
 \qquad \bar C_T=\mathop{\mathrm{diag}}(C,I),
```
where $`\bar C_T`$ denotes the principal-coefficient $`c`$-matrix for the larger principal part. Indeed the bottom-right block stays zero because the two entries in each possible mutation correction there have opposite weak signs. The active row toward the added labels has signs opposite to $`c`$, so no correction enters the added columns of $`\bar C_T`$.

Now start at $`T`$ with the opposite matrix and form, replacing $`v`$ by $`v^{-1}`$. This preserves supports, since the exchange branches are interchanged. By [Tran's quantum separation formula, Theorems 5.3 and 6.1](https://arxiv.org/pdf/0904.3291) the support lies in
```math
 G_S^{-\bar B_T;T} e_j-\bar B_T\mathbb N^{2n},
 \qquad n=\mathop{\mathrm{rank}}(D).
```
The classical constant-term hypothesis in Theorem 6.1 follows from sign coherence. By the two tropical dualities above, $`G_S^{-\bar B_T;T}=\bar D^{-1}\bar C_T^T\bar D`$. The last $`n`$ entries of its $`j`$-th column vanish. Thus $`r=-C q`$ with $`q\ge0`$, as required. This also works when $`B`$ is singular.

## A change at a column meeting the starting label

If $`u_j>1`$, the first layer cannot change. If $`u_j=1`$, the only possible change is at $`r=u`$, from the term of index zero. By (1) and (2) the change is $`\sigma[d_j/d_k]_{v^{d_k}}`$. We have $`g(u)=d_k`$ because $`D c=d_k G^{-T}e_k`$ and $`G`$ is unimodular. If $`\sigma=1`$, the index $`u`$ is absent before mutation by $`-C^{-1}u=-e_k`$. If $`\sigma=-1`$, it is absent afterwards by the same test in the new seed. Thus these steps only insert or remove an entire coefficient $`L(u)`$. This proves the no-missing-column assertion, and shows that such steps preserve positivity even if other coefficients are more complicated.

## One direction of missing columns

Until the first step with $`c_j=0`$, every row $`i\ne j`$ of $`G`$ stays nonnegative. In fact only the active column of $`G`$ can change at a mutation. A change of sign in row $`i`$ requires it to be supported on the active column alone. By $`G^T D C=D`$ this would imply $`c=\pm e_i`$.

At the first step with $`c_j=0`$, the identity $`G^T D c=d_k e_k`$ and nonnegativity off row $`j`$ imply that $`c`$ is positive and every row in its support is supported on column $`k`$ alone. Invertibility and primitivity then give $`c=e_i`$ for one $`i\ne j`$. By hypothesis every later active column missing $`j`$ equals $`\pm e_i`$. The signs alternate. Indeed at each such step row $`i`$ of $`G`$ is supported on the active column and flips sign there, as also follows by applying duality to the new active column $`-c`$. It cannot flip elsewhere.

Fix a line of first-layer indices $`r+\mathbb Z e_i`$. Use a variable $`z`$ to encode the coefficients on it, with a shift by $`e_i`$ represented by multiplication by $`z`$. Put $`e=d_i`$ and $`M=|(B r)_i|`$, constant on this line. A step at $`c=\sigma e_i`$ has $`d_k=e`$ and $`m=\sigma (B r)_i`$. If $`M>0`$ these steps alternate between multiplication and division by $`F_M^e`$. Steps between them add signed integer multiples of $`L(r')`$ at individual indices $`r'`$ on the line.

## A division lemma

Call a Laurent polynomial on the line admissible if at each index $`r'`$ its coefficient is an integer multiple, possibly negative, of $`L(r')`$. Suppose $`M>0`$ and $`P`$ is admissible with $`Q=P/F_M^e`$ Laurent. Then $`Q`$ is admissible.

Assume $`P\ne0`$ and start the indexing at its least power of $`z`$. Write $`g_a=g(r'+a e_i)`$, where $`r'`$ is that first index. Every $`g_a`$ divides both $`d_j`$ and $`eM`$, since the entries $`d_i b_{il}`$ are integer multiples of $`d_l`$. The constant coefficient in $`z`$ of $`Q`$ equals that of $`P`$. For the largest degree in $`v`$, additivity under products gives
```math
 d_j-g_0\le\deg_v Q=\deg_v P-e\lfloor M^2/4\rfloor
 \le d_j-1-e\lfloor M^2/4\rfloor.
```
The degree of the product (2) is the sum of its positive shifts. Thus $`M\ge4`$ is impossible. When $`M=1`$, all $`g_a`$ coincide because they divide $`e`$ and the step of the weighted index is $`e e_i`$. Division by $`1+z`$ preserves the indicated integer multiples.

When $`M=2`$ or $`3`$, the displayed inequality forces $`g_0=eM`$, since this is the only divisor of $`eM`$ strictly greater than $`e\lfloor M^2/4\rfloor`$. Hence $`g_a=e\gcd(M,a)`$. In particular $`\deg_v Q\le d_j-eM`$. Put $`T=[d_j/(eM)]_{v^{eM}}`$. Each interior coefficient of $`F_M^e`$ is $`[M]_{v^e}`$, and $`T[M]_{v^e}=[d_j/e]_{v^e}`$.

Compare coefficients in $`P=F_M^e Q`$ in increasing order. At multiples of $`M`$ the quotient coefficients are integer multiples of $`T`$, and at other indices they vanish. Indeed, assuming this at earlier indices, at a multiple of $`M`$ only the previous multiple can contribute besides the current index. At any other index the quotient coefficient must be a multiple of $`[d_j/e]_{v^e}`$ by the interior-coefficient identity. Its degree would be $`d_j-e`$ if nonzero, contradicting the bound. This proves the lemma.

## Completion

Before any multiplication on the fixed line, the coefficient polynomial is admissible. This holds initially, after the intervening insertions and removals, and after a possible initial division by the lemma. Whenever the actual coefficient polynomial is admissible, it is positive by classical positivity at $`v=1`$, since $`L(r')`$ specializes to a strictly positive integer.

A multiplication preserves positivity, as do all intervening insertions and removals. If the next division occurs, write the polynomial just before it as $`F_M^e A+P`$, where $`A`$ was admissible just before multiplication and $`P`$ is the sum of the intervening changes. The quotient is Laurent by the Laurent phenomenon, so $`P/F_M^e`$ is Laurent. The lemma gives admissibility of $`A+P/F_M^e`$ and hence positivity again. This covers every step. Lines with $`M=0`$ have only insertions and removals. The proof does not handle interactions of two different missing-column directions.
