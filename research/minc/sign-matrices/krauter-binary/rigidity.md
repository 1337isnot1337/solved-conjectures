# Rigidity of equal permanents and a restriction on cube covers

**Research result, 11 December 2026.** This rules out a construction for [Kräuter’s minimum-permanent problem](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7634443870). The minimum problem remains open. The proof is written, with no independent review or Lean verification.

## A rectangular rigidity theorem

Let $`A=(a_{ri})`$ have $m$ rows, $n$ columns and entries in $`\{-1,1\}`$. Suppose $`n\ge 2m-1`$, with $`m\ge1`$. If every choice of $m$ columns gives the **same permanent**, then each row is constant. In particular the common value is $`\pm m!`$. Equality here includes the sign.

There can be exceptions at $`n=2m-2`$. For instance, at $`m=3`$ take two copies of the row $`(1,1,-1,-1)`$ and one row of ones. Each choice of three columns gives permanent $`-2`$.

### Division in the squarefree algebra

Work in the graded algebra

```math
 R=\mathbb R[x_1,\ldots,x_n]/(x_1^2,\ldots,x_n^2).
```

Write $`x_T=\prod_{i\in T}x_i`$, $`L=\sum_i x_i`$ and $`L_r=\sum_i a_{ri}x_i`$. Multiplication by $L$ is injective from degree $d$ to degree $`d+1`$ for $`2d\lt n`$. Indeed, give the squarefree basis the usual orthonormal inner product. For multiplication $U$ by $L$, its adjoint $D$ removes one variable in all possible ways. On degree $d$ the relation $`DU-UD=(n-2d)I`$ follows by cancelling the terms which exchange two variables. Consequently

```math
 \|Uf\|^2=\|Df\|^2+(n-2d)\|f\|^2.
```

The same injectivity holds for multiplication by any $`L_r`$ by changing the signs of the variables. In particular the product of the row forms is nonzero, since $`2(m-1)\lt n`$. Its coefficients are precisely the permanents under consideration. Thus, for a nonzero common permanent $P$,

```math
 L_1\cdots L_m=\frac{P}{m!}L^m.                                      \qquad (1)
```

No row can contain $m$ signs of each kind. Otherwise pair $m$ positive positions with $m$ negative positions, map the variables in each pair to a common fresh square-zero variable $`z_j`$, and send all other variables to zero. This is an algebra homomorphism. That row form maps to zero, whereas $`L^m`$ maps to $`2^m m! z_1\cdots z_m`$.

Negate rows as needed to make the negative set $`B_r`$ of each row have size at most $`m-1`$, updating $P$ accordingly. Write $`X_r=\sum_{i\in B_r}x_i`$. Since $`(2X_r)^m=0`$, the difference-of-powers identity and injectivity give the **unique quotient**

```math
 \prod_{s\ne r} L_s
   =\frac{P}{m!}\sum_{d=0}^{m-1} L^{m-1-d}(2X_r)^d.
```

For $`|T|=m-1`$ the coefficient of $`x_T`$ is therefore

```math
 \frac Pm h(|T\cap B_r|),
 \qquad h(t)=\sum_{d=0}^t\frac{2^d\binom td}{\binom{m-1}d}.
```

In fact the contribution before multiplication by $`P/m!`$ is $`2^d d!(m-1-d)!\binom td`$. In particular $h$ is strictly increasing on the integers from zero to $`m-1`$.

### Comparing two column choices

The case $`m=1`$ is immediate. Suppose $`m\ge2`$. Expanding the permanent on $`T\cup\{i\}`$ in column $`i\notin T`$ gives

```math
 \sum_{r=1}^m a_{ri} h(|T\cap B_r|)=m.                               \qquad (2)
```

Fix any $`(m-2)`$-set $S$ of columns. For a row $r$ put $`t_r=|S\cap B_r|`$ and $`w_r=h(t_r+1)-h(t_r)>0`$. Use (2) with $`T=S\cup\{j\}`$ and with $`T=S\cup\{k\}`$, for distinct $`i,j,k`$ outside $S$. Subtraction, using $`1_{B_r}(j)=(1-a_{rj})/2`$, yields

```math
 \sum_r w_r a_{ri}a_{rj}=\sum_r w_r a_{ri}a_{rk}.
```

Thus the $`q=n-m+2\ge m+1`$ columns outside $S$, scaled in row $r$ by $`\sqrt{w_r}`$, have a Gram matrix with constant diagonal $b$ and constant off-diagonal $c$. If $`b=c`$, these columns are identical. Otherwise the matrix has rank at least $`q-1`$, since it acts as $`b-c`$ on the orthogonal complement of the all-ones vector. Its rank is at most $m$.

For $`n\ge2m`$ only the identical case is possible. Every two columns can be kept outside $S$, proving the assertion in this range.

For $`n=2m-1`$, the nonidentical case requires $`q=m+1`$ and $`b+mc=0`$. The scaled columns then sum to zero, so the original columns also sum to zero. They are pairwise distinct since $`b\ne c`$. For $`m=2`$ three sign columns cannot sum to zero. For $`m\ge3`$, fix two unequal columns. Every choice of $`m+1`$ columns containing them must sum to zero. Swapping one of the other chosen columns with any omitted column shows that all $`2m-3`$ remaining columns coincide. This contradicts pairwise distinctness, since at least two of them are chosen together. This proves the theorem.
## A sharp restriction on a permanent formula

Consider $`n=2m+1`$, $`m\ge1`$, and an $`n\times n`$ sign matrix $A$. Suppose there are real shifts $`b_r`$ for which the product

```math
 F(x)=\prod_{r=1}^n \left(b_r-\sum_{i=1}^n a_{ri} x_i\right)
```

is nonzero at just one vertex of $`\{0,1\}^n`$. Reflecting coordinates to move that vertex to the origin only changes column signs and the shifts. Then all $`b_r\ne0`$. The alternating sum over the cube satisfies

```math
 \mathop{\mathrm{per}} A
   =\sum_{x\in\{0,1\}^n}(-1)^{|x|}F(x)
   =\prod_r b_r,                                                    \qquad (3)
```

where $`|x|=\sum_i x_i`$. Only monomials involving all variables contribute to the first equality, so in total degree at most $n$ only the full squarefree monomial matters. It is tempting to prescribe the shifts to obtain the smallest permanent allowed by divisibility.

**Corollary.** In these coordinates exactly $m$ of the shifts are even. The corresponding hyperplanes must be the layers

```math
 |x|=2,\quad |x|=4,\quad\ldots,\quad |x|=2m.
```

In particular $`2^m m!`$ divides the permanent. For every odd $`n\ge7`$ this method cannot attain the conjectured minimum $`2^{n-\lfloor\log_2(n+1)\rfloor}`$.

**Proof.** A product supported only at the origin needs degree at least $n$, by the same alternating sum. No factor is redundant, so each $`b_r`$ is an integer. The parity of a signed sum of zero-one coordinates is the parity of $`|x|`$. Write $E$ for the product of the even-shift factors and $O$ for the product of the odd-shift factors, each normalized to equal one at the origin.

Use the characters $`\chi_T(x)=(-1)^{\sum_{i\in T}x_i}`$. A polynomial of degree at most $d$ uses only characters with $`|T|\le d`$, since $`x_i=(1-\chi_{\{i\}})/2`$. Write $`\chi=\chi_{[n]}`$. Multiplication by $`\chi`$ exchanges complementary subsets.

- On the odd-weight vertices $O$ vanishes. Thus $`O=\chi O`$, impossible in degree at most $m$ since the two sides would have disjoint character support and $`O(0)=1`$. There are at least $`m+1`$ odd factors.
- On the even-weight vertices $E$ equals the indicator of zero. Thus $`E+\chi E=2\,1_{\{0\}}`$. The right side has every character present. There must be at least $m$ even factors to supply the terms of weight $m$ or $`m+1`$.

Both counts are exact. Moreover $E$ is uniquely determined on the **entire** cube since it has degree at most $m$ and its coefficients are precisely the low-degree coefficients of $`2\,1_{\{0\}}`$. In particular it agrees there with

```math
 \prod_{j=1}^{m}\left(1-\frac{x_1+\cdots+x_n}{2j}\right),
```

which has the required degree and values on even-weight vertices. In the unique multilinear representative, all coefficients of degree $m$ are the same nonzero number. Reducing powers by $`x_i^2=x_i`$ cannot change any squarefree coefficient of top degree. Hence the $m$ even rows of $A$ have all their maximal permanents equal, by comparing these coefficients after removing the common normalizing constant. The rigidity theorem forces each of these rows to be constant. They cover all $m$ nonzero even layers and each covers just one layer, proving the assertion. The odd factor $3$ of $`m!`$ when $`m\ge3`$ gives the exclusion.

The cutoff is sharp. At $`n=5`$ take the two even layers and use three further rows with shift one and negative sets $`\{1,2\}`$, $`\{3,4\}`$, $`\{1,3\}`$. Every singleton avoids one of the three pairs. Every triple meets a pair in exactly one point, since the only triples not split by the first two pairs consist of one of those pairs and point five. The full set meets every pair in two points. These hyperplanes therefore cover all nonzero vertices and (3) gives $`2\cdot4=8`$, exactly the minimum. At $`n=3`$ the layer two, the layer one and the signed sum with negative set $`\{1\}`$ equal to one work. The one-dimensional case uses just the layer one.

The argument excludes a **single nonzero summand** in (3) in large odd orders. It imposes no such conclusion on cancellations among several summands, on cube vertices with unequal coordinate spacings, or on a general sign matrix.
