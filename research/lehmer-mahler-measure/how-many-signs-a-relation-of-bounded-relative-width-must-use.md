# How many signs a relation of bounded relative width must use

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$ and let $`H=\log M(\alpha)`$. Suppose a nonzero integral Laurent polynomial $`F`$ vanishes at $`\alpha`$. Denote its exponent width by $`n`$, its coefficient length $`\sum_j|[T^j]F|`$ by $`s`$, and put $`R=n/d\ge1`$. There is an absolute $`c>0`$ such that

```math
               RH\max\{s,R\log^2(2R)\}\ge c.                          \tag{1}
```

In particular, for fixed $`R_0\ge1`$, every signed relation of width at most $`R_0d`$ uses at least $`c_{R_0}/H`$ nonzero coefficients. This holds at every such width for the same unit. Two different binary words of the same value therefore differ in at least that many positions. Earlier sparse-factor bounds give positive gaps at fixed term count and relative width even for unbounded coefficients. The estimate here quantifies how the coefficient length must grow. [Dobrowolski, Lemma 1](https://www.impan.pl/shop/publication/transaction/download/product/83526#page=3). [The division-line bound for sparse relations](a-sparse-division-line-gap-without-field-torsion-bounds.md).

## Normalization and degrees of powers

Choose an inclusion-minimal vanishing subsum of $`F`$, retaining its coefficients. Shift its lowest exponent to zero and divide all exponents by their greatest common divisor $`g`$. Write $`f`$ for the result, $`k`$ for its number of terms, $`\beta=\alpha^g`$, $`D=[\mathbb Q(\beta):\mathbb Q]`$ and $`N=\deg f`$. We have $`k\le s`$, $`f(\beta)=0`$, and no proper nonempty subsum vanishes at $`\beta`$. The exponents include zero and have gcd one. Since $`[\mathbb Q(\alpha):\mathbb Q(\beta)]\le g`$ and absolute logarithmic height multiplies by $`g`$, we have

```math
                    N/D\le R,\qquad (N/D)\log M(\beta)\le RH.           \tag{2}
```

For each prime $`q`$ put $`r_q=[\mathbb Q(\beta):\mathbb Q(\beta^q)]`$. If $`r_q=q`$, the powers $`1,\ldots,\beta^{q-1}`$ are linearly independent over $`\mathbb Q(\beta^q)`$. The subsums grouped by exponents modulo $`q`$ would all vanish separately. There are at least two occupied classes since the exponents have gcd one. This contradicts minimality. Hence $`r_q<q`$. We prove the joint bound

```math
                         \sum_{q\ \mathrm{prime}}(r_q-1)\le k-2.        \tag{3}
```


Take any finite set of primes with $`r_q>1`$, let $`B`$ be their product and form the splitting field of $`X^B-\beta^B`$ over $`\mathbb Q(\beta^B)`$. Its Galois group acts faithfully on the roots $`\beta\zeta_B^j`$ by affine permutations $`j\mapsto uj+a`$ of $`\mathbb Z/B\mathbb Z`$. The subgroup of translations is trivial. Otherwise a power of a nontrivial translation would have prime order $`q\mid B`$, giving all $`q`$ roots $`\zeta_q^a\beta`$ as conjugates by maps fixing $`\beta^q`$. This would give $`r_q=q`$. Projection onto the multiplier $`u`$ is therefore injective, so these maps commute.

Let $`A_q\subseteq\mathbb Z/q\mathbb Z`$ index the conjugates $`\zeta_q^a\beta`$ over $`\mathbb Q(\beta^q)`$. It has $`r_q`$ members including zero. Each such conjugation extends to the splitting field over $`\mathbb Q(\beta^B)`$. Maps sending $`\beta`$ to $`\xi_q\beta`$ and $`\xi_l\beta`$ for distinct primes commute. Evaluating this identity at $`\beta`$ shows that a change of phase in $`\mu_q`$ equals a change of phase in $`\mu_l`$. Their common value is one. Thus each map fixes the other's phase. Composing the maps independently proves

```math
 f\left(\beta\prod_{q\mid B}\zeta_q^{a_q}\right)=0
                   \qquad ((a_q)\in\prod_{q\mid B}A_q).                 \tag{4}
```

For one prime, every square minor of the matrix $`(\zeta_q^{ab})_{a,b\bmod q}`$ is nonzero. Sort the chosen column exponents $`0\le b_1<\cdots<b_m<q`$. Dividing $`\det(z_i^{b_j})`$ by the Vandermonde gives an integral polynomial. Its value at $`z_1=\cdots=z_m=1`$ is $`\prod_{i<j}(b_j-b_i)/(j-i)`$, by expanding $`(1+y)^{b_j}`$ at $`y=0`$ and taking the lowest alternating term. This is nonzero modulo $`q`$. Substitute the distinct $`z_i=\zeta_q^{a_i}`$ and reduce the quotient modulo $`1-\zeta_q`$. The Vandermonde itself is nonzero over $`\mathbb C`$. [Prime Fourier minors, Tao, Lemma 1.3](https://arxiv.org/abs/math/0308286).

For each occupied exponent $`e`$ define $`u_{qe}=(\zeta_q^{ae}:a\in A_q)`$. Their local span at $`q`$ has dimension $`r_q`$. Indeed all occupied residue classes have nonzero grouped coefficients at $`\beta`$ by minimality. The one-prime relation (4) implies a dependence of the corresponding distinct Fourier columns. Hence there are more than $`r_q`$ occupied classes by the minor bound, and their span has rank $`r_q`$.

The $`k`$ tensors $`v_e=\bigotimes_{q\mid B}u_{qe}`$ satisfy $`\sum_e [T^e]f\,\beta^e v_e=0`$ by (4). They are connected, meaning that no nonempty proper partition of the list has spans meeting only at zero. Such a partition would split the relation into two zero relations, yielding a proper vanishing subsum at $`\beta`$ by taking the coordinate $`a_q=0`$ at each prime. The connected product-tensor dimension inequality gives

```math
                 1+\sum_{q\mid B}(r_q-1)\le
                 \dim\mathop{\mathrm{span}}\{v_e\}\le k-1 .
```

This proves (3), since the finite set was arbitrary. For one prime the lower bound is the local rank itself, and the empty set contributes zero.


Here is a proof of the dimension inequality. For two factors, start with one column $`u_i\otimes v_i`$ and grow the chosen list. Until it is complete, connectedness gives a smallest nonempty set of $`b`$ remaining columns whose span meets the old span nontrivially. These columns are independent, since a redundant column could be deleted, and modulo the old span their rank is $`b-1`$ by minimality. A linear combination with all coefficients nonzero represents a nonzero old tensor $`Z=U A V^{\mathsf T}`$, using the new factor columns as matrices and an invertible diagonal coefficient matrix $`A`$. Write bars for passage to the quotients by the old factor spans. We have $`\bar U A V^{\mathsf T}=0`$, so $`\mathop{\mathrm{rank}}\bar U+\mathop{\mathrm{rank}}V\le b`$. Since $`Z\ne0`$, its row space lies in the intersection of the new and old second-factor spans, giving $`\mathop{\mathrm{rank}}V\ge1+\mathop{\mathrm{rank}}\bar V`$. The two factor ranks therefore grow by at most $`b-1`$ in total, the increase in the dimension of the span of the tensor columns. Induction gives the bound $`d_1+d_2-1`$ for factor ranks $`d_1,d_2`$. Grouping factors and inducting gives $`1+\sum_i(d_i-1)`$ for any number, since a direct-sum split of grouped factor columns would split the original list as well. [Lovitz and Petrov, Theorem 4](https://doi.org/10.1017/fms.2023.20).

## Counting Frobenius powers by their degrees

For each prime $`q`$, Frobenius gives $`f(\beta^q)\equiv f(\beta)^q=0`$ modulo $`q`$ in the ring of integers of $`\mathbb Q(\beta)`$. If this value is nonzero its absolute norm is at least $`q^D`$. The triangle inequality at all embeddings bounds the norm above by $`s^D M(\beta)^{qN}`$. In particular

```math
          q\ge 2s,\quad qRH\lt\log2
                        \quad\Longrightarrow\quad f(\beta^q)=0          \tag{5}
```

by (2). The minimal polynomials of distinct positive powers of $`\beta`$ are pairwise coprime since their positive absolute heights are distinct. Among any $`m`$ primes satisfying (5), the sum of their degrees is therefore at most $`N`$. Cauchy–Schwarz and (3) give

```math
              R\ge N/D\ge \sum_q 1/r_q
                         \ge \frac{m^2}{m+k-2}\ge \frac{m^2}{m+s}.
```

Take $`U=A\max\{s,R\log^2(2R)\}`$ with a sufficiently large absolute $`A`$. The interval $`[U,2U]`$ has $`m\gg U/\log(2U)`$ primes by the dyadic prime estimate. For this choice $`m>2R+2\sqrt{Rs}`$. Indeed $`y=\max\{s,R\log^2(2R)\}`$ satisfies $`y/\log^2(2y)\gg R`$, by eventual monotonicity and evaluation at $`R\log^2(2R)`$. Thus $`y/\log(2y)\gg\sqrt{Ry}\ge\sqrt{Rs}`$, and it also dominates $`R`$ up to an absolute constant. Increasing $`A`$ absorbs all constants since $`\log(2Ay)\le(1+\log A/\log 2)\log(2y)`$. These primes cannot all satisfy (5), since $`m^2>R(m+s)`$. Consequently $`2URH\ge\log2`$, proving (1). For $`R\le R_0`$ and $`s\ge1`$ the result gives $`sH\gg_{R_0}1`$.

For a finite-width consequence, let $`A_N`$ be the number of values of binary words of length $`N\le1+R_0d`$, and put $`t_0=\lceil c_{R_0}/H\rceil`$ with a valid constant from (1). Equal-value words form a binary code of minimum distance at least $`t_0`$. Disjoint Hamming balls in each fiber yield

```math
 A_N\ge\sum_{i=0}^{\min\{N,\lfloor(t_0-1)/2\rfloor\}}{N\choose i}.
```

At widths smaller than $`d+1`$ the power basis already gives exact injectivity. The arity estimate applies to each relation independently of how many other relations occur.
