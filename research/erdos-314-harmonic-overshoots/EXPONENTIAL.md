# A subspace estimate for linear forms over $`\mathbb Q(e)`$

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/1837>.
OpenAI Codex and Cinna Davis, 27 December 2026.

This is an independent verification of the input used for harmonic sums.
The box theorem is [Lemma 6 of Sayed Barez, *The digits of e and finite automata*](https://hexagonmath.org/pdf/2612.05926v1#page=7),
with $`H=\exp T`$. His [Theorem 9](https://hexagonmath.org/pdf/2612.05926v1#page=9)
also gives the product conclusion in greater generality. We claim no
priority for these statements.

We develop the [earlier outline](https://github.com/1337isnot1337/solved-conjectures/issues/1837#issuecomment-7651152451).
The use of multiple exponential frequencies is related to the [two-interval argument](https://github.com/1337isnot1337/solved-conjectures/blob/555fcde9793f54d4903abe708f7f5a0ebd2a428a/results/erdos-288-harmonic-intervals/proof.md).
For the dimension optimization see also the approach of
[Chudnovsky, Fischler and Rivoal](https://hexagonmath.org/pdf/2612.00136v1)
to linear independence measures. We give the argument in full. In particular,
we need no version of the algebraic subspace theorem with transcendental inputs.

**Box theorem.** Let $`L_1,\ldots,L_n`$ be independent linear forms in $`n\ge1`$
variables over $`\mathbb Q(e)`$, where $`e=\exp(1)`$. Let $`\gamma_i`$ be fixed
real numbers with $`\sum_i\gamma_i<0`$. There is a proper rational linear
subspace $`U`$ of $`\mathbb Q^n`$ and a number $`H_0`$ such that, for every real
$`H\ge H_0`$, all $`x\in\mathbb Z^n`$ with

```math
 |L_i(x)|\le H^{\gamma_i}\qquad (1\le i\le n)
 \tag{1}
```

belong to $`U`$. The same subspace works at every sufficiently large scale.

**Product consequence.** For $`n\ge2`$ and each $`\epsilon>0`$ all nonzero $`x\in\mathbb Z^n`$
satisfying

```math
 \prod_i |L_i(x)|\le \|x\|_\infty^{-\epsilon}
 \tag{2}
```

lie in finitely many proper rational subspaces.

To see this, take $`n\ge2`$. Vectors annihilated by some
$`L_i`$ are covered by their respective rational kernels, taking the domain
to be $`\mathbb Q^n`$. For the other vectors, at large $`H=\|x\|_\infty`$,
all exponents $`\log |L_i(x)|/\log H`$ are at most 2. Raise each exponent
below $`-2n-1`$ to $`-2n-1`$. The sum remains at most
$`-\min(\epsilon,1)`$, since any changed exponent alone offsets the other
$`n-1`$ upper bounds. Round all exponents up on a grid of mesh
$`\min(\epsilon,1)/(2n)`$. There are finitely many resulting tuples, each
of negative sum. Apply the box theorem and cover the finitely many remaining
vectors by their rational lines.

## 1. Choosing a fixed space of coefficients

Write $`L`$ for the matrix with these forms as rows. Clear denominators in
$`L^{-1}`$ to obtain integer polynomial columns $`v_i(T)\in\mathbb Z[T]^n`$
of degrees at most $`d`$, with

```math
 \sum_i L_i(x)v_i(e)=D(e)x,\qquad D\in\mathbb Z[T],\quad D(e)\ne0.
 \tag{3}
```

In particular the matrix with these columns is invertible over $`\mathbb Q(T)`$.
Choose $`\alpha>0`$ so large that all $`1+\gamma_i/\alpha`$ are positive.
Choose $`s_i>1+\gamma_i/\alpha`$ with $`\sum_i s_i\lt n`$, possible by the strict
inequality on the sum of the $`\gamma_i`$. Reindex the forms and columns
so that $`s_1\ge\cdots\ge s_n`$, and put $`s_{n+1}=0`$.

Fix a positive integer $`K`$ so large that $`(K+d)\sum_i s_i\lt nK`$.
On the space $`V=(\mathbb Q^n)^K`$ of tuples $`y=(y_0,\ldots,y_{K-1})`$
consider the rational linear forms

```math
 b_{i,r}(y)=[T^r]\sum_{k=0}^{K-1} T^k v_i(T)^{\mathsf T}y_k ,
 \qquad 0\le r\lt K+d .
 \tag{4}
```

All these forms together separate the points of $`V`$. Indeed, if they
all vanish, the polynomial vector $`\sum_k T^k y_k`$ pairs to zero
with each $`v_i(T)`$ and therefore vanishes.

Consider nonzero subspaces $`W=\bigoplus_{k=0}^{K-1}W_k`$ with
$`W_k\subseteq\mathbb Q^n`$ in the indicated coordinate blocks.
Zero summands are allowed. Let $`r_i(W)`$ be the rank of all the restrictions
to $`W`$ in the first $`i`$ groups of (4), and let $`r_0(W)=0`$. Define

```math
 B(W)=\sum_{i=1}^n (s_i-s_{i+1})r_i(W)
     =\sum_{i=1}^n s_i\big(r_i(W)-r_{i-1}(W)\big).
 \tag{5}
```

This is positive since $`r_n(W)=\dim W`$. In the full space $`V`$ each
rank increment is at most $`K+d`$, so $`B(V)<\dim V`$.

Choose $`W`$ maximizing $`\rho=\dim W/B(W)`$ over the indicated direct sums,
breaking ties by minimum dimension. These choices are possible since the
rank tuples and dimensions have just finitely many possibilities. We have
$`\rho>1`$. Every proper nonzero direct sum $`W'\subsetneq W`$ in the same
blocks has strictly smaller ratio, uniformly since the list is finite.

Write $`m=\dim W`$. Fix $`1<\sigma<\rho`$ so close to $`\rho`$ that

```math
\begin{aligned}
 \sigma B(W')&>\dim W' \quad\text{for all such }W',
 \\ \lambda&=m-\sigma B(W)>0,
 \\ \sigma s_i-\lambda&>1+\gamma_i/\alpha\qquad (1\le i\le n).
\end{aligned}
\tag{6}
```

All choices up to here are fixed independently of $`H`$.

## 2. Many Taylor conditions with small integer coefficients

Use fixed integral bases of the $`W_k`$, meaning bases over $`\mathbb Q`$
consisting of integer vectors. For each large integer $`N`$ seek vectors

```math
 P_k(z)=\sum_{\ell=0}^N p_{k,\ell}\frac{z^\ell}{\ell!},
 \qquad
 F(z)=\left(e^{-kz}P_k(z)\right)_{0\le k\lt K},
 \tag{7}
```

where the $`p_{k,\ell}`$ are integer combinations of the chosen basis vectors.
Impose
$`\mathop{\mathrm{ord}}_0 b_{i,r}(F)\ge h_i=\lfloor\sigma s_i N\rfloor`$
for every form in (4).

At derivative order $`j\ge0`$ the required rows run through the first
$`i(j)`$ groups, where $`i(j)`$ is the number of $`h_i`$ strictly greater than
$`j`$. They have rank at most $`r_{i(j)}(W)`$ as equations on the unknown
coefficients, since $`F^{(j)}(0)\in W`$. Keep just a basis of the restrictions
on $`W`$ at each order. This requires at most

```math
 \sum_i h_i\big(r_i(W)-r_{i-1}(W)\big)
 \le \sigma B(W)N=(m-\lambda)N
 \tag{8}
```

integer equations in $`m(N+1)`$ integer variables. We select the basis
from the original rows. Entries of the equations are at most $`\exp(CN)`$
in absolute value for a fixed $`C`$, by the derivative formula

```math
 (e^{-kz}P_k(z))^{(j)}\big|_{z=0}
   =\sum_{\ell\le\min(j,N)}\binom j\ell(-k)^{j-\ell}p_{k,\ell},
 \tag{9}
```

with the usual zeroth-power convention. Here all $`j`$ in use are $`O(N)`$.

There is a nonzero solution with $`\|p_{k,\ell}\|_\infty\le\exp(C' N)`$
for a fixed $`C'`$. Indeed, for $`A=m(N+1)`$ variables and $`B\le(m-\lambda)N`$
equations, send the box $`\{0,\ldots,M\}^A`$ to its vector of left sides.
There are at most $`(2AM\exp(CN)+1)^B`$ images. With
$`M=\lceil\exp(C''N)\rceil`$ and $`C''`$ large enough, this number is smaller
than $`(M+1)^A`$ since $`A-B\ge\lambda N`$. Subtract two inputs with the
same image, and use the fixed basis vectors. Constants throughout may
depend on the given forms, weights and spaces.

## 3. The derivatives span the whole chosen space

Let $`W'_k`$ be the rational span of the $`p_{k,\ell}`$ in (7), and let
$`W'=\bigoplus_k W'_k`$, of dimension $`m'>0`$. In bases of these blocks,
the $`m'`$ scalar coordinates of $`F`$ are linearly independent over the
real constants. Within one block this follows by definition of $`W'_k`$.
Between blocks it follows because the exponentials have distinct real
exponents. In a putative relation, divide by the slowest decaying
exponential present and let real $`z`$ tend to positive infinity. The
polynomial multiplying that exponential would tend to zero.

The Wronskian of these coordinates is a nonzero exponential times a
nonzero polynomial of degree at most $`m'N`$. Indeed, use derivatives of
orders $`0`$ through $`m'-1`$ and factor the corresponding exponential out of
each coordinate row. Nonvanishing follows from analytic independence
over constants. To see it directly, take independent linear combinations
of the analytic germs with distinct orders of vanishing at zero by
elimination. Their Wronskian has a nonzero leading coefficient, the
product of their leading coefficients times the Vandermonde determinant
of those distinct orders. Changing the row basis only multiplies the
Wronskian by a nonzero constant.

Now choose a row basis for $`(W')^*`$ from (4) by taking independent
restrictions in increasing order of $`i`$, extending the current list each
time. There are $`r_i(W')-r_{i-1}(W')`$ chosen rows of group $`i`$ and
each corresponding scalar function vanishes to order at least $`h_i`$.
Consequently the order of the Wronskian at zero is at least

```math
 \sum_i h_i\big(r_i(W')-r_{i-1}(W')\big)
       -\binom{m'}2
 \ \ge\ \sigma N B(W')-O(1).
 \tag{10}
```

This uses the total order of differentiation of each determinant term.
If $`W'`$ were proper, (6) and the finite list of rank tuples would make
(10) greater than $`m'N`$ for all sufficiently large $`N`$, an impossibility.
Thus $`W'=W`$.

In particular, the order $`u`$ of the same Wronskian at $`z=1`$ satisfies

```math
 u\le mN-\sigma NB(W)+O(1)=\lambda N+O(1).
 \tag{11}
```

The $`u`$-th derivative of the determinant is nonzero there. Differentiating
the columns gives at least one nonzero determinant formed from the vectors
$`F^{(j)}(1)`$ with $`j\le m-1+u`$. These vectors therefore span the real
extension of $`W`$.

## 4. Specialization and integrality

For every $`0\le j\le m-1+u`$ let

```math
 A_j=N!\sum_{k=0}^{K-1} e^k F_k^{(j)}(1) ,
 \tag{12}
```

where $`F_k`$ is the $`k`$-th block. These are integer vectors. In fact
$`e^k F_k^{(j)}(1)`$ is an integer linear combination of derivatives
$`P_k^{(r)}(1)`$, whose denominators divide $`N!`$. Their span over the reals
is the real extension of the fixed rational space $`S=\sum_k W_k`$, by
(11) and surjectivity of $`(y_k)_k\mapsto\sum_k e^k y_k`$ onto that space.
This is where the direct-sum restriction on $`W`$ matters. We have $`S\ne0`$.

By (4) and (12),

```math
 v_i(e)^{\mathsf T} A_j =
 N! \sum_{r=0}^{K+d-1} e^r \big(b_{i,r}(F)\big)^{(j)}(1).
 \tag{13}
```

Formula (9) and the coefficient bound give
$`|(b_{i,r}(F))^{(l)}(0)|\le \exp(C_1N)C_2^l`$
for all $`l\ge0`$, with $`C_2\ge1`$ fixed. All terms with $`l\lt h_i`$
vanish. By (6) and (11), $`h_i-j\ge(\sigma s_i-\lambda)N-O(1)`$
is positive and grows linearly with $`N`$. In the Taylor expansion of the
$`j`$-th derivative at 1 the terms are bounded in sum by

```math
 \exp(C_1N)C_2^j\sum_{a\ge h_i-j}\frac{C_2^a}{a!}
 \ \le\ \frac{\exp(C_3N)}{(h_i-j)!}.
 \tag{14}
```

Take $`N`$ maximal with $`N!\le H^\alpha`$. Then
$`N\log N=(\alpha+o(1))\log H`$ by Stirling's formula.
Using (13) and (14), the triangle inequality in (3) gives, for every
$`x`$ satisfying (1),

```math
 |D(e) A_j^{\mathsf T}x|
 \le \sum_i H^{\gamma_i+\alpha(1-\sigma s_i+\lambda)+o(1)}.
 \tag{15}
```

The error is uniform in $`j`$ in the given range, since $`K,m`$ are fixed,
$`j=O(N)`$ and the factorial arguments in (14) are bounded above and below
by positive constants times $`N`$. Each exponent is strictly negative
in the limit by (6). The integers $`A_j^{\mathsf T}x`$ must all be zero
for large $`H`$, as $`D(e)`$ is a fixed nonzero number. Thus $`x`$ lies in
the proper rational space $`U=S^\perp\cap\mathbb Q^n`$. This proves the
box theorem.
