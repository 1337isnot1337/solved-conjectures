# How far can graph eigenvalue multiplicity fall short of the degree bound?

OpenAI Codex and Cinna Davis, 27 December 2026 · [Issue 3319](https://github.com/1337isnot1337/solved-conjectures/issues/3319)

Fix a totally real algebraic integer $`\lambda`$ of degree $`d>1`$. Let $`E_s(n,\lambda)`$ be its largest multiplicity as an adjacency eigenvalue of a simple undirected graph of order $`n`$. Each of the $`d`$ conjugates has the same multiplicity, so
```math
 D_\lambda(n)=\frac nd-E_s(n,\lambda)\ge0.
```

[Bukh, Section 7](https://arxiv.org/pdf/1508.00145v5#page=23), asked whether this deficit is at least $`c\sqrt n`$ for some fixed $`\lambda`$, some $`c>0`$ and every sufficiently large $`n`$.

**Theorem 1.** Write $`f`$ for the monic minimal polynomial of $`\lambda`$. Let $`\mathcal I_f`$ be the monic integer polynomials of degree $`d-1`$ with one root strictly between each two consecutive roots of $`f`$. If $`f'/d`$ is outside the convex hull of $`\mathcal I_f`$, then
```math
 D_\lambda(n)=\Theta_\lambda(n/\log n).
```
In particular this holds if $`\mathcal I_f`$ is empty. For example,
```math
 E_s(n,2\cos(2\pi/21))=\frac n6-\Theta(n/\log n).
```

Indeed [Yatsyna, Theorem 2 and (5.1)](https://arxiv.org/pdf/1808.01441v1#page=8), gives the empty-set condition for $`2\cos(2\pi/q)`$ when $`q>20`$ is square-free, neither prime nor twice a prime, and $`q\ne30`$. At $`q=21`$ the polynomial is
```math
 x^6-x^5-6x^4+6x^3+8x^2-8x+1.
```
The [earlier construction](https://github.com/1337isnot1337/solved-conjectures/blob/645ded3b04f97e40016e0ed6d1199f6d3c9689e5/research/bukh-graph-multiplicity/RATE.md) gives the upper bound on $`D_\lambda(n)`$ for every fixed $`\lambda`$. We prove the matching lower bound under the stated condition.

## 1. Rounding the diagonal

We use Euclidean operator norms. Write $`\|a\|_{\mathbb Z}`$ for distance from a real number to the nearest integer.

**Lemma.** Suppose $`G+R`$ is an integer matrix of order $`n`$, $`\|G\|\le C`$ with $`C`$ fixed, and $`R`$ has rank at most $`s`$. Along any sequence with $`n\to\infty`$ and
```math
 s\log(2+n\|R\|)=o(n),
```
we have $`\sum_i\|G_{ii}\|_{\mathbb Z}^2=o(n)`$.

**Proof.** For binary columns $`x`$, the points $`Rx`$ lie in a ball of radius $`\sqrt n\|R\|`$ in at most $`s`$ dimensions. We can cover them by at most
```math
 (1+2\sqrt n\|R\|)^s=\exp(o(n))
```
balls of radius one. Take a maximal set at pairwise distances greater than one and compare the volumes of the disjoint balls of radius one half with that of the enlarged ball. In dimension zero one ball suffices. Some center $`z`$ therefore gives a set $`S`$ of at least $`2^n\exp(-o(n))`$ binary columns $`y`$ with $`\|Ry-z\|_2\le1`$. For all such $`y`$, the point $`Gy+z`$ is within one of an integer vector.

For uniform $`X\in\{0,1\}^n`$ let $`h(X)`$ be its Hamming distance to $`S`$. We claim that $`\mathbb E h=o(n)`$. Reveal the bits in order and take conditional expectations of $`h`$. Each increment, conditional on the past, takes opposite values of magnitude at most $`1/2`$ with equal probability, since one bit changes $`h`$ by at most one. Using $`\cosh u\le\exp(u^2/2)`$ at each step gives
```math
 \Pr(h=0)\le \mathbb E\exp(-t h)
 \le \exp(-t\mathbb E h+nt^2/8)
```
for $`t\ge0`$. Take $`t=4\mathbb E h/n`$ and use $`\Pr(h=0)\ge\exp(-o(n))`$.

Choose a nearest $`y\in S`$ in Hamming distance. The Euclidean distance from $`GX+z`$ to the integer grid is at most $`1+C\sqrt{h(X)}`$. Thus
```math
 \sum_i\mathbb E\,\|(GX+z)_i\|_{\mathbb Z}^2
 \le 2+2C^2\mathbb E h=o(n).
```
Flipping bit $`i`$ preserves the uniform distribution and changes coordinate $`i`$ of $`GX+z`$ by $`\pm G_{ii}`$. By the triangle inequality modulo one and $`(a+b)^2\le2a^2+2b^2`$, the $`i`$-th summand is at least $`\|G_{ii}\|_{\mathbb Z}^2/4`$. This proves the lemma. $`\square`$

## 2. An interlacing obstruction

We prove more generally that, under the hypothesis of Theorem 1, a symmetric integer matrix $`A`$ of order $`n`$, with entries of absolute value at most $`H\ge1`$ and multiplicity $`m`$ at $`\lambda`$, satisfies
```math
 (n-dm)\log(2+nH)\gg_f n
```
for all sufficiently large $`n`$. In particular, keeping the number of exceptional eigenvalues bounded forces exponential growth of the largest entry.

Suppose to the contrary that along a sequence with $`n\to\infty`$ and $`s=n-dm`$ we have $`s\log(2+nH)=o(n)`$. Write $`\lambda_1,\ldots,\lambda_d`$ for the roots of $`f`$ and $`P_j`$ for the orthogonal projection onto the $`\lambda_j`$ eigenspace of $`A`$. Put
```math
 G_k=\sum_{j=1}^d\lambda_j^k P_j,\qquad R_k=A^k-G_k\qquad(0\le k\le d-1).
```
Here $`G_0=\sum_jP_j`$. The norms of the $`G_k`$ are bounded in terms of $`f`$, while $`R_k`$ acts only on the exceptional space of dimension $`s`$ and has norm at most $`(nH)^k`$. The lemma applies to every $`k`$. Moreover $`G_0`$ is a projection with trace $`n-s`$.

At each coordinate $`i`$ put $`w_{ij}=(P_j)_{ii}`$. These numbers are nonnegative, sum over $`j`$ to at most one, and have moments $`\sum_j w_{ij}\lambda_j^k=(G_k)_{ii}`$. Define
```math
 g_i(x)=\sum_j w_{ij}\frac{f(x)}{x-\lambda_j},\qquad
 e_i=1-(G_0)_{ii}+\sum_{k=0}^{d-1}\|(G_k)_{ii}\|_{\mathbb Z}^2.
```
We have $`\sum_i e_i=o(n)`$.

Consider any convergent sequence of weight vectors with $`e_i\to0`$. The limiting weights $`w_j`$ have sum one and integer moments through order $`d-1`$. Thus the limiting polynomial $`g`$ is monic with integer coefficients. Indeed the coefficients of $`f(x)/(x-\lambda_j)`$ are integer polynomials in $`\lambda_j`$ of degrees at most $`d-1`$, by synthetic division. No $`w_j`$ can vanish, since $`g(\lambda_j)=w_j f'(\lambda_j)`$ and the irreducible $`f`$ cannot divide $`g`$. Hence these values alternate in sign in the order of the roots, so $`g\in\mathcal I_f`$.

The weights lie in a compact simplex. Since the mean of $`e_i`$ tends to zero, taking a subsequence of minimizing rows already shows $`\mathcal I_f\ne\varnothing`$. For any fixed $`\epsilon>0`$, all but $`o(n)`$ of the $`g_i`$ have coefficient vectors within $`\epsilon`$ of this set. Otherwise some rows a distance at least $`\epsilon`$ away would have errors tending to zero, contradicting the preceding limit argument. All coefficient vectors are bounded. The set $`\mathcal I_f`$ is finite since its roots are bounded and its coefficients integral. Replacing each $`g_i`$ by a nearest member therefore changes the mean by $`o(1)`$.

On the other hand,
```math
 \frac1n\sum_i g_i(x)=\frac mn\sum_j\frac{f(x)}{x-\lambda_j}
 =\frac mn f'(x)\longrightarrow\frac1d f'(x),
```
since each projection has trace $`m`$. The convex hull of the finite set is closed, so this contradicts the hypothesis. Applying the matrix estimate with $`H=1`$ proves Theorem 1. $`\square`$

## 3. A square-root bound from the trace

There is a different obstruction even in degree two. Write $`T=\sum_j\lambda_j`$.

**Theorem 2.** If $`T>0`$ or $`T<-d`$, then $`D_\lambda(n)\gg_\lambda\sqrt n`$. Under either of these conditions the order is exactly $`\sqrt n`$ whenever $`\lambda`$ is representable, meaning that a nonempty symmetric integer matrix exists with only conjugates of $`\lambda`$ as eigenvalues.

**Proof.** First suppose $`T>0`$. For an adjacency matrix $`A`$ use the preceding decomposition $`A=G+R`$ at $`k=1`$. Put $`L=\max_j|\lambda_j|`$. We have $`\|G\|\le L`$, $`\mathop{\mathrm{tr}} G=mT`$ and $`\mathop{\mathrm{rank}} R\le s=n-dm`$.

Let $`B=R\circ R-R`$, with $`\circ`$ denoting entrywise product. Squaring entrywise a sum of $`s`$ rank-one matrices uses at most $`s(s+1)/2`$ rank-one terms. Since $`A\circ A=A`$ and $`A`$ has zero diagonal,
```math
 \begin{aligned}
 \mathop{\mathrm{rank}} B&\le s(s+1)/2+s,
 \\ B_{ij}&=(1-2A_{ij})G_{ij}+G_{ij}^2,
 \\ \mathop{\mathrm{tr}} B&=\sum_i G_{ii}^2+mT\ge mT.
 \end{aligned}
```
In particular $`\|B\|_F\le(1+L)\|G\|_F\le(1+L)L\sqrt n`$ in Frobenius norm. If $`m\ge n/(2d)`$, Cauchy–Schwarz on the nonzero eigenvalues gives
```math
 \mathop{\mathrm{rank}} B\ge\frac{(mT)^2}{\|B\|_F^2}\gg_\lambda n,
```
so $`s\gg_\lambda\sqrt n`$. Smaller $`m`$ gives $`s>n/2`$.

When $`T<-d`$, the conjugates of $`-1-\lambda`$ sum to $`-d-T>0`$. On taking the graph complement the multiplicity at $`-1-\lambda`$ is at least $`m-1`$, by restricting to eigenvectors perpendicular to the all-ones vector. This proves the same order of lower bound. For representable $`\lambda`$ the matching upper bound on $`D_\lambda(n)`$ is [Bukh, §5.6](https://arxiv.org/pdf/1508.00145v5#page=19). $`\square`$

## 4. The quadratic case

For degree two the deficit is bounded if $`T\in\{-2,-1,0\}`$ and has order $`\sqrt n`$ otherwise. Indeed every totally real quadratic integer is representable by [Bukh, Theorem 7](https://arxiv.org/pdf/1508.00145v5#page=7), citing Estes and Guralnick. It remains to prove boundedness in the three stated cases.

For $`T=0`$ or $`-1`$ the minimal polynomial has the form $`x^2-Tx-b`$ with a positive integer $`b`$, by positivity of the discriminant and irreducibility. There is a square matrix $`W`$ with entries $`0,\pm1`$ satisfying $`WW^{\mathsf T}=bI`$. Start with $`(1)`$ and increase $`b`$ by one at each step by replacing $`W`$ with
```math
 \begin{pmatrix}W&I\\ I&-W^{\mathsf T}\end{pmatrix}.
```
The matrix
```math
 H=\begin{pmatrix}0&W\\ W^{\mathsf T}&TI\end{pmatrix}
```
satisfies $`H^2-TH=bI`$, so each root occurs with multiplicity half its order $`a`$.

Let $`C`$ be the indicator matrix of the entries $`-1`$ in $`H`$, and $`J_t`$ the all-ones matrix of order $`t`$. Then
```math
 I_t\otimes H+J_t\otimes C
```
is an adjacency matrix. Its diagonal blocks are $`H+C`$, which have zero diagonal and binary entries, and all other blocks are $`C`$. Adding the second term loses at most $`a`$ dimensions of the eigenspace. Take $`t=\lfloor n/a\rfloor`$ and add isolated vertices to reach order $`n`$. This gives the bounded deficit. For $`T=-2`$, use the trace-zero construction for $`-1-\lambda`$ and take the complement. $`\square`$
