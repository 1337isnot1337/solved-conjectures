# One binomial coefficient for several prime divisors

**Partial theorem for [Erdős #700(iii)](https://www.erdosproblems.com/700)** · [Issue #1450](https://github.com/1337isnot1337/solved-conjectures/issues/1450) · [Separation lemma](separation.md)

For a composite integer $`n`$, put

```math
D_n(k)=\frac{n}{\gcd(n,\binom nk)},\qquad
D(n)=\max_{1\lt k\le n/2}D_n(k).
```

[Erdős and Szekeres, 1978, final question after (9)](https://static.renyi.hu/~p_erdos/1978-46.pdf#page=3) ask if $`D(n)\gg_A(\log n)^A`$ for every fixed $`A>0`$. The difficult case has many prime divisors, each contributing only a limited power. The theorem below gives a sufficient condition involving a block of digits of $`n`$ in many bases. It does not prove that all integers in the difficult case satisfy that condition.

## Many bases with a block of large digits

Fix integers $`t\ge2`$, $`a\ge1`$ and a real $`0\lt\eta\lt1`$. There are an integer $`B\ge2`$ and a real $`\delta>0`$ with the following property for all sufficiently large $`P`$.

Let $`S`$ be a set of at least $`P^\eta`$ different prime divisors of $`n`$ in $`[P,2P]`$. Suppose that for every $`p\in S`$, the base-$`p`$ digits of $`n`$ at the consecutive positions

```math
a,a+1,\ldots,a+B-1
```

are all at least $`P^{1-\delta}`$. Position zero is the units digit. No restrictions are imposed on any other digits. Then for a proportion $`1-o(1)`$ of the ordered tuples of $`t`$ distinct primes $`p_1,\ldots,p_t`$ in $`S`$, there exists a single integer $`k`$ such that

```math
1\lt k\le n/2,\qquad
k\le P^{a+B},\qquad
p_i\nmid\binom nk\quad(1\le i\le t).
\tag{1}
```

In particular $`D(n)\ge P^t`$. The row in (1) may depend on the tuple. For its $`t`$ primes the entire exact prime powers in $`n`$ divide $`D_n(k)`$ simultaneously.

## Proof

Take $`T=a(t-1)`$, and choose $`B>T+2`$ sufficiently large for the [separation lemma](separation.md) with parameters $`a,T,\eta`$. Put $`d=t(B-1)`$. Take $`\kappa>0`$ sufficiently small for that lemma and for $`d\kappa\lt\eta/4`$. Finally take $`\delta>0`$ with $`(d+1)\delta\lt\min(\kappa,\eta/4)`$.

For each tuple write

```math
M=\prod_{i=1}^t p_i^a,\qquad U_i=M/p_i^a,\qquad
\theta_{ij}=U_i/p_i^j\quad(1\le j\le B-1).
```

We first show that outside $`o(|S|^t)`$ tuples, every nonzero integer vector $`c=(c_{ij})`$ with $`|c_{ij}|\le P^\kappa`$ satisfies

```math
\left\|\sum_{i,j} c_{ij}\theta_{ij}\right\|_{\mathbb R/\mathbb Z}
>P^{T-B+\eta/4}.
\tag{2}
```

Fix such a vector, select an index $`l`$ with a nonzero row of coefficients and fix all primes other than $`x=p_l`$. The sum is exactly

```math
Cx^a+A\sum_{j=1}^{B-1}c_{lj}x^{-j},
\qquad
A=\prod_{i\ne l}p_i^a,\qquad
C=\sum_{i\ne l}\left(\prod_{h\ne i,l}p_h^a\right)
\sum_{j=1}^{B-1}c_{ij}p_i^{-j}.
```

Here $`P^T\le A\le(2P)^T`$ and $`|C|\ll P^{T-a-1+\kappa}\le P^{T-a}`$ for sufficiently large $`P`$. By the lemma at most $`O(P^{\eta/2})`$ choices of $`x`$ fail (2). The union bound costs at most

```math
O\left(P^{d\kappa+\eta/2}|S|^{t-1}\right)=o(|S|^t).
```

This uses the arithmetic dependence of the frequencies on the selected primes, before any estimate by absolute values.

Fix a tuple satisfying (2). Put

```math
\rho=\tfrac14 P^{-\delta},\qquad
H=\left\lfloor 2^{-T-3} P^{B-T-\delta}\right\rfloor.
```

We claim that there is $`1\le h\le H`$ with all fractional parts $`\{h\theta_{ij}\}`$ in $`[0,\rho]`$. Here is a direct discrepancy estimate. Use the continuous triangular function $`g`$ on the unit circle supported on $`[0,\rho]`$, zero at its endpoints, linear on each half and of integral one. Its Fourier coefficients satisfy

```math
|\widehat g(m)|\le \min(1,4/(\rho^2 m^2)) \quad(m\ne0),
\qquad
\sum_m |\widehat g(m)|\ll \rho^{-1}.
```

These estimates follow by writing it as the convolution of two normalized interval indicators on $`[0,\rho/2]`$. Expand the product of $`d`$ copies of $`g`$ at $`h\theta`$ and average over $`1\le h\le H`$. The constant term gives one. The terms with a coefficient larger than $`P^\kappa`$ in absolute value have total absolute contribution at most $`O_d(\rho^{-(d+1)}P^{-\kappa})`$ by summing the Fourier tail in that coordinate. For the remaining nonzero terms the geometric series and (2) bound the total absolute contribution by

```math
O_d\left(\frac{\rho^{-d}}{H P^{T-B+\eta/4}}\right)
=O_d\left(P^{(d+1)\delta-\eta/4}\right).
```

Both bounds tend to zero. Thus the average is positive, proving the claim.

Take $`k=hM`$. It is at most $`2^{a-3}P^{a+B-\delta}\le P^{a+B}`$ for large $`P`$. It is legal since $`n\ge P^{|S|}`$. Its first $`a`$ digits in base $`p_i`$ vanish. The remaining digits are those of $`h U_i`$. For $`1\le j\le B-1`$ the digit at position $`j-1`$ of this quotient is

```math
\left\lfloor p_i\{h U_i/p_i^j\}\right\rfloor
\le 2P\rho\lt P^{1-\delta}.
```

The top digit and every higher one are controlled by $`h U_i\le P^{B-\delta}/8`$. In particular the digit at position $`B-1`$ is at most $`P^{1-\delta}/8`$ and all higher digits vanish. The digits of $`k`$ are therefore bounded by those of $`n`$ in every selected base. Lucas's theorem yields (1).

## Necessary small digits on a putative exceptional sequence

Fix $`A>1`$, $`C>0`$ and $`a\ge1`$. If $`D(n)\le C(\log n)^A`$, then, apart from primes carrying $`o(\log n)`$ of the mass $`\sum_{p\mid n}v_p(n)\log p`$, each prime divisor $`p`$ has **some** digit in positions $`a,\ldots,a+B-1`$ smaller than $`p^{1-\delta}`$. Here $`B,\delta`$ depend only on $`a,A`$.

To see this, put $`L=\log n`$. For any exact prime-power component $`q=p^e\lt n`$ one has $`q\le n/2`$ and $`p\nmid\binom nq`$ by Lucas's theorem, so $`q\le D(n)`$. For $`n=p^e`$ composite, taking $`k=p^{e-1}`$ gives $`D_n(k)=p^{e-1}\ge\sqrt n`$ by the one carry in base $`p`$. Hence sufficiently large exceptional integers have at least two distinct prime factors and each component contributes $`O_{A,C}(\log L)`$ to the mass.

Primes at most $`\sqrt L`$ therefore contribute $`o(L)`$. Cover the remaining primes by dyadic intervals with $`\sqrt L/2\le P\le C L^A`$. Take $`t>2A`$ and $`\eta=1/(2A)`$ in the theorem. In each such interval fewer than $`P^\eta`$ primes can have all the stated digits at least $`p^{1-\delta}`$, since otherwise $`D(n)\ge P^t>C L^A`$ for large $`n`$. Even after summing over the $`O_{A,C}(\log L)`$ intervals these primes contribute $`O_{A,C}(\sqrt L\,(\log L)^2)=o(L)`$.

This conclusion holds simultaneously for any fixed finite list of starting positions by taking a union of the exceptional prime sets. It gives no uniformity in positions growing with $`n`$. Showing that the compulsory small digits cannot occur at sufficiently many scales remains a separate problem.
