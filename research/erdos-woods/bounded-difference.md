# Counting matching blocks by their separation

**Partial theorem for the Erdős–Woods conjecture, 1 December 2026.** Fix an integer $`k\ge 2`$. Let $`P_k(D)`$ count all positive integer pairs $`x<y`$ with $`y-x\le D`$ and $`\mathrm{rad}(x+i)=\mathrm{rad}(y+i)`$ for every $`0\le i<k`$. As $`D\to\infty`$,

```math
P_k(D)\ll_k D^{1/k}
\exp\left(O_k\left((\log D/\log\log D)^{2/3}\right)\right).
```

There is no height restriction on either starting integer. In particular the number of differences up to $`D`$ that support even one length-three match is at most $`D^{1/3+o(1)}`$. The possibility of a single such difference at arbitrary height remains open. [Erdős problem 850](https://www.erdosproblems.com/850) · [Earlier height-counting theorem](../../docs/erdos-woods-research.md)

## A position with small radical

Set $`d=y-x`$ and $`r_i=\mathrm{rad}(y+i)`$. Every prime of $`r_i`$ divides $`d`$. A prime $`p`$ occurs in at most $`1+\lfloor (k-1)/p\rfloor`$ positions, so

```math
\prod_{i=0}^{k-1} r_i\le C_k d,\qquad
C_k=\prod_{p\le k-1}p^{\lfloor (k-1)/p\rfloor}.
```

Fix one position $`i`$ where $`r=r_i\le B=(C_kD)^{1/k}`$. Write $`x+i=ga`$ and $`y+i=gb`$, where $`g`$ is their gcd and $`a<b`$ are coprime. Both terms have radical $`r`$, so $`\mathrm{rad}(g)=r`$ and all primes of $`ab`$ divide $`r`$. Also $`g\le D`$ and $`b-a=d/g\le D`$. For each fixed position the triple $`(r,g,a/b)`$ determines both starting integers.

## Large reduced denominators

Take $`T=\max(16,4D^2)`$. For fixed $`r`$, the number of possible reduced fractions $`a/b`$ with $`b>T`$ is $`O(8^{\omega(r)}\log(2D))`$. Here $`\omega`$ counts distinct prime factors.

First, there are only $`O(\log(2D))`$ nonempty ranges of the form $`H<b\le H^2`$, where $`H=T,T^2,T^4,\ldots`$. Indeed $`a+(b-a)=b`$ is a coprime positive triple. Every prime of $`ab`$ divides $`g`$ and every prime of $`b-a`$ divides $`d`$. Its radical therefore divides $`d`$. The unconditional Stewart–Yu bound on coprime triples gives $`\log b\ll D^{1/3}(\log(2D))^3`$. The much weaker bound $`\log\log(3b)\ll\log(2D)`$ already suffices. [Stewart and Yu, *On the abc conjecture, II*](https://doi.org/10.1215/S0012-7094-01-10815-6) · [Statement as Theorem 7 of Lebowitz-Lockard](https://arxiv.org/abs/2507.09899)

In one such range, group the fractions by their signed prime exponents modulo eight at every prime dividing $`r`$. Two distinct fractions in one group have quotient $`(s/t)^8>1`$ after ordering them, with $`s,t`$ coprime positive integers. Each reduced denominator is at most $`H^2`$, so the reduced denominator $`t^8`$ of their quotient is at most $`H^4`$. Thus the quotient exceeds one by at least $`1/t\ge H^{-1/2}`$. On the other hand both fractions lie in $`[1-D/H,1)`$, so their quotient exceeds one by at most $`D/(H-D)<H^{-1/2}`$. The last inequality holds for $`H\ge4D^2`$ and $`H\ge16`$. This proves there is at most one fraction per group and range.

## Summing the two ranges

Write $`N(U,r)`$ for the number of integers $`n\le U`$ with radical exactly $`r`$. When $`b\le T`$, both $`ga`$ and $`gb`$ are at most $`U=DT`$. There are at most $`N(U,r)^2`$ ordered choices. When $`b>T`$, there are at most $`N(D,r)`$ possible scales and the preceding bound counts all ratios.

For completeness, take $`0<\eta<1/2`$. For squarefree $`r`$,

```math
N(U,r)\le U^\eta\prod_{p\mid r}(p^\eta-1)^{-1}.
```

Consequently the sum over $`r\le B`$ of $`N(U,r)^2`$ is at most

```math
B U^{2\eta}\prod_p\left(1+\frac{1}{p(p^\eta-1)^2}\right).
```

This follows by inserting the factor $`B/r\ge1`$ before expanding the product. The corresponding bound for the large-denominator sum, apart from $`O(\log(2D))`$, is

```math
B D^\eta\prod_p\left(1+\frac{8}{p(p^\eta-1)}\right).
```

To bound either logarithm, write $`Z=1/\eta`$. Primes up to $`Z`$ contribute $`O(Z)`$ by the Chebyshev upper bound and $`p^\eta-1\ge\eta\log p`$. For $`p>Z`$, partial summation with the same prime-counting bound gives, for $`j=1,2`$,

```math
\sum_{p>Z}\frac{1}{p(\log p)^j}\ll_j (\log Z)^{-j}.
```

The first product thus has logarithm $`O(Z+Z^2/(\log Z)^2)`$ and the second has logarithm $`O(Z+Z/\log Z)`$. Take $`\eta=(\log D\,(\log\log D)^2)^{-1/3}`$ for sufficiently large $`D`$. Since $`U\ll D^3`$, the two bounds and the $`k`$ choices of position give the asserted estimate.

## Remaining obstruction

The proof counts possible differences but allows an exceptional one. At an interior position, put $`h=b-a`$. Both neighboring terms $`ga\pm1`$ and their aligned partners $`gb\pm1`$ must have prime factors dividing $`h`$, since their common primes divide $`b(ga\pm1)-a(gb\pm1)=\pm h`$. The next question is what the two signed conditions force together when $`h`$, the scale, and the reduced ratio can all vary.
