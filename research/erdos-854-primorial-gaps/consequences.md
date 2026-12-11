# Growth and exceptional indices

Here we use the [first three transfer estimates](transfer.md). The [Fourier argument](density.md) gives a stronger unconditional density-one conclusion with a different exceptional count. All $`O`$ and $`\gg`$ constants are absolute except where a fixed exponent is specified. Write

```math
R(t)=\frac{(\log\log t)^2}{(\log t)^2\log\log\log t}
```

for sufficiently large $`t`$. We use the bound $`M_k\ll k^2/(\log\log k)^2`$ from [OpenAI, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf). It concerns arbitrary products with at most $`k`$ distinct prime factors and thus applies to $`P_k`$. Also $`M_k\ge p_{k+1}-1`$, by taking the gap from 1. In particular $`\log M_k\asymp\log k`$.

## Equal growth exponents

For some absolute $`C`$ put $`h_j=\lceil Cj/((\log j)^2\log\log j)\rceil`$. Apply row three to $`N=M_j-1`$, using monotonicity to absorb excess primes. This gives

```math
|D_{j+h_j}|\gg M_j R(j).
```

Consequently both upper growth exponents agree, and so do both lower ones. For $`\mathcal L`$ either $`\limsup`$ or $`\liminf`$,

```math
\mathcal L_{k\to\infty}\frac{\log |D_k|}{\log k}
=
\mathcal L_{k\to\infty}\frac{\log M_k}{\log k}.
```

Indeed $`|D_k|\le M_k`$. For the reverse limsup inequality use the shifted indices above, since $`\log(j+h_j)\sim\log j`$ and $`\log R(j)=o(\log j)`$. For the reverse liminf inequality take $`j=\lfloor k/2\rfloor`$, for which $`j+h_j\le k`$ eventually, and use persistence of gaps. This argument does not need regular variation of the maximum.

## Comparison at the original index

For all but $`O(K/((\log K)^2\log\log K))`$ integers $`k\in[K,2K]`$,

```math
|D_k|\gg M_k R(k).
```

In fact the exceptional count is $`O(\sqrt{M_{2K}}/(\log K)^2)`$. Split the indices into nonempty blocks with $`A\le M_k<2A`$, for powers of two $`A`$. Each is an interval because $`M_k`$ is nondecreasing. From the first index in that block use $`N=A-1`$ in row three. After at most $`\lceil C\sqrt A/(\log A)^2\rceil`$ indices, persistence gives the asserted bound for the rest of the block. Throughout these blocks $`\log A\asymp\log K`$. Summing the costs is a geometric sum in $`\sqrt A`$, plus $`O(\log K)`$ from rounding. This proves the stated bound.

For every fixed $`0<a<1/2`$, row two and the same argument give

```math
|D_k|\gg_a M_k
\quad\text{with at most}\quad
O_a\left(\frac{M_{2K}^{1-a}}{\log K}\right)
\quad\text{exceptions in }[K,2K].
```

For $`0<a<1/\beta_2`$, row one even gives $`f_k\gg M_k`$ with this exceptional count. Of course an exceptional count exceeding the length of the interval gives no information.

For example, under $`M_k\ll k^{2-\eta}`$ for any fixed $`0<\eta<1`$, choose $`a<1/2`$ with $`(2-\eta)(1-a)<1`$. Then the comparison of cardinality and maximum holds outside a set of density zero, by summing over dyadic intervals. The power saving is a hypothesis. No estimate here excludes isolated rapid increases in $`M_k`$, and the unconditional bound above loses the factor $`R(k)`$.
