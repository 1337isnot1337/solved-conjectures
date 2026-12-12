# Dense stable sets with near-full divisor distribution and no smooth elements

**Research theorem for the [smooth block problem](marked-model.md).**
For any $`0<\theta<1`$ and $`0<c<1`$ there exist $`s>0`$ and a
deterministic set $`A\subset\mathbb N`$ of density $`c`$ such that

- $`P^+(n)> n^s`$ for every $`n\in A`$,
- $`A`$ is stable under every fixed positive integer dilation, meaning
  $`1_A(dn)=1_A(n)`$ off a set of natural density zero for each fixed $`d`$,
- for each $`B>0`$, uniformly for all integers $`1\le d\le X^\theta`$,

```math
 \#\{n\le X:n\in A,\ d\mid n\}
 =\frac{cX}{d}+O_{B,\theta,c,s}\left(\frac{X}{d(\log X)^B}\right).
 \tag{1}
```

The construction can be made for all sufficiently small fixed $`s`$.
In particular one can take $`c`$ arbitrarily close to one for
$`\theta`$ arbitrarily close to one. These are **divisor** estimates.
No estimates for arbitrary growing nonzero residue classes are asserted.

In the terminology of [Bharadwaj and Rodgers, Section 1 and Theorem 7](https://arxiv.org/abs/2402.11884),
this gives index one, congruence uniformity and level of distribution at
least $`\theta`$ with local factors $`1/d`$. Indeed boundedness of an
indicator gives congruence uniformity, and summing (1) costs at most
one logarithm. Their theorem gives the full Poisson–Dirichlet law at
level one. Below one, even the stronger pointwise estimates (1) and
stability need not force any element below a sufficiently small
smoothness threshold. This identifies a limitation of treating the other
sites of a block just as a set of integers on which divisor counts are
available. It does not assert that shifted smooth sets behave this way.

## A multiplicative weight at a fixed scale

Choose $`0<b<(1-\theta)/4`$ and
$`0<\xi<\min(1,1/c-1)`$. Apply the [partition lemma](partition-tilt.md)
with these parameters. For real $`Y>1`$ define a completely
multiplicative function by

```math
 G_Y(p)=g\left(\frac{\log p}{\log Y}\right)
 \quad(p\le Y).
```

Set the remaining prime values to 1. Only arguments up to $`Y`$ are
needed. Put $`D_Y=G_Y*\mu`$ with Dirichlet convolution and the Möbius
function. We first prove, for every $`B>0`$ and uniformly in
$`0\le r\le1`$,

```math
 \sum_{m\le Y^r}\frac{D_Y(m)}m=H(r)+O_B((\log Y)^{-B}).
 \tag{2}
```

All prime factors of terms other than 1 have size above $`Y^s`$.
The number of factors with multiplicities is at most $`1/s`$, and
$`|D_Y(p^j)|\le2`$ for positive $`j`$. The contribution of repetitions
is $`O_s(Y^{-s})`$ by summing $`p^{-2}`$ over the repeated prime
and using $`\sum_{Y^s\lt p\le Y}1/p=O_s(1)`$ for the others.
For the squarefree terms write the sum as one over ordered lists
divided by the factorial of the length, and allow repetitions at the
same cost. Each prime variable has weight
$`(g(\log p/\log Y)-1)/p`$.

By the classical prime number theorem with its zero-free region error
and partial summation, uniformly for $`s\le u\le1`$,

```math
 \sum_{Y^s\lt p\le Y^u}\frac1p=\int_s^u\frac{dx}x
 +O_{B,s}((\log Y)^{-B}).
```

Since $`g`$ has bounded variation, replace the measures one variable
at a time with this error. For fixed remaining coordinates the product
constraint is an interval, and all other measures have bounded total
variation. The result is exactly formula (4) of the partition lemma.
This proves (2). The same expansion with absolute values bounds
$`\sum_{m\le Y}|D_Y(m)|/m`$ by a constant.

Consequently for $`Y^{2b}\le Z\le Y`$,

```math
 \sum_{n\le Z} G_Y(n)=O_B(Z(\log Y)^{-B}).
 \tag{3}
```

Indeed by divisor expansion the sum divided by $`Z`$ is the integral
of $`W(t)=(t/Z)\lfloor Z/t\rfloor`$ against the discrete measure with
masses $`D_Y(m)/m`$ up to $`Z`$. The integral through $`Y^b`$ is
$`O_B((\log Y)^{-B}+Y^{-b})`$ by (2), $`H(b)=0`$, the absolute bound
and $`W(t)=1+O(t/Z)`$. Above $`Y^b`$ every cumulative mass is
$`O_B((\log Y)^{-B})`$ since $`H`$ vanishes there. The total variation
of $`W`$ is $`O(1+\log Y)`$ on the remaining interval, by integrating
its slope on continuity intervals and summing its jumps $`1/j`$ at
$`t=Z/j`$. Partial summation with one extra logarithm gives (3).
This step uses vanishing on an interval to handle the floor error.

## Moving the scale

For $`n\ge2`$ set $`G(n)=G_n(n)`$. We claim

```math
 \sum_{\substack{2\le n\le X\\d\mid n}}G(n)
 = O_B\left(\frac{X}{d(\log X)^B}\right)
 \qquad(d\le X^\theta).
 \tag{4}
```

Omit $`n\le X/(\log X)^{B+2}`$ by the trivial bound. For the rest,
put $`L=\log X`$ and split the interval into pieces
$`(Y',Y]`$ of endpoint ratio at most $`1+L^{-B-3}`$ by a geometric
mesh. There are $`O_B(L^{B+4})`$ pieces, and $`Y'/d\ge Y^{2b}`$
for large $`X`$. Write $`n=dm`$. Keep the factor $`G_n(d)`$
and replace $`G_n(m)`$ by $`G_Y(m)`$. Away from the jump at
$`s`$, the Lipschitz contribution is $`O_s(L^{-B-4})`$ per term
since there are only boundedly many relevant prime factors with
multiplicities. For the jump sum over primes $`(Y')^s\lt p\le Y^s`$
and multiples $`m`$ of $`p`$ in the piece. The total cost is at most

```math
 O_s\left(\frac{Y-Y'}d
 \sum_{(Y')^s\lt p\le Y^s}\frac1p + Y^s\right).
```

The sum is $`O_s(L^{-B-3}+Y^{-s})`$ even over integers. Summing
the errors is acceptable because $`s<1-\theta`$.

On this piece $`m\mapsto G_{dm}(d)`$ has bounded total variation,
uniformly in $`d`$. Only primes of $`d`$ exceeding $`(Y')^s`$ can
matter, counting at most $`O_s(1)`$ with multiplicities. Each argument
of $`g`$ is monotone and each factor bounded by one. Apply partial
summation with (3) to $`G_{dm}(d)G_Y(m)`$, using exponent $`2B+6`$
there. Summation over the pieces proves (4).

## Passing from weights to an indicator

Let $`w(n)=c(1-G(n))`$ for $`n\ge2`$, and $`w(1)=0`$. These values
are in $`[0,1]`$, and $`w(n)=0`$ for $`P^+(n)\le n^s`$. In fact
on the complementary set $`|G(n)|\le\xi`$. Equation (4) gives (1)
with $`w`$ in place of the indicator.

For a fixed positive integer $`a`$ we have

```math
 \frac1X\sum_{n\le X}|w(an)-w(n)|\longrightarrow0.
 \tag{5}
```

The prime factors of $`a`$ have weight 1 for large $`n`$. The
Lipschitz error for the remaining factors tends to zero. A factor
crossing the jump on $`[X,2X]`$ requires a prime divisor of $`n`$
between $`X^s`$ and $`(2aX)^s`$. Its upper frequency is $`O_{s,a}(1/\log X)`$
by the prime number theorem. Dyadic summation proves (5).

Independent rounding at each integer would lose stability. Instead put
$`y(n)=\max(2,\lfloor\log\log(n+3)\rfloor)`$ and remove all prime
factors at most $`y(n)`$ from $`n`$, with all their multiplicities.
Write $`R(n)`$ for the remaining integer, possibly 1. For fixed
$`a`$, $`R(an)=R(n)`$ except on a set of density zero. Indeed on a
dyadic interval the cutoffs at $`n`$ and $`an`$ span at most two
consecutive integers for large $`X`$. All primes of $`a`$ are
eventually removed. A disagreement requires divisibility by the
one possible newly removed prime, which tends to infinity.

For each $`r\in\mathbb N`$ take an independent uniform variable
$`U_r`$ on $`[0,1]`$. Declare $`n\in A`$ when
$`U_{R(n)}\lt w(n)`$. The expected count in (1) has the required
estimate. Also the expected proportion of stability exceptions tends
to zero by (5) and the property of $`R`$.

To pass to one realization, each label occurs among arguments
$`n\le N`$ at most

```math
 M(N)=(1+\lfloor\log_2 N\rfloor)^{y(N)}=N^{o(1)}
```

times, by counting possible exponents of the removed primes. In the
count in (1), changing one variable affects at most $`M(X)`$
summands. The sum of the squares of these bounds, using the actual
multiplicities for the individual variables, is at most
$`M(X)X/d`$. The bounded differences inequality gives failure
probability at most

```math
 2\exp\left(-\frac{2(X/d)^{1/3}}{M(X)}\right)
```

for deviation larger than $`(X/d)^{2/3}`$. This is summable over
integer $`X`$ and $`d\le X^\theta`$. For the stability count at a
fixed $`a`$ the corresponding sum of squared bounds is at most
$`4X M(aX)`$, since each comparison reads two labels. Thus deviations
above $`X^{2/3}`$ are summably unlikely here too. Apply Borel–Cantelli
and take the countable intersection over $`a`$. Equation (1) for real
$`X`$ follows by rounding up, which costs at most one term. This
completes the construction.

The argument concerns a selected set of actual integers. In the
[marked model](marked-model.md) the partitions themselves are
artificial. Neither argument decides whether consecutive integers
with small largest prime factors have positive density.
