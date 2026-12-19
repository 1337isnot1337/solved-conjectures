# A comparison of shifted multiplicative values with Poisson variables

[Application to the mean minimum](PROOF.md) · [Sources and review](REVIEW.md)

Fix $`k\ge1`$, distinct integers $`h_1,\ldots,h_k`$, and $`0\lt\delta\le1`$.
Let $`f_i`$ be multiplicative with $`f_i(1)=1`$ and, for all prime powers,

```math
 f_i(p)=b_i>1,\qquad 1\le f_i(p^\nu)\le B(\nu+1)^B\qquad(\nu\ge1).
```

Here $`B\ge1`$ and $`b_1,\ldots,b_k`$ are fixed. Let
$`F:[1,\infty)^k\to[0,\infty)`$ be nondecreasing in each argument and satisfy
$`F(2v)\le D F(v)`$ for a fixed $`D\ge1`$ and all $v$ in its domain. We
double all coordinates at once. Denote $`(b_1^{m_1},\ldots,b_k^{m_k})`$
by $`b^m`$ and put $`L=\log\log x`$. Take $`Z=(Z_1,\ldots,Z_k)`$ consisting
of independent Poisson variables of common mean $L$.

**Comparison theorem.** As $`x\to\infty`$, uniformly for $`x^\delta\le y\le x`$,

```math
 \frac1y\sum_{x\lt n\le x+y}F\bigl(f_1(n+h_1),\ldots,f_k(n+h_k)\bigr)
 \asymp \mathbb E F(b^Z).
\tag{1}
```

The constants may depend on the shifts, $k$, $`\delta`$, $B$, the $`b_i`$ and $D$.
They are uniform in the particular choice of $F$. This permits $F$ to vary
with $x$.

One direction will use assignments of distinct primes to shifts. In the
other direction the prescribed prime powers might have product too large
for the sieve. We reduce the prime cutoff until their product fits. The
failure of the preceding cutoff gives the saving needed to pay for the
discarded factors.

We give the arithmetic details to make both directions explicit. The
large-prime decomposition is related to the methods of [Nair and
Tenenbaum](https://tenenb.perso.math.cnrs.fr/PPP/ShortSums.pdf),
[Henriot](https://arxiv.org/abs/1102.1643) and
[Tenenbaum](https://tenenb.perso.math.cnrs.fr/PPP/omegas-conjoints.pdf).
The grouped sieve and prime sampling below adapt the [barrier-height
argument, sections 2–3](https://github.com/1337isnot1337/solved-conjectures/blob/820977555286dfe3bbf3e6adda5c62650bd8e9d3/research/erdos-barrier-extremes/divisors.md).
We use the classical Mertens estimates
$`\sum_{p\le z}1/p=\log\log z+O(1)`$ and
$`\sum_{p\le z}(\log p)/p\ll\log z`$.

## 1. Growth and a sieve estimate

With $`\ell=\log D/\log 2`$, iteration gives

```math
 F(tv)\le D t^\ell F(v) \qquad(t\ge1).
\tag{2}
```

If $`F(\mathbf1)=0`$ then $F$ vanishes identically. Otherwise normalize
$`F(\mathbf1)=1`$. We have $`F(b^m)\le D\exp(C\sum_i m_i)`$ for nonnegative
integer vectors $m$ and fixed $C$. Both sides of (1) are finite and the
expectation is at least one. Also, for every fixed $`\varepsilon>0`$,
the summand is $`O_\varepsilon(x^\varepsilon)`$. Indeed for every
$`\epsilon>0`$ the bound $`B(\nu+1)^B\le p^{\epsilon\nu}`$ holds for all
large primes, and at each remaining prime the ratio is bounded over
$`\nu\ge1`$. Multiply the estimates and apply (2), taking $`\epsilon`$
sufficiently small.

**Sieve estimate.** For $U$ sufficiently large depending on $k$ and
$`\delta`$, let $`2\le z\le x^{1/U}`$. In $`x\lt n\le x+y`$ prescribe one
residue modulo $`d\le x^{\delta/4}`$. At any subset of primes
$`2k\lt p\le z`$ coprime to $d$, forbid $`1\le\rho_p\le k`$ classes
modulo $p$. Then the count is comparable, uniformly, to

```math
 \frac y d\prod_p(1-\rho_p/p).
\tag{3}
```

To see this, group the sieving primes by
$`z^{2^{-j-1}}\lt p\le z^{2^{-j}}`$, $`j\ge0`$. Empty groups may be
ignored. Each group has $`\sum \rho_p/p\le K`$ for a constant
depending only on $k$. For a positive integer $R$ put $`r_j=2(R+j)`$.
Count one event per prime, namely that $n$ occupies one of its forbidden
classes. If $`e_j`$ events occur in group $j$, write

```math
 V_j=\sum_{m=0}^{r_j}(-1)^m\binom{e_j}{m},
 \qquad B_j=\binom{e_j}{r_j+1}.
```

By Bonferroni, $`V_j`$ majorizes the indicator of no event in group $j$,
with excess at most $`B_j`$. Thus $`\prod V_j`$ majorizes full avoidance
and subtracting $`\sum_j B_j\prod_{i\ne j}V_i`$ gives a minorant, by
telescoping the difference of products.

For independent uniform residues at the primes, each group has avoidance
probability at least $`e^{-2K}`$ and
$`\mathbb E B_j\le K^{r_j+1}/(r_j+1)!`$. Put
$`s_R=e^{2K}\sum_j K^{r_j+1}/(r_j+1)!`$. Independence shows that the upper
expectation is at most $`\exp(s_R)`$ times the full avoidance probability,
and the subtracted expectation at most $`s_R\exp(s_R)`$ times that
probability. Fix $R$ large enough that this last multiplier is less than
$`1/2`$.

In either polynomial, a selected set of primes occurs at most once after
expanding in the forbidden-event indicators. For the subtracted terms,
the selected counts determine the unique group exceeding its cutoff.
The product of selected primes is at most

```math
 Q=z^{\sum_{j\ge0}(r_j+1)2^{-j}}=z^{4R+6}.
```

For each such product $m$, there are at most $`k^{\omega(m)}\le m`$
residue classes modulo $dm$, with $`\omega`$ counting distinct prime
factors. For this term the Chinese remainder theorem gives the independent
probability multiplied by $`y/d`$, with a rounding error of $`O(m)`$.
The total rounding error is $`O(Q^2)`$. Choose $U$ so that
$`Q\le x^{\delta/8}`$. This error is negligible compared to (3), which
is $`\gg x^{3\delta/4}(\log x)^{-k}`$ by Mertens' estimate and
$`\sum_p p^{-2}\lt\infty`$. This proves (3).

## 2. Lower comparison

Put $`\eta=\delta/64`$. We may restrict the expectation in (1) to
$`\sum_i Z_i\le TL`$ for a sufficiently large fixed $T$, retaining at least
half of it. Indeed the discarded expectation is at most

```math
 D\exp\bigl(-TL+kL(e^{C+1}-1)\bigr)=o(1)
```

by the growth bound and the Poisson generating function.

Choose a large constant $P$ exceeding $2k$ and all
$`|h_i-h_j|`$, and let $`Y=x^{1/U}`$ with $U$ large and fixed.
These constants can be increased whenever necessary before $x$ grows.
For $`P\lt p\le Y`$ a prime can divide at most one of the shifts.
Write

```math
 \lambda=\sum_{P\lt p\le Y}\frac1p=L+O_{P,U}(1).
```

Fix $`m_1,\ldots,m_k\ge0`$ with $`M=\sum m_i\le TL`$. Assign disjoint
sets of $`m_i`$ primes from this pool to the respective shifts, with joint
product $`d\le x^\eta`$. Require each assigned prime to divide its shift
to exponent exactly one, and require all unassigned primes in the pool
to miss all shifts. For each $`p\mid d`$ there are $p-1$ allowed classes
modulo $`p^2`$. Applying (3) with modulus $`d^2`$ to each resulting
class, the count for this assignment is

```math
 \gg y\prod_{\substack{P\lt p\le Y\\p\nmid d}}(1-k/p)
          \prod_{p\mid d}\frac{1-1/p}{p}
 \gg y e^{-kL}/d .
\tag{4}
```

Here $`(1-1/p)/(1-k/p)\ge1`$ and the full avoidance product is comparable
to $`(\log Y)^{-k}`$.

To estimate the sum of $`1/d`$, draw $M$ primes independently with
probabilities $`1/(\lambda p)`$, allocating consecutive groups of draws
of sizes $`m_i`$. The probability of any collision is at most
$`\binom M2\lambda^{-2}\sum_{p>P}p^{-2}\ll_T 1/P`$. The expected log
of the product is $`\ll_T \log Y`$, so the probability of exceeding
$`x^\eta`$ is $`O_T(1/(U\eta))`$. Choose $P,U$ so that at least half the
draws satisfy both restrictions. Since every assignment has
$`\prod_i m_i!`$ orderings, the reciprocal sum is at least

```math
 \frac{\lambda^M}{2\prod_i m_i!}\gg \frac{L^M}{\prod_i m_i!}.
```

The comparison holds uniformly for $`M\le TL`$ since $`\lambda=L+O(1)`$.
The events in (4) over all assignments and all count vectors are disjoint.
Each contributes an integrand at least $`F(b^m)`$ since every remaining
prime power has value at least one. Sum (4) to obtain the lower inequality
in (1).

## 3. Organizing the upper estimate

Write $`n_i=n+h_i`$ and $`e_p=\max_i v_p(n_i)`$. For $`p>P`$ at most
one $`n_i`$ is divisible by $p$. We will choose $P$ large enough in
terms of the fixed data. Define the cutoffs

```math
 V_j=2^j U,\qquad Y_j=x^{1/V_j},
 \qquad 0\le j\le J=\max\{j\ge0:Y_j\ge P\}.
```

Take $x$ sufficiently large. The last cutoff satisfies $`P\le Y_J\lt P^2`$.
The constant $U$ is large enough for (3) and $`2/U\le\eta`$.

First discard the integers for which
$`\prod_{p\le P^2}p^{e_p}>x^\eta`$. These make a contribution $`o(y)`$.
Indeed if $s$ is the fixed number of primes up to $`P^2`$, at least one
of these primes has a power exceeding $`x^{\eta/s}`$ dividing some
$`n_i`$. Requiring divisibility by the least such power costs
$`O(y x^{-\eta/s}+1)`$ possibilities per prime and shift. Apply the
growth bound from section 1 with an exponent smaller than $`\eta/s`$.

For each remaining $n$, let $j$ be the first index with

```math
 S_j=\prod_{P\lt p\le Y_j}p^{e_p}\le x^{2\eta}.
\tag{5}
```

Such an index exists by the preceding discard. Write $`Y=Y_j`$,
$`V=V_j`$, $`S=S_j`$ and $`d_0=\prod_{p\le P}p^{e_p}\le x^\eta`$.
Record the exponents for $`p\le P`$. For $`P\lt p\le Y`$ record all
primes that occur, their unique shift and their exponent.
Let $`m_i`$ count those with exponent one on shift $i$.

Since $`n_i\le3x`$, primes above $Y$ contribute at most $`2V`$ factors
with multiplicity to each $`n_i`$. Also $`B(\nu+1)^B\le e^{C_0\nu}`$
for a constant depending only on $B$. Define $`w(e)=[B(e+1)^B]^\ell`$.
By monotonicity and (2), the summand at $n$ is at most

```math
 D e^{C_1 V} F(b^m)
 \prod_{p\le P}w(e_p)
 \prod_{\substack{P\lt p\le Y\\e_p\ge2}} w(e_p),
\tag{6}
```

where we can take $`C_1=2C_0\ell`$. This follows by bounding all
coordinates by their respective $`b_i^{m_i}`$ times a single common
multiplier. In particular $C_1$ is independent of $P$ and $U$.

### Counting a record

Each positive exponent for $`p\le P`$ requires $n$ to lie in at most
$k$ classes modulo $`p^{e_p}`$, since at least one shift attains it.
On $`P\lt p\le Y`$, require the indicated divisibilities for the primes
of $S$, dropping the restriction that their exponents be exact. All
other primes in that interval must avoid the $k$ shifts.

We may additionally require $`d\mid\prod_i n_i`$ where all prime factors
of $d$ lie in $`(Y,Y^2]`$ and $`d\le x^\eta Y^2`$. This includes $d=1$.
Every prime power in $d$ goes into a unique shift, so this requirement
allows at most $`k^{\omega(d)}`$ classes modulo $d$. The moduli $d_0$, $S$ and $d$ are pairwise coprime, and

```math
 d_0 S d\le x^{4\eta} Y^2\le x^{5\eta}\le x^{\delta/4}.
```

Thus (3) and the Chinese remainder theorem bound the count by

```math
 \ll_{P} \frac{y}{d_0}\frac{k^{\omega(d)}}{d}
 (\log Y)^{-k}
 \prod_{p\mid S}\frac{p^{-e_p}}{1-k/p}.
\tag{7}
```

Here and below all constants may also depend on the fixed data. The
denominators in the product restore the avoidance factors missing from
the full product on $`(P,Y]`$.

### Saving from the preceding cutoff

Choose $H$ with $`\eta H>C_1+1`$, then take $P$ large enough that
$`\rho=H/\log Y\le1/4`$ at every cutoff. We claim that for $`j>0`$ we
may use (7) with $d=1$ multiplied by

```math
 C_H e^{-\eta H V} S^\rho
\tag{8}
```

as an upper bound for the count at this first successful index. For
$`S>x^\eta`$ this follows from $`x^{\eta\rho}=e^{\eta HV}`$.
For $`S\le x^\eta`$, minimality in (5) gives
$`S_{j-1}>x^{2\eta}`$. Since $`Y_{j-1}=Y^2`$, the product of the prime
powers from $`(Y,Y^2]`$ exceeds $`x^\eta`$. Take its prime factors one
at a time, with repetitions, stopping as soon as the product $d$ exceeds
$`x^\eta`$. Then $`d\le x^\eta Y^2`$. Summing (7) over all possible
such divisors costs at most

```math
 \sum_{\substack{d>x^\eta\\p\mid d\Rightarrow Y\lt p\le Y^2}}
 \frac{k^{\omega(d)}}{d}
 \le
 e^{-\eta HV}
 \prod_{Y\lt p\le Y^2}
 \left(1+k\sum_{a\ge1}p^{-a(1-\rho)}\right)
 \ \ll_H\ e^{-\eta HV}.
```

Indeed $`p^\rho\le e^{2H}`$ and $`\sum_{Y\lt p\le Y^2}1/p=O(1)`$.
This proves (8) since $`S^\rho\ge1`$. For $`j=0`$ we use (7) with
$d=1$ multiplied just by $`S^\rho`$.

## 4. Summing the records

Multiply (6) by the counting bound. We can now drop the caps on
$d_0$ and $S$ in the positive sums on the right. The primes up to $P$
cost at most a constant, since

```math
 \prod_{p\le P}\sum_{e\ge0}\frac{w(e)}{p^e}\lt\infty .
```

For the exponents at least two in $S$, the factor $`S^\rho`$ is already
included in their cost. Allowing $k$ choices of shift and dropping disjointness
with the exponent-one primes gives the bound

```math
 \prod_{P\lt p\le Y}
 \left(1+\frac{k}{1-k/p}\sum_{e\ge2}
 \frac{w(e)}{p^{e(1-\rho)}}\right)\ll 1 .
```

The inner sum is $`O(p^{-3/2})`$ because $`\rho\le1/4`$ and $w$ grows
polynomially.

A prime of exponent one in shift $i$ has weight $`p^\rho/(p-k)`$.
Set $`\mu=\sum_{P\lt p\le Y}p^\rho/(p-k)`$. Summing those primes for
a given vector $m$, and again allowing repetition after ordering the
choices, gives an upper bound $`\prod_i\mu^{m_i}/m_i!`$. We have

```math
 \mu=\log\log Y+O_{H,P,k}(1).
```

Indeed replacing $`1/(p-k)`$ by $`1/p`$ costs a bounded amount, and
$`0\le p^\rho-1\le e^H\rho\log p`$ on this range. Use the two Mertens
estimates. Now the remaining sum, including the avoidance factor, is at most

```math
 (\log Y)^{-k}
 \sum_{m_1,\ldots,m_k\ge0} F(b^m)\prod_i\frac{\mu^{m_i}}{m_i!}
 =(\log Y)^{-k} e^{k\mu}\mathbb E F(b^{Z'})
 \ll \mathbb E F(b^Z)
\tag{9}
```

where $`Z'_i`$ are independent Poisson variables of mean $`\mu`$.
For the last inequality use $`\mu\le L+C_2`$ with fixed $`C_2\ge0`$.
Adding independent Poisson variables increases each coordinate to that
larger mean. A vector of mean $`L+C_2`$ has the law of $Z$ plus independent
Poisson increments $R_i$ of mean $`C_2`$. By (2) their conditional
cost given $Z$ is at most $`D\mathbb E\exp(C\sum_i R_i)`$, which is
bounded independently of $Z$.

For $`j=0`$ the factor $`D e^{C_1U}`$ in (6) is constant. For $`j>0`$
it is the product of (6) and (8) that matters. After summing all records
as in (9), the cost over those indices is bounded by a constant times

```math
 y\mathbb E F(b^Z)
 \sum_{j\ge1}\exp\bigl(-(\eta H-C_1)2^j U\bigr)
 \ll y\mathbb E F(b^Z).
```

Together with the initial discard this proves the upper inequality in
(1), completing the comparison.
