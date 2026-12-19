# A bound for products of signs of rational sines

This lemma is used in the [large-prime case of Borwein–Choi](large-primes.md). The argument is independent of the polynomial problem.

For a nonzero element $`x`$ of odd order in $`\mathbb Q/\mathbb Z`$, put

```math
 \sigma(x)=\mathop{\mathrm{sgn}}\sin(2\pi x).
```

**Lemma.** Let $`x_1,\ldots,x_r`$ have odd orders greater than one, with $`r\ge1`$. Suppose no two agree up to sign. Let $`D`$ be the least common multiple of their orders. If

```math
 \prod_{i=1}^r \sigma(kx_i)
```

is constant for $`k`$ coprime to $`D`$, then at least one of the following holds.

1. Some prime divisor of $`D`$ is at most $`2^{16}r^2`$.
2. We have $`D\le (1024r)^{256r}`$.

For instance, if $`D`$ is prime, this gives a lower bound of order $`\log D/\log\log D`$ on the length of any such relation. An overall minus sign is allowed in the constant. The hypothesis about agreeing up to sign is essential.

## Idea

Find a common translation $`t`$ moving every phase a little. Choose the phase moving the most. We want its sine to change sign between $`k`$ and $`k+t`$ while every other sine keeps its sign. A second phase can interfere in two ways. If there is no short relation, the pair rarely approaches the two zeros at the same time. If there is a short relation, two crossings must occur at exactly the same fraction of the step. We use the numerator of the first crossing to restrict these coincidences. Both endpoints of the step must be units.

## Choosing the translation

Assume both bounds fail. Write $`p`$ for the least prime divisor of $`D`$ and put

```math
 z=\log_2 D,\qquad b=1+\lfloor z\rfloor,\qquad L=2^{22}r^2 b^2.
```

We will use $`D^{1/(2r)}>L^8`$. In fact $`z/(16r)>22+2\log_2 r+2\log_2(1+z)`$. To check this, at $`z_0=256r(10+\log_2 r)`$ the left side is $`160+16\log_2r`$ and $`1+z_0\le 4096r^2`$. Above that point the left side grows faster by differentiation.

Let $`T`$ be the least common multiple of the orders at most $`D^{1/(2r)}`$ on the list, taking $`T=1`$ for an empty list. Then $`T\le D^{1/2}`$. The $`D/T`$ distinct points $`(k x_i)_i`$ for multiples of $`T`$ modulo $`D`$ outnumber the $`L^r`$ equal half-open cubes of side $`1/L`$. Take a nonzero difference of two indices in the same cube. The maximum absolute displacement, using representatives nearest to zero, is positive and less than $`1/L`$. If it is below $`1/(2L)`$, take the first positive integer multiple of the difference that brings the maximum up to $`1/(2L)`$. This takes place before any coordinate wraps.

Call the resulting index $`t`$ and the signed displacements $`\delta_i`$, so $`t x_i=\delta_i\bmod1`$. Relabel and, if necessary, reverse $`t`$ to have

```math
 1/(2L)\le \delta=\delta_1=\max_i|\delta_i|\le 1/L.
```

The order $`d`$ of $`x_1`$ exceeds $`D^{1/(2r)}`$ because all smaller orders on the list are killed by $`t`$. In particular $`d>L^8`$.

## Units and crossings

Choose $`k`$ uniformly modulo $`D`$, conditional on both $`k`$ and $`k+t`$ being units. For $`m\mid D`$, the density of allowable classes modulo $`m`$ is

```math
 \rho(m)=\prod_{q\mid m,\ q\ {\rm prime}}(1-c_q/q),\qquad
 c_q=|\{0,-t\}\bmod q|\in\{1,2\}.
```

The Chinese remainder theorem makes the reduction of $`k`$ uniform on those classes. Also $`\rho(D)\ge b^{-2}`$. Indeed the $`j`$th distinct odd prime factor is at least $`j+2`$, and the product of $`j/(j+2)`$ for $`1\le j\le w`$ is $`2/((w+1)(w+2))`$, where $`w\le \lfloor z\rfloor`$ counts the distinct primes.

Write $`\|u\|`$ for distance to the nearest integer. A sign change for index $`i`$ requires $`\|2kx_i\|\le 2/L`$, since the step in this doubled phase crosses an integer. No endpoint is a zero. For the first phase a change is exactly the condition

```math
 0\lt a\lt X,\qquad a=[-2k d x_1]_d,\qquad X=2\delta d.
```

Here $`[\,\cdot\,]_d`$ is a least nonnegative residue, and $`d x_1`$ in this formula is computed using any rational lift of $`x_1`$. Thus $`X`$ is an integer, $`d/L\le X\le 2d/L`$, and $`k\bmod d\mapsto a`$ is a permutation by multiplication by a unit. In particular $`a`$ is uniform modulo $`d`$ subject to at most two excluded residues at each prime factor.

## Pairs with a short relation

Set $`B=L/8`$. For each $`i>1`$ having a relation

```math
 u x_i=v x_1\quad\text{in }\mathbb Q/\mathbb Z,\qquad
 1\le u\le B,\quad 1\le |v|\le B,
```

choose one. Multiplication by $`t`$ gives $`u\delta_i=v\delta`$ as a real equality because the difference is an integer of absolute value at most $`2B/L`$.

Suppose the first and the $`i`$th sines both change sign. Let $`c_i`$ be the real displacement from $`2kx_i`$ to the crossed integer, using any real lift. Then $`|c_i|\le 2/L`$ and $`c_1=a/d`$. Now $`u c_i-v c_1`$ is an integer of absolute value at most $`4B/L`$, so

```math
 u c_i=v a/d.
```

Cancel the common factor of $`u,v`$ in these two **real** equalities and write the reduced pair as $`U,V`$. We have $`U>|V|`$. Indeed the displacement bound gives $`U\ge|V|`$, and equality would give $`c_i=\pm c_1`$, hence $`2k x_i=\pm2k x_1`$ modulo one. This is impossible since $`2k`$ is invertible modulo $`D`$. Discard indices with equality. For every remaining short relation select one prime $`q_i\mid U`$. Denote the set of selected primes by $`\mathcal Q`$, with $`|\mathcal Q|\le r-1`$.

Restrict the first crossing to $`a`$ not divisible by any member of $`\mathcal Q`$. For a fixed such $`a`$ the probability of also crossing for this $`i`$ is at most $`1/(p-2)`$. To see this, the fraction $`V a/(Ud)`$ in lowest terms has $`q_i`$-exponent in its denominator strictly larger than the exponent in $`d`$. If a crossing is possible, $`c_i`$ has denominator exactly the order $`d_i`$ of $`x_i`$, since $`2k`$ is invertible. Thus $`q_i\mid D`$ and $`d_i`$ contains a higher power of $`q_i`$ than $`d`$ does. The congruence for $`2k x_i`$ fixes $`k`$ modulo $`d_i`$. After fixing $`k\bmod d`$, there are at least $`q_i-2`$ equally likely lifts in the new prime-power coordinate. If $`q_i\mid d`$, every lift to the next power is allowed. Otherwise at most two residues are excluded modulo $`q_i`$. This proves the probability bound. In total, conditional on any such $`a`$, the other crossings from short relations have probability at most $`(r-1)/(p-2)<1/2`$.

## Counting the permitted first crossings

We claim that the probability of $`0<a<X`$ with $`a`$ avoiding the selected primes is at least $`1/(128rL)`$.

If $`d>2^{16r}`$, remove primes dividing $`d`$ from $`\mathcal Q`$ since $`a`$ is already a unit. Inclusion-exclusion in $`[0,X)`$ gives the count

```math
 X\rho(d)\prod_{q\in\mathcal Q,\ q\nmid d}(1-1/q)
 \quad\text{with error at most}\quad 2^r 3^{\omega(d)}.
```

Here $`\omega(d)`$ counts distinct primes. Each term prescribes at most one residue at each of its primes and has error at most one. There are at most three choices per prime of $`d`$ including omission. Zero is excluded. The displayed product over selected primes is at least $`1/r`$ by ordering them. After division by $`\rho(d)`$ the error is at most $`2^r6^{\omega(d)}\le d^{5/16}`$, since $`p>2^{16}`$. This is below $`X/(2r)`$ as $`d>L^8`$ and $`X\ge d/L`$. Dividing by $`d\rho(d)`$ gives the claim.

If $`d\le 2^{16r}`$, use prime values of $`a<X`$. There are at least $`X/(4\log_2 X)\ge X/(64r)`$ primes below $`X`$. Indeed, take $`n=\lfloor (X-1)/2\rfloor`$. For $`X\ge16`$ we have

```math
 2^n \le \binom{2n}{n}\le (2n)^{\pi(2n)}.
```

The right bound holds since each prime contributes at most one factor per power up to $`2n`$ by the factorial valuation formula. At most $`r`$ primes are on the excluded list. The excluded residue classes at primes of $`d`$ cost at most $`32r(X/p+1)`$ integers since $`\omega(d)\le16r`$. This leaves at least $`X/(128r)`$ choices as $`X>L^7`$ and $`p>2^{16}r^2`$. The total number of admissible residues is at most $`d`$, proving the claim in this case too.

## All remaining pairs

Discard every index with zero displacement, since it cannot give a sign change. Each remaining order exceeds $`D^{1/(2r)}>L^8`$ by the choice of $`T`$. For each remaining $`i>1`$ with no short relation use

```math
 \Phi(u)=\left|\frac1B\sum_{j=0}^{B-1} e^{2\pi\mathrm i j u}\right|^2.
```

For $`\|u\|\le 2/L`$ the geometric sum gives $`\Phi(u)\ge 4/\pi^2>1/3`$, with value one at an integer. For unconditioned uniform $`k\bmod D`$,

```math
 \mathbb E\,\Phi(2kx_1)\Phi(2kx_i)=1/B^2.
```

Indeed the frequencies in each factor have absolute value less than $`B`$. A surviving nonconstant term would give a short relation, or a nonzero multiple of one phase vanishing with multiplier below $`B`$. The remaining orders exceed this bound.

Consequently the probability of both changes, after conditioning on the two units, is at most $`9 b^2/B^2`$. Summed over all these indices it is at most $`576r b^2/L^2<1/(256rL)`$. But the first crossing without any of the short-relation crossings has probability at least $`1/(256rL)`$. There is a pair of units $`k,k+t`$ with exactly one sign change. This contradicts constancy and proves the lemma.
