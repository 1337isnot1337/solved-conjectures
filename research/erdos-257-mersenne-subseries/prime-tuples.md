# A fixed prime-tuple distribution hypothesis would refute Erdős 257

**Conditional result.** Assume the distribution hypothesis below for one sufficiently large fixed integer $`T`$. For every sufficiently large $`N`$ and every $`1\le b\le 2^N`$, there is an infinite set of positive integers $`A`$ such that

```math
\sum_{n\in A}\frac{1}{2^n-1}=\frac{b}{2^{2N}}.
```

The same $`A`$ works at every depth. In particular this would place $`2^{-N}`$ in the achievement set for every sufficiently large $`N`$. The [previous unconditional result](full-series-carries.md) stops at a depth polynomial in $`N`$. The prime assumption is open. This argument supplies **no unconditional counterexample** to [Erdős 257](https://www.erdosproblems.com/257).

The point of keeping $`T`$ fixed is that the binary tail involves an unbounded number of shifts. Only the first $`T`$ shifts will require prime values. A sieve with varying cutoffs and a bound for the smallest prime factors handle the rest.

## Exact hypothesis

Let $`P=4T`$, $`M=(4T)!`$, and let $`\mathcal P_X`$ be the integers $`t\in[X,4X/3]`$ for which

```math
1+(M/j)t\quad (1\le j\le T)
```

are all prime. For a prime $`p`$ the number $`\rho_p`$ of excluded residue classes of $`t`$ is zero for $`p\le P`$ and $`T`$ otherwise. Indeed $`M/j`$ is a multiple of every prime through $`P`$, and for $`p>P`$ the roots are distinct. Call a class modulo $`d`$ allowed if none of its reductions lie in those excluded classes.

Assume $`\mathcal P_X`$ is nonempty for all sufficiently large real $`X`$. Under uniform sampling from it, assume that for some fixed $`c>0`$, every $`d\le X^{1/10}`$ and every allowed class $`a`$ satisfy

```math
\Pr(t\equiv a\bmod d)
=\frac{1+O_T(X^{-c})}{d\prod_{p\mid d}(1-\rho_p/p)}.
\tag{H}
```

For large $`X`$ no excluded class can occur for these moduli because each prime value exceeds the modulus. This is a uniform prime-tuples assumption, considerably stronger than infinitude of the tuple. A level of distribution for single primes alone does not give (H). We state the needed estimate explicitly to avoid treating the usual fixed-coefficient asymptotic as uniform. For the background distinction see [Ford, Luca and Moree on the prime-tuples conjecture](https://www.ford126.web.illinois.edu/wwwpapers/phi_non_div_q.pdf).

## A low tail of the divisor function

Write $`\tau`$ for the number of positive divisors, and $`\Omega`$ for the number of prime factors with multiplicity. We first prove that for every sufficiently large $`X`$, some $`t\in\mathcal P_X`$ satisfies

```math
\sum_{j>T} 2^{-j}\tau(Mt+j)\le
\sum_{j>T}j\,2^{-j/2}+o_X(1).
\tag{1}
```

All constants controlling the choice of $`T`$ below are absolute. The threshold for $`X`$ may depend on $`T`$ and the constants in (H).

### Sifting after the prescribed primes

Set $`J=\lceil4\log_2 X\rceil`$. For $`T<j\le J`$ exclude the class $`Mt+j=0\bmod p`$ for each prime

```math
j^2\lt p\le X^{1/j^3}.
```

At a given $`p`$ the additional $`\nu_p`$ forbidden classes are distinct, different from the prime-form exclusions, and at most $`\sqrt p`$ in number. They occur only for $`p>P`$. Put $`w_p=\nu_p/(p-\rho_p)`$ and $`V=\prod_p(1-w_p)`$. For large $`T`$, $`w_p\le1/2`$.

The following two estimates will suffice. The survival probability is at least $`V/2`$. Conditional on survival, any class modulo $`d\le X^{1/20}`$ has probability at most

```math
\frac{4}{d}\prod_{p\mid d}\frac1{1-(\rho_p+\nu_p)/p}
\ \le\ \frac{4\cdot 2^{\omega(d)}}d ,
\tag{2}
```

where $`\omega`$ counts distinct prime factors. These estimates use the [earlier shell sieve](polynomial-reset-gaps.md) with a different cut-off and a different reference measure. We give the details because the total number of forbidden classes is unbounded.

Use the independent model in which residues at distinct primes are independent, uniform on the classes left by the prime forms. At prime powers take uniform lifts. For $`h\ge0`$ group the primes into

```math
X^{2^{-h-1}}\lt p\le X^{2^{-h}}.
```

A prime here has $`\nu_p\le 2^{(h+1)/3}`$. By [Mertens' estimate](https://doi.org/10.1007/s11139-024-00893-8) the sum of reciprocal primes in a shell is bounded absolutely, so $`s_h=\sum w_p\ll 2^{h/3}`$ there. Only shells with $`2^{h+1}>(T+1)^3`$ can be nonempty for the sieve. The sum of $`s_h`$ over the $`O(1+\log\log X)`$ shells reaching down to 2 is $`O((\log X)^{1/3})`$.

Let $`I_h`$ be the indicator of surviving a shell. Take the upper and lower Bonferroni truncations $`H_h,L_h`$ at even order $`K_h`$ and at $`K_h+1`$, respectively. Choose the least even $`K_h\ge A(2^{h/3}+h+1)`$ for a sufficiently large absolute $`A`$. In the independent model, with $`v_h=\mathbb E I_h\ge e^{-2s_h}`$,

```math
0\le\mathbb E(H_h-L_h)
\le s_h^{K_h+1}/(K_h+1)!\le 2^{-h-10}v_h.
```

This follows from $`m!\ge(m/e)^m`$ by first making $`K_h`$ a large multiple of $`s_h`$ and then of $`h+1`$. The same estimates hold after omitting any primes. Upper and lower bounds on the product indicator are

```math
\prod_h H_h,\qquad
\prod_h H_h-\sum_h(H_h-L_h)\prod_{i\ne h}H_i .
```

The lower bound follows by telescoping and $`0\le I_h\le H_h`$. The model expectations are within $`0.01V`$ of $`V`$ by independence and the summable relative errors.

For transfer to $`\mathcal P_X`$, each expansion term uses a modulus at most

```math
X^{\sum_{h:\,2^{h+1}>(T+1)^3}(K_h+1)2^{-h}}
\le X^{1/20}
```

for $`T`$ sufficiently large, because the exponent is $`O_A(T^{-2})`$. Expanding each prime event into its constituent residue classes gives one allowed class per term by the Chinese remainder theorem. The sum of the absolute model weights, with coefficient multiplicity, is at most
$`(1+\#\text{shells})\prod_p(1+w_p)\le\exp(O((\log X)^{1/3}))`$.
Since $`V\ge\exp(-2\sum_h s_h)`$, the accumulated relative-error contribution in (H) is $`o(V)`$. This proves the first estimate.

To impose a particular class modulo $`d\le X^{1/20}`$, discard impossible classes first. Omit primes dividing $`d`$ from the sieve and include the class in each term. The new modulus is at most $`X^{1/10}`$, and each model weight acquires the class probability in (H) without the error factor. The upper bound is at most twice this class probability times $`V/\prod_{p\mid d}(1-w_p)`$. Dividing by the lower survival bound proves (2).

### Controlling the remaining divisors

For $`T<j\le J`$ put $`g=\gcd(M,j)`$, $`b_j=(Mt+j)/g`$. If $`\Omega(b_j)\ge j/2`$, the product $`d`$ of the smallest $`r=\lfloor j/100\rfloor`$ prime factors with multiplicity satisfies

```math
d\le b_j^{r/\Omega(b_j)}\le(X^2)^{1/50}\le X^{1/20}.
```

The first inequality compares the mean of the smallest logarithms with their full mean. All prime factors of $`d`$ belong to

```math
\mathcal R_j=\{p:p\le j^2\}\cup\{p:X^{1/j^3}\lt p\le X\}.
```

Indeed the sieve forbids the intervening primes. Since $`M/g`$ and $`j/g`$ are coprime, $`d\mid b_j`$ is impossible or selects one class of $`t`$ modulo $`d`$. With $`z=3/2`$, (2) and a union bound give

```math
\Pr\bigl(\Omega(b_j)\ge j/2\mid\text{survival}\bigr)
\le4z^{-r}\prod_{p\in\mathcal R_j}\left(1+\frac{2z}{p-z}\right)
\ll z^{-r}j^{C_0}
```

for an absolute $`C_0`$. To obtain the product, weight a factor $`p^a`$, $`a\ge1`$, by $`2(z/p)^a`$, and enlarge the sum to all products. The sum of $`1/p`$ in the first range is $`O(1+\log\log j)`$. In the second it is $`O(1+\log j)`$ by Mertens, also if $`X^{1/j^3}<2`$ since then $`\log X<j^3\log 2`$.

The bound sums to less than one over $`j>T`$ for all sufficiently large fixed $`T`$. Some survivor therefore has $`\tau(Mt+j)\le\tau(g)2^{\Omega(b_j)}\le j2^{j/2}`$ at every required offset. Beyond $`J`$, summing $`2^{-j}(Mt+j)`$ gives $`o_X(1)`$ uniformly. This proves (1).

## Back to the Mersenne series

For $`n\in\mathbb N`$ let $`a_n`$ be the support bit, with $`a_1=0`$. Start with $`a_n=0`$ through $`N\ge T`$. For any continuation put

```math
S_i=\sum_{d\mid i,\ 1\lt d\lt i}a_d,\qquad
B_q=\sum_{j\ge1}2^{-j}S_{q+j-1},\qquad c_q=\lfloor B_q\rfloor.
```

For large $`k`$ take $`X=5k/(4M)`$ and $`q=Mt+1`$ with the survivor in (1). Thus $`k<q\le2k`$. At $`1\le j\le T`$, the number $`Mt+j`$ is $`j`$ times a prime exceeding $`j`$. The divisors of $`j`$ are inactive, leaving at most $`\tau(j)-1`$ eligible proper divisors. Consequently, uniformly in all continuations,

```math
B_q\le\sum_{j\ge1}2^{-j}(\tau(j)-1)+\sum_{j>T}j\,2^{-j/2}+o_X(1)<1.
```

The first sum equals $`\lambda=\sum_{d\ge2}(2^d-1)^{-1}\le 2/3`$ by summing multiples and using $`1-2^{-d}\ge3/4`$. The remaining terms fit the slack by fixing $`T`$ large first. The threshold for $`k`$ is independent of $`N`$. This is the critical uniformity.

Now choose $`N`$ so large that the preceding reset applies to every $`k>2N`$. We include the final carry argument to specify the quantifiers. Use ordinary binary bits from $`N+1`$ through $`2N`$ for $`(b-1)2^{-2N}`$. For every continuation $`S_i=0`$ through $`2N`$ and

```math
B_{2N+1}\le\sum_{h\ge2}\frac{2^{-(h-2)N}}{2^h-1}\le2/3.
```

At position $`k>2N`$, the bits already fixed determine $`S_i`$ for $`i<2k`$. Since $`c_q=0`$ at the reset, the recursion $`c_i=\lfloor(S_i+c_{i+1})/2\rfloor`$ determines $`c_k,c_{k+1}`$ for every continuation. Fix

```math
a_k=1+2c_k-S_k-c_{k+1}\in\{0,1\}.
```

This defines an infinite sequence. For that sequence the identity holds at every later position, since it held for every continuation at the time of choice. Expanding each reciprocal as a geometric series gives the weighted sum of $`a_i+S_i`$. Beyond $`2N`$ the carry terms telescope, with initial carry zero and $`c_i=O(i)`$, giving exactly $`2^{-2N}`$ in addition to the initial binary prefix. The total is $`b2^{-2N}`$. A positive number of this form below one has even reduced denominator, whereas all finite subsums have odd denominator. The support must be infinite.

## A conditional sharpness statement

If (H) holds for arbitrarily large $`T`$, the [lower bound for the maximum tail](carry-obstruction.md#boundary-for-the-maximum-possible-tail) is an equality for every fixed prefix. Indeed fix $`T\ge N`$ in the construction. At offsets through $`T`$ the maximum count is precisely

```math
2(\tau(j)-1)-\sum_{d\in E,\ d\mid j}1,
```

where $`E`$ is the set of excluded prefix indices, because the prime factor now exceeds $`N`$. The tail in (1) tends to zero as first $`X`$ and then $`T`$ tend to infinity. This proves the opposite inequality, even with the minimum taken in each interval $`(k,2k]`$ before passing to the limit.

## Provenance

Codex derived the conditional argument in Cinna Davis's research session. It uses [Hong's carry calculus](https://doi.org/10.5281/zenodo.23287959) and the repository's [full-weight induction](full-series-carries.md). The [finite checks](check_prime_tuples.py) test the arithmetic identities. They do not verify (H). No independent review or Lean verification is claimed. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1228) records the source and duplicate checks.
