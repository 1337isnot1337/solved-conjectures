# One bound for sparse cancellations at all primes and depths

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$, with $`h=\log M(\alpha)`$. Fix $`s\ge2`$ distinct integer exponents in width $`E`$ and put $`L=Eh/d`$. This support is common to the tests below. At every prime and every prime power the **coefficients are chosen independently** to maximize the cancellation. For small enough $`L>0`$, depending only on $`s`$, there are constants $`C_s,C'_s`$ such that
```math
 \sum_p\log p\ \sup_{a\ge1}
       a\left(t_{p,a}^2-C_s^2 L^{2/s}\right)_+
             \ \le\ C'_s L^{1/s}\log(e/L).                             \tag{1}
```
Here $`x_+=\max(0,x)`$. For a Laurent polynomial $`F`$ on the given support with coefficients modulo $`p^a`$, at least one a $`p`$-unit, let $`I=(p^a,F(\alpha))`$ in the maximal order of $`\mathbb Q(\alpha)`$, using any integral coefficient lifts. Define $`t_{p,a}`$ to be the maximum of $`\log N(I)/(ad\log p)`$ over these choices. At depth one this is the largest kernel dimension of a test on the residue algebra, divided by $`d`$. At higher depths it is the base-$`p`$ logarithm of the order of its cokernel, divided by $`ad`$. In particular $`0\le t_{p,a}\le1`$. All rational primes occur in the sum, without exceptions at ramified primes or primes of the power-basis index.

For linear-width tests on a hypothetical sequence with $`M(\alpha)\to1`$, the unnormalized sum on the left tends to zero. Even allowing coefficients in $`\mathbb C`$, the maximal proportion of conjugates at which a nonzero test on those exponents vanishes is $`O_s(L^{1/s})`$. Outside a finite set, the Frobenius permutation determines the answer at every depth. These results supplement the [single-prime kernel bound](a-sparse-residue-operator-can-kill-only-a-vanishing-fraction-of-the-degree.md).

## A common coefficient space

Translate all exponents so the least is zero and denote the support by $`A`$. Multiplication by a unit preserves every ideal in the definition. Fix $`K\ge1`$. Write $`jA`$ for the distinct exponents that are sums of $`j`$ elements of $`A`$, with repetitions allowed, and $`0A=\{0\}`$. Put
```math
  N_j=|jA|,\qquad N=N_K,\qquad
  r=\dim_{\mathbb Q}\mathop{\mathrm{span}}\{\alpha^u:u\in KA\},
  \qquad b=\frac{N}{r}\frac{s-1}{K+1}.
```
The finite-rank inequality for all positive $`L`$ is
```math
              \sum_p\log p\ \sup_{a\ge1}a(t_{p,a}^2-b^2)_+
                           \le4b(\log r+KL).                           \tag{2}
```

To bound the size of the boundary of the sumset, view its elements as monomials of total degree $`K`$ in $`s`$ formal variables, one for each original exponent. Among the monomials of each degree with the same exponent sum choose the lexicographically least one. Every divisor of such a monomial is the chosen representative in its degree, since a smaller representative for the divisor would give a smaller one for the original. Take a uniform weak composition of $`j`$ into $`s`$ parts and delete a part-unit by choosing a coordinate with probability proportional to its count. The resulting weak composition of $`j-1`$ is uniform: each vector $`v`$ of that degree has total incoming numerator $`\sum_i(v_i+1)=j+s-1`$. It follows that the fraction of chosen representatives is nonincreasing with degree. For $`0\le m\le K`$ this gives
```math
 \frac{N_{K-m}}{N}\ \ge
 \frac{\binom{K-m+s-1}{s-1}}{\binom{K+s-1}{s-1}}
 =\prod_{i=1}^{s-1}\left(1-\frac m{K+i}\right)
 \ \ge\ 1-\frac{m(s-1)}{K+1}.                                         \tag{3}
```

Choose finitely many primes. At each choose a depth $`a_p\ge1`$, a maximizing integer lift $`F_p`$, and an integer $`1\le m_p\le K`$. In the coefficient module on $`KA`$ over $`\mathbb Z/p^{a_pm_p}\mathbb Z`$, take the span of
```math
                        X^u F_p(X)^{m_p},\qquad u\in(K-m_p)A .
```
These translates are independent over the stated ring. In a purported relation divide the multipliers by their least $`p`$-adic valuation and reduce modulo $`p`$. This would give a zero product of two nonzero polynomials in $`\mathbb F_p[X]`$. This argument also applies when only an interior coefficient of $`F_p`$ is a unit. The number of quotient classes is therefore $`p^{a_pm_p(N-N_{K-m_p})}`$.

Choose $`r`$ sites in $`KA`$ whose evaluations are rationally independent. On those sites consider arrays with integer digits from zero through $`\lfloor\exp(C)\rfloor`$, where
```math
                       C=b\sum_p a_p m_p^2\log p .
```
The product of the numbers of local quotient classes is at most $`\exp(r C)`$ by (3). There are strictly more digit arrays than this. Subtract two in the same classes. Their difference $`G`$ has $`G(\alpha)\ne0`$ by independence, degree at most $`KE`$, and coefficient length at most $`r\exp(C)`$. For each chosen prime the polynomial congruence shows
```math
             G(\alpha)\in (p^{a_p},F_p(\alpha))^{m_p}.
```
These ideals at distinct primes are coprime. Multiplicativity of ideal norm gives a lower bound for the norm of $`G(\alpha)`$, and at a conjugate $`z`$ we have $`\lvert G(z)\rvert\le r\exp(C)\max(1,|z|)^{KE}`$. Comparing yields
```math
       \sum_p a_p(m_p t_{p,a_p}-b m_p^2)\log p\le\log r+KL .
```
Primes at which the multiplier would be zero may be omitted. If $`t=t_{p,a_p}>b`$ choose an integer nearest to $`t/(2b)`$; it lies between one and $`K`$, since $`t\le1`$ and $`b\ge1/(K+1)`$. Rounding loses at most $`b/4`$ from $`t^2/(4b)`$. This gives $`(t^2-b^2)/(4b)`$ at that prime. Take the supremum separately over the depths at finitely many primes, then over all finite sets of primes, to obtain (2).

## The rank at small Mahler measure

Take $`K=\lfloor L^{-1/s}\rfloor`$ for small $`L`$. Since the exponent zero is available, $`N\le(K+1)^{s-1}`$. If $`KE<d`$ all columns are independent by degree. Otherwise $`h\le KL`$. Use the matrix with entries
```math
              \frac{z^u}{\sqrt d\,\max(1,|z|)^{KE}},
                         \qquad u\in KA,\quad z\sim\alpha .
```
Here $`z`$ ranges over the conjugates. The matrix has complex rank $`r`$ by the embedding isomorphism for the number field. In its Gram matrix the diagonal entries lie between $`1-4KL`$ and one. For distinct columns the entries have absolute value at most $`(15/2)\sqrt{KL}+6KL`$. Indeed removing the radial factor alters each average by at most $`2KE`$ times the mean of $`\lvert\log|z|\rvert`$, which is $`2h/d`$. The remaining angular moment has nonzero frequency at most $`KE`$ and is bounded by $`(15/2)\sqrt{KL}+2KL`$ since $`KE\ge d`$. [Explicit angular estimate, including powers of lower degree](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md#one-angular-coefficient-at-the-degree-of-the-actual-power).

For $`KL\le1/8`$, Cauchy–Schwarz on the nonzero Gram eigenvalues gives
```math
                  r\ge\frac{N}{4(1+225(N-1)KL)}.
```
Since $`N K L\le 2^{s-1}`$, this yields $`r\gg_s N`$, $`b\ll_s L^{1/s}`$ and $`\log r\ll_s\log(e/L)`$. Substitution in (2) proves (1).

## What the Frobenius permutation determines

Let $`z_A`$ be the largest fraction of the $`d`$ conjugates annihilated by a nonzero complex coefficient vector on $`A`$. For any $`K`$ as above one has $`z_A\le b`$. Indeed, take a subset $`S`$ of conjugates annihilated by a maximizing polynomial $`F`$. The row rank on $`S`$ of the array of powers on $`KA`$ is at least $`r|S|/d`$: translate a row basis by all elements of the normal closure's Galois group, each time obtaining another row basis, and average its intersection size with $`S`$. On the other hand, the $`N_{K-1}`$ translates of $`F`$ by $`(K-1)A`$ are independent coefficient vectors on $`KA`$ and vanish at all these rows. The rank restricted to $`S`$ is at most $`N-N_{K-1}`$. Now apply (3). With the preceding choice of $`K`$ this proves the asserted $`O_s(L^{1/s})`$ bound on exact complex cancellations.

Let $`\Omega`$ be the set of conjugates and let $`G`$ be the Galois group of the normal closure acting on it. For $`\sigma\in G`$ define
```math
 b_A(\sigma)=\frac1d\max\{|S|: S\subseteq\Omega,\ \sigma S=S,\ \mathop{\mathrm{rank}}(z^u)_{z\in S,u\in A}\lt s\}.
```
The rank in this definition is in characteristic zero; $`b_A(1)=z_A`$. For each fixed input and support, outside a finite set of primes,
```math
                 t_{p,a}=b_A(\mathop{\mathrm{Frob}}_p)
                       \qquad\text{for every }a\ge1.                   \tag{4}
```

Exclude the discriminant primes of the normal closure and the prime divisors of the norms of the nonzero minors of the array $`(z^u)_{z\in\Omega,u\in A}`$. Fix a prime of the normal closure above a remaining $`p`$. All row-subset ranks are preserved under reduction over its residue field. For a primitive test, the set of residue embeddings on which its reduction vanishes is a union of Frobenius cycles. Its rank is less than $`s`$, so its size is at most $`d b_A(\mathop{\mathrm{Frob}}_p)`$. Since the residue algebra is étale, a cycle of size $`f`$ contributes at most $`f/d`$ at every normalized depth, and contributes zero if the test is a unit there. This proves the upper bound.

For the reverse inequality, choose a maximizing stable subset $`S`$. In the local splitting field the equations on $`S`$ have a nonzero coefficient nullspace. The decomposition group, generated by Frobenius, permutes those rows. The unique reduced row echelon form is consequently fixed by the group and has entries in $`\mathbb Q_p`$. Choose a nonzero null vector over $`\mathbb Q_p`$, scale it to a primitive integral vector, and reduce it modulo $`p^a`$. It attains full depth on every cycle in $`S`$, proving (4).

In particular all completely split primes outside the exceptions attain $`z_A`$ at every depth. More generally $`b_A`$ is constant on conjugacy classes, so Chebotarev gives the exact natural density at each value $`u`$, namely $`|\{\sigma\in G:b_A(\sigma)=u\}|/|G|`$. For consecutive exponents and distinct roots, the Vandermonde determinant shows that $`d b_A(\sigma)`$ equals the greatest sum of cycle lengths of $`\sigma`$ that is at most $`s-1`$. Each cycle may be used once.

For $`d\ge s-1`$ the $`s-1`$ homogeneous equations obtained from any $`s-1`$ rows already have a nonzero solution, so $`z_A\ge(s-1)/d`$. There are infinitely many completely split primes. Thus an estimate summing positive mass at every prime needs to account for this characteristic-zero contribution, even on actual integral units. A prime detecting a larger fraction must divide the discriminant or one of the specified nonzero evaluation minors. Neither the infinitude of split primes nor (1) guarantees such a prime. Obtaining a uniform positive lower bound for their excess when $`h\to0`$ is the remaining forcing problem. [Exact sumset, prime-power and residue-rank checks](verify_simultaneous_sparse_prime_energy.py).
