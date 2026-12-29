# Lean formalization: the first missing prime power in a random conjugacy class

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3820) contributed the Lean formalization with Claude Opus 5.6. The written proof is by OpenAI Codex and Cinna Davis.

The [Lean module](../../lean/Conjectures/ErdosTuranConjugacyClassOrders.lean) proves the limit law that answers the question of Erdős and Turán, and the two total variation theorems of the [written proof](PROOF.md). No theorem listed here has an unproved hypothesis. The prime number theorem with the remainder that the written proof cites is proved in the module as well.

All names below are in the namespace `ErdosTuranConjugacyClassOrders`.

## What the definitions model

- `classOrder c` is the common order of the elements of a conjugacy class `c` of `Equiv.Perm (Fin n)`. `orderProb n E` is the number of classes whose order lies in the set `E`, divided by the number of classes. `card_conjClasses` identifies the number of classes with the number of partitions of $`n`$, and `orderProb_eq` identifies the order with the least common multiple of the parts of a uniform partition.
- `bc` is $`b=\pi/\sqrt6`$ and `scale n` is $`t=b/\sqrt n`$. `lowerThreshold n x` is $`B_n(x)`$ and `upperThreshold n y` is $`C_n(y)`$, where, with $`L=\log n`$,

```math
B_n(x)=\frac{2b\sqrt n}{L}\left(1+\frac{5\log L-x}{L}\right),
\qquad
C_n(y)=\frac{L-2\log L+y}{2t}.
```

- `eulerD z` is $`D(z)=\prod_{j\ge1}(1-e^{-jz})`$.
- `coveredClasses n x` is $`K(n,x)`$, the number of classes whose order is divisible by every prime power at most $`B_n(x)`$. Prime powers are Mathlib's `IsPrimePow`, which are the numbers $`p^r`$ with $`r\ge1`$.
- `lowMean x` is $`\lambda(x)=8\sqrt\pi\,e^{-x/2}`$ and `highMean y` is $`\nu(y)=(2/b)e^{-y/2}`$.
- A total variation bound is stated as a bound on the difference of the two probabilities that holds for every event with the same constant.

## The limit

`covered_limit` states that for every real $`x`$

```math
\lim_{n\to\infty}\frac{K(n,x)}{p(n)}=\exp\left(-8\sqrt\pi\,e^{-x/2}\right).
```

**Lean excerpt**

```lean
theorem covered_limit (x : ℝ) :
    Tendsto (fun n : ℕ => (coveredClasses n x : ℝ) / Nat.card (Nat.Partition n)) atTop
      (𝓝 (exp (-(8 * √π * exp (-x / 2)))))
```

- `covered_rate` gives the error. For each $`x`$ there is a constant $`C`$ such that the difference is at most $`C(\log L)^2/L`$ for all $`n\ge3`$.
- `covered_partitions_limit` is the same limit for uniform partitions of $`n`$ and the least common multiple of the parts, with prime powers written as $`p^r`$.
- `limitLaw_distribution` states that the limit is continuous and strictly increasing in $`x`$, with limits 0 and 1 at the two infinities.

## Theorem A

`IsExponentModel t P V` says that the variables $`V_p`$, one for each prime, are measurable and independent under $`P`$, with $`P(V_p\lt r)=D(tp^r)`$ for all $`r\ge1`$. `exists_exponentModel` proves that such variables exist for every $`t\gt0`$. `modelOrder V` is $`M_*=\prod_p p^{V_p}`$.

`order_total_variation` gives one constant $`C`$ such that, for every $`n\ge3`$ and every exponent model with $`t=b/\sqrt n`$, almost surely only finitely many $`V_p`$ are positive, and for every set $`E`$ of natural numbers the probabilities that the order lies in $`E`$ and that $`M_*`$ lies in $`E`$ differ by at most $`C(\log L)/L`$. `exponents_total_variation` is the same bound for the vector of all prime exponents.

## Theorem B

`pair_poisson` treats the number $`N_-(x)`$ of prime powers at most $`B_n(x)`$ that do not divide the order, and the number $`N_+(y)`$ of prime powers at least $`C_n(y)`$ that divide it. For each $`x`$ and $`y`$ there is a constant $`C`$ such that, for all $`n\ge3`$ and all events, the joint law differs from the product of the Poisson laws of means $`\lambda(x)`$ and $`\nu(y)`$ by at most $`C(\log L)^2/L`$. Each count can use all prime powers or primes only.

`both_vanish_iff` states that for a nonzero order both counts are zero exactly when the least missing prime power exceeds $`B_n(x)`$ and every prime power dividing the order is less than $`C_n(y)`$.

`extremes_rate` and `extremes_limit` combine the two for prime powers: the proportion of classes with both properties tends to $`e^{-\lambda(x)}e^{-\nu(y)}`$, with the same rate.

`bands_poisson` is the version for finite nondecreasing lists of thresholds. The counts in the bands $`(B_n(x_{i+1}),B_n(x_i)]`$ and $`[C_n(y_i),C_n(y_{i+1}))`$ and in the two tails are, with the same rate, jointly close to independent Poisson variables. Their means are the consecutive differences of $`\lambda`$ and of $`\nu`$, and the tails have the means of the last thresholds. The constant depends on the lists and on the choice between prime powers and primes. `bands_tendsto` is the resulting convergence of the probability of every event.

## Numbered estimates of the written proof

- (1) is `conditioning_estimate`, for every $`n\ge1`$, every finite set of positive sizes and every event, with an absolute constant. In (1) and (2) the mean and the variances of the weighted sums enter through closed forms. `integral_wsum`, `variance_mul` and `variance_wsum` show that these are the expectation and the variances in the model.
- (2) is `local_estimate`. It is stated for finite sets of sizes that miss at most $`1/(1000t)`$ of the sizes up to $`2/t`$, with $`t\le1/1000`$. The full sum over all sizes is reached through finite sets.
- (3) is `eulerD_transform`, for all $`z\gt0`$.
- (6) and (7) are `low_sum` and `high_sum`, both with error $`O((\log L)^2/L)`$. For (7) the written proof has the smaller error $`O((\log L)/L)`$ and sums over all primes. The Lean sum stops at the cutoff $`4L/t`$, and the primes beyond it are bounded separately. The final rates are the same. These two lemmas take the prime number theorem with remainder as an argument, which `primeCountingRemainder` supplies.
- (4) and (5) do not appear as separate statements. They are intermediate steps towards (6), and the module reaches (6) by comparing the prime sums with explicit approximate antiderivatives.

## The prime number theorem with remainder

`primeCountingRemainder` states that there is a constant $`C`$ such that for all real $`u\ge2`$

```math
\left|\pi(u)-\int_2^u\frac{ds}{\log s}\right|\le\frac{Cu}{(\log u)^3}.
```

The proof is independent of the source cited in the written proof. It extends $`(s-1)\zeta(s)`$ to the left of the line $`\Re s=1`$ with growth $`|s|^{1+\varepsilon}`$, gets a zero-free region from the inequality $`|\zeta(\sigma)^3\zeta(\sigma+iy)^4\zeta(\sigma+2iy)|\ge1`$ for $`\sigma\gt1`$, moves the contour in a smoothed Perron formula for the coefficients $`\Lambda(n)-1`$, and removes the smoothing by monotonicity.
