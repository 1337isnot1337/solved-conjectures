**Bernoulli function.** For any real t, let u = t − ⌊t⌋ be its fractional part. The defined real number is u² − u + 1/6. This convention also uses the floor for negative t and gives 1/6 at every integer t.

**Energy.** For any sequence x of real numbers indexed by the natural numbers, any natural number n, and any real t, the energy is the real sum of uⱼ² − uⱼ + 1/6 over natural j < n, where uⱼ = (t − xⱼ) − ⌊t − xⱼ⌋. The sum is zero when n = 0.

**Greedy condition.** For a real sequence x indexed by the natural numbers, let Eₙ(y) be the sum over natural j < n of uⱼ² − uⱼ + 1/6, where uⱼ = (y − xⱼ) − ⌊y − xⱼ⌋ for real y. The sequence satisfies the condition exactly when Eₙ(xₙ) ≤ Eₙ(t) for every positive natural n and every real t. The starting value x₀ may be any real number and ties among minimizing values are allowed.

**Fourier sum.** For any real sequence x indexed by the natural numbers and any natural numbers n and ℓ, take the sum over natural j < n of the complex numbers exp(2π i ℓ xⱼ), where i is the imaginary unit. At n = 0 the sum is zero, and at ℓ = 0 it is n viewed as a complex number.

**Weighted sum.** For any sequence x of real numbers indexed by the natural numbers and any natural number n, for each natural ℓ with 1 ≤ ℓ ≤ n take the modulus of the sum of exp(2π i ℓ xⱼ) over natural j < n, where i is the imaginary unit. Divide each modulus by the corresponding positive ℓ in the reals and sum the quotients. At n = 0 the outer sum is empty and the result is zero.

**Distance to an integer.** For every real t with fractional part u = t − ⌊t⌋, the defined real number is min(u, 1 − u). This is zero at integer t and equals 1/2 halfway between consecutive integers.
