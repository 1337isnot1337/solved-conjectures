# Lean formalization of the Chow–Yu independent-bases results

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3843) contributed the Lean formalization with Claude Opus 5.6. The written proof is by OpenAI Codex and Cinna Davis.

This is a **partial** formalization. The module `ChowYuIndependentBases` proves several components of the written argument. It does not prove the three main results of [PROOF.md](PROOF.md): the moving-target visit theorem, the Fourier sum over $`k`$, and the central limit theorem with almost sure orbit bounds. It also does not prove the digit-sum estimate (1) of [DIGITS.md](DIGITS.md).

[Lean source](../../lean/Conjectures/ChowYuIndependentBases.lean) and [submodules](../../lean/Conjectures/ChowYuIndependentBases/).

## Proved unconditionally

- `MulIndep`, `mulIndep_iff_irrational` and `mulIndep_twelve_eighteen`: the hypothesis that no two positive powers of $`p,q\ge2`$ agree is equivalent to irrationality of $`\log p/\log q`$. Common prime factors are allowed, for example $`p=12`$ and $`q=18`$.
- `pow_dvd_iff_forall_prime_div` (DIGITS (4), as a divisibility criterion) and `exact_pow_eq_inf'` (its written form as a minimum), `padicValRat_pow_sub_one_le` (the valuation estimate of DIGITS §3 for a positive rational $`P\ne1`$ of valuation zero) with the integer version `padicValNat_pow_sub_pow_le`, and `shifted_prefix_identity` (the decomposition of $`bp^h-|a|`$ in DIGITS §2).
- `pow_eq_bound`: if $`Ap^u=Fq^v`$ with $`A,F\ge1`$, then $`u+v\le C(\log_2A+\log_2F)`$. This is the step in DIGITS §2 showing that $`W=1`$ forces $`r-T,s-T=O(T)`$. Its first ingredient, `exists_two_primes_det_ne_zero`, gives two primes whose rows of $`p,q`$-valuations are linearly independent.
- `card_sparse_words_le`: the first inequality of DIGITS §5. Words of length $`t+1`$ over $`q`$ letters with at most $`J`$ marked internal pairs number at most

```math
q\sum_{j\le J}\binom{t}{j}q^j .
```

- `DigitLaw.factor_gap`, `dist_int_of_mark`, `DigitLaw.fourier_tendsto_prod` and `DigitLaw.norm_fourier_le`: FOURIER (1). For every finite integer digit set with positive weights and full affine span there are $`m\ge1`$ and $`\lambda>0`$ such that

```math
|\widehat\mu(a/q^\ell)|\le \exp\big(-\lambda D_q(m|a_i|,\ell)\big)
```

  for every $`a\in\mathbb Z^d`$, $`\ell\ge0`$ and coordinate $`i`$. Here `cantorMeasure` is the law of $`\sum_j\omega_jq^{-j}`$ for independent digits $`\omega_j`$, and `Dq` is the count of marked pairs from DIGITS §1. The digit range $`\{0,\dots,q-1\}^d`$ is not needed.
- `summable_exp_neg_div_log` and `summable_of_dyadic_bound`: the dyadic summation of FOURIER §3. A nonnegative sequence whose sum over $`(2^K,2^{K+1}]`$ is at most $`C(2^K)^{-c/\log\log 2^K}`$ for large $`K`$ is summable.
- `abs_correlation_le`: $`r(h)=O(p^{-h})`$ from LIMIT §1. For a centered, $`1`$-periodic, $`L`$-Lipschitz $`f`$ with $`|f|\le G`$, $`\lvert\int_0^1 f(z)f(p^hz)\,dz\rvert\le GLp^{-h}`$. The proof is through the general `abs_integral_mul_comp_le`.
- `integral_sq_sum_eq_blockSum`, `blockSum_eq`, `abs_blockSum_sub_le` and `sigmaSq_nonneg`: the variance expansion LIMIT (3) for a stationary correlation sequence $`r`$ with $`\sum_h h|r(h)|\lt\infty`$, giving $`\lvert\mathbb E S_m^2-m\sigma^2\rvert\le 2\sum_h h|r(h)|`$. `sigmaSq_nonneg` gives $`\sigma^2\ge0`$ when every block sum is nonnegative.
- `lebesgue_second_moment`: LIMIT (3) for the actual orbit sums under Lebesgue measure. For a centered, $`1`$-periodic Lipschitz $`f`$ and $`p\ge2`$ the error is at most $`2\sum_h h|r(h)|`$, and $`\sigma^2\ge0`$.

## Abstract steps with explicit hypotheses

These theorems take the needed moment bounds as hypotheses; nothing derives those bounds for the Cantor measure.

- `ae_tendsto_ratio_of_variance` and `ae_bounded_of_mean` (TARGETS §4): let $`S_N`$ be the sum of comparison terms $`0\le m_k\le B`$. If bounded nonnegative counts have mean within $`C`$ of $`S_N`$ and variance $`O(1+S_N)`$, then $`V_N/S_N\to1`$ almost surely when $`S_N\to\infty`$. Bounded means give almost surely bounded counts. The subsequence step is `tendsto_ratio_of_subsequence`.
- `ae_orbit_sum_bound` with `prefix_sq_le_dyadic` (LIMIT §2): bounded measurable $`f_k`$ whose interval sums on dyadic shells have second moment $`O(b-a)`$ satisfy

```math
\Big|\sum_{k\lt N}f_k\Big|=O_\omega\big(\sqrt N\log^2(N+2)\big)
```

  almost surely.

## Cited theorem as a hypothesis

`MatveevRational` states Matveev's lower bound for $`\Lambda=\alpha_1^{b_1}\cdots\alpha_n^{b_n}-1\ne0`$ with positive rational $`\alpha_i`$, from [Bugeaud, Mignotte and Siksek, Theorem 9.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21), in the case of field degree one. `ratHeight` is the absolute logarithmic height. `matveev_three` assumes it and derives

```math
\log|W-1|\gt -C_1(1+\log B)(1+\log\max(A,F))
```

for $`W=(A/F)p^uq^{-v}\ne1`$ and $`1,u,v\le B`$, as used in DIGITS §2.

## Not covered

- DIGITS: the estimate (1); grouping (2); the run-incompatibility argument and the bound (3); the separation statement of §3 and the uniform bound $`w_v=O(1+v)`$; the window identity (5) of §4; the binomial estimate and final count of §5.
- FOURIER: the equivalence of affine span for the digits and for the support of $`\mu`$; (2), (3), the conditional-expectation identity (4), Theorem 1.6, Corollary 1.7, the Theorem 3.1 cutoff and the two-block estimate.
- TARGETS: the theorem and its zero–one consequence; (1)–(6); the smooth approximation and passage to events.
- LIMIT: the central limit theorem (1); (2); the Fourier tail bound $`O(T^{-1/2})`$ for Lipschitz functions; the class of functions defined by Fourier coefficients, with $`r(h)=O(p^{-\alpha h})`$, and (3) for it; (4)–(9); the zero-variance case; smoothing to the distribution function.
- PROOF: the three main results.
