# Lean formalization of the restricted sumset counterexamples

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3667) with Claude Opus 5.6.

The target is Question 1.2 in Simon Griffiths, "(k + 1)-sums versus k-sums", *Integers* 12 (2012), A55. Lean proves the theorem of [PROOF.md](PROOF.md) and the theorem of [RANGE.md](RANGE.md), with no unproved hypothesis. The final statements are in [GriffithsRestrictedSums.lean](../../lean/Conjectures/GriffithsRestrictedSums.lean), and the supporting modules are in the folder of the same name next to it.

## Definitions

For a finite set `A` of integers, `W A j` is the number of distinct values of the sum over a `j`-element subset of `A`. The proportion `P A j` is `W A j` divided by the binomial coefficient of `A.card` and `j`. These are the quantities $`W_j`$ and $`P_j`$ of the written proof.

## Theorems

All names are in the namespace `GriffithsRestrictedSums`.

* `middle_layer` is the theorem of PROOF.md. There is an absolute $`c\gt 0`$ such that for every sufficiently large multiple $`n`$ of eight some set $`A`$ of $`n`$ positive integers satisfies the bound below with $`j=n/2`$.
* `layer_range` is the theorem of RANGE.md. There are absolute $`\delta,c\gt 0`$ and a threshold $`n_0`$ such that for every even $`n\ge n_0`$ and every integer $`j`$ with $`(1/2-\delta)n\le j\le n/2`$ some set $`A`$ of $`n`$ positive integers satisfies the bound below. The set may depend on $`j`$.
* `question_fails` states that for every sufficiently large multiple $`n=2k+2`$ of eight some set of $`n`$ positive integers has $`P_k\lt P_{k+1}`$ and $`(n-k)W_k\lt (k+1)W_{k+1}`$.
* `question_fails_linearly` gives an absolute $`\eta\gt 0`$ such that for every sufficiently large even $`n`$ the same two strict inequalities hold for some $`k`$ with $`n-2k\ge\eta n`$ and some set of $`n`$ positive integers.
* `question_fails_range` gives both strict inequalities for every $`k`$ with $`(1/2-\delta)n\le k+1\le n/2`$, for some absolute $`\delta\gt 0`$ and every sufficiently large even $`n`$. The set may depend on $`k`$.
* `ratio_le_iff` shows that the inequality of Question 1.2, printed there with quotients, is equivalent to $`P_{k+1}\le P_k`$.
* `question_negative` states that $`(k+1)W_{k+1}\le(n-k)W_k`$ does not hold for all finite sets of integers and all $`k`$ with $`2k\lt n`$. Here $`n`$ is the size of the set.

```math
P_j(A)-P_{j-1}(A)\ge \frac{c}{\sqrt n}
```

**Lean excerpt**

```lean
theorem layer_range : ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, Even n → ∀ j : ℕ,
    (1 / 2 - δ) * n ≤ j → (j : ℝ) ≤ n / 2 →
      ∃ A : Finset ℤ, A.card = n ∧ (∀ a ∈ A, 0 < a) ∧ c / √n ≤ P A j - P A (j - 1)
```

## Where the argument differs from the written proof

The binomial estimate in [the local limit argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/GriffithsRestrictedSums/Binomial.lean#L52) uses [`GeLeEssentialComponents.choose_sq_mul_le`](https://github.com/1337isnot1337/solved-conjectures/blob/06ef0504f98f2db5c29d815dc2d8d8ba72a22c36/lean/Conjectures/GeLeEssentialComponents/Counting.lean#L49). Claude Opus 5.5 proved this bound in the earlier formalization of the Ge–Lê problem.

The set is again a union of pairs with random offsets, and the comparison of consecutive layers follows the written proof. The offset law is different. The written proof takes offsets uniform on one long interval and uses Fourier inversion in several dimensions. In Lean most offsets lie in a short interval just above a large number $`\Lambda`$, and a few are uniform on $`\{1,\ldots,\Lambda\}`$.

The number of coincident sums then has factorial moments that can be computed by elementary counting. Families of subsets with a rare membership pattern are bounded through the rank of their indicator vectors. The main term uses a local limit theorem for binomial coefficients, proved from the limit of the scaled central coefficient, and the weak convergence of the binomial law to the normal law from Mathlib.

For $`U`$ uniform on $`[0,1]`$ and an independent standard normal variable $`Z`$, the limit of the expected fraction of distinct subset sums is

```math
\mathbb E \exp\left(-xU\sqrt{2/\pi}\,e^{-Z^2/2}\right).
```

This is the function $`G`$ of the written proof with a rescaled argument. As there, a Mellin integral shows that the alternating sum of its dyadic differences is positive at some $`x`$.

## Scope

Both written theorems are covered in full. The lemma in Section 2 of PROOF.md about offsets uniform on $`\{1,\ldots,L\}`$ is a step of the written argument and is not formalized. The asymptotic formulas for the expected difference are not stated in Lean either. Lean proves lower bounds of the required order. The constants and thresholds are not explicit. Griffiths's positive theorem for $`n\ge(k^2+7k)/2`$ and the literature search are outside the formalization.
