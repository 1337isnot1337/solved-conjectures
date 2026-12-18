# Lean formalization of Klotz’s question for one linear equation (partial)

The [written result](README.md) concerns a homogeneous equation $`\sum_\ell c_\ell n_\ell=0`$ with integer coefficients. A set of positive integers is free if no tuple of its elements, with repetitions allowed, solves the equation. With $`H_A(N)=\sum_{n\le N,\ n\in A}1/n`$ and $`L(N)=\max_{A\ \mathrm{free}}H_A(N)`$, the theorem asserts

```math
\sup_{A\ \mathrm{free}}\liminf_{N\to\infty}\frac{H_A(N)}{\log N}
=\sup_{A\ \mathrm{free}}\limsup_{N\to\infty}\frac{H_A(N)}{\log N}
=\lim_{N\to\infty}\frac{L(N)}{\log N},
```

including the existence of the limit. The module `KlotzLinearEquation` proves the existence of the limit and both upper inequalities for every equation. It proves the full equality only for the degenerate equations listed below. The general case with at least three nonzero coefficients of mixed signs, the main content of the proof, is **not** formalized.

[Lean source](../../lean/Conjectures/KlotzLinearEquation.lean)

## Definitions

* `IsFree c A`: every element of `A : Set ℕ` is positive, and no `x : Fin k → ℕ` with values in `A` satisfies $`\sum_i c_i x_i=0`$ over $`\mathbb Z`$. Here `c : Fin k → ℤ`, with $`k\ge1`$ (`[NeZero k]`). Zero coefficients are allowed.
* `H A N` is the sum of $`1/n`$ over $`n\in A\cap[1,N]`$. `L c N` is the supremum of `H A N` over free `A`. The theorem `exists_H_eq_L` shows that this supremum is attained.
* `FreeSet c` is the type of free sets. The suprema in the statement are `⨆ A : FreeSet c` of `Filter.liminf` and `Filter.limsup` along `atTop` on `ℕ`. The ratios are bounded, so these real suprema are meaningful.
* `klotzConstant c` is $`\inf_y d_y w_y`$, the prime-cutoff constant from Section 6 of the [proof](proof.md). Here $`d_y=\prod_{p\le y}(1-1/p)`$ and $`w_y`$ is the supremum of reciprocal weights of finite free sets of $`y`$-smooth numbers.
* `KlotzStatement c`: there is a real $`C`$ such that $`L(N)/\log N\to C`$ and both suprema equal $`C`$. This is the full theorem for the equation.

## Proved statements

**Lean excerpt**

```lean
theorem tendsto_L_div_log (c : Fin k → ℤ) [NeZero k] :
    Tendsto (fun N : ℕ => L c N / Real.log N) atTop (𝓝 (klotzConstant c))

theorem klotz_limit_exists_and_sup_le_limit (c : Fin k → ℤ) [NeZero k] :
    Tendsto (fun N : ℕ => L c N / Real.log N) atTop (𝓝 (klotzConstant c)) ∧
    (⨆ A : FreeSet c, liminf (fun N : ℕ => H A.1 N / Real.log N) atTop) ≤
      (⨆ A : FreeSet c, limsup (fun N : ℕ => H A.1 N / Real.log N) atTop) ∧
    (⨆ A : FreeSet c, limsup (fun N : ℕ => H A.1 N / Real.log N) atTop) ≤ klotzConstant c

theorem klotzStatement_iff (c : Fin k → ℤ) [NeZero k] :
    KlotzStatement c ↔
      klotzConstant c ≤ ⨆ A : FreeSet c, liminf (fun N : ℕ => H A.1 N / Real.log N) atTop
```

For every equation, `tendsto_L_div_log` proves that $`L(N)/\log N`$ converges. The proof follows Section 6 of the written argument. Splitting a free set by $`y`$-rough parts gives $`L(N)\le w_yR_y(N)`$, where $`R_y(N)`$ is the harmonic sum over $`y`$-rough numbers. A near-optimal free set of $`N`$-smooth numbers gives

```math
w_yR_y(N)-L(N)\le\frac{b_y-b_N}{d_N}+T_y,\qquad b_y=d_yw_y .
```

The formalization proves $`R_y(N)=d_y\log N+O_y(1)`$ by induction on the excluded primes. It bounds the tail constant $`T_y`$ using $`\sum_{s}s^{-1/2}`$ over smooth numbers. It also proves $`1/d_N=O(\log N)`$. That bound follows from $`\sum_{p\le x}1/p=\log\log x+O(1)`$, imported from the existing module `PomeranceSarkozyMertensRemainder`. These estimates show that the limit equals $`\inf_y b_y`$.

The second theorem adds $`\sup\liminf\le\sup\limsup\le\lim L(N)/\log N`$. These follow from $`H_A(N)\le L(N)`$. The third shows that the full theorem is equivalent to the one missing inequality $`\lim L(N)/\log N\le\sup_A\liminf H_A(N)/\log N`$. That inequality is the construction of a single free set from finite optimizers in Sections 2–5 of the [proof](proof.md) and the [scale-limit lemma](scale-limit.md).

**Lean excerpt**

```lean
theorem klotzStatement_of_sum_eq_zero (c : Fin k → ℤ) [NeZero k] (hs : ∑ i, c i = 0) :
    KlotzStatement c

theorem klotzStatement_of_signDefinite (c : Fin k → ℤ) [NeZero k]
    (hsign : (∀ i, 0 ≤ c i) ∨ (∀ i, c i ≤ 0)) (hne : ∃ i, c i ≠ 0) : KlotzStatement c

theorem klotzStatement_of_two_opposite (c : Fin k → ℤ) [NeZero k] (i j : Fin k) (hij : i ≠ j)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hci : c i = a) (hcj : c j = -b)
    (hzero : ∀ l, l ≠ i → l ≠ j → c l = 0) : KlotzStatement c

theorem klotzStatement_of_card_nonzero_le_two (c : Fin k → ℤ) [NeZero k]
    (h : (Finset.univ.filter (fun i => c i ≠ 0)).card ≤ 2) : KlotzStatement c
```

The full equality is proved in three cases. If the coefficients sum to zero, only the empty set is free and the common value is $`0`$. If all coefficients have one sign and one is nonzero, every set is free and the common value is $`1`$. For $`ax_i=bx_j`$, put $`Q=\max(a,b)/\gcd(a,b)`$ and take the integers whose exponent of $`Q`$ is even. This set is free and optimal at every cutoff, by the pairing argument of Section 1 of the proof. The proof does not use the value $`q/(q+1)`$. The last theorem combines these cases for every equation with at most two nonzero coefficients.

## Not covered

* The general case: at least three nonzero coefficients, mixed signs and nonzero sum. Here only the existence of the limit and the two upper inequalities are proved. The ergodic, Fourier-analytic and compactness steps of the [scale-limit lemma](scale-limit.md) and Sections 2–5 of the [proof](proof.md) are not formalized.
* The ordinary logarithmic density of the approximating sets, the rational-interval description (7), and the computability procedure of Section 6.
* Real cutoffs. The cutoff runs over natural numbers $`N`$. This is equivalent, since $`H_A(x)=H_A(\lfloor x\rfloor)`$ and $`\log x/\log\lfloor x\rfloor\to1`$, but the Lean statements do not include that translation.

## Checks

`lake build Conjectures.KlotzLinearEquation` succeeds under the default lakefile (`-j1 -M4500`), with Lean 4.35.0 and Mathlib v4.35.0. It also compiles with `lake env lean -DwarningAsError=true`. The file contains no `sorry`, `admit`, custom axioms or `native_decide`. The `#print axioms` output for the theorems above lists only `propext`, `Classical.choice` and `Quot.sound`.
