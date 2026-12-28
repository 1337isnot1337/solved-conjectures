# Lean formalization of the answer to Campbell's question

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3668) with Claude Opus 5.6.

The [written proof](PROOF.md) answers Problem 6.80 of Hayman and Lingham in the negative: the primitive of a univalent function in the unit disc need not be normal. The [Lean source](../../lean/Conjectures/CampbellPrimitiveUnivalent.lean) proves this theorem and the first two remarks, with no assumed results. All names below are in the namespace `CampbellPrimitiveUnivalent`.

## Definitions

- `IsNormalOnDisc g` says that $`(1-|z|^2)\,|g'(z)|/(1+|g(z)|^2)`$ is bounded in the open unit disc. The written proof uses the same condition. It is equivalent to the definition by normal families, by a theorem of Lehto and Virtanen. The equivalence is neither used nor proved in Lean.
- `primitive h` is $`\int_0^zh(t)\,dt`$, integrated along the segment from $`0`$ to $`z`$. For every analytic $`h`$ in the unit disc its derivative there is $`h`$ (`hasDerivAt_primitive`).
- `IsClassS h` says that $`h`$ is analytic and injective in the unit disc, with $`h(0)=0`$ and $`h'(0)=1`$.
- `f` is the function of the written proof, with principal powers:

```math
f(z)=\tfrac1{20}(1-z)^{-1-1/20}-\left(\tfrac1{20}+\tfrac i2\right)(1-z)^{-1-1/20-i/2}.
```

- `fS` is the normalised function $`(f-f(0))/f'(0)`$.

## Theorems

- `counterexample`: `f` is analytic, injective and zero-free in the half-plane $`\mathop{\mathrm{Re}}z\lt1`$, and its primitive is not normal in the unit disc.
- `campbell_question_false`: it is not true that the primitive of every injective analytic function in the unit disc is normal.
- `zeroFree_question_false`: this also fails for injective analytic functions without zeros (Remark 1).
- `isClassS_fS`, `not_normal_primitive_fS` and `classS_question_false`: `fS` is in the class $`S`$, its primitive is not normal, and so the answer is also no in this class (Remark 2).
- `primitive_f`: in the unit disc, the primitive of `f` equals $`(1-z)^{-1/20}-(1-z)^{-1/20-i/2}`$.

**Lean excerpt**

```lean
theorem counterexample :
    AnalyticOnNhd ℂ f {z : ℂ | z.re < 1} ∧ InjOn f {z : ℂ | z.re < 1} ∧
      (∀ z : ℂ, z.re < 1 → f z ≠ 0) ∧ ¬ IsNormalOnDisc (primitive f)

theorem campbell_question_false :
    ¬ ∀ h : ℂ → ℂ, AnalyticOnNhd ℂ h (ball 0 1) → InjOn h (ball 0 1) →
      IsNormalOnDisc (primitive h)

theorem classS_question_false :
    ¬ ∀ h : ℂ → ℂ, IsClassS h → IsNormalOnDisc (primitive h)
```

## Differences from the written proof

The proof that the primitive is not normal is the written one. For injectivity, Lean also uses the coordinate $`w=1-z=e^s`$ and the function $`\Lambda`$. It then applies the mean value inequality to $`\Lambda(s)-s`$, which is Lipschitz with constant $`7/10`$ in the strip $`|\mathop{\mathrm{Im}}s|\lt\pi/2`$, in place of the integral of $`\Lambda'`$ along a segment. The bound $`e^{\pi/4}\lt e`$ is enough here, so the constants are weaker than the written ones.

## Not covered

Remark 3 explains the idea and is not formalized. Neither are the background facts in the introduction: the theorem of Lehto and Virtanen, and the normality of $`f`$, $`f'`$ and the second and later primitives.
