# Lean formalization of Kovalev’s Hardy-duality counterexample

The Lean module proves the result of [PROOF.md](PROOF.md): the first inequality in Kovalev’s Conjecture 6.1 ([arXiv:2607.17373v1](https://arxiv.org/abs/2607.17373)) fails for a positive diagonal matrix in every order at least 500001. The main statement is `KovalevHardyDuality.uniform_diagonal_violation`. It has no unproved hypotheses.

**Lean excerpt**

```lean
theorem uniform_diagonal_violation (n : ℕ) (hn : 500001 ≤ n) :
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧
      dualHone (Matrix.diagonal a) < sourceConstant n * hardy 4 (Matrix.diagonal a)
```

In words: for every integer $`n\ge500001`$ there is a diagonal matrix $`A`$ of order $`n`$ with positive diagonal entries and

```math
\|A\|_{H^1_*}\lt c_n\|A\|_{H^4}.
```

The definitions model those of PROOF.md:

- `hardy p A` is $`\left(\mathbb E|AU|^p\right)^{1/p}`$, where $`U=Z/|Z|`$ is the direction of a standard Gaussian vector $`Z`$ in $`\mathbb R^n`$.
- `dualHone A` is the supremum of $`\frac1n\mathop{\mathrm{tr}}(A^TB)`$ over all real matrices $`B`$ of order $`n`$ with `hardy 1 B ≤ 1`.
- `sourceConstant n` is the constant $`c_n`$ of equation (2).

In the source, $`U`$ is uniformly distributed on the unit sphere. The theorem `uniform_diagonal_violation_sphere` is the same statement for that definition. Its norms `sphereHardy` and `sphereDual` integrate over the unit sphere of `EuclideanSpace ℝ (Fin n)` against Mathlib’s surface measure `Measure.toSphere` divided by its total mass. `sphereHardy_eq` and `sphereDual_eq` prove that the two definitions agree in every positive order, the first for every real exponent $`p`$.

The module also proves the following:

- `diagonal_violation` and `diagonal_violation_sphere` give both theorems for every $`n\ge1001`$.
- `conjecture_false` says that the two inequalities of Conjecture 6.1 do not both hold for every $`n\gt2`$ and every real matrix of order $`n`$.
- `isLUB_dualHone` and `isLUB_sphereDual` show that the set whose supremum defines the dual norm is bounded above, for every matrix of positive order. Lean assigns the value 0 to the supremum of an unbounded set, so this confirms that the dual norms are genuine suprema.

## How the proof differs from the written one

The reduction is that of Section 1 of PROOF.md. Let $`Z=(Z_0,\ldots,Z_k)`$ be a standard Gaussian vector, where $`n=k+1`$. Let $`W`$ be a function of $`Z`$ with $`|W|\le1`$ whose component $`W_i`$ is odd in $`Z_i`$ for every $`i`$, and put $`g_i=\mathbb E[W_iZ_i]`$. Then $`\sum_ig_iC_{ii}\le\mathbb E|CZ|`$ for every real matrix $`C`$ (`sum_diag_le`). So the matrix $`A=\frac n{\mathbb E|Z|}\mathop{\mathrm{diag}}(g)`$ has dual norm at most one, and it is a counterexample as soon as $`V(g)\gt\pi^2/8`$, with $`V`$ from equation (5).

PROOF.md takes $`W=BZ/|BZ|`$ for a diagonal matrix $`B`$. Lean takes (`dualField`)

```math
W=\frac{\left(Z_0,\ \delta\,Y/|Y|\right)}{\sqrt{Z_0^2+\delta^2}},
\qquad Y=(Z_1,\ldots,Z_k),
\qquad \delta=\frac4{27}.
```

This changes the rest of the argument as follows.

- **Expectations.** Let $`a`$ and $`b`$ be the expectations in (8), taken at $`c=\delta^2=16/729`$. Since $`Z_0`$ and $`Y`$ are independent, $`g_0=a`$ and $`g_1+\cdots+g_k=\delta b\,\mathbb E|Y|`$. These are identities, so Jensen’s inequality (9) and the comparison (10) are not needed. The Cauchy–Schwarz inequality replaces the permutation symmetry in (7).
- **Dimension.** The dimension enters only through $`\mathbb E|Y|\ge\sqrt k\,(1-1/k)`$, which replaces (11). This is why the order 1001 already suffices.
- **Dual norm.** Lean proves that the dual norm of $`A`$ is at most one. PROOF.md proves that it equals one for its matrix.
- **Integrals.** Lean does not use the modified Bessel functions of Section 3. Comparing derivatives (`one_le_intA_intB`, `le_intB`) gives the two bounds displayed below, where $`\gamma`$ is Euler’s constant. In Lean, `intA δ` and `intB δ` are $`\sqrt{\pi/2}\,a`$ and $`\sqrt{\pi/2}\,b`$, written as integrals over the half-line.
- **Constants.** The numerical input is $`\gamma\lt H_{128}-7\log2`$, together with Mathlib’s decimal bounds for $`\log2`$, $`\log3`$ and $`\pi`$. It replaces the enclosures of Section 5.

```math
\left(1-\frac c4\right)a+\frac c2\,b\ge\sqrt{\frac2\pi},
\qquad
b\ge\frac{e^{c/8}}{\sqrt{2\pi}}\left(\log\frac8c-\gamma\right).
```

From the [earlier module on the fourth moment](../../lean/Conjectures/KovalevHardySeparation.lean) the proof uses the expression $`V`$ (`fourthTrace`), the normalization in equation (6) (`normalized_fourth_moment`) and the last step from $`V(g)\gt\pi^2/8`$ to the strict inequality (`lower_inequality_fails`).

The separation of radius and direction (`integral_norm_mul_direction`) extends Mathlib’s `integral_fun_norm_addHaar` and adapts its proof.

## Checks of the written estimates

Two earlier modules verify estimates of the written argument itself. Apart from the three declarations just named, the proof above does not use them.

For nonnegative $`u`$ and positive $`c,x`$, Lean proves the comparison (10):

```math
\frac{\min(x,1)}{\sqrt{u+c}}\le\frac{x}{\sqrt{u+cx}}.
```

For every integer $`k\ge500000`$, it proves $`1-1/\sqrt{2k}\ge999/1000`$. For the vector with first entry $`u`$ and $`k`$ other entries $`v/\sqrt{40k}`$, it computes

```math
V_k(u,v)=\left(u^2+\frac{v^2}{40}\right)^2+2u^4+\frac{2v^4}{1600k}.
```

The lower bounds $`u\ge7767/10000`$ and $`v\ge(999/1000)(2083/1000)`$ imply $`V_k(u,v)\gt\pi^2/8`$, by the exact positive rational margin of the written argument. The second module proves the 13 exact rational comparisons in Sections 3–5. [Real inequalities and moment theorem](../../lean/Conjectures/KovalevHardySeparation.lean) · [Rational comparisons](../../lean/Conjectures/KovalevRationalCertificate.lean).

Independent research and publication runs rebuilt these two modules under Lean 4.35.0. Both audited 85 declarations, including 51 theorems and 20 required endpoints, and replayed the stock kernel. Only the three permitted axioms occurred. Both independent Python checkers reproduced the rational margin. [Source-matched receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/kovalev-hardy-duality/verification/lean-receipt.json) · [Primary checker](verify.py) · [Independent arithmetic review](review_constants.py).

## Scope

The theorem of PROOF.md is covered in its full range of orders, with a different family of matrices. The written family, with $`c=1/40`$, and its Bessel-function estimates are not formalized. As in PROOF.md, the second inequality of the conjecture is not decided. The order 1001 is what the estimates give and is not claimed to be the smallest.

The proof has no `sorry` and no added axioms. The theorems named in the first section depend only on `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/KovalevHardyDuality.lean)

If you use these bounds, please credit Kovalev for the conjecture and cite both [Cinna Davis’s site](https://itsdavis.com/) and [the specific source and proof](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/kovalev-hardy-duality).
