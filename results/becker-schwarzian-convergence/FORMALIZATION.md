# Lean formalization of the answer to Becker's question

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3743) with Claude Opus 5.6.

The theorem of the [written proof](PROOF.md) is completely formalized, including the quasiconformal extensions of the functions $`f_n`$. No published theorem is assumed. The main statements are in the [main Lean file](../../lean/Conjectures/BeckerSchwarzianConvergence.lean), in the namespace `BeckerSchwarzianConvergence`.

**Lean excerpt**

```lean
theorem becker_counterexample :
    IsSigma limitMap ∧ (∀ n, IsSigma (approximant n)) ∧
    (∀ n : ℕ, 1 ≤ n → schwarzianDist (approximant n) limitMap ≤
      ENNReal.ofReal (8 * Real.pi ^ 2 / (n : ℝ) ^ 2)) ∧
    ENNReal.ofReal (2 / Real.pi) ≤
      liminf (fun n => preSchwarzianDist (approximant n) limitMap) atTop ∧
    ∀ n, ∃ F : ℂ → ℂ, Set.EqOn F (approximant n) exterior ∧
      IsQuasiconformal dist F ∧ IsQuasiconformal chordal (OnePoint.map F)
```

## What is proved

- `becker_counterexample` is the theorem for the explicit functions $`f=2/U`$ and $`f_n=2\alpha_n/(e^{\alpha_nU}-1)`$. They belong to $`\Sigma`$, the first supremum is at most $`8\pi^2/n^2`$ for $`n\ge1`$, and the lower limit of the second supremum is at least $`2/\pi`$. Every $`f_n`$ is the restriction to $`|z|\gt1`$ of a quasiconformal map of the plane. With $`\infty\mapsto\infty`$ this map is also quasiconformal on the sphere.
- `becker_question_negative` says that the implication in the question fails, even if every $`f_n`$ is required to have a quasiconformal extension to the sphere that fixes $`\infty`$.
- `limitMap_laurent_zero` and `approximant_laurent_zero` say that the constant Laurent coefficient is $`0`$ for $`f`$ and $`-\alpha_n`$ for $`f_n`$.
- `schwarzian_approximant_sub` is the identity $`S_{f_n}-S_f=-\tfrac12\alpha_n^2U'^2`$, and `schwarzianDist_le` is the slightly stronger bound $`8\pi^2/(n^2+4\pi^2)`$.
- `tendsto_weighted_preSchwarzian_testPoint` is the limit $`2/\pi`$ of the weighted difference at the points $`x_n=\coth(n/2)`$.
- `limitMap_image` is the first remark. The image of $`|z|\gt1`$ under $`f`$ is the set of all $`w`$ outside the two closed discs $`|w\pm2i/\pi|\le2/\pi`$.
- `limitMap_no_quasiconformal_extension_plane` and `limitMap_no_quasiconformal_extension_sphere` say that $`f`$ has no quasiconformal extension. The proof is direct. The function $`f`$ tends to 0 at both 1 and $`-1`$, so a continuous extension is not injective.

## Definitions

- `IsSigma f` means that $`f`$ is holomorphic and injective in $`|z|\gt1`$ and that there are coefficients $`b_k`$ with $`f(z)-z=\sum_{k\ge0}b_kz^{-k}`$ for all $`|z|\gt1`$.
- `preSchwarzian` is $`f''/f'`$ and `schwarzian` is $`(f''/f')'-\tfrac12(f''/f')^2`$, with the complex derivative of Mathlib.
- `schwarzianDist` and `preSchwarzianDist` are the two weighted suprema over $`|z|\gt1`$. Their values lie in $`[0,\infty]`$.
- `IsQuasiconformal d F` is the metric definition of quasiconformality. The map $`F`$ is a homeomorphism, and its linear dilatation is bounded by one finite constant at all points. The linear dilatation at $`x`$ is

```math
\limsup_{r\to0+}\frac{\sup_{d(a,x)=r}d(F(a),F(x))}{\inf_{d(b,x)=r}d(F(b),F(x))}.
```

- The plane has the Euclidean distance. The sphere is the one-point compactification `OnePoint ℂ` with the chordal distance `chordal`.

The metric definition is a standard one. Its equivalence with the analytic and geometric definitions is a known theorem that Mathlib does not contain, and it is neither used nor proved here.

## Differences from the written proof

The extension is the one of the written proof, given by a formula. On the logarithms $`\zeta=x+iy`$ of $`(z+1)/(z-1)`$ it uses the piecewise affine map $`x+iy\mapsto x+iy+n\,h(y)`$ with $`h(y)=0`$ for $`|y|\le\pi/2`$, $`h(y)=(y-\pi/2)/\pi`$ for $`\pi/2\le y\le3\pi/2`$ and $`h(y+2\pi)=h(y)+1`$. The dilatation is bounded directly at every point. This includes the unit circle, the points $`\pm1`$ and $`\infty`$. So the removability of the unit circle and the theory of quasicircles are not needed.

The index $`n=0`$ is allowed where the statement holds for it.

## What is not covered

- The second remark (Ahlfors' theorem and its consequence for the known positive result) and the third remark (the theorem of Astala and Gehring) are not formalized. The known positive result is not formalized either.

## Files

- [Main theorems and the limit function](../../lean/Conjectures/BeckerSchwarzianConvergence.lean)
- [Functions, derivatives and the class of univalent functions](../../lean/Conjectures/BeckerSchwarzianConvergence/Basic.lean)
- [The two weighted distances](../../lean/Conjectures/BeckerSchwarzianConvergence/Distances.lean)
- [Quasiconformal maps of the plane and the sphere](../../lean/Conjectures/BeckerSchwarzianConvergence/Quasiconformal.lean)
- [The extensions](../../lean/Conjectures/BeckerSchwarzianConvergence/Extension.lean)

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
