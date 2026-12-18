# Lean formalization of the plateaued Fourier rank bounds

The module formalizes all three theorems of the [written proof](PROOF.md) in full generality, with sharpness. It uses no `sorry`, custom axiom or `native_decide`. Every main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

[Lean source (entry point)](../../lean/Conjectures/PlateauedFourierRank.lean) and [supporting files](../../lean/Conjectures/PlateauedFourierRank/).

## Model

- The cube $`\mathbb F_2^n`$ is `Cube n := Fin n → ZMod 2`. The character $`\chi_x(v)=(-1)^{x\cdot v}`$ is `(-1) ^ (x ⬝ᵥ v).val` with Mathlib's dot product.
- A Boolean sign is an integer function with values $`\pm 1`$ (`IsBooleanSign`).
- `walsh f x` is the integer Walsh sum $`\sum_v f(v)(-1)^{x\cdot v}`$. `fourierCoeff f x` is the normalized rational coefficient $`2^{-n}`$ times that sum. `fourierSupport f` is the set where this coefficient is nonzero.
- Affine rank is `finrank (ZMod 2) (vectorSpan (ZMod 2) S)`, Mathlib's dimension of the direction of the affine span. Linear rank is `finrank (ZMod 2) (Submodule.span (ZMod 2) S)`.
- For bent functions, `walshF F u` is $`\sum_v (-1)^{F(v)+u\cdot v}`$, and `IsBent m F` says that every value has magnitude $`2^m`$ for $`F`$ on `Cube (2 * m)`. An affine family is `b + A` with `A` a `Submodule (ZMod 2) (Cube (2 * m) → ZMod 2)`.

## Main theorems

All names are in the namespace `PlateauedFourierRank`.

1. `affine_rank_add_le` proves theorem (a). Let $`f`$ be a Boolean sign on $`\mathbb F_2^n`$ and let $`Q=2^q`$ make every $`Q\widehat f(x)`$ an integer. Then for every frequency $`x`$ the affine rank of the support plus $`|Q\widehat f(x)|`$ is at most $`2Q-1`$. Taking $`x`$ with $`|Q\widehat f(x)|`$ maximal gives the stated bound with $`M`$. `linear_rank_le` proves the consequence that the linear rank is at most $`2Q-1`$.
2. `plateaued_affine_rank_le` and `plateaued_linear_rank_le` prove theorem (b). Suppose the Fourier support of a Boolean sign has exactly $`4^m`$ elements and all nonzero coefficients have equal magnitude. Then the affine rank is at most $`2^{m+1}-2`$ and the linear rank is at most $`2^{m+1}-1`$. `plateaued_sharp` gives, for every $`m`$, such a sign whose $`4^m`$ coefficients all have magnitude $`2^{-m}`$ and whose ranks are exactly $`2^{m+1}-2`$ and $`2^{m+1}-1`$. The witness is the selector sign of Section 1.
3. `bent_affine_dim_le` proves theorem (c). Suppose every member of an affine family `b + A` of Boolean functions on $`\mathbb F_2^{2m}`$ is bent. Then $`\dim A\le 2^{m+1}-1`$. `bent_affine_dim_sharp` gives, for every $`m`$, such a family with $`\dim A=2^{m+1}-1`$. The witness is the triangular Maiorana–McFarland family $`x\cdot y+B(y)+\sum_i x_iG_i(y_1,\ldots,y_{i-1})`$.

**Lean excerpt**

```lean
theorem affine_rank_add_le {n q : ℕ} (f : Cube n → ℤ) (hf : IsBooleanSign f)
    (hQ : ∀ x, ∃ m : ℤ, (2 : ℚ) ^ q * fourierCoeff f x = m) (x : Cube n) (m : ℤ)
    (hm : (2 : ℚ) ^ q * fourierCoeff f x = m) :
    finrank (ZMod 2) (vectorSpan (ZMod 2) (fourierSupport f)) + m.natAbs ≤ 2 * 2 ^ q - 1

theorem bent_affine_dim_le (m : ℕ) (b : Cube (2 * m) → ZMod 2)
    (A : Submodule (ZMod 2) (Cube (2 * m) → ZMod 2)) (hA : ∀ g ∈ A, IsBent m (b + g)) :
    finrank (ZMod 2) A ≤ 2 ^ (m + 1) - 1
```

## Structure of the proof

The core result is `mainStmt q`, a spectral form of theorem (a). Its frequencies range over an arbitrary finite $`\mathbb F_2`$-vector space $`G`$. A coefficient function `a : G → ℤ` satisfies `IsSign (2 ^ q) a` when $`\sum_x a_x(-1)^{\varphi(x)}=\pm 2^q`$ for every functional $`\varphi`$ on $`G`$. The proof follows the written argument:

- [Basic.lean](../../lean/Conjectures/PlateauedFourierRank/Basic.lean) covers Parseval, translation, twisting, pushforward and restriction of signs.
- [Selector.lean](../../lean/Conjectures/PlateauedFourierRank/Selector.lean) builds the recursive selector sign of Section 1.
- [Graph.lean](../../lean/Conjectures/PlateauedFourierRank/Graph.lean) and [Fibres.lean](../../lean/Conjectures/PlateauedFourierRank/Fibres.lean) cover the period spaces, the directed graph, terminal components, common directions $`T_C`$ and the character $`\lambda`$ of Sections 2–4.
- [Coset.lean](../../lean/Conjectures/PlateauedFourierRank/Coset.lean), [Tensor.lean](../../lean/Conjectures/PlateauedFourierRank/Tensor.lean) and [Assembly.lean](../../lean/Conjectures/PlateauedFourierRank/Assembly.lean) cover coset Parseval, the tensor-square count and formulas (6), (8) and (9) of Section 5.
- [HalfDenominator.lean](../../lean/Conjectures/PlateauedFourierRank/HalfDenominator.lean) builds the auxiliary sign of Section 6 and proves bound (10) from the induction hypothesis at $`Q/2`$.
- [Main.lean](../../lean/Conjectures/PlateauedFourierRank/Main.lean) gives the restriction step of Section 2 and the double induction on $`q`$ and on the dimension.
- [Concrete.lean](../../lean/Conjectures/PlateauedFourierRank/Concrete.lean), [Plateaued.lean](../../lean/Conjectures/PlateauedFourierRank/Plateaued.lean) and [Bent.lean](../../lean/Conjectures/PlateauedFourierRank/Bent.lean) transfer the result to Boolean functions on `Fin n → ZMod 2` and prove the corollaries and their sharpness.

## Coverage

The module covers theorems (a), (b) and (c) completely, including both sharpness constructions. The bent bound is also proved in a general form, `bent_dim_le_general`, for any finite $`\mathbb F_2`$-space and any scale $`2^m`$.

Section 7 also remarks that the specific recursive example of Khalyavin, Lobanov and Tarannikov attains the plateaued bound. That remark is not formalized. Sharpness is instead witnessed by the selector sign.

## Checks

Each file was compiled with `lake env lean -DwarningAsError=true` under the pinned toolchain. The modules were built with `lake build Conjectures.PlateauedFourierRank`. The entry file ends with `#print axioms` for each main theorem, and each prints `[propext, Classical.choice, Quot.sound]`.

The files set no linter options: `-DwarningAsError=true` passes with the default `unusedSectionVars` linter, and unused section variables are dropped with `omit … in`. The two auxiliary `Fintype` instances, `instFintypeDual` on `Module.Dual (ZMod 2) G` and `instFintypeQuot` on `G ⧸ W`, are `scoped` to the namespace `PlateauedFourierRank`, as are the instance fields of the `Selector` structure. They do not leak into other modules that import this one. These checks ran locally, not on homelab, and no independent review has been recorded.
