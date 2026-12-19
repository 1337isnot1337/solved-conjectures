# Lean formalization of Carlet's differential-support problem

All three theorems of the [written proof](PROOF.md) are formalized, with their equality cases. Theorem 1 and the Sidon lemma are in [`CarletAPNLinearStructures.lean`](../../lean/Conjectures/CarletAPNLinearStructures.lean). Theorems 2 and 3 are in [`CarletAPNLinearStructuresBounds.lean`](../../lean/Conjectures/CarletAPNLinearStructuresBounds.lean), which imports the first module. Every declaration is in the namespace `CarletAPNLinearStructures`.

## Definitions

* `V n` is `Fin n → ZMod 2`, the space $`\mathbb F_2^n`$. A map $`F`$ is a function `V n → V n`, so every map is covered.
* `IsAPN F` says that for every $`a\ne0`$ and every $`b`$ the set of $`x`$ with $`F(x+a)+F(x)=b`$ has at most two elements.
* `gamma F (a, b)` is $`1`$ when $`a\ne0`$ and $`b=F(x+a)+F(x)`$ for some $`x`$, and $`0`$ otherwise. This is $`\gamma_F`$, with values in `ZMod 2`.
* `IsLinearStructure f t` says that $`t\ne0`$ and that $`f(z+t)+f(z)`$ takes one value $`c\in\mathbb F_2`$ for every $`z`$. Both $`c=0`$ and $`c=1`$ are allowed.
* `IsSidon S` says that, for a finite set $`S`$ in a vector space over `ZMod 2`, the sum of two distinct elements determines the unordered pair. `pairSums S` is $`D=\{x+y: x,y\in S,\ x\ne y\}`$. `IsPeriod D t` says $`z\in D\iff z+t\in D`$ for every $`z`$.
* `changeCount F t` is $`L(t)=\#\{z:\gamma_F(z+t)\ne\gamma_F(z)\}`$.
* `dotV u v` is $`\sum_i u_iv_i`$. `walshComp F u v` is $`\sum_x(-1)^{u\cdot x+v\cdot F(x)}`$, an integer. `IsBent F v` says that `walshComp F u v ^ 2 = 2 ^ n` for every $`u`$, which is $`\lvert\sum_x(-1)^{u\cdot x+v\cdot F(x)}\rvert=\sqrt N`$ written with squares.
* `cube8` and `cube16` are $`x\mapsto x^3`$ on $`\mathbb F_8=\mathbb F_2[\alpha]/(\alpha^3+\alpha+1)`$ and on $`\mathbb F_{16}=\mathbb F_2[\alpha]/(\alpha^4+\alpha+1)`$. Each is written in coordinates for the basis $`1,\alpha,\alpha^2,\dots`$ through the explicit multiplication `mul8` or `mul16`.

## Theorem 1

`carlet_open_problem_1`: for every $`n`$ and every APN map $`F`$ on $`\mathbb F_2^n`$, $`\gamma_F`$ has a linear structure if and only if $`n=2`$. When $`n=2`$ it has exactly one.

**Lean excerpt**

```lean
theorem carlet_open_problem_1 {n : ℕ} (F : V n → V n) (hF : IsAPN F) :
    ((∃ t, IsLinearStructure (gamma F) t) ↔ n = 2) ∧
      (n = 2 → ∃! t, IsLinearStructure (gamma F) t)
```

The key lemma is `sidon_pairSums_no_period`. In any vector space $`W`$ over `ZMod 2`, if $`S`$ is a nonempty Sidon set and $`8`$ divides $`\lvert S\rvert`$, then $`D`$ has no nonzero translation period.

**Lean excerpt**

```lean
theorem sidon_pairSums_no_period {S : Finset W} (hS : IsSidon S) (hK : 8 ∣ S.card)
    (hne : S.Nonempty) {t : W} (ht : t ≠ 0) : ¬ IsPeriod (pairSums S) t
```

Its parts are `period_eq_sum`, the triple count through one vertex, and `sum_eq_zero_of_period`, which pairs all of $`D`$ under the translation. `graph_isSidon` shows that the graph of an APN map is Sidon, and `gamma_eq` that $`\gamma_F`$ is the indicator of $`D`$. `not_complement` excludes complementing shifts for every map. The written proof compares $`\lvert D\rvert`$ with $`N^2/2`$ here. The Lean proof instead shows that such a shift $`(a,b)`$ would make the derivative in direction $`a`$ surjective, although it takes equal values at $`x`$ and $`x+a`$. The cases $`n=0`$ and $`n=1`$ are included.

## Theorem 2

`theorem2`: let $`n=2m`$ with $`m\ge2`$, let $`F`$ be APN, and let $`E`$ be the set of nonzero masks whose components are not bent. Then

1. for every $`\beta\ne0`$ and every $`c`$ some $`v\in E`$ has $`\beta\cdot v\ne c`$, so $`E`$ lies in no affine hyperplane and therefore affinely spans $`\mathbb F_2^n`$;
2. $`\lvert E\rvert\ge2^m-1+m`$;
3. at most $`2^n-2^m-m`$ nonzero masks give bent components;
4. every affine hyperplane $`\{v:\beta\cdot v=c\}`$ with $`\beta\ne0`$ contains a mask that is zero or has a non-bent component.

**Lean excerpt**

```lean
theorem theorem2 {m : ℕ} (hm : 2 ≤ m) {F : V (2 * m) → V (2 * m)} (hF : IsAPN F) :
    (∀ β : V (2 * m), β ≠ 0 → ∀ c : ZMod 2, ∃ v, v ≠ 0 ∧ ¬ IsBent F v ∧ dotV β v ≠ c) ∧
    2 ^ m - 1 + m ≤ ((univ : Finset (V (2 * m))).filter (fun v => v ≠ 0 ∧ ¬ IsBent F v)).card ∧
    ((univ : Finset (V (2 * m))).filter (fun v => v ≠ 0 ∧ IsBent F v)).card ≤
      2 ^ (2 * m) - 2 ^ m - m ∧
    (∀ β : V (2 * m), β ≠ 0 → ∀ c : ZMod 2, ∃ v, dotV β v = c ∧ ¬ (v ≠ 0 ∧ IsBent F v))
```

The proof follows Section 2.

* `exists_nonbent_dot_one` gives linear spanning. If every non-bent mask were orthogonal to $`\beta`$, Fourier inversion (`sum_walshD_mul_chi`) would make $`(0,\beta)`$ a period of $`D`$, contrary to `sidon_pairSums_no_period`.
* `exists_nonbent_of_subgroup` is the vectorial bent bound. A subgroup of masks of order $`2^k`$ with $`k\ge m+1`$ contains a non-bent nonzero mask, by the integrality argument with the subgroup character sum `sum_subgroup_char`. Applied to $`\beta^\perp`$, it excludes affine hyperplanes that miss zero.
* `card_ge_of_span_of_hit` is the counting argument. It works with subgroups and their cosets as finite sets instead of quotient spaces. `exists_hyperplane` puts a proper subgroup into a linear hyperplane, so $`E`$ is contained in no proper subgroup.

Item 4 gives the statement that an affine subspace of bent masks has dimension at most $`n-2`$, since a larger one would contain an affine hyperplane.

`theorem2_cube_sharp`: the cube map of $`\mathbb F_{16}`$ is APN and has exactly $`2^4-2^2-2=10`$ bent masks. This is checked by `decide`.

## Theorem 3

`theorem3`: for $`n\ge3`$, every APN map $`F`$ and every nonzero $`t\in\mathbb F_2^n\times\mathbb F_2^n`$, $`L(t)\ge4\cdot2^n`$.

**Lean excerpt**

```lean
theorem theorem3 {n : ℕ} (hn : 3 ≤ n) {F : V n → V n} (hF : IsAPN F) {t : V n × V n}
    (ht : t ≠ 0) : 4 * 2 ^ n ≤ changeCount F t
```

It combines four cases, each a theorem with its own name.

* `theorem3_odd`, for odd $`n`$, and `theorem3_even_of_sum_eq_zero`, for even $`n`$ with $`\sum_xF(x)=0`$, follow Section 3.1. The general Sidon statements are `sidon_bound_odd` and `sidon_bound_even_zero`, and `vertex` gives equations (2) and (3). `sum_card_unc` gives identity (1). Rounding $`4N-6`$ up to $`4N`$ uses that $`L(t)`$ is divisible by four (`even_card_filter_notMem`) instead of the count of four-sets.
* `theorem3_vertical` is the vertical-shift argument of Section 3.2 for even $`n\ge4`$ with nonzero graph sum. It uses rows (`row_card_sum`, `rowUnc_props`) and the incidence bound (`vertex_vertical`).
* `theorem3_nonvertical` treats shifts with nonzero first coordinate by Walsh transforms. The identity (4) is `sum_T_identity`, and the pointwise bounds are `gfun_bounds`. The mask counts are `card_masks`.

`theorem3_vertical_six`: for even $`n\ge2`$, $`\sum_xF(x)=0`$ and a nonzero vertical shift, $`L(t)\ge6\cdot2^n`$. The written proof states this for $`n\ge4`$. The Lean hypothesis $`n\ge2`$ adds only the case $`n=2`$, where the statement holds vacuously: every APN map on $`\mathbb F_2^2`$ has $`\sum_xF(x)\ne0`$ (an exhaustive check of all 256 maps finds 192 APN maps, none with zero sum). `theorem3_of_odd_or_sum_eq_zero` is the Section 3.1 stage of Theorem 3 and is subsumed by `theorem3`.

`theorem3_cube_sharp`: the cube map of $`\mathbb F_8`$ is APN, every nonzero shift changes at least $`32=4\cdot8`$ entries, and every nonzero vertical shift $`(0,\beta)`$ changes exactly $`32`$. The equalities are checked by `decide`, and the lower bound is `theorem3_odd`.

## Coverage and checks

Theorems 1, 2 and 3 are formalized in full generality, together with the stated equality cases. The Lean statements quantify over all maps `V n → V n`. Affine spanning is stated in the equivalent hyperplane form, and bentness with squares. The finite checks are kernel `decide` computations on $`\mathbb F_8`$ and $`\mathbb F_{16}`$.

The first file imports only `Mathlib.LinearAlgebra.Dual.Lemmas`, `Mathlib.Algebra.Module.ZMod`, `Mathlib.Tactic.Module`, `Mathlib.Tactic.LinearCombination`, `Mathlib.Tactic.ReduceModChar` and `Mathlib.Algebra.Field.ZMod`. Both modules build with `lake build` under the package's 4.5 GB per-file limit. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for `carlet_open_problem_1`, `sidon_pairSums_no_period`, `theorem2`, `theorem2_cube_sharp`, `theorem3`, `theorem3_vertical_six` and `theorem3_cube_sharp`. Neither file contains `sorry`, a custom axiom or `native_decide`.
