import Conjectures.QuadraticTriplicateRadicalTest.FourTwo
import Conjectures.QuadraticTriplicateRadicalTest.Density

/-!
# An instance with `m = 3`: the cube on `GF(64)`

`GF(64)` is modelled as `F4 × F4 × F4`, the element `(a, b, c)` standing for `a + b t + c t^2`
with `t^3 = t + 1`. The map `x ↦ x · x^2` is quadratic (proved from the bilinearity of the
multiplication) and three-to-one on nonzero inputs (checked by `decide +kernel`), so it satisfies
`Triplicate` with `m = 3`. Multiplication by the scalar `w ∈ F4` is an order-three symmetry.
Hence the hypotheses of the `m ≥ 3` theorems (`radical_test_tfae`, `local_criterion`) are
satisfiable: condition 4 holds, and every fibre has at least 20 compatible neighbours, more than
`19 Q / 192 - 1`.
-/

set_option linter.unusedSectionVars false

namespace QuadraticTriplicateRadicalTest

open Finset Conjectures.QuadraticTriplicate F4

/-- The model of `GF(64)`. -/
abbrev G64 := F4 × F4 × F4

/-- Multiplication in `F4[t] / (t^3 + t + 1)`. -/
def mul64 (x y : G64) : G64 :=
  (x.1 * y.1 + (x.2.1 * y.2.2 + x.2.2 * y.2.1),
   x.1 * y.2.1 + x.2.1 * y.1 + (x.2.1 * y.2.2 + x.2.2 * y.2.1) + x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1 + x.2.2 * y.2.2)

/-- The cube map `x ↦ x · x^2`. -/
def cube64 (x : G64) : G64 := mul64 x (mul64 x x)

/-- Multiplication by `w` in every coordinate. -/
def J64 : G64 →+ G64 :=
  AddMonoidHom.prodMap (AddMonoidHom.mulLeft w)
    (AddMonoidHom.prodMap (AddMonoidHom.mulLeft w) (AddMonoidHom.mulLeft w))

lemma mul64_add_left (x y z : G64) : mul64 (x + y) z = mul64 x z + mul64 y z := by
  ext <;> simp only [mul64, Prod.fst_add, Prod.snd_add] <;> ring

lemma mul64_add_right (x y z : G64) : mul64 x (y + z) = mul64 x y + mul64 x z := by
  ext <;> simp only [mul64, Prod.fst_add, Prod.snd_add] <;> ring

lemma mul64_comm (x y : G64) : mul64 x y = mul64 y x := by
  ext <;> simp only [mul64] <;> ring

/-- Squaring is additive. -/
lemma sq64_add (x y : G64) : mul64 (x + y) (x + y) = mul64 x x + mul64 y y := by
  rw [mul64_add_left, mul64_add_right, mul64_add_right, mul64_comm y x]
  c2

lemma polar_cube64 (x z : G64) :
    polar cube64 x z = mul64 x (mul64 z z) + mul64 z (mul64 x x) := by
  unfold polar cube64
  rw [sq64_add, mul64_add_left, mul64_add_right, mul64_add_right]
  c2

/-- **The cube on `GF(64)` is a quadratic triplicate function with `m = 3`.** -/
theorem cube64_triplicate : Triplicate cube64 3 := by
  refine ⟨fun x y z => ?_, ?_, ?_, ?_, ?_⟩
  · rw [polar_cube64, polar_cube64, polar_cube64, sq64_add, mul64_add_left, mul64_add_right]
    c2
  · decide +kernel
  · decide +kernel
  · simp [Fintype.card_prod, F4.card]
  · simp [Fintype.card_prod, F4.card]

theorem J64_rot : Rot J64 := by
  intro x
  revert x
  decide +kernel

theorem cube64_J64 : ∀ x, cube64 (J64 x) = cube64 x := by
  decide +kernel

/-- The cube on `GF(64)` has the order-three symmetry (condition 2). -/
theorem cube64_cond2 : Cond2 cube64 := ⟨J64, J64_rot, cube64_J64⟩

/-- The hypothesis of `cond4_imp_cond2` is satisfiable with `m = 3`. -/
theorem cube64_cond4 : Cond4 3 cube64 :=
  cube64_triplicate.cond3_imp_cond4 (by norm_num) (cube64_triplicate.cond2_imp_cond3 cube64_cond2)

/-- The hypothesis of `local_criterion` is satisfiable with `m = 3`: every fibre of the cube
on `GF(64)` has more than `19 Q / 192 - 1` compatible neighbours. -/
theorem cube64_many_nbrs {u : ZMod 3 → G64} (hu : IsFibre cube64 u) :
    19 * 4 ^ 3 < 192 * ((nbrs cube64 u).card + 1) := by
  have hboth := cube64_triplicate.bothProperties_of_symm J64_rot cube64_J64
  have h1 := RadTest.card_nbrs_of_both cube64_triplicate hboth hu
  have h2 := cube64_triplicate.card_T
  omega

/-- The cube on `GF(64)` has a fibre. -/
theorem cube64_exists_fibre : ∃ u : ZMod 3 → G64, IsFibre cube64 u := by
  have hx : cube64 (1, 0, 0) ∈ T cube64 := cube64_triplicate.map_mem_T (by decide)
  obtain ⟨u, hu, -⟩ := cube64_triplicate.exists_isFibre hx
  exact ⟨u, hu⟩

end QuadraticTriplicateRadicalTest
