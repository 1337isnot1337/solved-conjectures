import Conjectures.ErdosPurdyTriangleShapes.Columns
import Conjectures.ErdosPurdyTriangleShapes.Exception

/-!
# The isosceles construction

Two unit circles carry consecutive levels, with one point more or one point less when `|J| = 3`,
and the third circle carries one path.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace Real

set_option linter.unusedSectionVars false

/-- The chord angle of a shape. -/
noncomputable def alphaOf (u : ℝ) : Real.Angle := (Real.arccos u : ℝ)

lemma cos_alphaOf {u : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ 1) : (alphaOf u).cos = u := by
  unfold alphaOf; rw [Real.Angle.cos_coe, Real.cos_arccos h1 h2]

/-- The other two chord angles of a shape. -/
noncomputable def betaOf (u : ℝ) : Real.Angle := (Real.arccos (2 * u / (1 + u)) : ℝ)

/-- The angle between consecutive levels. -/
noncomputable def deltaOf (u : ℝ) : Real.Angle := (Real.arccos (-(1 + u) / 2) : ℝ)

lemma angs_of {α : Real.Angle} (h1 : -1 / 3 < α.cos) (h2 : α.cos < 1) (h3 : α.cos ≠ 0) :
    Angs α (betaOf α.cos) (deltaOf α.cos) where
  lo := h1
  hi := h2
  ne := h3
  beta := by
    have h4 : 0 < 1 + α.cos := by linarith
    unfold betaOf
    rw [Real.Angle.cos_coe, Real.cos_arccos]
    · rw [le_div_iff₀ h4]; linarith
    · rw [div_le_iff₀ h4]; linarith
  delta := by
    unfold deltaOf
    rw [Real.Angle.cos_coe, Real.cos_arccos] <;> linarith

section

variable {α β Δ : Real.Angle} (ha : Angs α β Δ) (hl : 0 < addOrderOf α)
include ha hl

lemma Angs.two_alpha : 2 • α ≠ 0 :=
  two_nsmul_ne ha.hi.ne (by have := ha.lo; intro h; rw [h] at this; norm_num at this)

lemma Angs.two_beta : 2 • β ≠ 0 := ha.beta_free hl 2 two_pos

lemma Angs.three_delta : 3 • Δ ≠ 0 := fun h => by
  have := ha.delta_free hl 3 (by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, natCast_zsmul, h]; exact zero_mem _)
  norm_num at this

end

/-- The angle sets of the construction with `f` levels and `z` points on the third circle. -/
noncomputable def winF (α β Δ : Real.Angle) [Fintype (lev qt α)] (f : ℕ) (J : ℤ) (z : ℕ) :
    Fin 3 → Finset Real.Angle :=
  ![cols (lev qt α) Δ (lens _ f 0), cols (lev qt α) Δ (lens _ f (sg J)), path β z]

lemma main_cast (α : Real.Angle) (F : Fin 3 → Finset Real.Angle) (c : ℕ) :
    (unevenMain α F c : ℤ) = #(F 0) * #(F 1) * #(F 2) + (#(F 0) - defect α (F 0)) * #(F 1) +
      (#(F 0) - defect qt (F 0)) * #(F 2) + (#(F 1) - defect α (F 1)) * #(F 0) +
      (#(F 1) - defect qt (F 1)) * #(F 2) + c * (#(F 0) + #(F 1)) := by
  have e : ∀ θ F, (sh θ F : ℤ) = #F - defect θ F := fun θ F => by
    have := sh_add_defect (G := Real.Angle) θ F; omega
  unfold unevenMain
  push_cast
  rw [e, e, e, e]

/-- The sizes and the count of the construction. -/
lemma win_data {α β Δ : Real.Angle} (ha : Angs α β Δ) (hl : 0 < addOrderOf α)
    [Fintype (lev qt α)] {f : ℕ} (hf : 3 ≤ f) {k J : ℤ}
    (hfk : (f * Fintype.card (lev qt α) : ℤ) = 4 * k) (hJ0 : J ≠ 0) (hJ : -3 ≤ J ∧ J ≤ 3)
    {z : ℕ} (hz : (z : ℤ) = 4 * k + J - sg J) :
    (∑ i, (#(winF α β Δ f J z i) : ℤ) = 12 * k + J) ∧
      base (4 * k) J + tt3 J - 4 * Fintype.card (lev qt α) ≤
        unevenTotal α β Δ (winF α β Δ f J z) := by
  have hs : -1 ≤ sg J ∧ sg J ≤ 1 := by unfold sg; split_ifs <;> omega
  obtain ⟨a1, a2, a3⟩ := lens_data (ha.delta_free hl) hf (s := 0) (by norm_num)
  obtain ⟨b1, b2, b3⟩ := lens_data (ha.delta_free hl) hf hs
  obtain ⟨c1, c2⟩ := path_data (ha.beta_free hl) z
  rw [hfk] at a1 a3 b1 b3
  set F := winF α β Δ f J z with hF
  change (#(F 0) : ℤ) = _ at a1
  change (#(F 1) : ℤ) = _ at b1
  change #(F 2) = _ at c1
  change (ctr Δ (F 0) : ℤ) = _ at a3
  change (ctr Δ (F 1) : ℤ) = _ at b3
  change defect β (F 2) ≤ 1 at c2
  have q0 : (defect α (F 0) : ℤ) ≤ |0| := a2 ⟨α, a_mem qt α⟩
  have p0 : (defect qt (F 0) : ℤ) ≤ |0| := a2 ⟨qt, q_mem qt α⟩
  have q1 : (defect α (F 1) : ℤ) ≤ |sg J| := b2 ⟨α, a_mem qt α⟩
  have p1 : (defect qt (F 1) : ℤ) ≤ |sg J| := b2 ⟨qt, q_mem qt α⟩
  have hsh := sh_add_defect β (F 2)
  have hL : 0 < Fintype.card (lev qt α) := Fintype.card_pos
  have hk : 0 < k := by
    have : (0 : ℤ) < f * Fintype.card (lev qt α) := by positivity
    omega
  have a1' : (#(F 0) : ℤ) = 4 * k := by linarith
  have c1' : (#(F 2) : ℤ) = 4 * k + J - sg J := by rw [c1, hz]
  refine ⟨by rw [Fin.sum_univ_three, a1', b1, c1']; ring, ?_⟩
  unfold unevenTotal
  rw [Fin.sum_univ_three]
  push_cast
  rw [main_cast, a3, b3]
  rw [abs_zero] at q0 p0
  have x0 : (0 : ℤ) ≤ #(F 0) := Nat.cast_nonneg _
  have y0 : (0 : ℤ) ≤ #(F 1) := Nat.cast_nonneg _
  have z0 : (0 : ℤ) ≤ #(F 2) := Nat.cast_nonneg _
  have e1 := mul_le_mul_of_nonneg_right q0 y0
  have e2 := mul_le_mul_of_nonneg_right p0 z0
  have e3 := mul_le_mul_of_nonneg_right q1 x0
  have e4 := mul_le_mul_of_nonneg_right p1 z0
  have e5 : ((#(F 2) : ℤ) - 1) * (#(F 0) + #(F 1)) ≤ sh β (F 2) * (#(F 0) + #(F 1)) :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have key : base (4 * k) J + tt3 J - 4 * Fintype.card (lev qt α) ≤
      #(F 0) * #(F 1) * #(F 2) + #(F 0) * #(F 1) + #(F 0) * #(F 2) + #(F 1) * #(F 0) -
        |sg J| * #(F 0) + #(F 1) * #(F 2) - |sg J| * #(F 2) +
        ((#(F 2) : ℤ) - 1) * (#(F 0) + #(F 1)) +
        (4 * k + 0 - 2 * Fintype.card (lev qt α) + (4 * k + sg J - 2 * Fintype.card (lev qt α))) := by
    rw [a1', b1, c1']
    refine le_of_eq ?_
    obtain ⟨j1, j2⟩ := hJ
    unfold base
    have : J = -3 ∨ J = -2 ∨ J = -1 ∨ J = 1 ∨ J = 2 ∨ J = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [sg, tt3] <;> ring
  have h3 : (0 : ℤ) ≤ ctr Δ (F 2) := Nat.cast_nonneg _
  linarith

/-- The isosceles target for the cosine `u`: squared base `2` and squared legs `2 / (1 - u)`. -/
def Target.Shape (τ : Target) (u : ℝ) : Prop :=
  ∃ g f : ℝ, 0 < g ∧ 0 < f ∧ f ^ 2 / g ^ 2 = 1 - u ∧
    ((τ.a = g ∧ τ.b = g ∧ τ.c = f) ∨ (τ.a = f ∧ τ.b = g ∧ τ.c = g))

lemma exists_shape {u : ℝ} (h1 : -1 < u) (h2 : u < 1) :
    ∃ τ : Target, τ.L = Set.Ioi 0 ∧ τ.Shape u := by
  have hf : 0 < √(1 - u) := Real.sqrt_pos.2 (by linarith)
  have hsq : √(1 - u) ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have h3 : √(1 - u) < 2 := by nlinarith
  rcases le_total (√(1 - u)) 1 with h | h
  · exact ⟨⟨Set.Ioi 0, √(1 - u), 1, 1, hf, h, le_rfl, by linarith, fun _ ht => ht⟩, rfl,
      1, √(1 - u), one_pos, hf, by rw [hsq]; simp, Or.inr ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨⟨Set.Ioi 0, 1, 1, √(1 - u), one_pos, le_rfl, h, by linarith, fun _ ht => ht⟩, rfl,
      1, √(1 - u), one_pos, hf, by rw [hsq]; simp, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- The radius of the third circle. -/
noncomputable def thirdR (u : ℝ) : ℝ := √((1 + u) / (1 - u))

lemma cosOf_thirdR {u : ℝ} (h1 : -1 < u) (h2 : u < 1) :
    0 < thirdR u ∧ cosOf 1 (thirdR u) = u := by
  have h3 : 0 < (1 + u) / (1 - u) := div_pos (by linarith) (by linarith)
  refine ⟨Real.sqrt_pos.2 h3, ?_⟩
  unfold cosOf thirdR
  have h4 : 1 - u ≠ 0 := by linarith
  rw [Real.sq_sqrt h3.le, one_pow]
  have h5 : 1 + (1 + u) / (1 - u) = 2 / (1 - u) := by field_simp; ring
  rw [h5]; field_simp; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The construction reaches the exceptional count. -/
theorem exists_exceptional (hE : Module.finrank ℝ E = 2 * 3) {α : Real.Angle}
    (ha : Angs α (betaOf α.cos) (deltaOf α.cos)) (hl : 0 < addOrderOf α) {f : ℕ} (hf : 3 ≤ f)
    {k J : ℤ} (hfk : (f * Nat.card (lev qt α) : ℤ) = 4 * k) (hJ0 : J ≠ 0) (hJ : -3 ≤ J ∧ J ≤ 3)
    {n : ℕ} (hn : (n : ℤ) = 12 * k + J) {τ : Target} (hL : τ.L = Set.Ioi 0)
    (hτ : τ.Shape α.cos) : ∃ S : Finset E, #S = n ∧
      base (4 * k) J + tt3 J - 4 * Nat.card (lev qt α) ≤ τ.N S := by
  have := Angs.lev_finite hl
  have := Fintype.ofFinite (lev qt α)
  rw [Nat.card_eq_fintype_card] at hfk ⊢
  obtain ⟨P, φ, hc⟩ := exists_circles hE
  have hu1 : -1 < α.cos := by have := ha.lo; linarith
  obtain ⟨r1, r2⟩ := cosOf_thirdR hu1 ha.hi
  have h := hc ![1, 1, thirdR α.cos] (by intro i; fin_cases i <;> simp [r1])
  have hk : 0 < k := by
    have : 0 < Fintype.card (lev qt α) := Fintype.card_pos
    have : (0 : ℤ) < f * Fintype.card (lev qt α) := by positivity
    omega
  have hsg : -1 ≤ sg J ∧ sg J ≤ 1 := by unfold sg; split_ifs <;> omega
  obtain ⟨d1, d2⟩ := win_data ha hl hf hfk hJ0 hJ (z := (4 * k + J - sg J).toNat) (by omega)
  refine ⟨conf φ 0 ![1, 1, thirdR α.cos] (winF α (betaOf α.cos) (deltaOf α.cos) f J
    (4 * k + J - sg J).toNat), ?_, ?_⟩
  · rw [h.card_conf]
    have : ((∑ i, #(winF α (betaOf α.cos) (deltaOf α.cos) f J (4 * k + J - sg J).toNat i) : ℕ) : ℤ)
        = n := by rw [hn, ← d1]; push_cast; rfl
    exact_mod_cast this
  · obtain ⟨g, f', hg, hf', hgf, hs⟩ := hτ
    have hQ := τ.isoClass (E := E) hL hs
    rw [hgf, ← r2] at hQ
    have h1 := uneven_eq (o := (0 : E)) h hQ r2.symm (by rw [r2]; exact ha.delta)
      (by rw [r2]; exact ha.beta) (ha.two_alpha hl) (ha.two_beta hl) (ha.three_delta hl)
      (winF α (betaOf α.cos) (deltaOf α.cos) f J (4 * k + J - sg J).toNat)
    rw [h1]
    exact d2

end ErdosPurdyTriangleShapes
