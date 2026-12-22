import Conjectures.KMMPath

/-!
# Spectral inclusion below the two thresholds

For a real point at distance at least one half from the original spectrum,
the perturbed operator is tested against the sign of the original one. For an
off-diagonal perturbation the cross terms between the two signs cancel.
-/

namespace KMM

open Complex ContinuousLinearMap Set
open scoped InnerProductSpace NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A V : H →L[ℂ] H} {S₀ S₁ : Set ℝ} {D : ℝ}

/-- Test vectors `J x`, with `J` an involution, detect invertibility. -/
theorem not_mem_of_test {B J : H →L[ℂ] H} {z c : ℝ} (hc : 0 < c) (hJ : J*J = 1)
    (h : ∀ x, c*‖x‖^2 ≤ (⟪J (B x-z • x), x⟫_ℂ).re) : z ∉ spectrum ℝ B := by
  rw [spectrum.notMem_iff]
  have hu : IsUnit (J*(B-algebraMap ℝ (H →L[ℂ] H) z)) := by
    refine isUnit_of_forall_le_norm_inner_map _ (c := ⟨c, hc.le⟩) hc fun x => ?_
    refine le_trans ?_ (re_le_norm _)
    have := h x
    simp only [Algebra.algebraMap_eq_smul_one]
    calc
      ‖x‖^2*c = c*‖x‖^2 := mul_comm _ _
      _ ≤ _ := this
  have hJu : IsUnit J := ⟨⟨J, J, hJ, hJ⟩, rfl⟩
  have e : algebraMap ℝ (H →L[ℂ] H) z-B = -(J*(J*(B-algebraMap ℝ (H →L[ℂ] H) z))) := by
    rw [← mul_assoc, hJ, one_mul, neg_sub]
  rw [e]
  exact (hJu.mul hu).neg

section

variable {z : ℝ} (hA : IsSelfAdjoint A) (hz : ∀ s ∈ spectrum ℝ A, 1/2 ≤ |s-z|)
include hA hz

omit [CompleteSpace H] hA in
/-- Functions that are constant on each side of a gap are continuous. -/
theorem side_continuous {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ContinuousOn (glue (Iic z) f g) (spectrum ℝ A) := by
  have h : spectrum ℝ A ⊆ Iic (z-1/2) ∪ Ici (z+1/2) := fun s hs => by
    rcases le_abs.mp (hz s hs) with h | h
    · exact Or.inr (by simp only [mem_Ici]; linarith)
    · exact Or.inl (by simp only [mem_Iic]; linarith)
  refine (ContinuousOn.union_of_isClosed (hf.continuousOn.congr fun s hs => glue_mem ?_)
    (hg.continuousOn.congr fun s hs => glue_not_mem ?_) isClosed_Iic isClosed_Ici).mono h
  · simp only [mem_Iic] at hs ⊢; linarith
  · simp only [mem_Iic, mem_Ici, not_le] at hs ⊢; linarith

/-- The two sides of the point, as operators. -/
theorem side_square :
    cfc (glue (Iic z) (fun _ => -1) (fun _ => 1)) A*cfc (glue (Iic z) (fun _ => -1) (fun _ => 1)) A
      = 1 := by
  have h := side_continuous hz (f := fun _ => -1) (g := fun _ => 1) (by fun_prop) (by fun_prop)
  rw [← cfc_mul _ _ A h h, ← cfc_const_one ℝ A hA]
  refine cfc_congr fun s _ => ?_
  by_cases hs : s ∈ Iic z
  · simp [glue_mem hs]
  · simp [glue_not_mem hs]

theorem side_form (x : H) :
    (⟪cfc (glue (Iic z) (fun _ => -1) (fun _ => 1)) A (A x-z • x), x⟫_ℂ).re =
      form (cfc (fun s => |s-z|) A) x := by
  have h := side_continuous hz (f := fun _ => -1) (g := fun _ => 1) (by fun_prop) (by fun_prop)
  rw [← shift_eq hA, cfc_apply_mul h (by fun_prop)]
  refine form_congr (fun s hs => ?_) x
  by_cases hs' : s ∈ Iic z
  · simp only [glue_mem hs']
    rw [abs_of_nonpos (by simpa using hs')]; ring
  · simp only [glue_not_mem hs']
    rw [abs_of_pos (by simpa using hs')]; ring

end

/-- Norm less than one half gives the inclusion with no block condition. -/
theorem inclusion_generic (hA : IsSelfAdjoint A) {v : ℝ} (hv : v < 1/2)
    (hV : ∀ x, ‖V x‖ ≤ v*‖x‖) : Inclusion A V := by
  intro t ht z hz
  by_contra hcon
  push Not at hcon
  set J := cfc (glue (Iic z) (fun _ => -1) (fun _ => 1)) A with hJ
  have hJJ : J*J = 1 := side_square hA hcon
  have hJn (x : H) : ‖J x‖ = ‖x‖ := by
    have h : ‖J x‖^2 = ‖x‖^2 := by
      have e : ⟪J x, J x⟫_ℂ = ⟪x, x⟫_ℂ := by
        rw [← sa_inner (sa _ _)]; exact congr(⟪$hJJ x, x⟫_ℂ)
      have := congr(($e).re)
      simpa [← ofReal_pow] using this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  refine not_mem_of_test (c := 1/2-v) (J := J) (by linarith) hJJ (fun x => ?_) hz
  have e : J ((A+t • V) x-z • x) = J (A x-z • x)+t • J (V x) := by
    rw [← map_smul_of_tower, ← map_add]; congr 1; simp; abel
  rw [e, inner_add_left, add_re, side_form hA hcon, inner_smul_left_eq_smul, real_smul,
    re_ofReal_mul]
  have h1 : 1/2*‖x‖^2 ≤ form (cfc (fun s => |s-z|) A) x := by
    rw [← form_const hA]
    exact form_mono (by fun_prop) (by fun_prop) hcon x
  have h2 : |(⟪J (V x), x⟫_ℂ).re| ≤ v*‖x‖^2 := by
    refine (abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hJn]; nlinarith [hV x, norm_nonneg x]
  have h3 : -(v*‖x‖^2) ≤ t*(⟪J (V x), x⟫_ℂ).re := by
    have h4 : |t*(⟪J (V x), x⟫_ℂ).re| ≤ v*‖x‖^2 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans h2
    linarith [neg_abs_le (t*(⟪J (V x), x⟫_ℂ).re)]
  linarith

/-- A positive two-by-two form with its margin. -/
theorem block_pos {a b v X Y : ℝ} (_hv0 : 0 ≤ v) (hv : v^2 < 3/4) (ha : 1/2 ≤ a) (hb : 1/2 ≤ b)
    (hab : 3/2 ≤ a ∨ 3/2 ≤ b) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (3/4-v^2)/2*(X^2+Y^2) ≤ a*X^2+b*Y^2-2*v*X*Y := by
  have gen : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y →
      (3/4-v^2)/2*(X^2+Y^2) ≤ 1/2*X^2+3/2*Y^2-2*v*X*Y := by
    intro X Y hX hY
    set e := (3/4-v^2)/2 with he
    have he0 : 0 < e := by simp only [he]; linarith
    have he1 : e ≤ 3/8 := by simp only [he]; nlinarith [sq_nonneg v]
    have hp : 0 < 1/2-e := by linarith
    have key : 0 ≤ (1/2-e)*((1/2-e)*X^2+(3/2-e)*Y^2-2*v*X*Y) := by
      have : (1/2-e)*((1/2-e)*X^2+(3/2-e)*Y^2-2*v*X*Y) =
          ((1/2-e)*X-v*Y)^2+((1/2-e)*(3/2-e)-v^2)*Y^2 := by ring
      rw [this]
      have h2 : 0 ≤ (1/2-e)*(3/2-e)-v^2 := by simp only [he]; nlinarith [sq_nonneg (3/4-v^2)]
      positivity
    linarith [nonneg_of_mul_nonneg_right key hp]
  rcases hab with h | h
  · have := gen Y X hY hX; nlinarith [sq_nonneg X, sq_nonneg Y]
  · have := gen X Y hX hY; nlinarith [sq_nonneg X, sq_nonneg Y]

/-- The inclusion at the larger threshold for off-diagonal perturbations. -/
theorem inclusion_off (hS : Split A S₀ S₁ D) {v : ℝ} (hv0 : 0 ≤ v) (hv : v^2 < 3/4)
    (hV : ∀ x, ‖V x‖ ≤ v*‖x‖) (hVa : IsSelfAdjoint V)
    (ho : ∀ x, copart A S₁ (V x) = V (part A S₁ x))
    (ho' : ∀ x, part A S₁ (V x) = V (copart A S₁ x)) : Inclusion A V := by
  have hA := hS.selfAdjoint
  intro t ht z hz
  by_contra hcon
  push Not at hcon
  -- one side of the point, with a chosen sign
  let L := cfc (glue (Iic z) (fun _ => 1) (fun _ => 0)) A
  let R := cfc (glue (Iic z) (fun _ => 0) (fun _ => 1)) A
  have hl := side_continuous hcon (f := fun _ => 1) (g := fun _ => 0) (by fun_prop) (by fun_prop)
  have hr := side_continuous hcon (f := fun _ => 0) (g := fun _ => 1) (by fun_prop) (by fun_prop)
  have h10 := hS.glue_continuous (f := fun _ => 1) (g := fun _ => 0) (by fun_prop) (by fun_prop)
  have h01 := hS.glue_continuous (f := fun _ => 0) (g := fun _ => 1) (by fun_prop) (by fun_prop)
  set J := cfc (glue (Iic z) (fun _ => -1) (fun _ => 1)) A with hJ
  have hJJ : J*J = 1 := side_square hA hcon
  have LR (x : H) : L x+R x = x := by
    have : L+R = 1 := by
      simp only [L, R]
      rw [← cfc_add A _ _ hl hr, ← cfc_const_one ℝ A hA]
      refine cfc_congr fun s _ => ?_
      by_cases hs : s ∈ Iic z
      · simp [glue_mem hs]
      · simp [glue_not_mem hs]
    exact congr($this x)
  have JLR (x : H) : J x = R x-L x := by
    have : J = R-L := by
      simp only [J, L, R]
      rw [← cfc_sub _ _ A hr hl]
      refine cfc_congr fun s _ => ?_
      by_cases hs : s ∈ Iic z
      · simp [glue_mem hs]
      · simp [glue_not_mem hs]
    rw [this]; rfl
  have diag (u : H) : |form V u| ≤ 2*v*‖copart A S₁ u‖*‖part A S₁ u‖ := by
    have e : form V u = 2*(⟪V (copart A S₁ u), part A S₁ u⟫_ℂ).re := by
      have hu := part_add_copart hS u
      have o1 : ⟪V (part A S₁ u), part A S₁ u⟫_ℂ = 0 := by
        rw [← ho, ← sa_inner (show IsSelfAdjoint (part A S₁) from sa _ _)]
        rw [part, copart, cfc_apply_mul h10 h01, cfc_congr (g := fun _ => 0)]
        · simp
        · exact hS.cases (fun s hs => by simp [glue_not_mem (hS.not_mem hs)])
            fun s hs => by simp [glue_mem hs]
      have o2 : ⟪V (copart A S₁ u), copart A S₁ u⟫_ℂ = 0 := by
        rw [← ho', ← sa_inner (show IsSelfAdjoint (copart A S₁) from sa _ _)]
        rw [part, copart, cfc_apply_mul h01 h10, cfc_congr (g := fun _ => 0)]
        · simp
        · exact hS.cases (fun s hs => by simp [glue_not_mem (hS.not_mem hs)])
            fun s hs => by simp [glue_mem hs]
      have o3 : (⟪V (part A S₁ u), copart A S₁ u⟫_ℂ).re =
          (⟪V (copart A S₁ u), part A S₁ u⟫_ℂ).re := sa_pair hVa _ _
      conv_lhs => rw [form, ← hu]
      simp only [map_add, inner_add_left, inner_add_right, add_re, o1, o2, o3, zero_re]
      ring
    rw [e, abs_mul, abs_two]
    have := (abs_re_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) (V (copart A S₁ u)) (part A S₁ u))
    nlinarith [hV (copart A S₁ u), norm_nonneg (part A S₁ u)]
  -- lower bounds on a side
  have side (B : Set ℝ) (hB : B = Iic z ∨ B = (Iic z)ᶜ) (g : ℝ → ℝ)
      (hgc : ContinuousOn g (spectrum ℝ A)) (hg1 : ∀ s ∈ B, g s = 1) (hg0 : ∀ s ∉ B, g s = 0)
      (x : H) : (3/4-v^2)/2*‖cfc g A x‖^2 ≤
        form (cfc (fun s => |s-z| * g s) A) x-|form V (cfc g A x)| := by
    have near : (∀ s ∈ spectrum ℝ A, s ∈ B → s ∈ S₀ → 3/2 ≤ |s-z|) ∨
        (∀ s ∈ spectrum ℝ A, s ∈ B → s ∈ S₁ → 3/2 ≤ |s-z|) := by
      by_contra h
      push Not at h
      obtain ⟨⟨s, hs, hsB, hs0, hs1⟩, u, hu, huB, hu0, hu1⟩ := h
      have g1 := hS.gap s hs0 u hu0
      have g2 := hS.one_lt
      have g3 := hcon s hs
      have g4 := hcon u hu
      have : |s-u| < 1 := by
        rcases hB with rfl | rfl
        · simp only [mem_Iic] at hsB huB
          rw [abs_of_nonpos (by linarith)] at hs1 g3
          rw [abs_of_nonpos (by linarith)] at hu1 g4
          rw [abs_lt]; constructor <;> linarith
        · simp only [mem_compl_iff, mem_Iic, not_le] at hsB huB
          rw [abs_of_nonneg (by linarith)] at hs1 g3
          rw [abs_of_nonneg (by linarith)] at hu1 g4
          rw [abs_lt]; constructor <;> linarith
      linarith
    obtain ⟨a, b, ha, hb, hab, hsa, hsb⟩ : ∃ a b : ℝ, 1/2 ≤ a ∧ 1/2 ≤ b ∧ (3/2 ≤ a ∨ 3/2 ≤ b) ∧
        (∀ s ∈ spectrum ℝ A, s ∈ B → s ∈ S₀ → a ≤ |s-z|) ∧
        (∀ s ∈ spectrum ℝ A, s ∈ B → s ∈ S₁ → b ≤ |s-z|) := by
      rcases near with h | h
      · exact ⟨3/2, 1/2, by norm_num, le_rfl, Or.inl le_rfl, h, fun s hs _ _ => hcon s hs⟩
      · exact ⟨1/2, 3/2, le_rfl, by norm_num, Or.inr le_rfl, fun s hs _ _ => hcon s hs, h⟩
    set u := cfc g A x with hu
    have e0 : ‖copart A S₁ u‖^2 = form (cfc (fun s => glue S₁ (fun _ => 0) (fun _ => 1) s*g s) A) x := by
      rw [hu, copart, cfc_apply_mul h01 hgc, norm_cfc_sq (by fun_prop)]
      refine form_congr (fun s _ => ?_) x
      by_cases h1 : s ∈ B <;> by_cases h2 : s ∈ S₁ <;>
        simp [hg1, hg0, h1, h2, glue_mem, glue_not_mem]
    have e1 : ‖part A S₁ u‖^2 = form (cfc (fun s => glue S₁ (fun _ => 1) (fun _ => 0) s*g s) A) x := by
      rw [hu, part, cfc_apply_mul h10 hgc, norm_cfc_sq (by fun_prop)]
      refine form_congr (fun s _ => ?_) x
      by_cases h1 : s ∈ B <;> by_cases h2 : s ∈ S₁ <;>
        simp [hg1, hg0, h1, h2, glue_mem, glue_not_mem]
    have low : a*‖copart A S₁ u‖^2+b*‖part A S₁ u‖^2 ≤ form (cfc (fun s => |s-z| * g s) A) x := by
      rw [e0, e1, ← form_cfc_smul _ (by fun_prop), ← form_cfc_smul _ (by fun_prop),
        ← form_cfc_add (by fun_prop) (by fun_prop)]
      refine form_mono (by fun_prop) (by fun_prop) (fun s hs => ?_) x
      by_cases h1 : s ∈ B
      · rcases hS.cover hs with h2 | h2
        · simpa [glue_not_mem (hS.not_mem h2), hg1 s h1] using hsa s hs h1 h2
        · simpa [glue_mem h2, hg1 s h1] using hsb s hs h1 h2
      · simp [hg0 s h1]
    have := block_pos hv0 hv ha hb hab (norm_nonneg (copart A S₁ u)) (norm_nonneg (part A S₁ u))
    rw [norm_split hS] at this
    linarith [diag u]
  have hc0 : 0 < (3/4-v^2)/2 := by linarith
  refine not_mem_of_test (c := (3/4-v^2)/2) (J := J) hc0 hJJ (fun x => ?_) hz
  have e : J ((A+t • V) x-z • x) = J (A x-z • x)+t • J (V x) := by
    rw [← map_smul_of_tower, ← map_add]; congr 1; simp; abel
  rw [e, inner_add_left, add_re, side_form hA hcon, inner_smul_left_eq_smul, real_smul,
    re_ofReal_mul]
  have e1 : (⟪J (V x), x⟫_ℂ).re = form V (R x)-form V (L x) := by
    rw [sa_inner (sa _ _)]
    change (⟪V x, J x⟫_ℂ).re = _
    have hx := LR x
    have o : (⟪V (L x), R x⟫_ℂ).re = (⟪V (R x), L x⟫_ℂ).re := sa_pair hVa _ _
    have hVx : V x = V (L x)+V (R x) := by rw [← map_add, hx]
    rw [JLR, hVx]
    simp only [inner_add_left, inner_sub_right, add_re, sub_re, form]
    linarith
  have hL := side (Iic z) (Or.inl rfl) _ hl (fun s hs => glue_mem hs) (fun s hs => glue_not_mem hs) x
  have hR := side (Iic z)ᶜ (Or.inr rfl) _ hr (fun s hs => glue_not_mem hs)
    (fun s hs => glue_mem (not_not.mp hs)) x
  have e2 : form (cfc (fun s => |s-z| * glue (Iic z) (fun _ => 1) (fun _ => 0) s) A) x+
      form (cfc (fun s => |s-z| * glue (Iic z) (fun _ => 0) (fun _ => 1) s) A) x =
      form (cfc (fun s => |s-z|) A) x := by
    rw [← form_cfc_add (by fun_prop) (by fun_prop)]
    refine form_congr (fun s _ => ?_) x
    by_cases h1 : s ∈ Iic z
    · simp [glue_mem h1]
    · simp [glue_not_mem h1]
  have e3 : ‖L x‖^2+‖R x‖^2 = ‖x‖^2 := by
    have f1 : ‖L x‖^2 = form L x := by
      simp only [L]
      rw [norm_cfc_sq hl]
      refine form_congr (fun s _ => ?_) x
      by_cases h1 : s ∈ Iic z
      · simp [glue_mem h1]
      · simp [glue_not_mem h1]
    have f2 : ‖R x‖^2 = form R x := by
      simp only [R]
      rw [norm_cfc_sq hr]
      refine form_congr (fun s _ => ?_) x
      by_cases h1 : s ∈ Iic z
      · simp [glue_mem h1]
      · simp [glue_not_mem h1]
    rw [f1, f2, ← form_add, form, show (L+R) x = x from LR x]
    simp [← ofReal_pow]
  have h3 : -(|form V (R x)|+|form V (L x)|) ≤ t*(form V (R x)-form V (L x)) := by
    have h4 : |t*(form V (R x)-form V (L x))| ≤ |form V (R x)|+|form V (L x)| := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (abs_sub _ _)
    linarith [neg_abs_le (t*(form V (R x)-form V (L x)))]
  rw [e1]
  change (3/4-v^2)/2*‖L x‖^2 ≤ _-|form V (L x)| at hL
  change (3/4-v^2)/2*‖R x‖^2 ≤ _-|form V (R x)| at hR
  nlinarith

end KMM
