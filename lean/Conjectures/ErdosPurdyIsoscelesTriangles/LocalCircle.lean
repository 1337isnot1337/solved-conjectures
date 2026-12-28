import Conjectures.ErdosPurdyIsoscelesTriangles.Loss

/-!
# The loss of a circle

The number of uncounted triples of points of a circle, alone and together with its center, in
terms of the parameters on the unit circle.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

lemma circle_norm_eq {x y z : Circle} (hyz : y ≠ z) :
    ‖(x : ℂ) - y‖ = ‖(x : ℂ) - z‖ ↔ x ^ 2 = y * z := by
  have key : ∀ y : Circle, ‖(x : ℂ) - y‖ ^ 2 = 2 - 2 * ((x * y⁻¹ : Circle) : ℂ).re := by
    intro y
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, Circle.norm_coe, Circle.norm_coe, Circle.coe_mul,
      Circle.coe_inv_eq_conj]
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), key, key]
  constructor
  · intro h
    have hre : ((x * y⁻¹ : Circle) : ℂ).re = ((x * z⁻¹ : Circle) : ℂ).re := by linarith
    set u := x * y⁻¹ with hu
    set v := x * z⁻¹ with hv
    have h1 : ∀ w : Circle, (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := fun w => by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    have h2 : (u : ℂ).im ^ 2 = (v : ℂ).im ^ 2 := by
      have := h1 u; have := h1 v; rw [hre] at *; nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · have : u = v := Circle.coe_injective (Complex.ext hre h3)
      exact absurd (inv_injective (mul_left_cancel this)) hyz
    · have : u = v⁻¹ := by
        refine Circle.coe_injective (Complex.ext ?_ ?_)
        · rw [Circle.coe_inv_eq_conj, Complex.conj_re]; exact hre
        · rw [Circle.coe_inv_eq_conj, Complex.conj_im]; exact h3
      rw [hu, hv, mul_inv, inv_inv, mul_inv_eq_iff_eq_mul] at this
      rw [sq]; nth_rewrite 1 [this]
      calc x⁻¹ * z * y * x = y * z * (x⁻¹ * x) := by ac_rfl
        _ = y * z := by rw [inv_mul_cancel, mul_one]
  · intro h
    have : x * y⁻¹ = (x * z⁻¹)⁻¹ := by
      rw [mul_inv, inv_inv, mul_inv_eq_iff_eq_mul, mul_assoc, mul_comm z y, ← h, sq,
        inv_mul_cancel_left]
    rw [this, Circle.coe_inv_eq_conj, Complex.conj_re]

/-- Ordered isosceles triples of parameters. -/
lemma sum_iso (X : Finset Circle) :
    ((∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (x ^ 2 = y * z ∨ y ^ 2 = x * z ∨ z ^ 2 = x * y) then 1 else 0 : ℕ) : ℤ) =
      3 * ((∑ x ∈ X, rr X x : ℕ) : ℤ) - 2 * (EE X : ℤ) := by
  set f : Circle → Circle → Circle → ℕ := fun x y z =>
    if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ^ 2 = y * z then 1 else 0 with hf
  set g : Circle → Circle → Circle → ℕ := fun x y z =>
    if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ^ 2 = y * z ∧ y ^ 2 = x * z then 1 else 0 with hg
  have hAB : ∀ x y z : Circle, x ^ 2 = y * z → y ^ 2 = x * z → z ^ 2 = x * y := by
    intro x y z h1 h2
    have h3 : x * y * z ^ 2 = x * y * (x * y) := by
      calc x * y * z ^ 2 = (y * z) * (x * z) := by rw [sq]; ac_rfl
        _ = x ^ 2 * y ^ 2 := by rw [h1, h2]
        _ = x * y * (x * y) := by rw [sq, sq]; ac_rfl
    exact mul_left_cancel h3
  have hpt : ∀ x y z : Circle, (if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (x ^ 2 = y * z ∨ y ^ 2 = x * z ∨ z ^ 2 = x * y) then 1 else 0) + 2 * g x y z =
      f x y z + f y x z + f z x y := by
    intro x y z
    simp only [hf, hg]
    by_cases h1 : x = y
    · simp [h1]
    by_cases h2 : x = z
    · simp [h2]
    by_cases h3 : y = z
    · simp [h3]
    have h1' : ¬ y = x := Ne.symm h1
    have h2' : ¬ z = x := Ne.symm h2
    have h3' : ¬ z = y := Ne.symm h3
    by_cases a : x ^ 2 = y * z <;> by_cases b : y ^ 2 = x * z <;> by_cases c : z ^ 2 = x * y
    · simp [*]
    · exact absurd (hAB x y z a b) c
    · exact absurd (by rw [mul_comm]; exact hAB z x y (by rw [c]) (by rw [a, mul_comm])) b
    · simp [*]
    · exact absurd (hAB y z x (by rw [b, mul_comm]) (by rw [c, mul_comm])) a
    · simp [*]
    · simp [*]
    · simp [*]
  have hF : ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, f x y z = ∑ x ∈ X, rr X x := by
    refine sum_congr rfl fun x _ => ?_
    rw [rr, card_filter]
    refine sum_congr rfl fun y _ => ?_
    have e : ∀ z, f x y z = if z = x ^ 2 * y⁻¹ then (if y ^ 2 ≠ x ^ 2 then 1 else 0) else 0 := by
      intro z
      simp only [hf]
      by_cases hz : z = x ^ 2 * y⁻¹
      · have hz' : x ^ 2 = y * z := by rw [hz, mul_comm, inv_mul_cancel_right]
        rw [ite_eq_left hz]
        by_cases hy : y ^ 2 = x ^ 2
        · rw [ite_eq_right (not_not.2 hy), ite_eq_right]
          rintro ⟨-, -, h3, -⟩
          rw [hz', sq] at hy
          exact h3 (mul_left_cancel hy)
        · rw [ite_eq_left hy, ite_eq_left]
          have hxy : x ≠ y := by rintro rfl; exact hy rfl
          refine ⟨hxy, ?_, ?_, hz'⟩
          · rintro rfl; rw [sq] at hz'; exact hxy (mul_right_cancel hz')
          · rintro rfl; exact hy (by rw [hz', sq])
      · rw [ite_eq_right hz, ite_eq_right]
        rintro ⟨-, -, -, h⟩
        exact hz (by rw [h, mul_comm y z, mul_inv_cancel_right])
    rw [sum_congr rfl fun z _ => e z, sum_ite_eq']
    by_cases h1 : x ^ 2 * y⁻¹ ∈ X <;> by_cases h2 : y ^ 2 = x ^ 2 <;> simp [h1, h2]
  have hG : ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, g x y z = EE X := by
    rw [EE, card_filter, sum_product]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have e : ∀ z, g x y z = if z = x ^ 2 * y⁻¹ then (if x ≠ y ∧ x ^ 3 = y ^ 3 then 1 else 0)
        else 0 := by
      intro z
      simp only [hg]
      by_cases hz : z = x ^ 2 * y⁻¹
      · have hz' : x ^ 2 = y * z := by rw [hz, mul_comm, inv_mul_cancel_right]
        rw [ite_eq_left hz]
        by_cases hy : x ≠ y ∧ x ^ 3 = y ^ 3
        · rw [ite_eq_left hy, ite_eq_left]
          obtain ⟨hxy, h3⟩ := hy
          have h4 : y ^ 2 = x * z := by
            refine mul_left_cancel (a := y) ?_
            calc y * y ^ 2 = y ^ 3 := (pow_succ' y 2).symm
              _ = x * x ^ 2 := by rw [← h3, pow_succ']
              _ = y * (x * z) := by rw [hz']; ac_rfl
          refine ⟨hxy, ?_, ?_, hz', h4⟩
          · rintro rfl; rw [sq] at hz'; exact hxy (mul_right_cancel hz')
          · rintro rfl; rw [sq] at h4; exact hxy (mul_right_cancel h4).symm
        · rw [ite_eq_right hy, ite_eq_right]
          rintro ⟨h1, -, -, h2, h3⟩
          refine hy ⟨h1, ?_⟩
          rw [pow_succ', pow_succ' y, h2, h3]; ac_rfl
      · rw [ite_eq_right hz, ite_eq_right]
        rintro ⟨-, -, -, h, -⟩
        exact hz (by rw [h, mul_comm y z, mul_inv_cancel_right])
    rw [sum_congr rfl fun z _ => e z, sum_ite_eq']
    by_cases h1 : x ^ 2 * y⁻¹ ∈ X <;> by_cases h2 : x = y <;> by_cases h3 : x ^ 3 = y ^ 3 <;>
      simp [h1, h2, h3]
  have hF2 : ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, f y x z = ∑ x ∈ X, rr X x := by rw [sum_comm]; exact hF
  have hF3 : ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, f z x y = ∑ x ∈ X, rr X x := by
    rw [← hF]
    calc _ = ∑ x ∈ X, ∑ z ∈ X, ∑ y ∈ X, f z x y := sum_congr rfl fun x _ => sum_comm
      _ = _ := sum_comm
  have htot : (∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (x ^ 2 = y * z ∨ y ^ 2 = x * z ∨ z ^ 2 = x * y) then 1 else 0) + 2 * EE X =
      3 * ∑ x ∈ X, rr X x := by
    have e : (∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        (x ^ 2 = y * z ∨ y ^ 2 = x * z ∨ z ^ 2 = x * y) then 1 else 0) +
        2 * ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, g x y z =
        ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, f x y z + ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, f y x z +
          ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, f z x y := by
      simp only [mul_sum, ← sum_add_distrib, hpt]
    rw [hG, hF, hF2, hF3] at e
    rw [e]; ring
  zify at htot ⊢
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma onCirc_not_collinear {P : Submodule ℝ E} {o x y z : E} {ρ : ℝ} (hx : OnCirc o P ρ x)
    (hy : OnCirc o P ρ y) (hz : OnCirc o P ρ z) (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) :
    ¬ Collinear ℝ (({x, y, z} : Finset E) : Set E) := by
  intro hc
  have hc' := collinear_iff_finrank_le_one.1 hc
  have h4 := two_le_finrank_dir (X := {x, y, z})
    (by rw [Finset.card_eq_three.2 ⟨x, y, z, h1, h2, h3, rfl⟩]) ⟨o, ρ, fun w hw => by
      simp only [mem_insert, mem_singleton] at hw
      rw [dist_eq_norm]
      rcases hw with rfl | rfl | rfl
      · exact hx.2
      · exact hy.2
      · exact hz.2⟩
  rw [dir] at h4
  omega

/-- The loss of a circular set, in terms of its parameters. -/
lemma nc_circle {φ : ℂ →ₗᵢ[ℝ] E} {P : Submodule ℝ E} (hφ : ∀ z, φ z ∈ P) (b : Prop) (o : E)
    {ρ : ℝ} (hρ : 0 < ρ) (X : Finset Circle) :
    (nc b (X.image (cpt φ o ρ)) (X.image (cpt φ o ρ)) (X.image (cpt φ o ρ)) : ℤ) =
      6 * ((#X).choose 3 : ℤ) - (3 * ((∑ x ∈ X, rr X x : ℕ) : ℤ) - 2 * (EE X : ℤ)) := by
  have hinj := cpt_injective φ o hρ
  have h1 := ordCnt_add_nc b (X.image (cpt φ o ρ))
  rw [card_image_of_injective _ hinj] at h1
  have h2 : ordCnt b (X.image (cpt φ o ρ)) = ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X,
      if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (x ^ 2 = y * z ∨ y ^ 2 = x * z ∨ z ^ 2 = x * y)
        then 1 else 0 := by
    rw [ordCnt_eq_sum]
    simp only [sum_image fun a _ b _ h => hinj h]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    have hiff : Tri b (cpt φ o ρ x) (cpt φ o ρ y) (cpt φ o ρ z) ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        (x ^ 2 = y * z ∨ y ^ 2 = x * z ∨ z ^ 2 = x * y) := by
      by_cases hd : x ≠ y ∧ x ≠ z ∧ y ≠ z
      · obtain ⟨h3, h4, h5⟩ := hd
        have h3' := hinj.ne h3
        have h4' := hinj.ne h4
        have h5' := hinj.ne h5
        have hnc := onCirc_not_collinear (cpt_onCirc hφ o hρ x) (cpt_onCirc hφ o hρ y)
          (cpt_onCirc hφ o hρ z) h3' h4' h5'
        have hiso : HasEqualSides ({cpt φ o ρ x, cpt φ o ρ y, cpt φ o ρ z} : Finset E) ↔
            (x ^ 2 = y * z ∨ y ^ 2 = x * z ∨ z ^ 2 = x * y) := by
          rw [hasEqualSides_iff h3' h4' h5']
          simp only [dist_cpt φ o hρ, mul_right_inj' hρ.ne']
          rw [circle_norm_eq h5, circle_norm_eq h4, circle_norm_eq h3]
        constructor
        · intro h; exact ⟨h3, h4, h5, hiso.1 h.2.2.2.1⟩
        · intro h; exact ⟨h3', h4', h5', hiso.2 h.2.2.2, Or.inr hnc⟩
      · constructor
        · intro h
          exact absurd ⟨fun e => h.1 (by rw [e]), fun e => h.2.1 (by rw [e]),
            fun e => h.2.2.1 (by rw [e])⟩ hd
        · intro h; exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hd
    simp only [hiff]
  rw [h2, sum_iso] at h1
  linarith

/-- With the center only antipodal pairs are lost, and none if midpoint triples count. -/
lemma nt_center {φ : ℂ →ₗᵢ[ℝ] E} {P : Submodule ℝ E} (hφ : ∀ z, φ z ∈ P) (b : Prop) (o : E)
    {ρ : ℝ} (hρ : 0 < ρ) (x y : Circle) :
    Nt b o (cpt φ o ρ x) (cpt φ o ρ y) ↔ ¬ b ∧ y = -x := by
  have hinj := cpt_injective φ o hρ
  have hne : ∀ z, o ≠ cpt φ o ρ z := fun z => ((cpt_onCirc hφ o hρ z).ne_center hρ).symm
  have hd : ∀ z, dist o (cpt φ o ρ z) = ρ := fun z => by
    rw [dist_comm, dist_eq_norm, (cpt_onCirc hφ o hρ z).2]
  constructor
  · intro h
    have hxy : x ≠ y := fun e => h.2.2.1 (by rw [e])
    have hs := (hasEqualSides_iff h.1 h.2.1 h.2.2.1).2 (Or.inl (by rw [hd, hd]))
    have h1 : ¬ (b ∨ ¬ Collinear ℝ
        (({o, cpt φ o ρ x, cpt φ o ρ y} : Finset E) : Set E)) := fun h2 =>
      h.2.2.2 ⟨h.1, h.2.1, h.2.2.1, hs, h2⟩
    rw [not_or, not_not] at h1
    refine ⟨h1.1, ?_⟩
    have hset : ((({o, cpt φ o ρ x, cpt φ o ρ y} : Finset E)) : Set E) =
      {o, cpt φ o ρ x, cpt φ o ρ y} := by simp
    have hc := h1.2
    rw [hset, collinear_iff_of_mem (p₀ := o) (by simp)] at hc
    obtain ⟨d, hd'⟩ := hc
    obtain ⟨r, hr⟩ := hd' _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    obtain ⟨s, hs'⟩ := hd' (cpt φ o ρ y) (by simp)
    have e1 : cpt φ o ρ x - o = r • d := by rw [hr]; simp
    have e2 : cpt φ o ρ y - o = s • d := by rw [hs']; simp
    have n1 := (cpt_onCirc hφ o hρ x).2
    have n2 := (cpt_onCirc hφ o hρ y).2
    rw [e1, norm_smul, Real.norm_eq_abs] at n1
    rw [e2, norm_smul, Real.norm_eq_abs] at n2
    have hd0 : ‖d‖ ≠ 0 := by rintro h3; rw [h3, mul_zero] at n1; exact hρ.ne n1
    have h4 : |r| = |s| := mul_right_cancel₀ hd0 (n1.trans n2.symm)
    rcases abs_eq_abs.1 h4 with h5 | h5
    · exact absurd (by rw [hr, hs', h5]) h.2.2.1
    · have h6 : φ (y : ℂ) = φ (((-x : Circle)) : ℂ) := by
        refine smul_right_injective E hρ.ne' ?_
        change ρ • φ (y : ℂ) = ρ • φ (((-x : Circle)) : ℂ)
        rw [Circle.coe_neg, map_neg, smul_neg, ← cpt_sub, ← cpt_sub, e1, e2, h5, neg_smul,
          neg_neg]
      exact Circle.coe_injective (φ.injective h6)
  · rintro ⟨hb, rfl⟩
    have hxy : cpt φ o ρ x ≠ cpt φ o ρ (-x) := hinj.ne (neg_ne x).symm
    refine ⟨hne _, hne _, hxy, fun h => ?_⟩
    rcases h.2.2.2.2 with h1 | h1
    · exact hb h1
    · refine h1 ?_
      have hset : ((({o, cpt φ o ρ x, cpt φ o ρ (-x)} : Finset E)) : Set E) =
        {o, cpt φ o ρ x, cpt φ o ρ (-x)} := by simp
      rw [hset, collinear_iff_of_mem (p₀ := o) (by simp)]
      refine ⟨φ (x : ℂ), fun q hq => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨ρ, by rw [cpt, vadd_eq_add, add_comm]⟩
      · exact ⟨-ρ, by rw [cpt, vadd_eq_add, add_comm, Circle.coe_neg, map_neg, smul_neg,
          neg_smul]⟩

/-- With the center, exactly the antipodal pairs are lost, unless midpoint triples count. -/
lemma nc_circle_center {φ : ℂ →ₗᵢ[ℝ] E} {P : Submodule ℝ E} (hφ : ∀ z, φ z ∈ P) (b : Prop) (o : E)
    {ρ : ℝ} (hρ : 0 < ρ) (X : Finset Circle) :
    nc b {o} (X.image (cpt φ o ρ)) (X.image (cpt φ o ρ)) = if b then 0 else ap X := by
  have hinj := cpt_injective φ o hρ
  have hNt := nt_center hφ b o hρ
  simp only [nc, sum_singleton, sum_image fun a _ b _ h => hinj h, hNt]
  by_cases hb : b
  · simp [hb]
  · simp only [hb, not_false_eq_true, true_and, ite_false]
    rw [ap, card_filter]
    exact sum_congr rfl fun x _ => sum_ite_eq' _ _ _

/-- The circle loss with the center present, for the two conventions. -/
noncomputable def BB (b : Prop) (c : ℕ) : ℤ := if b then B c else B₀ c

/-- The circle lemma. -/
theorem circle_loss {P : Submodule ℝ E} (hP : Module.finrank ℝ P = 2) (b : Prop) {o : E} {ρ : ℝ}
    (hρ : 0 < ρ) {C : Finset E} (hC : ∀ x ∈ C, OnCirc o P ρ x) :
    6 * B #C ≤ nc b C C C ∧ (8 ≤ #C → 6 * BB b #C ≤ nc b C C C + 3 * nc b {o} C C) := by
  obtain ⟨φ, h1, h2⟩ := exists_plane_iso hP
  obtain ⟨X, rfl⟩ : ∃ X : Finset Circle, X.image (cpt φ o ρ) = C := by
    refine ⟨C.preimage (cpt φ o ρ) (cpt_injective φ o hρ).injOn, ?_⟩
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hx
      obtain ⟨z, rfl⟩ := exists_cpt h2 hρ (hC x hx)
      exact ⟨z, hx, rfl⟩
  rw [nc_circle h1 b o hρ, nc_circle_center h1 b o hρ,
    card_image_of_injective _ (cpt_injective φ o hρ)]
  have h3 := circle_upper X
  refine ⟨by unfold B; linarith, fun h8 => ?_⟩
  by_cases hb : b
  · simp only [BB, hb, ite_true]; unfold B; push_cast at h3 ⊢; linarith
  · simp only [BB, hb, ite_false]
    unfold B₀ B
    split_ifs with h6
    · by_cases hanti : ∃ x ∈ X, -x ∈ X
      · obtain ⟨x, hx, hx'⟩ := hanti
        have : 2 ≤ ap X := by
          have h4 : #({x, -x} : Finset Circle) = 2 := card_pair (neg_ne x).symm
          rw [← h4]
          refine card_le_card fun y hy => ?_
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact mem_filter.2 ⟨hx, hx'⟩
          · exact mem_filter.2 ⟨hx', by rwa [neg_neg]⟩
        have h5 : (2 : ℤ) ≤ ap X := by exact_mod_cast this
        linarith
      · push Not at hanti
        have h4 := circle_no_antipode h8 h6 hanti
        -- parity: both sides are multiples of six
        have h5 : (6 : ℤ) ∣ 3 * ((∑ x ∈ X, rr X x : ℕ) : ℤ) - 2 * (EE X : ℤ) := by
          have h6 := nc_circle h1 b o hρ X
          have h7 := cnt_add_nc b (X.image (cpt φ o ρ))
          rw [card_image_of_injective _ (cpt_injective φ o hρ), h6] at h7
          exact ⟨cnt b (X.image (cpt φ o ρ)), by linarith⟩
        have h9 : (0 : ℤ) ≤ ap X := Nat.cast_nonneg _
        omega
    · have h9 : (0 : ℤ) ≤ ap X := Nat.cast_nonneg _
      linarith

/-- Extremal circular sets of every size on every circle. -/
theorem exists_circle_set {P : Submodule ℝ E} (hP : Module.finrank ℝ P = 2) (b : Prop) (o : E)
    {ρ : ℝ} (hρ : 0 < ρ) (c : ℕ) : ∃ C : Finset E, #C = c ∧ (∀ x ∈ C, OnCirc o P ρ x) ∧
      (nc b C C C : ℤ) ≤ 6 * B c ∧ (nc b C C C : ℤ) + 3 * nc b {o} C C ≤ 6 * BB b c := by
  obtain ⟨φ, h1, _⟩ := exists_plane_iso hP
  obtain ⟨X, hX, h3, h4⟩ := exists_circular c
  refine ⟨X.image (cpt φ o ρ), by rw [card_image_of_injective _ (cpt_injective φ o hρ), hX],
    fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨z, _, rfl⟩ := mem_image.1 hx
    exact cpt_onCirc h1 o hρ z
  · rw [nc_circle h1 b o hρ, hX]; unfold B; linarith
  · rw [nc_circle h1 b o hρ, nc_circle_center h1 b o hρ, hX]
    by_cases hb : b
    · simp only [BB, hb, ite_true]; unfold B; push_cast at h3 ⊢; linarith
    · simp only [BB, hb, ite_false]
      unfold B₀ B
      split_ifs at h4 ⊢ <;> linarith

end ErdosPurdyIsoscelesTriangles
