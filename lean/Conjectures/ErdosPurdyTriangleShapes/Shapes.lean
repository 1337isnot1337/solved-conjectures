import Conjectures.ErdosPurdyTriangleShapes.Maxima

/-!
# The exceptional shapes

A target reaches the exceptional score exactly when it is the isosceles shape of an angle
`2 π i / (4 p)` with `1 ≤ i < (2 p / π) arccos (-1/3)` and `i ≠ p`.
-/

namespace ErdosPurdyTriangleShapes

open Finset
open scoped Classical Real

set_option linter.unusedSectionVars false

/-- The bound `(2 p / π) arccos (-1/3)` for the exceptional angles. -/
noncomputable def angleBound (p : ℕ) : ℝ := 2 * p / π * Real.arccos (-1 / 3)

/-- The admissible indices. -/
def Adm (p i : ℕ) : Prop := 1 ≤ i ∧ (i : ℝ) < angleBound p ∧ i ≠ p

/-- The squared radius of the third circle for the angle `2 π i / (4 p)`. -/
noncomputable def radiusSq (p i : ℕ) : ℝ :=
  (1 + Real.cos (2 * π * i / (4 * p))) / (1 - Real.cos (2 * π * i / (4 * p)))

/-- The squares of `a ≤ b ≤ c` are, up to scale and order, `2, 1 + t, 1 + t`. -/
def IsoscelesShape (t a b c : ℝ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ ∃ s : ℝ, 0 < s ∧
    ((a ^ 2 = s * 2 ∧ b ^ 2 = s * (1 + t) ∧ c ^ 2 = s * (1 + t)) ∨
      (a ^ 2 = s * (1 + t) ∧ b ^ 2 = s * (1 + t) ∧ c ^ 2 = s * 2))

lemma angP_cos (p i : ℕ) : (angP p i).cos = Real.cos (2 * π * i / (4 * p)) := by
  unfold angP; rw [Real.Angle.cos_coe]

lemma arccos_third_lt : Real.arccos (-1 / 3) < π := by
  refine lt_of_le_of_ne (Real.arccos_le_pi _) fun h => ?_
  rw [Real.arccos_eq_pi] at h; norm_num at h

lemma lt_angleBound {p : ℕ} (hp : 0 < p) (x : ℝ) :
    x < angleBound p ↔ 2 * π * x / (4 * p) < Real.arccos (-1 / 3) := by
  have hpi := Real.pi_pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  unfold angleBound
  rw [div_mul_eq_mul_div, lt_div_iff₀ hpi, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

lemma angleBound_lt {p : ℕ} (hp : 0 < p) : angleBound p < 2 * p := by
  have hpi := Real.pi_pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  unfold angleBound
  rw [div_mul_eq_mul_div, div_lt_iff₀ hpi]
  have := arccos_third_lt
  nlinarith

lemma lt_angleBound_self {p : ℕ} (hp : 0 < p) : (p : ℝ) < angleBound p := by
  rw [lt_angleBound hp]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : 2 * π * p / (4 * p) = Real.arccos 0 := by rw [Real.arccos_zero]; field_simp; norm_num
  rw [h1]
  exact Real.strictAntiOn_arccos (by norm_num) (by norm_num) (by norm_num)

/-- Below `2 p` the bound on the index is the bound `-1/3` on the cosine. -/
lemma cos_gt_iff {p i : ℕ} (hp : 0 < p) (hi : i < 2 * p) :
    -1 / 3 < (angP p i).cos ↔ (i : ℝ) < angleBound p := by
  have hpi := Real.pi_pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hi' : (i : ℝ) < 2 * p := by exact_mod_cast hi
  have h1 : 2 * π * i / (4 * p) ∈ Set.Icc 0 π := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [lt_angleBound hp, angP_cos]
  conv_lhs => rw [← Real.cos_arccos (show (-1 : ℝ) ≤ -1 / 3 by norm_num)
    (show (-1 / 3 : ℝ) ≤ 1 by norm_num)]
  exact Real.strictAntiOn_cos.lt_iff_gt ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ h1

lemma Adm.lt {p i : ℕ} (hp : 0 < p) (h : Adm p i) : i < 2 * p := by
  have := h.2.1.trans (angleBound_lt hp)
  exact_mod_cast this

lemma Adm.coprime {p i : ℕ} (hp : p.Prime) (h : Adm p i) : Nat.Coprime p i := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  rintro ⟨c, rfl⟩
  have h1 := h.lt hp.pos
  have h2 := h.1
  have h3 := h.2.2
  have : c < 2 := by
    by_contra hc
    have : p * 2 ≤ p * c := Nat.mul_le_mul_left _ (not_lt.1 hc)
    omega
  interval_cases c <;> omega

lemma Adm.cos_ne {p i : ℕ} (hp : 0 < p) (h : Adm p i) : (angP p i).cos < 1 ∧
    (angP p i).cos ≠ 0 := by
  have hpi := Real.pi_pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hi : (i : ℝ) < 2 * p := by exact_mod_cast h.lt hp
  have h0 : (0 : ℝ) < i := by exact_mod_cast h.1
  have h1 : 0 < 2 * π * i / (4 * p) := by positivity
  have h2 : 2 * π * i / (4 * p) < π := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  rw [angP_cos]
  refine ⟨?_, fun h3 => h.2.2 ?_⟩
  · rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h2.le h1
  · have h4 := Real.injOn_cos ⟨h1.le, h2.le⟩ ⟨by positivity, by linarith⟩
      (h3.trans Real.cos_pi_div_two.symm)
    have h5 : (i : ℝ) = p := by
      rw [div_eq_div_iff (by positivity) two_ne_zero] at h4
      have : π * ((i : ℝ) - p) = 0 := by linarith
      rcases mul_eq_zero.1 this with h6 | h6 <;> linarith
    exact_mod_cast h5

lemma Adm.angs {p i : ℕ} (hp : 0 < p) (h : Adm p i) :
    Angs (angP p i) (betaOf (angP p i).cos) (deltaOf (angP p i).cos) :=
  angs_of ((cos_gt_iff hp (h.lt hp)).2 h.2.1) (h.cos_ne hp).1 (h.cos_ne hp).2

/-- The bound on the index is not an integer. -/
lemma angleBound_ne {p : ℕ} (hp : 0 < p) (i : ℕ) : angleBound p ≠ i := by
  intro h
  have hpi := Real.pi_pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : 2 * π * i / (4 * p) = Real.arccos (-1 / 3) := by
    rw [← h]; unfold angleBound; field_simp; ring
  have h2 : (angP p i).cos = -1 / 3 := by
    rw [angP_cos, h1, Real.cos_arccos] <;> norm_num
  have h3 : (4 * p) • angP p i = 0 := by
    rw [angP_eq, smul_comm, ← step_order hp, addOrderOf_nsmul_eq_zero, smul_zero]
  have h4 := cosP_cos (angP p i) (4 * p)
  rw [nsmul_cos h3, mul_one, h2] at h4
  have h5 := cosP_integral (by omega) h4
  refine not_integral_rat (q := -2 / 3) (by norm_num) ?_
  convert h5 using 1
  push_cast; ring

/-! ### Shapes as pairs of ratios -/

lemma shape_iff {τ : Target} {p i : ℕ} (hp : 0 < p) (h : Adm p i) :
    τ.Shape (angP p i).cos ↔ IsoscelesShape (radiusSq p i) τ.a τ.b τ.c := by
  have hu := (h.cos_ne hp).1
  have hlo := (h.angs hp).lo
  have hv : 1 + radiusSq p i = 2 / (1 - (angP p i).cos) := by
    unfold radiusSq
    rw [← angP_cos]
    have : 1 - (angP p i).cos ≠ 0 := by linarith
    field_simp; ring
  have hpos : 0 < 1 - (angP p i).cos := by linarith
  unfold IsoscelesShape
  rw [hv]
  constructor
  · rintro ⟨g, f, hg, hf, hgf, hs⟩
    have hf2 : f ^ 2 = (1 - (angP p i).cos) * g ^ 2 := by
      rw [div_eq_iff (by positivity)] at hgf; exact hgf
    refine ⟨τ.pos, τ.hab, τ.hbc, g ^ 2 * (1 - (angP p i).cos) / 2, by positivity, ?_⟩
    rcases hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · right; rw [h1, h2, h3, hf2]; refine ⟨?_, ?_, ?_⟩ <;> field_simp
    · left; rw [h1, h2, h3, hf2]; refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · rintro ⟨ha, hab, hbc, s, hs, h1⟩
    have hb := ha.trans_le hab
    have hc := hb.trans_le hbc
    have red : ∀ {g f : ℝ}, 0 < g → f ^ 2 = s * 2 → g ^ 2 = s * (2 / (1 - (angP p i).cos)) →
        f ^ 2 / g ^ 2 = 1 - (angP p i).cos := fun hg e1 e2 => by rw [e1, e2]; field_simp
    rcases h1 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · exact ⟨τ.b, τ.a, hb, ha, red hb e1 e2, Or.inr ⟨rfl, rfl,
        (pow_left_inj₀ hc.le hb.le two_ne_zero).1 (e3.trans e2.symm)⟩⟩
    · exact ⟨τ.a, τ.c, ha, hc, red ha e3 e1, Or.inl ⟨rfl,
        (pow_left_inj₀ hb.le ha.le two_ne_zero).1 (e2.trans e1.symm), rfl⟩⟩

/-- The pair `(b / a, c / a)` of an isosceles shape. -/
noncomputable def ratios (u : ℝ) : ℝ × ℝ :=
  if 0 < u then (√(1 - u)⁻¹, √(1 - u)⁻¹) else (1, √(1 - u))

lemma Target.Shape.ratios {τ : Target} {u : ℝ} (h : τ.Shape u) :
    (τ.b / τ.a, τ.c / τ.a) = ratios u := by
  obtain ⟨g, f, hg, hf, hgf, hs⟩ := h
  have hab := τ.hab
  have hbc := τ.hbc
  have hsq : √(1 - u) = f / g := by
    rw [← hgf, ← div_pow, Real.sqrt_sq (by positivity)]
  have hsq' : √(1 - u)⁻¹ = g / f := by rw [Real.sqrt_inv, hsq, inv_div]
  unfold ErdosPurdyTriangleShapes.ratios
  rcases hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h2, h3] at hbc
    have : ¬ 0 < u := by
      have : 1 ≤ f ^ 2 / g ^ 2 := by
        rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ hg.le hbc 2
      linarith
    rw [ite_eq_right this, hsq, h1, h2, h3, div_self hg.ne']
  · rw [h1, h2] at hab
    split_ifs with h0
    · rw [hsq', h1, h2, h3]
    · have h4 : f ^ 2 / g ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ hf.le hab 2
      have h5 : f ^ 2 / g ^ 2 = 1 := by linarith
      have h6 : f = g := by
        rw [div_eq_one_iff_eq (by positivity)] at h5
        exact (pow_left_inj₀ hf.le hg.le two_ne_zero).1 h5
      rw [hsq, h1, h2, h3, h6, div_self hg.ne']

lemma ratios_inj {u v : ℝ} (hu : u < 1) (hv : v < 1) (h : ratios u = ratios v) : u = v := by
  have key : ∀ {x y : ℝ}, 0 < x → 0 < y → √x = √y → x = y := fun hx hy h =>
    (Real.sqrt_inj hx.le hy.le).1 h
  have hu' : 0 < 1 - u := by linarith
  have hv' : 0 < 1 - v := by linarith
  have one : ∀ {w : ℝ}, w < 1 → √(1 - w)⁻¹ = 1 → w = 0 := fun hw h => by
    rw [Real.sqrt_eq_one, inv_eq_one] at h; linarith
  unfold ratios at h
  split_ifs at h with h1 h2 h2
  · have := key (inv_pos.2 hu') (inv_pos.2 hv') (Prod.ext_iff.1 h).1
    linarith [inv_injective this]
  · exact absurd (one hu (Prod.ext_iff.1 h).1) h1.ne'
  · exact absurd (one hv (Prod.ext_iff.1 h).1.symm) h2.ne'
  · have := key hu' hv' (Prod.ext_iff.1 h).2; linarith

/-- The admissible angles have different cosines. -/
lemma cos_angP_inj {p i j : ℕ} (hp : 0 < p) (hi : Adm p i) (hj : Adm p j)
    (h : (angP p i).cos = (angP p j).cos) : i = j := by
  have hpi := Real.pi_pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have mem : ∀ {i : ℕ}, Adm p i → 2 * π * i / (4 * p) ∈ Set.Icc 0 π := fun {i} hi => by
    have h1 : (i : ℝ) < 2 * p := by exact_mod_cast hi.lt hp
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [angP_cos, angP_cos] at h
  have h1 := Real.injOn_cos (mem hi) (mem hj) h
  rw [div_left_inj' (by positivity)] at h1
  exact_mod_cast mul_left_cancel₀ (by positivity) h1

/-- The number of admissible indices. -/
lemma adm_card {p : ℕ} (hp : 0 < p) : {i | Adm p i}.ncard = ⌊angleBound p⌋₊ - 1 := by
  have hlt := lt_angleBound_self hp
  have h0 : 0 ≤ angleBound p := (Nat.cast_nonneg p).trans hlt.le
  have h1 : {i | Adm p i} = ((Icc 1 ⌊angleBound p⌋₊).erase p : Finset ℕ) := by
    ext i
    rw [mem_coe, mem_erase, mem_Icc, Nat.le_floor_iff h0]
    constructor
    · exact fun h => ⟨h.2.2, h.1, h.2.1.le⟩
    · exact fun h => ⟨h.2.1, lt_of_le_of_ne h.2.2 (angleBound_ne hp i).symm, h.1⟩
  rw [h1, Set.ncard_coe_finset, card_erase_of_mem, Nat.card_Icc, Nat.add_sub_cancel]
  exact mem_Icc.2 ⟨hp, (Nat.le_floor_iff h0).2 hlt.le⟩

/-! ### Structure of the sets reaching the exceptional score -/

/-- A set reaching the exceptional score lies on three circles with level groups of order `4 p`. -/
theorem exc_structure : ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (J : ℤ), (n : ℤ) = 12 * k + J → Exc k J →
    ∀ (τ : Target), τ.L = Set.Ioi 0 → ∀ S : Finset (Site (2 * 3)), #S = n →
      (τ.N S : ℤ) = excScore k J → ¬ τ.Equi ∧ ∃ P φ o ρ ρ' F, Uneven τ S P φ o ρ ρ' F ∧
        ∃ α : Real.Angle, Angs α (betaOf α.cos) (deltaOf α.cos) ∧ α.cos = cosOf ρ ρ' ∧
          α = alphaOf (cosOf ρ ρ') ∧
          Nat.card (lev qt α) = 4 * k.minFac ∧
          WinData α (betaOf α.cos) (deltaOf α.cos) F (4 * k.minFac) (4 * k) J := by
  obtain ⟨N1, hN1⟩ := similarity_three
  obtain ⟨N2, hN2⟩ := structure_three (E := Site (2 * 3)) (by simp)
  refine ⟨max (max N1 N2) 1000000, fun n hn k J hk he τ hL S hS hv => ?_⟩
  have hn1 := le_of_max_le_left (le_of_max_le_left hn)
  have hn2 := le_of_max_le_right (le_of_max_le_left hn)
  have hn3 := le_of_max_le_right hn
  have hJ : -6 ≤ J ∧ J ≤ 6 := by have := he.2.1; have := he.2.2.1; omega
  have key := hN1 n hn1 k J hk hJ.1 hJ.2 τ hL
  have hlt := regular_lt_exc hk he (by omega)
  have hE : ¬ τ.Equi := fun h => by
    have h1 : (τ.N S : ℤ) ≤ regularScore n (balanced 3 n) := Nat.cast_le.2 ((key S hS).1 h)
    omega
  have hext : τ.Ext S := by
    intro S' hS'
    have h1 : (τ.N S' : ℤ) ≤ τ.N S := by
      rw [hv]
      rcases (key S' (hS'.trans hS)).2 hE with h | h
      · exact (Nat.cast_le.2 h.le).trans hlt.le
      · exact h.2
    exact_mod_cast h1
  have hhigh : High 3 τ S := by
    intro u hu
    have h1 := (scores_le le_rfl (by omega) hu).1
    have h2 := rigid_le_regular #S (balanced 3 #S)
    rw [hS] at h1 h2 ⊢
    omega
  rcases hN2 τ S (hS ▸ hn2) hext hhigh with ⟨h, -⟩ | ⟨-, -, P, φ, o, ρ, ρ', F, hU⟩
  · exact absurd h hE
  · refine ⟨hE, P, φ, o, ρ, ρ', F, hU, ?_⟩
    obtain ⟨a1, a2, a3, α, a4, a5, a6, b1, L, b2, b3, b4, b5, b6, b7, b8⟩ :=
      uneven_large hU hL (by omega) (by rw [hS]; omega) (by rw [hS]; exact hk) hJ
    have c0 : (τ.N S : ℤ) ≤ unevenTotal α (betaOf α.cos) (deltaOf α.cos) F := Nat.cast_le.2 b1
    obtain ⟨-, c1⟩ := exc_of_level a1 a2 a3 b3 b4 b5 b6
    have c2 : (L : ℤ) = 4 * k.minFac := by
      have h3 := c1.trans (le_of_eq rfl)
      have h4 : excScore k J ≤ base (4 * k) J + tt3 J - 4 * L := by omega
      unfold excScore at h3 h4; omega
    have c3 : L = 4 * k.minFac := by exact_mod_cast c2
    refine ⟨α, a4, a5, a6, b2.symm.trans c3, ?_⟩
    rw [← c3]
    refine b8 ?_
    rw [c2]; unfold excScore at hv; omega

/-- The exceptional shapes. -/
theorem exc_shapes : ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (J : ℤ), (n : ℤ) = 12 * k + J → Exc k J →
    ∀ a b c : ℝ, excScore k J ∈ classCounts (2 * 3) n (Set.Ioi 0) a b c ↔
      ∃ i : ℕ, Adm k.minFac i ∧ IsoscelesShape (radiusSq k.minFac i) a b c := by
  obtain ⟨N1, hN1⟩ := exc_structure
  obtain ⟨N2, hN2⟩ := similarity_three
  refine ⟨max (max N1 N2) 1000000, fun n hn k J hk he a b c => ?_⟩
  have hp := he.minFac.1
  have hJ : -6 ≤ J ∧ J ≤ 6 := by have := he.2.1; have := he.2.2.1; omega
  constructor
  · intro h
    obtain ⟨τ, hL, rfl, rfl, rfl, S, hS, hv⟩ := (mem_classCounts ioi_pos).1 h
    obtain ⟨-, P, φ, o, ρ, ρ', F, hU, α, h1, h2, -, h3, -⟩ :=
      hN1 n (le_of_max_le_left (le_of_max_le_left hn)) k J hk he τ hL S hS hv
    obtain ⟨i, i1, i2, i3, i4⟩ := exists_angP hp h1.hi.ne h1.ne (by linarith [h1.lo]) h3
    have hA : Adm k.minFac i := ⟨i1, (cos_gt_iff hp.pos i2).1 (i4 ▸ h1.lo), i3⟩
    refine ⟨i, hA, (shape_iff hp.pos hA).1 ?_⟩
    rw [← i4, h2]
    obtain ⟨g, f, hg, hf, hgf, hs⟩ := hU.legs
    have hρ : 0 < ρ := hU.circ.pos 0
    exact ⟨g, f, hg, hf, by rw [hgf, cosOf_kappa hρ], hs⟩
  · rintro ⟨i, hA, hI⟩
    have hcos := (hA.cos_ne hp.pos).1
    have hlo := (hA.angs hp.pos).lo
    obtain ⟨ha, hab, hbc, s, hs, hsq⟩ := id hI
    have hu : 0 < 1 - (angP k.minFac i).cos := by linarith
    have hv : 1 + radiusSq k.minFac i = 2 / (1 - (angP k.minFac i).cos) := by
      unfold radiusSq
      rw [← angP_cos]
      field_simp; ring
    have htri : c < a + b := by
      rcases hsq with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · have : c = b := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 (e3.trans e2.symm)
        linarith
      · have h1 : b = a := (pow_left_inj₀ (by linarith) ha.le two_ne_zero).1 (e2.trans e1.symm)
        rw [h1]
        refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
        have h2 : 1 / 2 < 1 / (1 - (angP k.minFac i).cos) := by
          rw [div_lt_div_iff₀ two_pos hu]; linarith
        have h3 : 2 / (1 - (angP k.minFac i).cos) = 2 * (1 / (1 - (angP k.minFac i).cos)) := by ring
        rw [hv, h3] at e1
        nlinarith
    let τ : Target := ⟨Set.Ioi 0, a, b, c, ha, hab, hbc, htri, ioi_pos⟩
    have hτ : τ.Shape (angP k.minFac i).cos := (shape_iff (τ := τ) hp.pos hA).2 hI
    obtain ⟨S, h1, h2⟩ := exists_exc hk he (by omega) (hA.angs hp.pos) (angP_finite hp.pos)
      (lev_card_angP hp.pos (hA.coprime hp)) rfl hτ
    refine (mem_classCounts ioi_pos).2 ⟨τ, rfl, rfl, rfl, rfl, S, h1, le_antisymm ?_ h2⟩
    obtain ⟨b1, b2⟩ := hN2 n (le_of_max_le_right (le_of_max_le_left hn)) k J hk hJ.1 hJ.2 τ rfl S h1
    have hlt := regular_lt_exc hk he (by omega)
    by_cases hE : τ.Equi
    · exact (Nat.cast_le.2 (b1 hE)).trans hlt.le
    · rcases b2 hE with h | h
      · exact (Nat.cast_le.2 h.le).trans hlt.le
      · exact h.2

/-- The number of exceptional shapes, each given by its pair of side ratios. -/
theorem exc_shape_count : ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (J : ℤ), (n : ℤ) = 12 * k + J → Exc k J →
    {q : ℝ × ℝ | ∃ a b c : ℝ, excScore k J ∈ classCounts (2 * 3) n (Set.Ioi 0) a b c ∧
      q = (b / a, c / a)}.ncard = ⌊angleBound k.minFac⌋₊ - 1 := by
  obtain ⟨N, hN⟩ := exc_shapes
  refine ⟨N, fun n hn k J hk he => ?_⟩
  have hp := he.minFac.1.pos
  rw [← adm_card hp]
  have h1 : {q : ℝ × ℝ | ∃ a b c : ℝ, excScore k J ∈ classCounts (2 * 3) n (Set.Ioi 0) a b c ∧
      q = (b / a, c / a)} = (fun i => ratios (angP k.minFac i).cos) '' {i | Adm k.minFac i} := by
    ext q
    constructor
    · rintro ⟨a, b, c, h, rfl⟩
      obtain ⟨i, hA, hI⟩ := (hN n hn k J hk he a b c).1 h
      obtain ⟨τ, -, rfl, rfl, rfl, -⟩ := (mem_classCounts ioi_pos).1 h
      exact ⟨i, hA, (((shape_iff hp hA).2 hI).ratios).symm⟩
    · rintro ⟨i, hA, rfl⟩
      have h1 := hA.angs hp
      obtain ⟨τ, hL, hτ⟩ := exists_shape (by linarith [h1.lo]) h1.hi
      exact ⟨τ.a, τ.b, τ.c, (hN n hn k J hk he _ _ _).2 ⟨i, hA, (shape_iff hp hA).1 hτ⟩,
        (hτ.ratios).symm⟩
  rw [h1]
  refine Set.InjOn.ncard_image fun i hi j hj h => ?_
  exact cos_angP_inj hp hi hj (ratios_inj (Adm.cos_ne hp hi).1 (Adm.cos_ne hp hj).1 h)

/-- The number of shapes is unbounded: it is at least the least prime factor minus one. -/
lemma le_shape_count {p : ℕ} (hp : 0 < p) : p - 1 ≤ ⌊angleBound p⌋₊ - 1 := by
  have h1 := lt_angleBound_self hp
  have := Nat.le_floor h1.le
  omega

end ErdosPurdyTriangleShapes
