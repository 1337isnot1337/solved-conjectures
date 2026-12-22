import Conjectures.JalanMoshkovitzCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Jalan–Moshkovitz: Margulis–Gabber–Galil Expander on `(ZMod a)²`

Unconditional Lean 4 formalization of the Gabber–Galil `5√2` spectral bound for the
8-regular Margulis graph on `(ZMod a) × (ZMod a)`, its 16-regular lazy version, arbitrary
powers, and the expander mixing / joint-hit inequality used in `lossless.md` and `layers.md`.
-/

namespace JalanMoshkovitz

open scoped BigOperators

/-! ## 1. Discrete Fourier Transform on `(ZMod a) × (ZMod a)` -/

section Margulis

variable (a : ℕ) [NeZero a]

/-- Vertex set `(ZMod a) × (ZMod a)` of the Margulis expander. -/
abbrev Torus (a : ℕ) := ZMod a × ZMod a

/-- Primitive additive character `t ↦ exp(2πi t / a)` on `ZMod a`. -/
noncomputable def zmodExp (t : ZMod a) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t.val : ℝ) / (a : ℝ))

private theorem a_pos : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
private theorem a_posR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (a_pos a)
private theorem a_ne0C : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne a)

omit [NeZero a] in
theorem zmodExp_zero : zmodExp a 0 = 1 := by
  simp [zmodExp]

theorem zmodExp_add (x y : ZMod a) : zmodExp a (x + y) = zmodExp a x * zmodExp a y := by
  unfold zmodExp
  rw [← Complex.exp_add]
  have hval : (x + y).val = (x.val + y.val) % a := ZMod.val_add x y
  set q := (x.val + y.val) / a
  have hdiv : x.val + y.val = (x + y).val + a * q := by
    dsimp [q]; rw [hval]; have := Nat.div_add_mod (x.val + y.val) a; omega
  have hcast : ((x.val : ℂ) + (y.val : ℂ)) = ((x + y).val : ℂ) + (a : ℂ) * (q : ℂ) := by
    exact_mod_cast hdiv
  have haC : (a : ℂ) ≠ 0 := a_ne0C a
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℂ)) / (a : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * ((y.val : ℂ)) / (a : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (((x + y).val : ℂ)) / (a : ℂ) +
      ((q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have : 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (a : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (a : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℂ) + (y.val : ℂ)) / (a : ℂ) := by ring
    rw [this, hcast]
    push_cast
    field_simp
  simp only [Complex.ofReal_natCast]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem zmodExp_neg (x : ZMod a) : zmodExp a (-x) = starRingEnd ℂ (zmodExp a x) := by
  have hmul : zmodExp a x * zmodExp a (-x) = 1 := by
    rw [← zmodExp_add, add_neg_cancel, zmodExp_zero]
  have hnorm : ‖zmodExp a x‖ = 1 := by
    unfold zmodExp
    have hrew : (2 : ℂ) * Real.pi * Complex.I * (x.val : ℝ) / (a : ℝ) =
        ((2 * Real.pi * (x.val : ℝ) / (a : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  have hconj : zmodExp a x * starRingEnd ℂ (zmodExp a x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hne : zmodExp a x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans hconj.symm)

omit [NeZero a] in
theorem zmodExp_norm (x : ZMod a) : ‖zmodExp a x‖ = 1 := by
  unfold zmodExp
  have hrew : (2 : ℂ) * Real.pi * Complex.I * (x.val : ℝ) / (a : ℝ) =
      ((2 * Real.pi * (x.val : ℝ) / (a : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

theorem zmodExp_eq_one_iff (u : ZMod a) : zmodExp a u = 1 ↔ u = 0 := by
  constructor
  · intro h
    have hnorm : ‖(1 : ℂ) + zmodExp a u‖ = 2 := by
      rw [h, show (1 : ℂ) + 1 = (2 : ℂ) by norm_num, Complex.norm_ofNat]
    have hcos : ‖(1 : ℂ) + zmodExp a u‖ = 2 * Real.cos (Real.pi * phaseDist ((u.val : ℝ) / (a : ℝ))) := by
      unfold zmodExp
      have hrew : (2 : ℂ) * Real.pi * Complex.I * (u.val : ℝ) / (a : ℝ) =
          2 * Real.pi * Complex.I * (((u.val : ℝ) / (a : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hrew, norm_one_add_exp_two_pi_mul_I]
    have hcos1 : Real.cos (Real.pi * phaseDist ((u.val : ℝ) / (a : ℝ))) = 1 := by linarith
    have hpd0 : phaseDist ((u.val : ℝ) / (a : ℝ)) = 0 := by
      by_contra hne
      have hpos : 0 < Real.pi * phaseDist ((u.val : ℝ) / (a : ℝ)) :=
        mul_pos Real.pi_pos (lt_of_le_of_ne (phaseDist_nonneg _) (Ne.symm hne))
      have hle : Real.pi * phaseDist ((u.val : ℝ) / (a : ℝ)) ≤ Real.pi := by
        nlinarith [phaseDist_le_half ((u.val : ℝ) / (a : ℝ)), Real.pi_pos]
      have hlt := Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩ ⟨le_of_lt hpos, hle⟩ hpos
      rw [Real.cos_zero] at hlt
      linarith
    have h0 : 0 ≤ (u.val : ℝ) / (a : ℝ) := by positivity
    have hlt1 : (u.val : ℝ) / (a : ℝ) < 1 := by
      rw [div_lt_one (a_posR a)]; exact_mod_cast ZMod.val_lt u
    rw [phaseDist_eq_min_of_mem_Icc h0 (le_of_lt hlt1), min_eq_iff] at hpd0
    rcases hpd0 with ⟨hz, _⟩ | ⟨h1, _⟩
    · have hu0 : u.val = 0 := by
        have : (u.val : ℝ) = 0 := (div_eq_zero_iff.mp hz).resolve_right (ne_of_gt (a_posR a))
        exact_mod_cast this
      exact (ZMod.val_eq_zero u).mp hu0
    · linarith
  · rintro rfl; exact zmodExp_zero a

theorem sum_zmodExp (u : ZMod a) :
    ∑ x : ZMod a, zmodExp a (u * x) = if u = 0 then (a : ℂ) else 0 := by
  split_ifs with hu
  · subst hu
    simp [zmodExp_zero]
  · have hne : zmodExp a u ≠ 1 := fun h => hu ((zmodExp_eq_one_iff a u).mp h)
    have hshift : zmodExp a u * ∑ x : ZMod a, zmodExp a (u * x) =
        ∑ x : ZMod a, zmodExp a (u * x) := by
      rw [Finset.mul_sum]
      calc
        ∑ x : ZMod a, zmodExp a u * zmodExp a (u * x) =
            ∑ x : ZMod a, zmodExp a (u * (x + 1)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [← zmodExp_add, mul_add, mul_one, add_comm]
        _ = ∑ x : ZMod a, zmodExp a (u * x) :=
          Fintype.sum_equiv (Equiv.addRight (1 : ZMod a)) _ _ (fun _ => rfl)
    have hzero : (zmodExp a u - 1) * ∑ x : ZMod a, zmodExp a (u * x) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

/-- Unitary discrete Fourier transform on `(ZMod a)²`. -/
noncomputable def torusDFT (f : Torus a → ℂ) (p : Torus a) : ℂ :=
  ((a : ℂ)⁻¹) * ∑ q : Torus a, f q * zmodExp a (-(p.1 * q.1 + p.2 * q.2))

theorem torusDFT_zero (f : Torus a → ℂ) :
    torusDFT a f (0, 0) = ((a : ℂ)⁻¹) * ∑ q : Torus a, f q := by
  simp [torusDFT, zmodExp_zero]

theorem torus_plancherel (f g : Torus a → ℂ) :
    ∑ p : Torus a, starRingEnd ℂ (torusDFT a f p) * torusDFT a g p =
      ∑ q : Torus a, starRingEnd ℂ (f q) * g q := by
  unfold torusDFT
  have haC : (a : ℂ) ≠ 0 := a_ne0C a
  have hstar_a : starRingEnd ℂ ((a : ℂ)⁻¹) = (a : ℂ)⁻¹ := by simp
  have hexpand :
      ∑ p : Torus a,
        starRingEnd ℂ (((a : ℂ)⁻¹) * ∑ q₁ : Torus a, f q₁ * zmodExp a (-(p.1 * q₁.1 + p.2 * q₁.2))) *
        (((a : ℂ)⁻¹) * ∑ q₂ : Torus a, g q₂ * zmodExp a (-(p.1 * q₂.1 + p.2 * q₂.2))) =
      ((a : ℂ)⁻¹ * (a : ℂ)⁻¹) *
        ∑ q₁ : Torus a, ∑ q₂ : Torus a,
          starRingEnd ℂ (f q₁) * g q₂ *
            ∑ p : Torus a, zmodExp a (p.1 * (q₁.1 - q₂.1) + p.2 * (q₁.2 - q₂.2)) := by
    simp only [map_mul, hstar_a, map_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext q₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q₁ _
    apply Finset.sum_congr rfl; intro q₂ _
    apply Finset.sum_congr rfl; intro p _
    rw [← zmodExp_neg, neg_neg]
    have hcomb : zmodExp a (p.1 * q₁.1 + p.2 * q₁.2) * zmodExp a (-(p.1 * q₂.1 + p.2 * q₂.2)) =
        zmodExp a (p.1 * (q₁.1 - q₂.1) + p.2 * (q₁.2 - q₂.2)) := by
      rw [← zmodExp_add]
      congr 1; ring
    calc
      (a : ℂ)⁻¹ * (starRingEnd ℂ (f q₁) * zmodExp a (p.1 * q₁.1 + p.2 * q₁.2)) *
          ((a : ℂ)⁻¹ * (g q₂ * zmodExp a (-(p.1 * q₂.1 + p.2 * q₂.2))))
          = ((a : ℂ)⁻¹ * (a : ℂ)⁻¹) * (starRingEnd ℂ (f q₁) * g q₂ *
              (zmodExp a (p.1 * q₁.1 + p.2 * q₁.2) * zmodExp a (-(p.1 * q₂.1 + p.2 * q₂.2)))) := by
        ring
      _ = ((a : ℂ)⁻¹ * (a : ℂ)⁻¹) * (starRingEnd ℂ (f q₁) * g q₂ *
            zmodExp a (p.1 * (q₁.1 - q₂.1) + p.2 * (q₁.2 - q₂.2))) := by
        rw [hcomb]
  rw [hexpand]
  have hinner : ∀ q₁ q₂ : Torus a,
      ∑ p : Torus a, zmodExp a (p.1 * (q₁.1 - q₂.1) + p.2 * (q₁.2 - q₂.2)) =
        if q₁ = q₂ then (a : ℂ) * (a : ℂ) else 0 := by
    intro q₁ q₂
    rw [Fintype.sum_prod_type]
    have hfac :
        ∑ p₁ : ZMod a, ∑ p₂ : ZMod a, zmodExp a (p₁ * (q₁.1 - q₂.1) + p₂ * (q₁.2 - q₂.2)) =
        (∑ p₁ : ZMod a, zmodExp a ((q₁.1 - q₂.1) * p₁)) *
        (∑ p₂ : ZMod a, zmodExp a ((q₁.2 - q₂.2) * p₂)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p₂ _
      rw [← zmodExp_add]
      congr 1; ring
    rw [hfac, sum_zmodExp, sum_zmodExp]
    by_cases h1 : q₁.1 - q₂.1 = 0 <;> by_cases h2 : q₁.2 - q₂.2 = 0
    · have hq : q₁ = q₂ := Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
      simp [hq]
    · have hq : q₁ ≠ q₂ := fun h => h2 (by rw [h, sub_self])
      simp [h2, hq]
    · have hq : q₁ ≠ q₂ := fun h => h1 (by rw [h, sub_self])
      simp [h1, hq]
    · have hq : q₁ ≠ q₂ := fun h => h1 (by rw [h, sub_self])
      simp [h1, hq]
  simp_rw [hinner]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q₁ _
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ q₁]
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp

theorem torus_parseval (f : Torus a → ℂ) :
    ∑ p : Torus a, ‖torusDFT a f p‖ ^ 2 = ∑ q : Torus a, ‖f q‖ ^ 2 := by
  have h := congrArg Complex.re (torus_plancherel a f f)
  simp only [Complex.re_sum] at h
  have hre : ∀ z : ℂ, (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
    intro z
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simpa only [hre] using h

/-! ## 2. The 8 Margulis permutations and their Fourier action -/

/-- Shear permutation `(x, y) ↦ (x + 2y + c, y)` on `(ZMod a)²`. -/
def margulisT1 (c : ZMod a) : Equiv.Perm (Torus a) where
  toFun p := (p.1 + 2 * p.2 + c, p.2)
  invFun p := (p.1 - 2 * p.2 - c, p.2)
  left_inv p := by ext <;> ring
  right_inv p := by ext <;> ring

/-- Shear permutation `(x, y) ↦ (x, y + 2x + c)` on `(ZMod a)²`. -/
def margulisT2 (c : ZMod a) : Equiv.Perm (Torus a) where
  toFun p := (p.1, p.2 + 2 * p.1 + c)
  invFun p := (p.1, p.2 - 2 * p.1 - c)
  left_inv p := by ext <;> ring
  right_inv p := by ext <;> ring

theorem torusDFT_comp_margulisT1 (c : ZMod a) (f : Torus a → ℂ) (p : Torus a) :
    torusDFT a (f ∘ margulisT1 a c) p = zmodExp a (c * p.1) * torusDFT a f (p.1, p.2 - 2 * p.1) := by
  unfold torusDFT
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (margulisT1 a c) _ _ (fun q => ?_)
  simp only [Function.comp_apply, margulisT1, Equiv.coe_fn_mk]
  rw [mul_left_comm, ← zmodExp_add]
  congr 2; ring

theorem torusDFT_comp_margulisT2 (c : ZMod a) (f : Torus a → ℂ) (p : Torus a) :
    torusDFT a (f ∘ margulisT2 a c) p = zmodExp a (c * p.2) * torusDFT a f (p.1 - 2 * p.2, p.2) := by
  unfold torusDFT
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (margulisT2 a c) _ _ (fun q => ?_)
  simp only [Function.comp_apply, margulisT2, Equiv.coe_fn_mk]
  rw [mul_left_comm, ← zmodExp_add]
  congr 2; ring

/-- The 8 permutations of the Margulis graph on `(ZMod a)²`. -/
def margulisPerm (i : Fin 8) : Equiv.Perm (Torus a) :=
  match i with
  | ⟨0, _⟩ => margulisT1 a 0
  | ⟨1, _⟩ => margulisT1 a 1
  | ⟨2, _⟩ => margulisT2 a 0
  | ⟨3, _⟩ => margulisT2 a 1
  | ⟨4, _⟩ => (margulisT1 a 0).symm
  | ⟨5, _⟩ => (margulisT1 a 1).symm
  | ⟨6, _⟩ => (margulisT2 a 0).symm
  | ⟨7, _⟩ => (margulisT2 a 1).symm

/-- Adjacency operator of the 8-regular Margulis graph. -/
def margulisAdj (f : Torus a → ℂ) (p : Torus a) : ℂ :=
  ∑ i : Fin 8, f (margulisPerm a i p)

/-! ## 3. Pointwise Gabber–Galil `5√2` inequality via `max(phaseDist x, phaseDist y)` -/

/-- Height potential `max(phaseDist (x/a), phaseDist (y/a))` on `(ZMod a)²`. -/
noncomputable def torusHt (p : Torus a) : ℝ :=
  max (phaseDist ((p.1.val : ℝ) / (a : ℝ))) (phaseDist ((p.2.val : ℝ) / (a : ℝ)))

/-- Antisymmetric AM–GM weight factor `∈ {1/√2, 1, √2}` oriented by `torusHt`. -/
noncomputable def ggFactor (h1 h2 : ℝ) : ℝ :=
  if h1 < h2 then (Real.sqrt 2)⁻¹ else if h2 < h1 then Real.sqrt 2 else 1

private theorem ggFactor_pos (h1 h2 : ℝ) : 0 < ggFactor h1 h2 := by
  unfold ggFactor
  split_ifs <;> positivity

private theorem ggFactor_mul_symm (h1 h2 : ℝ) : ggFactor h1 h2 * ggFactor h2 h1 = 1 := by
  unfold ggFactor
  rcases lt_trichotomy h1 h2 with h | rfl | h
  · have hnot : ¬ h2 < h1 := not_lt.mpr (le_of_lt h)
    simp only [h, hnot, ↓reduceIte]
    exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  · simp
  · have hnot : ¬ h1 < h2 := not_lt.mpr (le_of_lt h)
    simp only [h, hnot, ↓reduceIte]
    exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))

private theorem ggFactor_le_one_of_le {h1 h2 : ℝ} (h : h1 ≤ h2) : ggFactor h1 h2 ≤ 1 := by
  unfold ggFactor
  split_ifs with hlt hgt
  · rw [inv_le_one₀ (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  · linarith
  · exact le_rfl

private theorem ggFactor_le_sqrt_two (h1 h2 : ℝ) : ggFactor h1 h2 ≤ Real.sqrt 2 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hinv : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one₀ (Real.sqrt_pos.mpr (by norm_num)) |>.mpr h1
  unfold ggFactor
  split_ifs <;> linarith

/-- Key 4-case analytic inequality establishing the Gabber–Galil `5√2` bound for all
    `0 ≤ α ≤ β ≤ 1/2` with `β > 0`. -/
private theorem gg_analytic_bound {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β)
    (hβ0 : 0 < β) (hβhalf : β ≤ 1 / 2) :
    2 * Real.cos (Real.pi * α) *
        (ggFactor β (max α (phaseDist (β + 2 * α))) +
         ggFactor β (max α (phaseDist (β - 2 * α)))) +
    2 * Real.cos (Real.pi * β) *
        (ggFactor β (max (phaseDist (α + 2 * β)) β) +
         ggFactor β (max (phaseDist (α - 2 * β)) β))
      ≤ 5 * Real.sqrt 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcosα_nn : 0 ≤ Real.cos (Real.pi * α) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  have hcosβ_nn : 0 ≤ Real.cos (Real.pi * β) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  have hcosα_le1 : Real.cos (Real.pi * α) ≤ 1 := Real.cos_le_one _
  have hcosβ_le1 : Real.cos (Real.pi * β) ≤ 1 := Real.cos_le_one _
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_eq : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    rw [inv_eq_iff_eq_inv]; field_simp; linarith
  have hq2p_le1 : ggFactor β (max (phaseDist (α + 2 * β)) β) ≤ 1 :=
    ggFactor_le_one_of_le (le_max_right _ _)
  have hq2m_le1 : ggFactor β (max (phaseDist (α - 2 * β)) β) ≤ 1 :=
    ggFactor_le_one_of_le (le_max_right _ _)
  by_cases hsum : 1 / 2 ≤ α + β
  · -- Case I: α + β ≥ 1/2. Cauchy–Schwarz on (4√2 cos(πα) + 4 sin(πα)) ≤ √48 < 5√2.
    have hq1_le : ggFactor β (max α (phaseDist (β + 2 * α))) +
        ggFactor β (max α (phaseDist (β - 2 * α))) ≤ 2 * Real.sqrt 2 := by
      linarith [ggFactor_le_sqrt_two β (max α (phaseDist (β + 2 * α))),
                ggFactor_le_sqrt_two β (max α (phaseDist (β - 2 * α)))]
    have hcosβ_le_sin : Real.cos (Real.pi * β) ≤ Real.sin (Real.pi * α) := by
      have h1 : Real.pi / 2 - Real.pi * α ≤ Real.pi * β := by nlinarith
      have h2 : 0 ≤ Real.pi / 2 - Real.pi * α := by nlinarith
      have h3 : Real.pi * β ≤ Real.pi := by nlinarith
      have hle := Real.cos_le_cos_of_nonneg_of_le_pi h2 h3 h1
      rwa [Real.cos_pi_div_two_sub] at hle
    have hcs : 4 * Real.sqrt 2 * Real.cos (Real.pi * α) + 4 * Real.sin (Real.pi * α) ≤
        5 * Real.sqrt 2 := by
      have htrig : Real.cos (Real.pi * α) ^ 2 + Real.sin (Real.pi * α) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq _
      have hsq : (4 * Real.sqrt 2 * Real.cos (Real.pi * α) + 4 * Real.sin (Real.pi * α)) ^ 2 ≤
          (5 * Real.sqrt 2) ^ 2 := by
        have hdiff : (5 * Real.sqrt 2) ^ 2 -
            (4 * Real.sqrt 2 * Real.cos (Real.pi * α) + 4 * Real.sin (Real.pi * α)) ^ 2 =
            2 + (4 * Real.cos (Real.pi * α) - 4 * Real.sqrt 2 * Real.sin (Real.pi * α)) ^ 2 := by
          nlinarith [hsq2, htrig]
        nlinarith [sq_nonneg (4 * Real.cos (Real.pi * α) - 4 * Real.sqrt 2 * Real.sin (Real.pi * α))]
      nlinarith [sq_nonneg (5 * Real.sqrt 2 -
        (4 * Real.sqrt 2 * Real.cos (Real.pi * α) + 4 * Real.sin (Real.pi * α)))]
    nlinarith
  · -- Case II: α + β < 1/2.
    push Not at hsum
    have hq1_bound :
        2 * Real.cos (Real.pi * α) *
          (ggFactor β (max α (phaseDist (β + 2 * α))) +
           ggFactor β (max α (phaseDist (β - 2 * α)))) ≤ 3 * Real.sqrt 2 := by
      by_cases hαz : α = 0
      · subst hαz
        have hpd : phaseDist β = β := by
          rw [phaseDist_of_abs_le_half (by rw [abs_of_pos hβ0]; exact hβhalf), abs_of_pos hβ0]
        have hm : max (0 : ℝ) (phaseDist β) = β := by rw [hpd, max_eq_right (le_of_lt hβ0)]
        have hsum_eq : ggFactor β (max 0 (phaseDist (β + 2 * 0))) +
            ggFactor β (max 0 (phaseDist (β - 2 * 0))) = 2 := by
          rw [mul_zero, add_zero, sub_zero, hm]
          simp [ggFactor]
          norm_num
        rw [hsum_eq]
        have : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by nlinarith [hsq2]
        nlinarith
      · have hαpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
        have hpd_gt : β < phaseDist (β + 2 * α) := by
          rw [phaseDist_eq_min_of_mem_Icc (by linarith) (by linarith), lt_min_iff]
          constructor <;> linarith
        have hlt_max : β < max α (phaseDist (β + 2 * α)) := lt_of_lt_of_le hpd_gt (le_max_right _ _)
        have hf1p : ggFactor β (max α (phaseDist (β + 2 * α))) = (Real.sqrt 2)⁻¹ := by
          simp [ggFactor, hlt_max]
        have hf1m : ggFactor β (max α (phaseDist (β - 2 * α))) ≤ Real.sqrt 2 :=
          ggFactor_le_sqrt_two _ _
        rw [hf1p, hinv_eq]
        nlinarith
    by_cases hβquarter : 1 / 4 ≤ β
    · -- Subcase IIa: β ≥ 1/4 ⇒ cos(πβ) ≤ √2 / 2 ⇒ q2 terms ≤ 2√2.
      have hcosβ_le : Real.cos (Real.pi * β) ≤ Real.sqrt 2 / 2 := by
        have hle := Real.cos_le_cos_of_nonneg_of_le_pi
          (by positivity : 0 ≤ Real.pi / 4) (by nlinarith : Real.pi * β ≤ Real.pi)
          (by nlinarith : Real.pi / 4 ≤ Real.pi * β)
        rwa [Real.cos_pi_div_four] at hle
      nlinarith
    · push Not at hβquarter
      by_cases hlt : α < β
      · -- Subcase IIb: α < β < 1/4 ⇒ both q2 neighbors have phaseDist > β.
        have hpd2p : β < phaseDist (α + 2 * β) := by
          rw [phaseDist_eq_min_of_mem_Icc (by linarith) (by linarith), lt_min_iff]
          constructor <;> linarith
        have hpd2m : β < phaseDist (α - 2 * β) := by
          rw [show α - 2 * β = -(2 * β - α) by ring, phaseDist_neg,
            phaseDist_eq_min_of_mem_Icc (by linarith) (by linarith), lt_min_iff]
          constructor <;> linarith
        have hf2p : ggFactor β (max (phaseDist (α + 2 * β)) β) = (Real.sqrt 2)⁻¹ := by
          simp [ggFactor, lt_of_lt_of_le hpd2p (le_max_left _ _)]
        have hf2m : ggFactor β (max (phaseDist (α - 2 * β)) β) = (Real.sqrt 2)⁻¹ := by
          simp [ggFactor, lt_of_lt_of_le hpd2m (le_max_left _ _)]
        rw [hf2p, hf2m, hinv_eq]
        nlinarith
      · -- Subcase IIc: α = β ∈ (0, 1/4) ⇒ total ≤ 2√2 + 4 < 5√2.
        have heq : α = β := le_antisymm hαβ (not_lt.mp hlt)
        rw [heq]
        have hpd3 : β < phaseDist (β + 2 * β) := by
          rw [phaseDist_eq_min_of_mem_Icc (by linarith) (by linarith), lt_min_iff]
          constructor <;> linarith
        have hpd_neg : phaseDist (β - 2 * β) = β := by
          rw [show β - 2 * β = -β by ring, phaseDist_neg,
            phaseDist_of_abs_le_half (by rw [abs_of_pos hβ0]; exact hβhalf), abs_of_pos hβ0]
        have hf1p : ggFactor β (max β (phaseDist (β + 2 * β))) = (Real.sqrt 2)⁻¹ := by
          simp [ggFactor, lt_of_lt_of_le hpd3 (le_max_right _ _)]
        have hf1m : ggFactor β (max β (phaseDist (β - 2 * β))) = 1 := by
          simp [hpd_neg, ggFactor]
        have hf2p : ggFactor β (max (phaseDist (β + 2 * β)) β) = (Real.sqrt 2)⁻¹ := by
          simp [ggFactor, lt_of_lt_of_le hpd3 (le_max_left _ _)]
        have hf2m : ggFactor β (max (phaseDist (β - 2 * β)) β) = 1 := by
          simp [hpd_neg, ggFactor]
        rw [hf1p, hf1m, hf2p, hf2m, hinv_eq]
        have hnum : 2 * Real.sqrt 2 + 4 ≤ 5 * Real.sqrt 2 := by nlinarith [hsq2]
        nlinarith

private theorem phaseDist_zmod_add (x y : ZMod a) :
    phaseDist (((x + y).val : ℝ) / (a : ℝ)) =
      phaseDist ((x.val : ℝ) / (a : ℝ) + (y.val : ℝ) / (a : ℝ)) := by
  have haR : (a : ℝ) ≠ 0 := ne_of_gt (a_posR a)
  have hval : (x + y).val = (x.val + y.val) % a := ZMod.val_add x y
  set q := (x.val + y.val) / a
  have hdiv : x.val + y.val = (x + y).val + a * q := by
    dsimp [q]; rw [hval]; have := Nat.div_add_mod (x.val + y.val) a; omega
  have hcast : ((x.val : ℝ) + (y.val : ℝ)) = ((x + y).val : ℝ) + (a : ℝ) * (q : ℝ) := by
    exact_mod_cast hdiv
  have hrew : (x.val : ℝ) / (a : ℝ) + (y.val : ℝ) / (a : ℝ) =
      ((x + y).val : ℝ) / (a : ℝ) + ((q : ℤ) : ℝ) := by
    rw [← add_div, hcast, add_div, mul_div_cancel_left₀ _ haR]; simp
  rw [hrew, phaseDist_add_int]

private theorem phaseDist_zmod_sub (x y : ZMod a) :
    phaseDist (((x - y).val : ℝ) / (a : ℝ)) =
      phaseDist ((x.val : ℝ) / (a : ℝ) - (y.val : ℝ) / (a : ℝ)) := by
  have haR : (a : ℝ) ≠ 0 := ne_of_gt (a_posR a)
  have hadd : (x - y + y).val = x.val := by rw [sub_add_cancel]
  set q : ℕ := ((x - y).val + y.val) / a
  have hdiv : (x - y).val + y.val = x.val + a * q := by
    dsimp [q]; rw [← hadd, ZMod.val_add]; have := Nat.div_add_mod ((x - y).val + y.val) a; omega
  have hcast : ((x - y).val : ℝ) + (y.val : ℝ) = (x.val : ℝ) + (a : ℝ) * (q : ℝ) := by
    exact_mod_cast hdiv
  have hrew : ((x - y).val : ℝ) / (a : ℝ) =
      ((x.val : ℝ) / (a : ℝ) - (y.val : ℝ) / (a : ℝ)) + ((q : ℤ) : ℝ) := by
    have : ((x - y).val : ℝ) = (x.val : ℝ) - (y.val : ℝ) + (a : ℝ) * (q : ℝ) := by linarith
    rw [this, add_div, sub_div, mul_div_cancel_left₀ _ haR]; simp
  rw [hrew, phaseDist_add_int]

private theorem zmod_two_mul_val_div (x : ZMod a) :
    ∃ q : ℤ, ((2 * x).val : ℝ) / (a : ℝ) = 2 * ((x.val : ℝ) / (a : ℝ)) + (q : ℝ) := by
  have haR : (a : ℝ) ≠ 0 := ne_of_gt (a_posR a)
  rw [two_mul]
  have hval : (x + x).val = (x.val + x.val) % a := ZMod.val_add x x
  set q := (x.val + x.val) / a
  have hdiv : x.val + x.val = (x + x).val + a * q := by
    dsimp [q]; rw [hval]; have := Nat.div_add_mod (x.val + x.val) a; omega
  have hcast : ((x.val : ℝ) + (x.val : ℝ)) = ((x + x).val : ℝ) + (a : ℝ) * (q : ℝ) := by
    exact_mod_cast hdiv
  refine ⟨-(q : ℤ), ?_⟩
  push_cast
  have : ((x + x).val : ℝ) = 2 * (x.val : ℝ) - (a : ℝ) * (q : ℝ) := by linarith
  rw [this]
  field_simp [haR]
  ring

/-- Pointwise Gabber–Galil weight bound at every nonzero frequency `p ∈ (ZMod a)² \ {(0, 0)}`. -/
theorem gg_pointwise_bound (p : Torus a) (hp : p ≠ (0, 0)) :
    2 * Real.cos (Real.pi * phaseDist ((p.1.val : ℝ) / (a : ℝ))) *
        (ggFactor (torusHt a p) (torusHt a (p.1, p.2 + 2 * p.1)) +
         ggFactor (torusHt a p) (torusHt a (p.1, p.2 - 2 * p.1))) +
    2 * Real.cos (Real.pi * phaseDist ((p.2.val : ℝ) / (a : ℝ))) *
        (ggFactor (torusHt a p) (torusHt a (p.1 + 2 * p.2, p.2)) +
         ggFactor (torusHt a p) (torusHt a (p.1 - 2 * p.2, p.2)))
      ≤ 5 * Real.sqrt 2 := by
  set x : ℝ := (p.1.val : ℝ) / (a : ℝ)
  set y : ℝ := (p.2.val : ℝ) / (a : ℝ)
  set x₀ : ℝ := x - (⌊x + 1 / 2⌋ : ℤ)
  set y₀ : ℝ := y - (⌊y + 1 / 2⌋ : ℤ)
  have hx0_abs : |x₀| = phaseDist x := rfl
  have hy0_abs : |y₀| = phaseDist y := rfl
  obtain ⟨qx, hqx⟩ := zmod_two_mul_val_div a p.1
  obtain ⟨qy, hqy⟩ := zmod_two_mul_val_div a p.2
  have hrew_p1p : phaseDist (((p.2 + 2 * p.1).val : ℝ) / (a : ℝ)) = phaseDist (y₀ + 2 * x₀) := by
    rw [phaseDist_zmod_add, hqx]
    have : y + (2 * x + (qx : ℝ)) = (y₀ + 2 * x₀) + ((⌊y + 1 / 2⌋ + 2 * ⌊x + 1 / 2⌋ + qx : ℤ) : ℝ) := by
      dsimp [x₀, y₀]; push_cast; ring
    rw [this, phaseDist_add_int]
  have hrew_p1m : phaseDist (((p.2 - 2 * p.1).val : ℝ) / (a : ℝ)) = phaseDist (y₀ - 2 * x₀) := by
    rw [phaseDist_zmod_sub, hqx]
    have : y - (2 * x + (qx : ℝ)) = (y₀ - 2 * x₀) + ((⌊y + 1 / 2⌋ - 2 * ⌊x + 1 / 2⌋ - qx : ℤ) : ℝ) := by
      dsimp [x₀, y₀]; push_cast; ring
    rw [this, phaseDist_add_int]
  have hrew_p2p : phaseDist (((p.1 + 2 * p.2).val : ℝ) / (a : ℝ)) = phaseDist (x₀ + 2 * y₀) := by
    rw [phaseDist_zmod_add, hqy]
    have : x + (2 * y + (qy : ℝ)) = (x₀ + 2 * y₀) + ((⌊x + 1 / 2⌋ + 2 * ⌊y + 1 / 2⌋ + qy : ℤ) : ℝ) := by
      dsimp [x₀, y₀]; push_cast; ring
    rw [this, phaseDist_add_int]
  have hrew_p2m : phaseDist (((p.1 - 2 * p.2).val : ℝ) / (a : ℝ)) = phaseDist (x₀ - 2 * y₀) := by
    rw [phaseDist_zmod_sub, hqy]
    have : x - (2 * y + (qy : ℝ)) = (x₀ - 2 * y₀) + ((⌊x + 1 / 2⌋ - 2 * ⌊y + 1 / 2⌋ - qy : ℤ) : ℝ) := by
      dsimp [x₀, y₀]; push_cast; ring
    rw [this, phaseDist_add_int]
  -- Reduce to nonnegative α = |x₀|, β = |y₀| by sign symmetry, then WLOG α ≤ β.
  have hsym : ∀ (u v : ℝ),
      ggFactor (max |u| |v|) (max |u| (phaseDist (v + 2 * u))) +
      ggFactor (max |u| |v|) (max |u| (phaseDist (v - 2 * u))) =
      ggFactor (max |u| |v|) (max |u| (phaseDist (|v| + 2 * |u|))) +
      ggFactor (max |u| |v|) (max |u| (phaseDist (|v| - 2 * |u|))) := by
    intro u v
    rcases le_or_gt 0 u with hu | hu <;> rcases le_or_gt 0 v with hv | hv
    · rw [abs_of_nonneg hu, abs_of_nonneg hv]
    · rw [abs_of_nonneg hu, abs_of_neg hv]
      have h1 : phaseDist (v + 2 * u) = phaseDist (-v - 2 * u) := by
        rw [show -v - 2 * u = -(v + 2 * u) by ring, phaseDist_neg]
      have h2 : phaseDist (v - 2 * u) = phaseDist (-v + 2 * u) := by
        rw [show -v + 2 * u = -(v - 2 * u) by ring, phaseDist_neg]
      rw [h1, h2, add_comm]
    · rw [abs_of_neg hu, abs_of_nonneg hv]
      have h1 : v + 2 * (-u) = v - 2 * u := by ring
      have h2 : v - 2 * (-u) = v + 2 * u := by ring
      rw [h1, h2, add_comm]
    · rw [abs_of_neg hu, abs_of_neg hv]
      have h1 : phaseDist (v + 2 * u) = phaseDist (-v + 2 * (-u)) := by
        rw [show -v + 2 * (-u) = -(v + 2 * u) by ring, phaseDist_neg]
      have h2 : phaseDist (v - 2 * u) = phaseDist (-v - 2 * (-u)) := by
        rw [show -v - 2 * (-u) = -(v - 2 * u) by ring, phaseDist_neg]
      rw [h1, h2]
  have hsym2 : ∀ (u v : ℝ),
      ggFactor (max |u| |v|) (max (phaseDist (u + 2 * v)) |v|) +
      ggFactor (max |u| |v|) (max (phaseDist (u - 2 * v)) |v|) =
      ggFactor (max |u| |v|) (max (phaseDist (|u| + 2 * |v|)) |v|) +
      ggFactor (max |u| |v|) (max (phaseDist (|u| - 2 * |v|)) |v|) := by
    intro u v
    have h := hsym v u
    simp only [max_comm |v| |u|, max_comm |v| (phaseDist _)] at h
    exact h
  have hht : torusHt a p = max |x₀| |y₀| := rfl
  have hht1p : torusHt a (p.1, p.2 + 2 * p.1) = max |x₀| (phaseDist (y₀ + 2 * x₀)) := by
    unfold torusHt; dsimp only; rw [hrew_p1p]; rfl
  have hht1m : torusHt a (p.1, p.2 - 2 * p.1) = max |x₀| (phaseDist (y₀ - 2 * x₀)) := by
    unfold torusHt; dsimp only; rw [hrew_p1m]; rfl
  have hht2p : torusHt a (p.1 + 2 * p.2, p.2) = max (phaseDist (x₀ + 2 * y₀)) |y₀| := by
    unfold torusHt; dsimp only; rw [hrew_p2p]; rfl
  have hht2m : torusHt a (p.1 - 2 * p.2, p.2) = max (phaseDist (x₀ - 2 * y₀)) |y₀| := by
    unfold torusHt; dsimp only; rw [hrew_p2m]; rfl
  rw [hht, hht1p, hht1m, hht2p, hht2m, hsym x₀ y₀, hsym2 x₀ y₀, ← hx0_abs, ← hy0_abs]
  have hnz : 0 < max |x₀| |y₀| := by
    by_contra hle
    push Not at hle
    have hx0 : phaseDist x = 0 := le_antisymm (le_trans (le_max_left _ _) hle) (phaseDist_nonneg x)
    have hy0 : phaseDist y = 0 := le_antisymm (le_trans (le_max_right _ _) hle) (phaseDist_nonneg y)
    have hz_of_pd : ∀ t : ZMod a, phaseDist ((t.val : ℝ) / (a : ℝ)) = 0 → t = 0 := by
      intro t ht
      have h0 : 0 ≤ (t.val : ℝ) / (a : ℝ) := by positivity
      have h1 : (t.val : ℝ) / (a : ℝ) ≤ 1 := by
        rw [div_le_one (a_posR a)]; exact_mod_cast le_of_lt (ZMod.val_lt t)
      rw [phaseDist_eq_min_of_mem_Icc h0 h1] at ht
      have hmin := min_eq_iff.mp ht
      rcases hmin with ⟨hzero, _⟩ | ⟨hone, _⟩
      · have hv : t.val = 0 := by
          have : (t.val : ℝ) = 0 := (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt (a_posR a))
          exact_mod_cast this
        exact (ZMod.val_eq_zero t).mp hv
      · have hlt : (t.val : ℝ) / (a : ℝ) < 1 := by
          rw [div_lt_one (a_posR a)]; exact_mod_cast ZMod.val_lt t
        linarith
    exact hp (Prod.ext (hz_of_pd p.1 hx0) (hz_of_pd p.2 hy0))
  rcases le_total |x₀| |y₀| with hle | hle
  · rw [max_eq_right hle]
    have hβpos : 0 < |y₀| := by rwa [max_eq_right hle] at hnz
    exact gg_analytic_bound (abs_nonneg x₀) hle hβpos (phaseDist_le_half y)
  · rw [max_eq_left hle, add_comm]
    have hαpos : 0 < |x₀| := by rwa [max_eq_left hle] at hnz
    have h := gg_analytic_bound (abs_nonneg y₀) hle hαpos (phaseDist_le_half x)
    simpa only [max_comm (phaseDist _) |x₀|, max_comm |y₀| (phaseDist _)] using h

/-! ## 4. Spectral gap of the Margulis adjacency and lazy operators -/

/-- **Gabber–Galil Theorem**: for any `f : (ZMod a)² → ℂ` with mean zero,
    `‖⟨f, A f⟩‖ ≤ 5√2 · ‖f‖²`. -/
theorem margulis_quad_bound (f : Torus a → ℂ) (hmean : ∑ q : Torus a, f q = 0) :
    ‖∑ q : Torus a, starRingEnd ℂ (f q) * margulisAdj a f q‖ ≤
      (5 * Real.sqrt 2) * ∑ q : Torus a, ‖f q‖ ^ 2 := by
  have hpair : ∀ (π : Equiv.Perm (Torus a)),
      ∑ q : Torus a, starRingEnd ℂ (f q) * f (π.symm q) =
      starRingEnd ℂ (∑ q : Torus a, starRingEnd ℂ (f q) * f (π q)) := by
    intro π
    rw [map_sum]
    refine Fintype.sum_equiv π.symm _ _ (fun q => ?_)
    simp [mul_comm]
  have hadj_split :
      ∑ q : Torus a, starRingEnd ℂ (f q) * margulisAdj a f q =
      (∑ q : Torus a, starRingEnd ℂ (f q) * (f (margulisT1 a 0 q) + f (margulisT1 a 1 q))) +
      starRingEnd ℂ (∑ q : Torus a, starRingEnd ℂ (f q) * (f (margulisT1 a 0 q) + f (margulisT1 a 1 q))) +
      (∑ q : Torus a, starRingEnd ℂ (f q) * (f (margulisT2 a 0 q) + f (margulisT2 a 1 q))) +
      starRingEnd ℂ (∑ q : Torus a, starRingEnd ℂ (f q) * (f (margulisT2 a 0 q) + f (margulisT2 a 1 q))) := by
    unfold margulisAdj
    simp_rw [Fin.sum_univ_eight, margulisPerm]
    simp only [mul_add, Finset.sum_add_distrib, map_add, hpair]
    ring
  let g : Torus a → ℝ := fun p => ‖torusDFT a f p‖
  have hg0 : g (0, 0) = 0 := by
    simp [g, torusDFT_zero, hmean]
  have hT1_bound :
      ‖∑ q : Torus a, starRingEnd ℂ (f q) * (f (margulisT1 a 0 q) + f (margulisT1 a 1 q))‖ ≤
        2 * ∑ p : Torus a, Real.cos (Real.pi * phaseDist ((p.1.val : ℝ) / (a : ℝ))) *
          g p * g (p.1, p.2 - 2 * p.1) := by
    have hpl :
        ∑ q : Torus a, starRingEnd ℂ (f q) * (f (margulisT1 a 0 q) + f (margulisT1 a 1 q)) =
        ∑ p : Torus a,
          ((1 : ℂ) + zmodExp a p.1) * starRingEnd ℂ (torusDFT a f p) *
            torusDFT a f (p.1, p.2 - 2 * p.1) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      change (∑ q : Torus a, starRingEnd ℂ (f q) * (f ∘ margulisT1 a 0) q) +
          (∑ q : Torus a, starRingEnd ℂ (f q) * (f ∘ margulisT1 a 1) q) = _
      rw [← torus_plancherel a f (f ∘ margulisT1 a 0), ← torus_plancherel a f (f ∘ margulisT1 a 1),
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro p _
      rw [torusDFT_comp_margulisT1, torusDFT_comp_margulisT1, zero_mul, one_mul, zmodExp_zero, one_mul]
      ring
    rw [hpl]
    calc
      ‖∑ p : Torus a, ((1 : ℂ) + zmodExp a p.1) * starRingEnd ℂ (torusDFT a f p) *
            torusDFT a f (p.1, p.2 - 2 * p.1)‖
          ≤ ∑ p : Torus a, ‖((1 : ℂ) + zmodExp a p.1) * starRingEnd ℂ (torusDFT a f p) *
              torusDFT a f (p.1, p.2 - 2 * p.1)‖ := norm_sum_le _ _
      _ = 2 * ∑ p : Torus a, Real.cos (Real.pi * phaseDist ((p.1.val : ℝ) / (a : ℝ))) *
            g p * g (p.1, p.2 - 2 * p.1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _
        simp only [norm_mul, Complex.norm_conj, g]
        have hnorm1 : ‖(1 : ℂ) + zmodExp a p.1‖ =
            2 * Real.cos (Real.pi * phaseDist ((p.1.val : ℝ) / (a : ℝ))) := by
          unfold zmodExp
          have hrew : (2 : ℂ) * Real.pi * Complex.I * (p.1.val : ℝ) / (a : ℝ) =
              2 * Real.pi * Complex.I * (((p.1.val : ℝ) / (a : ℝ) : ℝ) : ℂ) := by
            push_cast; ring
          rw [hrew, norm_one_add_exp_two_pi_mul_I]
        rw [hnorm1]; ring
  have hT2_bound :
      ‖∑ q : Torus a, starRingEnd ℂ (f q) * (f (margulisT2 a 0 q) + f (margulisT2 a 1 q))‖ ≤
        2 * ∑ p : Torus a, Real.cos (Real.pi * phaseDist ((p.2.val : ℝ) / (a : ℝ))) *
          g p * g (p.1 - 2 * p.2, p.2) := by
    have hpl :
        ∑ q : Torus a, starRingEnd ℂ (f q) * (f (margulisT2 a 0 q) + f (margulisT2 a 1 q)) =
        ∑ p : Torus a,
          ((1 : ℂ) + zmodExp a p.2) * starRingEnd ℂ (torusDFT a f p) *
            torusDFT a f (p.1 - 2 * p.2, p.2) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      change (∑ q : Torus a, starRingEnd ℂ (f q) * (f ∘ margulisT2 a 0) q) +
          (∑ q : Torus a, starRingEnd ℂ (f q) * (f ∘ margulisT2 a 1) q) = _
      rw [← torus_plancherel a f (f ∘ margulisT2 a 0), ← torus_plancherel a f (f ∘ margulisT2 a 1),
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro p _
      rw [torusDFT_comp_margulisT2, torusDFT_comp_margulisT2, zero_mul, one_mul, zmodExp_zero, one_mul]
      ring
    rw [hpl]
    calc
      ‖∑ p : Torus a, ((1 : ℂ) + zmodExp a p.2) * starRingEnd ℂ (torusDFT a f p) *
            torusDFT a f (p.1 - 2 * p.2, p.2)‖
          ≤ ∑ p : Torus a, ‖((1 : ℂ) + zmodExp a p.2) * starRingEnd ℂ (torusDFT a f p) *
              torusDFT a f (p.1 - 2 * p.2, p.2)‖ := norm_sum_le _ _
      _ = 2 * ∑ p : Torus a, Real.cos (Real.pi * phaseDist ((p.2.val : ℝ) / (a : ℝ))) *
            g p * g (p.1 - 2 * p.2, p.2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _
        simp only [norm_mul, Complex.norm_conj, g]
        have hnorm2 : ‖(1 : ℂ) + zmodExp a p.2‖ =
            2 * Real.cos (Real.pi * phaseDist ((p.2.val : ℝ) / (a : ℝ))) := by
          unfold zmodExp
          have hrew : (2 : ℂ) * Real.pi * Complex.I * (p.2.val : ℝ) / (a : ℝ) =
              2 * Real.pi * Complex.I * (((p.2.val : ℝ) / (a : ℝ) : ℝ) : ℂ) := by
            push_cast; ring
          rw [hrew, norm_one_add_exp_two_pi_mul_I]
        rw [hnorm2]; ring
  -- AM-GM reindexing lemma for a weight-preserving permutation σ
  have hamgm : ∀ (w : Torus a → ℝ) (σ : Equiv.Perm (Torus a)),
      (∀ p, 0 ≤ w p) → (∀ p, w (σ p) = w p) →
      4 * ∑ p : Torus a, w p * g p * g (σ p) ≤
        2 * ∑ p : Torus a, w p *
          (ggFactor (torusHt a p) (torusHt a (σ p)) +
           ggFactor (torusHt a p) (torusHt a (σ.symm p))) * g p ^ 2 := by
    intro w σ hw hwinv
    have hpt : ∀ p : Torus a,
        4 * (w p * g p * g (σ p)) ≤
          2 * w p * (ggFactor (torusHt a p) (torusHt a (σ p)) * g p ^ 2 +
            ggFactor (torusHt a (σ p)) (torusHt a p) * g (σ p) ^ 2) := by
      intro p
      set α := ggFactor (torusHt a p) (torusHt a (σ p))
      set β := ggFactor (torusHt a (σ p)) (torusHt a p)
      have hαβ : α * β = 1 := ggFactor_mul_symm _ _
      have hαp : 0 < α := ggFactor_pos _ _
      have hsq : 0 ≤ (α * g p - g (σ p)) ^ 2 := sq_nonneg _
      have h2 : 2 * g p * g (σ p) ≤ α * g p ^ 2 + β * g (σ p) ^ 2 := by
        have hmul : 0 ≤ α * (g p) ^ 2 + α⁻¹ * (g (σ p)) ^ 2 - 2 * g p * g (σ p) := by
          have : α * (g p) ^ 2 + α⁻¹ * (g (σ p)) ^ 2 - 2 * g p * g (σ p) =
              α⁻¹ * (α * g p - g (σ p)) ^ 2 := by
            field_simp [ne_of_gt hαp]; ring
          rw [this]; positivity
        have hβeq : β = α⁻¹ := eq_inv_of_mul_eq_one_right hαβ
        rw [hβeq]; linarith
      have hwp := hw p
      nlinarith
    have hsum1 : 4 * ∑ p : Torus a, w p * g p * g (σ p) ≤
        2 * ∑ p : Torus a, w p * ggFactor (torusHt a p) (torusHt a (σ p)) * g p ^ 2 +
        2 * ∑ p : Torus a, w p * ggFactor (torusHt a (σ p)) (torusHt a p) * g (σ p) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro p _
      linarith [hpt p]
    have hreindex :
        ∑ p : Torus a, w p * ggFactor (torusHt a (σ p)) (torusHt a p) * g (σ p) ^ 2 =
        ∑ q : Torus a, w q * ggFactor (torusHt a q) (torusHt a (σ.symm q)) * g q ^ 2 := by
      refine Fintype.sum_equiv σ _ _ (fun p => ?_)
      simp [hwinv p]
    rw [hreindex, ← mul_add, ← Finset.sum_add_distrib] at hsum1
    refine hsum1.trans_eq ?_
    congr 1; apply Finset.sum_congr rfl; intro p _; ring
  have hcos_nn : ∀ t : ZMod a, 0 ≤ Real.cos (Real.pi * phaseDist ((t.val : ℝ) / (a : ℝ))) := by
    intro t
    apply Real.cos_nonneg_of_mem_Icc
    have h1 := phaseDist_nonneg ((t.val : ℝ) / (a : ℝ))
    have h2 := phaseDist_le_half ((t.val : ℝ) / (a : ℝ))
    have hpi := Real.pi_pos
    constructor <;> nlinarith
  have hS1 := hamgm (fun p => Real.cos (Real.pi * phaseDist ((p.1.val : ℝ) / (a : ℝ))))
    (margulisT2 a 0).symm (fun p => hcos_nn p.1) (fun _ => rfl)
  have hS2 := hamgm (fun p => Real.cos (Real.pi * phaseDist ((p.2.val : ℝ) / (a : ℝ))))
    (margulisT1 a 0).symm (fun p => hcos_nn p.2) (fun _ => rfl)
  -- Wait: `(margulisT2 a 0).symm p = (p.1, p.2 - 2 * p.1)` and `(margulisT1 a 0).symm p = (p.1 - 2 * p.2, p.2)`!
  have hnorm_adj :
      ‖∑ q : Torus a, starRingEnd ℂ (f q) * margulisAdj a f q‖ ≤
        4 * ∑ p : Torus a, Real.cos (Real.pi * phaseDist ((p.1.val : ℝ) / (a : ℝ))) *
          g p * g (p.1, p.2 - 2 * p.1) +
        4 * ∑ p : Torus a, Real.cos (Real.pi * phaseDist ((p.2.val : ℝ) / (a : ℝ))) *
          g p * g (p.1 - 2 * p.2, p.2) := by
    rw [hadj_split]
    have htri : ∀ z₁ z₂ : ℂ, ‖z₁ + starRingEnd ℂ z₁ + z₂ + starRingEnd ℂ z₂‖ ≤
        2 * ‖z₁‖ + 2 * ‖z₂‖ := by
      intro z₁ z₂
      calc
        ‖z₁ + starRingEnd ℂ z₁ + z₂ + starRingEnd ℂ z₂‖
            = ‖(z₁ + starRingEnd ℂ z₁) + (z₂ + starRingEnd ℂ z₂)‖ := by ring_nf
        _ ≤ ‖z₁ + starRingEnd ℂ z₁‖ + ‖z₂ + starRingEnd ℂ z₂‖ := norm_add_le _ _
        _ ≤ (‖z₁‖ + ‖starRingEnd ℂ z₁‖) + (‖z₂‖ + ‖starRingEnd ℂ z₂‖) :=
            add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ = 2 * ‖z₁‖ + 2 * ‖z₂‖ := by simp only [Complex.norm_conj]; ring
    linarith [htri
      (∑ q : Torus a, starRingEnd ℂ (f q) * (f (margulisT1 a 0 q) + f (margulisT1 a 1 q)))
      (∑ q : Torus a, starRingEnd ℂ (f q) * (f (margulisT2 a 0 q) + f (margulisT2 a 1 q))),
      hT1_bound, hT2_bound]
  have hcomb :
      ‖∑ q : Torus a, starRingEnd ℂ (f q) * margulisAdj a f q‖ ≤
        ∑ p : Torus a, (5 * Real.sqrt 2) * g p ^ 2 := by
    have hS1' : 4 * ∑ p : Torus a, Real.cos (Real.pi * phaseDist ((p.1.val : ℝ) / (a : ℝ))) *
          g p * g (p.1, p.2 - 2 * p.1) ≤
        ∑ p : Torus a, 2 * Real.cos (Real.pi * phaseDist ((p.1.val : ℝ) / (a : ℝ))) *
          (ggFactor (torusHt a p) (torusHt a (p.1, p.2 + 2 * p.1)) +
           ggFactor (torusHt a p) (torusHt a (p.1, p.2 - 2 * p.1))) * g p ^ 2 := by
      have h1 : ∀ p : Torus a, (margulisT2 a 0).symm p = (p.1, p.2 - 2 * p.1) := by
        intro p; simp [margulisT2]
      have h2 : ∀ p : Torus a, (margulisT2 a 0) p = (p.1, p.2 + 2 * p.1) := by
        intro p; simp [margulisT2]
      simpa only [Equiv.symm_symm, h1, h2, add_comm, Finset.mul_sum, mul_assoc] using hS1
    have hS2' : 4 * ∑ p : Torus a, Real.cos (Real.pi * phaseDist ((p.2.val : ℝ) / (a : ℝ))) *
          g p * g (p.1 - 2 * p.2, p.2) ≤
        ∑ p : Torus a, 2 * Real.cos (Real.pi * phaseDist ((p.2.val : ℝ) / (a : ℝ))) *
          (ggFactor (torusHt a p) (torusHt a (p.1 + 2 * p.2, p.2)) +
           ggFactor (torusHt a p) (torusHt a (p.1 - 2 * p.2, p.2))) * g p ^ 2 := by
      have h1 : ∀ p : Torus a, (margulisT1 a 0).symm p = (p.1 - 2 * p.2, p.2) := by
        intro p; simp [margulisT1]
      have h2 : ∀ p : Torus a, (margulisT1 a 0) p = (p.1 + 2 * p.2, p.2) := by
        intro p; simp [margulisT1]
      simpa only [Equiv.symm_symm, h1, h2, add_comm, Finset.mul_sum, mul_assoc] using hS2
    calc
      ‖∑ q : Torus a, starRingEnd ℂ (f q) * margulisAdj a f q‖
          ≤ ∑ p : Torus a,
              (2 * Real.cos (Real.pi * phaseDist ((p.1.val : ℝ) / (a : ℝ))) *
                (ggFactor (torusHt a p) (torusHt a (p.1, p.2 + 2 * p.1)) +
                 ggFactor (torusHt a p) (torusHt a (p.1, p.2 - 2 * p.1))) +
               2 * Real.cos (Real.pi * phaseDist ((p.2.val : ℝ) / (a : ℝ))) *
                (ggFactor (torusHt a p) (torusHt a (p.1 + 2 * p.2, p.2)) +
                 ggFactor (torusHt a p) (torusHt a (p.1 - 2 * p.2, p.2)))) * g p ^ 2 := by
            have hle := add_le_add hS1' hS2'
            refine hnorm_adj.trans (hle.trans_eq ?_)
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ ∑ p : Torus a, (5 * Real.sqrt 2) * g p ^ 2 := by
            apply Finset.sum_le_sum; intro p _
            by_cases hp : p = (0, 0)
            · subst hp; simp [hg0]
            · exact mul_le_mul_of_nonneg_right (gg_pointwise_bound a p hp) (sq_nonneg _)
  rw [← Finset.mul_sum, torus_parseval] at hcomb
  exact hcomb

/-! ## 5. Lazy Margulis walk, powers, polarization, and expander mixing -/

/-- The 16 permutations of the lazy Margulis walk (8 identity loops + 8 Margulis steps). -/
def lazyMargulisPerm (i : Fin 16) : Equiv.Perm (Torus a) :=
  if h : i.val < 8 then margulisPerm a ⟨i.val, h⟩ else Equiv.refl _

/-- Normalized lazy Margulis transition operator `(I + A / 8) / 2`. -/
noncomputable def lazyMargulisOp (f : Torus a → ℂ) (p : Torus a) : ℂ :=
  ((16 : ℂ)⁻¹) * ∑ i : Fin 16, f (lazyMargulisPerm a i p)

/-- One-step spectral contraction constant `(1 + 5√2 / 8) / 2 < 1`. -/
noncomputable def lazyMargulisRate : ℝ := (1 + 5 * Real.sqrt 2 / 8) / 2

theorem lazyMargulisRate_pos : 0 < lazyMargulisRate := by
  unfold lazyMargulisRate; positivity

theorem lazyMargulisRate_lt_one : lazyMargulisRate < 1 := by
  unfold lazyMargulisRate
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have : 5 * Real.sqrt 2 < 8 := by nlinarith [Real.sqrt_nonneg 2]
  linarith

omit [NeZero a] in
theorem lazyMargulisOp_eq (f : Torus a → ℂ) (p : Torus a) :
    lazyMargulisOp a f p = (1 / 2 : ℂ) * f p + (1 / 16 : ℂ) * margulisAdj a f p := by
  unfold lazyMargulisOp margulisAdj
  have hsplit : ∑ i : Fin 16, f (lazyMargulisPerm a i p) =
      (∑ j : Fin 8, f (margulisPerm a j p)) + 8 * f p := by
    rw [Fin.sum_univ_add (a := 8) (b := 8)]
    have hleft : ∑ j : Fin 8, f (lazyMargulisPerm a (Fin.castAdd 8 j) p) =
        ∑ j : Fin 8, f (margulisPerm a j p) := by
      apply Finset.sum_congr rfl; intro j _
      simp [lazyMargulisPerm, j.isLt]
    have hright : ∑ j : Fin 8, f (lazyMargulisPerm a (Fin.natAdd 8 j) p) = 8 * f p := by
      have hloop : ∀ j : Fin 8, lazyMargulisPerm a (Fin.natAdd 8 j) p = p := by
        intro j
        simp [lazyMargulisPerm]
      simp_rw [hloop]
      simp
    rw [hleft, hright]
  rw [hsplit]
  ring

theorem lazyMargulisOp_sum (f : Torus a → ℂ) :
    ∑ p : Torus a, lazyMargulisOp a f p = ∑ p : Torus a, f p := by
  unfold lazyMargulisOp
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hperm : ∀ i : Fin 16, ∑ p : Torus a, f (lazyMargulisPerm a i p) = ∑ p : Torus a, f p :=
    fun i => Fintype.sum_equiv (lazyMargulisPerm a i) _ _ (fun _ => rfl)
  simp [hperm]

theorem lazyMargulisOp_selfAdjoint (f g : Torus a → ℂ) :
    ∑ p : Torus a, starRingEnd ℂ (f p) * lazyMargulisOp a g p =
      ∑ p : Torus a, starRingEnd ℂ (lazyMargulisOp a f p) * g p := by
  have hpair : ∀ (π : Equiv.Perm (Torus a)),
      ∑ p : Torus a, starRingEnd ℂ (f p) * g (π p) =
      ∑ p : Torus a, starRingEnd ℂ (f (π.symm p)) * g p := by
    intro π
    refine Fintype.sum_equiv π _ _ (fun p => ?_)
    simp
  have hadj : ∑ p : Torus a, starRingEnd ℂ (f p) * margulisAdj a g p =
      ∑ p : Torus a, starRingEnd ℂ (margulisAdj a f p) * g p := by
    have hlhs : ∑ p : Torus a, starRingEnd ℂ (f p) * margulisAdj a g p =
        ∑ i : Fin 8, ∑ p : Torus a, starRingEnd ℂ (f p) * g (margulisPerm a i p) := by
      unfold margulisAdj
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have hrhs : ∑ p : Torus a, starRingEnd ℂ (margulisAdj a f p) * g p =
        ∑ i : Fin 8, ∑ p : Torus a, starRingEnd ℂ (f (margulisPerm a i p)) * g p := by
      unfold margulisAdj
      simp_rw [map_sum, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hlhs, hrhs, Fin.sum_univ_eight, Fin.sum_univ_eight]
    simp only [margulisPerm]
    simp_rw [hpair, Equiv.symm_symm]
    ring
  simp_rw [lazyMargulisOp_eq, mul_add, map_add, add_mul, map_mul, map_div₀, map_one, map_ofNat,
    Finset.sum_add_distrib]
  have h1 : ∑ p : Torus a, starRingEnd ℂ (f p) * ((1 / 2 : ℂ) * g p) =
      ∑ p : Torus a, (1 / 2 : ℂ) * starRingEnd ℂ (f p) * g p :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  have h2 : ∑ p : Torus a, starRingEnd ℂ (f p) * ((1 / 16 : ℂ) * margulisAdj a g p) =
      (1 / 16 : ℂ) * ∑ p : Torus a, starRingEnd ℂ (f p) * margulisAdj a g p := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
  have h3 : ∑ p : Torus a, (1 / 16 : ℂ) * starRingEnd ℂ (margulisAdj a f p) * g p =
      (1 / 16 : ℂ) * ∑ p : Torus a, starRingEnd ℂ (margulisAdj a f p) * g p := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
  rw [h1, h2, h3, hadj]

theorem lazyMargulisOp_quad_bound (f : Torus a → ℂ) (hmean : ∑ p : Torus a, f p = 0) :
    ‖∑ p : Torus a, starRingEnd ℂ (f p) * lazyMargulisOp a f p‖ ≤
      lazyMargulisRate * ∑ p : Torus a, ‖f p‖ ^ 2 := by
  have hrew : ∑ p : Torus a, starRingEnd ℂ (f p) * lazyMargulisOp a f p =
      (1 / 2 : ℂ) * (∑ p : Torus a, starRingEnd ℂ (f p) * f p) +
      (1 / 16 : ℂ) * (∑ p : Torus a, starRingEnd ℂ (f p) * margulisAdj a f p) := by
    simp_rw [lazyMargulisOp_eq, mul_add, Finset.sum_add_distrib]
    congr 1 <;> (rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring)
  rw [hrew]
  have hself : ‖∑ p : Torus a, starRingEnd ℂ (f p) * f p‖ = ∑ p : Torus a, ‖f p‖ ^ 2 := by
    have hreal : ∑ p : Torus a, starRingEnd ℂ (f p) * f p = ((∑ p : Torus a, ‖f p‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      apply Finset.sum_congr rfl; intro p _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  have htri := norm_add_le
    ((1 / 2 : ℂ) * ∑ p : Torus a, starRingEnd ℂ (f p) * f p)
    ((1 / 16 : ℂ) * ∑ p : Torus a, starRingEnd ℂ (f p) * margulisAdj a f p)
  have hq := margulis_quad_bound a f hmean
  simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat, hself] at htri
  unfold lazyMargulisRate
  linarith

/-- Polarization lemma: for `lazyMargulisOp`, quadratic bound `γ` on mean-zero functions implies
    `L²` operator-norm bound `γ` on mean-zero functions. -/
theorem lazyMargulisOp_l2_bound (f : Torus a → ℂ) (hmean : ∑ p : Torus a, f p = 0) :
    ∑ p : Torus a, ‖lazyMargulisOp a f p‖ ^ 2 ≤
      lazyMargulisRate ^ 2 * ∑ p : Torus a, ‖f p‖ ^ 2 := by
  set Tf := lazyMargulisOp a f
  set normSqF : ℝ := ∑ p : Torus a, ‖f p‖ ^ 2
  set normSqTf : ℝ := ∑ p : Torus a, ‖Tf p‖ ^ 2
  have hnnF : 0 ≤ normSqF := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hnnTf : 0 ≤ normSqTf := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hTf0 : normSqTf = 0
  · rw [hTf0]; positivity
  have hTf_pos : 0 < normSqTf := lt_of_le_of_ne hnnTf (Ne.symm hTf0)
  have hF_pos : 0 < normSqF := by
    by_contra hle
    push Not at hle
    have h0 : normSqF = 0 := le_antisymm hle hnnF
    have hf0 : ∀ p, f p = 0 := by
      intro p
      have hp0 : ‖f p‖ ^ 2 = 0 := by
        have := Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg ‖f q‖) |>.mp h0 p (Finset.mem_univ p)
        exact this
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp0)
    have hTf_eq : ∀ p, Tf p = 0 := by intro p; simp [Tf, lazyMargulisOp, hf0]
    have : normSqTf = 0 := by simp [normSqTf, hTf_eq]
    linarith
  set c : ℝ := Real.sqrt (normSqTf / normSqF)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hTf_pos hF_pos)
  have hc_sq : c ^ 2 * normSqF = normSqTf := by
    rw [Real.sq_sqrt (div_nonneg hnnTf hnnF)]
    exact div_mul_cancel₀ _ (ne_of_gt hF_pos)
  let u1 : Torus a → ℂ := fun p => (c : ℂ) * f p + Tf p
  let u2 : Torus a → ℂ := fun p => (c : ℂ) * f p - Tf p
  have hmeanTf : ∑ p : Torus a, Tf p = 0 := by rw [lazyMargulisOp_sum, hmean]
  have hmean1 : ∑ p : Torus a, u1 p = 0 := by
    simp [u1, Finset.sum_add_distrib, ← Finset.mul_sum, hmean, hmeanTf]
  have hmean2 : ∑ p : Torus a, u2 p = 0 := by
    simp [u2, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean, hmeanTf]
  have hq1 := lazyMargulisOp_quad_bound a u1 hmean1
  have hq2 := lazyMargulisOp_quad_bound a u2 hmean2
  have hlin1 : ∀ p, lazyMargulisOp a u1 p = (c : ℂ) * Tf p + lazyMargulisOp a Tf p := by
    intro p; simp only [u1, Tf, lazyMargulisOp, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hlin2 : ∀ p, lazyMargulisOp a u2 p = (c : ℂ) * Tf p - lazyMargulisOp a Tf p := by
    intro p; simp only [u2, Tf, lazyMargulisOp, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hdiff_eq :
      (∑ p : Torus a, starRingEnd ℂ (u1 p) * lazyMargulisOp a u1 p) -
      (∑ p : Torus a, starRingEnd ℂ (u2 p) * lazyMargulisOp a u2 p) =
      ((4 * c * normSqTf : ℝ) : ℂ) := by
    have hsa : ∑ p : Torus a, starRingEnd ℂ (f p) * lazyMargulisOp a Tf p =
        ∑ p : Torus a, starRingEnd ℂ (Tf p) * Tf p := lazyMargulisOp_selfAdjoint a f Tf
    have hcomb :
        (∑ p : Torus a, starRingEnd ℂ (u1 p) * lazyMargulisOp a u1 p) -
        (∑ p : Torus a, starRingEnd ℂ (u2 p) * lazyMargulisOp a u2 p) =
        2 * (c : ℂ) * (∑ p : Torus a, starRingEnd ℂ (f p) * lazyMargulisOp a Tf p) +
        2 * (c : ℂ) * (∑ p : Torus a, starRingEnd ℂ (Tf p) * Tf p) := by
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ p, starRingEnd ℂ (u1 p) * lazyMargulisOp a u1 p -
          starRingEnd ℂ (u2 p) * lazyMargulisOp a u2 p =
          2 * (c : ℂ) * (starRingEnd ℂ (f p) * lazyMargulisOp a Tf p) +
          2 * (c : ℂ) * (starRingEnd ℂ (Tf p) * Tf p) := by
        intro p
        rw [hlin1 p, hlin2 p]
        simp only [u1, u2, map_add, map_sub, map_mul, Complex.conj_ofReal]
        ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcomb, hsa]
    have hnormC : ∑ p : Torus a, starRingEnd ℂ (Tf p) * Tf p = ((normSqTf : ℝ) : ℂ) := by
      dsimp [normSqTf]; push_cast
      apply Finset.sum_congr rfl; intro p _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hnormC]; push_cast; ring
  have hpara : (∑ p : Torus a, ‖u1 p‖ ^ 2) + (∑ p : Torus a, ‖u2 p‖ ^ 2) = 4 * normSqTf := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ p : Torus a, ‖u1 p‖ ^ 2 + ‖u2 p‖ ^ 2 = 2 * c ^ 2 * ‖f p‖ ^ 2 + 2 * ‖Tf p‖ ^ 2 := by
      intro p
      have hsq : ∀ z w : ℂ, ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
        intro z w
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
        ring
      have hp := hsq ((c : ℂ) * f p) (Tf p)
      simp only [u1, u2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos] at hp ⊢
      nlinarith
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [hc_sq]
  have h4c : 4 * c * normSqTf ≤ lazyMargulisRate * (4 * normSqTf) := by
    have h1 : 4 * c * normSqTf = ‖((4 * c * normSqTf : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [h1, ← hdiff_eq]
    calc
      ‖(∑ p : Torus a, starRingEnd ℂ (u1 p) * lazyMargulisOp a u1 p) -
          (∑ p : Torus a, starRingEnd ℂ (u2 p) * lazyMargulisOp a u2 p)‖
          ≤ ‖∑ p : Torus a, starRingEnd ℂ (u1 p) * lazyMargulisOp a u1 p‖ +
            ‖∑ p : Torus a, starRingEnd ℂ (u2 p) * lazyMargulisOp a u2 p‖ := norm_sub_le _ _
      _ ≤ lazyMargulisRate * ∑ p : Torus a, ‖u1 p‖ ^ 2 +
            lazyMargulisRate * ∑ p : Torus a, ‖u2 p‖ ^ 2 := add_le_add hq1 hq2
      _ = lazyMargulisRate * (4 * normSqTf) := by rw [← mul_add, hpara]
  have hc_le : c ≤ lazyMargulisRate := by nlinarith
  have hc_sq_le : c ^ 2 ≤ lazyMargulisRate ^ 2 := by nlinarith [lazyMargulisRate_pos]
  nlinarith [hc_sq]

/-- Iterated `s`-step lazy Margulis transition operator. -/
noncomputable def lazyMargulisPow (s : ℕ) : (Torus a → ℂ) → (Torus a → ℂ) :=
  (lazyMargulisOp a)^[s]

omit [NeZero a] in
theorem lazyMargulisPow_succ (s : ℕ) (f : Torus a → ℂ) :
    lazyMargulisPow a (s + 1) f = lazyMargulisOp a (lazyMargulisPow a s f) :=
  Function.iterate_succ_apply' (lazyMargulisOp a) s f

theorem lazyMargulisPow_sum (s : ℕ) (f : Torus a → ℂ) :
    ∑ p : Torus a, lazyMargulisPow a s f p = ∑ p : Torus a, f p := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [lazyMargulisPow_succ, lazyMargulisOp_sum, ih]

theorem lazyMargulisPow_l2_bound (s : ℕ) (f : Torus a → ℂ) (hmean : ∑ p : Torus a, f p = 0) :
    ∑ p : Torus a, ‖lazyMargulisPow a s f p‖ ^ 2 ≤
      (lazyMargulisRate ^ s) ^ 2 * ∑ p : Torus a, ‖f p‖ ^ 2 := by
  induction s with
  | zero => simp [lazyMargulisPow]
  | succ s ih =>
    rw [lazyMargulisPow_succ]
    have hmean_s : ∑ p : Torus a, lazyMargulisPow a s f p = 0 := by
      rw [lazyMargulisPow_sum, hmean]
    have hstep := lazyMargulisOp_l2_bound a (lazyMargulisPow a s f) hmean_s
    calc
      ∑ p : Torus a, ‖lazyMargulisOp a (lazyMargulisPow a s f) p‖ ^ 2
          ≤ lazyMargulisRate ^ 2 * ∑ p : Torus a, ‖lazyMargulisPow a s f p‖ ^ 2 := hstep
      _ ≤ lazyMargulisRate ^ 2 * ((lazyMargulisRate ^ s) ^ 2 * ∑ p : Torus a, ‖f p‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = (lazyMargulisRate ^ (s + 1)) ^ 2 * ∑ p : Torus a, ‖f p‖ ^ 2 := by
          rw [pow_succ]; ring

/-- Permutation induced by a sequence of `s` lazy Margulis step labels. -/
def lazyMargulisWordPerm : ∀ {s : ℕ}, (Fin s → Fin 16) → Equiv.Perm (Torus a)
  | 0, _ => Equiv.refl _
  | _ + 1, w => (lazyMargulisPerm a (w 0)).trans (lazyMargulisWordPerm (fun i => w i.succ))

omit [NeZero a] in
theorem lazyMargulisPow_eq_avg (s : ℕ) (f : Torus a → ℂ) (p : Torus a) :
    lazyMargulisPow a s f p =
      ((16 ^ s : ℕ) : ℂ)⁻¹ * ∑ w : Fin s → Fin 16, f (lazyMargulisWordPerm a w p) := by
  induction s generalizing p with
  | zero =>
    simp [lazyMargulisPow, lazyMargulisWordPerm]
  | succ s ih =>
    rw [lazyMargulisPow_succ]
    unfold lazyMargulisOp
    simp_rw [ih]
    rw [← Finset.mul_sum, ← mul_assoc]
    have hinv : ((16 : ℂ)⁻¹ * ((16 ^ s : ℕ) : ℂ)⁻¹) = ((16 ^ (s + 1) : ℕ) : ℂ)⁻¹ := by
      push_cast [pow_succ]; rw [mul_inv, mul_comm]
    rw [hinv]
    congr 1
    let e : (Fin 16 × (Fin s → Fin 16)) ≃ (Fin (s + 1) → Fin 16) :=
      (Fin.consEquiv (fun _ : Fin (s + 1) => Fin 16))
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ (fun x => ?_)
    simp [e, lazyMargulisWordPerm]

/-- **Expander mixing / joint-hit inequality** for `t ≥ 1` steps of the `s`-power lazy Margulis
    walk (`lossless.md`): if `lazyMargulisRate ^ s ≤ lam`, then for any subsets `S₁, S₂` of
    densities `f₁, f₂`, the joint hit probability is at most `f₁ * f₂ + lam * √(f₁ * f₂)`. -/
theorem lazyMargulis_joint_hit_le {s t : ℕ} (ht : 1 ≤ t) {lam : ℝ}
    (hlam : lazyMargulisRate ^ s ≤ lam) (S₁ S₂ : Finset (Torus a)) :
    let N : ℝ := (a : ℝ) ^ 2
    let f₁ : ℝ := (S₁.card : ℝ) / N
    let f₂ : ℝ := (S₂.card : ℝ) / N
    ((∑ p : Torus a, if p ∈ S₁ then
        (∑ w : Fin (t * s) → Fin 16, if lazyMargulisWordPerm a w p ∈ S₂ then (1 : ℝ) else 0)
      else 0) / (N * (16 : ℝ) ^ (t * s))) ≤ f₁ * f₂ + lam * Real.sqrt (f₁ * f₂) := by
  dsimp only
  set N : ℝ := (a : ℝ) ^ 2
  have hNpos : 0 < N := sq_pos_of_pos (a_posR a)
  set f₁ : ℝ := (S₁.card : ℝ) / N
  set f₂ : ℝ := (S₂.card : ℝ) / N
  let g₁ : Torus a → ℂ := fun p => (if p ∈ S₁ then (1 : ℂ) else 0) - (f₁ : ℂ)
  let g₂ : Torus a → ℂ := fun p => (if p ∈ S₂ then (1 : ℂ) else 0) - (f₂ : ℂ)
  have hcardT : (Fintype.card (Torus a) : ℝ) = N := by
    simp [Torus, N, sq]
  have hmean1 : ∑ p : Torus a, g₁ p = 0 := by
    simp only [g₁, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    have hN : (Fintype.card (Torus a) : ℂ) = (N : ℂ) := by exact_mod_cast hcardT
    rw [hN]; dsimp [f₁]; push_cast; field_simp [ne_of_gt hNpos]; ring
  have hmean2 : ∑ p : Torus a, g₂ p = 0 := by
    simp only [g₂, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    have hN : (Fintype.card (Torus a) : ℂ) = (N : ℂ) := by exact_mod_cast hcardT
    rw [hN]; dsimp [f₂]; push_cast; field_simp [ne_of_gt hNpos]; ring
  have hnorm1 : ∑ p : Torus a, ‖g₁ p‖ ^ 2 ≤ N * f₁ := by
    have hval : ∑ p : Torus a, ‖g₁ p‖ ^ 2 = N * f₁ * (1 - f₁) := by
      have hpt : ∀ p : Torus a, ‖g₁ p‖ ^ 2 =
          if p ∈ S₁ then (1 - f₁) ^ 2 else f₁ ^ 2 := by
        intro p
        by_cases hp : p ∈ S₁
        · simp only [g₁, hp, ↓reduceIte]
          rw [show (1 : ℂ) - (f₁ : ℂ) = ((1 - f₁ : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · simp only [g₁, hp, ↓reduceIte, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hpt, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
      have h1 : (Finset.univ.filter (· ∈ S₁)).card = S₁.card := by simp
      have h2 : ((Finset.univ.filter (· ∉ S₁)).card : ℝ) = N - (S₁.card : ℝ) := by
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Torus a))) (p := (· ∈ S₁))
        rw [Finset.card_univ, h1] at hsum
        have hR : (S₁.card : ℝ) + ((Finset.univ.filter (· ∉ S₁)).card : ℝ) = N := by
          rw [← hcardT]; exact_mod_cast hsum
        linarith
      rw [h1, h2]
      have hS1 : (S₁.card : ℝ) = N * f₁ := by dsimp [f₁]; field_simp [ne_of_gt hNpos]
      rw [hS1]; ring
    rw [hval]
    have hNnn : 0 ≤ N * f₁ ^ 2 := by positivity
    nlinarith
  have hnorm2 : ∑ p : Torus a, ‖g₂ p‖ ^ 2 ≤ N * f₂ := by
    have hval : ∑ p : Torus a, ‖g₂ p‖ ^ 2 = N * f₂ * (1 - f₂) := by
      have hpt : ∀ p : Torus a, ‖g₂ p‖ ^ 2 =
          if p ∈ S₂ then (1 - f₂) ^ 2 else f₂ ^ 2 := by
        intro p
        by_cases hp : p ∈ S₂
        · simp only [g₂, hp, ↓reduceIte]
          rw [show (1 : ℂ) - (f₂ : ℂ) = ((1 - f₂ : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · simp only [g₂, hp, ↓reduceIte, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hpt, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
      have h1 : (Finset.univ.filter (· ∈ S₂)).card = S₂.card := by simp
      have h2 : ((Finset.univ.filter (· ∉ S₂)).card : ℝ) = N - (S₂.card : ℝ) := by
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Torus a))) (p := (· ∈ S₂))
        rw [Finset.card_univ, h1] at hsum
        have hR : (S₂.card : ℝ) + ((Finset.univ.filter (· ∉ S₂)).card : ℝ) = N := by
          rw [← hcardT]; exact_mod_cast hsum
        linarith
      rw [h1, h2]
      have hS2 : (S₂.card : ℝ) = N * f₂ := by dsimp [f₂]; field_simp [ne_of_gt hNpos]
      rw [hS2]; ring
    rw [hval]
    have hNnn : 0 ≤ N * f₂ ^ 2 := by positivity
    nlinarith
  -- Relate the joint hit probability to `f₁ * f₂ + (1/N) * ⟨g₁, M^(ts) g₂⟩`.
  let ind₂ : Torus a → ℂ := fun p => if p ∈ S₂ then (1 : ℂ) else 0
  have h16N_ne : ((16 ^ (t * s) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hop_sub : ∀ p, lazyMargulisPow a (t * s) g₂ p =
      lazyMargulisPow a (t * s) ind₂ p - (f₂ : ℂ) := by
    intro p
    rw [lazyMargulisPow_eq_avg, lazyMargulisPow_eq_avg]
    simp only [g₂, ind₂, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_sub]
    congr 1; field_simp [h16N_ne]
  have hinner_id :
      ((((∑ p : Torus a, if p ∈ S₁ then
          (∑ w : Fin (t * s) → Fin 16, if lazyMargulisWordPerm a w p ∈ S₂ then (1 : ℝ) else 0)
        else 0) / (N * (16 : ℝ) ^ (t * s)) : ℝ)) : ℂ) =
      ((f₁ * f₂ : ℝ) : ℂ) + ((N : ℂ)⁻¹) * ∑ p : Torus a, starRingEnd ℂ (g₁ p) * lazyMargulisPow a (t * s) g₂ p := by
    have hterm : ∑ p : Torus a, starRingEnd ℂ (g₁ p) * lazyMargulisPow a (t * s) g₂ p =
        (∑ p : Torus a, (if p ∈ S₁ then (1 : ℂ) else 0) * lazyMargulisPow a (t * s) ind₂ p) -
        ((N * f₁ * f₂ : ℝ) : ℂ) := by
      have hstep : ∀ p, starRingEnd ℂ (g₁ p) * lazyMargulisPow a (t * s) g₂ p =
          (if p ∈ S₁ then (1 : ℂ) else 0) * lazyMargulisPow a (t * s) ind₂ p -
          (f₂ : ℂ) * (if p ∈ S₁ then (1 : ℂ) else 0) -
          (f₁ : ℂ) * lazyMargulisPow a (t * s) g₂ p := by
        intro p
        have hst : starRingEnd ℂ (g₁ p) = (if p ∈ S₁ then (1 : ℂ) else 0) - (f₁ : ℂ) := by
          dsimp [g₁]; split_ifs <;> simp
        rw [hst, sub_mul, hop_sub p, mul_sub, mul_comm _ (f₂ : ℂ)]
      simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [lazyMargulisPow_sum, hmean2, mul_zero, sub_zero]
      congr 1
      simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hS1 : (S₁.card : ℂ) = (N : ℂ) * (f₁ : ℂ) := by
        have : (S₁.card : ℝ) = N * f₁ := by dsimp [f₁]; field_simp [ne_of_gt hNpos]
        exact_mod_cast this
      rw [hS1]; push_cast; ring
    rw [hterm]
    have hlhs :
        (∑ p : Torus a, (if p ∈ S₁ then (1 : ℂ) else 0) * lazyMargulisPow a (t * s) ind₂ p) =
        (((16 : ℝ) ^ (t * s) : ℝ) : ℂ)⁻¹ *
          ((∑ p : Torus a, if p ∈ S₁ then
            (∑ w : Fin (t * s) → Fin 16, if lazyMargulisWordPerm a w p ∈ S₂ then (1 : ℝ) else 0)
          else 0 : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p _
      rw [lazyMargulisPow_eq_avg]
      by_cases hp : p ∈ S₁
      · simp only [hp, ↓reduceIte, one_mul, ind₂]
        push_cast
        congr 1
        apply Finset.sum_congr rfl; intro w _
        split_ifs <;> simp
      · simp [hp]
    rw [hlhs]
    have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hNpos)
    have h16C : (((16 : ℝ) ^ (t * s) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast at h16C ⊢
    field_simp [hNC, h16C]
    ring
  have hreal_id :
      (∑ p : Torus a, if p ∈ S₁ then
          (∑ w : Fin (t * s) → Fin 16, if lazyMargulisWordPerm a w p ∈ S₂ then (1 : ℝ) else 0)
        else 0) / (N * (16 : ℝ) ^ (t * s)) ≤
      f₁ * f₂ + (N⁻¹) * ‖∑ p : Torus a, starRingEnd ℂ (g₁ p) * lazyMargulisPow a (t * s) g₂ p‖ := by
    have hre := congrArg Complex.re hinner_id
    have hinvC : ((N : ℂ)⁻¹) = ((N⁻¹ : ℝ) : ℂ) := by simp
    rw [hinvC] at hre
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hre
    have hle_norm : (∑ p : Torus a, starRingEnd ℂ (g₁ p) * lazyMargulisPow a (t * s) g₂ p).re ≤
        ‖∑ p : Torus a, starRingEnd ℂ (g₁ p) * lazyMargulisPow a (t * s) g₂ p‖ :=
      Complex.re_le_norm _
    rw [hre]
    have hNinv_nn : 0 ≤ N⁻¹ := by positivity
    nlinarith
  -- Cauchy–Schwarz on `‖⟨g₁, M^(t*s) g₂⟩‖`
  have hcs_sq :
      ‖∑ p : Torus a, starRingEnd ℂ (g₁ p) * lazyMargulisPow a (t * s) g₂ p‖ ^ 2 ≤
        (∑ p : Torus a, ‖g₁ p‖ ^ 2) * (∑ p : Torus a, ‖lazyMargulisPow a (t * s) g₂ p‖ ^ 2) := by
    calc
      ‖∑ p : Torus a, starRingEnd ℂ (g₁ p) * lazyMargulisPow a (t * s) g₂ p‖ ^ 2
          ≤ (∑ p : Torus a, ‖g₁ p‖ * ‖lazyMargulisPow a (t * s) g₂ p‖) ^ 2 := by
            have h1 : ‖∑ p : Torus a, starRingEnd ℂ (g₁ p) * lazyMargulisPow a (t * s) g₂ p‖ ≤
                ∑ p : Torus a, ‖g₁ p‖ * ‖lazyMargulisPow a (t * s) g₂ p‖ := by
              calc
                _ ≤ ∑ p : Torus a, ‖starRingEnd ℂ (g₁ p) * lazyMargulisPow a (t * s) g₂ p‖ :=
                    norm_sum_le _ _
                _ = _ := Finset.sum_congr rfl (fun p _ => by simp)
            exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ p : Torus a, ‖g₁ p‖ ^ 2) * (∑ p : Torus a, ‖lazyMargulisPow a (t * s) g₂ p‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖g₁ p‖)
              (fun p => ‖lazyMargulisPow a (t * s) g₂ p‖)
  have hrate_ts : lazyMargulisRate ^ (t * s) ≤ lam := by
    have hle : lazyMargulisRate ^ (t * s) ≤ lazyMargulisRate ^ s := by
      have hs_le : s ≤ t * s := Nat.le_mul_of_pos_left s (by omega)
      exact pow_le_pow_of_le_one (le_of_lt lazyMargulisRate_pos) (le_of_lt lazyMargulisRate_lt_one) hs_le
    exact hle.trans hlam
  have hrate_nn : 0 ≤ lazyMargulisRate ^ (t * s) := pow_nonneg (le_of_lt lazyMargulisRate_pos) _
  have hlam_nn : 0 ≤ lam := le_trans hrate_nn hrate_ts
  have hpow2 := lazyMargulisPow_l2_bound a (t * s) g₂ hmean2
  have hbound_sq :
      ‖∑ p : Torus a, starRingEnd ℂ (g₁ p) * lazyMargulisPow a (t * s) g₂ p‖ ^ 2 ≤
        (N * lam * Real.sqrt (f₁ * f₂)) ^ 2 := by
    have h1 : ∑ p : Torus a, ‖lazyMargulisPow a (t * s) g₂ p‖ ^ 2 ≤ lam ^ 2 * (N * f₂) := by
      have hsq_le : (lazyMargulisRate ^ (t * s)) ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hrate_nn hrate_ts 2
      have h2 := mul_le_mul hsq_le hnorm2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)
      exact hpow2.trans h2
    have h2 : (∑ p : Torus a, ‖g₁ p‖ ^ 2) * (∑ p : Torus a, ‖lazyMargulisPow a (t * s) g₂ p‖ ^ 2) ≤
        (N * f₁) * (lam ^ 2 * (N * f₂)) :=
      mul_le_mul hnorm1 h1 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    have h3 : (N * f₁) * (lam ^ 2 * (N * f₂)) = (N * lam * Real.sqrt (f₁ * f₂)) ^ 2 := by
      have hsq : Real.sqrt (f₁ * f₂) ^ 2 = f₁ * f₂ := Real.sq_sqrt (by positivity)
      rw [mul_pow, mul_pow, hsq]; ring
    exact (hcs_sq.trans h2).trans_eq h3
  have hbound : ‖∑ p : Torus a, starRingEnd ℂ (g₁ p) * lazyMargulisPow a (t * s) g₂ p‖ ≤
      N * lam * Real.sqrt (f₁ * f₂) := by
    nlinarith [norm_nonneg (∑ p : Torus a, starRingEnd ℂ (g₁ p) * lazyMargulisPow a (t * s) g₂ p),
      show 0 ≤ N * lam * Real.sqrt (f₁ * f₂) by positivity]
  have hdiv : N⁻¹ * ‖∑ p : Torus a, starRingEnd ℂ (g₁ p) * lazyMargulisPow a (t * s) g₂ p‖ ≤
      lam * Real.sqrt (f₁ * f₂) := by
    have h1 := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ N⁻¹)
    have h2 : N⁻¹ * (N * lam * Real.sqrt (f₁ * f₂)) = lam * Real.sqrt (f₁ * f₂) := by
      field_simp [ne_of_gt hNpos]
    linarith
  linarith

end Margulis

end JalanMoshkovitz
