import Conjectures.GriffithsRestrictedSums.Law
import Mathlib.Order.Filter.AtTopBot.Floor

/-!
# Choice of the scale and the limit of the expected fraction

For a base size `r` all parameters of the offset law are functions of `r`. For each fixed integer
`d` the expected fraction for `r + d` offsets converges to `GG (2 ^ d * x)`.
-/

namespace GriffithsRestrictedSums

open Finset Filter Topology

/-- The integer eighth root. -/
def kap (r : ℕ) : ℕ := Nat.findGreatest (fun k => k ^ 8 ≤ r) r

lemma kap_pow_le (r : ℕ) : kap r ^ 8 ≤ r :=
  Nat.findGreatest_spec (P := fun k => k ^ 8 ≤ r) (Nat.zero_le r) (by simp)

lemma lt_kap_succ (r : ℕ) : r < (kap r + 1) ^ 8 := by
  by_contra h
  push Not at h
  have h1 : kap r + 1 ≤ r := (Nat.le_self_pow (by norm_num) _).trans h
  have := Nat.le_findGreatest (P := fun k => k ^ 8 ≤ r) h1 h
  unfold kap at this; omega

lemma tendsto_kap : Tendsto kap atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b ^ 8)] with r hr
  by_contra h
  push Not at h
  have h1 := lt_kap_succ r
  have h2 : (kap r + 1) ^ 8 ≤ b ^ 8 := Nat.pow_le_pow_left h 8
  omega

/-- The short block length. -/
noncomputable def qq (x : ℝ) (r : ℕ) : ℕ := ⌊2 ^ r / (x * √r * r ^ 2)⌋₊

/-- The long interval length. -/
noncomputable def LL (x : ℝ) (r : ℕ) : ℕ := qq x r * r ^ 2

/-- The base density. -/
noncomputable def rho (x : ℝ) (r : ℕ) : ℝ := 2 ^ r / (√r * LL x r)

lemma tendsto_scale {x : ℝ} (hx : 0 < x) :
    Tendsto (fun r : ℕ => (2 : ℝ) ^ r / (x * √r * r ^ 2)) atTop atTop := by
  have h1 : Tendsto (fun r : ℕ => x * ((r : ℝ) ^ 3 / 2 ^ r)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)).const_mul x
    · filter_upwards [eventually_ge_atTop 1] with r hr
      have : (0 : ℝ) < r := by exact_mod_cast hr
      exact Set.mem_Ioi.2 (by positivity)
  refine tendsto_atTop_mono' _ ?_ h1.inv_tendsto_nhdsGT_zero
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : √(r : ℝ) ≤ r := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h3 : 0 < √(r : ℝ) := Real.sqrt_pos.2 (by linarith)
  simp only [Pi.inv_apply]
  rw [mul_div_assoc', inv_div]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  calc x * √r * r ^ 2 ≤ x * r * r ^ 2 := by gcongr
    _ = _ := by ring

lemma tendsto_qq {x : ℝ} (hx : 0 < x) : Tendsto (qq x) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_scale hx)

lemma tendsto_rho {x : ℝ} (hx : 0 < x) : Tendsto (rho x) atTop (𝓝 x) := by
  have h1 := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp (tendsto_scale hx)).inv₀ one_ne_zero
    |>.const_mul x
  rw [inv_one, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1, (tendsto_qq hx).eventually_ge_atTop 1] with r hr hq
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h3 : 0 < √(r : ℝ) := Real.sqrt_pos.2 hr'
  have hq' : (0 : ℝ) < qq x r := by exact_mod_cast hq
  unfold rho LL
  simp only [Function.comp]
  change x * ((qq x r : ℝ) / _)⁻¹ = _
  push_cast
  field_simp

/-! ### Typical pairs -/

/-- Pairs `(r, p)` with `r` large and `p` comparable with the eighth root of `r`. -/
def typ : Filter (ℕ × ℕ) :=
  comap Prod.fst atTop ⊓ 𝓟 {z | kap z.1 ≤ 4 * z.2 ∧ z.2 ≤ 1024 * kap z.1}

lemma typ_fst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) typ atTop := tendsto_comap.mono_left inf_le_left

lemma typ_mem : ∀ᶠ z in typ, kap z.1 ≤ 4 * z.2 ∧ z.2 ≤ 1024 * kap z.1 :=
  mem_inf_of_right (mem_principal_self _)

lemma typ_snd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) typ atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(tendsto_kap.comp typ_fst).eventually_ge_atTop (4 * b), typ_mem] with z h1 h2
  simp only [Function.comp] at h1
  omega

/-- The number of offsets that are not of type zero. -/
def mm (d : ℤ) (z : ℕ × ℕ) : ℕ := (z.1 + d).toNat - z.2

lemma tendsto_snd_div : Tendsto (fun z : ℕ × ℕ => (z.2 : ℝ) / z.1) typ (𝓝 0) := by
  have h1 : Tendsto (fun z : ℕ × ℕ => (1024 : ℝ) / kap z.1) typ (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_kap.comp typ_fst)).const_div_atTop _
  refine squeeze_zero' (Eventually.of_forall fun z => by positivity) ?_ h1
  filter_upwards [typ_mem, (tendsto_kap.comp typ_fst).eventually_ge_atTop 1] with z h2 h3
  simp only [Function.comp] at h3
  have hk : (1 : ℝ) ≤ kap z.1 := by exact_mod_cast h3
  have h4 : (kap z.1 : ℝ) ^ 8 ≤ z.1 := by exact_mod_cast kap_pow_le z.1
  have h5 : (z.2 : ℝ) ≤ 1024 * kap z.1 := by exact_mod_cast h2.2
  have h6 : (kap z.1 : ℝ) ^ 2 ≤ kap z.1 ^ 8 := pow_le_pow_right₀ hk (by norm_num)
  have h7 : (0 : ℝ) < z.1 := by nlinarith
  rw [div_le_div_iff₀ h7 (by linarith)]
  nlinarith

lemma mm_eq (d : ℤ) : ∀ᶠ z in typ, z.2 ≤ (z.1 + d).toNat ∧ 0 ≤ (z.1 : ℤ) + d ∧
    (mm d z : ℝ) = z.1 + d - z.2 ∧ 1 ≤ z.1 := by
  have h1 := tendsto_snd_div.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [h1, typ_fst.eventually_ge_atTop (2 * d.natAbs + 1)] with z h2 h3
  have h4 : (0 : ℝ) < z.1 := by exact_mod_cast (by omega : 0 < z.1)
  rw [div_le_div_iff₀ h4 (by norm_num)] at h2
  have h5 : z.2 * 2 ≤ 1 * z.1 := by exact_mod_cast h2
  refine ⟨by omega, by omega, ?_, by omega⟩
  have h6 : (mm d z : ℤ) = z.1 + d - z.2 := by unfold mm; omega
  exact_mod_cast h6

lemma tendsto_mm_div (d : ℤ) : Tendsto (fun z => (mm d z : ℝ) / z.1) typ (𝓝 1) := by
  have h1 : Tendsto (fun z : ℕ × ℕ => (d : ℝ) / z.1) typ (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp typ_fst).const_div_atTop _
  have h2 := (h1.const_add 1).sub tendsto_snd_div
  rw [add_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [mm_eq d] with z h
  have h4 : (0 : ℝ) < z.1 := by exact_mod_cast h.2.2.2
  rw [h.2.2.1]; field_simp

lemma mm_ge (d : ℤ) : ∀ᶠ z in typ, z.1 ≤ 2 * mm d z ∧ mm d z ≤ 2 * z.1 := by
  filter_upwards [(tendsto_mm_div d).eventually_const_le (show (1 / 2 : ℝ) < 1 by norm_num),
    (tendsto_mm_div d).eventually_le_const (show (1 : ℝ) < 2 by norm_num),
    typ_fst.eventually_ge_atTop 1] with z h1 h2 h3
  have h4 : (0 : ℝ) < z.1 := by exact_mod_cast h3
  rw [div_le_div_iff₀ (by norm_num) h4] at h1
  rw [div_le_iff₀ h4] at h2
  constructor
  · have : (z.1 : ℝ) ≤ 2 * mm d z := by linarith
    exact_mod_cast this
  · exact_mod_cast h2

lemma tendsto_mm (d : ℤ) : Tendsto (mm d) typ atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [mm_ge d, typ_fst.eventually_ge_atTop (2 * b)] with z h1 h2
  omega

/-- The density scale at a typical pair. -/
noncomputable def XX (x : ℝ) (d : ℤ) (z : ℕ × ℕ) : ℝ := Xs (mm d z) z.2 (LL x z.1)

lemma tendsto_XX {x : ℝ} (hx : 0 < x) (d : ℤ) : Tendsto (XX x d) typ (𝓝 (2 ^ d * x)) := by
  have h1 := ((Real.continuous_sqrt.tendsto 1).comp (tendsto_mm_div d)).inv₀
    (by rw [Real.sqrt_one]; exact one_ne_zero)
  have h2 := (((tendsto_rho hx).comp typ_fst).const_mul ((2 : ℝ) ^ d)).mul h1
  rw [Real.sqrt_one, inv_one, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [mm_eq d, mm_ge d] with z h h'
  have hr : (0 : ℝ) < z.1 := by exact_mod_cast h.2.2.2
  have hm : (0 : ℝ) < mm d z := by exact_mod_cast (by omega : 0 < mm d z)
  have a1 := Real.sqrt_pos.2 hr
  have a2 := Real.sqrt_pos.2 hm
  have e : (2 : ℝ) ^ (mm d z + z.2) = 2 ^ d * 2 ^ z.1 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1
    unfold mm; omega
  unfold XX Xs rho
  simp only [Function.comp]
  rw [e, Real.sqrt_div hm.le, inv_div]
  field_simp

lemma ee_bound {m p q τ : ℕ} (hm : 0 < m) (hq : 0 < q) (hτ : 0 < τ) :
    2 ^ p * ee m p q (q * τ) (Dd m) ≤
      Xs m p (q * τ) * (2 * (p / √(√(m + 1))) + 6 * (m / τ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hs := Real.sqrt_pos.2 hm'
  set b := √(√((m : ℝ) + 1))
  have hbe : √(√((m : ℝ) + 1)) = b := rfl
  have hb : 0 < b := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hb4 : b ^ 4 = m + 1 := by
    rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
  have hsb : √(m : ℝ) ≤ b ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; exact Real.sqrt_le_sqrt (by linarith)
  have hX : 0 ≤ Xs m p (q * τ) := by unfold Xs; positivity
  have h1 : 2 ^ p * (p * Dd m / (q * τ : ℕ)) =
      Xs m p (q * τ) * (2 * (p * (√m * b / b ^ 4))) := by
    unfold Dd Xs; rw [hbe, hb4, pow_add]; push_cast; field_simp
  have h2 : 2 ^ p * (6 * ((m * q : ℕ) / (q * τ : ℕ)) * m.choose (m / 2) / (q * τ : ℕ) : ℝ) =
      Xs m p (q * τ) * (6 * (m / τ) * wm m (m / 2)) := by
    unfold Xs wm; rw [pow_add]; push_cast; field_simp
  have h3 : √(m : ℝ) * b / b ^ 4 ≤ 1 / b := by
    rw [div_le_div_iff₀ (by positivity) hb]
    calc √(m : ℝ) * b * b = √(m : ℝ) * b ^ 2 := by ring
      _ ≤ b ^ 2 * b ^ 2 := by gcongr
      _ = _ := by ring
  unfold ee
  rw [add_div, mul_add, h1, h2, ← mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hX
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_eq_mul_one_div (p : ℝ)]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  · exact mul_le_of_le_one_right (by positivity) (wm_le_one _ _)

/-- The parameter controlling the main moment error. -/
noncomputable def EE (x : ℝ) (d : ℤ) (z : ℕ × ℕ) : ℝ :=
  2 ^ z.2 * ee (mm d z) z.2 (qq x z.1) (LL x z.1) (Dd (mm d z))

lemma tendsto_EE {x : ℝ} (hx : 0 < x) (d : ℤ) : Tendsto (EE x d) typ (𝓝 0) := by
  have h1 : Tendsto (fun z : ℕ × ℕ => (2048 : ℝ) / kap z.1) typ (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_kap.comp typ_fst)).const_div_atTop _
  have h2 : Tendsto (fun z : ℕ × ℕ => (2 : ℝ) / z.1) typ (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp typ_fst).const_div_atTop _
  have h3 := (tendsto_XX hx d).mul ((h1.const_mul 2).add (h2.const_mul 6))
  simp only [mul_zero, add_zero] at h3
  refine squeeze_zero' (Eventually.of_forall fun z => ?_) ?_ h3
  · exact mul_nonneg (by positivity) (ee_nonneg _ _ _ _ ((abs_nonneg _).trans (cz_step _ 0)))
  filter_upwards [mm_ge d, typ_mem, typ_fst.eventually_ge_atTop 1,
    ((tendsto_qq hx).comp typ_fst).eventually_ge_atTop 1,
    (tendsto_kap.comp typ_fst).eventually_ge_atTop 1] with z a1 a2 a3 a4 a5
  simp only [Function.comp] at a4 a5
  have hr : (0 : ℝ) < z.1 := by exact_mod_cast a3
  have hk : (0 : ℝ) < kap z.1 := by exact_mod_cast a5
  refine (ee_bound (by omega) a4 (by positivity : 0 < z.1 ^ 2)).trans ?_
  have hX : 0 ≤ Xs (mm d z) z.2 (qq x z.1 * z.1 ^ 2) := by unfold Xs; positivity
  change _ * _ ≤ Xs (mm d z) z.2 (qq x z.1 * z.1 ^ 2) * _
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hX
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have b1 : (kap z.1 : ℝ) ^ 8 ≤ z.1 := by exact_mod_cast kap_pow_le z.1
    have b2 : (z.1 : ℝ) ≤ 2 * mm d z := by exact_mod_cast a1.1
    have b3 : (z.2 : ℝ) ≤ 1024 * kap z.1 := by exact_mod_cast a2.2
    have b4 : (kap z.1 : ℝ) ^ 2 / 2 ≤ √(√((mm d z : ℝ) + 1)) := by
      refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
      have : (((kap z.1 : ℝ) ^ 2 / 2) ^ 2) ^ 2 = kap z.1 ^ 8 / 16 := by ring
      rw [this]; linarith
    calc (z.2 : ℝ) / √(√((mm d z : ℝ) + 1)) ≤ 1024 * kap z.1 / ((kap z.1 : ℝ) ^ 2 / 2) :=
          div_le_div₀ (by positivity) b3 (by positivity) b4
      _ = _ := by field_simp; norm_num
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have b2 : (mm d z : ℝ) ≤ 2 * z.1 := by exact_mod_cast a1.2
    push_cast
    rw [div_le_div_iff₀ (by positivity) hr]
    nlinarith

lemma kbound {x : ℝ} (hx : 0 < x) (d : ℤ) : ∀ᶠ z in typ,
    (2 : ℝ) ^ (z.1 + d).toNat * (1 / qq x z.1) ≤ (z.2 : ℝ) ^ 25 := by
  set L : ℝ := 2 ^ d * x + 1
  have hL : 0 < L := by positivity
  filter_upwards [mm_ge d, mm_eq d, typ_mem, typ_fst.eventually_ge_atTop 1,
    ((tendsto_qq hx).comp typ_fst).eventually_ge_atTop 1,
    (tendsto_kap.comp typ_fst).eventually_ge_atTop 1,
    (tendsto_XX hx d).eventually_le_const (show 2 ^ d * x < L by simp only [L]; linarith),
    (tendsto_natCast_atTop_atTop.comp typ_snd).eventually_ge_atTop (2 * 8 ^ 24 * L)]
    with z a1 a0 a2 a3 a4 a5 a6 a7
  simp only [Function.comp] at a4 a5 a7
  have hr : (1 : ℝ) ≤ z.1 := by exact_mod_cast a3
  have hm : (1 : ℝ) ≤ mm d z := by exact_mod_cast (by omega : 1 ≤ mm d z)
  have hq : (0 : ℝ) < qq x z.1 := by exact_mod_cast a4
  have hs := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < mm d z)
  have e : (z.1 + d).toNat = mm d z + z.2 := by unfold mm; omega
  have e1 : (2 : ℝ) ^ (z.1 + d).toNat * (1 / qq x z.1) = XX x d z * √(mm d z) * z.1 ^ 2 := by
    unfold XX Xs LL; rw [e]; push_cast; field_simp
  have b1 : √(mm d z : ℝ) ≤ 2 * z.1 := by
    have : (mm d z : ℝ) ≤ 2 * z.1 := by exact_mod_cast a1.2
    refine le_trans ?_ this
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have b2 : (z.1 : ℝ) ≤ (8 * z.2) ^ 8 := by
    have h1 := lt_kap_succ z.1
    have h2 : (kap z.1 + 1) ^ 8 ≤ (8 * z.2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    exact_mod_cast h1.le.trans h2
  rw [e1]
  calc XX x d z * √(mm d z) * z.1 ^ 2 ≤ L * (2 * z.1) * z.1 ^ 2 := by gcongr
    _ = 2 * L * (z.1 : ℝ) ^ 3 := by ring
    _ ≤ 2 * L * ((8 * z.2 : ℝ) ^ 8) ^ 3 := by gcongr
    _ = (2 * 8 ^ 24 * L) * (z.2 : ℝ) ^ 24 := by ring
    _ ≤ z.2 * (z.2 : ℝ) ^ 24 := by gcongr
    _ = _ := by ring

/-- The expected fraction for a typical number of indices of type zero. -/
lemma frac_limit {x : ℝ} (hx : 0 < x) (d : ℤ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in typ,
    ∀ P : Finset (Fin (z.1 + d).toNat), P.card = z.2 →
      |frac P (qq x z.1) (LL x z.1) - GG (2 ^ d * x)| ≤ ε := by
  set y : ℝ := 2 ^ d * x
  have hy : 0 < y := by positivity
  set L : ℝ := y + 1
  obtain ⟨k, hk⟩ := ((tendsto_tl L).comp (tendsto_add_atTop_nat 1)).eventually_lt_const
    (show (0 : ℝ) < ε / 8 by positivity) |>.exists
  simp only [Function.comp] at hk
  have t1 : Tendsto (fun z : ℕ × ℕ => ∑ r ∈ range (k + 2),
      ERR (2 ^ (z.1 + d).toNat * (1 / qq x z.1)) z.2 (EE x d z) L r) typ (𝓝 0) := by
    have := tendsto_finsetSum (range (k + 2)) fun r _ => tendsto_ERR typ_snd
      (Eventually.of_forall fun z : ℕ × ℕ => by positivity) (kbound hx d) (tendsto_EE hx d) L r
    simpa using this
  have t2 : Tendsto (fun z => Gm (mm d z) y) typ (𝓝 (GG y)) :=
    (tendsto_Gm hy.le).comp (tendsto_mm d)
  filter_upwards [t1.eventually_le_const (show (0 : ℝ) < ε / 4 by positivity),
    (Metric.tendsto_nhds.1 t2) (ε / 4) (by positivity),
    (Metric.tendsto_nhds.1 (tendsto_XX hx d)) (ε / 4) (by positivity),
    (tendsto_XX hx d).eventually_le_const (show y < L by simp only [L]; linarith),
    mm_ge d, mm_eq d, typ_fst.eventually_ge_atTop 2, typ_snd.eventually_ge_atTop 2,
    ((tendsto_qq hx).comp typ_fst).eventually_ge_atTop 1] with z a1 a2 a3 a4 a5 a6 a7 a8 a9 P hP
  simp only [Function.comp] at a9
  have hc : Pᶜ.card = mm d z := by
    rw [card_compl, Fintype.card_fin, hP]; rfl
  have h1 := frac_bound (P := P) (q := qq x z.1) (τ := z.1 ^ 2) a9 (by positivity)
    (by rw [hc]; nlinarith) (by omega) (by omega) k (L := L) (by rw [hc, hP]; exact a4)
  rw [hc, hP, Fintype.card_fin] at h1
  change |frac P (qq x z.1) (LL x z.1) - Gm (mm d z) (XX x d z)| ≤
    ∑ r ∈ range (k + 2), ERR _ _ (EE x d z) L r + _ at h1
  have hX : 0 ≤ XX x d z := by unfold XX Xs; positivity
  have h2 := Gm_lip (mm d z) hX hy.le
  rw [Real.dist_eq] at a2 a3
  have b1 := abs_le.1 h1
  have b2 := abs_le.1 h2
  have b3 := abs_lt.1 a2
  rw [abs_le]; constructor <;> linarith

lemma GG_nonneg {x : ℝ} : 0 ≤ GG x := MeasureTheory.integral_nonneg fun _ => G₀_nonneg _

lemma GG_le_one {x : ℝ} (hx : 0 ≤ x) : GG x ≤ 1 :=
  le_of_tendsto (tendsto_Gm hx) (Eventually.of_forall fun m => by
    unfold Gm
    rw [← sum_weights m]
    refine sum_le_sum fun u _ => mul_le_of_le_one_right (by positivity)
      (G₀_le_one (mul_nonneg hx (wm_nonneg m u))))

/-- The offset law at base size `r`. -/
noncomputable def law (x : ℝ) (r : ℕ) : Fin (kap r ^ 7) × Fin (LL x r) → ℕ :=
  wt (kap r ^ 7) (qq x r) (LL x r)

/-- For fixed `d`, the expected fraction of distinct subset sums of `r + d` offsets converges. -/
theorem tendsto_g_law {x : ℝ} (hx : 0 < x) (d : ℤ) :
    Tendsto (fun r : ℕ => g (law x r) (r + d).toNat) atTop (𝓝 (GG (2 ^ d * x))) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  have h1 := frac_limit hx d (half_pos hε)
  have h2 : ∀ᶠ r : ℕ in atTop, ∀ p : ℕ, kap r ≤ 4 * p ∧ p ≤ 1024 * kap r →
      ∀ P : Finset (Fin (r + d).toNat), P.card = p →
      |frac P (qq x r) (LL x r) - GG (2 ^ d * x)| ≤ ε / 2 := by
    rw [typ, eventually_inf_principal, eventually_comap] at h1
    filter_upwards [h1] with r hr p hp
    exact hr (r, p) rfl hp
  have h3 : Tendsto (fun r : ℕ => (8 : ℝ) / kap r) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp tendsto_kap).const_div_atTop _
  have h4 : ∀ᶠ r : ℕ in atTop, dist (g (law x r) (r + d).toNat) (GG (2 ^ d * x)) < ε := by
    filter_upwards [h2, h3.eventually_lt_const (half_pos hε), tendsto_kap.eventually_ge_atTop 1,
      (tendsto_qq hx).eventually_ge_atTop 1, eventually_ge_atTop (2 * d.natAbs + 1)]
      with r a1 a2 a3 a4 a5
    have hk : (1 : ℝ) ≤ kap r := by exact_mod_cast a3
    have hk0 : (0 : ℝ) < kap r := by linarith
    set s := (r + d).toNat
    have hs1 : r ≤ 2 * s := by omega
    have hs2 : s ≤ 2 * r := by omega
    have hs : 0 < s := by omega
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have b1 : (kap r : ℝ) ^ 8 ≤ 2 * s := by exact_mod_cast (kap_pow_le r).trans hs1
    have b2 : (s : ℝ) ≤ 512 * kap r ^ 8 := by
      have c1 := lt_kap_succ r
      have c2 : (kap r + 1) ^ 8 ≤ (2 * kap r) ^ 8 := Nat.pow_le_pow_left (by omega) 8
      have c3 : (2 * kap r) ^ 8 = 256 * kap r ^ 8 := by ring
      exact_mod_cast (by omega : s ≤ 512 * kap r ^ 8)
    have hμ1 : (kap r : ℝ) / 2 ≤ s / (kap r ^ 7 : ℕ) := by
      push_cast; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      calc (kap r : ℝ) * kap r ^ 7 = kap r ^ 8 := by ring
        _ ≤ _ := by linarith
    have hμ2 : (s : ℝ) / (kap r ^ 7 : ℕ) ≤ 512 * kap r := by
      push_cast; rw [div_le_iff₀ (by positivity)]
      calc (s : ℝ) ≤ 512 * kap r ^ 8 := b2
        _ = _ := by ring
    have hy : (0 : ℝ) ≤ 2 ^ d * x := by positivity
    have hΛ : 0 < LL x r := Nat.mul_pos a4 (pow_pos (by omega) 2)
    have h5 := g_close (K := kap r ^ 7) (q := qq x r) (pow_pos a3 7) hΛ hs GG_nonneg
      (GG_le_one hy) (half_pos hε).le fun P hP => by
        have c := abs_le.1 hP
        refine a1 P.card ⟨?_, ?_⟩ P rfl
        · have : (kap r : ℝ) ≤ 4 * P.card := by linarith
          exact_mod_cast this
        · have : (P.card : ℝ) ≤ 1024 * kap r := by linarith
          exact_mod_cast this
    have h6 : 4 * (((kap r ^ 7 : ℕ) : ℝ) / s) ≤ 8 / kap r := by
      push_cast
      rw [mul_div_assoc', div_le_div_iff₀ hs' hk0]
      calc 4 * (kap r : ℝ) ^ 7 * kap r = 4 * kap r ^ 8 := by ring
        _ ≤ _ := by linarith
    rw [Real.dist_eq]
    unfold law
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 h4
  exact ⟨N, fun r hr => hN r (le_of_lt hr)⟩

end GriffithsRestrictedSums
