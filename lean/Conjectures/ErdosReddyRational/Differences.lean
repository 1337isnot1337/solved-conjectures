import Conjectures.ErdosReddyRational.Basic
import Conjectures.ErdosReddyRational.RealDeriv
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lower bounds by finite differences

The argument of Section 7: `k`-th differences of the target and of a rational approximant, and a
count of the sign changes of a rational function.
-/

open Set Filter Polynomial fwdDiff
open scoped Real Topology ContDiff

namespace ErdosReddyRational

/-- The mean value theorem for finite differences. -/
lemma exists_fwdDiff_eq {h : ℝ} (hh : 0 < h) (k : ℕ) :
    ∀ G : ℝ → ℝ, ContDiff ℝ ∞ G → ∀ x : ℝ, ∃ ξ ∈ Icc x (x + k * h),
      Δ_[h]^[k] G x = h ^ k * iteratedDeriv k G ξ := by
  induction k with
  | zero =>
    intro G _ x
    exact ⟨x, by simp, by simp⟩
  | succ k ih =>
    intro G hG x
    have hsh : ContDiff ℝ ∞ (fun y => G (y + h)) := hG.comp (contDiff_id.add contDiff_const)
    have hD : ContDiff ℝ ∞ (Δ_[h] G) := hsh.sub hG
    obtain ⟨ξ, hξ, he⟩ := ih _ hD x
    have hle : ∀ {m : ℕ}, (m : WithTop ℕ∞) ≤ ∞ := fun {m} => by
      exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
    have hid : iteratedDeriv k (Δ_[h] G) ξ
        = iteratedDeriv k G (ξ + h) - iteratedDeriv k G ξ := by
      have h1 : Δ_[h] G = (fun y => G (y + h)) - G := rfl
      rw [h1, iteratedDeriv_sub (hsh.of_le hle).contDiffAt (hG.of_le hle).contDiffAt,
        iteratedDeriv_comp_add_const]
    have hd : ∀ y, HasDerivAt (iteratedDeriv k G) (iteratedDeriv (k + 1) G y) y :=
      fun y => hasDerivAt_iteratedDeriv hG k y
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (iteratedDeriv k G)
      (iteratedDeriv (k + 1) G) (show ξ < ξ + h by linarith)
      (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
    rw [add_sub_cancel_left, eq_div_iff hh.ne'] at hc'
    refine ⟨c, ⟨hξ.1.trans hc.1.le, ?_⟩, ?_⟩
    · have := hξ.2
      have := hc.2
      push_cast
      linarith
    · rw [Function.iterate_succ_apply, he, hid, ← hc', pow_succ]
      ring

lemma abs_fwdDiff_le {G : ℝ → ℝ} {h x e : ℝ} (k : ℕ)
    (he : ∀ i ∈ Finset.range (k + 1), |G (x + i * h)| ≤ e) :
    |Δ_[h]^[k] G x| ≤ 2 ^ k * e := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : (2 : ℝ) ^ k = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose k).symm
  rw [h2, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [zsmul_eq_mul, abs_mul, nsmul_eq_mul]
  push_cast
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (he i hi) (Nat.cast_nonneg _)

lemma IsRat.fwdDiff_iter {n k : ℕ} {u : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) (hu : IsRat (Ici 0) n u) :
    IsRat (Ici 0) ((k + 1) * n) (Δ_[h]^[k] u) := by
  have h1 : IsRat (Ici 0) (∑ _i ∈ Finset.range (k + 1), n)
      (fun x => ∑ i ∈ Finset.range (k + 1),
        ((-1) ^ (k - i) * (k.choose i : ℝ)) * u (1 * x + i * h)) := by
    refine IsRat.sum _ fun i _ => (hu.comp_affine _ _ fun x hx => ?_).const_mul _
    have : 0 ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh
    simp only [mem_Ici] at hx ⊢
    linarith
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
  refine h1.congr fun x _ => ?_
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul, one_mul, nsmul_eq_mul]
  push_cast
  ring

/-- A rational function of degree `d` cannot alternate in sign at more than `d + 1` points. -/
lemma le_of_alternating {d J0 J1 : ℕ} {w y : ℕ → ℝ} {r : ℝ → ℝ} (hr : IsRat (Ici 0) d r)
    (hw : ∀ j, w j = r (y j)) (hy0 : ∀ j, J0 ≤ j → 0 ≤ y j) (hmono : StrictMono y)
    (halt : ∀ j ∈ Finset.Icc J0 J1, 0 < (-1 : ℝ) ^ j * w j) : J1 ≤ J0 + d := by
  obtain ⟨P, Q, hP, _, h⟩ := hr
  by_contra hcon
  push Not at hcon
  have hQc : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < Q.eval a * Q.eval b := by
    intro a b ha hb
    have hne : ∀ c ∈ uIcc a b, Q.eval c ≠ 0 := fun c hc =>
      (h c (le_trans (le_min ha hb) hc.1)).1
    rcases lt_or_gt_of_ne (mul_ne_zero (hne a left_mem_uIcc) (hne b right_mem_uIcc)) with hlt | hgt
    · exfalso
      have h0 : (0 : ℝ) ∈ uIcc (Q.eval a) (Q.eval b) := by
        rcases mul_neg_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_uIcc.2 (Or.inr ⟨h2.le, h1.le⟩)
        · exact mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩)
      obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc Q.continuous.continuousOn h0
      exact hne c hc hc0
    · exact hgt
  have hroot : ∀ j ∈ Finset.Ico J0 J1, ∃ z ∈ Ioo (y j) (y (j + 1)), P.eval z = 0 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have ha := hy0 j hj.1
    have hb := hy0 (j + 1) (by omega)
    have h1 := halt j (Finset.mem_Icc.2 ⟨hj.1, by omega⟩)
    have h2 := halt (j + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have hab : y j < y (j + 1) := hmono (Nat.lt_succ_self j)
    have hprod : w j * w (j + 1) < 0 := by
      have h3 := mul_pos h1 h2
      have h4 : (-1 : ℝ) ^ j * w j * ((-1) ^ (j + 1) * w (j + 1)) = -(w j * w (j + 1)) := by
        rw [pow_succ]
        have : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
        linear_combination (-(w j * w (j + 1))) * this
      linarith
    have hPw : ∀ i, J0 ≤ i → P.eval (y i) = w i * Q.eval (y i) := by
      intro i hi
      obtain ⟨hq, he⟩ := h (y i) (hy0 i hi)
      rw [hw, he, div_mul_cancel₀ _ hq]
    have hPP : P.eval (y j) * P.eval (y (j + 1)) < 0 := by
      rw [hPw j hj.1, hPw (j + 1) (by omega), mul_mul_mul_comm]
      exact mul_neg_of_neg_of_pos hprod (hQc _ _ ha hb)
    rcases mul_neg_iff.1 hPP with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact intermediate_value_Ioo' hab.le P.continuous.continuousOn ⟨h4, h3⟩
    · exact intermediate_value_Ioo hab.le P.continuous.continuousOn ⟨h3, h4⟩
  choose! z hz hz0 using hroot
  have hP0 : P ≠ 0 := by
    intro h0
    have h1 := halt J0 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
    obtain ⟨_, he⟩ := h (y J0) (hy0 J0 le_rfl)
    rw [hw, he, h0, eval_zero, zero_div, mul_zero] at h1
    exact lt_irrefl _ h1
  have hzmono : ∀ i ∈ Finset.Ico J0 J1, ∀ j ∈ Finset.Ico J0 J1, i < j → z i < z j := by
    intro i hi j hj hij
    exact lt_of_lt_of_le (hz i hi).2 (le_trans (hmono.monotone hij) (hz j hj).1.le)
  have hinj : Set.InjOn z (Finset.Ico J0 J1) := by
    intro i hi j hj e
    rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd e (hzmono i hi j hj h').ne
    · exact h'
    · exact absurd e (hzmono j hj i hi h').ne'
  have hcard := card_le_degree_of_subset_roots (p := P) (Z := (Finset.Ico J0 J1).image z) (by
    intro a ha
    rw [Finset.mem_val, Finset.mem_image] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    exact (mem_roots hP0).2 (hz0 j hj))
  rw [Finset.card_image_of_injOn hinj, Nat.card_Ico] at hcard
  omega

/-- The lower bound of Section 7, for a target `F` whose `k`-th derivative is `(-1) ^ k κ q`
with `q` satisfying (21). -/
lemma exists_lower {F q : ℝ → ℝ} {k : ℕ} {α ρ κ B0 lam : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (hκ : 0 < κ) (hB0 : 0 < B0) (hlam : 0 < lam) (hlam2 : lam ≤ 1 / 2)
    (hF : ContDiff ℝ ∞ F)
    (hder : ∀ x, iteratedDeriv k (fun t => F t - 1) x = (-1) ^ k * (κ * q x))
    (hq : Tendsto (fun x => x ^ (α + k) * q x - B0 * lam * Real.cos (x ^ ρ)) atTop (𝓝 B0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ u : ℝ → ℝ, IsRat (Ici 0) (2 * n) u →
      ¬ ∀ x : ℝ, 0 ≤ x → |F x - u x| < c * (n : ℝ) ^ (-(k + α / ρ)) := by
  set b := α + k with hb
  have hb0 : 0 < b := by positivity
  set p := (k : ℝ) + α / ρ with hp
  obtain ⟨ν, hν, hν0⟩ : ∃ ν : ℝ, (1 - (1 + ν) ^ (-b)) * (1 + 2 * lam) < lam / 8 ∧ 0 < ν := by
    have h : Tendsto (fun ν : ℝ => (1 - (1 + ν) ^ (-b)) * (1 + 2 * lam)) (𝓝 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun ν : ℝ => (1 - (1 + ν) ^ (-b)) * (1 + 2 * lam)) 0 :=
        (continuousAt_const.sub ((continuousAt_const.add continuousAt_id).rpow_const
          (Or.inl (by norm_num)))).mul continuousAt_const
      have h2 := h1.tendsto
      simpa using h2
    exact (((h.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < lam / 8))).and self_mem_nhdsWithin).exists
  set M0 := max 1 ((1 + ν) ^ (ρ - 1)) with hM0
  have hM01 : 1 ≤ M0 := le_max_left _ _
  set d := (4 * (k + 1) * ρ * M0)⁻¹ with hd
  have hd0 : 0 < d := by rw [hd]; positivity
  have hdk : ρ * M0 * ((k : ℝ) * d) ≤ 1 / 4 := by
    have h1 : ρ * M0 * ((k + 1 : ℝ) * d) = 1 / 4 := by
      rw [hd]
      have : ρ ≠ 0 := hρ.ne'
      have : M0 ≠ 0 := (lt_of_lt_of_le one_pos hM01).ne'
      have : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [← h1]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hd0.le) ?_
    exact mul_nonneg hρ.le (by linarith)
  set Δρ := (1 + ν / 2) ^ ρ - 1 with hΔ
  have hΔ0 : 0 < Δρ := by
    have := Real.one_lt_rpow (show 1 < 1 + ν / 2 by linarith) hρ
    linarith
  set Y := (2 * k + 5) * π / Δρ with hY
  have hY0 : 0 < Y := by rw [hY]; have := Real.pi_pos; positivity
  set c := lam * d ^ k * κ * B0 / (8 * 2 ^ k * Y ^ p) with hc
  have hc0 : 0 < c := by
    rw [hc]
    have := Real.rpow_pos_of_pos hY0 p
    positivity
  obtain ⟨X, hX⟩ : ∃ X, ∀ x, X ≤ x →
      |x ^ b * q x - B0 * lam * Real.cos (x ^ ρ) - B0| < B0 * (lam / 8) := by
    have h := Metric.tendsto_nhds.1 hq (B0 * (lam / 8)) (by positivity)
    obtain ⟨X, hX⟩ := eventually_atTop.1 h
    exact ⟨X, fun x hx => hX x hx⟩
  set T : ℕ → ℝ := fun n => (Y * n) ^ ρ⁻¹ with hT
  have hTt : Tendsto T atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.2 hρ)).comp (tendsto_natCast_atTop_atTop.const_mul_atTop hY0)
  have hsmall : ∀ᶠ t : ℝ in atTop, (k : ℝ) * d * t ^ (-ρ) ≤ ν / 2 := by
    have h : Tendsto (fun t : ℝ => (k : ℝ) * d * t ^ (-ρ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hρ).const_mul ((k : ℝ) * d)
    filter_upwards [h.eventually (gt_mem_nhds (half_pos hν0))] with t ht using ht.le
  refine ⟨c, hc0, ?_⟩
  filter_upwards [hTt.eventually hsmall, hTt.eventually_ge_atTop (max X 1),
    eventually_ge_atTop 1] with n hTs hTX hn u hu happ
  set t := T n with ht
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) hTX
  have htX : X ≤ t := le_trans (le_max_left _ _) hTX
  have ht0 : 0 < t := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have htρ : t ^ ρ = Y * n := by
    rw [ht, hT]
    exact Real.rpow_inv_rpow (mul_nonneg hY0.le hn0.le) hρ.ne'
  set h := d * t ^ (1 - ρ) with hh
  have hh0 : 0 < h := mul_pos hd0 (Real.rpow_pos_of_pos ht0 _)
  set s := (-1 : ℝ) ^ k * t ^ b / (h ^ k * κ * B0) with hs
  set w : ℝ → ℝ := fun x => s * Δ_[h]^[k] (fun y => u y - 1) x - 1 with hw
  have hwr : IsRat (Ici 0) ((k + 1) * (2 * n)) w :=
    (((hu.sub_const 1).fwdDiff_iter hh0.le).const_mul s).sub_const 1
  set y : ℕ → ℝ := fun j => (j * π) ^ ρ⁻¹ with hy
  have hymono : StrictMono y := by
    intro i j hij
    refine Real.rpow_lt_rpow (by positivity) ?_ (inv_pos.2 hρ)
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.pi_pos
  set J0 := ⌈t ^ ρ / π⌉₊ with hJ0
  set J1 := ⌊((1 + ν / 2) * t) ^ ρ / π⌋₊ with hJ1
  have hcount : J0 + (k + 1) * (2 * n) < J1 := by
    have h1 : (J0 : ℝ) < t ^ ρ / π + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : ((1 + ν / 2) * t) ^ ρ / π < J1 + 1 := Nat.lt_floor_add_one _
    have h3 : ((1 + ν / 2) * t) ^ ρ / π - t ^ ρ / π = (2 * k + 5) * n := by
      rw [Real.mul_rpow (by linarith) ht0.le, htρ, hY]
      have hπ := Real.pi_pos.ne'
      have h4 : (1 + ν / 2) ^ ρ = Δρ + 1 := by rw [hΔ]; ring
      rw [h4]
      field_simp
      ring
    have h5 : ((J0 + (k + 1) * (2 * n) : ℕ) : ℝ) < J1 := by
      have h6 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast
      nlinarith
    exact_mod_cast h5
  have halt : ∀ j ∈ Finset.Icc J0 J1, 0 < (-1 : ℝ) ^ j * w (y j) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hπ := Real.pi_pos
    have hjl : t ^ ρ ≤ j * π := by
      have h1 := (Nat.ceil_le.1 hj.1)
      rwa [div_le_iff₀ hπ] at h1
    have hju : j * π ≤ ((1 + ν / 2) * t) ^ ρ := by
      have h1 := (Nat.le_floor_iff (by positivity)).1 hj.2
      rwa [le_div_iff₀ hπ] at h1
    have hyl : t ≤ y j := by
      have h1 := Real.rpow_le_rpow (by positivity) hjl (inv_pos.2 hρ).le
      rwa [Real.rpow_rpow_inv ht0.le hρ.ne'] at h1
    have hyu : y j ≤ (1 + ν / 2) * t := by
      have h1 := Real.rpow_le_rpow (by positivity) hju (inv_pos.2 hρ).le
      rwa [Real.rpow_rpow_inv (mul_nonneg (by linarith) ht0.le) hρ.ne'] at h1
    have hyρ : y j ^ ρ = j * π := Real.rpow_inv_rpow (by positivity) hρ.ne'
    have hkh : (k : ℝ) * h ≤ ν / 2 * t := by
      have e : (k : ℝ) * h = (k * d * t ^ (-ρ)) * t := by
        rw [hh, show (1 : ℝ) - ρ = -ρ + 1 by ring, Real.rpow_add_one ht0.ne']
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hTs ht0.le
    obtain ⟨ξ, hξ, hξe⟩ := exists_fwdDiff_eq hh0 k (fun z => F z - 1) (hF.sub contDiff_const) (y j)
    have hξl : t ≤ ξ := hyl.trans hξ.1
    have hξu : ξ ≤ (1 + ν) * t := by
      have := hξ.2
      linarith
    have hξ0 : 0 < ξ := lt_of_lt_of_le ht0 hξl
    -- the variation of `x ^ ρ`
    have hvar : |ξ ^ ρ - j * π| ≤ 1 / 4 := by
      rcases eq_or_lt_of_le hξ.1 with h1 | h1
      · rw [← h1, hyρ, sub_self, abs_zero]; norm_num
      have hyj0 : 0 < y j := lt_of_lt_of_le ht0 hyl
      obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ ρ)
        (fun x => ρ * x ^ (ρ - 1)) h1
        (Real.continuous_rpow_const hρ.le).continuousOn
        (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (hyj0.trans hx.1).ne'))
      rw [eq_div_iff (sub_ne_zero.2 h1.ne'), hyρ] at hz'
      have hzl : t ≤ z := hyl.trans hz.1.le
      have hzu : z ≤ (1 + ν) * t := hz.2.le.trans hξu
      have hz0 : 0 < z := lt_of_lt_of_le ht0 hzl
      have hzb : z ^ (ρ - 1) ≤ M0 * t ^ (ρ - 1) := by
        rcases le_total 1 ρ with h2 | h2
        · refine (Real.rpow_le_rpow hz0.le hzu (by linarith)).trans ?_
          rw [Real.mul_rpow (by linarith) ht0.le]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht0.le _)
        · exact (Real.rpow_le_rpow_of_nonpos ht0 hzl (by linarith)).trans
            (le_mul_of_one_le_left (Real.rpow_nonneg ht0.le _) hM01)
      rw [← hz', abs_of_nonneg (mul_nonneg (mul_nonneg hρ.le (Real.rpow_nonneg hz0.le _))
        (sub_nonneg.2 h1.le))]
      have hlen : ξ - y j ≤ k * h := by
        have := hξ.2
        linarith
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hzb hρ.le) hlen (sub_nonneg.2 h1.le)
        (mul_nonneg hρ.le (mul_nonneg (by linarith) (Real.rpow_nonneg ht0.le _)))).trans ?_
      have e : t ^ (ρ - 1) * t ^ (1 - ρ) = 1 := by
        rw [← Real.rpow_add ht0, show ρ - 1 + (1 - ρ) = 0 by ring, Real.rpow_zero]
      have e2 : ρ * (M0 * t ^ (ρ - 1)) * (k * h) = ρ * M0 * (k * d) := by
        rw [hh]
        linear_combination (ρ * M0 * k * d) * e
      rw [e2]
      exact hdk
    -- the value of the difference of the target
    set V := ξ ^ b * q ξ / B0 with hV
    have hFval : s * Δ_[h]^[k] (fun z => F z - 1) (y j) = (t / ξ) ^ b * V := by
      rw [hξe, hder, hs, hV, Real.div_rpow ht0.le hξ0.le]
      have h1 : ξ ^ b ≠ 0 := (Real.rpow_pos_of_pos hξ0 _).ne'
      have h2 : h ^ k ≠ 0 := pow_ne_zero _ hh0.ne'
      rcases neg_one_pow_eq_or ℝ k with h3 | h3 <;> rw [h3] <;> field_simp
    have herr : |s * Δ_[h]^[k] (fun z => F z - 1) (y j) - s * Δ_[h]^[k] (fun z => u z - 1) (y j)|
        ≤ lam / 8 := by
      have h1 : Δ_[h]^[k] (fun z => F z - 1) (y j) - Δ_[h]^[k] (fun z => u z - 1) (y j)
          = Δ_[h]^[k] (fun z => F z - u z) (y j) := by
        simp only [fwdDiff_iter_eq_sum_shift, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← smul_sub]
        congr 1
        ring
      have h2 : |Δ_[h]^[k] (fun z => F z - u z) (y j)| ≤ 2 ^ k * (c * (n : ℝ) ^ (-p)) := by
        refine abs_fwdDiff_le k fun i _ => (happ _ ?_).le
        have : 0 ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh0.le
        have : 0 ≤ y j := by positivity
        linarith
      have h3 : |s| = t ^ b / (h ^ k * κ * B0) := by
        rw [hs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Real.rpow_nonneg ht0.le _), abs_of_pos]
        have := pow_pos hh0 k
        positivity
      have h4 : t ^ b = h ^ k / d ^ k * (Y ^ p * (n : ℝ) ^ p) := by
        have h5 : h ^ k = d ^ k * t ^ ((1 - ρ) * k) := by
          rw [hh, mul_pow, Real.rpow_mul_natCast ht0.le]
        have h6 : Y ^ p * (n : ℝ) ^ p = t ^ (ρ * p) := by
          rw [← Real.mul_rpow hY0.le hn0.le, ← htρ, Real.rpow_mul ht0.le]
        rw [h5, h6, mul_div_cancel_left₀ _ (pow_ne_zero _ hd0.ne'), ← Real.rpow_add ht0]
        congr 1
        rw [hb, hp]
        field_simp
        ring
      rw [← mul_sub, h1, abs_mul]
      refine (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans (le_of_eq ?_)
      have h7 : (n : ℝ) ^ p * (n : ℝ) ^ (-p) = 1 := by
        rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
      have h8 : h ^ k ≠ 0 := pow_ne_zero _ hh0.ne'
      have h9 : d ^ k ≠ 0 := pow_ne_zero _ hd0.ne'
      have h10 : Y ^ p ≠ 0 := (Real.rpow_pos_of_pos hY0 _).ne'
      have h11 : (n : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
      rw [h3, h4, Real.rpow_neg hn0.le, hc]
      field_simp
    -- the sign
    have hVe : |V - 1 - lam * Real.cos (ξ ^ ρ)| ≤ lam / 8 := by
      have h1 := (hX ξ (htX.trans hξl)).le
      have e : V - 1 - lam * Real.cos (ξ ^ ρ)
          = (ξ ^ b * q ξ - B0 * lam * Real.cos (ξ ^ ρ) - B0) / B0 := by
        rw [hV]; field_simp; ring
      rw [e, abs_div, abs_of_pos hB0, div_le_iff₀ hB0, mul_comm (lam / 8)]
      exact h1
    set δ := ξ ^ ρ - j * π with hδ
    have hcos : Real.cos (ξ ^ ρ) = (-1) ^ j * Real.cos δ := by
      rw [← Real.cos_add_nat_mul_pi, hδ, sub_add_cancel]
    have hcδ : 3 / 4 ≤ Real.cos δ := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := δ)
      have h2 : δ ^ 2 ≤ (1 / 4) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvar 2
      linarith
    set σ := (t / ξ) ^ b with hσ
    have hσ1 : σ ≤ 1 :=
      Real.rpow_le_one (div_nonneg ht0.le hξ0.le) ((div_le_one hξ0).2 hξl) hb0.le
    have hσ0 : (1 + ν) ^ (-b) ≤ σ := by
      rw [Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith)]
      refine Real.rpow_le_rpow (by positivity) ?_ hb0.le
      rw [le_div_iff₀ hξ0, inv_mul_le_iff₀ (by linarith)]
      exact hξu
    have hσs : (1 - σ) * (1 + 2 * lam) ≤ lam / 8 :=
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans hν.le
    have hw' : w (y j) = s * Δ_[h]^[k] (fun z => u z - 1) (y j) - 1 := rfl
    have hVb := abs_le.1 hVe
    have heb := abs_le.1 herr
    rw [hFval] at heb
    have hc1 := Real.cos_le_one δ
    rw [hcos] at hVb
    rcases neg_one_pow_eq_or ℝ j with hj1 | hj1
    · rw [hj1, one_mul] at hVb ⊢
      rw [hw']
      have hVl : 1 + 5 * lam / 8 ≤ V := by
        have := mul_le_mul_of_nonneg_left hcδ hlam.le
        linarith [hVb.1]
      have hVu : V ≤ 1 + 2 * lam := by
        have := mul_le_mul_of_nonneg_left hc1 hlam.le
        linarith [hVb.2]
      have h2 : (1 - σ) * V ≤ lam / 8 :=
        (mul_le_mul_of_nonneg_left hVu (by linarith)).trans hσs
      linarith [heb.2]
    · rw [hj1] at hVb ⊢
      rw [hw']
      have hVu : V ≤ 1 - 5 * lam / 8 := by
        have := mul_le_mul_of_nonneg_left hcδ hlam.le
        linarith [hVb.2]
      have hVl : 0 ≤ V := by
        have := mul_le_mul_of_nonneg_left hc1 hlam.le
        linarith [hVb.1]
      have h2 : σ * V ≤ V := mul_le_of_le_one_left hVl hσ1
      linarith [heb.1]
  have := le_of_alternating (w := fun j => w (y j)) (y := y) hwr (fun _ => rfl)
    (fun j _ => by positivity) hymono halt
  omega

end ErdosReddyRational
