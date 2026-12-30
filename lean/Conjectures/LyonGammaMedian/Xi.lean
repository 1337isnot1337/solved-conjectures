import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The Berg–Pedersen auxiliary function in an explicit parametrisation

Write `u < 0 < v` for the two solutions of `e^{-u} + u = e^{-v} + v` and `v - u = 2h`.
Then `e^{-u} = 1 + p h`, `e^{-v} = 1 - q h` with the explicit `p`, `q` below, and the
Berg–Pedersen function `ξ` of the common value `T = e^{-u} + u` is `Ξ h = 1 / q h - 1 / p h`.
The two facts about `ξ` used later, `ξ' ≥ 0` and `ξ' ≤ 8/135`, become inequalities between
`h` and `c h = h coth h - 1`, proved with continued-fraction bounds for `c`.
-/

namespace LyonGammaMedian

open Real Set Filter Topology

/-- `h coth h - 1`. -/
noncomputable def c (h : ℝ) : ℝ := h - 1 + 2 * h / (exp (2 * h) - 1)

noncomputable def p (h : ℝ) : ℝ := h + c h

noncomputable def q (h : ℝ) : ℝ := h - c h

lemma expm1_pos {h : ℝ} (hh : 0 < h) : 0 < exp (2 * h) - 1 := by
  have := add_one_lt_exp (show (2 * h) ≠ 0 by linarith)
  linarith

lemma q_eq (h : ℝ) : q h = 1 - 2 * h / (exp (2 * h) - 1) := by unfold q c; ring

lemma q_pos {h : ℝ} (hh : 0 < h) : 0 < q h := by
  have h1 := expm1_pos hh
  have h2 := add_one_lt_exp (show (2 * h) ≠ 0 by linarith)
  rw [q_eq, sub_pos, div_lt_one h1]; linarith

lemma q_lt_one {h : ℝ} (hh : 0 < h) : q h < 1 := by
  have h1 := expm1_pos hh
  have : 0 < 2 * h / (exp (2 * h) - 1) := div_pos (by linarith) h1
  rw [q_eq]; linarith

lemma hasDerivAt_c {h : ℝ} (hh : 0 < h) :
    HasDerivAt c ((h ^ 2 - c h - c h ^ 2) / h) h := by
  have h1 := (expm1_pos hh).ne'
  have hd : HasDerivAt (fun t => exp (2 * t) - 1) (exp (2 * h) * 2) h := by
    have := ((hasDerivAt_id h).const_mul 2).exp.sub_const 1
    simpa using this
  have hn : HasDerivAt (fun t : ℝ => 2 * t) 2 h := by
    simpa using (hasDerivAt_id h).const_mul 2
  have := ((hasDerivAt_id h).sub_const 1).add (hn.div hd h1)
  refine this.congr_deriv ?_
  unfold c
  have h0 := hh.ne'
  field_simp
  ring

/-- Comparison of a subsolution and a supersolution of `h y' = h² - y - y²`. -/
lemma riccati_compare (f f' g g' : ℝ → ℝ) (hf : ∀ t, 0 < t → HasDerivAt f (f' t) t)
    (hg : ∀ t, 0 < t → HasDerivAt g (g' t) t)
    (hf0 : ∀ t, 0 < t → 0 ≤ f t) (hg0 : ∀ t, 0 < t → 0 ≤ g t)
    (hfsub : ∀ t, 0 < t → t * f' t ≤ t ^ 2 - f t - f t ^ 2)
    (hgsup : ∀ t, 0 < t → t ^ 2 - g t - g t ^ 2 ≤ t * g' t)
    (hflim : Tendsto (fun t => t * f t) (𝓝[>] 0) (𝓝 0))
    (hglim : Tendsto (fun t => t * g t) (𝓝[>] 0) (𝓝 0))
    {h : ℝ} (hh : 0 < h) : f h ≤ g h := by
  by_contra hcon
  push Not at hcon
  set w : ℝ → ℝ := fun t => t * (g t - f t) with hw
  have hwh : w h < 0 := mul_neg_of_pos_of_neg hh (by linarith)
  have hwlim : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    have := hglim.sub hflim
    rw [sub_zero] at this
    exact this.congr (fun t => by simp only [hw]; ring)
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), w h / 2 < w t :=
    hwlim.eventually (lt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < h :=
    nhdsWithin_le_nhds (Iio_mem_nhds hh)
  obtain ⟨e, ⟨hwe, heh⟩, he0⟩ := ((hev.and hev2).and self_mem_nhdsWithin).exists
  have he0' : (0:ℝ) < e := he0
  have hwd : ∀ t, 0 < t → HasDerivAt w (1 * (g t - f t) + t * (g' t - f' t)) t :=
    fun t ht => (hasDerivAt_id t).mul ((hg t ht).sub (hf t ht))
  set S := Icc e h ∩ w ⁻¹' Ici (w h / 2) with hS
  have hcont : ContinuousOn w (Icc e h) := fun t ht =>
    (hwd t (lt_of_lt_of_le he0' ht.1)).continuousAt.continuousWithinAt
  have hSclosed : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨e, ⟨le_rfl, heh.le⟩, hwe.le⟩
  have hSbdd : BddAbove S := ⟨h, fun t ht => ht.1.2⟩
  have hb := hSclosed.csSup_mem hSne hSbdd
  set b := sSup S with hbdef
  have hbh : b < h := by
    rcases lt_or_eq_of_le hb.1.2 with h1 | h1
    · exact h1
    · exfalso
      have : w h / 2 ≤ w h := by simpa [h1] using hb.2
      linarith
  have hb0 : 0 < b := lt_of_lt_of_le he0' hb.1.1
  obtain ⟨t, ht, hsl⟩ := exists_hasDerivAt_eq_slope w
    (fun t => 1 * (g t - f t) + t * (g' t - f' t)) hbh
    (hcont.mono (Icc_subset_Icc hb.1.1 le_rfl)) (fun t ht => hwd t (hb0.trans ht.1))
  have ht0 : 0 < t := hb0.trans ht.1
  have hwt : w t < w h / 2 := by
    by_contra hge
    push Not at hge
    have : t ∈ S := ⟨⟨hb.1.1.trans ht.1.le, ht.2.le⟩, hge⟩
    exact absurd (le_csSup hSbdd this) (not_le.2 ht.1)
  have hneg : g t - f t < 0 := by
    have h1 : t * (g t - f t) < 0 := lt_trans hwt (by linarith)
    by_contra hge
    push Not at hge
    exact absurd h1 (not_lt.2 (mul_nonneg ht0.le hge))
  have hder : 0 ≤ 1 * (g t - f t) + t * (g' t - f' t) := by
    have h2 := hfsub t ht0
    have h4 := hgsup t ht0
    have h3 : 0 ≤ (f t - g t) * (g t + f t) :=
      mul_nonneg (by linarith) (add_nonneg (hg0 t ht0) (hf0 t ht0))
    nlinarith
  rw [hsl] at hder
  have hwb : w h / 2 ≤ w b := hb.2
  have : (w h - w b) / (h - b) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith

lemma c_pos {h : ℝ} (hh : 0 < h) : 0 < c h := by
  have h1 := expm1_pos hh
  have hkey : (1 - h) * (exp (2 * h) - 1) < 2 * h := by
    have hmono : StrictMonoOn (fun t => (t - 1) * exp (2 * t) + t + 1) (Ici 0) := by
      have hd : ∀ t : ℝ, HasDerivAt (fun t => (t - 1) * exp (2 * t) + t + 1)
          ((2 * t - 1) * exp (2 * t) + 1) t := by
        intro t
        have he : HasDerivAt (fun t : ℝ => exp (2 * t)) (exp (2 * t) * 2) t := by
          simpa using ((hasDerivAt_id t).const_mul 2).exp
        have := ((((hasDerivAt_id t).sub_const 1).mul he).add (hasDerivAt_id t)).add_const 1
        refine this.congr_deriv ?_
        simp only [id]; ring
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t ht => ?_)
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      rw [(hd t).deriv]
      have h2 : (1 - 2 * t) * exp (2 * t) < 1 := by
        have h3 := add_one_lt_exp (show -(2 * t) ≠ 0 by linarith)
        have h4 : (1 - 2 * t) * exp (2 * t) < exp (-(2 * t)) * exp (2 * t) :=
          mul_lt_mul_of_pos_right (by linarith) (exp_pos _)
        rwa [← exp_add, neg_add_cancel, exp_zero] at h4
      nlinarith
    have := hmono self_mem_Ici (show h ∈ Ici 0 from hh.le) hh
    norm_num at this
    nlinarith
  have : (1 - h) < 2 * h / (exp (2 * h) - 1) := (lt_div_iff₀ h1).2 hkey
  unfold c; linarith

lemma c_le {h : ℝ} (hh : 0 < h) : c h ≤ h := by
  have := q_pos hh
  unfold q at this; linarith

lemma tendsto_mul_c : Tendsto (fun t => t * c t) (𝓝[>] 0) (𝓝 0) := by
  have h2 : Tendsto (fun t : ℝ => t * t) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t * t) (𝓝 0) (𝓝 (0 * 0)) := tendsto_id.mul tendsto_id
    rw [mul_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (le_of_lt ht) (c_pos ht).le
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_le_mul_of_nonneg_left (c_le ht) (le_of_lt ht)

noncomputable def cLo (h : ℝ) : ℝ := (315 * h ^ 2 + 14 * h ^ 4) / (945 + 105 * h ^ 2 + h ^ 4)

noncomputable def cUp (h : ℝ) : ℝ := h ^ 2 * (35 + h ^ 2) / (105 + 10 * h ^ 2)

lemma cLo_den (h : ℝ) : (0:ℝ) < 945 + 105 * h ^ 2 + h ^ 4 := by positivity
lemma cUp_den (h : ℝ) : (0:ℝ) < 105 + 10 * h ^ 2 := by positivity

lemma cLo_nonneg (h : ℝ) : 0 ≤ cLo h := by unfold cLo; positivity
lemma cUp_nonneg (h : ℝ) : 0 ≤ cUp h := by unfold cUp; positivity

lemma hasDerivAt_cLo (t : ℝ) : HasDerivAt cLo
    (210 * t * (11 * t ^ 4 + 252 * t ^ 2 + 2835) / (t ^ 4 + 105 * t ^ 2 + 945) ^ 2) t := by
  have hn := ((hasDerivAt_pow 2 t).const_mul 315).add ((hasDerivAt_pow 4 t).const_mul 14)
  have hd := (((hasDerivAt_pow 2 t).const_mul 105).const_add 945).add (hasDerivAt_pow 4 t)
  refine (hn.div hd (cLo_den t).ne').congr_deriv ?_
  have h1 := (cLo_den t).ne'
  have h2 : t ^ 4 + 105 * t ^ 2 + 945 ≠ 0 := by positivity
  simp only [Pi.add_apply]
  push_cast
  field_simp
  ring

lemma hasDerivAt_cUp (t : ℝ) : HasDerivAt cUp
    (2 * t * (2 * t ^ 4 + 42 * t ^ 2 + 735) / (5 * (2 * t ^ 2 + 21) ^ 2)) t := by
  have hn := (hasDerivAt_pow 2 t).mul ((hasDerivAt_pow 2 t).const_add 35)
  have hd := ((hasDerivAt_pow 2 t).const_mul 10).const_add 105
  refine (hn.div hd (cUp_den t).ne').congr_deriv ?_
  have h1 := (cUp_den t).ne'
  have h2 : 2 * t ^ 2 + 21 ≠ 0 := by positivity
  simp only [Pi.mul_apply]
  push_cast
  field_simp
  ring

lemma tendsto_mul_of_continuous {r : ℝ → ℝ} (hr : ContinuousAt r 0) :
    Tendsto (fun t => t * r t) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t => t * r t) (𝓝 0) (𝓝 (0 * r 0)) := tendsto_id.mul hr
  rw [zero_mul] at h
  exact tendsto_nhdsWithin_of_tendsto_nhds h

lemma cLo_le_c {h : ℝ} (hh : 0 < h) : cLo h ≤ c h := by
  refine riccati_compare cLo _ c _ (fun t _ => hasDerivAt_cLo t) (fun t ht => hasDerivAt_c ht)
    (fun t _ => cLo_nonneg t) (fun t ht => (c_pos ht).le) (fun t _ => ?_) (fun t ht => ?_)
    (tendsto_mul_of_continuous (hasDerivAt_cLo 0).continuousAt) tendsto_mul_c hh
  · have key : t * (210 * t * (11 * t ^ 4 + 252 * t ^ 2 + 2835) / (t ^ 4 + 105 * t ^ 2 + 945) ^ 2)
        - (t ^ 2 - cLo t - cLo t ^ 2) = -(t ^ 10 / (t ^ 4 + 105 * t ^ 2 + 945) ^ 2) := by
      have h2 : t ^ 4 + 105 * t ^ 2 + 945 ≠ 0 := by positivity
      have e : 945 + 105 * t ^ 2 + t ^ 4 = t ^ 4 + 105 * t ^ 2 + 945 := by ring
      unfold cLo
      rw [e]; field_simp; ring
    have : 0 ≤ t ^ 10 / (t ^ 4 + 105 * t ^ 2 + 945) ^ 2 := by positivity
    linarith
  · have h0 := ht.ne'
    exact le_of_eq (by field_simp)

lemma c_le_cUp {h : ℝ} (hh : 0 < h) : c h ≤ cUp h := by
  refine riccati_compare c _ cUp _ (fun t ht => hasDerivAt_c ht) (fun t _ => hasDerivAt_cUp t)
    (fun t ht => (c_pos ht).le) (fun t _ => cUp_nonneg t) (fun t ht => ?_) (fun t _ => ?_)
    tendsto_mul_c (tendsto_mul_of_continuous (hasDerivAt_cUp 0).continuousAt) hh
  · have h0 := ht.ne'
    exact le_of_eq (by field_simp)
  · have key : t * (2 * t * (2 * t ^ 4 + 42 * t ^ 2 + 735) / (5 * (2 * t ^ 2 + 21) ^ 2))
        - (t ^ 2 - cUp t - cUp t ^ 2) = t ^ 8 / (25 * (2 * t ^ 2 + 21) ^ 2) := by
      have h2 : 2 * t ^ 2 + 21 ≠ 0 := by positivity
      have e : 105 + 10 * t ^ 2 = 5 * (2 * t ^ 2 + 21) := by ring
      unfold cUp
      rw [e]; field_simp; ring
    have : 0 ≤ t ^ 8 / (25 * (2 * t ^ 2 + 21) ^ 2) := by positivity
    linarith

/-! ### The two inequalities -/

noncomputable def F (h x : ℝ) : ℝ := h ^ 4 - x ^ 4 - x ^ 3 - 3 * x * h ^ 2

lemma F_antitone {h x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    3 * h ^ 2 * (y - x) ≤ F h x - F h y := by
  have h4 : x ^ 4 ≤ y ^ 4 := by gcongr
  have h3 : x ^ 3 ≤ y ^ 3 := by gcongr
  unfold F; nlinarith

lemma F_cUp_nonneg {h : ℝ} (hh : 0 < h) (h3 : h ≤ 3) : 0 ≤ F h (cUp h) := by
  have key : F h (cUp h) = h ^ 6 * (3601500 + 1225 * h ^ 4 - h ^ 10 - 150 * h ^ 8 - 1505 * h ^ 6)
      / (625 * (2 * h ^ 2 + 21) ^ 4) := by
    have h2 : 2 * h ^ 2 + 21 ≠ 0 := by positivity
    have e : 105 + 10 * h ^ 2 = 5 * (2 * h ^ 2 + 21) := by ring
    unfold F cUp
    rw [e]; field_simp; ring
  rw [key]
  have b6 : h ^ 6 ≤ 3 ^ 6 := by gcongr
  have b8 : h ^ 8 ≤ 3 ^ 8 := by gcongr
  have b10 : h ^ 10 ≤ 3 ^ 10 := by gcongr
  have p4 : 0 ≤ h ^ 4 := by positivity
  norm_num at b6 b8 b10
  have : 0 ≤ 3601500 + 1225 * h ^ 4 - h ^ 10 - 150 * h ^ 8 - 1505 * h ^ 6 := by linarith
  exact div_nonneg (mul_nonneg (by positivity) this) (by positivity)

lemma G_cLo_nonneg {h : ℝ} (hh : 0 < h) (h3 : h ≤ 3) :
    135 * F h (cLo h) ≤ 4 * (h ^ 2 - cLo h ^ 2) ^ 3 := by
  have key : 4 * (h ^ 2 - cLo h ^ 2) ^ 3 - 135 * F h (cLo h) = h ^ 8 *
      (4 * h ^ 22 + 33 * h ^ 20 - 27888 * h ^ 18 - 11852554 * h ^ 16 - 856106685 * h ^ 14
        - 25187174775 * h ^ 12 - 9933117075 * h ^ 10 + 17468908537500 * h ^ 8
        + 563828010991875 * h ^ 6 + 8616918895003125 * h ^ 4 + 60290519987250000 * h ^ 2
        + 135653669971312500) / (h ^ 4 + 105 * h ^ 2 + 945) ^ 6 := by
    have h2 : h ^ 4 + 105 * h ^ 2 + 945 ≠ 0 := by positivity
    have e : 945 + 105 * h ^ 2 + h ^ 4 = h ^ 4 + 105 * h ^ 2 + 945 := by ring
    unfold F cLo
    rw [e]; field_simp; ring
  have b10 : h ^ 10 ≤ 3 ^ 10 := by gcongr
  have b12 : h ^ 12 ≤ 3 ^ 12 := by gcongr
  have b14 : h ^ 14 ≤ 3 ^ 14 := by gcongr
  have b16 : h ^ 16 ≤ 3 ^ 16 := by gcongr
  have b18 : h ^ 18 ≤ 3 ^ 18 := by gcongr
  norm_num at b10 b12 b14 b16 b18
  have : 0 ≤ 4 * h ^ 22 + 33 * h ^ 20 - 27888 * h ^ 18 - 11852554 * h ^ 16 - 856106685 * h ^ 14
        - 25187174775 * h ^ 12 - 9933117075 * h ^ 10 + 17468908537500 * h ^ 8
        + 563828010991875 * h ^ 6 + 8616918895003125 * h ^ 4 + 60290519987250000 * h ^ 2
        + 135653669971312500 := by
    have : 0 ≤ h ^ 22 := by positivity
    have : 0 ≤ h ^ 20 := by positivity
    have : 0 ≤ h ^ 8 := by positivity
    have : 0 ≤ h ^ 6 := by positivity
    have : 0 ≤ h ^ 4 := by positivity
    have : 0 ≤ h ^ 2 := by positivity
    linarith
  have : 0 ≤ 4 * (h ^ 2 - cLo h ^ 2) ^ 3 - 135 * F h (cLo h) := by
    rw [key]; exact div_nonneg (mul_nonneg (by positivity) this) (by positivity)
  linarith

lemma sq_sub_cLo {h : ℝ} (hh : 0 < h) (h3 : h ≤ 3) : h ^ 2 - cLo h ^ 2 ≤ 2 * h := by
  have key : 2 * h - (h ^ 2 - cLo h ^ 2) = h * (1786050 - 893025 * h + 396900 * h ^ 2
      - 99225 * h ^ 3 + 25830 * h ^ 4 - 4095 * h ^ 5 + 420 * h ^ 6 - 14 * h ^ 7 + 2 * h ^ 8
      - h ^ 9) / (h ^ 4 + 105 * h ^ 2 + 945) ^ 2 := by
    have h2 : h ^ 4 + 105 * h ^ 2 + 945 ≠ 0 := by positivity
    have e : 945 + 105 * h ^ 2 + h ^ 4 = h ^ 4 + 105 * h ^ 2 + 945 := by ring
    unfold cLo
    rw [e]; field_simp; ring
  have b : 0 ≤ 1786050 - 893025 * h + 396900 * h ^ 2
      - 99225 * h ^ 3 + 25830 * h ^ 4 - 4095 * h ^ 5 + 420 * h ^ 6 - 14 * h ^ 7 + 2 * h ^ 8
      - h ^ 9 := by
    have e1 : 0 ≤ h ^ 2 * (3 - h) := mul_nonneg (by positivity) (by linarith)
    have e3 : 0 ≤ h ^ 4 * (3 - h) := mul_nonneg (by positivity) (by linarith)
    have e5 : 0 ≤ h ^ 6 * (3 - h) := mul_nonneg (by positivity) (by linarith)
    have e7 : h ^ 9 ≤ 27 * h ^ 6 := by
      have : h ^ 3 ≤ 3 ^ 3 := by gcongr
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ h ^ 6 by positivity)]
    have p8 : 0 ≤ h ^ 8 := by positivity
    have p4 : 0 ≤ h ^ 4 := by positivity
    have p2 : 0 ≤ h ^ 2 := by positivity
    nlinarith
  have : 0 ≤ 2 * h - (h ^ 2 - cLo h ^ 2) := by
    rw [key]; exact div_nonneg (mul_nonneg hh.le b) (by positivity)
  linarith

lemma exp_six : (403 : ℝ) ≤ exp 6 := by
  have h1 : (2.718 : ℝ) ≤ exp 1 := by have := exp_one_gt_d9; linarith
  have h2 : exp 6 = exp 1 ^ 6 := by rw [← exp_nat_mul]; norm_num
  rw [h2]
  calc (403 : ℝ) ≤ 2.718 ^ 6 := by norm_num
    _ ≤ exp 1 ^ 6 := by gcongr

/-- Both inequalities for `h ≥ 3`. -/
lemma large_h {h : ℝ} (h3 : 3 ≤ h) :
    (1 - q h) * p h ^ 3 ≤ (1 + p h) * q h ^ 3 ∧
    135 * ((1 + p h) * q h ^ 3 - (1 - q h) * p h ^ 3) ≤ 8 * p h ^ 3 * q h ^ 3 := by
  have hh : 0 < h := by linarith
  set E := exp (2 * h) - 1 with hE
  have E0 : 0 < E := expm1_pos hh
  have esplit : exp (2 * h) = exp 6 * exp (2 * h - 6) := by rw [← exp_add]; congr 1; ring
  have l1 : 403 * (2 * h - 5) ≤ exp (2 * h) := by
    rw [esplit]
    exact mul_le_mul exp_six (by have := add_one_le_exp (2 * h - 6); linarith) (by linarith)
      (exp_pos _).le
  have l3 : 403 * (h / 3) ^ 3 ≤ exp (2 * h) := by
    rw [esplit]
    refine mul_le_mul exp_six ?_ (by positivity) (exp_pos _).le
    have h4 : h / 3 ≤ exp ((2 * h - 6) / 3) := by
      have := add_one_le_exp ((2 * h - 6) / 3); linarith
    have h5 : exp (2 * h - 6) = exp ((2 * h - 6) / 3) ^ 3 := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [h5]; gcongr
  have E1 : 40 * h ≤ E := by rw [hE]; linarith
  have E3 : 14 * h ^ 3 ≤ E := by
    have : (27:ℝ) ≤ h ^ 3 := by
      calc (27:ℝ) = 3 ^ 3 := by norm_num
        _ ≤ h ^ 3 := by gcongr
    rw [hE]; rw [div_pow] at l3; linarith
  have hr : 1 - q h = 2 * h / E := by rw [q_eq]; ring
  have r0 : 0 ≤ 1 - q h := by rw [hr]; positivity
  have r20 : 1 - q h ≤ 1 / 20 := by
    rw [hr, div_le_iff₀ E0]; linarith
  have r3 : (1 - q h) * (7 * h ^ 2) ≤ 1 := by
    rw [hr, div_mul_eq_mul_div, div_le_one E0]; nlinarith
  have qlo : 19 / 20 ≤ q h := by linarith
  have qhi : q h ≤ 1 := by linarith
  have hp : p h = 2 * h - q h := by unfold p q; ring
  have plo : 2 * h - 1 ≤ p h := by rw [hp]; linarith
  have phi : p h ≤ 2 * h := by rw [hp]; linarith
  have p0 : 0 ≤ p h := by linarith
  have q3 : (857 / 1000 : ℝ) ≤ q h ^ 3 := by
    calc (857 / 1000 : ℝ) ≤ (19 / 20) ^ 3 := by norm_num
      _ ≤ q h ^ 3 := by gcongr
  have q31 : q h ^ 3 ≤ 1 := pow_le_one₀ (by linarith) qhi
  have p3 : p h ^ 3 ≤ (2 * h) ^ 3 := by gcongr
  constructor
  · have a : (1 - q h) * p h ^ 3 ≤ (1 - q h) * (2 * h) ^ 3 := mul_le_mul_of_nonneg_left p3 r0
    have b : (1 - q h) * (2 * h) ^ 3 ≤ 8 / 7 * h := by
      have := mul_le_mul_of_nonneg_left r3 hh.le
      nlinarith
    have d : (2 * h) * (857 / 1000) ≤ (1 + p h) * q h ^ 3 :=
      mul_le_mul (by linarith) q3 (by norm_num) (by linarith)
    linarith
  · have a : (1 + p h) * q h ^ 3 - (1 - q h) * p h ^ 3 ≤ 1 + p h := by
      have : (1 + p h) * q h ^ 3 ≤ (1 + p h) * 1 := mul_le_mul_of_nonneg_left q31 (by linarith)
      have : 0 ≤ (1 - q h) * p h ^ 3 := mul_nonneg r0 (by positivity)
      linarith
    have a' : 1 + p h ≤ 2 * h + 1 / 20 := by rw [hp]; linarith
    have b : (2 * h - 1) ^ 3 * (857 / 1000) ≤ p h ^ 3 * q h ^ 3 := by
      have : (2 * h - 1) ^ 3 ≤ p h ^ 3 := by
        have : 0 ≤ 2 * h - 1 := by linarith
        gcongr
      exact mul_le_mul this q3 (by norm_num) (by positivity)
    have d : 135 * (2 * h + 1 / 20) ≤ 8 * ((2 * h - 1) ^ 3 * (857 / 1000)) := by
      have : (25:ℝ) * (2 * h - 1) ≤ (2 * h - 1) ^ 3 := by
        have h5 : (5:ℝ) ≤ 2 * h - 1 := by linarith
        have : (25:ℝ) ≤ (2 * h - 1) ^ 2 := by nlinarith
        nlinarith
      nlinarith
    nlinarith

lemma expr_eq (h : ℝ) : (1 + p h) * q h ^ 3 - (1 - q h) * p h ^ 3 = 2 * F h (c h) := by
  unfold p q F; ring

lemma small_h {h : ℝ} (hh : 0 < h) (h3 : h ≤ 3) :
    0 ≤ F h (c h) ∧ 135 * F h (c h) ≤ 4 * (h ^ 2 - c h ^ 2) ^ 3 := by
  have hc0 := (c_pos hh).le
  have lo := cLo_le_c hh
  have hch := c_le hh
  constructor
  · have := F_antitone (h := h) hc0 (c_le_cUp hh)
    have := F_cUp_nonneg hh h3
    have : 0 ≤ 3 * h ^ 2 * (cUp h - c h) :=
      mul_nonneg (by positivity) (by have := c_le_cUp hh; linarith)
    linarith
  · have G := G_cLo_nonneg hh h3
    have l0 := cLo_nonneg h
    have m := F_antitone (h := h) l0 lo
    have s := sq_sub_cLo hh h3
    set a := h ^ 2 - c h ^ 2 with ha
    set b := h ^ 2 - cLo h ^ 2 with hb
    have a0 : 0 ≤ a := by
      have : c h ^ 2 ≤ h ^ 2 := by gcongr
      linarith
    have hab : a ≤ b := by
      have : cLo h ^ 2 ≤ c h ^ 2 := by gcongr
      linarith
    have cube : b ^ 3 - a ^ 3 ≤ (b - a) * (3 * b ^ 2) := by
      have h1 : a ^ 2 ≤ b ^ 2 := by gcongr
      have h2 : a * b ≤ b * b := mul_le_mul_of_nonneg_right hab (a0.trans hab)
      have : b ^ 3 - a ^ 3 = (b - a) * (a ^ 2 + a * b + b ^ 2) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have ba : b - a ≤ (c h - cLo h) * 6 := by
      have : b - a = (c h - cLo h) * (c h + cLo h) := by rw [ha, hb]; ring
      rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have b2 : b ^ 2 ≤ (2 * h) ^ 2 := by
      have : 0 ≤ b := a0.trans hab
      gcongr
    have k : (b - a) * (3 * b ^ 2) ≤ (c h - cLo h) * 6 * (3 * (2 * h) ^ 2) :=
      mul_le_mul ba (by linarith) (by positivity) (by linarith)
    have : 0 ≤ h ^ 2 * (c h - cLo h) := mul_nonneg (by positivity) (by linarith)
    nlinarith

lemma ineq_one {h : ℝ} (hh : 0 < h) : (1 - q h) * p h ^ 3 ≤ (1 + p h) * q h ^ 3 := by
  rcases le_total h 3 with h3 | h3
  · have := (small_h hh h3).1
    have := expr_eq h
    linarith
  · exact (large_h h3).1

lemma ineq_two {h : ℝ} (hh : 0 < h) :
    135 * ((1 + p h) * q h ^ 3 - (1 - q h) * p h ^ 3) ≤ 8 * p h ^ 3 * q h ^ 3 := by
  rcases le_total h 3 with h3 | h3
  · have := (small_h hh h3).2
    have e : p h ^ 3 * q h ^ 3 = (h ^ 2 - c h ^ 2) ^ 3 := by unfold p q; ring
    rw [expr_eq]; rw [mul_assoc, e]; linarith
  · exact (large_h h3).2

/-! ### The functions `Ξ` and `T` -/

lemma p_pos {h : ℝ} (hh : 0 < h) : 0 < p h := by
  unfold p; have := c_pos hh; linarith

lemma hasDerivAt_p {h : ℝ} (hh : 0 < h) : HasDerivAt p (q h * (1 + p h) / h) h := by
  refine ((hasDerivAt_id h).add (hasDerivAt_c hh)).congr_deriv ?_
  unfold p q; have := hh.ne'; field_simp; ring

lemma hasDerivAt_q {h : ℝ} (hh : 0 < h) : HasDerivAt q (p h * (1 - q h) / h) h := by
  refine ((hasDerivAt_id h).sub (hasDerivAt_c hh)).congr_deriv ?_
  unfold p q; have := hh.ne'; field_simp; ring

noncomputable def Xi (h : ℝ) : ℝ := 1 / q h - 1 / p h

noncomputable def Xi' (h : ℝ) : ℝ :=
  ((1 + p h) * q h ^ 3 - (1 - q h) * p h ^ 3) / (h * p h ^ 2 * q h ^ 2)

noncomputable def T (h : ℝ) : ℝ := 1 + p h - log (1 + p h)

noncomputable def T' (h : ℝ) : ℝ := p h * q h / h

lemma hasDerivAt_Xi {h : ℝ} (hh : 0 < h) : HasDerivAt Xi (Xi' h) h := by
  have hp := (p_pos hh).ne'
  have hq := (q_pos hh).ne'
  have := ((hasDerivAt_const h (1:ℝ)).div (hasDerivAt_q hh) hq).sub
    ((hasDerivAt_const h (1:ℝ)).div (hasDerivAt_p hh) hp)
  refine this.congr_deriv ?_
  unfold Xi'; have := hh.ne'; field_simp; ring

lemma hasDerivAt_T {h : ℝ} (hh : 0 < h) : HasDerivAt T (T' h) h := by
  have hp : 0 < 1 + p h := by have := p_pos hh; linarith
  have d := (hasDerivAt_p hh).const_add 1
  have := d.sub (d.log hp.ne')
  refine this.congr_deriv ?_
  unfold T'
  have h0 := hh.ne'
  have h1 := hp.ne'
  field_simp
  ring

lemma Xi'_nonneg {h : ℝ} (hh : 0 < h) : 0 ≤ Xi' h := by
  have hp := p_pos hh
  have hq := q_pos hh
  exact div_nonneg (by have := ineq_one hh; linarith) (by positivity)

lemma Xi'_le {h : ℝ} (hh : 0 < h) : Xi' h ≤ 8 / 135 * T' h := by
  have hp := p_pos hh
  have hq := q_pos hh
  unfold Xi' T'
  rw [div_le_iff₀ (by positivity)]
  have e : 8 / 135 * (p h * q h / h) * (h * p h ^ 2 * q h ^ 2) = 8 * p h ^ 3 * q h ^ 3 / 135 := by
    have := hh.ne'; field_simp
  rw [e, le_div_iff₀ (by norm_num)]
  have := ineq_two hh
  linarith

lemma T'_pos {h : ℝ} (hh : 0 < h) : 0 < T' h :=
  div_pos (mul_pos (p_pos hh) (q_pos hh)) hh

lemma one_lt_T {h : ℝ} (hh : 0 < h) : 1 < T h := by
  have hp := p_pos hh
  have := log_lt_sub_one_of_pos (show 0 < 1 + p h by linarith) (by linarith)
  unfold T; linarith

lemma tendsto_p_zero : Tendsto p (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun h : ℝ => 2 * h) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => 2 * h) (𝓝 0) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
    rw [mul_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (p_pos ht).le
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have := c_le ht
    unfold p; linarith

lemma tendsto_T_zero : Tendsto T (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun h => 1 + p h) (𝓝[>] 0) (𝓝 (1 + 0)) := tendsto_p_zero.const_add 1
  have := h1.sub (h1.log (by norm_num))
  rw [add_zero, log_one, sub_zero] at this
  exact this

lemma le_p {h : ℝ} (hh : 0 < h) : 2 * h - 1 ≤ p h := by
  have h1 := q_lt_one hh
  have : p h = 2 * h - q h := by unfold p q; ring
  linarith

lemma tendsto_p_top : Tendsto p atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_right atTop (-1) (tendsto_id.const_mul_atTop (two_pos (α := ℝ))))
  filter_upwards [eventually_gt_atTop 0] with t ht
  have := le_p ht
  simp only [id]; linarith

lemma tendsto_T_top : Tendsto T atTop atTop := by
  have h1 : Tendsto (fun h => (1 + p h) / 2) atTop atTop :=
    (tendsto_atTop_add_const_left atTop 1 tendsto_p_top).atTop_div_const two_pos
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hp : 0 < 1 + p t := by have := p_pos ht; linarith
  have h2 := log_le_sub_one_of_pos (show 0 < (1 + p t) / 2 by positivity)
  rw [log_div hp.ne' two_ne_zero] at h2
  have h3 := log_two_lt_d9
  unfold T; linarith

lemma tendsto_q_top : Tendsto q atTop (𝓝 1) := by
  have h0 : Tendsto (fun y : ℝ => y / (exp y - 1)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with y hy
      exact div_nonneg hy.le (by have := add_one_le_exp y; linarith)
    · filter_upwards [eventually_ge_atTop 1] with y hy
      have h2 : 2 ≤ exp y := by have := add_one_le_exp y; linarith
      rw [pow_one, exp_neg, div_le_iff₀ (by linarith)]
      have e : 2 * (y * (exp y)⁻¹) * (exp y - 1) = y * (2 - 2 / exp y) := by
        have := (exp_pos y).ne'; field_simp
      rw [e]
      have h3 : 2 / exp y ≤ 1 := by rw [div_le_one (exp_pos y)]; exact h2
      nlinarith
  have := (h0.comp (tendsto_id.const_mul_atTop (two_pos (α := ℝ)))).const_sub 1
  rw [sub_zero] at this
  exact this.congr (fun h => by rw [q_eq]; rfl)

lemma tendsto_Xi_top : Tendsto Xi atTop (𝓝 1) := by
  have h1 := (tendsto_q_top.inv₀ one_ne_zero).sub tendsto_p_top.inv_tendsto_atTop
  rw [inv_one, sub_zero] at h1
  exact h1.congr (fun h => by unfold Xi; simp)

lemma tendsto_Xi_zero : Tendsto Xi (𝓝[>] 0) (𝓝 (2 / 3)) := by
  have lim : ∀ r : ℝ → ℝ, ContinuousAt r 0 → r 0 = 1 / 3 → Tendsto r (𝓝[>] 0) (𝓝 (1 / 3)) :=
    fun r hr h0 => h0 ▸ tendsto_nhdsWithin_of_tendsto_nhds hr
  have l1 : Tendsto (fun h => c h / h ^ 2) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (lim (fun h => (315 + 14 * h ^ 2) / (945 + 105 * h ^ 2 + h ^ 4))
        (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num))
      (lim (fun h => (35 + h ^ 2) / (105 + 10 * h ^ 2))
        (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0:ℝ) < t := ht
      have e : (315 + 14 * t ^ 2) / (945 + 105 * t ^ 2 + t ^ 4) = cLo t / t ^ 2 := by
        unfold cLo; have := ht0.ne'; field_simp
      rw [e]; gcongr; exact cLo_le_c ht0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0:ℝ) < t := ht
      have e : (35 + t ^ 2) / (105 + 10 * t ^ 2) = cUp t / t ^ 2 := by
        unfold cUp; have := ht0.ne'; field_simp
      rw [e]; gcongr; exact c_le_cUp ht0
  have l2 : Tendsto (fun h => c h / h) (𝓝[>] 0) (𝓝 0) := by
    have i : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have := i.mul l1
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0:ℝ) < t := ht
    have := ht0.ne'; field_simp
  have := (l1.const_mul 2).div ((l2.pow 2).const_sub 1) (by norm_num)
  norm_num at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0:ℝ) < t := ht
  have hp := (p_pos ht0).ne'
  have hq := (q_pos ht0).ne'
  have h0 := ht0.ne'
  have e : 1 - (c t / t) ^ 2 = p t * q t / t ^ 2 := by unfold p q; field_simp; ring
  simp only [Pi.div_apply]
  rw [e]; unfold Xi
  have e2 : 1 / q t - 1 / p t = (p t - q t) / (p t * q t) := by field_simp
  have e3 : p t - q t = 2 * c t := by unfold p q; ring
  rw [e2, e3]; field_simp

end LyonGammaMedian
