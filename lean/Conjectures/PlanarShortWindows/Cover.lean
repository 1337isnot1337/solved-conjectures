import Conjectures.PlanarShortWindows.Counts

/-! # Covering a disk and covering the range

The theorem of Dembo, Peres, Rosen and Zeitouni on the time needed to cover a disk enters as the
hypothesis `DPRZ`. It bounds the probability that an independent walk covers the range. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

/-- **Theorem 1.4 of Dembo, Peres, Rosen and Zeitouni**, *Cover times for Brownian motion and random
walks in two dimensions*, Ann. of Math. 160 (2004): for every `v > 0` the probability that the walk
covers the disk of radius `w` about the origin by a time `k` with `log k ≤ v (log w)²` tends to
`exp (-4 / v)` as `w → ∞`. -/
def DPRZ : Prop := ∀ v : ℝ, 0 < v →
  Tendsto (fun w : ℕ => Pr {ω | ∃ k : ℕ, (∀ y, nm y ≤ w → ∃ j ≤ k, pos ω j = y) ∧
    Real.log k ≤ v * Real.log w ^ 2}) atTop (𝓝 (Real.exp (-4 / v)))

/-- The walk covers the disk of radius `w` about `z` by time `t`. -/
def Cov (w : ℕ) (z : Site) (t : ℕ) : Set Steps := {ω | ∀ y, nm (y - z) ≤ w → ∃ j ≤ t, pos ω j = y}

variable {ι : Type*} {l : Filter ι}

lemma cov_lim (hD : DPRZ) {w t : ι → ℕ} (hw : Tendsto w l atTop) {v : ℝ} (hv : 0 < v)
    (h : Tendsto (fun i => Real.log (t i) / Real.log (w i) ^ 2) l (𝓝 v)) :
    Tendsto (fun i => Pr (Cov (w i) 0 (t i))) l (𝓝 (Real.exp (-4 / v))) := by
  have hwr : Tendsto (fun i => Real.log (w i)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hw)
  have hcont : Tendsto (fun x : ℝ => Real.exp (-4 / x)) (𝓝 v) (𝓝 (Real.exp (-4 / v))) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.div tendsto_id hv.ne')
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x, a < Real.exp (-4 / x) ∧ 0 < x ∧ x < v := by
      have h1 : ∀ᶠ x in 𝓝[<] v, a < Real.exp (-4 / x) ∧ 0 < x ∧ x < v :=
        ((hcont.mono_left nhdsWithin_le_nhds).eventually_const_lt ha).and
          (((eventually_gt_nhds hv).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
      exact h1.exists
    filter_upwards [((hD x hx2).comp hw).eventually_const_lt hx1, h.eventually_const_lt hx3,
      hwr.eventually_gt_atTop 0] with i h1 h2 h3
    refine h1.trans_le (Pr_mono ?_)
    rintro ω ⟨k, hk, hkl⟩ y hy
    obtain ⟨j, hj, hjy⟩ := hk y (by simpa using hy)
    refine ⟨j, ?_, hjy⟩
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · omega
    · have h4 : Real.log k < Real.log (t i) := by
        rw [lt_div_iff₀ (by positivity)] at h2; linarith
      have h5 : (0 : ℝ) < k := by exact_mod_cast h0
      by_contra h6
      have h7 : ((t i : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : t i ≤ k)
      rcases Nat.eq_zero_or_pos (t i) with h8 | h8
      · have : 0 < Real.log (t i) := lt_trans (by positivity : 0 < x * Real.log (w i) ^ 2)
          ((lt_div_iff₀ (by positivity)).1 h2)
        rw [h8] at this; simp at this
      · linarith [Real.log_le_log (by exact_mod_cast h8) h7]
  · obtain ⟨x, hx1, hx3⟩ : ∃ x, Real.exp (-4 / x) < a ∧ v < x := by
      have h1 : ∀ᶠ x in 𝓝[>] v, Real.exp (-4 / x) < a ∧ v < x :=
        ((hcont.mono_left nhdsWithin_le_nhds).eventually_lt_const ha).and self_mem_nhdsWithin
      exact h1.exists
    filter_upwards [((hD x (hv.trans hx3)).comp hw).eventually_lt_const hx1, h.eventually_lt_const hx3,
      hwr.eventually_gt_atTop 0] with i h1 h2 h3
    refine (Pr_mono ?_).trans_lt h1
    intro ω hω
    refine ⟨t i, fun y hy => hω y (by simpa using hy), ?_⟩
    rw [div_lt_iff₀ (by positivity)] at h2; exact h2.le

/-- Hitting a finite set by a given time. -/
lemma hit_by {w m₁ m₂ : ℝ} (hw : 0 ≤ w) (A : Finset Site) (hm : m₁ < m₂)
    (h1 : ∀ x ∈ A, m₁ ≤ ∑ y ∈ A, pk (x - y))
    (h2 : ∀ x, w < nm x → nm x ≤ w + 1 → m₂ ≤ ∑ y ∈ A, pk (x - y)) {t : ℕ} (ht : 0 < t) :
    (m₂ - ∑ y ∈ A, pk y) / (m₂ - m₁) - (w + 1) ^ 2 / t ≤ Pr {ω | ∃ i ≤ t, pos ω i ∈ A} := by
  have h3 := stay_le (x := 0) hw (by rw [nm_zero]; linarith) ht
  have h4 := (hit_ge hw A hm h1 h2).trans (Pr_mono (B := {ω | ∃ i ≤ t, pos ω i ∈ A} ∪
      {ω | ∀ i ≤ t, nm (0 + pos ω i) ≤ w}) ?_)
  · linarith [Pr_union {ω | ∃ i ≤ t, pos ω i ∈ A} {ω | ∀ i ≤ t, nm (0 + pos ω i) ≤ w}]
  · rintro ω ⟨i, hi, h⟩
    by_cases hit : i ≤ t
    · exact Or.inl ⟨i, hit, hi⟩
    · exact Or.inr fun j hj => by rw [zero_add]; exact h j (by omega)

lemma pk_ge {x : Site} {s : ℝ} (hs : 1 ≤ s) (h : s ≤ nm x) : al s - C₀ ≤ pk x := by
  have hx : x ≠ 0 := by rintro rfl; rw [nm_zero] at h; linarith
  have h1 := (abs_le.1 (pk_asymp hx)).1
  have h2 := al_mono (by linarith) h
  have h3 : C₀ / nm x ≤ C₀ := div_le_self C₀_nonneg (hs.trans h)
  linarith

lemma pk_le {x : Site} {s : ℝ} (hs : 1 ≤ nm x) (h : nm x ≤ s) : pk x ≤ al s + C₀ := by
  have hx : x ≠ 0 := by rintro rfl; rw [nm_zero] at hs; linarith
  have h1 := (abs_le.1 (pk_asymp hx)).2
  have h2 := al_mono (by linarith) h
  have h3 : C₀ / nm x ≤ C₀ := div_le_self C₀_nonneg hs
  linarith

lemma nat_rpow_top {t : ι → ℕ} (ht : Tendsto t l atTop) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => (t i : ℝ) ^ a) l atTop :=
  (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop.comp ht)

lemma stay_small {t : ι → ℕ} (ht : Tendsto t l atTop) {a : ℝ} (ha : 0 < a) (ha2 : a < 1 / 2) :
    Tendsto (fun i => ((t i : ℝ) ^ a + 1) ^ 2 / (t i : ℝ)) l (𝓝 0) := by
  have h1 := ((nat_rpow_top ht (show 0 < 1 - 2 * a by linarith)).inv_tendsto_atTop).const_mul 4
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ h1
  filter_upwards [ht.eventually_ge_atTop 1] with i hi
  have h2 : (1 : ℝ) ≤ t i := by exact_mod_cast hi
  have h3 : (1 : ℝ) ≤ (t i : ℝ) ^ a := Real.one_le_rpow h2 ha.le
  have h0 : (0 : ℝ) < t i := by linarith
  calc ((t i : ℝ) ^ a + 1) ^ 2 / (t i : ℝ) ≤ (2 * (t i : ℝ) ^ a) ^ 2 / (t i : ℝ) := by gcongr; linarith
    _ = 4 * ((t i : ℝ) ^ (1 - 2 * a))⁻¹ := by
      rw [mul_pow, ← Real.rpow_natCast ((t i : ℝ) ^ a), ← Real.rpow_mul h0.le, ← Real.rpow_neg h0.le,
        show -(1 - 2 * a) = a * ((2 : ℕ) : ℝ) - 1 by push_cast; ring, Real.rpow_sub_one h0.ne']
      ring

/-- A single site at subpolynomial distance is hit with probability tending to one. -/
lemma hit_one_lim {t : ι → ℕ} (ht : Tendsto t l atTop) {s : ι → ℝ} (hs : Tendsto s l atTop)
    (h : Tendsto (fun i => Real.log (s i) / Real.log (t i)) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ z : Site, nm z ≤ s i → 1 - δ ≤ Pr {ω | ∃ j ≤ t i, pos ω j = z} := by
  have hκ := κ_pos
  have hT : Tendsto (fun i => Real.log (t i)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)
  have hTi := hT.inv_tendsto_atTop
  -- `a = al s + C₀`, `M = al (t^{1/4}/2) - C₀`
  have hM : Tendsto (fun i => (al ((t i : ℝ) ^ (1 / 4 : ℝ) / 2) - C₀) / Real.log (t i)) l (𝓝 (κ / 4)) := by
    have h1 := (hTi.const_mul (c₀ - κ * Real.log 2 - C₀)).const_add (κ / 4)
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0, hT.eventually_gt_atTop 0] with i hi hl
    have h0 : (0 : ℝ) < t i := by exact_mod_cast hi
    unfold al
    rw [Real.log_div (Real.rpow_pos_of_pos h0 _).ne' two_ne_zero, Real.log_rpow h0]
    simp only [Pi.inv_apply]; field_simp; ring
  have ha : Tendsto (fun i => (al (s i) + C₀) / Real.log (t i)) l (𝓝 0) := by
    have h1 := (h.const_mul κ).add (hTi.const_mul (c₀ + C₀))
    simp only [mul_zero, add_zero] at h1
    refine h1.congr fun i => ?_
    unfold al; simp only [Pi.inv_apply]; ring
  have hq : Tendsto (fun i => (al (s i) + C₀) / (al ((t i : ℝ) ^ (1 / 4 : ℝ) / 2) - C₀) +
      ((t i : ℝ) ^ (1 / 4 : ℝ) + 1) ^ 2 / (t i : ℝ)) l (𝓝 0) := by
    have h1 := (ha.div hM (by positivity)).add (stay_small ht (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num))
    rw [zero_div, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hT.eventually_gt_atTop 0] with i hl
    simp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ hl.ne']
  have hs2 : ∀ᶠ i in l, 2 * s i ≤ (t i : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := h.add (hTi.const_mul (Real.log 2))
    rw [mul_zero, add_zero] at h1
    filter_upwards [h1.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num), hT.eventually_gt_atTop 0,
      hs.eventually_gt_atTop 0, ht.eventually_gt_atTop 0] with i h2 h3 h4 h5
    have h0 : (0 : ℝ) < t i := by exact_mod_cast h5
    rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos h0 _), Real.log_rpow h0,
      Real.log_mul two_ne_zero h4.ne']
    simp only [Pi.inv_apply] at h2
    rw [← div_eq_mul_inv, ← add_div, div_lt_iff₀ h3] at h2; linarith
  filter_upwards [hq.eventually_lt_const hδ, hs2, hs.eventually_ge_atTop 1, hT.eventually_gt_atTop 0,
    hM.eventually_const_lt (show (0 : ℝ) < κ / 4 by positivity), ht.eventually_gt_atTop 0,
    ha.eventually_const_lt (show (-1 : ℝ) < 0 by norm_num)] with i h1 h2 h3 h4 h5 h6 _ z hz
  have hM0 : 0 < al ((t i : ℝ) ^ (1 / 4 : ℝ) / 2) - C₀ := by
    rcases (div_pos_iff.1 h5) with h | h
    · exact h.1
    · linarith [h.2]
  have h7 := hit_by (w := (t i : ℝ) ^ (1 / 4 : ℝ)) (m₁ := 0) (m₂ := al ((t i : ℝ) ^ (1 / 4 : ℝ) / 2) - C₀)
    (by positivity) {z} hM0 (fun x _ => by simpa using pk_nonneg _) (fun x hx _ => by
      rw [Finset.sum_singleton]
      refine pk_ge (by linarith) ?_
      linarith [nm_sub_ge x z]) h6
  simp only [Finset.sum_singleton, Finset.mem_singleton, sub_zero] at h7
  refine le_trans ?_ h7
  have h8 : pk z ≤ al (s i) + C₀ := by
    by_cases hz0 : z = 0
    · rw [hz0, pk_zero]
      have := pk_le (x := (1, 0)) (s := s i) (by simp [nm]) (by simpa [nm] using h3)
      exact (pk_nonneg _).trans this
    · exact pk_le (one_le_nm hz0) hz
  have h9 := div_le_div_of_nonneg_right h8 hM0.le
  rw [sub_div, div_self hM0.ne']; linarith

/-- Coverage of a disk about `z` is at most coverage of the centred disk with twice the time, once
the site `-z` is hit. -/
lemma cov_shift (w : ℕ) (z : Site) (t : ℕ) :
    Pr {ω | ∃ j ≤ t, pos ω j = -z} * Pr (Cov w z t) ≤ Pr (Cov w 0 (2 * t)) := by
  have hm : MeasurableSet (Cov w z t) := by
    have : Dep t (· ∈ Cov w z t) := by
      intro ω ω' h
      refine propext (forall₂_congr fun y _ => ?_)
      refine exists_congr fun j => and_congr_right fun hj => ?_
      rw [show pos ω j = pos ω' j from (dep_pos j).mono hj ω ω' h]
    exact this.measurableSet
  have h1 := restart_ge (D := fun k => {ω | k ≤ t ∧ FirstHit (-z) k ω}) (Q := fun _ _ => Cov w z t)
    (ε := Pr (Cov w z t))
    (fun k ω ω' h => propext (and_congr Iff.rfl (by rw [dep_firstHit (-z) k ω ω' h])))
    (fun _ _ _ _ => rfl) (fun _ _ => hm)
    (fun i j hij => (firstHit_disj (-z) hij).mono (fun _ h => h.2) fun _ h => h.2) (fun _ _ _ => le_rfl)
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (Pr_mono ?_) (Pr_nonneg _)) (h1.trans (Pr_mono ?_))
  · rintro ω ⟨j, hj, hjz⟩
    classical
    have hex : ∃ k, pos ω k = -z := ⟨j, hjz⟩
    exact mem_iUnion.2 ⟨Nat.find hex, (Nat.find_min' hex hjz).trans hj, Nat.find_spec hex,
      fun i hi => Nat.find_min hex hi⟩
  · rintro ω ⟨k, ⟨hk, hk1, _⟩, hc⟩ y hy
    obtain ⟨j, hj, hjy⟩ := hc (y + z) (by rw [add_sub_cancel_right]; simpa using hy)
    exact ⟨k + j, by omega, by rw [pos_shift, hk1, hjy]; simp⟩

end PlanarShortWindows
