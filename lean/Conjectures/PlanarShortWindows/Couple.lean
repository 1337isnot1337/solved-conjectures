import Conjectures.PlanarShortWindows.Joint
import Conjectures.PlanarShortWindows.Limit

/-! # A deterministic time and the exit from a large disk

With `G = √n` the walk does not return to a small disk between time `n` and its exit from the disk of
radius `G`, so the visited part of the small disk is the same at both times. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

variable {ι : Type*} {l : Filter ι}

lemma PP_snd_le (A : Set Steps) : PP {p | p.2 ∈ A} ≤ Pr A := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have := Measure.le_map_apply (μ := W2) mp_snd.measurable.aemeasurable A
  rwa [mp_snd.map_eq] at this

lemma PP_fst_le (A : Set Steps) : PP {p | p.1 ∈ A} ≤ Pr A := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have := Measure.le_map_apply (μ := W2) mp_fst.measurable.aemeasurable A
  rwa [mp_fst.map_eq] at this

lemma PP_ae_snd {A : Set Steps} (h : ∀ᵐ ω ∂W, ω ∈ A) : ∀ᵐ p ∂W2, p.2 ∈ A :=
  mp_snd.quasiMeasurePreserving.ae h

lemma tau_le {G : ℝ} {ω : Steps} {i : ℕ} (h : G < nm (pos ω i)) : tau G ω ≤ i := Nat.sInf_le h

lemma tau_mono {G G' : ℝ} (h : G ≤ G') {ω : Steps} (h' : ∃ i, G' < nm (pos ω i)) :
    tau G ω ≤ tau G' ω := tau_le (h.trans_lt (tau_spec h').1)

/-- Leaving the disk of radius `G` after time `n`. -/
lemma late_le {G : ℝ} (hG : 0 ≤ G) {n : ℕ} (hn : 0 < n) :
    Pr {ω | ¬ tau G ω ≤ n} ≤ (G + 1) ^ 2 / n := by
  have h := stay_le (x := 0) hG (by rw [nm_zero]; linarith) hn
  simp only [zero_add] at h
  refine (Pr_mono fun ω hω => ?_).trans h
  intro i hi
  by_contra h1
  exact hω ((tau_le (not_le.1 h1)).trans hi)

/-- Leaving the disk of radius `G` before time `n`. -/
lemma early_le {G : ℝ} (hG : 0 < G) (n : ℕ) : Pr {ω | ¬ n ≤ tau G ω} ≤ n / G ^ 2 := by
  refine (Pr_mono_ae ?_).trans (max_ineq n hG)
  filter_upwards [leave_as hG.le] with ω hω h
  exact ⟨tau G ω, (not_le.1 h).le, (tau_spec hω).1.le⟩

/-- No visit to the disk of radius `r` between the two exits. -/
def NoRet (r G₁ G₂ : ℝ) (ω : Steps) : Prop := ∀ i, tau G₁ ω ≤ i → i ≤ tau G₂ ω → r < nm (pos ω i)

lemma noRet_le {r G₁ G₂ : ℝ} (hr : 2 ≤ r) (h1 : r + 1 ≤ G₁) (h2 : G₁ ≤ G₂) (hd : 0 < al G₂ - al r) :
    Pr {ω | ¬ NoRet r G₁ G₂ ω} ≤ (al G₂ - al G₁ + 2 * eps r) / (al G₂ - al r) := by
  set ρ := (al G₂ - al G₁ + 2 * eps r) / (al G₂ - al r) with hρ
  have hG0 : 0 ≤ G₁ := by linarith
  have hr0 : 0 < r := by linarith
  let D : ℕ → Set Steps := fun k => {ω | G₁ < nm (pos ω k) ∧ ∀ j < k, nm (pos ω j) ≤ G₁}
  have hD : ∀ k, Dep k (· ∈ D k) := by
    intro k ω ω' h
    have e : ∀ l ≤ k, pos ω l = pos ω' l := fun l hl => (dep_pos l).mono hl ω ω' h
    exact propext (and_congr (by rw [e k le_rfl]) (forall₂_congr fun l hl => by rw [e l hl.le]))
  have hx : ∀ k, ∀ ω ∈ D k, nm (pos ω k) ≤ G₁ + 1 := by
    intro k ω hω
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, pos_zero, nm_zero]; linarith
    · have h3 := hω.2 (k - 1) (by omega)
      have h4 := nm_step_le (pos ω (k - 1)) (ω (k - 1))
      rw [← pos_succ, Nat.sub_add_cancel h0] at h4; linarith
  have hρ0 : 0 ≤ ρ := div_nonneg (by
    have := al_mono (by linarith : 0 < G₁) h2; have := eps_nonneg hr0.le; linarith) hd.le
  have h3 := restart_le (ε := ρ) (D := D)
    (Q := fun k ω => Ev wk (fun x => nm x ≤ r ∨ G₂ < nm x) (fun x => nm x ≤ r) (pos ω k)) hD
    (fun k => (dep_pos k).comp _) (fun _ _ => meas_Ev _ _)
    (fun i j hij => Set.disjoint_left.2 fun ω hi hj => by
      rcases lt_or_gt_of_ne hij with h | h
      · linarith [hj.2 i h, hi.1]
      · linarith [hi.2 j h, hj.1]) (fun k ω hω => by
      have h4 := hx k ω hω
      refine (return_le hr (by linarith) hd (by linarith [hω.1]) (by linarith)).trans ?_
      refine div_le_div_of_nonneg_right ?_ hd.le
      have h5 := (abs_le.1 (pk_shell (r := G₁) (by linarith) (abs_le.2 ⟨by linarith [hω.1], by linarith⟩))).1
      have := eps_anti hr0 (by linarith : r ≤ G₁)
      linarith)
  refine (Pr_mono_ae ?_).trans (h3.trans (mul_le_of_le_one_right hρ0 (Pr_le_one _)))
  filter_upwards [leave_as hG0, leave_as (hG0.trans h2)] with ω ha1 ha2 hω
  simp only [NoRet] at hω; push Not at hω
  obtain ⟨i, hi1, hi2, hi3⟩ := hω
  have hs := tau_spec ha1
  refine ⟨tau G₁ ω, hs, ?_⟩
  classical
  have hex : ∃ j, nm (pos ω (tau G₁ ω) + pos (shift (tau G₁ ω) ω) j) ≤ r :=
    ⟨i - tau G₁ ω, by rw [← pos_shift, Nat.add_sub_cancel' hi1]; exact hi3⟩
  have hf := Nat.find_spec hex
  have hle : Nat.find hex ≤ i - tau G₁ ω := Nat.find_min' hex (by
    rw [← pos_shift, Nat.add_sub_cancel' hi1]; exact hi3)
  refine ⟨Nat.find hex, ⟨Or.inl ?_, ?_⟩, fun j hj => ?_⟩
  · rw [run_wk]; exact hf
  · rw [run_wk]; exact hf
  · rw [run_wk]; push Not
    refine ⟨not_le.1 (Nat.find_min hex hj), ?_⟩
    rw [← pos_shift]; exact (tau_spec ha2).2 _ (by omega)

lemma NoRet.same {r G₁ G₂ : ℝ} {ω : Steps} (h : NoRet r G₁ G₂ ω) (hr : 0 ≤ r) {s t : ℕ} (h1 : tau G₁ ω ≤ s)
    (hst : s ≤ t) (h2 : t ≤ tau G₂ ω) :
    ell t ω = ell s ω ∧ ∀ V, (∀ y ∈ V, nm y ≤ r) → unv V t ω = unv V s ω := by
  constructor
  · unfold ell
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun hj => ⟨?_, hj.2⟩, fun hj => ⟨by omega, hj.2⟩⟩
    by_contra h3
    have := h j (by omega) (by omega)
    rw [hj.2, nm_zero] at this; linarith
  · intro V hV
    refine Finset.filter_congr fun y hy => ?_
    refine ⟨fun h3 j hj => h3 j (by omega), fun h3 j hj h4 => ?_⟩
    by_cases h5 : j ≤ s
    · exact h3 j h5 h4
    · have := h j (by omega) (by omega)
      rw [h4] at this; linarith [hV y hy]

/-- At time `n` and at the exit from the disk of radius `G` the walk has visited the same part of the
disk of radius `r`, and the origin equally often. -/
def Same (r G : ℝ) (n : ℕ) (ω : Steps) : Prop :=
  ell n ω = ell (tau G ω) ω ∧ ∀ V : Finset Site, (∀ y ∈ V, nm y ≤ r) → unv V n ω = unvG G V ω

/-- The setting of the limit theorems: `n → ∞`, `r → ∞` and `log r = o(log n)`. -/
structure Far (l : Filter ι) (n : ι → ℕ) (r : ι → ℝ) : Prop where
  n_top : Tendsto n l atTop
  r_top : Tendsto r l atTop
  small : Tendsto (fun i => Real.log (r i) / Real.log (n i)) l (𝓝 0)

namespace Far
variable {n : ι → ℕ} {r : ι → ℝ}

lemma nr (h : Far l n r) : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h.n_top

lemma H_top (h : Far l n r) : Tendsto (fun i => Real.log (n i)) l atTop :=
  Real.tendsto_log_atTop.comp h.nr

/-- The disk of radius `n^{h/2}`. -/
lemma wide (h : Far l n r) {a : ℝ} (ha : 0 < a) : Wide l r fun i => (n i : ℝ) ^ (a / 2) where
  pos := by
    filter_upwards [h.nr.eventually_gt_atTop 0] with i hi using Real.rpow_pos_of_pos hi _
  r_top := h.r_top
  log_top := by
    refine (h.H_top.const_mul_atTop (half_pos ha)).congr' ?_
    filter_upwards [h.nr.eventually_gt_atTop 0] with i hi
    rw [Real.log_rpow hi]
  small := by
    have := h.small.mul_const (2 / a)
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [h.nr.eventually_gt_atTop 0] with i hi
    rw [Real.log_rpow hi]; field_simp

lemma same_lim (h : Far l n r) :
    Tendsto (fun i => Pr {ω | ¬ Same (r i) ((n i : ℝ) ^ ((1 : ℝ) / 2)) (n i) ω}) l (𝓝 0) := by
  have hH := h.H_top
  have hHi := hH.inv_tendsto_atTop
  have hw := h.wide one_pos
  have hll : Tendsto (fun i => Real.log (Real.log (n i)) / Real.log (n i)) l (𝓝 0) := loglogR.comp h.nr
  -- the bound
  let B : ι → ℝ := fun i => (2 * (Real.log (n i))⁻¹) ^ 2 + (Real.log (n i))⁻¹ ^ 2 +
    (2 * κ * (Real.log (Real.log (n i)) / Real.log (n i)) + 2 * eps (r i) * (Real.log (n i))⁻¹) * (8 / κ)
  have hB : Tendsto B l (𝓝 0) := by
    have := (((hHi.const_mul 2).pow 2).add (hHi.pow 2)).add
      (((hll.const_mul (2 * κ)).add (((eps_tendsto h.r_top).const_mul 2).mul hHi)).mul_const (8 / κ))
    simpa [B] using this
  refine squeeze_zero' (Eventually.of_forall fun _ => Pr_nonneg _) ?_ hB
  have hsm : Tendsto (fun i => Real.log (r i) / Real.log (n i) + Real.log (Real.log (n i)) / Real.log (n i) +
      (Real.log 2 + 1) * (Real.log (n i))⁻¹) l (𝓝 0) := by
    have := (h.small.add hll).add (hHi.const_mul (Real.log 2 + 1)); simpa using this
  filter_upwards [hH.eventually_ge_atTop 1, h.nr.eventually_ge_atTop 2, h.r_top.eventually_ge_atTop 2,
    hsm.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with i h1 h2 h3 h4
  set N : ℝ := (n i : ℝ) with hN
  set H := Real.log N with hHd
  have hN0 : 0 < N := by linarith
  have hH0 : 0 < H := by linarith
  have hs : 0 < √N := Real.sqrt_pos.2 hN0
  have hsq : √N ^ 2 = N := Real.sq_sqrt hN0.le
  set G₁ := √N / H with hG₁
  set G₂ := √N * H with hG₂
  have hG₁0 : 0 < G₁ := by positivity
  have hG₂0 : 0 < G₂ := by positivity
  have hl1 : Real.log G₁ = H / 2 - Real.log H := by
    rw [hG₁, Real.log_div hs.ne' hH0.ne', Real.log_sqrt hN0.le]
  have hl2 : Real.log G₂ = H / 2 + Real.log H := by
    rw [hG₂, Real.log_mul hs.ne' hH0.ne', Real.log_sqrt hN0.le]
  have hlH : 0 ≤ Real.log H := Real.log_nonneg h1
  have h5 : Real.log (r i) + Real.log H + (Real.log 2 + 1) < H / 4 := by
    rw [← div_eq_mul_inv, ← add_div, ← add_div, div_lt_iff₀ hH0] at h4; linarith
  have h2rG : 2 * r i ≤ G₁ := by
    rw [← Real.log_le_log_iff (by positivity) hG₁0, Real.log_mul (by norm_num) (by linarith), hl1]
    linarith
  have hG12 : G₁ ≤ √N := div_le_self hs.le h1
  have hG2 : √N ≤ G₂ := le_mul_of_one_le_right hs.le h1
  have hlr : 0 ≤ Real.log (r i) := Real.log_nonneg (by linarith)
  have hD : κ / 4 * H ≤ al G₂ - al (r i) := by
    unfold al; rw [hl2]
    have h6 : H / 4 ≤ H / 2 + Real.log H - Real.log (r i) := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith
    have := mul_le_mul_of_nonneg_left h6 κ_pos.le
    linarith
  have hκ := κ_pos
  have hD0 : 0 < al G₂ - al (r i) := lt_of_lt_of_le (by positivity) hD
  have he := eps_nonneg (r := r i) (by linarith)
  have p1 : Pr {ω | ¬ tau G₁ ω ≤ n i} ≤ (2 * H⁻¹) ^ 2 := by
    refine (late_le hG₁0.le (Nat.cast_pos.1 hN0)).trans ?_
    have : (G₁ + 1) ^ 2 ≤ (2 * G₁) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc (G₁ + 1) ^ 2 / (n i : ℝ) ≤ (2 * G₁) ^ 2 / N := div_le_div_of_nonneg_right this hN0.le
      _ = _ := by rw [hG₁, mul_pow, div_pow, hsq]; field_simp
  have p2 : Pr {ω | ¬ n i ≤ tau G₂ ω} ≤ H⁻¹ ^ 2 := by
    refine (early_le hG₂0 (n i)).trans (le_of_eq ?_)
    rw [hG₂, mul_pow, hsq, ← hN]; field_simp
  have p3 : Pr {ω | ¬ NoRet (r i) G₁ G₂ ω} ≤
      (2 * κ * (Real.log H / H) + 2 * eps (r i) * H⁻¹) * (8 / κ) := by
    refine (noRet_le h3 (by linarith) (hG12.trans hG2) hD0).trans ?_
    have h6 : al G₂ - al G₁ + 2 * eps (r i) = 2 * κ * Real.log H + 2 * eps (r i) := by
      unfold al; rw [hl1, hl2]; ring
    rw [h6]
    calc _ ≤ (2 * κ * Real.log H + 2 * eps (r i)) / (κ / 4 * H) := by gcongr
      _ = (2 * κ * (Real.log H / H) + 2 * eps (r i) * H⁻¹) * (4 / κ) := by field_simp
      _ ≤ _ := by gcongr; norm_num
  refine (Pr_mono_ae ?_).trans ((Pr_union _ _).trans (add_le_add ((Pr_union _ _).trans (add_le_add p1 p2)) p3))
  filter_upwards [leave_as hG₂0.le, leave_as hs.le] with ω ha1 ha2 hω
  by_contra hc
  simp only [mem_union, not_or, mem_ofPred_eq, not_not] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  refine hω ?_
  rw [← Real.sqrt_eq_rpow]
  have t1 := tau_mono hG12 ha2
  have t2 := tau_mono hG2 ha1
  have hr0 : 0 ≤ r i := by linarith
  have s1 := c3.same hr0 le_rfl c1 c2
  have s2 := c3.same hr0 le_rfl t1 t2
  exact ⟨s1.1.trans s2.1.symm, fun V hV => (s1.2 V hV).trans (s2.2 V hV).symm⟩

end Far
end PlanarShortWindows
