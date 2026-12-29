import Conjectures.BugeaudCantorSelfNormal.Branches
import Conjectures.BugeaudCantorSelfNormal.SelfSimilar

/-!
# Stopping at the orbit scale

Read letters of the coding until the parameter interval of the prefix is shorter than a constant
times the reciprocal of the `n`-th power of the largest base on the interval.
-/

open MeasureTheory Filter Topology Set PisotRajchmanNormality
open scoped ENNReal

namespace BugeaudCantorSelfNormal

variable {m : ℕ}

/-- The left endpoint of the interval of the prefix of length `j`. -/
noncomputable def lft (r : ℝ) (u : Fin m → ℝ) (j : ℕ) (ω : Code m) : ℝ := psum r u (pre j ω)

/-- The interval of the prefix of length `j`. -/
noncomputable def ivl (r : ℝ) (u : Fin m → ℝ) (j : ℕ) (ω : Code m) : Set ℝ :=
  Icc (lft r u j ω) (lft r u j ω + r ^ j)

/-- The stopping time of order `n`. -/
noncomputable def stop (r : ℝ) (u : Fin m → ℝ) (β : ℝ → ℝ) (c : ℝ) (n : ℕ) (ω : Code m) : ℕ :=
  sInf {j | r ^ j * β (lft r u j ω + r ^ j) ^ n ≤ c}

/-- The parameter interval of order `n`. -/
noncomputable def sIvl (r : ℝ) (u : Fin m → ℝ) (β : ℝ → ℝ) (c : ℝ) (n : ℕ) (ω : Code m) : Set ℝ :=
  ivl r u (stop r u β c n ω) ω

lemma lft_succ (r : ℝ) (u : Fin m → ℝ) (j : ℕ) (ω : Code m) :
    lft r u (j + 1) ω = lft r u j ω + r ^ j * u (ω j) := by
  simp [lft, psum, pre, Fin.sum_univ_castSucc]

lemma lft_congr (r : ℝ) (u : Fin m → ℝ) {j : ℕ} {ω ω' : Code m} (h : ∀ i < j, ω i = ω' i) :
    lft r u j ω' = lft r u j ω := by
  have : pre j ω' = pre j ω := funext fun i => (h i i.2).symm
  rw [lft, lft, this]

section

variable {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {u : Fin m → ℝ} (hu : ∀ i, 0 ≤ u i ∧ r + u i ≤ 1)
include hr0 hu

lemma ivl_succ_subset (j : ℕ) (ω : Code m) : ivl r u (j + 1) ω ⊆ ivl r u j ω := by
  have h1 : 0 < r ^ j := by positivity
  have h2 := hu (ω j)
  have h3 := mul_nonneg h1.le h2.1
  have h4 := mul_le_mul_of_nonneg_left h2.2 h1.le
  rintro x ⟨hx1, hx2⟩
  rw [lft_succ] at hx1 hx2
  rw [pow_succ] at hx2
  exact ⟨by linarith, by linarith⟩

lemma ivl_antitone (ω : Code m) : Antitone fun j => ivl r u j ω :=
  antitone_nat_of_succ_le fun j => ivl_succ_subset hr0 hu j ω

lemma ivl_subset (j : ℕ) (ω : Code m) : ivl r u j ω ⊆ Icc 0 1 := by
  refine (ivl_antitone hr0 hu ω (Nat.zero_le j)).trans ?_
  simp [ivl, lft, psum]

include hr1

lemma code_mem_ivl (j : ℕ) (ω : Code m) : code r u ω ∈ ivl r u j ω := by
  have h := code_mem hr0 hr1 u hu (shift j ω)
  have h1 : 0 < r ^ j := by positivity
  rw [code_split hr0 hr1 u ω j]
  exact ⟨le_add_of_nonneg_right (mul_nonneg h1.le h.1),
    by rw [lft]; linarith [mul_le_mul_of_nonneg_left h.2 h1.le]⟩

variable {β ξ β' ξ' : ℝ → ℝ} {A B D κ : ℝ} (F : Family β ξ β' ξ' A B D κ) {c : ℝ} (hc0 : 0 < c)
  (hc1 : c < 1)

omit hr0 hr1 hu in
lemma left_mem_ivl (hr0 : 0 < r) (j : ℕ) (ω : Code m) : lft r u j ω ∈ ivl r u j ω :=
  ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩

omit hr0 hr1 hu in
lemma right_mem_ivl (hr0 : 0 < r) (j : ℕ) (ω : Code m) : lft r u j ω + r ^ j ∈ ivl r u j ω :=
  ⟨le_add_of_nonneg_right (by positivity), le_rfl⟩

include F hc0

lemma stop_spec (n : ℕ) (ω : Code m) :
    r ^ stop r u β c n ω * β (lft r u (stop r u β c n ω) ω + r ^ stop r u β c n ω) ^ n ≤ c := by
  have hne : {j | r ^ j * β (lft r u j ω + r ^ j) ^ n ≤ c}.Nonempty := by
    have h1 : Tendsto (fun j : ℕ => r ^ j * B ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const (B ^ n)
    obtain ⟨j, hj⟩ := (h1.eventually (gt_mem_nhds hc0)).exists
    refine ⟨j, le_trans ?_ hj.le⟩
    have h2 := F.base _ (ivl_subset hr0 hu j ω (right_mem_ivl hr0 j ω))
    have h3 : 0 ≤ β (lft r u j ω + r ^ j) := by linarith [F.one_lt, h2.1]
    gcongr
    exact h2.2
  exact Nat.sInf_mem hne

omit hc0 hr0 hr1 hu F in
lemma not_stop {n j : ℕ} {ω : Code m} (h : j < stop r u β c n ω) :
    c < r ^ j * β (lft r u j ω + r ^ j) ^ n :=
  not_le.1 (Nat.notMem_of_lt_sInf h)

lemma stopping_stop (n : ℕ) : Stopping (stop r u β c n) := by
  intro ω ω' h
  have hl : ∀ j ≤ stop r u β c n ω, lft r u j ω' = lft r u j ω := fun j hj =>
    lft_congr r u fun i hi => h i (hi.trans_le hj)
  refine le_antisymm (Nat.sInf_le ?_) ?_
  · have := stop_spec hr0 hr1 hu F hc0 n ω
    simp only [mem_ofPred_eq, hl _ le_rfl]; exact this
  · by_contra hc
    have hlt := not_le.1 hc
    have h1 := stop_spec hr0 hr1 hu F hc0 n ω'
    rw [hl _ hlt.le] at h1
    exact absurd h1 (not_le.2 (not_stop hlt))

lemma stop_mono (n h : ℕ) (ω : Code m) : stop r u β c n ω ≤ stop r u β c (n + h) ω := by
  refine Nat.sInf_le (le_trans ?_ (stop_spec hr0 hr1 hu F hc0 (n + h) ω))
  have h1 := F.one_lt_base (ivl_subset hr0 hu _ ω (right_mem_ivl hr0 (stop r u β c (n + h) ω) ω))
  gcongr
  · exact h1.le
  · omega

lemma sIvl_mono (n h : ℕ) (ω : Code m) : sIvl r u β c (n + h) ω ⊆ sIvl r u β c n ω :=
  ivl_antitone hr0 hu ω (stop_mono hr0 hr1 hu F hc0 n h ω)

lemma determined_sIvl (n : ℕ) : Determined (stop r u β c n) (sIvl r u β c n) := by
  intro ω ω' h
  rw [sIvl, sIvl, stopping_stop hr0 hr1 hu F hc0 n ω ω' h, ivl, ivl, lft_congr r u h]

/-- The upper bound for the length of the interval. -/
lemma length_le (n : ℕ) (ω : Code m) {s : ℝ} (hs : s ∈ sIvl r u β c n ω) :
    r ^ stop r u β c n ω * β s ^ n ≤ c := by
  refine le_trans ?_ (stop_spec hr0 hr1 hu F hc0 n ω)
  have h1 := ivl_subset hr0 hu _ ω hs
  have h2 := F.one_lt_base h1
  have h3 := F.mono_base h1 (ivl_subset hr0 hu _ ω (right_mem_ivl hr0 (stop r u β c n ω) ω)) hs.2
  gcongr

omit hr0 hr1 hu hc0 in
/-- Powers of the base at nearby parameters. -/
lemma pow_base_le {y s l : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (h : |y - s| ≤ l)
    (n : ℕ) : β y ^ n ≤ β s ^ n * Real.exp (n * (D * l)) := by
  have h1 := F.one_lt_base hs
  have h2 := F.one_lt_base hy
  have hl : 0 ≤ l := (abs_nonneg _).trans h
  have h3 : β y ≤ β s * Real.exp (D * l) := by
    have h4 := (le_abs_self _).trans (F.base_lip y hy s hs)
    have h5 : D * |y - s| ≤ D * l := mul_le_mul_of_nonneg_left h F.D_nonneg
    have h6 := Real.add_one_le_exp (D * l)
    have h7 : 0 ≤ D * l := mul_nonneg F.D_nonneg hl
    nlinarith
  calc _ ≤ (β s * Real.exp (D * l)) ^ n := by gcongr
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]

omit hr0 hr1 hu hc0 F in
/-- The total variation of the logarithm of the `n`-th power tends to zero. -/
lemma tendsto_variation (r : ℝ) {A D : ℝ} (hA : 1 < A) :
    Tendsto (fun n : ℕ => n * (D * ((A⁻¹) ^ n / r))) atTop (𝓝 0) := by
  have h1 := tendsto_self_mul_const_pow_of_lt_one (r := A⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ hA)
  have h2 := h1.mul_const (D / r)
  rw [zero_mul] at h2
  exact h2.congr fun n => by ring

include hc1

lemma length_le' (n : ℕ) (ω : Code m) : r ^ stop r u β c n ω ≤ (A⁻¹) ^ n := by
  have h1 := length_le hr0 hr1 hu F hc0 n ω (left_mem_ivl hr0 _ ω)
  have h2 := (F.base _ (ivl_subset hr0 hu _ ω (left_mem_ivl hr0 (stop r u β c n ω) ω))).1
  have hA : 0 < A := by linarith [F.one_lt]
  have h3 : r ^ stop r u β c n ω * A ^ n ≤ 1 := by
    refine le_trans ?_ (h1.trans hc1.le); gcongr
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  exact h3

lemma stop_pos (n : ℕ) (ω : Code m) : 0 < stop r u β c n ω := by
  by_contra h
  have h0 : stop r u β c n ω = 0 := by omega
  have h1 := stop_spec hr0 hr1 hu F hc0 n ω
  rw [h0, pow_zero, one_mul] at h1
  have h2 := F.one_lt_base (ivl_subset hr0 hu _ ω (right_mem_ivl hr0 0 ω))
  rw [pow_zero] at h2
  linarith [one_le_pow₀ (n := n) h2.le]

/-- **The lower bound for the length of the interval.** -/
lemma length_ge : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ω, ∀ s ∈ sIvl r u β c n ω,
    c * r / 2 ≤ r ^ stop r u β c n ω * β s ^ n := by
  have h1 := (Real.continuous_exp.tendsto 0).comp (tendsto_variation (D := D) r F.one_lt)
  rw [Real.exp_zero] at h1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (one_lt_two)))
  refine ⟨n₀, fun n hn ω s hs => ?_⟩
  have h2 := hn₀ n hn
  simp only [Function.comp] at h2
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (stop_pos hr0 hr1 hu F hc0 hc1 n ω).ne'
  have h3 := not_stop (show j < stop r u β c n ω by omega)
  have hsj : s ∈ ivl r u j ω := ivl_antitone hr0 hu ω (show j ≤ stop r u β c n ω by omega) hs
  have h4 : |lft r u j ω + r ^ j - s| ≤ r ^ j := by
    rw [abs_of_nonneg (by linarith [hsj.2])]; linarith [hsj.1]
  have h5 := pow_base_le F (ivl_subset hr0 hu j ω (right_mem_ivl hr0 j ω))
    (ivl_subset hr0 hu j ω hsj) h4 n
  have h6 : r ^ j ≤ (A⁻¹) ^ n / r := by
    have := length_le' hr0 hr1 hu F hc0 hc1 n ω
    rw [hj, Nat.succ_eq_add_one, pow_succ] at this
    rwa [le_div_iff₀ hr0]
  have h7 : Real.exp (n * (D * r ^ j)) ≤ 2 := by
    refine le_trans (Real.exp_le_exp.2 ?_) h2.le
    have := F.D_nonneg
    gcongr
  have h8 : 0 < β s ^ n := pow_pos (by linarith [F.one_lt_base (ivl_subset hr0 hu j ω hsj)]) n
  have h9 : c ≤ r ^ j * (β s ^ n * 2) := by
    refine h3.le.trans ?_
    gcongr
    exact h5.trans (by gcongr)
  rw [hj, Nat.succ_eq_add_one, pow_succ]
  nlinarith

/-- The powers of the base are nearly constant on the interval. -/
lemma pow_ratio {δ : ℝ} (hδ : 0 < δ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ω, ∀ y ∈ sIvl r u β c n ω,
    ∀ s ∈ sIvl r u β c n ω, |β y ^ n - β s ^ n| ≤ δ * β s ^ n := by
  have h1 := (Real.continuous_exp.tendsto 0).comp (tendsto_variation (D := D) r F.one_lt)
  rw [Real.exp_zero] at h1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (by linarith : 1 < 1 + δ)))
  refine ⟨n₀, fun n hn ω y hy s hs => ?_⟩
  have h2 := hn₀ n hn
  simp only [Function.comp] at h2
  set l := r ^ stop r u β c n ω with hl
  have h3 : |y - s| ≤ l := abs_le.2 ⟨by linarith [hy.1, hs.2], by linarith [hy.2, hs.1]⟩
  have hy' := ivl_subset hr0 hu _ ω hy
  have hs' := ivl_subset hr0 hu _ ω hs
  have hE : Real.exp (n * (D * l)) ≤ 1 + δ := by
    refine le_trans (Real.exp_le_exp.2 ?_) h2.le
    have h4 := F.D_nonneg
    have h5 : l ≤ (A⁻¹) ^ n / r := by
      rw [le_div_iff₀ hr0]
      exact (mul_le_of_le_one_right (by positivity) hr1.le).trans
        (length_le' hr0 hr1 hu F hc0 hc1 n ω)
    gcongr
  have h6 := pow_base_le F hy' hs' h3 n
  have h7 := pow_base_le F hs' hy' ((abs_sub_comm s y).trans_le h3) n
  have h8 : 0 < β s ^ n := pow_pos (by linarith [F.one_lt_base hs']) n
  have h9 : 0 < β y ^ n := pow_pos (by linarith [F.one_lt_base hy']) n
  have h10 := mul_le_mul_of_nonneg_left hE h8.le
  have h11 := mul_le_mul_of_nonneg_left hE h9.le
  rw [abs_le]
  constructor
  · by_contra hc
    have h12 : β y ^ n < β s ^ n := by nlinarith
    nlinarith
  · linarith

/-- The conditional probability that a later interval contains a given point. -/
lemma hit_prob {p : Fin m → ℝ} {C α : ℝ}
    (hF : ∀ c h : ℝ, 0 ≤ h → ssLaw p r u (Icc c (c + h)) ≤ ENNReal.ofReal (C * h ^ α)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (h : ℕ) (ω : Code m) (e : ℝ),
      codeLaw p {ω' | e ∈ sIvl r u β c (n + h) (splice ω (stop r u β c n ω) ω')}
        ≤ ENNReal.ofReal (C * (4 / r * (A⁻¹) ^ h) ^ α) := by
  obtain ⟨n₀, hn₀⟩ := length_ge hr0 hr1 hu F hc0 hc1
  refine ⟨n₀, fun n hn h ω e => ?_⟩
  set τ := stop r u β c n ω with hτ
  set l := r ^ τ with hl
  have hl0 : 0 < l := by positivity
  have hA : 0 < A := by linarith [F.one_lt]
  set w := 2 / r * (A⁻¹) ^ h with hw
  have hw0 : 0 < w := by positivity
  have h1 := hF ((e - lft r u τ ω) / l - w) (2 * w) (by positivity)
  rw [ssLaw_apply _ _ _ measurableSet_Icc] at h1
  refine le_trans (measure_mono fun ω' hω' => ?_) (h1.trans (le_of_eq ?_))
  · set z := splice ω τ ω' with hz
    have hstop : stop r u β c n z = τ := (stopping_stop hr0 hr1 hu F hc0 n).splice ω ω'
    have hsz : sIvl r u β c n z = sIvl r u β c n ω :=
      (determined_sIvl hr0 hr1 hu F hc0 n).splice ω ω'
    have h2 : code r u z ∈ sIvl r u β c (n + h) z := code_mem_ivl hr0 hr1 hu _ z
    have h3 := sIvl_mono hr0 hr1 hu F hc0 n h z h2
    have h4 := length_le hr0 hr1 hu F hc0 (n + h) z h2
    have h5 := hn₀ n hn z _ h3
    rw [hstop] at h5
    set l' := r ^ stop r u β c (n + h) z with hl'
    have hb := (F.base _ (ivl_subset hr0 hu _ z h3)).1
    set b := β (code r u z) with hbdef
    have hb0 : 0 < b := by linarith
    have h6 : l' ≤ w * l := by
      have h7 : l' * b ^ n * b ^ h ≤ 2 / r * (l * b ^ n) := by
        have : c ≤ 2 / r * (l * b ^ n) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hr0]; linarith
        refine le_trans (le_of_eq ?_) (h4.trans this)
        rw [pow_add]; ring
      have h8 : l' * b ^ h ≤ 2 / r * l := by
        have h9 : 0 < b ^ n := by positivity
        refine le_of_mul_le_mul_right ?_ h9
        linarith
      have h10 : l' * A ^ h ≤ 2 / r * l := by
        refine le_trans ?_ h8
        gcongr
      rw [hw, inv_pow, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h10
    have h11 : |code r u z - e| ≤ w * l := by
      refine le_trans (abs_le.2 ⟨?_, ?_⟩) h6
      · linarith [h2.1, hω'.2]
      · linarith [h2.2, hω'.1]
    rw [hz, code_splice hr0 hr1] at h11
    change |lft r u τ ω + l * code r u ω' - e| ≤ w * l at h11
    obtain ⟨h12, h13⟩ := abs_le.1 h11
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rw [sub_le_iff_le_add, div_le_iff₀ hl0]; linarith
    · have : (e - lft r u τ ω) / l - w + 2 * w = (e - lft r u τ ω) / l + w := by ring
      rw [this, ← sub_le_iff_le_add, le_div_iff₀ hl0]; linarith
  · congr 3; rw [hw]; ring

end

end BugeaudCantorSelfNormal
