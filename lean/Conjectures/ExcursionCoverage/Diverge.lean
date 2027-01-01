import Conjectures.ExcursionCoverage.Positive
import Conjectures.ExcursionCoverage.ZeroOne

/-! # Divergence of the series gives failures infinitely often -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace ExcursionCoverage

/-- The series of the theorem, with the zero term at `k = 0` included. -/
noncomputable def ser (f : ℕ → ℕ) (x : ℝ) : ℝ≥0∞ := ∑' k, (N f k : ℝ≥0∞) * ENNReal.ofReal (w x k)

@[simp] lemma w_zero (x : ℝ) : w x 0 = 0 := by simp [w]

/-- The occupied cells `(k, i)` of positive rank. -/
def Occ (f : ℕ → ℕ) : Set (ℕ × ℕ) := {p | 1 ≤ p.1 ∧ p.2 ∈ cells f p.1}

open Classical in
lemma ser_eq (f : ℕ → ℕ) (x : ℝ) :
    ser f x = ∑' p : ℕ × ℕ, if p ∈ Occ f then ENNReal.ofReal (w x p.1) else 0 := by
  rw [ENNReal.tsum_prod', ser]
  refine tsum_congr fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [N, ← ENNReal.tsum_set_const, tsum_subtype (cells f k) fun _ => ENNReal.ofReal (w x k)]
    refine tsum_congr fun i => ?_
    simp only [Occ, indicator, mem_ofPred_eq]
    congr 1
    have hk1 : 1 ≤ k := hk
    simp [hk1]

/-- Times of positive rank in the range of the two-time bounds. -/
def Good (K : ℝ) (f : ℕ → ℕ) (n : ℕ) : Prop := 1 ≤ f n ∧ K * f n ^ 5 ≤ n

lemma poly_exp_summable {I : ℝ} (hI : 0 < I) (a : ℝ) (b : ℝ) :
    Summable fun k : ℕ => ((k : ℝ) * (a + b * k ^ 5) + 1) * Real.exp (-(k * I)) := by
  have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 hI
  have h1 := Real.summable_pow_mul_exp_neg_nat_mul 1 hI
  have h6 := Real.summable_pow_mul_exp_neg_nat_mul 6 hI
  refine (((h1.mul_left a).add (h6.mul_left b)).add h0).congr fun k => ?_
  rw [show -((k : ℝ) * I) = -I * k by ring]; ring

open Classical in
/-- Divergence survives the restriction to good times after `M`. -/
lemma good_top {f : ℕ → ℕ} {x : ℝ} (h0 : 0 < x) (h1 : x < 1) {K : ℝ} (hK : 1 ≤ K) (M : ℕ)
    (h : ser f x = ⊤) : ∑' p : ℕ × ℕ, (if ∃ n, M ≤ n ∧ 1 ≤ n ∧ Good K f n ∧ f n = p.1 ∧
      ⌊(p.1 : ℝ) * Real.log n⌋₊ = p.2 then ENNReal.ofReal (w x p.1) else 0) = ⊤ := by
  have hI := rate_pos h0 h1
  by_contra hne
  have hb : ser f x ≤ (∑' p : ℕ × ℕ, (if ∃ n, M ≤ n ∧ 1 ≤ n ∧ Good K f n ∧ f n = p.1 ∧
      ⌊(p.1 : ℝ) * Real.log n⌋₊ = p.2 then ENNReal.ofReal (w x p.1) else 0)) +
      ∑' p : ℕ × ℕ, (if 1 ≤ p.1 ∧ p.2 ∈ Finset.range (⌊(p.1 : ℝ) * (M + K * p.1 ^ 5)⌋₊ + 1) then
        ENNReal.ofReal (w x p.1) else 0) := by
    rw [ser_eq, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun p => ?_
    by_cases hp : p ∈ Occ f
    · rw [ite_eq_left hp]
      obtain ⟨hp1, n, hn1, hfn, hi⟩ := hp
      by_cases hg : M ≤ n ∧ K * p.1 ^ 5 ≤ n
      · rw [ite_eq_left ⟨n, hg.1, hn1, ⟨by omega, by rw [hfn]; exact hg.2⟩, hfn, hi⟩]
        exact le_self_add
      · rw [ite_eq_left (c := 1 ≤ p.1 ∧ _)]
        · exact le_add_self
        refine ⟨hp1, Finset.mem_range.2 (Nat.lt_succ_of_le ?_)⟩
        rw [← hi]
        refine Nat.floor_le_floor ?_
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
        have h3 := Real.log_le_sub_one_of_pos hnp
        have h4 : (n : ℝ) ≤ M + K * p.1 ^ 5 := by
          rcases not_and_or.1 hg with h5 | h5
          · have : (n : ℝ) ≤ M := by exact_mod_cast (not_le.1 h5).le
            have : 0 ≤ K * (p.1 : ℝ) ^ 5 := by positivity
            linarith
          · have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
            linarith [not_le.1 h5]
        linarith
    · rw [ite_eq_right hp]; exact bot_le
  have hfin : ∑' p : ℕ × ℕ, (if 1 ≤ p.1 ∧ p.2 ∈ Finset.range (⌊(p.1 : ℝ) * (M + K * p.1 ^ 5)⌋₊ + 1) then
        ENNReal.ofReal (w x p.1) else 0) < ⊤ := by
    rw [ENNReal.tsum_prod']
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => ?_)
      (lt_top_iff_ne_top.2 (poly_exp_summable hI M K).tsum_ofReal_ne_top)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hk' : 1 ≤ k := hk
    simp only [hk', true_and]
    rw [tsum_eq_sum (s := Finset.range (⌊(k : ℝ) * (M + K * k ^ 5)⌋₊ + 1))
      (fun i hi => ite_eq_right hi), Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := Nat.floor_le (show 0 ≤ (k : ℝ) * (M + K * k ^ 5) by positivity)
    have h6 := w_pos x hk'
    push_cast
    exact mul_le_mul (by linarith) (w_le_exp hk') h6.le (by positivity)
  rw [h] at hb
  exact (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hne, hfin⟩).ne (top_le_iff.1 hb)

/-- A finite set of separated good times after `M` with total weight at least one. -/
lemma select {f : ℕ → ℕ} {x : ℝ} (h0 : 0 < x) (h1 : x < 1) {K : ℝ} (hK : 1 ≤ K) (M : ℕ)
    (h : ser f x = ⊤) : ∃ E : Finset ℕ, Sep f E ∧ (∀ n ∈ E, M ≤ n ∧ Good K f n) ∧
      1 ≤ ∑ n ∈ E, w x (f n) := by
  classical
  have ht := good_top h0 h1 hK M h
  rw [ENNReal.tsum_eq_iSup_sum] at ht
  obtain ⟨T, hT⟩ := lt_iSup_iff.1 (ht ▸ ENNReal.one_lt_top)
  set Q : ℕ × ℕ → ℕ → Prop := fun p n => M ≤ n ∧ 1 ≤ n ∧ Good K f n ∧ f n = p.1 ∧
      ⌊(p.1 : ℝ) * Real.log n⌋₊ = p.2 with hQ
  rw [← Finset.sum_filter] at hT
  set T' := T.filter fun p => ∃ n, Q p n with hT'
  have hc : ∀ p ∈ T', ∃ n, Q p n := fun p hp => (Finset.mem_filter.1 hp).2
  choose! g hg using hc
  have hinj : Set.InjOn g (T' : Set (ℕ × ℕ)) := by
    intro p hp q hq hpq
    obtain ⟨-, -, -, a1, a2⟩ := hg p hp
    obtain ⟨-, -, -, b1, b2⟩ := hg q hq
    rw [hpq] at a1 a2
    have e1 : p.1 = q.1 := a1.symm.trans b1
    exact Prod.ext e1 (by rw [← a2, ← b2, e1])
  refine ⟨T'.image g, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    obtain ⟨-, -, -, a1, a2⟩ := hg p hp
    obtain ⟨-, -, -, b1, b2⟩ := hg q hq
    simp only [Prod.mk.injEq] at hab
    rw [a1, b1, a2, b2] at hab
    rw [Prod.ext hab.1 hab.2]
  · intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hn
    exact ⟨(hg p hp).1, (hg p hp).2.2.1⟩
  · rw [Finset.sum_image hinj, Finset.sum_congr rfl fun p hp => by rw [(hg p hp).2.2.2.1]]
    have h5 : ∀ p ∈ T', 0 ≤ w x p.1 := fun p hp => by
      have := (hg p hp).2.2.1.1
      rw [(hg p hp).2.2.2.1] at this; exact (w_pos x this).le
    rw [← ENNReal.ofReal_sum_of_nonneg h5] at hT
    exact (ENNReal.one_le_ofReal.1 hT.le)

lemma meas_io (f : ℕ → ℕ) (a : ℕ → ℝ) :
    MeasurableSet {ω : ℕ → ℤ | ∃ᶠ n in atTop, ω ∈ Ev (f n) n (a n)} := by
  have : {ω : ℕ → ℤ | ∃ᶠ n in atTop, ω ∈ Ev (f n) n (a n)} = ⋂ M, ⋃ n, ⋃ (_ : M ≤ n), Ev (f n) n (a n) := by
    ext ω; simp [frequently_atTop]
  rw [this]
  exact MeasurableSet.iInter fun M => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    meas_Ev _ _ _

/-- **Divergence.** If the series diverges, there are almost surely infinitely many failures. -/
lemma diverge {f : ℕ → ℕ} {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (h : ser f x = ⊤) :
    ∀ᵐ ω ∂W, ∃ᶠ n in atTop, ω ∈ Ev (f n) n (x * n) := by
  obtain ⟨δ, hδ, K, hK, hpos⟩ := positive_prob h0 h1
  refine zero_one (G := {ω | ∃ᶠ n in atTop, ω ∈ Ev (f n) n (x * n + √n)}) (meas_io _ _) (meas_io _ _) ?_ ?_
  · intro t ω hS hG
    refine (hG.and_eventually (eventually_ge_atTop (max t (t ^ 2)))).mono fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := hn
    have ht : t ≤ n := (le_max_left _ _).trans hn2
    have ht2 : (t : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by exact_mod_cast (le_max_right _ _).trans hn2)
    have h3 := Rn_shift_le hS (f n) (n - t)
    rw [Nat.add_sub_cancel' ht] at h3
    have h4 := Rn_lip (x := shift t ω) (f n) (Nat.sub_le n t)
    have h5 : Rn (shift t ω) (f n) n ≤ Rn ω (f n) n + t := by omega
    have h6 : (Rn (shift t ω) (f n) n : ℝ) ≤ Rn ω (f n) n + t := by exact_mod_cast h5
    have h7 : x * n + √n < (Rn (shift t ω) (f n) n : ℝ) := hn1
    change x * n < (Rn ω (f n) n : ℝ)
    linarith
  · refine lt_of_lt_of_le hδ ?_
    set V : ℕ → Set (ℕ → ℤ) := fun M => ⋃ n, ⋃ (_ : M ≤ n), Ev (f n) n (x * n + √n) with hV
    have e : {ω : ℕ → ℤ | ∃ᶠ n in atTop, ω ∈ Ev (f n) n (x * n + √n)} = ⋂ M, V M := by
      ext ω; simp [hV, frequently_atTop]
    rw [e]
    have hanti : Antitone V := fun a b hab => iUnion_mono fun n => iUnion_mono' fun h =>
      ⟨hab.trans h, subset_rfl⟩
    have hlim := tendsto_measure_iInter_atTop (μ := W) (s := V)
      (fun M => (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => meas_Ev _ _ _).nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
    have hlim' := (ENNReal.tendsto_toReal (measure_ne_top W _)).comp hlim
    refine ge_of_tendsto' hlim' fun M => ?_
    obtain ⟨E, hE, hg, hw⟩ := select h0 h1 hK M h
    refine (hpos f E hE (fun n hn => (hg n hn).2) hw).trans ?_
    refine measureReal_mono (iUnion₂_subset fun n hn => ?_) (measure_ne_top _ _)
    exact subset_iUnion₂_of_subset n (hg n hn).1 subset_rfl

end ExcursionCoverage
