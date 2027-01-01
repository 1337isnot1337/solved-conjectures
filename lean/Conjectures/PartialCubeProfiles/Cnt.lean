import Conjectures.PartialCubeProfiles.Prob

/-! # The number of centres: the upper bound -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The centres `z` with `|z| ≤ n^β` of the qualifying cubes of radius `⌊a R_n⌋`. -/
def ctr (ω : Steps d) (p : ℝ) (b : ℝ≥0∞) (a β : ℝ) (n : ℕ) : Set (Site d) :=
  {z | ‖emb z‖ ≤ (n : ℝ) ^ β ∧ ∃ i j, Qual ω p b n ⌊a * rad d n⌋₊ z i j}

/-- **The number `Z_n` of distinct centres** `z` with `|z| ≤ n^β` of the qualifying cubes of radius exactly `⌊a R_n⌋`. -/
noncomputable def Zn (ω : Steps d) (p : ℝ) (b : ℝ≥0∞) (a β : ℝ) (n : ℕ) : ℕ := (ctr ω p b a β n).ncard

omit [NeZero d] in
lemma ctr_fin (ω : Steps d) (p : ℝ) (b : ℝ≥0∞) (a β : ℝ) (n : ℕ) : (ctr ω p b a β n).Finite :=
  (gridB d 1 ((n : ℝ) ^ β)).finite_toSet.subset fun _ hz => mem_gridB_one hz.1

lemma indep_le {k : ℕ} {D : Set (Steps d)} (hD : Dep k (· ∈ D)) (A : Set (Steps d)) : Pr (D ∩ shift k ⁻¹' A) ≤ Pr D * Pr A := by
  have h1 : Pr (toMeasurable (W d) A) = Pr A := by simp only [Pr, Measure.real, measure_toMeasurable]
  rw [← h1, ← Pr_indep hD (measurableSet_toMeasurable _ _)]
  exact Pr_mono (inter_subset_inter_right _ (preimage_mono (subset_toMeasurable _ _)))

/-- Markov's inequality for the number of events that occur. -/
lemma count_markov {ι : Type*} (s : Finset ι) (E : ι → Set (Steps d)) {c : ℝ} (hc : 0 < c) (Y : Steps d → ℝ)
    (hY : ∀ ω, Y ω ≤ ∑ i ∈ s, (E i).indicator (fun _ => (1 : ℝ)) ω) : Pr {ω | c ≤ Y ω} ≤ (∑ i ∈ s, Pr (E i)) / c := by
  let F : ι → Set (Steps d) := fun i => toMeasurable (W d) (E i)
  have hF : ∀ i, MeasurableSet (F i) := fun i => measurableSet_toMeasurable _ _
  have h1 : ∀ i, Pr (F i) = Pr (E i) := fun i => by simp only [F, Pr, Measure.real, measure_toMeasurable]
  let S : Steps d → ℝ := fun ω => ∑ i ∈ s, (F i).indicator (fun _ => (1 : ℝ)) ω
  have h2 : ∀ ω, Y ω ≤ S ω := fun ω => (hY ω).trans (Finset.sum_le_sum fun i _ =>
    indicator_le_indicator_of_subset (subset_toMeasurable _ _) (fun _ => zero_le_one) ω)
  have hi : Integrable S (W d) := integrable_finsetSum _ fun i _ => (integrable_const _).indicator (hF i)
  have h3 := mul_meas_ge_le_integral_of_nonneg (μ := W d) (f := S) (ae_of_all _ fun ω => Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _) hi c
  have h4 : ∫ ω, S ω ∂(W d) = ∑ i ∈ s, Pr (E i) := by
    rw [integral_finsetSum _ fun i _ => (integrable_const _).indicator (hF i)]
    exact Finset.sum_congr rfl fun i _ => by rw [← Pr_eq_integral (hF i), h1]
  rw [h4] at h3
  rw [le_div_iff₀ hc, mul_comm]
  exact (mul_le_mul_of_nonneg_left (Pr_mono fun ω hω => le_trans hω (h2 ω)) hc.le).trans h3

omit [NeZero d] in
/-- A witness may begin with its first visit to the cube. -/
lemma first_visit {ω : Steps d} {p : ℝ} (hp : 0 < p) {b : ℝ≥0∞} {n l : ℕ} {z : Site d} {i j : ℕ} (h : Qual ω p b n l z i j) :
    ∃ i', Qual ω p b n l z i' j ∧ pos ω i' - z ∈ cube (0 : Site d) l := by
  classical
  have hne : (cube z l ∩ sites ω i j).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := h.cov
    rw [cube_card] at h1
    have h2 : 0 < p * (((2 * l + 1) ^ d : ℕ) : ℝ) := by positivity
    exact_mod_cast h2.trans_le h1
  have hex : ∃ m, i ≤ m ∧ m ≤ j ∧ pos ω m ∈ cube z l := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hx
    simp only [sites, Finset.mem_image, Finset.mem_Icc] at h2
    obtain ⟨m, h3, rfl⟩ := h2
    exact ⟨m, h3.1, h3.2, h1⟩
  obtain ⟨m1, m2, m3⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ⟨h.one_le.trans m1, m2, h.le_n, le_trans (by exact_mod_cast (by omega)) h.len, h.cov.trans ?_⟩, ?_⟩
  · refine Nat.cast_le.2 (Finset.card_le_card fun x hx => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hx
    refine Finset.mem_inter.2 ⟨h1, ?_⟩
    simp only [sites, Finset.mem_image, Finset.mem_Icc] at h2 ⊢
    obtain ⟨m, h3, rfl⟩ := h2
    exact ⟨m, ⟨Nat.find_min' hex ⟨h3.1, h3.2, h1⟩, h3.2⟩, rfl⟩
  · refine mem_cube.2 fun k => ?_
    have := mem_cube.1 m3 k
    simpa using this

omit [NeZero d] in
lemma cube_norm {x : Site d} {l : ℕ} (hx : x ∈ cube (0 : Site d) l) : ‖emb x‖ ≤ d * l :=
  norm_le_of_coord (Nat.cast_nonneg _) fun k => by
    have := mem_cube.1 hx k
    rw [Pi.zero_apply, sub_zero] at this
    change |((x k : ℤ) : ℝ)| ≤ _
    exact_mod_cast this

/-- The covering of a cube at scale `r` by a walk from `x` is detected by a test whose exceptional probability is small, uniformly in `x`. -/
lemma cov_event (hd : 3 ≤ d) {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {t : ℝ≥0∞} (h : ENNReal.ofReal q < Ip (d := d) p t) :
    ∃ (B : ℝ → Site d → Set (Steps d)) (η : ℝ), 0 < η ∧ (∃ q' > q, ∀ᶠ r : ℝ in atTop, ∀ x, Pr (B r x) ≤ Real.exp (-(q' * r ^ (d - 2)))) ∧
      ∀ (r : ℝ) (ω : Steps d) (z : Site d) (i j l : ℕ), 0 < r → 1 ≤ i → i ≤ j → (l : ℝ) ≤ r → ENNReal.ofReal ((j + 1 - i : ℕ) / r ^ d) ≤ t →
        p * 2 ^ d - η ≤ ((cube z l ∩ sites ω i j).card : ℝ) / r ^ d → shift i ω ∈ B r (pos ω i - z) := by
  obtain ⟨η, φ, hη, p1, p2, hsub⟩ := cov_sep hd hq isOpen_empty fun u hu => absurd (Ip_le hd hp hu) (not_le.2 h)
  obtain ⟨q', hq', hev⟩ := fixed_upper hd hq ((isOpen_lt (continuous_apply _) continuous_const).union isOpen_empty) hsub
  refine ⟨_, η, hη, ⟨q', hq', hev⟩, fun r ω z i j l hr hi hij hl ht hc => ⟨j + 1 - i, ht, ?_⟩⟩
  have h1 := count_le (z := z) (ω := ω) (i := i) (j := j) (l := l) hr hi (by omega) p1 p2 ((div_le_one hr).2 hl)
  rw [gam_eq, Nat.sub_add_cancel hi] at h1
  rintro (h4 | h4)
  · exact absurd (hc.trans h1) (not_le.2 h4)
  · exact h4

end PartialCubeProfiles
