import Conjectures.SudakovDegenerateRamsey.Scores
import Conjectures.SudakovDegenerateRamsey.Weights

/-!
# Tools for the vertices outside the core

The weights that control all later choices, and the comparison of the scores of the embedding step
with the total scores of the core outcome.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V W : Type*} [Fintype W]

/-- **Weights.** For nonnegative scores `a` on a set `R` of vertices of degree at most `M` there are
weights `lam ≥ 1` that change at most by the factor `2M` along an edge, such that raising the score
of `v` by the factor `P lam u` for each of at most `D` neighbours `u` keeps it below
`lam v ^ (D+1) / 2`. The total weight of the vertices of weight more than `1` is small. -/
lemma exists_lambda {H : SimpleGraph W} (R : Finset W) {M D : ℕ} (hM : 1 ≤ M)
    (hdeg : ∀ v ∈ R, #(nb H v univ) ≤ M) {a : W → ℝ} (ha : ∀ v, 0 ≤ a v) {P : ℝ} (hP : 1 ≤ P) :
    ∃ lam : W → ℝ, (∀ v, 1 ≤ lam v) ∧
      (∀ v ∈ R, ∀ J ⊆ R, #J ≤ D → (∀ u ∈ J, H.Adj v u) →
        a v * ∏ u ∈ J, (P * lam u) ≤ lam v ^ (D + 1) / 2) ∧
      ∑ v ∈ R with 1 < lam v, lam v ≤ 4 * (2 * M * P) ^ D * ∑ v ∈ R, a v := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hΓ : 1 ≤ 2 * M * P := by nlinarith
  set z : W → ℝ := fun v => 2 * a v * (2 * M * P) ^ D
  have hz : ∀ v, 0 ≤ z v := fun v => by have := ha v; positivity
  obtain ⟨y, h1, h2, h3⟩ := exists_weight R hM hdeg hz
  refine ⟨fun v => max 1 (y v), fun v => le_max_left _ _, fun v hv J hJ hJD hadj => ?_, ?_⟩
  · set l := max 1 (y v)
    have hl : 1 ≤ l := le_max_left _ _
    have h4 : ∀ u ∈ J, P * max 1 (y u) ≤ 2 * M * P * l := fun u hu => by
      have h5 : max 1 (y u) ≤ 2 * M * l := by
        refine max_le (by nlinarith) ((h2 v hv u (hJ hu) (hadj u hu)).trans ?_)
        gcongr
        exact le_max_right _ _
      calc P * max 1 (y u) ≤ P * (2 * M * l) := by gcongr
        _ = _ := by ring
    have h5 : ∏ u ∈ J, (P * max 1 (y u)) ≤ (2 * M * P * l) ^ D := by
      calc _ ≤ ∏ _u ∈ J, (2 * M * P * l) := prod_le_prod₀ (fun u _ => by
            have : (0 : ℝ) < max 1 (y u) := lt_of_lt_of_le one_pos (le_max_left _ _)
            positivity) h4
        _ = (2 * M * P * l) ^ #J := prod_const _
        _ ≤ _ := pow_le_pow_right₀ (by nlinarith) hJD
    have h6 := ha v
    calc _ ≤ a v * (2 * M * P * l) ^ D := by gcongr
      _ = z v * l ^ D / 2 := by simp only [z]; rw [mul_pow]; ring
      _ ≤ l * l ^ D / 2 := by gcongr; exact (h1 v hv).trans (le_max_right _ _)
      _ = _ := by rw [pow_succ']
  · have h4 : ∀ v ∈ R.filter (fun v => 1 < max 1 (y v)), max 1 (y v) ≤ y v := fun v hv => by
      have h5 := (mem_filter.mp hv).2
      rcases lt_max_iff.mp h5 with h6 | h6
      · exact absurd h6 (lt_irrefl _)
      · exact max_le h6.le le_rfl
    calc _ ≤ ∑ v ∈ R with 1 < max 1 (y v), y v := sum_le_sum h4
      _ ≤ ∑ v ∈ R, y v := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun v hv _ => (hz v).trans (h1 v hv)
      _ ≤ 2 * ∑ v ∈ R, z v := h3
      _ = _ := by simp only [z]; rw [← sum_mul, ← mul_sum]; ring

/-- A bound for a power of the defect gives many common neighbours. -/
lemma le_of_defect_pow {θ l : ℝ} {c e D : ℕ} (hc : 0 < c) (hθ : 0 ≤ θ) (hl : 1 ≤ l)
    (hD : D + 1 ≤ e) (h : defect θ c ^ e ≤ l ^ (D + 1) / 2) : θ / l ≤ c := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hl0 : 0 < l := by linarith
  unfold defect at h
  split_ifs at h with h1
  · exact (div_le_self hθ hl).trans h1
  · have h2 : 1 ≤ θ / c := (one_le_div hc').mpr (not_le.mp h1).le
    have h3 : (θ / c) ^ (D + 1) ≤ l ^ (D + 1) :=
      (pow_le_pow_right₀ h2 hD).trans (h.trans (half_le_self (by positivity)))
    have h4 := le_of_pow_le_pow_left₀ (Nat.succ_ne_zero D) hl0.le h3
    rw [div_le_iff₀ hc'] at h4
    rw [div_le_iff₀ hl0]; linarith

/-- The score of the embedding step is at most the total score. -/
lemma score_le_total [Fintype V] [Nonempty V] {F : Finset V → ℝ} (hF : ∀ Y, 0 ≤ F Y)
    {f : (W → V) → ℝ} {far C : Finset W} (hf : ∀ φ, f φ ≤ F (far.image φ)) {m : ℕ}
    (hm : #(far \ C) ≤ m) (φ₀ : W → V) :
    score (fun _ => (univ : Finset V)) f C φ₀ ≤ total F univ m ((far ∩ C).image φ₀) := by
  have hne : (univ : Finset V).Nonempty := univ_nonempty
  have h1 : ∀ y : W → V, far.image (C.piecewise φ₀ y) =
      (far ∩ C).image φ₀ ∪ (far \ C).image y := by
    intro y; ext v
    simp only [mem_image, mem_union, mem_inter, mem_sdiff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      by_cases hwC : w ∈ C
      · exact .inl ⟨w, ⟨hw, hwC⟩, by simp [hwC]⟩
      · exact .inr ⟨w, ⟨hw, hwC⟩, by simp [hwC]⟩
    · rintro (⟨w, ⟨hw, hwC⟩, rfl⟩ | ⟨w, ⟨hw, hwC⟩, rfl⟩)
      · exact ⟨w, hw, by simp [hwC]⟩
      · exact ⟨w, hw, by simp [hwC]⟩
  set e : Fin #(far \ C) ≃ (far \ C : Finset W) := (far \ C).equivFin.symm
  have he : ∀ y : W → V, (far \ C).image y = univ.image fun i => y (e i) := by
    intro y; ext v
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨e.symm ⟨w, hw⟩, by simp⟩
    · rintro ⟨i, rfl⟩; exact ⟨e i, (e i).2, rfl⟩
  calc score (fun _ => (univ : Finset V)) f C φ₀ ≤ pavg (fun _ : W => (univ : Finset V))
        fun y => F ((far ∩ C).image φ₀ ∪ (far \ C).image y) :=
        pavg_mono fun y _ => by rw [← h1]; exact hf _
    _ = pavg (fun _ : Fin #(far \ C) => (univ : Finset V))
        fun z => F ((far ∩ C).image φ₀ ∪ univ.image z) :=
        pavg_image hne (far \ C) _ (fun z => F ((far ∩ C).image φ₀ ∪ univ.image z)) e
          fun y => by rw [he]
    _ ≤ _ := single_le_sum (f := fun ℓ => pavg (fun _ : Fin ℓ => (univ : Finset V))
        fun z => F ((far ∩ C).image φ₀ ∪ univ.image z))
        (fun ℓ _ => pavg_nonneg fun z _ => hF _) (mem_range.mpr (by omega))

/-- A small set of vertices as a tuple. -/
lemma exists_tuple (Y : Finset V) : ∃ y : Fin #Y → V, univ.image y = Y := by
  refine ⟨fun i => (Y.equivFin.symm i : V), ?_⟩
  ext v
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩; exact (Y.equivFin.symm k).2
  · intro hv; exact ⟨Y.equivFin ⟨v, hv⟩, by simp⟩

end

end SudakovDegenerateRamsey
