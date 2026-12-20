import Conjectures.TenCycleBounds

/-! The count of selected lines in a fixed subfamily. -/
namespace DukeErdosRodlTenCycles.Sample
open Finset Real CliqueFreePacking.Sharp CliqueFreePacking.Drift
noncomputable section

variable {Λ I : Type} [Fintype Λ] [DecidableEq Λ] [DecidableEq I]

omit [Fintype Λ] [DecidableEq Λ] in
lemma changes_card {X : (Λ → Bool) → Finset I} (B : Λ → Finset I)
    (h : ∀ i (ω ω' : Λ → Bool), (∀ j, j ≠ i → ω j = ω' j) → X ω ⊆ X ω' ∪ B i) :
    Changes (fun i => ((B i).card : ℝ)) (fun ω => ((X ω).card : ℝ)) := by
  intro i ω ω' e
  have h₁ := (card_le_card (h i ω ω' e)).trans (card_union_le _ _)
  have h₂ := (card_le_card (h i ω' ω (fun j hj => (e j hj).symm))).trans (card_union_le _ _)
  dsimp only
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add'] <;> exact_mod_cast ‹_›

def count (S : Finset Λ) (ω : Λ → Bool) : ℝ := ((S ∩ selected ω).card : ℝ)

lemma count_mean (p : ℝ) (S : Finset Λ) :
    mean (groupLaw (coin p)) (count S) = S.card*p := by
  have h (i : Λ) (hi : i ∈ S) :
      Pr p (fun ω => i ∈ S ∩ selected ω) = p := by
    simpa [hi] using Pr_all p ({i} : Finset Λ)
  unfold count
  rw [mean_card p (fun ω => S ∩ selected ω) S (fun ω => inter_subset_left)]
  exact (sum_congr rfl h).trans (by simp)

lemma count_changes (S : Finset Λ) :
    Changes (fun i => if i ∈ S then 1 else 0) (count S) := by
  let B (i : Λ) := if i ∈ S then {i} else (∅ : Finset Λ)
  have b : (fun i => if i ∈ S then (1:ℝ) else 0) = fun i => ((B i).card : ℝ) := by
    ext i
    by_cases h : i ∈ S <;> simp [h, B]
  rw [b]
  refine changes_card (X := fun ω => S ∩ selected ω) B ?_
  intro i ω ω' e j hj
  obtain ⟨hs, hw⟩ := mem_inter.mp hj
  by_cases h : j = i
  · subst j
    exact mem_union_right _ (by simp [B, hs])
  exact mem_union_left _ (mem_inter.mpr ⟨hs, mem_selected.mpr ((e j h).symm.trans
    (mem_selected.mp hw))⟩)

lemma count_variance (S : Finset Λ) :
    (∑ i, (if i ∈ S then (1:ℝ) else 0)^2) = S.card := by
  simp [ite_pow]

variable {r D s : ℕ} {p T d : ℝ}

lemma count_upper (h : Bounds r D s p T d) (S : Finset Λ) {q : ℝ}
    (hq : 1 ≤ q) (hc : (S.card:ℝ) ≤ q*s) :
    Pr p (fun ω => 2*(q*D) ≤ count S ω) ≤ exp (-(r:ℝ)) := by
  have hq₀ : 0 ≤ q := by linarith
  have hd : 0 ≤ d := le_trans (by have := h.size; positivity) h.margin
  refine tail (T := T) (d := q*d) h.pos h.unit (count_changes S) h.size ?_ ?_ ?_ ?_
  · intro i
    split
    · exact h.scale
    · exact h.size.le
  · rw [count_variance, mul_left_comm T]
    exact hc.trans (mul_le_mul_of_nonneg_left h.card hq₀)
  · exact h.margin.trans (le_mul_of_one_le_left hd hq)
  rw [count_mean]
  have h₀ := mul_le_mul_of_nonneg_right hc h.pos
  rw [mul_assoc, h.density] at h₀
  linarith only [h₀, mul_le_mul_of_nonneg_left h.gap hq₀, mul_nonneg hq₀ hd]

lemma count_lower (h : Bounds r D s p T d) (S : Finset Λ) {q : ℝ}
    (hq : 1 ≤ q) (hc : (S.card:ℝ) = q*s) :
    Pr p (fun ω => count S ω ≤ (q*D)/2) ≤ exp (-(r:ℝ)) := by
  have hq₀ : 0 ≤ q := by linarith
  have hd : 0 ≤ d := le_trans (by have := h.size; positivity) h.margin
  have osc : Changes (fun i => if i ∈ S then 1 else 0) (fun ω => - count S ω) := by
    intro i ω ω' he
    change |-count S ω - -count S ω'| ≤ _
    rw [show -count S ω - -count S ω' = count S ω' - count S ω by ring, abs_sub_comm]
    exact count_changes S i ω ω' he
  refine (Pr_mono h.pos h.unit (F := fun ω => -(q*D/2) ≤ -count S ω)
    (fun _ hω => neg_le_neg hω)).trans ?_
  refine tail (T := T) (d := q*d) h.pos h.unit osc h.size ?_ ?_ ?_ ?_
  · intro i
    split
    · exact h.scale
    · exact h.size.le
  · rw [count_variance, hc, mul_left_comm T]
    exact mul_le_mul_of_nonneg_left h.card hq₀
  · exact h.margin.trans (le_mul_of_one_le_left hd hq)
  rw [show mean (groupLaw (coin p)) (fun ω => -count S ω) =
      -mean (groupLaw (coin p)) (count S) by simp [mean],
    count_mean, hc, mul_assoc, h.density]
  linarith only [mul_le_mul_of_nonneg_left h.gap hq₀]

end
end DukeErdosRodlTenCycles.Sample
