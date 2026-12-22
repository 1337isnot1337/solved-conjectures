module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/GraphBasic.lean
-- Import paths adapted for the shared package.

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Finite probability spaces and the weighted subset estimate used in §§6–7. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {α V Ω : Type*}

/-- Sum over incidences in the two orders. -/
theorem incidence_sum {S : Finset V} {G : Finset (Finset V)}
    (hG : ∀ e ∈ G, e ⊆ S) (f : Finset V → ℝ) :
    (∑ v ∈ S, ∑ e ∈ G with v ∈ e, f e) =
      ∑ e ∈ G, (e.card : ℝ) * f e := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e he ↦ ?_
  rw [← sum_filter]
  have h : S.filter (· ∈ e) = e := by
    ext x
    exact mem_filter.trans ⟨And.right, fun hx ↦ ⟨hG e he hx, hx⟩⟩
  rw [h, sum_const, nsmul_eq_mul]

/-- The elementary symmetric sum of order k is at most the kth power sum
of all ordered words divided by the number of permutations. -/
theorem sum_prod_powersetCard_le (S : Finset α) (p : α → ℝ)
    (hp : ∀ v ∈ S, 0 ≤ p v) (k : ℕ) :
    (∑ e ∈ S.powersetCard k, ∏ v ∈ e, p v) ≤
      (∑ v ∈ S, p v) ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k : ℝ) + 1) * (∑ e ∈ S.powersetCard (k+1), ∏ v ∈ e, p v) ≤
        (∑ v ∈ S, p v) * ∑ e ∈ S.powersetCard k, ∏ v ∈ e, p v := by
      calc
        _ = ∑ e ∈ S.powersetCard (k+1), (e.card : ℝ) * ∏ v ∈ e, p v := by
          rw [mul_sum]
          exact sum_congr rfl fun e he ↦ by rw [(mem_powersetCard.mp he).2, Nat.cast_add,
            Nat.cast_one]
        _ = ∑ v ∈ S, ∑ e ∈ S.powersetCard (k+1) with v ∈ e, ∏ u ∈ e, p u :=
          (incidence_sum (fun _ he ↦ (mem_powersetCard.mp he).1) _).symm
        _ ≤ _ := by
          rw [sum_mul]
          refine sum_le_sum fun v hv ↦ ?_
          rw [mul_sum]
          refine sum_le_sum_of_injOn (fun e : Finset α ↦ e.erase v) ?_ ?_ ?_ ?_
          · intro e he e' he' heq
            have hve := (mem_filter.mp he).2
            have hve' := (mem_filter.mp he').2
            change e.erase v = e'.erase v at heq
            rw [← insert_erase hve, ← insert_erase hve', heq]
          · refine image_subset_iff.mpr fun e he ↦ ?_
            obtain ⟨heS, hv'⟩ := mem_filter.mp he
            obtain ⟨hs, hc⟩ := mem_powersetCard.mp heS
            exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs, by
              rw [card_erase_of_mem hv', hc, Nat.add_sub_cancel]⟩
          · intro e he
            exact (mul_prod_erase e p (mem_filter.mp he).2).symm.le
          · intro e he _
            exact mul_nonneg (hp _ hv) (prod_nonneg fun u hu ↦ hp _ ((mem_powersetCard.mp he).1 hu))
    have hb := hstep.trans (mul_le_mul_of_nonneg_left ih (sum_nonneg hp))
    rw [← mul_div_assoc, ← pow_succ'] at hb
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_mul_eq_div_div_swap]
    exact (le_div_iff₀' (by positivity : (0 : ℝ) < ↑k + 1)).mpr hb

/-- The total weight of outcomes in an event. -/
def eventMass (s : Finset Ω) (w : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ ω ∈ s with E ω, w ω

theorem eventMass_mono {s : Finset Ω} {w : Ω → ℝ} (hw : ∀ ω ∈ s, 0 ≤ w ω)
    {E F : Ω → Prop} (h : ∀ ω ∈ s, E ω → F ω) :
    eventMass s w E ≤ eventMass s w F := by
  unfold eventMass
  exact sum_le_sum_of_subset_of_nonneg
    (monotone_filter_right _ h) fun ω hω _ ↦ hw ω (mem_filter.mp hω).1

theorem eventMass_union_bound {s : Finset Ω} {w : Ω → ℝ} (hw : ∀ ω ∈ s, 0 ≤ w ω)
    (T : Finset α) (E : α → Ω → Prop) :
    eventMass s w (fun ω ↦ ∃ i ∈ T, E i ω) ≤ ∑ i ∈ T, eventMass s w (E i) := by
  unfold eventMass
  simp only [sum_filter]
  rw [sum_comm (s := T)]
  refine sum_le_sum fun ω hω ↦ ?_
  have h0 : ∀ i ∈ T, 0 ≤ if E i ω then w ω else 0 := by
    intro i _
    split_ifs
    · exact hw ω hω
    · exact le_rfl
  split_ifs with h
  · obtain ⟨i, hi, hi'⟩ := h
    simpa only [hi', ↓reduceIte] using single_le_sum h0 hi
  · exact sum_nonneg h0

theorem eventMass_or {s : Finset Ω} {w : Ω → ℝ} (hw : ∀ ω ∈ s, 0 ≤ w ω)
    (E F : Ω → Prop) :
    eventMass s w (fun ω ↦ E ω ∨ F ω) ≤ eventMass s w E + eventMass s w F := by
  unfold eventMass
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun ω hω ↦ ?_
  have h := hw ω hω
  by_cases hE : E ω <;> by_cases hF : F ω <;> simp [hE, hF, h]

/-- Independence is only needed for simultaneous inclusions on the finite carrier U. -/
structure SelectionLaw (s : Finset Ω) (w : Ω → ℝ) (chosen : Ω → Finset V)
    (U : Finset V) (p : V → ℝ) : Prop where
  nonneg : ∀ ω ∈ s, 0 ≤ w ω
  prob_nonneg : ∀ v ∈ U, 0 ≤ p v
  joint : ∀ T ⊆ U, (∑ ω ∈ s with T ⊆ chosen ω, w ω) = ∏ v ∈ T, p v

end Erdos66
