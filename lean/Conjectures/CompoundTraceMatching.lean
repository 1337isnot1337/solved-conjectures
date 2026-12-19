import Conjectures.CompoundTraceWitness

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

def Deletion (E : I → I → ℝ) (r c : I → ℝ) (R C : Finset I) :=
  ∀ i ∈ R, Between (counts E r c (R.erase i) C) (counts E r c R C)

theorem Deletion.concave (h : Deletion E r c R C)
    (hE : Positive E) (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) :
    Concave (counts E r c R C) := by
  intro p q hpq
  have h0 := counts_nn hE hr hc R C
  by_cases hp : counts E r c R C p = 0
  · rw [hp,mul_zero]
    exact mul_nonneg (h0 _) (h0 _)
  by_cases hq : counts E r c R C (q+1) = 0
  · rw [hq,zero_mul]
    exact mul_nonneg (h0 _) (h0 _)
  obtain ⟨i,hi,hi'⟩ := free_row hE hr hc hp hq hpq
  exact (h i hi).step h0 hi' hpq

theorem deletion (d : ℕ) (E : I → I → ℝ) (r c : I → ℝ)
    (hE : Positive E) (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (R C : Finset I) (hd : R.card+C.card ≤ d) :
    Deletion E r c R C := by
  induction d generalizing E r c R C with
  | zero =>
    have he : R = ∅ := card_eq_zero.mp (by omega)
    simp [he,Deletion]
  | succ d ih =>
    intro i hi
    have hs : (R.erase i).card + C.card ≤ d := by
      have hp := card_pos.mpr ⟨i,hi⟩
      rw [card_erase_of_mem hi]
      omega
    have ha := (ih E r c hE hr hc (R.erase i) C hs).concave hE hr hc
    have hb := ih (Function.swap E) c r (fun i j => hE j i) hc hr C (R.erase i)
      (by omega)
    rw [expand_counts E r c hi]
    refine (ha.between.mul (hr i)).add (between_sum
      (f := fun j k => E i j * delay (counts E r c (R.erase i) (C.erase j)) k) C ?_)
    intro j hj
    have hj' : Between (counts E r c (R.erase i) (C.erase j)) (counts E r c (R.erase i) C) := by
      rw [swap_counts E r c _ _,swap_counts E r c _ C]
      exact hb j hj
    exact (hj'.delay (counts_nn hE hr hc _ _ 0) (counts_nn hE hr hc _ _)).mul (hE i j)

/-- The size distribution of a weighted bipartite matching is log-concave,
allowing zero edge weights and arbitrary nonnegative monomer weights. -/
theorem matching (hE : Positive E) (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (R C : Finset I) : Concave (counts E r c R C) :=
  (deletion _ E r c hE hr hc R C le_rfl).concave hE hr hc

end
end CompoundTrace
