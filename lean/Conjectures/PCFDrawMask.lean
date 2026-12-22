import Conjectures.PCFDrawBundle

/-! Each fixed color is present in the sampled mask with probability
at most (J + 1)/Q, including the proposal in the first trial. -/

namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

private theorem prob_first {D E : Type} [Fintype D] [Fintype E] [Nonempty E]
    (P : D → Prop) : prob (fun z : D × E => P z.1) = prob P := by
  rw [prob_bind]
  unfold prob
  congr 1
  funext x
  by_cases h : P x <;> simp [h,avg_const]

private theorem prob_second {D E : Type} [Fintype D] [Fintype E] [Nonempty D]
    (P : E → Prop) : prob (fun z : D × E => P z.2) = prob P := by
  rw [prob_bind]
  exact avg_const (S := D) (prob P)

variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {draw : V → W → Option C}
  {Q k R q m r J : ℕ} {α a ε : ℝ} {f : V → Option C} {u : V → W}
  {σ : V → Fin R} {ω : Tape V C} {S : Finset V}
variable [Fintype W] [Nonempty W]

theorem FirstLaw.mask (h : FirstLaw A Q α draw) (ha : α ≤ 1) (R J : ℕ) [NeZero R] :
    Mask (uniformMask A draw R J) Q (J+1) := by
  refine ⟨uniformMask_size _ _ _ _,?_⟩
  intro x c
  have first : prob (fun w => draw x w = some c) ≤ 1/(Q:ℝ) := by
    by_cases mem : c ∈ A x
    · rw [h.atom _ _ mem]
      exact div_le_div_of_nonneg_right ha (by positivity)
    have no : ∀ w, draw x w ≠ some c := fun w e => mem (h.valid _ _ _ e)
    simp [prob,no,avg_const]
  let P := fun w : W => draw x w = some c
  let T := fun w : Equiv.Perm (C ⊕ V) => Sum.inl c ∈ early (liftSet V (A x)) J w
  have left : prob (fun z : Bundle V C W R => P z.1) ≤ 1/(Q:ℝ) :=
    (prob_first P).le.trans first
  have right : prob (fun z : Bundle V C W R => T z.2.2) ≤ J/(Q:ℝ) := by
    apply (prob_second (fun z : Fin R × Equiv.Perm (C ⊕ V) => T z.2)).le.trans
    apply (prob_second T).le.trans
    simpa only [liftSet_card,h.lists x] using early_prob (liftSet V (A x)) J (Sum.inl c)
  simp only [mem_uniformMask]
  refine (prob_or _ _).trans ((add_le_add left right).trans_eq ?_)
  rw [← add_div,Nat.cast_add,Nat.cast_one,add_comm]

end
end PCF
