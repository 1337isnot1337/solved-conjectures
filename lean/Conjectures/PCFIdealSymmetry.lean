import Conjectures.PCFIdealLaw

/-! A draw is uniform even with arbitrary observations from other
groups. The proof pairs the two color fibers by a permutation of
the original sample space. -/

namespace PCF
open Finset Real
noncomputable section

variable {V D : Type} [DecidableEq V] [DecidableEq D]

open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}

theorem System.Law.partition (h : M.Law F) (x : V) (E : Ω → Prop) :
    (∑ c ∈ M.colors x, prob (fun ω => E ω ∧ F ω x = some c)) = prob E := by
  unfold prob
  rw [← avg_sum]
  congr 1
  funext ω
  obtain ⟨c,hc⟩ := h.full ω x
  have mem := (h.valid ω).listed x c hc
  by_cases a : E ω
  · simp [hc,a,mem]
  simp [a]

theorem System.Law.uniform (h : M.Law F) (hc : c ∈ M.colors x)
    {E : Ω → Prop} (outside : ∀ ω ω', (∀ i, i ∉ M.group x → F ω i = F ω' i) → (E ω ↔ E ω')) :
    ((M.colors x).card:ℝ) * prob (fun ω => E ω ∧ F ω x = some c) = prob E := by
  rw [← h.partition x E, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨e,he⟩ := h.swap x c hc d hd
  rw [← prob_equiv e (fun ω => E ω ∧ F ω x = some c)]
  congr 1
  funext ω
  apply propext
  refine and_congr (outside _ _ ?_) ?_
  · intro i hi
    rw [he,ite_eq_right hi]
  rw [he,ite_eq_left (M.member x)]
  simpa [Equiv.symm_swap] using map_some (F ω x) (Equiv.swap c d) c

theorem System.Law.color_le (h : M.Law F) (cap : Q ≤ (M.colors x).card)
    (c : D) {E : Ω → Prop}
    (outside : ∀ ω ω', (∀ i, i ∉ M.group x → F ω i = F ω' i) → (E ω ↔ E ω')) :
    (Q:ℝ) * prob (fun ω => E ω ∧ F ω x = some c) ≤ prob E := by
  by_cases hc : c ∈ M.colors x
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast cap :
      (Q:ℝ) ≤ (M.colors x).card) (prob_nonneg _)).trans_eq (h.uniform hc outside)
  have empty (ω : Ω) : F ω x ≠ some c := fun eq => hc ((h.valid ω).listed x c eq)
  have z : prob (fun ω => E ω ∧ F ω x = some c) = 0 := by
    simp [prob,avg_eq,empty]
  rw [z,mul_zero]
  exact prob_nonneg _

end
end PCF
