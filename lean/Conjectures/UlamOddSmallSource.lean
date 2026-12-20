import Conjectures.UlamOddRows

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

variable {Q : System (Fin n)} {T : Finset (Fin n)} {C t : ℝ}

theorem within (a : Uniform (d+1) Q) (inside : ∀ e ∈ Q, e ⊆ T)
    (S : Finset (Fin n)) :
    codegree Q S ≤ T.card^(d+1-S.card) := by
  have sub : around Q S ⊆ powersetCard (d+1-S.card) T := by
    intro e he
    exact mem_powersetCard.mpr ⟨subset_union_left.trans (inside _ (mem_around.mp he).2),
      a.around S e he⟩
  rw [← around_card]
  exact (card_le_card sub).trans (power_bound _ _)

theorem source (hd : 1 ≤ d) (a : Uniform (d+1) Q) (inside : ∀ e ∈ Q, e ⊆ T)
    (pos : 0 < t) (size : t^(d+1) ≤ 4*(Q.card:ℝ)) (c : 8 ≤ C)
    (bound : T.card ≤ arity d * Align.height n t) (large : (arity d:ℝ)^(d+1) ≤ C) :
    Align.Source d C t Q := by
  have power (j) (l : j ≤ d+1) :
      (T.card:ℝ)^j ≤ C*(Align.height n t:ℝ)^j := by
    have u : (T.card:ℝ) ≤ arity d * (Align.height n t:ℝ) := by exact_mod_cast bound
    apply (pow_le_pow_left₀ (by positivity) u j).trans
    rw [mul_pow]
    have g : (1:ℝ) ≤ arity d := by exact_mod_cast (show 1 ≤ arity d by unfold arity; omega)
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ g l).trans large) (by positivity)
  refine ⟨a,?_,?_,T,by simpa using power 1 (by omega),?_⟩
  · intro S _ _
    exact (show (codegree Q S:ℝ) ≤ (T.card:ℝ)^(d+1-S.card) by
      exact_mod_cast within a inside S).trans (power _ (by omega))
  · intro j _ jle
    refine ⟨powersetCard j T,fun _ he => (mem_powersetCard.mp he).2,
      (show ((powersetCard j T).card:ℝ) ≤ (T.card:ℝ)^j by
        exact_mod_cast power_bound T j).trans (power _ (by omega)),?_⟩
    have e : (Q.filter fun e => ∃ s ∈ powersetCard j T, s ⊆ e) = Q := by
      apply filter_true_of_mem
      intro e he
      obtain ⟨s,sub,len⟩ := exists_subset_card_eq (show j ≤ e.card by rw [a _ he]; omega)
      exact ⟨s,mem_powersetCard.mpr ⟨sub.trans (inside _ he),len⟩,sub⟩
    rw [e]
    exact size.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  apply (row_mass hd a inside pos size).trans
  exact mul_le_mul_of_nonneg_right c (sum_nonneg fun _ _ =>
    le_min (by positivity) (by positivity))

end Low

end
end Ulam.Odd
