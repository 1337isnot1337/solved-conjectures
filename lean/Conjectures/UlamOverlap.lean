import Conjectures.UlamSharing
import Mathlib.Data.Nat.Choose.Bounds

/-! Averaging the overlap of two triple systems over relabelings. -/

namespace Ulam
open Finset Filter
open scoped Classical
noncomputable section

open Sharing

variable {V : Type} [Fintype V] {R S : System V}

theorem overlap (hR : Triple R) (hS : Triple S) :
    ∃ p : Equiv.Perm V, ∃ G ⊆ R, (∀ e ∈ G, e.map p.toEmbedding ∈ S) ∧
      R.card * S.card ≤ G.card * (Fintype.card V).choose 3 := by
  let cut := fun p => R.filter fun e => imageAt e p ∈ S
  have eq : (∑ p, (cut p).card) = ∑ e ∈ R, (hits e S).card := by
    have count {A : Type} (s : Finset A) : s.card = ∑ _ ∈ s, (1:ℕ) := by simp
    simp only [cut,hits,count,sum_filter]
    rw [sum_comm]
  let C := (Fintype.card V).choose 3
  have avg : ∑ p, (cut p).card * C = ∑ _ : Equiv.Perm V, R.card * S.card := by
    rw [← sum_mul,eq,sum_mul]
    exact (sum_congr rfl (fun e he => density (hR e he) hS)).trans
      (by simp only [sum_const,card_univ,smul_eq_mul]; ring)
  have obtain_one : ∃ p, R.card*S.card ≤ (cut p).card*C := by
    by_contra! miss
    exact avg.not_lt (sum_lt_sum_of_nonempty univ_nonempty (fun p _ => miss p))
  obtain ⟨p,hp⟩ := obtain_one
  exact ⟨p,cut p,filter_subset _ _,fun _ e => (mem_filter.mp e).2,hp⟩

end
end Ulam
