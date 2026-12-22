import Conjectures.UlamDeletion

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {A : System V} {s : ℕ}

/-- Delete both ends of a maximum-codegree pair at each step.
The chosen pairs form a matching in the original vertex set. -/
theorem StarBound.peel (h : StarBound A s) (t : Triple A) :
    ∃ M : System V, Matching M ∧ (∀ p ∈ M, p.card = 2 ∧ 0 < codegree A p) ∧
      A.card ≤ 4*s*(∑ p ∈ M, codegree A p) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases eq_empty_or_nonempty A with rfl|ne
    · exact ⟨∅,by simp [Matching]⟩
    obtain ⟨p,hp,pos,top⟩ := t.top_pair ne
    have sub := away_sub A p
    obtain ⟨M,hm,pairs,score⟩ := ih (away A p) (away_strict pos hp)
      (h.mono sub) (fun e he => t _ (sub he))
    have dis (q : Finset V) (hq : q ∈ M) : Disjoint p q :=
      away_disjoint (pairs q hq).2
    have free : p ∉ M := by
      intro a
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < p.card by rw [hp]; decide)
      exact disjoint_left.mp (dis p a) hx hx
    refine ⟨insert p M,hm.add dis,?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|m
      · exact ⟨hp,pos⟩
      exact ⟨(pairs q m).1,lt_of_lt_of_le (pairs q m).2 (codegree_mono sub q)⟩
    rw [sum_insert free,mul_add,add_comm]
    exact (h.away_loss t hp top).trans (Nat.add_le_add
      (score.trans (Nat.mul_le_mul_left _ (sum_le_sum fun q _ => codegree_mono sub q))) le_rfl)

theorem StarBound.size (h : StarBound A s) (t : Triple A) :
    A.card ≤ 4*Fintype.card V*s^2 := by
  obtain ⟨M,d,pairs,bound⟩ := h.peel t
  exact (bound.trans (Nat.mul_le_mul_left _ (h.charge t d
    (fun p hp => (pairs p hp).1)))).trans_eq (by ring)

end
end Ulam
