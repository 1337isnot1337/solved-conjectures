import Conjectures.UlamOddViewCross

namespace Ulam.Odd.Low
open Finset Function Real
open scoped Classical
noncomputable section

variable {d b n z : ℕ} {A R : System (Fin n)} {W : Finset (Fin n)}

theorem view_label (a : Uniform (arity d) A) {e : Finset (Fin n)} (ce : e.card = d+1)
    (g : z ≤ (outside A W e).card) :
    ∃ L : Finset (Fin n), Disjoint L W ∧ L.card ≤ d*z ∧
      z ≤ ((around A e).filter (fun f => f ⊆ L)).card ∧
      ∀ i ∈ L, ∃ f ∈ outside A W e, i ∈ f := by
  obtain ⟨X,sub,sz⟩ := exists_subset_card_eq g
  refine ⟨X.biUnion id,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro x hx h
    obtain ⟨f,hf,k⟩ := mem_biUnion.mp hx
    exact disjoint_left.mp (out_mem.mp (sub hf)).2 k h
  · refine card_biUnion_le.trans ?_
    rw [mul_comm,← sz,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro f hf
    have w := out_uniform a W e f (sub hf)
    unfold arity at w
    rw [ce] at w
    change f.card ≤ d
    omega
  · rw [← sz]
    apply card_le_card
    intro f hf
    exact mem_filter.mpr ⟨mem_around.mpr (out_mem.mp (sub hf)).1,
      fun _ h => mem_biUnion.mpr ⟨f,hf,h⟩⟩
  intro i hi
  obtain ⟨f,hf,m⟩ := mem_biUnion.mp hi
  exact ⟨f,sub hf,m⟩

theorem view_light {l : Finset (Fin n) → Finset (Fin n)}
    (cap : ∀ s : Finset (Fin n), s.card = d+1 → codegree A s ≤ b)
    (head : ∀ e ∈ R, e ⊆ W)
    (labels : ∀ e ∈ R, ∀ i ∈ l e, ∃ f ∈ outside A W e, i ∈ f)
    (s : Finset (Fin n)) (i : Fin n) (cs : s.card = d) :
    (R.filter fun e => s ⊆ e ∧ i ∈ l e).card ≤ b := by
  let T := R.filter fun e => s ⊆ e ∧ i ∈ l e
  by_cases v : T.Nonempty
  · have eq (e) (he : e ∈ T) :
        ∃ X ∈ A, insert i s ⊆ X ∧ X ∩ W = e ∧ i ∉ W := by
      obtain ⟨m,k,p⟩ := mem_filter.mp he
      obtain ⟨f,hf,h⟩ := labels e m i p
      obtain ⟨⟨_,u⟩,dis⟩ := out_mem.mp hf
      refine ⟨_,u,insert_subset_iff.mpr ⟨mem_union_left _ h,k.trans subset_union_right⟩,?_,
        disjoint_left.mp dis h⟩
      rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp dis,empty_union,
        inter_eq_left.mpr (head e m)]
    obtain ⟨e,he⟩ := v
    have ne : i ∉ s := by
      obtain ⟨_,_,_,_,w⟩ := eq e he
      obtain ⟨m,k,_⟩ := mem_filter.mp he
      exact fun h => w (head _ m (k h))
    refine le_trans ?_ (cap (insert i s) (by rw [card_insert_of_notMem ne,cs]))
    choose! X mem inc tail using eq
    apply card_le_card_of_injOn X
    · exact fun e h => mem_filter.mpr ⟨mem e h,inc e h⟩
    intro x hx y hy z
    exact ((tail x hx).1).symm.trans ((congrArg (· ∩ W) z).trans ((tail y hy).1))
  exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp v)).trans_le (Nat.zero_le _)

end
end Ulam.Odd.Low
