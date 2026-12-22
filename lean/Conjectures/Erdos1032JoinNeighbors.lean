import Conjectures.Erdos1032JoinGlue

/-! Transfer every old neighbor, replacing the one missing adjacency by a fresh vertex on the other side. -/

namespace Erdos1032.Join
open Finset Filter SimpleGraph Erdos917
open scoped Classical
noncomputable section

variable {V W D : Type} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph D}
  {x y a b : V} {u v : W}

theorem samePair.unique {c : V} (p : samePair x y a b) (q : samePair x y a c) : b = c := by
  rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases q with ⟨h,k⟩ | ⟨h,k⟩ <;> grind

variable [Fintype V] [Fintype D]

theorem transfer_degree (i : V ↪ D) (keep : ∀ a b, (cut G x y).Adj a b → K.Adj (i a) (i b))
    (a : V) (spot : D) (fresh : ∀ b, i b ≠ spot)
    (move : ∀ b, samePair x y a b → K.Adj (i a) spot) :
    G.degree a ≤ K.degree (i a) := by
  let f (b : V) := if samePair x y a b then spot else i b
  have inj : Function.Injective f := by
    intro b c h
    unfold f at h
    split_ifs at h with p q q
    · exact p.unique q
    · exact False.elim (fresh _ h.symm)
    · exact False.elim (fresh _ h)
    exact i.injective h
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn f ?_ inj.injOn
  intro b h
  rw [mem_coe,mem_neighborFinset] at h ⊢
  unfold f
  split
  · exact move b (by assumption)
  exact keep a b ⟨h,by assumption⟩

omit [Fintype D] in
theorem extra_neighbor (G : SimpleGraph V) (a b : V) (two : 2 ≤ G.degree a) :
    ∃ z, G.Adj a z ∧ z ≠ b := by
  by_contra! same
  have sub : G.neighborFinset a ⊆ {b} :=
    fun z hz => mem_singleton.mpr (same z (by simpa using hz))
  have h := card_le_card sub
  rw [card_neighborFinset_eq_degree,card_singleton] at h
  omega

end
end Erdos1032.Join
