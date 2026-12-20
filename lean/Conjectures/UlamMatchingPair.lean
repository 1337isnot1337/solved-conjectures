import Conjectures.UlamDenseLinks

/-! Orient the hosts so that a small vertex cover is available in the first system. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {V : Type} [DecidableEq V] {A B F G : System V} {x y : V}
  {p q : Equiv.Perm V} {T U : Finset V} {w z : ℝ} {n m s h j : ℕ}


def Covers (A : System V) (C : Finset V) := ∀ e ∈ A, ∃ x ∈ e, x ∈ C

variable {C : Finset V} {t : ℝ}

theorem covers_degree (a : Covers A C) :
    A.card ≤ ∑ x ∈ C, degree A x := by
  have e : avoid A C = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro e he
    obtain ⟨ea,d⟩ := mem_avoid.mp he
    obtain ⟨x,hx,hc⟩ := a e ea
    exact disjoint_left.mp d hx hc
  simpa [e] using avoid_loss A C

theorem small_cover (a : Triple A) (sub : F ⊆ A) (dis : Matching F)
    (large : ∀ M ⊆ A, Matching M → M.card ≤ F.card) (few : (F.card:ℝ) < t) :
    ∃ C, Covers A C ∧ (C.card:ℝ) ≤ 3*t := by
  refine ⟨supp F,?_,?_⟩
  · intro e he
    exact matching_cover sub dis large he (card_pos.mp (by rw [a e he]; decide))
  have k : (supp F).card ≤ F.card*3 := support_bound (fun _ he => a _ (sub he))
  have r : ((supp F).card:ℝ) ≤ F.card*3 := by exact_mod_cast k
  linarith

theorem orientation (a : Triple A) (b : Triple B) (miss : ¬ Hit A B t) :
    (∃ C, Covers A C ∧ (C.card:ℝ) ≤ 3*t) ∨ (∃ C, Covers B C ∧ (C.card:ℝ) ≤ 3*t) := by
  obtain ⟨F,fs,df,fm⟩ := maximum_matching A
  obtain ⟨G,gs,dg,gm⟩ := maximum_matching B
  by_cases f : (F.card:ℝ) < t
  · exact .inl (small_cover a fs df fm f)
  by_cases g : (G.card:ℝ) < t
  · exact .inr (small_cover b gs dg gm g)
  exfalso
  have k := hit_match (by decide : 0 < 3) (fun _ he => a _ (fs he)) (fun _ he => b _ (gs he))
    fs gs df dg (min_le_left F.card G.card) (min_le_right _ _)
  refine miss (k.mono ?_)
  rw [Nat.cast_min]
  exact le_min (le_of_not_gt f) (le_of_not_gt g)

omit [DecidableEq V] in
theorem to_hit {H : Fin 2 → System V} (a : Piece H F) (large : t ≤ F.card) :
    Hit (H 0) (H 1) t := by
  obtain ⟨p,hp⟩ := a 0
  obtain ⟨q,hq⟩ := a 1
  let E : Finset V ↪ Finset V := ⟨_,map_injective p.toEmbedding⟩
  refine ⟨F.map E,?_,p.symm.trans q,?_,by rw [card_map]; exact large⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    exact hp f hf
  intro e he
  obtain ⟨f,hf,rfl⟩ := mem_map.mp he
  change (f.map p.toEmbedding).map (p.symm.trans q).toEmbedding ∈ H 1
  rw [Finset.map_map,show p.toEmbedding.trans (p.symm.trans q).toEmbedding = q.toEmbedding by
    ext a
    simp]
  exact hq _ hf

end
end Ulam.Duo
