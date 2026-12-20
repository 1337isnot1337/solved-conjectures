import Conjectures.FourierEdgesCut

/-! Maximizing the edge count minus a charge per retained vertex gives
both the minimum degree and the total mass required for the walk. -/

namespace FourierDim.Edges
open Finset
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {S X : Finset G} {s : ℝ}

structure Core (S : Finset G) (s : ℝ) (X : Finset G) : Prop where
  pos : 0 < s
  sub : X ⊆ S
  total : 0.00005*s^2 ≤ ((cut S s X).card:ℝ)
  lower : ∀ u ∈ X, 0.000025*s ≤ ((row (cut S s X) u).card:ℝ)

theorem Core.mass (h : Core S s X) : 0 < ((cut S s X).card:ℝ) := by
  have := h.pos
  exact lt_of_lt_of_le (by positivity) h.total

theorem Core.nonempty (h : Core S s X) : X.Nonempty := by
  obtain ⟨e,he⟩ := card_pos.mp (Nat.cast_pos.mp h.mass)
  exact ⟨e.1,(mem_cut.mp he).2.1⟩

theorem Core.degree (h : Core S s X) (u : ↥X) :
    0 < ((row (cut S s X) u.val).card:ℝ) := by
  have := h.pos
  exact lt_of_lt_of_le (by positivity) (h.lower _ u.property)

theorem prune [Module (ZMod 2) G] (pos : 0 < s) (size : (S.card:ℝ) = s)
    (many : 0.0001*s^2 ≤ (edges S s).card) : ∃ X, Core S s X := by
  let score (X : Finset G) := ((cut S s X).card:ℝ)-0.00005*s*X.card
  obtain ⟨X,hX,best⟩ := exists_max_image S.powerset score ⟨S,mem_powerset.mpr (Subset.refl _)⟩
  have sub := mem_powerset.mp hX
  refine ⟨X,pos,sub,?_,?_⟩
  · have maxS := best S (mem_powerset.mpr (Subset.refl _))
    dsimp [score] at maxS
    rw [cut_full,size] at maxS
    have pay : 0 ≤ 0.00005*s*X.card := by positivity
    linarith
  intro u hu
  have del := best (X.erase u) (mem_powerset.mpr (Subset.trans (erase_subset _ _) sub))
  dsimp [score] at del
  rw [card_erase_of_mem hu,Nat.cast_sub (card_pos.mpr ⟨u,hu⟩),Nat.cast_one] at del
  have loss : ((cut S s X).card:ℝ) ≤ (cut S s (X.erase u)).card + 2*((row (cut S s X) u).card:ℝ) :=
    by exact_mod_cast cut_delete S X s u
  linarith

end
end FourierDim.Edges
