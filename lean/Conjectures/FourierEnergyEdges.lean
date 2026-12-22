import Conjectures.FourierEnergyCount
import Conjectures.FourierEnergyGain

/-! The one-dimensional instance of the gain bound controls each
nonzero difference multiplicity and hence every degree. -/

namespace FourierDim.Energy
open Finset Module
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Module (ZMod 2) G]
variable {S : Finset G} {a d : G} {A : ℝ}

theorem Gain.multiplicity (h : Gain S A) (pos : 0 ≤ A) (hd : d ≠ 0) :
    (r S d:ℝ) ≤ 2*A := by
  let T : Finset G := {d}
  let D := Submodule.span (ZMod 2) (T : Set G)
  have inj : D.mkQ d = 0 := (Submodule.Quotient.mk_eq_zero D).mpr
    (Submodule.subset_span (show d ∈ (T : Set G) from mem_singleton_self _))
  have sub : S.filter (fun x => x+d ∈ S) ⊆ collided S D := by
    intro x hx
    obtain ⟨sx,inS⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨sx,x+d,inS,?_,by rw [map_add,inj,add_zero]⟩
    exact fun e => hd (add_left_cancel (e.trans (add_zero x).symm))
  have rank : finrank (ZMod 2) D ≤ 1 :=
    (finrank_span_finset_le_card T).trans_eq (card_singleton _)
  apply ((Nat.cast_le.mpr (card_le_card sub)).trans (h.collisions D)).trans
  exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast rank)

theorem Gain.cap (h : Gain S A) (pos : 0 ≤ A) (ha : a ∈ S) (x : G) :
    (((R S a).filter fun e => e.1 = x).card:ℝ) ≤ 2*A := by
  apply edge_cap ha (by positivity) _ x
  intro y hy
  apply h.multiplicity pos
  intro eq
  exact (mem_erase.mp hy).1 (add_left_cancel (eq.trans (Pairs.twice a).symm))

end
end FourierDim.Energy
