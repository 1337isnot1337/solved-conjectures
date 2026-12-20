import Conjectures.FourierEnergyEdges

/-! An edge in a sample identifies its center with a second point
modulo the span of the sampled frequencies. -/

namespace FourierDim.Energy
open Finset Module Circuits
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def seen (S : Finset G) (a : G) (ω : G → Bool) :=
  ∃ e ∈ R S a, ω e.1 = true ∧ ω e.2 = true

variable [Module (ZMod 2) G] {S T : Finset G} {a : G} {ω : G → Bool} {A : ℝ}

theorem companion (ha : a ∈ S) (h : seen S a ω) :
    a ∈ collided S (Submodule.span (ZMod 2) (sample S ω : Set G)) := by
  let D := Submodule.span (ZMod 2) (sample S ω : Set G)
  obtain ⟨⟨x,y⟩,edge,hx,hy⟩ := h
  obtain ⟨xs,ys,ne,sum⟩ := mem_R.mp edge
  have zero (v) (s : v ∈ S.erase a) (m : ω v = true) : D.mkQ v = 0 :=
    (Submodule.Quotient.mk_eq_zero D).mpr (Submodule.subset_span
      (show v ∈ (sample S ω : Set G) from mem_filter.mpr ⟨mem_of_mem_erase s,m⟩))
  refine mem_filter.mpr ⟨ha,a+x+y,sum,?_,?_⟩
  · intro e
    apply ne
    apply add_left_cancel (a:=a)
    exact (Pairs.flip (a+x) y).symm.trans (congrArg (· + y) e)
  change D.mkQ (a+x+y) = D.mkQ a
  rw [map_add,map_add,zero x xs hx,zero y ys hy,add_zero,add_zero]

theorem Gain.seen_bound (h : Gain S A) (pos : 0 ≤ A) (sub : T ⊆ S) (ω : G → Bool) :
    ((T.filter fun a => seen S a ω).card:ℝ) ≤ 2*A*(sample S ω).card := by
  let D := Submodule.span (ZMod 2) (sample S ω : Set G)
  have incl : T.filter (fun a => seen S a ω) ⊆ collided S D := by
    intro a ok
    exact companion (sub (mem_filter.mp ok).1) (mem_filter.mp ok).2
  exact ((Nat.cast_le.mpr (card_le_card incl)).trans (h.collisions D)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (finrank_span_finset_le_card (sample S ω)))
      (by positivity))

end
end FourierDim.Energy
