import Conjectures.FourierEdgesCore

/-! The degree-weighted vertex law and detailed balance under reversal. -/

namespace FourierDim.Edges
open Finset Info
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {S X : Finset G} {s : ℝ}

def vertex (S : Finset G) (s : ℝ) (u : ↥X) :=
  ((row (cut S s X) u.val).card:ℝ) / (cut S s X).card

theorem Core.vertex_law (h : Core S s X) : Law (vertex (X:=X) S s) := by
  refine ⟨fun _ => div_nonneg (by positivity) h.mass.le,?_⟩
  have maps : ∀ e ∈ cut S s X, e.1 ∈ X := fun _ he => (mem_cut.mp he).2.1
  have split : ∑ u ∈ X, (row (cut S s X) u).card = (cut S s X).card := by
    simpa [row] using sum_fiberwise_of_maps_to maps (fun _ : Quad G => (1:ℕ))
  unfold vertex
  simp only [div_eq_mul_inv]
  rw [← sum_mul,← Nat.cast_sum,univ_eq_attach]
  rw [sum_attach X (fun u => (row (cut S s X) u).card),split,mul_inv_cancel₀ h.mass.ne']

variable [Module (ZMod 2) G]

theorem opposite (S X : Finset G) (s : ℝ) (u v : G) :
    ((row (cut S s X) u).filter fun e => e.2.1 = v).card ≤
    ((row (cut S s X) v).filter fun e => e.2.1 = u).card := by
  refine card_le_card_of_injOn turn ?_ turn_twice.injective.injOn
  intro e he
  obtain ⟨hr,hv⟩ := mem_filter.mp he
  obtain ⟨hc,hu⟩ := mem_row.mp hr
  exact mem_filter.mpr ⟨mem_row.mpr ⟨cut_turn hc,hv⟩,hu⟩

variable [Fintype G]

theorem Core.balance (h : Core S s X) (u v : ↥X) :
    vertex S s u * push (uniform (row (cut S s X) u.val)) (target S s u) v =
    vertex S s v * push (uniform (row (cut S s X) v.val)) (target S s v) u := by
  rw [target_push,target_push,le_antisymm (opposite S X s u.val v.val)
      (opposite S X s v.val u.val)]
  unfold vertex
  have hu := h.degree u
  have hv := h.degree v
  have hh := h.mass
  field_simp

theorem Core.stationary (h : Core S s X) :
    mix (vertex (X:=X) S s) (fun u => push (uniform (row (cut S s X) u.val)) (target S s u))
      = vertex S s := by
  funext v
  unfold mix
  simp only [h.balance _ v,← mul_sum,((uniform_law (h.degree v)).push_law (target S s v)).mass,
    mul_one]

end
end FourierDim.Edges
