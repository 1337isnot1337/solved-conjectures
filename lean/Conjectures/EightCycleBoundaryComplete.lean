import Conjectures.EightCycleBoundaryPairs

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {x y z : A} {b c : B} {t D K E F : ℕ} {U : Finset A} {V Y : Finset B}

/-- Fixing a single light vertex suffices. A four-edge path with a low
middle vertex gives a bounded set of targets. In the remaining cases
the two high middle vertices admit the target as their own middle. -/
theorem light_card (ht : 2 ≤ t) (m : Middles R t K)
    (sub : ∀ ⦃x b⦄, S x b → R x b) (g : Coherent S) :
    (light S t).card ≤ (256+K*128^4)*t^64 := by
  rcases (light S t).eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he,card_empty]; exact Nat.zero_le _
  have p : 0 < t := by omega
  have lo := (low_count hx).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (show 52 ≤ 64 by decide)))
  have hi := (near_light hx).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (show 12 ≤ 64 by decide)))
  have le := (card_le_card (light_cover g hx)).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hi lo)) (via_count m sub hx)))
  exact le.trans_eq (by ring)

def limit (K E F : ℕ) := 128*(2*(F+E)+4*(256+K*128^4))

theorem oriented (d : Degrees R t D) (d' : Degrees (flip R) t D)
    (s : Sparse R t) (s' : Sparse (flip R) t) (m : Middles R t K) (h : Hits R t E F)
    (ht : 2 ≤ t) (he : 128*(1+128*D) ≤ E) (hf : 128*(E+1)*(F+1) ≤ t)
    (sub : ∀ ⦃x b⦄, S x b → R x b) (g : Closed S) (coh : Coherent S)
    (order : (active (flip S)).card ≤ (active S).card)
    (size : (active (flip S)).card ≤ t^68) : (arcs S).card ≤ limit K E F*t^64 := by
  have ps := s.sub sub
  have ps' := s'.sub (dual_sub sub)
  have pd : Degrees S t D := fun x => (degree_sub sub x).trans (d x)
  have pd' : Degrees (flip S) t D := fun x => (degree_sub (dual_sub sub) x).trans (d' x)
  have few := side_bound (by omega) he g pd pd' ps order size
  have e := edge_bound ps order size
  have rough := arc_mass ht hf h sub g few e
  have gap := lost ht ps ps' h sub g size few rough
  have bound := light_card ht m sub coh
  refine e.trans ?_
  unfold limit
  rw [mul_assoc 128]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (256+K*128^4)*t^64 + (E+F)*t^64 := gap.trans (Nat.add_le_add bound le_rfl)
    _ = ((256+K*128^4)+(E+F))*t^64 := (add_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end
end EightCycle.Boundary
