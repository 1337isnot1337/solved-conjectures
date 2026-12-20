import Conjectures.EightCycleBoundaryCover
import Conjectures.EightCycleBoundarySize

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {x y z : A} {b c : B} {t D K E F : ℕ} {U : Finset A} {V Y : Finset B}

theorem arc_mass (ht : 2 ≤ t) (hf : 128*(E+1)*(F+1) ≤ t)
    (hitBound : Hits R t E F) (sub : ∀ ⦃x b⦄, S x b → R x b) (g : Closed S)
    (few : (active (flip S)).card ≤ E*t^64) (edges : (arcs S).card ≤ 128*(active S).card) :
    (arcs S).card ≤ t^69 := by
  have pt : 0 < t := by omega
  have pos : 0 < t^60 := by positivity
  have h := cover_small S pos (fun _ => touched_few hitBound sub g few) (active (flip S))
  have eq : touched S (active (flip S)) = active S := by
    ext x
    rw [mem_touched,active_iff]
    exact ⟨fun ⟨b,_,e⟩ => ⟨b,e⟩,fun ⟨b,e⟩ => ⟨b,right_live e,e⟩⟩
  rw [eq] at h
  have p : t^60 ≤ t^64 := Nat.pow_le_pow_right pt (by decide)
  have le : 128*(E+1)*F ≤ t :=
    (Nat.mul_le_mul_left _ (Nat.le_succ F)).trans hf
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ 128*((active S).card*t^60) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ edges
    _ ≤ 128*((E*t^64+t^64)*(F*t^64)) := by
      exact Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ (Nat.add_le_add few p)))
    _ = (128*(E+1)*F) * (t^64*t^64) := by ring
    _ ≤ t * (t^64*t^64) := Nat.mul_le_mul_right _ le
    _ = _ := by ring

def large (S : A → B → Prop) (k : ℕ) := (active S).filter fun x => k < (links S x).card

theorem large_card (S : A → B → Prop) (k : ℕ) :
    (large S k).card*k ≤ (arcs S).card := by
  rw [← smul_eq_mul,← sum_const]
  exact (sum_le_sum (fun _ hx => (mem_filter.mp hx).2.le)).trans (sum_links_le S _)

theorem large_power {p q : ℕ} (ht : 2 ≤ t) (edges : (arcs S).card ≤ t^(p+q)) :
    (large S (t^p)).card ≤ t^q := by
  have hp : 0 < t := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t^p by positivity)
  rw [mul_comm (t^q),← pow_add]
  exact (large_card S _).trans edges

end
end EightCycle.Boundary
