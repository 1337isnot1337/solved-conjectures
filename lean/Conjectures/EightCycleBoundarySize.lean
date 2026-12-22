import Conjectures.EightCycleBoundarySpread

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {x y z : A} {b c : B} {t D K E F : ℕ} {U : Finset A} {V Y : Finset B}

theorem edge_bound (s : Sparse S t) (order : (active (flip S)).card ≤ (active S).card)
    (size : (active (flip S)).card ≤ t^68) : (arcs S).card ≤ 128*(active S).card := by
  have h : (rect S (active S) (active (flip S))).card ≤
      64*((active S).card+(active (flip S)).card) := s _ _ size
  rw [active_rect] at h
  omega

theorem side_bound (ht : 1 ≤ t) (he : 128*(1+128*D) ≤ E)
    (g : Closed S) (d : Degrees S t D) (d' : Degrees (flip S) t D) (s : Sparse S t)
    (order : (active (flip S)).card ≤ (active S).card)
    (size : (active (flip S)).card ≤ t^68) : (active (flip S)).card ≤ E*t^64 := by
  have h := (opposite_count g).trans
    (Nat.add_le_add le_rfl (weighted_bound d d' s size))
  have m := edge_bound s order size
  have p : 1 ≤ t^64 := Nat.succ_le_of_lt (pow_pos (show 0 < t from ht) _)
  by_cases a : 0 < (active S).card
  swap
  · omega
  apply Nat.le_of_mul_le_mul_left _ a
  refine h.trans ?_
  calc
    _ = (arcs S).card * (1+128*(D*t^64)) := by ring
    _ ≤ 128*(active S).card * ((1+128*D)*t^64) := by
      apply Nat.mul_le_mul m
      rw [add_mul,one_mul,mul_assoc]
      exact Nat.add_le_add p le_rfl
    _ = (active S).card * (128*(1+128*D)*t^64) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)

end
end EightCycle.Boundary
