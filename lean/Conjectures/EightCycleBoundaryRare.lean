import Conjectures.EightCycleBoundaryVolume

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {x y z : A} {b c : B} {t D K E F : ℕ} {U : Finset A} {V Y : Finset B}

def crowded (S : A → B → Prop) (U : Finset A) :=
  (active (flip S)).filter fun b => 128 < (links (flip S) b ∩ U).card

theorem sparse_high (s : Sparse S t) (size : (active (flip S)).card ≤ t^68) :
    (large S 128).card ≤ (active (flip S)).card := by
  have upper : (rect S (large S 128) (active (flip S))).card ≤
      64*((large S 128).card+(active (flip S)).card) := s _ _ size
  have lower : (large S 128).card * 128 ≤ (rect S (large S 128) (active (flip S))).card := by
    rw [rect_card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    rw [inter_eq_left.mpr (links_active S x)]
    exact (mem_filter.mp hx).2.le
  omega

theorem sparse_crowded (s : Sparse (flip S) t) (sz : U.card ≤ t^68) :
    (crowded S U).card ≤ U.card := by
  have upper : (rect (flip S) (crowded S U) U).card ≤
      64*((crowded S U).card+U.card) := s _ _ sz
  have lower : (crowded S U).card * 128 ≤ (rect (flip S) (crowded S U) U).card := by
    rw [rect_card,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hb => (mem_filter.mp hb).2.le
  omega

def heavy (S : A → B → Prop) (t : ℕ) := large S (t^28)
def marked (S : A → B → Prop) (t : ℕ) :=
  large (flip S) (t^12) ∪ crowded S (heavy S t)

theorem marked_size (ht : 2 ≤ t) (s : Sparse (flip S) t) (edges : (arcs S).card ≤ t^69) :
    (marked S t).card ≤ t^60 := by
  have p : 0 < t := by omega
  have a : (heavy S t).card ≤ t^41 := large_power (p:=28) (q:=41) ht edges
  have b : (large (flip S) (t^12)).card ≤ t^57 :=
    large_power (p:=12) (q:=57) ht (by rw [arcs_dual]; exact edges)
  have c := sparse_crowded s (a.trans (Nat.pow_le_pow_right p (show 41 ≤ 68 by decide)))
  have d : t^41 ≤ t^57 := Nat.pow_le_pow_right p (by decide)
  have e : 2*t^57 ≤ t^60 := by
    calc
      _ ≤ t*t^57 := Nat.mul_le_mul_right _ ht
      _ = t^58 := (pow_succ' t 57).symm
      _ ≤ _ := Nat.pow_le_pow_right p (by decide)
  exact (card_union_le _ _).trans (by omega)

end
end EightCycle.Boundary
