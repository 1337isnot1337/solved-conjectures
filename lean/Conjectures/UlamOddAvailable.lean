import Conjectures.UlamOddCount
import Conjectures.UlamOddRate

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

open Duo
variable [DecidableEq V]

theorem choices (a : Uniform (arity d) A) (b : Uniform (arity d) B) (no : ¬ Hit A B h) :
    (sizes A (arity d) h).card + (sizes B (arity d) h).card ≤ arity d := by
  have dis : Disjoint (sizes A (arity d) h) (sizes B (arity d) h) :=
    disjoint_left.mpr fun _ x y => no (share a b x y)
  rw [← card_union_of_disjoint dis]
  exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans
    (card_range _).le

theorem basic (hn : 0 < n) (hm : 0 < m) {H : Fin 2 → System (Fin n)}
    (a : Inputs d H m) :
    Hit (H 0) (H 1) ⌈scale d n m/(arity d:ℝ)⌉₊ := by
  let r := arity d
  let t := scale d n m
  let h := ⌈t/(r:ℝ)⌉₊
  have pos : (0:ℝ) < r := by unfold r arity; positivity
  have lt : ((r * (h-1) : ℕ):ℝ) < t := by
    have p : 0 < t/(r:ℝ) := div_pos (scale_pos hn hm d) pos
    have l : 0 < h := Nat.ceil_pos.mpr p
    rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ h from l),Nat.cast_one,mul_comm,
      ← lt_div_iff₀ pos]
    exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one p.le)
  have small : (n:ℝ)^d * ((r * (h-1) : ℕ):ℝ)^(d+1) < (m:ℝ) := by
    rw [← scale_pow hn d m]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lt (by positivity) (by omega)) (by positivity)
  have many (i : Fin 2) : d < (sizes (H i) r h).card := by
    by_contra! low
    have bound := few_sizes (a i).1 low
    rw [Fintype.card_fin,(a i).2] at bound
    exact small.not_ge (by exact_mod_cast bound)
  by_contra miss
  have ub : (sizes (H 0) r h).card + (sizes (H 1) r h).card ≤ 2*d+1 :=
    choices (a 0).1 (a 1).1 miss
  have i := many 0
  have j := many 1
  omega

theorem linear (d : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {m : ℕ} {H : Fin 2 → System (Fin n)}, Inputs d H m → 0 < m →
      ∃ F, Piece H F ∧ c*scale d n m ≤ F.card := by
  refine ⟨1/(arity d:ℝ),by unfold arity; positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn m H a hm
  obtain ⟨F,f,g⟩ := (basic hn hm a).piece
  refine ⟨F,f,le_trans ?_ g⟩
  rw [one_div,inv_mul_eq_div]
  exact Nat.le_ceil _

end
end Ulam.Odd
