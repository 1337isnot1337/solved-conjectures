import Conjectures.JointWordRareSlot

/-! A tiny sampled slot has a substantial probability of being
missed by an additional independent sample. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {k n m : ℕ} {M : ℝ} {x : ℕ → ℝ}

def cutoff (L : ℕ) := 1 / ((↑(2*L : ℕ) : ℝ)+1)

theorem cutoff_pos (L : ℕ) : 0 < cutoff L := by unfold cutoff; positivity

theorem miss_lower {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (L : ℕ) :
    1 - (L : ℝ) * u ≤ (1-u)^L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ,Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu.2))
    nlinarith only [mul_nonneg (Nat.cast_nonneg L : 0 ≤ (L : ℝ)) (sq_nonneg u)]

theorem tiny_probe (hx : GoodMass x) (L : ℕ) {w : Fin n → ℕ}
    (hs : ∃ i, x (w i) < cutoff L) : 1 ≤ 2 * missTotal L x w := by
  obtain ⟨i,hi⟩ := hs
  have hn : (1 - x (w i))^L ≤ missTotal L x w :=
    single_le_sum (f := fun j => (1 - x (w j))^L)
      (fun _ _ => (miss_range hx _ _).1) (mem_univ i)
  have hh := miss_lower (u := x (w i)) ⟨hx.1 _,part_bound hx.1 hx.2 _⟩ L
  unfold cutoff at hi
  push_cast at hi
  have hd := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * L + 1)).mp hi
  linarith only [hh,hd,hx.1 (w i),hn]

def sampleCost (M : ℝ) (k L : ℕ) (x : ℕ → ℝ) (w : Fin n → ℕ) :=
  2 * M * ticket (Few k (relationOf w)) + 4 * M * missTotal L x w

theorem sampleCost_bound (hx : GoodMass x) (hM : 0 ≤ M) (k L : ℕ) (w : Fin n → ℕ) :
    |sampleCost M k L x w| ≤ 2 * M + 4 * M * n := by
  unfold sampleCost
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (4*M),abs_of_nonneg (by positivity : 0 ≤ 2 * M),
    abs_of_nonneg (by positivity : 0 ≤ 4 * M)]
  exact add_le_add (mul_le_of_le_one_right (by positivity) (ticket_abs _))
    (mul_le_mul_of_nonneg_left (by simpa only [mul_one] using missTotal_abs hx L w) (by positivity))

end
end FerayNonpower.Joint
