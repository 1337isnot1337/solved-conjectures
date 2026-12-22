import Conjectures.Asides.Xkcd2529Totals
import Mathlib.Tactic.NormNum

/-! # Exact answers for the drawing and the three-step check -/

namespace MarbleWalk

theorem C_below_two {N k h : ℕ} (hN : 0 < N) (hk : 2 ≤ k) (hh : h < 2) :
    C N k h = 0 := by
  rw [C_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw
  exact (hh.trans_le (two_le_maximum hN hk (mem_space.mp hw))).not_ge

theorem C_complement (N k h : ℕ) :
    C N k h + ((space (N*k)).filter fun w => h + 1 ≤ maximum N k w).card = (space (N*k)).card := by
  rw [C_eq, ← Finset.card_filter_add_card_filter_not (s := space (N*k))
    (fun w => maximum N k w ≤ h)]
  congr 2
  exact Finset.filter_congr fun _ _ => by omega

private theorem four_counts {N : ℕ} (hN : 0 < N)
    (hs : (space (N*4)).card = 17245332)
    (ht : ((space (N*4)).filter fun w => 3 ≤ maximum N 4 w).card = 5573860)
    (hq : ((space (N*4)).filter fun w => 4 ≤ maximum N 4 w).card = 240500) :
    count N 4 2 = 11671472 ∧ count N 4 3 = 5333360 ∧ count N 4 4 = 240500 ∧
    mean N 4 = 1119584 / 479037 := by
  have h₀ := C_below_two (k := 4) (h := 0) hN (by decide) (by decide)
  have h₁ := C_below_two (k := 4) (h := 1) hN (by decide) (by decide)
  have h₂ : C N 4 2 = 11671472 := by
    have e := C_complement N 4 2
    rw [ht, hs] at e
    omega
  have h₃ : C N 4 3 = 17004832 := by
    have e := C_complement N 4 3
    rw [hq, hs] at e
    omega
  have h₄ := (C_total N 4).trans hs
  rw [count_eq N 4 1, count_eq N 4 2, count_eq N 4 3, mean_formula]
  norm_num [Finset.sum_range_succ, h₀, h₁, h₂, h₃, h₄]

/-- The full histogram and reduced mean for N = K = 4. -/
theorem illustrated :
    (space 16).card = 17245332 ∧
    count 4 4 2 = 11671472 ∧ count 4 4 3 = 5333360 ∧ count 4 4 4 = 240500 ∧
    mean 4 4 = 1119584 / 479037 :=
  ⟨Example.unpacked.1, four_counts (N := 4) (by decide) Example.unpacked.1
    Example.unpacked.2.1 Example.unpacked.2.2⟩

/-- In the path drawn in the comic, marks 1, 3 and 4 lie on y = 3x - 4. -/
def drawing : Path := [(0,-4),(0,-3),(0,-2),(0,-1),(1,-1),(1,-2),(2,-2),(2,-1),
  (3,-1),(3,0),(3,1),(2,1),(2,2),(1,2),(1,1),(0,1),origin]

theorem drawing_check : SAW 16 drawing ∧
    marks 4 4 drawing = [(0,-4),(1,-1),(3,-1),(2,2)] ∧
    maximum 4 4 drawing = 3 := by
  refine ⟨?_, rfl, ?_⟩
  · simp [SAW, drawing, FromOrigin, Adj, origin]
  · decide +kernel

theorem three_steps : mean 1 3 = 7 / 3 := by
  have hs : C 1 3 3 = 36 := by decide +kernel
  have hp : C 1 3 2 = 24 := by decide +kernel
  rw [mean_formula]
  have h₀ := C_below_two (N := 1) (k := 3) (h := 0) (by decide) (by decide) (by decide)
  have h₁ := C_below_two (N := 1) (k := 3) (h := 1) (by decide) (by decide) (by decide)
  norm_num [Finset.sum_range_succ, hs, hp, h₀, h₁]

end MarbleWalk
