import Conjectures.CageShiftResult
import Conjectures.MooreGapBound

namespace MooreGap.Cage.Shift
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d r j : ℕ} {x y : V} {D : Matrix V V ℝ}

def sphere (G : SimpleGraph V) (j : ℕ) (x : V) := univ.filter (Segment G j x)

theorem sphere_count (hg : Long G r) (le : j ≤ r) (x : V) :
    (sphere G j x).card = ∑ y, Walk.count G j x y := by
  calc
    _ = ∑ y, (if Segment G j x y then 1 else 0 : ℕ) := by simp [sphere]
    _ = _ := by
      apply sum_congr rfl
      intro y _
      have a : Walk.count G j x y ≤ 1 := by
        apply card_le_one.mpr
        intro p hp q hq
        obtain ⟨lp,rp⟩ := Walk.mem_paths.mp hp
        obtain ⟨lq,rq⟩ := Walk.mem_paths.mp hq
        exact hg.unique (lp.trans_le le) (lq.trans_le le) rp rq
      have b : Segment G j x y ↔ 0 < Walk.count G j x y := by
        rw [Walk.count,card_pos]
        exact ⟨fun ⟨p,l,rp⟩ => ⟨p,Walk.mem_paths.mpr ⟨l,rp⟩⟩,
          fun ⟨p,hp⟩ => ⟨p,Walk.mem_paths.mp hp⟩⟩
      simp only [b]
      split <;> omega

theorem sphere_size (hg : Long G r) (reg : G.IsRegularOfDegree d)
    (le : j+1 ≤ r) (x : V) : (sphere G (j+1) x).card = d * (d-1)^j := by
  rw [sphere_count hg le]
  have ub := EvenWalk.count_max (d:=d) (fun u => (reg u).le) j x
  have lb := EvenWalk.count_min (d:=d) (fun u => (reg u).ge) j x
  rw [reg x] at ub lb
  exact ub.antisymm lb

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem row_mass (rad : Radial G D j x) (seg : Segment G j x y) :
    ((sphere G j x).card:ℝ) * |D x y| ≤ ∑ z, |D x z| := by
  calc
    _ = ∑ _z ∈ sphere G j x, |D x y| := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ z ∈ sphere G j x, |D x z| :=
      sum_congr rfl fun z hz => congrArg abs (rad y z seg (mem_filter.mp hz).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)

theorem radial_zero (hg : Long G r) (reg : G.IsRegularOfDegree d)
    (integ : ∀ x y, ∃ n : ℤ, D x y = n) {M : ℝ} (rows : ∀ x, ∑ y, |D x y| ≤ M)
    (le : j+1 ≤ r) (large : M < (d:ℝ) * (↑(d-1:ℕ) : ℝ)^j)
    (rad : Radial G D (j+1) x) (seg : Segment G (j+1) x y) : D x y = 0 := by
  by_contra ne
  obtain ⟨n,eq⟩ := integ x y
  have low : 1 ≤ |D x y| := by
    rw [eq] at ne ⊢
    have nz : n ≠ 0 := by exact_mod_cast ne
    exact_mod_cast Int.one_le_abs nz
  have h := (row_mass rad seg).trans (rows x)
  rw [sphere_size hg reg le,Nat.cast_mul,Nat.cast_pow] at h
  exact large.not_ge ((le_mul_of_one_le_right (by positivity) low).trans h)
end
end MooreGap.Cage.Shift
