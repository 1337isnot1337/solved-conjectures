import Conjectures.Asides.Xkcd2529Deviation

/-! # A finite drift calculation for a cone boundary

Above the threshold the two reflected horizontal displacements cancel.
Only the thin band about the threshold and long irreducible pieces can
pay for time spent far outside the cone.
-/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

def hit (back d : Bool) (s : ℕ) (w : Path) := bit ((s:ℤ) < dev back d w)
def spill (back d : Bool) (s R : ℕ) (w : Path) : ℝ :=
  ↑(max 0 (dev back d w - (s:ℤ) - 2*R))

def gain (back d : Bool) (s R : ℕ) (w : Path) : ℝ :=
  2*R * (hit back d s w - hit back d (s+4*R) w) - hit back d (s+4*R) w

def pairCost (back d : Bool) (s R : ℕ) (a b : Path) :=
  (spill back d s R (combine back a b) +
    spill back d s R (combine back (a.map flipX) b))/2

variable {a b : Path} {n R : ℕ}

theorem spill_nonneg (back d : Bool) (s R : ℕ) (w : Path) : 0 ≤ spill back d s R w := by
  unfold spill
  positivity

theorem spill_nil (back d : Bool) (s R : ℕ) : spill back d s R [origin] = 0 := by
  rw [spill,dev_nil,max_eq_left (by omega : (0:ℤ) - s - 2*R ≤ 0), Int.cast_zero]

theorem long_drift (ha : Valid a) (hb : Valid b) (back d : Bool) (s R : ℕ) :
    spill back d s R (combine back a b) ≤ spill back d s R b + 2*len a := by
  have e := dev_combine ha hb back d
  have := slope_abs ha d ha.walk.has_tip
  unfold spill
  norm_cast
  omega

theorem long_pair (ha : Valid a) (hb : Valid b) (back d : Bool) (s R : ℕ) :
    pairCost back d s R a b ≤ spill back d s R b + 2*len a := by
  have h := long_drift (flipX_sym.walk ha) hb back d s R
  rw [len_map] at h
  unfold pairCost
  linarith [long_drift ha hb back d s R]

theorem short_pair (ha : Atom a) (hb : Valid b) (hl : len a ≤ R) (back d : Bool) (s : ℕ) :
    pairCost back d s R a b ≤ spill back d s R b + gain back d s R b := by
  have h := dev_combine ha.1.1 hb back d
  have h' := dev_combine (flipX_sym.walk ha.1.1) hb back d
  have h₁ := slope_abs ha.1.1 d ha.1.1.walk.has_tip
  have h₂ := slope_abs (flipX_sym.walk ha.1.1) d (flipX_sym.walk ha.1.1).walk.has_tip
  rw [len_map] at h' h₂
  by_cases hi : (↑(s+4*R:ℕ):ℤ) < dev back d b
  · have lo : (s:ℤ) < dev back d b := by omega
    simp only [gain,hit,bit_true hi,bit_true lo,sub_self,mul_zero,zero_sub]
    have h₃ := slope_pair ha d
    unfold pairCost spill
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),← sub_eq_add_neg]
    norm_cast
    omega
  by_cases lo : (s:ℤ) < dev back d b
  · simp only [gain,hit,bit_false hi,bit_true lo,sub_zero,mul_one]
    exact (long_pair ha.1.1 hb back d s R).trans (by gcongr)
  simp only [gain,hit,bit_false hi,bit_false lo,sub_zero,mul_zero,add_zero]
  unfold pairCost spill
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  norm_cast
  omega

end
end MarbleWalk.Bridges
