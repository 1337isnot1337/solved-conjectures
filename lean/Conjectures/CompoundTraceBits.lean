import Conjectures.CompoundTraceDecision
import Mathlib.Data.Nat.Size

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {k m : Degree I} {b : ℕ}

variable {t : ℕ}

variable {Q : I → I → ℚ}
open Function.Embedding

def digits (Q : I → I → ℚ) :=
  univ.sup fun i => univ.sup fun j => max (Q i j).num.natAbs.size (Q i j).den.size

theorem rational_bounds {x : ℚ} (hx : 0 ≤ x) (hu : x.num.natAbs.size ≤ b)
    (hd : x.den.size ≤ b) :
    (0 < (x:ℝ) → (2 ^ b : ℝ)⁻¹ ≤ x) ∧ (x:ℝ) ≤ 2 ^ b := by
  have hp : (0:ℝ) < x.den := by exact_mod_cast x.den_pos
  have he : (x:ℝ) = (x.num:ℝ) / x.den := by
    exact_mod_cast (Rat.num_div_den x).symm
  have hn : (x.num:ℝ) ≤ 2 ^ b := by
    have hnum := (Nat.size_le.mp hu).le
    have he' := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx)
    have ha : x.num ≤ (2:ℤ) ^ b := by rw [← he']; exact_mod_cast hnum
    exact_mod_cast ha
  constructor
  · intro hh
    have hx' : 0 < x := by exact_mod_cast hh
    have h1 : (1:ℝ) ≤ x.num := by
      exact_mod_cast (show (1:ℤ) ≤ x.num from Rat.num_pos.mpr hx')
    have hden : (x.den:ℝ) ≤ 2 ^ b := by exact_mod_cast (Nat.size_le.mp hd).le
    rw [he,inv_eq_one_div,div_le_div_iff₀ (by positivity) hp,one_mul]
    exact hden.trans (le_mul_of_one_le_left (by positivity) h1)
  have hd1 : (1:ℝ) ≤ x.den := by exact_mod_cast x.den_pos
  rw [he,div_le_iff₀ hp]
  exact hn.trans (le_mul_of_one_le_right (by positivity) hd1)

omit [DecidableEq I] in
theorem binary (h : ∀ i j, 0 ≤ Q i j) : Binary (lift Q) (digits Q) := by
  have hsize (i j : I) :
      max (Q i j).num.natAbs.size (Q i j).den.size ≤ digits Q :=
    le_trans (le_sup (f:=fun j => max (Q i j).num.natAbs.size (Q i j).den.size) (mem_univ j))
      (le_sup (f:=fun i => univ.sup fun j => max (Q i j).num.natAbs.size (Q i j).den.size) (mem_univ i))
  have hr (i j : I) := rational_bounds (h i j) (le_trans (le_max_left _ _) (hsize i j))
    (le_trans (le_max_right _ _) (hsize i j))
  exact ⟨fun i j => (Rat.cast_nonneg (K:=ℝ)).mpr (h i j),
    fun i j => (hr i j).1,fun i j => (hr i j).2⟩

end
end CompoundTrace
