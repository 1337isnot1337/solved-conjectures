import Conjectures.UlamOddHighGain
import Conjectures.UlamOddHighScales

/-! When there are enough petals the matching bound already pays for a full piece. Otherwise the relative parameter lies in the polylogarithmic interval allowed by alignment. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {n m d r j k i h b : ℕ} {A B J : System (Fin n)}
  {S T I U : Finset (Fin n)} {x : Fin n} {t z C N : ℝ}

open Align
variable (s : Level d n t)
include s

theorem large_payment (fee : 2*tariff d C ≤ Real.log n) (pc : 0 < C)
    (pb : 0 < b) (low : h ≤ height n t)
    (many : b = height n t ∨ (Real.log n)^(d+2) ≤ b) :
    (h:ℝ)/b ≤ max 1 (t/((Real.log n)^d*tariff d C)) := by
  have pl := s.pl
  have ht := s.pt
  have pf := tariff_pos d pc
  rcases many with all | big
  · exact (div_le_one_of_le₀ (by exact_mod_cast (low.trans_eq all.symm)) (by positivity)).trans
      (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have up : (h:ℝ) ≤ 2*t*Real.log n := ((Nat.cast_le.mpr low)).trans s.upper
  calc
    _ ≤ (2*t*Real.log n)*((Real.log n)^d*tariff d C) := by gcongr
    _ = t*(Real.log n)^d*Real.log n*(2*tariff d C) := by ring
    _ ≤ t*(Real.log n)^d*Real.log n*Real.log n := by gcongr
    _ = t*(Real.log n)^(d+2) := by rw [pow_add]; ring
    _ ≤ _ := by gcongr

theorem relative_limit (sz : j ≤ (d*b)^d) (few : (b:ℝ) ≤ (Real.log n)^(d+2)) :
    (j:ℝ) ≤ (Real.log n)^(width d) := by
  have dim : (d:ℝ) ≤ Real.log n := by
    refine le_trans ?_ s.ar
    exact_mod_cast (by unfold arity; omega : d ≤ arity d)
  have pl := s.pl
  calc
    _ ≤ ((d:ℝ)*b)^d := by exact_mod_cast sz
    _ ≤ (Real.log n*(Real.log n)^(d+2))^d := by gcongr
    _ = (Real.log n)^(width d) := by rw [← pow_succ',← pow_mul,width,mul_comm (d+3)]

end
end Ulam.Odd.High
