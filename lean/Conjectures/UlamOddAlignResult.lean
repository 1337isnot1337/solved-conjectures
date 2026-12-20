import Conjectures.UlamOddAlignAverage
import Conjectures.UlamOddAlignPay
import Conjectures.UlamOddAlignSplit
import Conjectures.UlamOddAlignTrim
import Conjectures.UlamOddAlignOutput
import Conjectures.UlamOddHeavyConcentrated
import Conjectures.UlamOddGreedyComplete

namespace Ulam.Odd.Align
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {d n K : ℕ} {C t z N E : ℝ}
    {Q R : System (Fin n)} {l : Finset (Fin n) → Finset (Fin n)} {U : Finset (Fin n)}

theorem regular (s : Scale d K n C t z N) (a : Source d C t Q)
    (r : Spread d n C t z N E R U l) :
    Embed.Found Q R l (amount d n C t z/4^(d+1)) := by
  have nn : NeZero n := ⟨Nat.ne_of_gt (by exact_mod_cast s.npos)⟩
  obtain ⟨Y,F,T,rows⟩ := rows_exist a s
  obtain ⟨f,J,sub,good,mass⟩ := good_rows r s rows
  obtain ⟨P,g,put,b⟩ := greedy s rows r sub good
  refine (put.output_bound a.uniform r.uniform).mono (Subset.refl _) (Subset.refl _)
    (div_le_div_of_nonneg_right ?_ (by positivity))
  refine le_trans ?_ (Nat.cast_le.mpr b)
  rw [Nat.cast_min]
  exact le_min (amount_height s) (amount_quota s J F mass)

/-- A single permutation simultaneously realizes a large family of labeled edges. -/
theorem align (hd : 2 ≤ d) : Lemma d := by
  intro K C hc
  have p := ηpos d hc
  have cp : 0 < C := zero_lt_one.trans_le hc
  refine ⟨η d C/(8*C*4^(d+1)),by positivity,?_⟩
  filter_upwards [split_scale hd K hc] with n hs
  intro t z ht lo hi Q R l a r
  have s := hs ht lo hi
  rw [amount_eq]
  rcases split s r with heavy|⟨R',U,spread,sub⟩
  · obtain ⟨j,hj,hj',F,hF,mass,marked⟩ := heavy
    exact (concentrated s a r hj hj' hF mass marked).mono (Subset.refl _) (Subset.refl _)
      (div_le_div_of_nonneg_right (amount_height s) (by positivity))
  exact (regular s a spread).mono (Subset.refl _) sub le_rfl

end
end Ulam.Odd.Align
