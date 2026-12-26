import FortFiveLog
import FortFiveRate
import FortLogJensen
import FortSample

/-!
# Counting certified nonforcing sets up to two fifths of the order

For a uniformly sampled larger set, record the number of vertices with
at most one neighbour outside the sample. The cubic estimate for the
mean of this number and the log comparison use the same rounding.
-/

namespace Boyer

open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The path comparison in the alteration range, including the three small cases. -/
theorem five_low {n k : ℕ} (hn : Fintype.card V = n) (hd : ∀ v, 5 ≤ G.degree v)
    (hp : 5 * k ≤ 2 * n) (hlt : 2 * k < n) :
    (n - k).choose k ≤ (blockedSets G k).card := by
  by_cases h₀ : k < 5
  · exact all_small G hn hd h₀ hlt
  by_cases h₁ : k ≤ 6
  · exact five_or_six G hn hd (by omega) h₁ hp
  let l := (6 * k + 4) / 5
  obtain ⟨hl, hkl, hln, hsize, hr⟩ := five_rate (l := l) (by omega : 7 ≤ k) hp rfl
  obtain ⟨z, hz, hc⟩ := sample_bound_five G hn hd (by omega) hkl.le hl hln
  let s := powersetCard l (univ : Finset V)
  have hs : s.card = n.choose l := by rw [card_powersetCard, card_univ, hn]
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsmall : 5 * (k : ℝ) / (2 * n) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hp)
  have hlog := five_log (by omega : 7 ≤ k) hp hkl.le hsize
  have h := log_jensen_strong s z (by omega) hlt hkl hln hs
    (by positivity) (pow_le_one₀ (by positivity) hsmall) (by
      rw [hs]
      exact (Nat.cast_le.mpr hz).trans hr) hlog
  exact Nat.le_of_mul_le_mul_right (h.trans hc) (Nat.choose_pos (by omega))

end Boyer
