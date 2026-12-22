import Conjectures.CompoundTraceRational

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

def Close (ε y u : ℝ) := (1-ε)*y ≤ u ∧ u ≤ (1+ε)*y

/-- All minimizations and bisection tests are performed on rationals. -/
theorem numerical {ε : ℝ} (h : Binary E b) (hk : 0 < rho E k) (hk0 : 0 < k.val)
    (ht : 0 < t) (he : 0 < ε) (h1 : ε ≤ 1) (hs : 16 * (Fintype.card I:ℝ) ≤ t * ε)
    (z : Grid (Fintype.card I) b t → ℚ)
    (hz : GridData E b t (fun i => z i)) :
    Close ε (rho E k) (result _ b t k.val z) := by
  let n := Fintype.card I
  have hn : 0 < n := hk0.trans_le (Nat.le_of_lt_succ k.isLt)
  have hw := least_wins n b t k.val z
  obtain ⟨hp,hl,hu⟩ := sandwich h hk hk0 ht hz hw
  have hp' : 0 < least n b t k.val z := by exact_mod_cast hp
  unfold result
  dsimp only
  rw [ite_eq_left hp']
  exact stable h hk hk0 ht hz hw he h1 hs
    (bisect_rounds he h1 ht hn hs hp.le hk.le (h.lower_root hk) (h.upper_root k) hl hu)

end
end CompoundTrace
