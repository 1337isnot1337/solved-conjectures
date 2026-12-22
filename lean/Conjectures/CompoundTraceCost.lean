import Conjectures.CompoundTraceGrid

namespace CompoundTrace
open Finset
noncomputable section

variable {n b t N : ℕ} {s y r : ℝ}

def duration (n : ℕ) (ε : ℚ) := ⌈16 * (n:ℚ) / ε⌉₊ + 1

theorem duration_pos (n : ℕ) (ε : ℚ) : 0 < duration n ε := Nat.succ_pos _

theorem duration_range (n : ℕ) {ε : ℚ} (he : 0 < ε) :
    16 * (n:ℝ) ≤ duration n ε * (ε:ℝ) ∧
    (duration n ε : ℚ) < 16 * (n:ℚ) / ε + 2 := by
  have h := Nat.le_ceil (16 * (n:ℚ) / ε)
  have hs := Nat.ceil_lt_add_one (by positivity : 0 ≤ 16 * (n:ℚ) / ε)
  unfold duration
  push_cast
  constructor
  · have h' := (div_le_iff₀ he).mp h
    have h'' : 16 * (n:ℚ) ≤ ((⌈16 * (n:ℚ) / ε⌉₊:ℚ)+1) * ε := by linarith
    exact_mod_cast h''
  linarith

theorem call_count (n b t : ℕ) :
    Fintype.card (Grid n b t) = 4 * n * (b+n+1) * t + 1 := by
  refine Eq.trans (Fintype.card_fin (2 * steps n b t + 1)) ?_
  unfold steps height
  ring

end
end CompoundTrace
