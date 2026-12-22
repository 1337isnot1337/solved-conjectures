import Conjectures.CompoundTraceRounded

namespace CompoundTrace
open Finset
noncomputable section

variable {n b t N : ℕ} {s y r : ℝ}

def scalar (n b t : ℕ) (i : Grid n b t) : ℚ :=
  (1 + 1/(t:ℚ)) ^ i.val / (1 + 1/(t:ℚ)) ^ steps n b t

def normalized (n b t k : ℕ) (z : Grid n b t → ℚ) (i : Grid n b t) :=
  z i / (scalar n b t i ^ k)^t

def least (n b t k : ℕ) (z : Grid n b t → ℚ) : ℚ :=
  univ.inf' univ_nonempty (normalized n b t k z)

def result (n b t k : ℕ) (z : Grid n b t → ℚ) : ℚ :=
  let w := least n b t k z
  if 0 < w then rounded n b t w else 0

theorem cast_scalar (i : Grid n b t) : (scalar n b t i : ℝ) = point n b t i := by
  simp only [scalar,point,ratio]
  push_cast
  rfl

theorem cast_normalized (k : ℕ) (z : Grid n b t → ℚ) (i : Grid n b t) :
    (normalized n b t k z i : ℝ) = score k t (point n b t i) (z i) := by
  rw [normalized,Rat.cast_div,Rat.cast_pow,Rat.cast_pow,cast_scalar,score]

theorem least_wins (n b t k : ℕ) (z : Grid n b t → ℚ) :
    Wins n b t k (fun i => z i) (least n b t k z) := by
  constructor
  · intro i
    rw [← cast_normalized]
    exact_mod_cast inf'_le (normalized n b t k z) (mem_univ i)
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (normalized n b t k z)
  exact ⟨i,by rw [← cast_normalized,least,hi]⟩

theorem bisect_nn (t : ℕ) (w : ℚ) (m : ℕ) (l u : ℚ) (hl : 0 ≤ l) (hu : 0 ≤ u) :
    0 ≤ bisect t w m l u := by
  induction m generalizing l u with
  | zero => exact hu
  | succ m ih =>
    rw [bisect]
    split
    · exact ih _ _ hl (by positivity)
    exact ih _ _ (by positivity) hu

theorem result_nn (n b t k : ℕ) (z : Grid n b t → ℚ) :
    0 ≤ result n b t k z := by
  unfold result
  dsimp only
  split
  · exact bisect_nn _ _ _ _ _ le_rfl (by positivity)
  exact le_rfl

end
end CompoundTrace
