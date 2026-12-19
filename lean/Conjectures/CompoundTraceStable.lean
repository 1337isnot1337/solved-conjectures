import Conjectures.CompoundTraceScore
import Conjectures.CompoundTraceRounding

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

def GridData (E : I → I → ℝ) (b t : ℕ) (z : Grid (Fintype.card I) b t → ℝ) :=
  ∀ i, Accurate E t (point _ _ _ i) (z i)

def Wins (n b t k : ℕ) (z : Grid n b t → ℝ) (w : ℝ) :=
  (∀ i, w ≤ score k t (point _ _ _ i) (z i)) ∧
    ∃ i, w = score k t (point _ _ _ i) (z i)

variable {z : Grid (Fintype.card I) b t → ℝ} {w : ℝ}

theorem sandwich (h : Binary E b) (hk : 0 < rho E k) (hk0 : 0 < k.val) (ht : 0 < t)
    (hz : GridData E b t z) (hw : Wins _ b t k.val z w) :
    0 < w ∧ rho E k ^ t ≤ 2 ^ (4*Fintype.card I) * w ∧
      w ≤ 2 ^ (4*Fintype.card I) * rho E k ^ t := by
  obtain ⟨i,hi⟩ := hw.2
  have hl := score_lower h.nn ht hk0 (point_pos i) (hz i)
  rw [← hi] at hl
  refine ⟨pos_of_mul_pos_right ((pow_pos hk t).trans_le hl) (by positivity),hl,?_⟩
  obtain ⟨j,hj⟩ := near_peak h hk hk0 ht
  exact (hw.1 j).trans (score_upper h.nn ht hk0 (point_pos j) hj (hz j))

theorem stable {ε u : ℝ} (h : Binary E b) (hk : 0 < rho E k) (hk0 : 0 < k.val) (ht : 0 < t)
    (hz : GridData E b t z) (hw : Wins _ b t k.val z w) (he : 0 < ε) (h1 : ε ≤ 1)
    (hs : 16 * (Fintype.card I:ℝ) ≤ t * ε) (hr : RoundUp ε t w u) :
    (1-ε)*rho E k ≤ u ∧ u ≤ (1+ε)*rho E k := by
  obtain ⟨hp,hl,hu⟩ := sandwich h hk hk0 ht hz hw
  exact rounding he h1 ht hs hk.le hp.le hl hu hr

end
end CompoundTrace
