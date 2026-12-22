import Conjectures.UlamOddAlignResample

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V W : Type} [DecidableEq V] [Fintype V] [Fintype W] [Nonempty W]

def Sensitive (F : (V → W) → ℝ) (D : V → (V → W) → ℝ) :=
  ∀ x w v, (∀ y, y ≠ x → w y = v y) → |F w - F v| ≤ D x w + D x v

variable {F : (V → W) → ℝ} {D : V → (V → W) → ℝ}

omit [Fintype V] [Fintype W] [Nonempty W] [DecidableEq V] in
theorem Sensitive.diff (a : Sensitive F D) (x : V) (w v)
    (h : ∀ y, y ≠ x → w y = v y) :
    (F w - F v)^2 ≤ 2*((D x w)^2 + (D x v)^2) := by
  have b := pow_le_pow_left₀ (abs_nonneg _) (a x w v h) 2
  rw [sq_abs] at b
  linarith only [b,sq_nonneg (D x w - D x v)]

omit [Fintype V] [Fintype W] [Nonempty W] in
theorem Sensitive.square (a : Sensitive F D) {x : V} {S : Finset V} (h : x ∉ S)
    (w : (V → W) × (V → W)) :
    (coupled F S w + coupled F S (exchange x w)) ≤
      (coupled F (insert x S) w + coupled F (insert x S) (exchange x w)) +
      ((D x w.1)^2 + (D x (mix {x} w.1 w.2))^2 +
       (D x (mix S w.1 w.2))^2 + (D x (mix (insert x S) w.1 w.2))^2) := by
  have f := a.diff x w.1 (mix {x} w.1 w.2) (fun y ne => by simp [mix,ne])
  have g := a.diff x (mix S w.1 w.2) (mix (insert x S) w.1 w.2)
    (fun y ne => by simp [mix,ne])
  have b := sq_nonneg ((F w.1 - F (mix {x} w.1 w.2)) -
    (F (mix S w.1 w.2) - F (mix (insert x S) w.1 w.2)))
  unfold coupled
  rw [(exchange_mix h w).1,(exchange_mix h w).2]
  change _ + F (mix {x} w.1 w.2) * _ ≤ (_ + F (mix {x} w.1 w.2) * _) + _
  linarith only [b,f,g]

theorem Sensitive.step (a : Sensitive F D) {x : V} {S : Finset V} (h : x ∉ S) :
    avg (coupled F S) ≤ avg (coupled F (insert x S)) + 2 * avg (fun w => D x w ^ 2) := by
  have e (T : Finset V) : avg (fun w => coupled F T (exchange x w)) = avg (coupled F T) :=
    avg_equiv (exchange_inv x).toPerm _
  have t := avg_mono (a.square h)
  simp only [avg_add,e,avg_left (fun w => D x w ^ 2),avg_mix_pair (fun w => D x w ^ 2)] at t
  linarith only [t]

theorem Sensitive.estimate (a : Sensitive F D) :
    avg (fun w => F w ^ 2) ≤ avg F ^ 2 + 2 * ∑ x, avg (fun w => D x w ^ 2) := by
  have b (S : Finset V) : avg (coupled F ∅) ≤
      avg (coupled F S) + 2 * ∑ x ∈ S, avg (fun w => D x w ^ 2) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S h ih =>
      rw [sum_insert h]
      linarith only [ih,a.step h]
  rw [← coupled_bot,← coupled_top]
  exact b _

end
end Ulam.Odd.Align
