import Conjectures.UlamOddAlignBase

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V W : Type} [DecidableEq V] [Fintype V] [Fintype W] [Nonempty W]

def exchange (x : V) (w : (V → W) × (V → W)) : (V → W) × (V → W) :=
  (mix {x} w.1 w.2,mix {x} w.2 w.1)

omit [Fintype W] [Fintype V] [Nonempty W] in
theorem exchange_inv (x : V) : Involutive (exchange (W:=W) x) := by
  intro w
  ext i <;> by_cases h : i = x <;> simp [exchange,mix,h]

omit [Fintype W] [Fintype V] [Nonempty W] in
theorem exchange_mix {S : Finset V} {x : V} (h : x ∉ S) (w : (V → W) × (V → W)) :
    mix S (exchange x w).1 (exchange x w).2 = mix (insert x S) w.1 w.2 ∧
    mix (insert x S) (exchange x w).1 (exchange x w).2 = mix S w.1 w.2 := by
  constructor <;> funext i <;> by_cases e : i = x
  · simp [exchange,mix,e,h]
  · simp [exchange,mix,e]
  · simp [exchange,mix,e,h]
  · simp [exchange,mix,e]

def coupled (F : (V → W) → ℝ) (S : Finset V) (w : (V → W) × (V → W)) :=
  F w.1 * F (mix S w.1 w.2)

theorem avg_mix_pair (F : (V → W) → ℝ) (S : Finset V) :
    avg (fun w : (V → W) × (V → W) => F (mix S w.1 w.2)) = avg F := by
  rw [avg_prod]
  exact avg_mix S F

theorem avg_left (F : (V → W) → ℝ) :
    avg (fun w : (V → W) × (V → W) => F w.1) = avg F := by
  rw [avg_prod]
  simp only [avg_const]

omit [Nonempty W] in
theorem coupled_top (F : (V → W) → ℝ) : avg (coupled F univ) = avg F ^ 2 := by
  rw [avg_prod]
  have h (w v : V → W) : mix univ w v = v := by ext; simp [mix]
  simp only [coupled,h,avg_mul]
  rw [sq,avg_eq (fun w => F w * avg F),← sum_mul,← mul_assoc,← avg_eq]

theorem coupled_bot (F : (V → W) → ℝ) :
    avg (coupled F ∅) = avg (fun w => F w ^ 2) := by
  have h (w v : V → W) : mix ∅ w v = w := by ext; simp [mix]
  rw [← avg_left (fun w => F w ^ 2)]
  congr 1
  funext w
  rw [coupled,h,sq]

end
end Ulam.Odd.Align
