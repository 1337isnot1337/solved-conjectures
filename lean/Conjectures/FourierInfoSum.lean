import Conjectures.FourierInfoLog
import Mathlib.Data.Fintype.BigOperators

namespace FourierDim.Info
open Finset Real
open scoped Classical
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def mix (p : X → ℝ) (t : X → Y → ℝ) (y : Y) := ∑ i, p i * t i y

def push (p : X → ℝ) (f : X → Y) (y : Y) := ∑ i, if f i = y then p i else 0

variable {p q : X → ℝ} {t : X → Y → ℝ}

theorem mix_avg (p : X → ℝ) (t : X → Y → ℝ) (f : Y → ℝ) :
    ∑ y, mix p t y*f y = ∑ i, p i * ∑ y, t i y*f y := by
  simp only [mix,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem push_avg (p : X → ℝ) (g : X → Y) (f : Y → ℝ) :
    ∑ y, push p g y * f y = ∑ i, p i * f (g i) := by
  simp only [push,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem Law.mix_law (hp : Law p) (ht : ∀ i, Law (t i)) : Law (mix p t) := by
  refine ⟨fun y => sum_nonneg fun i _ => mul_nonneg (hp.nn i) ((ht i).nn y),?_⟩
  simpa only [mul_one,fun i => (ht i).mass,hp.mass] using mix_avg p t (fun _ => 1)

theorem Law.push_law (hp : Law p) (g : X → Y) : Law (push p g) := by
  refine ⟨fun y => sum_nonneg fun i _ => ?_,?_⟩
  · split
    · exact hp.nn i
    · exact le_rfl
  simpa only [mul_one,hp.mass] using push_avg p g (fun _ => 1)

theorem mix_pos (hp : Law p) (ht : ∀ i, Law (t i)) {i : X} {y : Y}
    (a : 0 < p i) (b : 0 < t i y) : 0 < mix p t y :=
  pos_total (p:=fun j => p j*t j y)
    (fun j => mul_nonneg (hp.nn j) ((ht j).nn y)) i (mul_pos a b)

omit [Fintype Y] in
theorem push_pos (hp : Law p) (g : X → Y) (i : X) (a : 0 < p i) :
    0 < push p g (g i) := by
  unfold push
  apply pos_total _ i
  · simpa using a
  intro j
  split
  · exact hp.nn j
  · exact le_rfl

end
end FourierDim.Info
