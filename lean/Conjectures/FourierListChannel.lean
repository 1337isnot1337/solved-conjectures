import Conjectures.FourierListConvex
import Conjectures.FourierListLaw

/-! Conditional distribution of the recorded list, given the future
observation. The list is sampled independently of that observation once
the input edge is fixed. -/

namespace FourierDim.Info
open Finset
noncomputable section

variable {X O Y : Type} [Fintype X] [Fintype O] [Fintype Y] [DecidableEq Y]
variable {p : X → ℝ} {L : X → O → ℝ}

theorem K_law {q : ℕ} (hq : 0 < q) (y : Y) : Law (K q y) :=
  ⟨K_nonneg q y,K_sum hq y⟩

def recorded (q : ℕ) (p : X → ℝ) (L : X → O → ℝ) (y : X → Y) (o : O) :=
  mix (push (post p L o) y) (K q)

theorem recorded_law {q : ℕ} (hq : 0 < q) (hp : Law p) (hL : ∀ i, Law (L i))
    (y : X → Y) (o : O) : Law (recorded q p L y o) :=
  ((post_law hp hL o).push_law y).mix_law (K_law hq)

/-- The joint mass can be expressed by choosing an input, then sampling
the observation and inserting its input label in a uniformly padded list. -/
theorem recorded_mul (q : ℕ) (hp : Law p) (hL : ∀ i, Law (L i)) (y : X → Y)
    (o : O) (w : Fin q → Y) :
    mix p L o * recorded q p L y o w = ∑ i, p i * L i o * K q (y i) w := by
  change mix p L o * (∑ j, push (post p L o) y j * K q j w) = _
  rw [push_avg _ y (fun j => K q j w),mul_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_assoc,post_mul hp hL]

end
end FourierDim.Info
