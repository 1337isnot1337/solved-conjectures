import Conjectures.PCFProbTail

/-! Sequential tests whose conditional success probabilities
are determined before the current coordinate is read. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V W : Type} [Fintype W] [Nonempty W] [DecidableEq V]
  {r : V → ℕ} {x y : V} {S : Finset V} {t : ℝ}

structure Forecast (r : V → ℕ) (W : Type) where
  event : V → (V → W) → W → Prop
  earlier : ∀ x u v, (∀ y, r y < r x → u y = v y) → event x u = event x v

def Forecast.rate (P : Forecast r W) (x : V) (u : V → W) := prob (P.event x u)

def Forecast.hits (P : Forecast r W) (S : Finset V) (u : V → W) :=
  S.filter fun x => P.event x u (u x)

def Forecast.increment (P : Forecast r W) (x : V) (u : V → W) :=
  (if P.event x u (u x) then (1:ℝ) else 0) - P.rate x u

omit [Nonempty W] [DecidableEq V] in
theorem Forecast.sum_increment (P : Forecast r W) (S : Finset V) (u : V → W) :
    ∑ x ∈ S, P.increment x u = ((P.hits S u).card:ℝ) - ∑ x ∈ S, P.rate x u := by
  simp only [increment,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,hits]

omit [Fintype W] [Nonempty W] in
theorem Forecast.mix_eq (P : Forecast r W) (u v : V → W) (x : V) (le : r y ≤ r x) :
    P.event y (mix {x} u v) = P.event y u := by
  apply P.earlier
  intro i hi
  have ne : i ≠ x := fun e => (not_lt.mpr le) (e ▸ hi)
  simp [mix,ne]

omit [Nonempty W] in
theorem Forecast.mix_old (P : Forecast r W) (u v : V → W) (x : V) (lt : r y < r x) :
    P.increment y (mix {x} u v) = P.increment y u := by
  have ne : y ≠ x := fun e => (ne_of_lt lt) (congrArg r e)
  unfold increment rate
  simp only [P.mix_eq u v x lt.le]
  simp [mix,ne]

omit [Nonempty W] in
theorem Forecast.mix_new (P : Forecast r W) (u v : V → W) (x : V) :
    P.increment x (mix {x} u v) =
    (if P.event x u (v x) then (1:ℝ) else 0) - P.rate x u := by
  unfold increment rate
  simp only [P.mix_eq u v x le_rfl]
  simp [mix]

end
end PCF
