import Conjectures.OddEquationCore

namespace Costello
open Finset
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

/-- Ordered solutions on the integer interval. The index `j` represents
the integer `j.val+1`. Repeated coordinates are allowed. -/
def solutions (a : I → ℤ) (n : ℕ) := univ.filter fun x : I → Fin n => OddEquation.value a x = 0

def plain (χ : Fin n → Bool) (x : I → Fin n) := ∀ i j, χ (x i) = χ (x j)

def monoSet (a : I → ℤ) (χ : Fin n → Bool) := (solutions a n).filter (plain χ)

def total (a : I → ℤ) (n : ℕ) := (solutions a n).card

def score (a : I → ℤ) (χ : Fin n → Bool) := (monoSet a χ).card

def optimum (a : I → ℤ) (n : ℕ) : Fin n → Bool :=
  (exists_min_image univ (score (n:=n) a) univ_nonempty).choose

def least (a : I → ℤ) (n : ℕ) := score a (optimum a n)

/-- Minimum fraction over red-blue colorings. Division gives zero
on an interval containing no solution. -/
def multiplicity (a : I → ℤ) (n : ℕ) := (least a n:ℝ) / total a n

@[simp] theorem in_solutions {x : I → Fin n} : x ∈ solutions a n ↔ OddEquation.value a x = 0 := by
  simp [solutions]

theorem least_le (a : I → ℤ) (χ : Fin n → Bool) : least a n ≤ score a χ :=
  (exists_min_image univ (score (n:=n) a) univ_nonempty).choose_spec.2 χ (mem_univ _)

theorem least_total (a : I → ℤ) (n : ℕ) : least a n ≤ total a n :=
  card_le_card (filter_subset _ _)

def liftTuple (h : n ≤ m) (x : I → Fin n) := fun i => (x i).castLE h

omit [Fintype I] [DecidableEq I] in
theorem lift_inj (h : n ≤ m) : Function.Injective (liftTuple (I:=I) h) := by
  intro x y he
  exact funext fun i => Fin.ext (congrArg (fun j : Fin m => j.val) (congrFun he i))

theorem lift_sols {x : I → Fin n} (h : n ≤ m) (hx : x ∈ solutions a n) :
    liftTuple h x ∈ solutions a m := by
  rw [in_solutions] at hx ⊢
  exact hx

theorem total_mono (a : I → ℤ) : Monotone (total a) :=
  fun _ _ h => card_le_card_of_injOn _ (fun _ hx => lift_sols h hx) (lift_inj h).injOn

theorem least_mono (a : I → ℤ) : Monotone (least a) := by
  intro n m h
  let χ : Fin n → Bool := fun j => optimum a m (j.castLE h)
  apply (least_le a χ).trans
  apply card_le_card_of_injOn _ _ (lift_inj h).injOn
  intro x hx
  exact mem_filter.mpr ⟨lift_sols h (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

end
end Costello
