import Conjectures.BinomialSidonGrowth
import Conjectures.BinomialSidonCount
import Mathlib.Data.Nat.Choose.Basic

/-!
# Trivial binomial solutions

Triviality means cancellation at each value, as in Deng–Tidor–Zhao,
Definition 3.4. Matching the two ordered lists is a conclusion for the
rows used here. It is not imposed as the definition.
-/

namespace BinomialSidon
variable {h k a p : ℕ} {c : Fin h → ℕ}

def Equation (x : Fin k → ℕ) :=
  ∑ i : Fin k, (-1 : ℤ)^i.val * Nat.choose (k-1) i.val * x i = 0

def Avoids (k : ℕ) (A : Finset ℕ) :=
  ∀ x : Fin k → ℕ, (∀ i, x i ∈ A) → Equation x →
    ∀ v : ℕ, Equation (fun i => if x i = v then 1 else 0)

def Separated (c : Fin h → ℕ) :=
  ∀ x y : Fin h → ℕ, (∀ i, x i ≤ 1) → (∀ i, y i ≤ 1) → form c x = form c y → x = y

theorem separate_step (hp : 1 < p) (cop : p.Coprime a)
    (old : Separated c) : Separated (next a p c) := by
  intro x y bx by' eq
  have head : x 0 = y 0 := by
    have z := read_first cop eq
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt ((bx 0).trans_lt hp),
      Nat.mod_eq_of_lt ((by' 0).trans_lt hp)] using z
  rw [form_next,form_next,head] at eq
  have tail := old (fun i => x i.succ) (fun i => y i.succ) (fun i => bx _)
    (fun i => by' _) (Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel eq))
  exact funext fun i => Fin.cases head (fun j => congrFun tail j) i

theorem singleton_separated : Separated (fun _ : Fin 1 => 1) := by
  intro x y _ _ eq
  simp [form] at eq
  exact funext fun i => by fin_cases i; exact eq

theorem six_separated : Separated six :=
  separate_step (by decide) (by decide) (separate_step (by decide) (by decide) singleton_separated)

theorem ten_separated : Separated ten :=
  separate_step (by decide) (by decide)
    (separate_step (by decide) (by decide)
      (separate_step (by decide) (by decide)
        (separate_step (by decide) (by decide) singleton_separated)))

structure Split (k : ℕ) (c : Fin h → ℕ) where
  left : Fin h → Fin k
  right : Fin h → Fin k
  equation : ∀ x, Equation x ↔ form c (x ∘ left) = form c (x ∘ right)
  cover : ∀ i, (∃ j, left j = i) ∨ ∃ j, right j = i
  combine : ∀ x y : Fin h → ℕ, ∃ z, z ∘ left = x ∧ z ∘ right = y

theorem avoidance (s : Split k c) (unique : Separated c) (A : Finset ℕ) :
    Avoids k A ↔ UniqueOn c A := by
  constructor
  · intro ok x y bx by' eq
    obtain ⟨z,hx,hy⟩ := s.combine x y
    have mem (i) : z i ∈ A := by
      rcases s.cover i with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · exact (show z (s.left j) = x j from congrFun hx j).symm ▸ bx j
      · exact (show z (s.right j) = y j from congrFun hy j).symm ▸ by' j
    have sol : Equation z := (s.equation z).mpr (by rw [hx,hy,eq])
    funext i
    have atValue := (s.equation _).mp (ok z mem sol (x i))
    have e := unique _ _ (fun j => by simp only [Function.comp_apply]; split <;> decide) (fun j => by simp only [Function.comp_apply]; split <;> decide) atValue
    have hl : z (s.left i) = x i := congrFun hx i
    have hr : z (s.right i) = y i := congrFun hy i
    have t := congrFun e i
    simp [hl,hr] at t
    exact t.symm
  · intro ok x hx eq v
    have match' := ok (x ∘ s.left) (x ∘ s.right) (fun i => hx _) (fun i => hx _)
      ((s.equation x).mp eq)
    apply (s.equation _).mpr
    apply congrArg (form c)
    funext i
    have t : x (s.left i) = x (s.right i) := congrFun match' i
    simp [t]

end BinomialSidon
