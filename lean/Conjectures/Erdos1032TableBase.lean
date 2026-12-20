import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max

namespace Erdos1032.Table
open Finset Function
open scoped Classical
noncomputable section

variable {S : Type} {f : (S → Fin 3) → Fin 3}

def Proper (f : (S → Fin 3) → Fin 3) : Prop :=
  ∀ p q, (∀ i, p i ≠ q i) → f p ≠ f q

def Normal (f : (S → Fin 3) → Fin 3) : Prop := ∀ a, f (fun _ => a) = a

def two (A : Finset S) (a b : Fin 3) (i : S) : Fin 3 := if i ∈ A then a else b

def Wins (f : (S → Fin 3) → Fin 3) (A : Finset S) : Prop :=
  ∀ a b, f (two A a b) = a

theorem different (a : Fin 3) : ∃ b : Fin 3, b ≠ a := by
  by_cases h : (0 : Fin 3) = a
  · exact ⟨1,by omega⟩
  exact ⟨0,h⟩

theorem two_diff {a b c d : Fin 3} (A : Finset S) (h : a ≠ c) (k : b ≠ d) :
    ∀ i, two A a b i ≠ two A c d i := by
  intro i
  by_cases u : i ∈ A <;> simp [two,u,h,k]

theorem options (p : Proper f) (n : Normal f) (A : Finset S) (a b : Fin 3) :
    f (two A a b) = a ∨ f (two A a b) = b := by
  let c := f (two A a b)
  by_contra! h
  have u := p (two A a b) (fun _ => c) (fun i => by
    by_cases m : i ∈ A <;> simp [two,m,c,h.1.symm,h.2.symm])
  exact u (n c).symm

end
end Erdos1032.Table
