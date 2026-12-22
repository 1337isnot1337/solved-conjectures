import Conjectures.Erdos1032TableBase

namespace Erdos1032.Table
open Finset Function
open scoped Classical
noncomputable section

variable {S : Type} {f : (S → Fin 3) → Fin 3}

variable {A B : Finset S} {a b : Fin 3}

theorem step (p : Proper f) (n : Normal f) (ne : a ≠ b) (first : f (two A a b) = a)
    {c : Fin 3} (ca : c ≠ a) : f (two A c a) = c :=
  (options p n A c a).resolve_right fun h =>
    p _ _ (two_diff A ca ne) (h.trans first.symm)

theorem wins_of_first (p : Proper f) (n : Normal f) (ne : a ≠ b)
    (first : f (two A a b) = a) : Wins f A := by
  intro c d
  by_cases eq : c = d
  · subst d
    exact (options p n A c c).elim id id
  by_cases da : d = a
  · subst d
    exact step p n ne first eq
  exact step p n da (step p n ne first da) eq

theorem Wins.meet (p : Proper f) (x : Wins f A) (y : Wins f B) : ¬ Disjoint A B := by
  intro dis
  have h (i : S) : two A 1 0 i ≠ two B 1 2 i := by
    by_cases u : i ∈ A
    · have v := disjoint_left.mp dis u
      simp [two,u,v]
    by_cases v : i ∈ B <;> simp [two,u,v]
  exact p _ _ h ((x 1 0).trans (y 1 2).symm)

end
end Erdos1032.Table
