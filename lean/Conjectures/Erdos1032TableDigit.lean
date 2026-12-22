import Conjectures.Erdos1032TableChoice
import Mathlib.Tactic.Choose

namespace Erdos1032.Table
open Function
open scoped Classical
noncomputable section

variable {Choice Digit : Type}

/-- Any proper coloring decodes to one active copy and one array choice,
with a single bit assigned to each digit. -/
theorem force [Fintype Choice] [Nonempty Choice] [Nonempty Digit]
    (f : Ctl Choice Digit → Fin 3) (proper : ∀ x y, Edge x y → f x ≠ f y) :
    ∃ σ : Equiv.Perm (Fin 3), ∃ s : State Choice Digit, ∀ x, f x = σ (eval x s) := by
  obtain ⟨c⟩ := ‹Nonempty Choice›
  obtain ⟨e⟩ := ‹Nonempty Digit›
  choose τ u knows using local_rule proper c
  let σ := τ 0 e
  let a := (u 0 e).1
  have local_σ (i : Copy) (d : Digit) : Knows f c i d σ (u i d) := by
    have eq : τ i d = σ := ((knows i d).common (knows 0 e) proper).1
    exact eq ▸ knows i d
  let q := (u a e).2.1
  let w (d) := (u a d).2.2
  refine ⟨σ,(a,q,w),?_⟩
  rintro ⟨i,d,g,h⟩
  have hi : (u i d).1 = a := ((knows i d).common (knows 0 e) proper).2
  rw [(local_σ i d).color proper,hi,eval]
  change σ (if i = a then h (u i d).2.1 (u i d).2.2 else g a) =
    σ (if i = a then h q (w d) else g a)
  by_cases m : i = a
  · subst i
    rw [show (u a d).2.1 = q from (local_σ a d).choice (local_σ a e) proper]
  rw [ite_eq_right m,ite_eq_right m]

end
end Erdos1032.Table
