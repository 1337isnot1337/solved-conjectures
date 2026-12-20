import Conjectures.UlamOddHighRich
import Conjectures.UlamOddHighResidual

/-! For every desired common intersection size, choose a fixed core which can supply an alignment source after an arbitrary forbidden list. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {n m d r j k i h b : ℕ} {A B J : System (Fin n)}
  {S T I U : Finset (Fin n)} {x : Fin n} {t z C N : ℝ}

open Ulam.Odd.Align

theorem select (a : Uniform (arity d) A) (eq : sizes A (arity d) h = range d)
    (mass : (n:ℝ)^d*t^(d+1) = A.card) (pt : 0 < t) (pn : 0 < n)
    (ht : h ≤ height n t) (top : (arity d:ℝ)^(d+1) ≤ C)
    (cost : rowPrice d*((d:ℝ)+1) ≤ C)
    (room : 2*(k*n^(d-1)*(arity d*h)^(d+1)) ≤ A.card)
    (small : i < d) :
    ∃ I : Finset (Fin n), I.card = i ∧ ∀ W : Finset (Fin n), W.card ≤ k →
      ∃ T : Finset (Fin n), T.card = d-i ∧ ∃ Q ⊆ around (avoid (around A I) W) T,
        Source d C t Q := by
  apply fresh (k:=k) a eq small (by simpa using room) (Source d C t)
  intro E sub many
  obtain ⟨S,len,rows⟩ := good (h:=h) a mass pt pn (le_refl (rowPrice d)) (by simp [eq]) sub many
  exact ⟨S,len,source a eq sub len ht top cost pt rows⟩

end
end Ulam.Odd.High
