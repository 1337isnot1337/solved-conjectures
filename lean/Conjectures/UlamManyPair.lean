import Conjectures.UlamManyMatch
import Conjectures.UlamManyMerge

/-! For two systems each having many triples with one vertex in a small set, random alignment saves a factor n/h. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}
open Duo
variable {V : Type} [DecidableEq V] {Q R : System V} {T U e : Finset V}
  {h : ℕ} {f g : Fin h ↪ V} {i : Fin h} {v : V}


theorem align_small [Fintype V] [NeZero h] (q : Triple Q) (r : Triple R)
    (ht : T.card ≤ h) (hu : U.card ≤ h) (hv : h ≤ Fintype.card V) :
    ∃ D ⊆ Q, (∃ p, Carries p D R) ∧
      (Q.filter (fun e => (e ∩ T).card = 1)).card *
        (R.filter (fun e => (e ∩ U).card = 1)).card ≤
      h*(D.card*(Fintype.card V)^2) := by
  obtain ⟨f,hf⟩ := pad T ht hv
  obtain ⟨g,hg⟩ := pad U hu hv
  let X := fun i => row Q T (f i)
  let Y := fun i => row R U (g i)
  obtain ⟨σ,large⟩ := row_shift (fun i => (X i).card) (fun i => (Y i).card)
  obtain ⟨p,F,ok,amount⟩ := row_align X (fun i => Y (σ i))
    (fun i => row_pairs q _ _) (fun i => row_pairs r _ _)
  have sub : ∀ i, F i ⊆ row Q T (f i) := fun i => (ok i).1
  obtain ⟨fs,into⟩ := restore_pair (g:=σ.toEmbedding.trans g) (R:=R) (U:=U)
    (p:=p) sub (fun i => (ok i).2)
  refine ⟨_,fs,into,?_⟩
  rw [restore_size sub]
  exact (Nat.mul_le_mul (rows_large Q hf) (rows_large R hg)).trans
    (large.trans (Nat.mul_le_mul_left _ amount))

end
end Ulam.Many
