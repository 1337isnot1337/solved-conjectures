import Conjectures.UlamOddHighAbundant
import Conjectures.UlamOddHighSide
import Conjectures.UlamOddHighUnion
import Conjectures.UlamOddHighSelect

/-! Restore the separate petal kernels, merge fresh pieces, then restore the shared kernel once on both sides. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {n m d r j k i h b : ℕ} {A B J : System (Fin n)}
  {S T I U : Finset (Fin n)} {x : Fin n} {t z C N : ℝ}

open Align

theorem finish (s : Level d n t) (a : Uniform (arity d) A) (b : Uniform (arity d) B)
    (pos : 0 < A.card) (same : A.card = B.card) (mass : (n:ℝ)^d*t^(d+1) = A.card)
    (ph : 0 < h) (low : h ≤ height n t)
    (cap : ∀ x, (degree A x:ℝ)*t^(2*d) ≤ 4*(arity d:ℝ)*A.card*(log n)^2)
    (v : ∃ x, A.card*(log n)^(d+2)/t < degree B x)
    (top : (arity d:ℝ)^(d+1) ≤ C) (cost : rowPrice d*((d:ℝ)+1) ≤ C)
    (hit : Quota d n h t C) : Hit A B h := by
  by_contra no
  obtain ⟨eq,miss⟩ := s.shape a b pos mass no ph low cap v
  obtain ⟨j,pj,J,small,M,unif,mat,pm,few,alt,target⟩ :=
    index s a b (pos.trans_eq same) same (mass.trans (by exact_mod_cast same)) no low eq miss
  obtain ⟨I,size,supply⟩ := select a eq mass s.pt s.pos low top cost (s.trimming mass low) small
  apply no
  apply restore size
  have wide : d ≤ arity d := by unfold arity; omega
  refine pack (r:=arity d) (z:=(h:ℝ)/M.card) (a.around I) (by omega) (by omega) mat
    (fun e he => (unif e he).trans_le (by omega)) low few ?_ ?_
  · rw [mul_div_cancel₀ _ (by positivity)]
  intro T tm W U fw fu sep
  obtain ⟨S,len,Q,q,qa⟩ := supply W fw
  obtain ⟨R,r,rb⟩ := target T tm U fu sep
  obtain ⟨F,f,p,maps,cnt⟩ := hit M.card j pm pj alt Q R qa rb
  refine restore (len.trans (unif T tm).symm) ?_
  exact ⟨F,f.trans q,p,fun e he => r (maps e he),cnt⟩

end
end Ulam.Odd.High
