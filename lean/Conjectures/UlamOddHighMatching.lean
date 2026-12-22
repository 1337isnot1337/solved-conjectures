import Conjectures.UlamOddHighDegrees
import Conjectures.UlamOddAlignDefs

/-! A matching from a degree cap, and unweighted matching estimates for residual target links. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {n m d r j k i h b : ℕ} {A B J : System (Fin n)}
  {S T I U : Finset (Fin n)} {x : Fin n} {t z C N : ℝ}

theorem disjoint_edges (a : Uniform (d+1) A) (cap : ∀ x, (degree A x:ℝ) ≤ C)
    (pc : 0 < C) : ∃ F ⊆ A, Matching F ∧ (A.card:ℝ) ≤ F.card*((d:ℝ)+1)*C := by
  obtain ⟨F,sub,mat,maxi⟩ := maximum_matching A
  have size := support_bound (fun e he => a e (sub he))
  have hit (e) (he : e ∈ A) (_ : ∅ ⊆ e) : ∃ x ∈ supp F, x ∈ e := by
    obtain ⟨x,xe,xf⟩ := matching_cover sub mat maxi he (card_pos.mp (by rw [a _ he]; omega))
    exact ⟨x,xf,xe⟩
  have cnt := charge A ∅ _ hit
  rw [← around_card,around_empty] at cnt
  have w := (Nat.cast_le (α:=ℝ)).mpr cnt
  rw [Nat.cast_sum] at w
  refine ⟨F,sub,mat,w.trans ((sum_le_sum (g:=fun _ => C) ?_).trans ?_)⟩
  · intro x _
    rw [show insert x (∅ : Finset (Fin n)) = {x} from rfl,single]
    exact cap x
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) pc.le

theorem vertex_bound (a : Uniform (d+1) B) (x : Fin n) : (degree B x:ℝ) ≤ (n:ℝ)^d := by
  have b := (a.around {x}).capacity
  rw [around_card,single,Fintype.card_fin,card_singleton,Nat.add_sub_cancel] at b
  exact_mod_cast b

end
end Ulam.Odd.High
