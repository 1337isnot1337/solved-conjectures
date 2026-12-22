import Conjectures.UlamEmbedUniform

namespace Ulam.Embed
open Finset Function PCF
open scoped Classical
noncomputable section

theorem at_least {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    ∃ w, avg f ≤ f w := by
  obtain ⟨w,_,m⟩ := exists_max_image univ f univ_nonempty
  exact ⟨w,(avg_mono (g:=fun _ => f w) (fun i => m i (mem_univ _))).trans_eq (avg_const _)⟩

variable {V : Type} [Fintype V] [DecidableEq V] {P : Finset (V × V)}

def sides (P : Finset (V × V)) (w : V → Bool) :=
  P.filter fun p => w p.1 = true ∧ w p.2 = false

theorem choose_cut (ne : ∀ p ∈ P, p.1 ≠ p.2) :
    ∃ w, (P.card:ℝ)/4 ≤ (sides P w).card := by
  obtain ⟨w,h⟩ := at_least (fun w => ((sides P w).card:ℝ))
  refine ⟨w,le_trans ?_ h⟩
  unfold sides
  rw [avg_filter P (fun w : V → Bool => fun p => w p.1 = true ∧ w p.2 = false)]
  have e (p : V × V) (hp : p ∈ P) :
      prob (fun w : V → Bool => w p.1 = true ∧ w p.2 = false) = 1/4 := by
    rw [prob_two p.1 p.2 (ne p hp) (fun b => b = true) (fun b => b = false)]
    norm_num [prob,avg_eq,Fintype.sum_bool]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end Ulam.Embed
