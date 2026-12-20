import Conjectures.UlamOddAlignBase

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V I : Type} [DecidableEq V] [Fintype V] {q : ℕ}

theorem color_prob {A B : Finset V} (d : Disjoint A B) (h : (A ∪ B).card = q) :
    1/(2:ℝ)^q ≤ prob (fun w => colors w A B) := by
  let c (x : V) : Bool := decide (x ∈ A)
  let P (x : V) (b : Bool) := b = c x
  have one (x) : prob (P x) = (1:ℝ)/2 := by
    simpa [P] using Embed.prob_mem ({c x} : Finset Bool)
  refine le_trans ?_ (prob_mono (E:=fun w => ∀ x ∈ A ∪ B, P x (w x)) ?_)
  · rw [prob_all _ P]; simp only [one,prod_const,h,div_pow,one_pow,le_refl]
  intro w m
  exact ⟨fun x hx => by simpa [P,c,hx] using m x (mem_union_left _ hx),
    fun x hx => by
      have ne : x ∉ A := fun e => disjoint_left.mp d e hx
      simpa [P,c,ne] using m x (mem_union_right _ hx)⟩

theorem cut (S : Finset I) (A B : I → Finset V)
    (d : ∀ x ∈ S, Disjoint (A x) (B x)) (h : ∀ x ∈ S, (A x ∪ B x).card = q) :
    ∃ w, (S.card:ℝ)/(2:ℝ)^q ≤ (S.filter (fun x => colors w (A x) (B x))).card := by
  let E (w : V → Bool) (x) := colors w (A x) (B x)
  obtain ⟨w,g⟩ := Embed.at_least (fun w => ((S.filter (E w)).card:ℝ))
  rw [avg_filter S E] at g
  refine ⟨w,le_trans ?_ g⟩
  have b (x) (m : x ∈ S) : 1/(2:ℝ)^q ≤ prob (fun w => E w x) :=
    color_prob (d x m) (h x m)
  refine le_trans (le_of_eq ?_) (sum_le_sum b)
  rw [sum_const,nsmul_eq_mul,mul_one_div]

end
end Ulam.Odd.Align
