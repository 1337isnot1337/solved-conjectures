import Conjectures.UlamOddAlignFresh

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {T e S : Finset V} {q : ℕ} {R : System V}

def CleanAt (T e : Finset V) (f : V → V) :=
  ∀ x ∈ e, ∀ y ∈ T, f x = f y → x = y

theorem unique_bound [Fintype V] [Nonempty V] (r : Uniform q R)
    (sz : S.card + e.card = q) (T : Finset V) :
    prob (fun f => hit R S e f ∧ ¬CleanAt T e f) ≤
      (e.card*T.card/(Fintype.card V:ℝ)) * prob (hit R S e) := by
  let D := e ×ˢ (T \ e)
  let F (p : V × V) (f : V → V) := hit R S e f ∧ f p.1 = f p.2
  have sub (f) (h : hit R S e f ∧ ¬CleanAt T e f) : ∃ p ∈ D, F p f := by
    obtain ⟨m,a⟩ := h
    unfold CleanAt at a
    push Not at a
    obtain ⟨x,hx,y,hy,g,ne⟩ := a
    have out : y ∉ e := fun z => ne ((hit.full r sz m).2 hx z g)
    exact ⟨(x,y),mem_product.mpr ⟨hx,mem_sdiff.mpr ⟨hy,out⟩⟩,m,g⟩
  have bound (p) (h : p ∈ D) : prob (F p) ≤ 1/Fintype.card V * prob (hit R S e) := by
    obtain ⟨a,b⟩ := mem_product.mp h
    have out := (mem_sdiff.mp b).2
    have ne : p.1 ≠ p.2 := fun eq => out (eq ▸ a)
    apply expose (F:=fun f => f p.1 = f p.2) (hit.read R S e) out
    intro f _
    exact ⟨{f p.1},by simp,fun g k => by simpa [mix,ne] using k.symm⟩
  refine (prob_mono sub).trans ((prob_exists D F).trans ((sum_le_sum bound).trans ?_))
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_div_assoc,mul_one]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
    (prob_nonneg _)
  exact_mod_cast (show D.card ≤ e.card*T.card from by
    rw [show D.card = _ from card_product e (T \ e)]
    exact Nat.mul_le_mul_left _ (card_le_card sdiff_subset))

end
end Ulam.Odd.Align
