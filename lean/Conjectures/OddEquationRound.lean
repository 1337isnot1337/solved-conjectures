import Conjectures.OddEquationObjective

namespace OddEquation.Test
open Finset
noncomputable section

variable {r n : ℕ} {I : Type} [Fintype I] {D : I → ℝ} (F : ∀ i, Test r n (D i))

def Fixed (q : Paint r n) (j : Fin n) : Prop :=
  ∃ d : Fin r, ∀ c, q c j = if c = d then 1 else 0

theorem partial_round {p : Paint r n} (hp : Distribution p) (s : Finset (Fin n)) :
    ∃ q, Distribution q ∧ (∀ j ∈ s, Fixed q j) ∧
      square F p q ≤ (s.card:ℝ) * ∑ i, D i ^ 2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨p,hp,by simp,by simp [square]⟩
  | @insert j s hj ih =>
    obtain ⟨q,hq,hfix,hb⟩ := ih
    obtain ⟨d,hd⟩ := step F p hq j
    refine ⟨pin q j d,hq.pin j d,?_,hd.trans ?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact ⟨d,fun _ => by simp [pin]⟩
      obtain ⟨a,ha⟩ := hfix k hk
      exact ⟨a,fun c => (pin_off _ _ _ _ _ (show k ≠ j from fun h => hj (h ▸ hk))).trans (ha c)⟩
    · rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add_left hb _

theorem round_sq {p : Paint r n} (hp : Distribution p) :
    ∃ χ : Fin n → Fin r, ∀ i, ((F i).f (indicate χ) - (F i).f p)^2 ≤
      (n:ℝ) * ∑ i, D i ^ 2 := by
  obtain ⟨q,_,hfix,h⟩ := partial_round F hp univ
  choose χ hχ using fun j => hfix j (mem_univ _)
  have he : q = indicate χ := funext fun c => funext fun j => hχ j c
  rw [he,card_univ,Fintype.card_fin] at h
  exact ⟨χ,fun i => le_trans (single_le_sum (f:=fun u => ((F u).f (indicate χ) - (F u).f p)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)) h⟩

end
end OddEquation.Test
