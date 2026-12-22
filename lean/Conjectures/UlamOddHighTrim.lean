import Conjectures.UlamOddHighPeels
import Conjectures.UlamOddSpread

/-! If every d-set has too little capped weight, its remaining extensions are covered by at most t/C points. The balanced count then bounds the remaining system. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {n m d r j k i h b : ℕ} {A B J : System (Fin n)}
  {S T I U : Finset (Fin n)} {x : Fin n} {t z C N : ℝ}

theorem trim (a : Uniform (arity d) A) (pt : 0 < t) (pc : 0 < C)
    (bad : ∀ S : Finset (Fin n), S.card = d → ∃ P : Finset (Fin n),
      Disjoint P S ∧ (∀ e ∈ A, S ⊆ e → ∃ x ∈ P, x ∈ e) ∧
      weight (around A S) P d t ≤ t^(d+1)/C) :
    (A.card:ℝ) ≤ rules (arity d)*(n:ℝ)^d*(t/C)^(d+1) + (n:ℝ)^d*(t^(d+1)/C) := by
  have step (S : Finset (Fin n)) :
      ∃ (D : System (Fin n)) (U : Finset (Fin n)),
        (D.card:ℝ) ≤ t^(d+1)/C ∧ U.card ≤ ⌊t/C⌋₊ ∧
        (S.card = d → ∀ e ∈ A, S ⊆ e → e ∉ D → ∃ x ∈ U, x ∈ e ∧ x ∉ S) := by
    by_cases size : S.card = d
    · obtain ⟨P,sep,get,low⟩ := bad S size
      obtain ⟨D,U,p,q,k⟩ := peel A d pt sep get low
      refine ⟨D,U,p,Nat.le_floor ?_,fun _ => k⟩
      apply le_of_mul_le_mul_right _ (by positivity : 0 < t^d)
      exact q.trans_eq (by rw [pow_succ]; ring)
    exact ⟨∅,∅,by simp only [card_empty,Nat.cast_zero]; positivity,by simp,fun e => (size e).elim⟩
  choose D U low high cover using step
  let P := powersetCard d (univ : Finset (Fin n))
  let E := A \ P.biUnion D
  have guide : Rule.Guide (arity d) (range (arity d) \ {d}) E U := by
    intro e he S sub small miss
    have size : S.card = d := by
      by_contra h
      exact miss (mem_sdiff.mpr ⟨mem_range.mpr small,by simpa using h⟩)
    obtain ⟨inA,excl⟩ := mem_sdiff.mp he
    have safe : e ∉ D S := fun hit => excl
      (mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,size⟩,hit⟩)
    obtain ⟨x,hx,xe,xs⟩ := cover S size e inA sub safe
    exact ⟨x,xe,xs,hx⟩
  have u : Uniform (arity d) E := fun e he => a e (mem_sdiff.mp he).1
  have lim := covered (q:=d) (d:=d) u (by unfold arity; omega) le_rfl (by simp) guide high
  have bound : (E.card:ℝ) ≤ rules (arity d)*(n:ℝ)^d*(t/C)^(d+1) := by
    have l := Nat.cast_le (α:=ℝ) |>.mpr lim
    push_cast at l
    exact l.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _) (by positivity))
  have cost : ((P.biUnion D).card:ℝ) ≤ (n:ℝ)^d*(t^(d+1)/C) := by
    have cap : P.card ≤ n^d := by
      unfold P
      rw [card_powersetCard,card_univ,Fintype.card_fin]
      exact Nat.choose_le_pow _ _
    have b := (Nat.cast_le (α:=ℝ)).mpr (card_biUnion_le (s:=P) (t:=D))
    rw [Nat.cast_sum] at b
    refine b.trans ((sum_le_sum (fun S _ => low S)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by positivity)
  have sub : A ⊆ E ∪ P.biUnion D :=
    fun e he => by by_cases ok : e ∈ P.biUnion D <;> simp [E,ok,he]
  exact le_trans (by exact_mod_cast (card_le_card sub).trans (card_union_le _ _)) (add_le_add bound cost)

end
end Ulam.Odd.High
