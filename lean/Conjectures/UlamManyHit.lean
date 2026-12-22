import Conjectures.UlamManyPair
import Conjectures.UlamOverlap

/-! Extend a partial common piece from two designated inputs to all remaining systems by successive permutation averages. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


open Duo

theorem append (h : Inputs H m) (hn : 0 < n) (tr : Triple F) (S : Finset (Fin k)) :
    ∃ G ⊆ F, (∀ i ∈ S, ∃ q, Carries q G (H i)) ∧
      F.card * p n m ^ S.card ≤ G.card := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨F,Subset.refl _,by simp,by simp⟩
  | @insert i S outside ih =>
    obtain ⟨G,sub,into,large⟩ := ih
    obtain ⟨q,D,ds,ok,cnt⟩ := overlap (fun e he => tr e (sub he)) (h i).1
    rw [Fintype.card_fin,(h i).2] at cnt
    have high := cnt.trans (Nat.mul_le_mul_left _ (Nat.choose_le_pow n 3))
    refine ⟨D,ds.trans sub,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact ⟨q,ok⟩
      obtain ⟨r,hr⟩ := into j hj
      exact ⟨r,fun e he => hr _ (ds he)⟩
    rw [card_insert_of_notMem outside,pow_succ,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right large (by unfold p; positivity)).trans ?_
    rw [p,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact_mod_cast high

theorem complete (h : Inputs H m) (hn : 0 < n)
    {i j : Fin k} (ne : i ≠ j) (sub : F ⊆ H i) (into : ∃ q, Carries q F (H j)) :
    ∃ G, Piece H G ∧ F.card * p n m ^ (k-2) ≤ G.card := by
  let S := (univ : Finset (Fin k)) \ {i,j}
  have size : S.card = k-2 := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair ne]
  obtain ⟨G,gs,all,cnt⟩ := append h hn (F:=F) (fun e he => (h i).1 _ (sub he)) S
  rw [size] at cnt
  refine ⟨G,?_,cnt⟩
  intro l
  by_cases li : l = i
  · subst l
    refine ⟨Equiv.refl _,?_⟩
    intro e he
    simpa using sub (gs he)
  by_cases lj : l = j
  · subst l
    obtain ⟨q,ok⟩ := into
    exact ⟨q,fun e he => ok _ (gs he)⟩
  exact all l (mem_sdiff.mpr ⟨mem_univ _,by simp [li,lj]⟩)

end
end Ulam.Many
