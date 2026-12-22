import Conjectures.UlamPartial

/-! At the first stopping time the cover splits the original edges among three sets. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {n m s h j : ℕ} {A B F : System (Fin n)} {C S T : Finset (Fin n)}
  {x y : Fin n} {p : Equiv.Perm (Fin n)} {t c u z : ℝ}


def double (A : System (Fin n)) (T : Finset (Fin n)) :=
  A.filter fun e => 2 ≤ (e ∩ T).card

theorem strip (coverC : Covers A C) (S : Finset (Fin n)) (F : System (Fin n))
    (away : ∀ x ∈ C, x ∉ S → x ∉ supp F) :
    A.card ≤ (double A (C ∪ supp F)).card + ∑ x ∈ S, degree A x +
      ∑ x ∈ C \ S, (link (free A C F x) x).card := by
  let L := fun x => A.filter (fun e => x ∈ e)
  let R := fun x => (free A C F x).filter (fun e => x ∈ e)
  have sub : A ⊆ double A (C ∪ supp F) ∪ S.biUnion L ∪ (C \ S).biUnion R := by
    intro e he
    obtain ⟨x,xe,xc⟩ := coverC e he
    by_cases xs : x ∈ S
    · exact mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨x,xs,mem_filter.mpr ⟨he,xe⟩⟩))
    by_cases dis : Disjoint e (supp F ∪ C.erase x)
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨x,mem_sdiff.mpr ⟨xc,xs⟩,mem_filter.mpr ⟨mem_avoid.mpr ⟨he,dis⟩,xe⟩⟩)
    obtain ⟨y,ye,yf⟩ := not_disjoint_iff.mp dis
    have ye' : y ≠ x ∧ y ∈ C ∪ supp F := by
      rcases mem_union.mp yf with f | c
      · exact ⟨fun eq => away x xc xs (eq ▸ f),mem_union_right _ f⟩
      exact ⟨(mem_erase.mp c).1,mem_union_left _ (mem_erase.mp c).2⟩
    refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he,?_⟩))
    rw [← card_pair ye'.1]
    exact card_le_card (insert_subset (mem_inter.mpr ⟨ye,ye'.2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨xe,mem_union_left _ xc⟩)))
  have r : ((C \ S).biUnion R).card ≤ ∑ x ∈ C \ S, (link (free A C F x) x).card := by
    refine card_biUnion_le.trans (sum_le_sum ?_)
    exact fun x _ => (degree_link _ x).le
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)) r))

theorem alternatives (u : Big n m t) (a : Triple A) (b : Triple B)
    (ca : A.card = m) (cb : B.card = m)
    (deg : ∀ y, (degree B y:ℝ) ≤ n*(log n)^2)
    (miss : ¬ Hit A B z) (cap : z ≤ t*log n/200)
    (coverC : Covers A C) (few : (C.card:ℝ) ≤ 3*t*log n) :
    (∃ T, (T.card:ℝ) ≤ 10*t*log n ∧ m ≤ 2*(double A T).card) ∨
    (∃ S : Finset (Fin n), (S.card:ℝ) ≤ (log n)^2 ∧
      (m:ℝ)/4 ≤ ∑ x ∈ S, (degree A x:ℝ)) := by
  obtain ⟨S,_,F,fewS,fewF,stop⟩ := first_stop u a b cb deg miss cap C
  have part := strip coverC S F (fun x xc xs => (stop x xc xs).1)
  rw [ca] at part
  let T := C ∪ supp F
  have size : (T.card:ℝ) ≤ 10*t*log n := by
    have join : (T.card:ℝ) ≤ C.card + ((supp F).card:ℝ) := by exact_mod_cast card_union_le C (supp F)
    linarith only [few,fewF,join,u.unit]
  by_cases big : m ≤ 2*(double A T).card
  · exact .inl ⟨T,size,big⟩
  have left : 2*((double A T).card:ℝ) < m := by exact_mod_cast lt_of_not_ge big
  have few' : ((C \ S).card:ℝ) ≤ 3*t*log n :=
    (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans few
  have loss := sum_le_sum (s:=C \ S) (fun x hx => (stop x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2).2)
  rw [sum_const,nsmul_eq_mul] at loss
  have pn := u.pn
  have pl := u.pl
  have pt := u.pt
  have maxLoss : ((C \ S).card:ℝ)*(n*t/(50*log n)) ≤ (m:ℝ)/4 := by
    rw [u.mass]
    refine (mul_le_mul_of_nonneg_right few' (by positivity : 0 ≤ n*t/(50*log n))).trans ?_
    field_simp
    norm_num
  have count : (m:ℝ) ≤ (double A T).card + ∑ x ∈ S, (degree A x:ℝ) +
      ∑ x ∈ C \ S, ((link (free A C F x) x).card:ℝ) := by exact_mod_cast part
  exact .inr ⟨S,fewS,by linarith only [count,loss,maxLoss,left]⟩

end
end Ulam.Duo
