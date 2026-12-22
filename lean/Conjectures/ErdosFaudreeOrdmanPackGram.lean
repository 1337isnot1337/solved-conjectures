import Conjectures.ErdosFaudreeOrdmanPackDesign

/-! Clique-supported vectors for the packing bound. All coordinates
are integer multiples of one millionth. -/

namespace ErdosFaudreeOrdmanRectangle.Packing
open Finset Lift
noncomputable section
variable {q : ℕ}

def labels : ℕ → ℕ → ℕ
  | 7, 1 => 911043
  | 7, 2 => 560802
  | 7, 3 => 437035
  | 7, 4 => 371483
  | 7, 5 => 326496
  | 7, 6 => 324807
  | 7, 7 => 328850
  | 8, 1 => 917605
  | 8, 2 => 554075
  | 8, 3 => 421109
  | 8, 4 => 366060
  | 8, 5 => 309192
  | 8, 6 => 303040
  | 8, 7 => 296165
  | 8, 8 => 304753
  | _, _ => 0

def triples : ℕ → ℕ → ℕ
  | 7, 2 => 76594
  | 7, 3 => 58925
  | 7, 4 => 50000
  | 7, 5 => 44253
  | 7, 6 => 40824
  | 8, 2 => 70906
  | 8, 3 => 56666
  | 8, 4 => 44565
  | 8, 5 => 39651
  | 8, 6 => 35197
  | 8, 7 => 34503
  | _, _ => 0

def innerCode (q a b d : ℕ) :=
  d * labels q a * labels q b + commonTriples q a b d * triples q a * triples q b

abbrev Axis (q : ℕ) := Fin q ⊕ (Fin q × Fin q × Fin q)

def coord (i : Finset (Fin q)) : Axis q → ℝ
  | .inl x => if x ∈ i then (labels q i.card : ℝ)/1000000 else 0
  | .inr (x,y,z) => triple i x y z * (triples q i.card : ℝ)/1000000

theorem coord_nn (i : Finset (Fin q)) (s : Axis q) : 0 ≤ coord i s := by
  rcases s with x | ⟨x,y,z⟩
  · simp only [coord]
    split <;> positivity
  have hf (a b c) : 0 ≤ flag i a b c := by unfold flag; split <;> norm_num
  exact div_nonneg (mul_nonneg (add_nonneg (add_nonneg (hf _ _ _) (hf _ _ _))
    (hf _ _ _)) (Nat.cast_nonneg _)) (by norm_num)

private theorem inside (i : Finset (Fin q)) (x y z : Fin q)
    (h : 0 < coord i (.inr (x,y,z))) :
    x ∈ i ∧ y ∈ i ∨ y ∈ i ∧ z ∈ i ∨ z ∈ i ∧ x ∈ i := by
  by_contra! no
  have hx : flag i x y z = 0 := ite_eq_right (fun a => no.1 a.1 a.2.1)
  have hy : flag i y z x = 0 := ite_eq_right (fun a => no.2.1 a.1 a.2.1)
  have hz : flag i z x y = 0 := ite_eq_right (fun a => no.2.2 a.1 a.2.1)
  simp [coord, triple, hx, hy, hz] at h

theorem coord_clique (i j : Finset (Fin q)) (s : Axis q)
    (h : 0 < coord i s) (k : 0 < coord j s) : meet (masks q) i j := by
  simp only [meet, masks, mem_filter, mem_univ, true_and]
  rcases s with x | ⟨x,y,z⟩
  · refine ⟨x,?_,?_⟩
    · by_contra n; simp [coord,n] at h
    · by_contra n; simp [coord,n] at k
  have hi := inside i _ _ _ h
  have hj := inside j _ _ _ k
  rcases hi with h1|h1|h1 <;> rcases hj with h2|h2|h2 <;>
    first | exact ⟨x,by tauto,by tauto⟩ | exact ⟨y,by tauto,by tauto⟩ | exact ⟨z,by tauto,by tauto⟩

theorem coord_gram (i j : Finset (Fin q)) :
    gram coord i j = (innerCode q i.card j.card (i ∩ j).card : ℝ)/1000000000000 := by
  have eql (x : Fin q) : coord i (.inl x) * coord j (.inl x) =
      if x ∈ i ∩ j then (labels q i.card : ℝ) * labels q j.card / 1000000000000 else 0 := by
    simp only [coord, mem_inter]
    split_ifs <;> first | ring1 | tauto
  have eqt (x y z : Fin q) : coord i (.inr (x,y,z)) * coord j (.inr (x,y,z)) =
      triple i x y z * triple j x y z *
        ((triples q i.card : ℝ) * triples q j.card / 1000000000000) := by
    simp only [coord]
    ring
  rw [gram, Fintype.sum_sum_type]
  simp only [eql, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, Fintype.sum_prod_type,
    eqt, ← sum_mul]
  have hc := triple_count i j
  unfold count3 at hc
  rw [hc, innerCode]
  push_cast
  ring

end
end ErdosFaudreeOrdmanRectangle.Packing
