import Conjectures.ErdosFaudreeOrdmanSixGram

namespace ErdosFaudreeOrdmanRectangle.Allocation.Six.Design
open Finset Lift Packing
noncomputable section

structure Bounds (i j : Mask) : Prop where
  lo : 18/100 ≤ G i j
  hi : G i j ≤ 1
  denom : 0 < B i j
  sq : B i j ^ 2 ≤ 2 * H i * H j * L i j * L j i
  cost : T^2 ≤ adjusted v H i j
  slope_le : R i j ≤ 11/10
  mid : 7/10 - G i j * (7/10) - K ≤ 2/5 * R i j * B i j
  endpt : 1 - G i j * (1414/1000) - K ≤ R i j * B i j
  last : 1 - G i j * (1414/1000) - K ≤ B i j

theorem r_nn (i j : Mask) : 0 ≤ R i j := by unfold R; positivity

theorem hcost {i j : Mask} (g : G i j ≤ 1) {r : ℝ}
    (c : r^2 * (H i * H j) ≤ (1-G i j)^2) : r ≤ adjusted v H i j := by
  rw [adjusted,gram_eq,le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos (pos i) (pos j)))]
  apply le_of_sq_le_sq _ (sub_nonneg.mpr g)
  rw [mul_pow,Real.sq_sqrt (mul_pos (pos i) (pos j)).le]
  exact c

set_option maxHeartbeats 600000 in
theorem bounds {i j : Mask} (ne : i ≠ j) (hm : meet (masks 6) i j) : Bounds i j := by
  obtain ⟨lo,hi,hb,hs,hc,hr,hm',he,hl⟩ := codes ne hm
  let a := i.card
  let b := j.card
  let d := (i ∩ j).card
  let g : ℝ := prod a b d
  let y : ℝ := den a b d
  let r : ℝ := slope a b
  have lo' : 18000000 ≤ g := by dsimp only [g]; exact_mod_cast lo
  have hi' : g ≤ 100000000 := by dsimp only [g]; exact_mod_cast hi
  have hg : G i j ≤ 1 := by change g/100000000 ≤ 1; linarith
  refine ⟨?_,hg,?_,?_,?_,?_,?_,?_,?_⟩
  · change 18/100 ≤ g/100000000
    linarith
  · have hy : 0 < y := by dsimp only [y]; exact_mod_cast hb
    change 0 < y/100000000
    positivity
  · have h : y^2 * 100000000 ≤
        2 * (room a:ℝ) * room b * price a b d * price b a d := by dsimp only [y]; exact_mod_cast hs
    rw [L,L,inter_comm j i]
    change (y/100000000)^2 ≤ 2 * ((room a:ℝ)/100000000) * ((room b:ℝ)/100000000) *
      ((price a b d:ℝ)/10000) * ((price b a d:ℝ)/10000)
    linarith only [h]
  · apply hcost hg
    have h : (1000:ℝ)^4 * room a * room b ≤ 985^4 * (↑(100000000 - prod a b d) : ℝ)^2 :=
      by exact_mod_cast hc
    rw [Nat.cast_sub hi] at h
    norm_num at h
    change ((1000/985:ℝ)^2)^2 * ((room a/100000000:ℝ) * (room b/100000000:ℝ)) ≤
      (1-(prod a b d:ℝ)/100000000)^2
    linarith only [h]
  · have h : r ≤ 11000 := by dsimp only [r]; exact_mod_cast hr
    change r/10000 ≤ 11/10
    linarith
  · have h : (27150000:ℝ) * 50000 ≤ 35000*g + 2*r*y := by dsimp only [g,y,r]; exact_mod_cast hm'
    change 7/10 - g/100000000*(7/10) - 857/2000 ≤ 2/5*(r/10000)*(y/100000000)
    linarith only [h]
  · have h : (57150000:ℝ) * 10000 ≤ 14140*g + r*y := by dsimp only [g,y,r]; exact_mod_cast he
    change 1 - g/100000000*(1414/1000) - 857/2000 ≤ (r/10000)*(y/100000000)
    linarith only [h]
  · have h : (57150000:ℝ) * 1000 ≤ 1414*g + 1000*y := by dsimp only [g,y]; exact_mod_cast hl
    change 1 - g/100000000*(1414/1000) - 857/2000 ≤ y/100000000
    linarith only [h]

theorem overlap {j k : Mask} (ne : j ≠ k) :
    (j ∩ k).card ≤ if j.card = k.card then j.card - 1 else min j.card k.card := by
  have h : (j ∩ k).card ≤ j.card := card_le_card inter_subset_left
  have g : (j ∩ k).card ≤ k.card := card_le_card inter_subset_right
  split
  · by_contra n
    have pos : 0 < k.card := by
      by_contra! z
      exact ne ((card_eq_zero.mp (by omega : j.card = 0)).trans
        (card_eq_zero.mp (by omega : k.card = 0)).symm)
    exact ne ((eq_of_subset_of_card_le inter_subset_left (by omega : j.card ≤ (j ∩ k).card)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega : k.card ≤ (j ∩ k).card)))
  exact le_min h g

theorem separation (i : Mask) {j k : Mask} (ne : j ≠ k) (hm : meet (masks 6) j k) :
    17 / 8 * R i j * R i k ≤ adjusted v H j k ^ 2 := by
  have ht := triple_test _ _ _ (size i) (size j) (size k)
  let d := if j.card = k.card then j.card - 1 else min j.card k.card
  have le : prod j.card k.card (j ∩ k).card ≤ prod j.card k.card d :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (overlap ne))
  have g := (codes ne hm).2.1
  have base : 17 * slope i.card j.card * slope i.card k.card * room j.card * room k.card ≤
      8 * 100000000 * (100000000 - prod j.card k.card (j ∩ k).card)^2 := by
    apply le_trans ht
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le_sub_left le _) _)
  have cast : (17:ℝ) * slope i.card j.card * slope i.card k.card * room j.card * room k.card ≤
      8 * 100000000 * (↑(100000000 - prod j.card k.card (j ∩ k).card):ℝ)^2 :=
    by exact_mod_cast base
  rw [Nat.cast_sub g] at cast
  norm_num at cast
  have hp := mul_pos (pos j) (pos k)
  rw [adjusted,gram_eq,div_pow,Real.sq_sqrt hp.le,le_div_iff₀ hp]
  unfold R H G
  linarith only [cast]

end
end ErdosFaudreeOrdmanRectangle.Allocation.Six.Design
