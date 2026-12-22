import Conjectures.ErdosFaudreeOrdmanFourBoxes
import Conjectures.ErdosFaudreeOrdmanFourLarge

/-! The sixteen checked rectangles cover all remaining parameters of
the four-arm star. Both coordinates here are in thousandths. -/

namespace ErdosFaudreeOrdmanRectangle.Four
open Finset Lift ErdosFaudreeOrdmanRectangle.Star
noncomputable section

private def Inside (l h p r : ℕ) (u v : ℝ) :=
  (l:ℝ) ≤ u ∧ u ≤ h ∧ (p:ℝ) ≤ v ∧ v ≤ r

private theorem cover {u v : ℝ} (lo : 0 ≤ u) (hi : u ≤ 10000)
    (small : 2108 ≤ v) (big : v ≤ 4000)
    (limit : u ≤ 1100 → v ≤ 3750 ∧ 2*v - 3*u ≤ 4500) :
    ∃ k, k < 16 ∧ Inside (region k).lo (region k).hi (region k).p (region k).r u v ∧
      ((region k).limited = true → 2*v - 3*u ≤ 4500) := by
  rcases le_total u 1100 with h11|h11
  · obtain ⟨vv,lim⟩ := limit h11
    rcases le_total u 700 with h7|h7
    · rcases le_total v 2550 with l255|r255
      · refine ⟨0,by decide,show Inside 0 700 2108 2550 u v from ?_,fun _ => lim⟩
        norm_num [Inside]
        exact ⟨lo,h7,small,l255⟩
      rcases le_total u 500 with h5|h5
      · refine ⟨1,by decide,show Inside 0 500 2550 3750 u v from ?_,fun _ => lim⟩
        norm_num [Inside]
        exact ⟨lo,h5,r255,vv⟩
      rcases le_total u 600 with h6|h6
      · refine ⟨2,by decide,show Inside 500 600 2550 3750 u v from ?_,fun _ => lim⟩
        norm_num [Inside]
        exact ⟨h5,h6,r255,vv⟩
      rcases le_total v 2850 with l285|r285
      · refine ⟨3,by decide,show Inside 600 700 2550 2850 u v from ?_,fun _ => lim⟩
        norm_num [Inside]
        exact ⟨h6,h7,r255,l285⟩
      refine ⟨4,by decide,show Inside 600 700 2850 3750 u v from ?_,fun _ => lim⟩
      norm_num [Inside]
      exact ⟨h6,h7,r285,vv⟩
    rcases le_total u 900 with h9|h9
    · rcases le_total v 2700 with l270|r270
      · refine ⟨5,by decide,show Inside 700 900 2108 2700 u v from ?_,fun _ => lim⟩
        norm_num [Inside]
        exact ⟨h7,h9,small,l270⟩
      rcases le_total u 800 with h8|h8
      · rcases le_total v 3050 with l305|l305
        · refine ⟨6,by decide,show Inside 700 800 2700 3050 u v from ?_,fun _ => lim⟩
          norm_num [Inside]
          exact ⟨h7,h8,r270,l305⟩
        refine ⟨7,by decide,show Inside 700 800 3050 3750 u v from ?_,fun _ => lim⟩
        norm_num [Inside]
        exact ⟨h7,h8,l305,vv⟩
      rcases le_total v 3100 with l310|l310
      · refine ⟨8,by decide,show Inside 800 900 2700 3100 u v from ?_,fun _ => lim⟩
        norm_num [Inside]
        exact ⟨h8,h9,r270,l310⟩
      refine ⟨9,by decide,show Inside 800 900 3100 3750 u v from ?_,fun _ => lim⟩
      norm_num [Inside]
      exact ⟨h8,h9,l310,vv⟩
    rcases le_total v 2850 with l285|r285
    · refine ⟨10,by decide,show Inside 900 1100 2108 2850 u v from ?_,fun _ => lim⟩
      norm_num [Inside]
      exact ⟨h9,h11,small,l285⟩
    refine ⟨11,by decide,show Inside 900 1100 2850 3750 u v from ?_,fun _ => lim⟩
    norm_num [Inside]
    exact ⟨h9,h11,r285,vv⟩
  rcases le_total u 1600 with h16|h16
  · rcases le_total v 3050 with l305|r305
    · rcases le_total u 1350 with h13|h13
      · refine ⟨12,by decide,show Inside 1100 1350 2108 3050 u v from ?_,fun h => False.elim (Bool.false_ne_true h)⟩
        norm_num [Inside]
        exact ⟨h11,h13,small,l305⟩
      refine ⟨13,by decide,show Inside 1350 1600 2108 3050 u v from ?_,fun h => False.elim (Bool.false_ne_true h)⟩
      norm_num [Inside]
      exact ⟨h13,h16,small,l305⟩
    refine ⟨14,by decide,show Inside 1100 1600 3050 4000 u v from ?_,fun h => False.elim (Bool.false_ne_true h)⟩
    norm_num [Inside]
    exact ⟨h11,h16,r305,big⟩
  refine ⟨15,by decide,show Inside 1600 10000 2108 4000 u v from ?_,fun h => False.elim (Bool.false_ne_true h)⟩
  norm_num [Inside]
  exact ⟨h16,hi,small,big⟩

variable {Y : Face → Face → ℝ}

theorem region_exists (h : Dual (masks 4) Y)
    (ha : ∀ i : Fin 4, 527/1000 ≤ Y univ {i})
    (other : -Y univ univ ≤ 11/10 → (∑ i : Fin 4, Y univ {i}) < 3/4 + 3*top (-Y univ univ)) :
    ∃ k, k < 16 ∧ Inputs (region k) Y := by
  let u := -1000 * clipped Y univ univ
  let v := 1000 * ∑ i : Fin 4, clipped Y univ {i}
  have arm (i : Fin 4) : clipped Y univ {i} = Y univ {i} :=
    max_eq_right (by linarith only [ha i])
  have lo : 0 ≤ u := by unfold u; linarith only [h.clipped_diag univ]
  have hi : u ≤ 10000 := by unfold u; linarith only [clipped_ge Y univ univ]
  have small : 2108 ≤ v := by
    have hs := sum_le_sum (s:=univ) fun i _ => ha i
    norm_num at hs
    simp only [v,arm]
    linarith only [hs]
  have big : v ≤ 4000 := by
    have hs := sum_le_sum (s:=univ) fun i _ => h.clipped_le univ ({i} : Face)
    norm_num at hs
    unfold v
    linarith only [hs]
  have limit (hu : u ≤ 1100) : v ≤ 3750 ∧ 2*v - 3*u ≤ 4500 := by
    unfold u clipped at hu
    have hc : clipped Y univ univ = Y univ univ := by
      unfold clipped
      apply max_eq_right
      by_contra! ht
      rw [max_eq_left ht.le] at hu
      norm_num at hu
    have hl := other (by rw [← hc]; exact (by unfold clipped; linarith only [hu]))
    simp only [v,u,arm,hc]
    unfold top at hl
    constructor
    · linarith only [hl,min_le_left (1:ℝ) ((1 + -Y univ univ)/2)]
    linarith only [hl,min_le_right (1:ℝ) ((1 + -Y univ univ)/2)]
  obtain ⟨k,hk,⟨a,b,c,d⟩,he⟩ := cover lo hi small big limit
  refine ⟨k,hk,?_,a,b,c,d,?_⟩
  · intro i
    change Fin 4 at i
    change ((527:ℕ):ℝ) ≤ 1000 * clipped Y univ {i}
    rw [arm]
    push_cast
    linarith only [ha i]
  intro hl
  have hv := he hl
  unfold v u at hv
  change 2*(∑ i : Fin 4, clipped Y univ {i})+3*clipped Y univ univ ≤ 9/2
  linarith only [hv]

end
end ErdosFaudreeOrdmanRectangle.Four
