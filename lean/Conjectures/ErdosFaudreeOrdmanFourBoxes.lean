import Conjectures.ErdosFaudreeOrdmanStarTransfer
import Conjectures.ErdosFaudreeOrdmanFourStarCoordinates

/-! The sixteen rectangles for the four-arm test, and the lower bound
on the Gram entries after rounding the mixture down to units of 10⁻⁸. -/

namespace ErdosFaudreeOrdmanRectangle.Four
open Finset Lift ErdosFaudreeOrdmanRectangle.Star
noncomputable section

private structure Params where
  lo : ℕ
  hi : ℕ
  p : ℕ
  r : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

private def params : ℕ → Params
  | 0 => ⟨0,700,2108,2550,129979136,40260301,0,708979659⟩
  | 1 => ⟨0,500,2550,3750,355870417,91978925,0,276213883⟩
  | 2 => ⟨500,600,2550,3750,116840506,22797556,0,791969269⟩
  | 3 => ⟨600,700,2550,2850,83740722,16477356,0,850349853⟩
  | 4 => ⟨600,700,2850,3750,121831434,22256347,0,789143177⟩
  | 5 => ⟨700,900,2108,2700,85756475,28499888,133542211,666701762⟩
  | 6 => ⟨700,800,2700,3050,84719829,17328099,0,845967775⟩
  | 7 => ⟨700,800,3050,3750,104532906,17845866,0,824083632⟩
  | 8 => ⟨800,900,2700,3100,65687641,18059433,0,862074626⟩
  | 9 => ⟨800,900,3100,3750,91479618,15804345,0,845303000⟩
  | 10 => ⟨900,1100,2108,2850,40756124,14136596,575213296,327484196⟩
  | 11 => ⟨900,1100,2850,3750,79864206,19022057,0,844047566⟩
  | 12 => ⟨1100,1350,2108,3050,26363792,9259594,747074872,189522961⟩
  | 13 => ⟨1350,1600,2108,3050,19823732,8671528,792146584,153343573⟩
  | 14 => ⟨1100,1600,3050,4000,81086556,24880825,0,819390145⟩
  | 15 => ⟨1600,10000,2108,4000,23021242,8852090,786616495,154953905⟩
  | _ => ⟨0,0,0,0,0,0,0,0⟩

def region (k : ℕ) : Box :=
  let u := params k
  ⟨4,527,1,7,u.lo,u.hi,u.p,u.r,u.a,u.b,u.c,u.d,decide (u.hi ≤ 1100)⟩

def mix (B : Box) (i j l : ℕ) :=
  (B.c*starGram true i j l + B.d*starGram false i j l)*1000 / B.theta

theorem theta_pos {k : ℕ} (hk : k < 16) : 0 < (region k).theta := by
  have all : ∀ i : Fin 16, 0 < (region i.val).theta := by decide +kernel
  exact all ⟨k,hk⟩

theorem mixed_coordinates {k : ℕ} (hk : k < 16) :
    ∃ v : Face → StarAxis → ℝ, Allocation.Coordinates (masks 4) v ∧
      ∀ i j : Face, meet (masks 4) i j → i ≠ j → i.card ≤ j.card →
        (mix (region k) i.card j.card (i∩j).card : ℝ) ≤ 10^8 * Packing.gram v i j := by
  let B := region k
  have hp : 0 < (B.c:ℝ)+B.d := by exact_mod_cast (theta_pos hk)
  obtain ⟨v,a,h⟩ := star_coordinates _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hp
  refine ⟨v,a,fun i j hm hn hr => ?_⟩
  have eq : (mix B i.card j.card (i∩j).card:ℝ) * (B.c+B.d : ℝ) ≤
      (B.c*(starGram true i.card j.card (i∩j).card:ℝ) +
        B.d*(starGram false i.card j.card (i∩j).card:ℝ))*1000 := by
    unfold mix Box.theta
    exact_mod_cast Nat.div_mul_le_self _ _
  apply le_of_mul_le_mul_right _ hp
  change (mix B _ _ _:ℝ) * _ ≤ _
  linarith only [eq,h i j hm hn hr]

end
end ErdosFaudreeOrdmanRectangle.Four
