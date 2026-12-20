import Conjectures.FourierPlanesHeavy

/-! Most centers admit a positive fraction of second labels. -/

namespace FourierDim.Planes
open Finset Energy Real
open scoped Classical
noncomputable section

theorem budget {s : ℝ} (one : 1 ≤ s) (room : 40000 ≤ s^(0.00025:ℝ)) :
    4*s^(0.99975:ℝ) ≤ 0.0001*s := by
  have pos : 0 < s := by linarith
  have pay := mul_le_mul_of_nonneg_left room (show 0 ≤ s^(0.99975:ℝ) by positivity)
  rw [← rpow_add pos,show (0.99975:ℝ)+0.00025 = 1 by norm_num,rpow_one] at pay
  linarith only [pay]

theorem spare_card {I : Type} [DecidableEq I] (U V : Finset I) :
    (U.card:ℝ) ≤ (U \ V).card + (V.card:ℝ) := by
  exact_mod_cast (card_le_card_sdiff_add_card (s:=U) (t:=V))

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {S : Finset G} {s : ℝ} {a : G}

theorem starts_count (card : (S.card:ℝ) = s)
    (pay : 4*s^(0.99975:ℝ) ≤ 0.0001*s)
    (few : ((high S s 1.00125).card:ℝ) ≤ 4*s^(0.99975:ℝ)) :
    0.9*s ≤ (starts S s).card := by
  unfold starts
  have pos : 0 ≤ s := card ▸ Nat.cast_nonneg _
  linarith only [pay,few,card,pos,spare_card S (high S s 1.00125)]

variable [Fintype G]

theorem choices_count (one : 1 ≤ s) (pay : 4*s^(0.99975:ℝ) ≤ 0.0001*s)
    (card : (S.card:ℝ) = s) (ha : a ∈ starts S s) (f : G → ℝ)
    (few : ((Pairs.covered (heavy S s a) a f).card:ℝ) ≤ 0.999*s) :
    0.0008*s ≤ (choices S s f a).card := by
  let C := Pairs.covered (heavy S s a) a f
  have size : ((S.erase a).card:ℝ)+1 = s := by
    rw [← card]
    exact_mod_cast card_erase_add_one (mem_sdiff.mp ha).1
  have p : 1 ≤ s^(0.99975:ℝ) := one_le_rpow one (by norm_num)
  have less := large_size (zero_lt_one.trans_le one) ha
  change (C.card:ℝ) ≤ _ at few
  change _ ≤ (((S.erase a \ C) \ large S s a).card:ℝ)
  linarith only [one,p,pay,few,less,size,spare_card (S.erase a) C,
    spare_card (S.erase a \ C) (large S s a)]

end
end FourierDim.Planes
