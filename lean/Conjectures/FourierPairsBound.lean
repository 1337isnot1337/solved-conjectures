import Conjectures.FourierPairsLift
import Conjectures.FourierCircuitBasic

/-! Pull the obstruction for a quotient back to the original support.
The dimension and support losses are measured at the original sparsity. -/

namespace FourierDim.Pairs
open Finset Real Filter Module
open scoped Classical
noncomputable section

private theorem spend {s missed rank labels : ℝ} (one : 1 ≤ s)
    (room : 2500 ≤ s^(0.0005:ℝ)) (gain : missed ≤ s^(0.50025:ℝ)*rank)
    (dim : rank ≤ 2*s^(0.49925:ℝ)) (size : labels ≤ s^(0.50725:ℝ)) :
    2*missed+labels ≤ 0.002*s := by
  have pos : 0 < s := by linarith
  have first : missed ≤ 2*s^(0.9995:ℝ) := calc
    _ ≤ s^(0.50025:ℝ)*(2*s^(0.49925:ℝ)) :=
      gain.trans (mul_le_mul_of_nonneg_left dim (by positivity))
    _ = _ := by rw [mul_left_comm,← rpow_add pos]; norm_num
  have second := size.trans (rpow_le_rpow_of_exponent_le one
    (show (0.50725:ℝ) ≤ 0.9995 by norm_num))
  have third : s^(0.9995:ℝ)*2500 ≤ s := calc
    _ ≤ s^(0.9995:ℝ)*s^(0.0005:ℝ) := mul_le_mul_of_nonneg_left room (by positivity)
    _ = s := by rw [← rpow_add pos,show (0.9995:ℝ)+0.0005 = 1 by norm_num,rpow_one]
  linarith only [first,second,third]

theorem quotient_bound : ∀ᶠ s : ℕ in atTop,
    ∀ {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
    (f : G → ℝ) (H : Finset G) (z : G) (D : Submodule (ZMod 2) G),
    (support f).card = s → (∀ t : G, t ≠ 0 → ∑ x, f x * f (x+t) = 0) →
    (s:ℝ) - ((support f).image D.mkQ).card ≤
      (s:ℝ)^(0.50025:ℝ) * finrank (ZMod 2) D →
    (H.card:ℝ) ≤ (s:ℝ)^(0.50725:ℝ) →
    (finrank (ZMod 2) D:ℝ) ≤ 2*(s:ℝ)^(0.49925:ℝ) →
    (let L := (H.image D.mkQ).erase 0
     (((L.powersetCard 4).filter (BadFour L)).card:ℝ) ≤ (s:ℝ)^(1.95:ℝ)) →
    ((covered H z f).card:ℝ) ≤ 0.999*s := by
  have grow := (tendsto_rpow_atTop (show (0:ℝ) < 0.0005 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [estimate,eventually_ge_atTop 1,grow.eventually_ge_atTop 2500]
    with s est one room
  intro G _ _ _ _ f H z D card corr gain size dim few
  let L := (H.image D.mkQ).erase 0
  let B := (L.powersetCard 4).filter (BadFour L)
  have clean : ∀ Q ⊆ L, Q.card = 4 → Q ∉ B → Stable L Q := by
    intro Q sub four out T inside le sum
    by_contra ne
    exact out (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,four⟩,T,inside,le,ne,sum⟩)
  have ld : L.card ≤ H.card := (card_le_card (erase_subset _ _)).trans card_image_le
  have mass : (support (push D.mkQ f)).card ≤ s :=
    (card_le_card (push_subset D.mkQ f)).trans (card_image_le.trans card.le)
  have restricted := est L B (D.mkQ z) (push D.mkQ f) ((Nat.cast_le.mpr ld).trans size)
    few clean mass (push_corr (map_add D.mkQ) corr)
  have cost_bound := spend (by exact_mod_cast one) room gain dim size
  have loss := Nat.cast_le (α:=ℝ) |>.mpr (push_cover (map_add D.mkQ) H z f)
  have sub : ((support f).image D.mkQ).card ≤ (support f).card := card_image_le
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub sub,card,Nat.cast_ofNat] at loss
  change ((covered L (D.mkQ z) (push D.mkQ f)).card:ℝ) < _ at restricted
  unfold L at restricted
  linarith only [loss,restricted,cost_bound]

end
end FourierDim.Pairs
