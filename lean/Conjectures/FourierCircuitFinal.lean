import Conjectures.FourierCircuitEstimate
import Conjectures.FourierCircuitStep

namespace FourierDim
open Filter Real Finset Module Circuits
open scoped Classical

/-- Small quotient for the pair-sum argument of Lemma 4. Both estimates
are uniform in the dimension of the ambient vector space. -/
theorem sparse_quotient : ∀ᶠ s : ℝ in atTop,
    ∀ {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
    (H : Finset G), (H.card:ℝ) ≤ s^(0.50725:ℝ) →
    ∃ D : Submodule (ZMod 2) G, (finrank (ZMod 2) D:ℝ) ≤ 2*s^(0.49925:ℝ) ∧
      (let L := (H.image D.mkQ).erase 0
       (((L.powersetCard 4).filter (BadFour L)).card:ℝ) ≤ s^(1.95:ℝ)) := by
  have grow := tendsto_rpow_atTop (show (0:ℝ) < 0.06825 by norm_num)
  filter_upwards [eventually_ge_atTop 1,sample_small,grow.eventually_ge_atTop (7^7)]
    with s one small big
  intro G _ _ _ _ H size
  have pos : 0 < s := zero_lt_one.trans_le one
  have up : s^(-0.008:ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos one (by norm_num)
  obtain ⟨D,rank,rare⟩ := sparse_image H (by positivity) up
    (by positivity : 0 < s^(0.06:ℝ))
    ((mul_le_mul_of_nonneg_right size (exp_pos _).le).trans small)
  refine ⟨D,rank.trans ?_,rare_four rare (notMem_erase _ _) ?_ one big⟩
  · refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right size (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    rw [← rpow_add pos]
    norm_num
  exact le_trans (Nat.cast_le.mpr (card_erase_le.trans card_image_le)) size

end FourierDim
