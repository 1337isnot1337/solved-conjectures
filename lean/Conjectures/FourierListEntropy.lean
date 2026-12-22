import Conjectures.FourierListChannel
import Conjectures.FourierListResult
import Conjectures.FourierInfoTransfer

/-! The conditional list bound from Lemma 8 for one step out of a
fixed starting vertex. Inputs may be parallel edges with repeated labels. -/

namespace FourierDim.Info
open Finset Real Filter
noncomputable section

theorem recorded_bound (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {q : ℕ},
      Fintype.card Y = n → 0 < q → (n:ℝ)^(0.495:ℝ) ≤ q →
      ∀ {X O : Type} [Fintype X] [Fintype O] {p : X → ℝ} {L : X → O → ℝ},
      Law p → (∀ i, Law (L i)) → ∀ y : X → Y,
      (∀ j, push p y j ≤ C * (n:ℝ)^(-0.506:ℝ)) →
      (∑ o, mix p L o * KL (recorded q p L y o)
        (fun _ => (Fintype.card (Fin q → Y) : ℝ)⁻¹)) ≤
      (n:ℝ)^(-0.00025:ℝ) + (1-0.0000625) * ∑ i, p i * KL (L i) (mix p L) := by
  filter_upwards [hidden_list C] with n bound Y fy dy q card hq size X O fx fo p L hp hL y cap
  have m := hp.mix_law hL
  have a := hp.push_law y
  rw [← post_kl hp hL]
  calc
    _ ≤ ∑ o, mix p L o * ((n:ℝ)^(-0.00025:ℝ) +
        (1-0.0000625) * KL (post p L o) p) := by
      refine sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ?_ (m.nn o)
      have b := post_law hp hL o
      have d := b.push_law y
      have h := post_ac hp hL o
      exact (bound card hq size _ _ a.nn a.mass d.nn d.mass (ac_push b hp h y) cap).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (kl_push b hp h y)
          (by norm_num : (0:ℝ) ≤ 1-0.0000625)) _)
    _ = _ := by
      simp only [mul_add,sum_add_distrib,← sum_mul,m.mass,one_mul]
      rw [mul_sum]
      exact congrArg (_ + ·) (sum_congr rfl fun o _ => by ring)

end
end FourierDim.Info
