import Conjectures.UlamLowDefs

namespace Ulam.Low
open Finset Function PCF
open scoped Classical
noncomputable section

variable {n k : ℕ} {S : Fin k → Side n} {u v w : Fin k → ℝ}

theorem Caps.upos (c : Caps S u v w) (i : Fin k) : 0 < u i := by
  obtain ⟨e,he⟩ := c.active i
  have p : 0 < ((S i).filter fun t => t 1 = e 1).card :=
    card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
  exact pos_of_mul_pos_left (lt_of_lt_of_le (by exact_mod_cast p) (c.y i (e 1)))
    (Nat.cast_nonneg _)

theorem Caps.bill_pos (c : Caps S u v w) (i : Fin k) : 0 < bill S u v w i := by
  have a (j) : 0 ≤ v j ∧ 0 ≤ w j := by
    obtain ⟨e,_⟩ := c.active j
    have p : 0 < ((S j).card:ℝ) := by exact_mod_cast card_pos.mpr (c.active j)
    exact ⟨nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (c.x j (e 0))) p,
      nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (c.pair j (e 0) (e 2))) p⟩
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (c.upos i)
    (mul_nonneg (by positivity) (prod_nonneg fun j _ => (a j).1)))
    (mul_nonneg (by positivity) (prod_nonneg fun j _ => (a j).2))

theorem Caps.rate_pos (c : Caps S u v w) (hk : 0 < k) : 0 < rate S u v w := by
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  exact mul_pos (by positivity) (sum_pos (fun i _ => c.bill_pos i) univ_nonempty)

end
end Ulam.Low
