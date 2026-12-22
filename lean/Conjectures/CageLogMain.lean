import Conjectures.CageLogSum

namespace MooreGap.Cage.Log
open Roots Finset Real Filter
open scoped Classical

/-- The even tree moments leave insufficient room in the logarithm of
the nonzero product for the specified mass near the roots of p₍₂₅₆₎. -/
theorem impossible {z D : ℝ} (hz : 2 ≤ z) (hD : 2 < D) :
    ∀ᶠ m : ℕ in atTop, ∀ {V : Type} [Fintype V] [Nonempty V]
      (x : V → ℝ) (B : Finset V),
      (∀ v, |x v| ≤ D) →
      (∀ i : ℕ, 2*i ≤ m →
        (∑ v, p (2*i) (x v)) = (Fintype.card V:ℝ) * (z⁻¹)^i) →
      1 ≤ ∏ v ∈ univ.filter (fun v => p 256 (x v) ≠ 0), |z^128 * p 256 (x v)| →
      (256.5:ℝ) * Fintype.card V ≤ ((m:ℝ)+1) * B.card →
      (∀ v ∈ B, p 256 (x v) ≠ 0 ∧
        |p 256 (x v)| ≤ z^(-(49948/100000:ℝ)*(m:ℝ))) →
      ((univ.filter fun v => p 256 (x v) = 0).card:ℝ) * ((m:ℝ)+1) ≤ Fintype.card V →
      False := by
  obtain ⟨a,M,upperPoly,cost⟩ := certificate hz
  obtain ⟨C,hc,hb⟩ := bounded hD a M
  obtain ⟨j,hj⟩ := exists_nat_gt (1000*C)
  filter_upwards [eventually_ge_atTop (2*M), eventually_ge_atTop (2*j),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (100000*(C+1))] with m hM hj' hm
  intro V _ _ x B hd tr prod large near small
  have each (v : V) := point hz hc hm hj.le (hb _ (hd v)) (upperPoly _)
    (v ∈ B) (near v)
  have s := sum_le_sum (s:=univ) fun v _ => each v
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    univ_inter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← sum_div] at s
  have lo := product hz (fun v => p 256 (x v)) prod
  have mid := poly_sum tr hM cost
  have high := square_sum hz tr hj'
  have zero := zero_budget hc (Nat.cast_nonneg _) hm small
  have gain := saving_large hz (Nat.cast_pos.mpr (Fintype.card_pos (α:=V))) large
  linarith only [lo,mid,high,zero,gain,s]

end MooreGap.Cage.Log
