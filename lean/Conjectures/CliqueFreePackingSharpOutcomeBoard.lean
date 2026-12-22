import Conjectures.CliqueFreePackingSharpChange

/-! On the remaining board the inverse survival sum equals the
restored row statistic. For the rectangles, pass from the raw
nonnegative updates to the smaller post-deletion weights. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

private theorem box_mono {I J K : Type} {T T' : Finset K} (h : T ⊆ T') (r : K → I)
    (s : K → J) (X : Finset I) (Y : Finset J) :
    box T r s X Y ⊆ box T' r s X Y := filter_subset_filter _ h

namespace Step.Valid
variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V] {k : ℕ}
    {s : Step B k V} {U μ r ε : ℝ} {b : B} (h : s.Valid)
include h

theorem order_change [DecidableEq B] (means : MeanScale s.a U r μ ε) (safe : Safety s.D s.f s.q s.a U μ)
    (test : |rowFlag s.q s.D s.f b (kept s.G s.D s.ω) -
      mean (law s.q) (rowFlag s.q s.D s.f b)| ≤ s.a.E/10) :
    |(∑ j ∈ (s.after b).rows, 1/(k*s.next.πr b j)) -
      ∑ j ∈ (s.D b).rows, 1/(k*s.f.πr b j)| ≤ s.a.E := by
  have hk : 0 < k := by exact_mod_cast safe.k_pos
  have lo (j) (hj : j ∈ (s.D b).rows) : U⁻¹ ≤ s.f.πr b j := by
    rw [← one_div,div_le_iff₀ means.scale.pos]
    exact safe.lower b (.inl j) (inl_mem_disjSum.mpr hj)
  obtain ⟨l,u⟩ := h.rare.row_test hk (inv_pos.mpr means.scale.pos) lo
  have le := means.row le_rfl
  rw [← s.row_eq,abs_le]
  rw [abs_le] at test
  constructor <;> linarith only [l,u,le,safe.tails.err,test.1,test.2]

theorem rectangle_change (he : 0 ≤ s.a.E) (Z : Cell B k V → ℝ) (hz : ∀ i, s.M i ≤ Z i)
    {X : Finset (Fin k)} {Y : Finset V}
    (test : |(∑ i ∈ box (support s.D b) row col X Y, s.f.w i*(Z i*flag s.q s.N i s.ω)) -
      ∑ i ∈ box (support s.D b) row col X Y, s.f.w i| ≤ s.a.E/20*(max X.card Y.card : ℕ)) :
    (∑ i ∈ box (support s.after b) row col X Y, s.next.w i) ≤
      (∑ i ∈ box (support s.D b) row col X Y, s.f.w i) +
        s.a.E*max (X.card:ℝ) (Y.card:ℝ) := by
  have nn (i) := (h.rare.flag_bound i s.ω).1
  have sub : support s.after b ⊆ support s.D b := advance_subset _ _ _ _ b
  calc
    _ ≤ ∑ i ∈ box (support s.after b) row col X Y, s.f.w i*(Z i*flag s.q s.N i s.ω) := by
      refine sum_le_sum fun i _ => (h.rect i).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hz i) (nn i)) (h.raw_nonneg i)
    _ ≤ ∑ i ∈ box (support s.D b) row col X Y, s.f.w i*(Z i*flag s.q s.N i s.ω) :=
      sum_le_sum_of_subset_of_nonneg (box_mono sub _ _ _ _) fun i _ _ =>
        mul_nonneg (h.raw_nonneg i) (mul_nonneg ((h.nonneg i).trans (hz i)) (nn i))
    _ ≤ _ := by
      rw [add_comm,← sub_le_iff_le_add]
      refine (abs_le.mp test).2.trans ?_
      rw [Nat.cast_max]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Step.Valid
end
end CliqueFreePacking.Sharp
