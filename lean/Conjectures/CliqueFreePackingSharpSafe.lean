import Conjectures.CliqueFreePackingSharpStep

/-! Original-weight growth and residual load control after pruning. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

namespace Step.Valid
variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {s : Step B k V} {b : B} {z : Fin k ⊕ V} {i j : Cell B k V}

variable (h : s.Valid)
include h

theorem raw_nonneg (i : Cell B k V) : 0 ≤ s.f.w i := by
  by_cases hi : i ∈ support s.D i.1
  · obtain ⟨_,hr,hc,_⟩ := supported_iff.mp hi
    exact mul_nonneg (mul_nonneg (h.pi _ _ (inl_mem_disjSum.mpr hr))
      (h.pi _ _ (inr_mem_disjSum.mpr hc))) (h.weight i)
  simp [Weights.w,h.off _ hi]

theorem rect (i : Cell B k V) :
    s.next.w i ≤ s.f.w i * s.M i * flag s.q s.N i s.ω := by
  by_cases hi : i ∈ support s.D i.1
  · obtain ⟨_,hr,hc,_⟩ := supported_iff.mp hi
    have h₁ := h.pi_nonneg (b:=i.1) (z:=.inl (row i)) (inl_mem_disjSum.mpr hr)
    have h₂ := h.pi_nonneg (b:=i.1) (z:=.inr (col i)) (inr_mem_disjSum.mpr hc)
    have nn := mul_nonneg (mul_nonneg (h.raw_nonneg i) (h.nonneg i))
      (h.rare.flag_bound i s.ω).1
    let ω := kept s.G s.D s.ω
    have hrow : 0 < 1-∑ j ∈ rowSet s.D i, s.q j := h.rate_pos _ (.inl (row i))
    have hcol : 0 < 1-∑ j ∈ colSet s.D i, s.q j := h.rate_pos _ (.inr (col i))
    have u : s.next.πr i.1 (row i) = s.f.πr i.1 (row i) *
        (1-∑ j ∈ rowSet s.D i, s.q j) := rfl
    have v : s.next.πc i.1 (col i) = s.f.πc i.1 (col i) *
        (1-∑ j ∈ colSet s.D i, s.q j) := rfl
    calc
      _ ≤ s.next.πr i.1 (row i) * s.next.πc i.1 (col i) * s.pre i :=
        mul_le_mul_of_nonneg_left (h.bounded i) (mul_nonneg h₁ h₂)
      _ = s.f.w i * s.M i * flag s.q s.N i s.ω *
          (clear (rowSet s.D i) ω * clear (colSet s.D i) ω) := by
        rw [u,v,pre,cellRetained,retain,retain,Weights.w]
        unfold ω row col
        field_simp
      _ ≤ _ := mul_le_of_le_one_right nn
        ((mul_le_of_le_one_left (clear_bounds _ _).1 (clear_bounds _ _).2).trans
          (clear_bounds _ _).2)
  simp [Weights.w,h.off _ hi,h.next_off hi]

theorem growth (i : Cell B k V) :
    s.next.w i ≤ s.f.w i * s.M i / idleMass s.q (s.N i) := by
  refine (h.rect i).trans ?_
  rw [flag,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (mul_nonneg (h.raw_nonneg i) (h.nonneg i))
      (clear_bounds _ _).2) (idle_pos h.rare.lt_one _).le

variable [DecidableEq V]

omit h in
theorem subset_neighbors (hi : i ∈ support s.D i.1) :
    boardNeighbors s.G s.after i ⊆ s.N i := by
  intro j hj
  exact mem_trimmed.mpr ⟨hi,advance_neighbors _ _ _ _ _ hj⟩

theorem decrease (hi : i ∈ support s.D i.1) :
    Drift.load (boardNeighbors s.G s.after) s.next.x i ≤ s.pressure i := by
  refine (sum_le_sum (s:=boardNeighbors s.G s.after i) (fun j _ => h.bounded j)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_neighbors hi) (fun j _ _ => h.pre_nonneg j)

theorem load_bound (hR : 0 ≤ s.a.R) (i : Cell B k V) :
    mass s.next.x (trimmed s.G s.after i) ≤ s.a.R := by
  by_cases hi : i ∈ support s.after i.1
  · rw [trimmed,ite_eq_left hi]
    exact (h.decrease (advance_subset _ _ _ _ _ hi)).trans
      (h.alive ((h.support_iff _).mp hi)).2
  simpa [trimmed,hi,mass] using hR

theorem count_bound (hi : i ∈ support s.after i.1) : (s.next.counter i : ℝ)+1 ≤ s.a.K :=
  (h.alive ((h.support_iff _).mp hi)).1

theorem remaining_bound (hi : i ∈ support s.D i.1) :
    remaining (boardNeighbors s.G s.after) s.next s.a.K i ≤
      ∑ j ∈ s.N i, s.pre j * (s.a.K-s.f.counter j-s.mark j) := by
  have pos (j : Cell B k V) (hj : j ∈ s.N i) :
      0 ≤ s.a.K-s.f.counter j-s.mark j := by
    rw [sub_sub,← h.inc_eq]
    exact sub_nonneg.mpr (h.count (neighbor_mem (mem_trimmed.mp hj).2))
  refine (sum_le_sum_of_subset_of_nonneg (subset_neighbors hi)
    (fun j hj _ => mul_nonneg (h.pre_nonneg j) (pos j hj))).trans' ?_
  refine sum_le_sum fun j hj => ?_
  rw [h.inc_eq,← sub_sub]
  exact mul_le_mul_of_nonneg_right (h.bounded j) (pos j (subset_neighbors hi hj))

end Step.Valid
end
end CliqueFreePacking.Sharp
