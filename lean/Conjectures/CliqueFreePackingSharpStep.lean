import Conjectures.CliqueFreePackingSharpPrune

/-! The advance operation removes precisely the resources with an
accepted proposal. Cancel survival of the tested resource in its
statistics, and identify support after the two deletions. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

namespace Step
variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {s : Step B k V} {b : B} {z : Fin k ⊕ V} {i j : Cell B k V}

theorem clear_kept (s : Step B k V) (X : Finset (Cell B k V)) :
    clear X (kept s.G s.D s.ω) = held (accepted s.G s.D s.ω) X := by
  simp [clear,quiet,kept,held]

variable [DecidableEq V]

theorem before_site (hz : z ∈ sites s.after b) : z ∈ sites s.D b := by
  cases z with
  | inl r => exact inl_mem_disjSum.mpr (mem_sdiff.mp (inl_mem_disjSum.mp hz)).1
  | inr v => exact inr_mem_disjSum.mpr (mem_sdiff.mp (inr_mem_disjSum.mp hz)).1

theorem survived (hz : z ∈ sites s.after b) :
    clear (line s.D b z) (kept s.G s.D s.ω) = 1 := by
  rw [clear_kept]
  cases z with
  | inl r =>
    have hr : r ∈ leftRows s.G s.D s.ω b := inl_mem_disjSum.mp hz
    exact (held_row (mem_sdiff.mp hr).1).trans (ite_eq_left hr)
  | inr v =>
    have hv : v ∈ leftCols s.G s.D s.ω b := inr_mem_disjSum.mp hz
    exact (held_col (mem_sdiff.mp hv).1).trans (ite_eq_left hv)

theorem row_eq (s : Step B k V) (b : B) :
    rowFlag s.q s.D s.f b (kept s.G s.D s.ω) =
      ∑ r ∈ (s.after b).rows, 1 / (k*s.next.πr b r) := by
  symm
  have he : (s.after b).rows ⊆ (s.D b).rows := sdiff_subset
  calc
    _ = ∑ r ∈ (s.after b).rows,
          retain s.q (line s.D b (.inl r)) (kept s.G s.D s.ω) / (k*s.f.πr b r) := by
      refine sum_congr rfl fun r hr => ?_
      have hz : Sum.inl r ∈ sites s.after b := inl_mem_disjSum.mpr hr
      rw [retain,survived hz]
      simp only [next,rateAt,div_eq_mul_inv,mul_inv]
      ring
    _ = _ := by
      apply sum_subset he
      intro r hr he'
      have e : clear (line s.D b (.inl r)) (kept s.G s.D s.ω) = 0 :=
        (s.clear_kept _).trans ((held_row hr).trans (ite_eq_right he'))
      rw [retain,e,zero_div,zero_div]

namespace Valid
variable (h : s.Valid)
include h

theorem support_iff (i : Cell B k V) : i ∈ support s.after i.1 ↔ 0 < s.next.x i := by
  constructor
  · exact fun hi => (supported_iff.mp hi).2.2.2.2.2
  intro hi
  have hm : i ∈ support s.D i.1 := by
    by_contra he
    exact hi.ne' (h.next_off he)
  have hp := hi.trans_le (h.bounded _)
  obtain ⟨_,hr,hc,hk⟩ := supported_iff.mp hm
  have er := held_row (G:=s.G) (ω:=s.ω) hr
  have ec := held_col (G:=s.G) (ω:=s.ω) hc
  have en : s.N i = boardNeighbors s.G s.D i := by
    rw [N,trimmed,ite_eq_left hm]
  simp only [pre,cellRetained,retain,clear_kept,rowSet,colSet,er,ec,flag,en] at hp
  refine supported_iff.mpr ⟨rfl,?_,?_,hk,?_,hi⟩
  · by_contra hn
    rw [ite_eq_right (show row i ∉ leftRows s.G s.D s.ω i.1 from hn),zero_div,
      mul_zero,zero_mul,mul_zero] at hp
    exact lt_irrefl _ hp
  · by_contra hn
    rw [ite_eq_right (show col i ∉ leftCols s.G s.D s.ω i.1 from hn),zero_div,
      mul_zero,mul_zero] at hp
    exact lt_irrefl _ hp
  by_contra hn
  simp [clear,hn] at hp

theorem pre_eq (hz : z ∈ sites s.after b) (hi : i ∈ line s.D b z) :
    s.next.π b z * s.pre i =
      s.f.u b z i * s.M i * testRetained s.N s.q s.D z i s.ω (kept s.G s.D s.ω) := by
  have h₁ := (supported_iff.mp (line_subset _ _ _ hi)).1
  have he : (1-rateAt s.q s.D b z)*retain s.q (line s.D b z) (kept s.G s.D s.ω) = 1 := by
    rw [retain,survived hz]
    exact mul_one_div_cancel (h.rate_pos b z).ne'
  have a : cellRetained s.N s.q s.D i s.ω (kept s.G s.D s.ω) =
      retain s.q (line s.D b z) (kept s.G s.D s.ω) *
      testRetained s.N s.q s.D z i s.ω (kept s.G s.D s.ω) := by
    unfold cellRetained testRetained
    cases z with
    | inl r =>
      have e : rowSet s.D i = line s.D b (.inl r) := by
        unfold rowSet
        rw [h₁,show row i = r from (resource_iff.mp hi).2]
        rfl
      rw [e]
      dsimp only [opposite,Sum.elim]
      ring
    | inr v =>
      have e : colSet s.D i = line s.D b (.inr v) := by
        unfold colSet
        rw [h₁,show col i = v from (resource_iff.mp hi).2]
        rfl
      rw [e]
      dsimp only [opposite,Sum.elim]
      ring
  rw [pi_eq,pre,a,Weights.u]
  linear_combination
    s.f.π b z * s.f.x i * s.M i *
      testRetained s.N s.q s.D z i s.ω (kept s.G s.D s.ω) * he

end Valid
end Step
end
end CliqueFreePacking.Sharp
