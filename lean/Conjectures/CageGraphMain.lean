import Conjectures.CageGraphExact

namespace MooreGap.Cage.Graph
open Finset Roots
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → ℝ}
    {h δ ε : ℝ} {M : Fin 256 → ℝ}

theorem many_near (sep : Apart δ) (small : ε < δ) (close : Matches x h ε M)
    (large : 257-1/1000 ≤ ∑ i, M i) :
    256.99 * Fintype.card V ≤ h * (band x ε).card := by
  have low (i : Fin 256) :
      Fintype.card V * M i - (Fintype.card V:ℝ)/1000000 ≤ h * (block x ε i).card := by
    linarith [(abs_le.mp (close i)).1]
  have total := sum_le_sum (s:=univ) (fun i _ => low i)
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,← mul_sum,← Nat.cast_sum,← band_card x sep small] at total
  have pos := Nat.cast_nonneg (α:=ℝ) (Fintype.card V)
  linarith [mul_le_mul_of_nonneg_left large pos]

theorem cluster_count : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε < δ →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (x : V → ℝ) (h : ℝ), 0 < h →
    (∀ i j : Fin 256, (univ.filter fun v => x v = alpha i).card +
      (univ.filter fun v => x v = -alpha i).card =
      (univ.filter fun v => x v = alpha j).card + (univ.filter fun v => x v = -alpha j).card) →
    ∀ M : Fin 256 → ℝ, 257-1/1000 ≤ ∑ i, M i → M 0 ≤ 182/100000 →
    M (Fin.rev 0) ≤ 182/100000 →
    (∀ i, |h * (univ.filter fun v => |x v - alpha i| ≤ ε).card - Fintype.card V * M i| ≤
      (Fintype.card V:ℝ)/1000000) →
    h * (univ.filter fun v => p 256 (x v) = 0).card ≤ Fintype.card V ∧
    ∃ B : Finset V, 256.5 * Fintype.card V ≤ h * B.card ∧
      ∀ v ∈ B, p 256 (x v) ≠ 0 ∧ ∃ i : Fin 256, |x v - alpha i| ≤ ε := by
  obtain ⟨δ,pos,sep⟩ := apart
  refine ⟨δ,pos,?_⟩
  intro ε nn small V _ _ x h hp mir M large l r close
  have hi := root_limit (x:=x) (M:=M) hp nn mir close l r
  have lo := many_near (x:=x) sep small close large
  have ge := Nat.cast_nonneg (α:=ℝ) (Fintype.card V)
  refine ⟨hi.trans (by linarith),band x ε \ hits x,?_,?_⟩
  · rw [card_sdiff_of_subset (hits_sub x nn),Nat.cast_sub (card_le_card (hits_sub x nn)),mul_sub]
    linarith
  intro v hv
  obtain ⟨hv,out⟩ := mem_sdiff.mp hv
  exact ⟨fun eq => out (mem_filter.mpr ⟨mem_univ _,eq⟩),in_band.mp hv⟩

end
end MooreGap.Cage.Graph
