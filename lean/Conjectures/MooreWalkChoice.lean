import Conjectures.MooreWalkScale

namespace MooreGap.Walk
open Filter SimpleGraph

theorem witness {k d : ℕ} (hk : 2 ≤ k) (hd : 9 ≤ d) (n : ℕ)
    (bad : ¬ Assert k d (exponent n)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Data G d k ∧ |(Fintype.card V:ℝ) - M d k| ≤ (d:ℝ)^exponent n ∧
      (d-1)^(k-1)+1 ≤ Fintype.card V := by
  classical
  unfold Assert at bad
  obtain ⟨V,bad⟩ := not_forall.mp bad
  obtain ⟨ft,bad⟩ := not_forall.mp bad
  obtain ⟨dec,bad⟩ := not_forall.mp bad
  obtain ⟨ne,bad⟩ := not_forall.mp bad
  obtain ⟨G,bad⟩ := not_forall.mp bad
  obtain ⟨adj,bad⟩ := not_forall.mp bad
  refine ⟨V,ft,dec,ne,G,adj,?_⟩
  have small := power_small hd n
  have h3 : 3 ≤ d := by omega
  rcases not_and_or.mp bad with g|a
  · push Not at g
    obtain ⟨mind,girth,fail⟩ := g
    have near : Fintype.card V < M d k + (d-2) := by
      exact_mod_cast fail.trans_le (add_le_add_right small (M d k:ℝ))
    obtain ⟨moore,data⟩ := of_girth h3 hk mind girth near
    refine ⟨data,?_,size_of_gap h3 hk (by omega)⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr moore))]
    linarith only [fail]
  · push Not at a
    obtain ⟨maxd,diam,fail⟩ := a
    have near : M d k < Fintype.card V + (d-2) := by
      exact_mod_cast fail.trans_le (add_le_add_right small (Fintype.card V:ℝ))
    obtain ⟨moore,data⟩ := of_diam h3 hk maxd diam near
    refine ⟨data,?_,size_of_gap h3 hk near⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr moore))]
    linarith only [fail]

end MooreGap.Walk
