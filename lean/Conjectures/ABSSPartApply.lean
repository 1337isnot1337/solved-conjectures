import Conjectures.ABSSPartFamily

namespace ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
    {T : Finset ι} {X : ι → V} {S : ι → Finset V} {L : V → V → Prop}
    {b c D q : ℝ}

theorem Tests.simultaneous (s : Tests T X S b c D) (hn : 5 ≤ Fintype.card V)
    (nq : 0 ≤ q) (high : q ≤ 1) (a : cap L q) (hc : 0 ≤ c) (hd : 0 ≤ D)
    (room : 8*c*(c*D)*risk q b ≤ 1) :
    ∃ σ : Perm V, ∀ i ∈ T, vol (partners L (X i) (S i) σ) ≤ q * vol (S i) := by
  have small (i) (m : i ∈ T) : 8*vol (insert (X i) (S i)) *
      (c*D*(risk q b * Fintype.card (Perm V))) ≤ Fintype.card (Perm V) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (s.sizes i m).2 (by norm_num : (0:ℝ) ≤ 8))
      (by unfold risk; positivity)) ?_
    linarith only [mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Perm V)))]
  obtain ⟨σ,h⟩ := permutation_lll T _ _ (tests_local T X S L q)
    (fun i _ => insert_nonempty _ _) (s.positions hn nq high a)
    (fun x => s.images hn nq high a x hc) small
  exact ⟨σ,fun i m => le_of_not_gt (fun z => h _ m (mem_filter.mpr ⟨mem_univ _,z⟩))⟩
end
end ABSS.Part
