import Conjectures.ABSSRowsExposure
import Mathlib.Data.Nat.Choose.Bounds

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D c : ℝ}
    {S U T : Finset V} {A : Perm V → Finset V} {z : V}

variable [Nonempty V]

theorem all_bound (read : Reads U A) (dis : Disjoint U S)
    (cap : ∀ σ, vol (A σ) ≤ D) (room : 2*(vol U + vol S) ≤ Fintype.card V) :
    vol (allIn A S) ≤ (2*D/Fintype.card V)^S.card * Fintype.card (Perm V) := by
  have p : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have d := (vol_nonneg _).trans (cap (Equiv.refl _))
  induction S using Finset.induction_on with
  | empty => simp [allIn,vol]
  | @insert z S fresh ih =>
    have le := vol_mono (subset_insert z S)
    have lim := ih (Disjoint.mono_right (subset_insert z S) dis) (by linarith)
    have free : (Fintype.card V:ℝ)/2 ≤ vol (univ \ (U ∪ S)) := by
      have sum : vol (univ \ (U ∪ S)) + vol (U ∪ S) = Fintype.card V := by
        unfold vol
        rw [← Nat.cast_add,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
      have k : vol (U ∪ S) ≤ vol U + vol S := vol_union
      linarith
    have cost := expose_step read dis fresh cap
    rw [card_insert_of_notMem fresh,pow_succ',mul_assoc,div_mul_eq_mul_div]
    apply (le_div_iff₀ p).mpr
    linarith only [cost,mul_le_mul_of_nonneg_right lim d,
      mul_le_mul_of_nonneg_left free (vol_nonneg (allIn A (insert z S)))]

theorem crowded_bound (read : Reads U A) (dis : Disjoint U T)
    (cap : ∀ σ, vol (A σ) ≤ D) (room : 2*(vol U + vol T) ≤ Fintype.card V) (k : ℕ) :
    vol (crowded T A k) ≤ (2*vol T*D/Fintype.card V)^k * Fintype.card (Perm V) := by
  have sub : crowded T A k ⊆ (T.powersetCard k).biUnion (allIn A) := by
    intro σ m
    obtain ⟨S,h,e⟩ := exists_subset_card_eq (mem_filter.mp m).2
    exact mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨h.trans (filter_subset _ _),e⟩,
      mem_filter.mpr ⟨mem_univ _,fun _ u => (mem_filter.mp (h u)).2⟩⟩
  have each (S) (m : S ∈ T.powersetCard k) :
      vol (allIn A S) ≤ (2*D/Fintype.card V)^k * Fintype.card (Perm V) := by
    obtain ⟨h,e⟩ := mem_powersetCard.mp m
    rw [← e]
    exact all_bound read (Disjoint.mono_right h dis) cap (by linarith [vol_mono h])
  refine (vol_cover sub).trans ((sum_le_sum each).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_powersetCard]
  have d := (vol_nonneg _).trans (cap (Equiv.refl _))
  have bound : ((T.card.choose k):ℝ) ≤ vol T ^ k := by
    unfold vol
    exact_mod_cast Nat.choose_le_pow _ _
  refine (mul_le_mul_of_nonneg_right bound (by positivity)).trans ?_
  rw [← mul_assoc,← mul_pow,← mul_div_assoc]
  exact le_of_eq (by ring)
end
end ABSS.Rows
