import Conjectures.NonpowerWordSizeBias

/-! A deterministic tail cutoff. A test that vanishes near zero sees only a
fixed finite number of ranks, uniformly in the permutation's degree. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

theorem blockRanks_tail {V C : Type*} [Fintype V] [Nonempty V] [Fintype C]
    (c : V → C) (k : ℕ) : blockRanks (byLabel c) k ≤ 1 / (k+1) := by
  refine csSup_le ⟨0,Or.inl rfl⟩ ?_
  rintro t (rfl | ⟨_,a,ha,ht⟩)
  · positivity
  let g : Fin (k+1) → C := c ∘ a
  have hinj : Function.Injective g := fun i j => ha i j
  have hsum : ∑ i, frequency c (g i) ≤ 1 := by
    rw [← sum_image hinj.injOn]
    refine (sum_le_univ_sum_of_nonneg (fun z => ?_)).trans_eq (sum_frequency c)
    exact fraction_nonneg _
  have hle (i : Fin (k+1)) (_ : i ∈ univ) : t ≤ frequency c (g i) :=
    (ht i).trans_eq (label_size c _)
  have h := (sum_le_sum hle).trans hsum
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at h
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact h

theorem ranked_tail {N : ℕ} (W : Perm (Fin (N+1))) (k : ℕ) :
    rankedCycles N W k ≤ 1 / (k+1) := by
  let Q := Quotient (SameCycle.setoid W)
  let q : Fin (N+1) → Q := Quotient.mk (SameCycle.setoid W)
  let _ := Fintype.ofFinite Q
  have he : byLabel q = W.SameCycle := by
    funext i j
    exact propext ⟨Quotient.exact,fun e => Quotient.sound (s := SameCycle.setoid W) e⟩
  rw [← blockRanks_eq_rankedCycles,← he]
  exact blockRanks_tail _ _

def headMass (m : ℕ) (f : ℝ → ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range m, x i * f (x i)

theorem continuous_headMass (m : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (headMass m f) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).mul (hf.comp (continuous_apply i))

theorem cutoff_mark {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : ∀ x ≤ a, f x = 0) :
    ∃ m : ℕ, ∀ N : ℕ, ∀ W : Perm (Fin (N+1)),
      uniformMean (fun i => f (localMass W i)) = headMass m f (rankedCycles N W) := by
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt ha
  refine ⟨m,?_⟩
  intro N W
  rw [mean_by_ranks,headMass]
  rcases le_total (firstLetters W).card m with h | h
  · refine sum_subset (range_mono h) ?_
    intro i _ hi
    rw [ranked_zero W (Nat.le_of_not_gt (mt mem_range.mpr hi)),zero_mul]
  · refine (sum_subset (range_mono h) ?_).symm
    intro i _ hi
    have hl : m ≤ i := Nat.le_of_not_gt (mt mem_range.mpr hi)
    have ht := (ranked_tail W i).trans (one_div_le_one_div_of_le (by positivity : 0 < (m : ℝ)+1)
      (by exact_mod_cast Nat.succ_le_succ hl))
    rw [hf _ (ht.trans hm.le),mul_zero]

def toCube (x : ℕ → ℝ) : ℕ → ℝ := fun i => min 1 (max 0 (x i))

theorem cube_extension {F : (ℕ → ℝ) → ℝ} (hF : Continuous F) :
    ∃ G : BoundedContinuousFunction (ℕ → ℝ) ℝ, ∀ x ∈ rankCube, G x = F x := by
  have hc : Continuous toCube := continuous_pi fun i =>
    continuous_const.min (continuous_const.max (continuous_apply i))
  obtain ⟨M,_,hb⟩ := rank_bound hF
  have h (x : ℕ → ℝ) : ‖(F ∘ toCube) x‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact hb _ fun i => ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ (hF.comp hc) M h,?_⟩
  intro x hx
  change F (toCube x) = F x
  exact congrArg F (funext fun i => by
    rw [toCube,max_eq_right (hx i).1,min_eq_right (hx i).2])

end
end FerayNonpower
