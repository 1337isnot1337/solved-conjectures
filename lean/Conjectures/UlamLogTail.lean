import Conjectures.UlamChoose

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem log_tail {B : ℕ} {d : ℝ} (hu : 0 < u) (h : u ≤ m) (hM : 0 < M)
    (hm : 2*m ≤ M) (space : (B:ℝ) < exp (u*d))
    (mean : 3*(S:ℝ)*(2*(m:ℝ)/M) * exp d ≤ u) :
    B * (S.choose u * (M-u).choose (m-u)) < M.choose m := by
  have z : (0:ℝ) < u := by positivity
  have j : (0:ℝ) < M.choose m := by exact_mod_cast Nat.choose_pos (show m ≤ M by omega)
  have r : 3*(S:ℝ)/u * (2*(m:ℝ)/M) ≤ (exp d)⁻¹ := by
    rw [← one_div,div_mul_eq_mul_div,div_le_div_iff₀ z (exp_pos _),one_mul]
    exact mean
  have t : (S.choose u:ℝ) * ((M-u).choose (m-u):ℝ) ≤
      ((exp d)⁻¹)^u * (M.choose m:ℝ) := by
    refine (mul_le_mul (volume hu) (ratio h hM hm) (by positivity) (by positivity)).trans ?_
    rw [mul_comm (M.choose m:ℝ),← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) r u) (by positivity)
  rw [exp_nat_mul] at space
  have v := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos space t (Nat.cast_nonneg B) (by positivity)
  rw [← mul_assoc ((exp d)^u),← mul_pow,mul_inv_cancel₀ (exp_pos d).ne',one_pow,one_mul] at v
  exact_mod_cast v

theorem sparse_sets [DecidableEq X] (T : Finset X) (J : Finset Y) (E : Y → Finset X)
    {d : ℝ} (hu : 0 < u) (hm : 2*m ≤ T.card) (ht : 0 < T.card)
    (small : ∀ j ∈ J, E j ⊆ T ∧ (E j).card ≤ S)
    (space : (J.card:ℝ) < exp (u*d)) (mean : 3*(S:ℝ)*(2*(m:ℝ)/T.card)*exp d ≤ u) :
    ∃ A ⊆ T, A.card = m ∧ ∀ j ∈ J, ∀ B ⊆ A, B ⊆ E j → B.card ≤ u := by
  by_cases th : u ≤ m
  · let R := J.biUnion fun j => (E j).powersetCard u
    have r : R.card ≤ J.card * S.choose u := by
      refine card_biUnion_le.trans ?_
      rw [← smul_eq_mul,← sum_const]
      refine sum_le_sum fun j hj => ?_
      rw [card_powersetCard]
      exact Nat.choose_le_choose _ (small _ hj).2
    let P (B : Finset X) := (T.powersetCard m).filter (B ⊆ ·)
    have a : (R.biUnion P).card < (T.powersetCard m).card := by
      rw [card_powersetCard]
      refine lt_of_le_of_lt (card_biUnion_le.trans ?_) (log_tail hu th ht hm space mean)
      rw [← mul_assoc]
      refine (le_trans ?_ (Nat.mul_le_mul_right _ r))
      rw [← smul_eq_mul,← sum_const]
      refine sum_le_sum fun B hb => ?_
      obtain ⟨j,hj,hB⟩ := mem_biUnion.mp hb
      obtain ⟨b,c⟩ := mem_powersetCard.mp hB
      unfold P
      rw [card_filter_powersetCard_subset _ _ _ (b.trans (small j hj).1) (c.trans_le th),c]
    obtain ⟨A,hA,g⟩ := exists_mem_notMem_of_card_lt_card a
    obtain ⟨v,e⟩ := mem_powersetCard.mp hA
    refine ⟨A,v,e,?_⟩
    intro j hj B b t
    by_contra! large
    obtain ⟨L,hl,c⟩ := exists_subset_card_eq large.le
    exact g (mem_biUnion.mpr ⟨L,mem_biUnion.mpr ⟨j,hj,mem_powersetCard.mpr ⟨hl.trans t,c⟩⟩,
      mem_filter.mpr ⟨hA,hl.trans b⟩⟩)
  obtain ⟨A,v,e⟩ := exists_subset_card_eq (show m ≤ T.card by omega)
  exact ⟨A,v,e,fun _ _ _ h _ => (card_le_card h).trans (e.trans_le (by omega))⟩

end Examples
end
end Ulam
