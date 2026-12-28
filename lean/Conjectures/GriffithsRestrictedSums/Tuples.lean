import Conjectures.GriffithsRestrictedSums.Rank
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Typical and exceptional families

A family of `r` subsets of `ι` is typical over `P` when each of the `2 ^ r` membership patterns
occurs at least twice on `P`. Typical families are independent and have no further indicators in
their span. This gives a recursive bound for the total weight of the exceptional families.
-/

namespace GriffithsRestrictedSums

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- The membership pattern of `i` in a family. -/
def col {r : ℕ} (v : Fin r → Finset ι) (i : ι) : Fin r → Bool := fun k => decide (i ∈ v k)

/-- Every membership pattern occurs at least twice on `P`. -/
def Good (P : Finset ι) {r : ℕ} (v : Fin r → Finset ι) : Prop :=
  ∀ c : Fin r → Bool, 2 ≤ (P.filter fun i => col v i = c).card

instance (P : Finset ι) {r : ℕ} (v : Fin r → Finset ι) : Decidable (Good P v) := by
  unfold Good; infer_instance

/-- The members are distinct and nonempty. -/
def Nice {r : ℕ} (v : Fin r → Finset ι) : Prop := Function.Injective v ∧ ∀ k, v k ≠ ∅

instance {r : ℕ} (v : Fin r → Finset ι) : Decidable (Nice v) := by
  unfold Nice Function.Injective; infer_instance

variable {P : Finset ι} {r : ℕ} {v : Fin r → Finset ι}

lemma Good.exists_col (h : Good P v) (c : Fin r → Bool) : ∃ i ∈ P, ∀ k, (i ∈ v k ↔ c k = true) := by
  have : 0 < (P.filter fun i => col v i = c).card := by have := h c; omega
  obtain ⟨i, hi⟩ := card_pos.1 this
  obtain ⟨hi, hc⟩ := mem_filter.1 hi
  refine ⟨i, hi, fun k => ?_⟩
  rw [← congrFun hc k]; simp [col]

lemma Good.nice (h : Good P v) : Nice v := by
  constructor
  · intro k l e
    by_contra hne
    obtain ⟨i, _, hi⟩ := h.exists_col (fun m => decide (m = k))
    have h1 := (hi k).2 (by simp)
    rw [e] at h1
    have h2 := (hi l).1 h1
    simp only [decide_eq_true_eq] at h2
    exact hne h2.symm
  · intro k e
    obtain ⟨i, _, hi⟩ := h.exists_col (fun _ => true)
    have := (hi k).2 rfl
    simp [e] at this

lemma Good.tail {w : Finset ι} (h : Good P (Fin.cons w v : Fin (r + 1) → Finset ι)) :
    Good P v := by
  intro c
  refine (h (Fin.cons true c)).trans (card_le_card fun i hi => ?_)
  obtain ⟨hi, hc⟩ := mem_filter.1 hi
  refine mem_filter.2 ⟨hi, funext fun k => ?_⟩
  have := congrFun hc k.succ
  simpa [col] using this

omit [DecidableEq ι] in
lemma Nice.tail {w : Finset ι} (h : Nice (Fin.cons w v : Fin (r + 1) → Finset ι)) : Nice v := by
  refine ⟨fun k l e => ?_, fun k => by simpa using h.2 k.succ⟩
  have := @h.1 k.succ l.succ (by simpa using e)
  simpa using this

lemma mem_spn {x : ι → ℚ} : x ∈ spn v ↔ ∃ c : Fin r → ℚ, ∀ i, x i = ∑ k, c k * ind (v k) i := by
  unfold spn
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun i => by simp⟩
  · rintro ⟨c, h⟩
    exact ⟨c, funext fun i => by simp [h i]⟩

lemma Good.linearIndependent (h : Good P v) : LinearIndependent ℚ fun k => ind (v k) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  obtain ⟨i, _, hi⟩ := h.exists_col (fun m => decide (m = k))
  have h1 := congrFun hg i
  simp only [decide_eq_true_eq] at hi
  simpa [ind, hi] using h1

lemma Good.rk (h : Good P v) : rk v = r := by
  unfold GriffithsRestrictedSums.rk spn
  rw [finrank_span_eq_card h.linearIndependent, Fintype.card_fin]

lemma Good.span {w : Finset ι} (h : Good P v) (hw : ind w ∈ spn v) : w = ∅ ∨ ∃ k, w = v k := by
  obtain ⟨c, hc⟩ := mem_spn.1 hw
  have zo : ∀ i, ind w i = 0 ∨ ind w i = 1 := fun i => by unfold ind; split_ifs <;> simp
  have h1 : ∀ k, c k = 0 ∨ c k = 1 := by
    intro k
    obtain ⟨i, _, hi⟩ := h.exists_col (fun m => decide (m = k))
    simp only [decide_eq_true_eq] at hi
    have h2 := hc i
    simp only [ind, hi, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h2
    rw [← h2]
    exact zo i
  have h2 : ∀ k l, k ≠ l → c k = 1 → c l = 0 := by
    intro k l hkl hk
    obtain ⟨i, _, hi⟩ := h.exists_col (fun m => decide (m = k ∨ m = l))
    simp only [decide_eq_true_eq] at hi
    have h3 : ind w i = c k + c l := by
      rw [hc i, sum_eq_add k l hkl]
      · simp [ind, hi]
      · intro m _ hm
        simp [ind, hi, hm.1, hm.2]
      · intro h; exact absurd (mem_univ _) h
      · intro h; exact absurd (mem_univ _) h
    rcases h1 l with h4 | h4
    · exact h4
    · rcases zo i with h5 | h5 <;> rw [h5, hk, h4] at h3 <;> norm_num at h3
  by_cases h3 : ∃ k, c k = 1
  · obtain ⟨k, hk⟩ := h3
    refine Or.inr ⟨k, ind_inj (funext fun i => ?_)⟩
    rw [hc i, sum_eq_single k]
    · rw [hk, one_mul]
    · intro l _ hl; rw [h2 k l hl.symm hk, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  · push Not at h3
    refine Or.inl (ind_inj (funext fun i => ?_))
    rw [hc i, sum_eq_zero fun k _ => by rw [(h1 k).resolve_right (h3 k), zero_mul]]
    simp [ind]

variable [Fintype ι]

/-- The proportion of families that are not typical is exponentially small in `P.card`. -/
lemma card_not_good (P : Finset ι) (r : ℕ) (hP : 1 ≤ P.card) :
    (univ.filter fun v : Fin r → Finset ι => ¬ Good P v).card ≤
      2 ^ r * (P.card * ((2 ^ r - 1) ^ (P.card - 1) *
        (2 ^ r) ^ (Fintype.card ι - (P.card - 1)))) := by
  classical
  let X : (Fin r → Bool) → ι → Finset (ι → Fin r → Bool) := fun c i₀ =>
    Fintype.piFinset fun i => if i ∈ P.erase i₀ then univ.erase c else univ
  have hX : ∀ c, ∀ i₀ ∈ P, (X c i₀).card =
      (2 ^ r - 1) ^ (P.card - 1) * (2 ^ r) ^ (Fintype.card ι - (P.card - 1)) := by
    intro c i₀ hi₀
    simp only [X, Fintype.card_piFinset]
    have : ∀ i, (if i ∈ P.erase i₀ then univ.erase c else (univ : Finset (Fin r → Bool))).card =
        if i ∈ P.erase i₀ then 2 ^ r - 1 else 2 ^ r := by
      intro i
      split_ifs
      · rw [card_erase_of_mem (mem_univ _)]; simp
      · simp
    simp only [this]
    rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter,
      card_erase_of_mem hi₀, filter_not, filter_mem_eq_inter, univ_inter,
      card_sdiff_of_subset (subset_univ _), card_erase_of_mem hi₀, card_univ]
  calc _ ≤ ((univ : Finset (Fin r → Bool)).biUnion fun c => P.biUnion fun i₀ => X c i₀).card := by
        refine card_le_card_of_injOn (fun v i => col v i) (fun v hv => ?_) fun v _ v' _ h => ?_
        · have hv := (mem_filter.1 (mem_coe.1 hv)).2
          unfold Good at hv
          push Not at hv
          obtain ⟨c, hc⟩ := hv
          have : ∃ i₀ ∈ P, P.filter (fun i => col v i = c) ⊆ {i₀} := by
            rcases (P.filter fun i => col v i = c).eq_empty_or_nonempty with h | ⟨i₀, h⟩
            · obtain ⟨i₀, h'⟩ := card_pos.1 hP
              exact ⟨i₀, h', by simp [h]⟩
            · refine ⟨i₀, (mem_filter.1 h).1, fun i hi => ?_⟩
              rw [mem_singleton]
              exact card_le_one.1 (by omega) i hi i₀ h
          obtain ⟨i₀, hi₀, hs⟩ := this
          simp only [mem_coe, mem_biUnion, mem_univ, true_and]
          refine ⟨c, i₀, hi₀, Fintype.mem_piFinset.2 fun i => ?_⟩
          split_ifs with h
          · refine mem_erase.2 ⟨fun hc => ?_, mem_univ _⟩
            have := hs (mem_filter.2 ⟨(mem_erase.1 h).2, hc⟩)
            exact (mem_erase.1 h).1 (mem_singleton.1 this)
          · exact mem_univ _
        · funext k
          ext i
          have := congrFun (congrFun h i) k
          simpa [col] using this
    _ ≤ _ := by
        refine card_biUnion_le.trans ((sum_le_card_nsmul _ _
          (P.card * ((2 ^ r - 1) ^ (P.card - 1) *
            (2 ^ r) ^ (Fintype.card ι - (P.card - 1)))) fun c _ => ?_).trans ?_)
        · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun i hi => (hX c i hi).le).trans ?_)
          rw [smul_eq_mul]
        · rw [smul_eq_mul]; simp

/-- The exceptional proportion. -/
noncomputable def dlt (p r : ℕ) : ℝ := 2 ^ r * p * (1 - 1 / 2 ^ r) ^ (p - 1)

lemma dlt_nonneg (p r : ℕ) : 0 ≤ dlt p r := by
  unfold dlt
  have : (1 : ℝ) / 2 ^ r ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have : (0 : ℝ) ≤ 1 - 1 / 2 ^ r := by linarith
  positivity

lemma card_not_good' (P : Finset ι) (r : ℕ) (hP : 1 ≤ P.card) :
    ((univ.filter fun v : Fin r → Finset ι => ¬ Good P v).card : ℝ) ≤
      (2 ^ Fintype.card ι) ^ r * dlt P.card r := by
  have h := card_not_good P r hP
  have h' : ((univ.filter fun v : Fin r → Finset ι => ¬ Good P v).card : ℝ) ≤
      2 ^ r * (P.card * ((2 ^ r - 1) ^ (P.card - 1) *
        (2 ^ r) ^ (Fintype.card ι - (P.card - 1)))) := by
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have := (Nat.cast_le (α := ℝ)).2 h
    push_cast [Nat.cast_sub h1] at this
    exact this
  refine h'.trans (le_of_eq ?_)
  unfold dlt
  have h2 : P.card ≤ Fintype.card ι := card_le_univ P
  have h3 : ((2 : ℝ) ^ Fintype.card ι) ^ r =
      (2 ^ r) ^ (P.card - 1) * (2 ^ r) ^ (Fintype.card ι - (P.card - 1)) := by
    rw [← pow_add, ← pow_mul, ← pow_mul]
    congr 1
    rw [show P.card - 1 + (Fintype.card ι - (P.card - 1)) = Fintype.card ι by omega, mul_comm]
  have h4 : (1 - 1 / (2 : ℝ) ^ r) = (2 ^ r - 1) / 2 ^ r := by field_simp
  rw [h3, h4, div_pow]
  field_simp

/-- The total weight of the exceptional families, with weight `κ` for each unit of rank. -/
noncomputable def badSum (P : Finset ι) (κ : ℝ) (r : ℕ) : ℝ :=
  ∑ v : Fin r → Finset ι with Nice v ∧ ¬ Good P v, κ ^ rk v

omit [Fintype ι] in
lemma good_zero (hP : 2 ≤ P.card) (v : Fin 0 → Finset ι) : Good P v := by
  intro c
  rw [filter_true_of_mem fun i _ => Subsingleton.elim _ _]
  exact hP

lemma badSum_zero (hP : 2 ≤ P.card) (κ : ℝ) : badSum P κ 0 = 0 := by
  unfold badSum
  rw [filter_false_of_mem fun v _ h => h.2 (good_zero hP v), sum_empty]

lemma badSum_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ badSum P κ r := sum_nonneg fun _ _ => by positivity

lemma badSum_succ {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hP : 1 ≤ P.card) (r : ℕ) :
    badSum P κ (r + 1) ≤ (2 ^ r + 2 ^ Fintype.card ι * κ) * badSum P κ r +
      (2 ^ Fintype.card ι * κ) ^ (r + 1) * dlt P.card (r + 1) := by
  classical
  unfold badSum
  rw [sum_filter, ← (Fin.consEquiv fun _ : Fin (r + 1) => Finset ι).sum_comp,
    Fintype.sum_prod_type, sum_comm]
  have h1 : ∀ (v : Fin r → Finset ι), ∑ w : Finset ι,
      (if Nice (Fin.cons w v : Fin (r + 1) → Finset ι) ∧
        ¬ Good P (Fin.cons w v : Fin (r + 1) → Finset ι) then
          κ ^ rk (Fin.cons w v : Fin (r + 1) → Finset ι) else 0) ≤
      (if Nice v ∧ ¬ Good P v then (2 ^ r + 2 ^ Fintype.card ι * κ) * κ ^ rk v else 0) +
      ∑ w : Finset ι, if ¬ Good P (Fin.cons w v : Fin (r + 1) → Finset ι) then
        κ ^ (r + 1) else 0 := by
    intro v
    have nn : 0 ≤ ∑ w : Finset ι, if ¬ Good P (Fin.cons w v : Fin (r + 1) → Finset ι) then
        κ ^ (r + 1) else 0 := sum_nonneg fun _ _ => by split_ifs <;> positivity
    by_cases hv : Good P v
    · rw [ite_eq_right (fun h => h.2 hv), zero_add]
      refine sum_le_sum fun w _ => ?_
      by_cases h : Nice (Fin.cons w v : Fin (r + 1) → Finset ι) ∧
        ¬ Good P (Fin.cons w v : Fin (r + 1) → Finset ι)
      · rw [ite_eq_left h, ite_eq_left h.2]
        refine pow_le_pow_of_le_one hκ hκ1 ?_
        have hs : ind w ∉ spn v := by
          intro hs
          rcases hv.span hs with rfl | ⟨k, rfl⟩
          · exact h.1.2 0 (by simp)
          · have := @h.1.1 0 k.succ (by simp)
            exact Fin.succ_ne_zero k this.symm
        have := rk_lt_cons v w hs
        rwa [hv.rk] at this
      · rw [ite_eq_right h]; split_ifs <;> positivity
    · by_cases hn : Nice v
      · rw [ite_eq_left ⟨hn, hv⟩]
        refine le_add_of_le_of_nonneg ?_ nn
        have h2 : ∀ w : Finset ι, (if Nice (Fin.cons w v : Fin (r + 1) → Finset ι) ∧
            ¬ Good P (Fin.cons w v : Fin (r + 1) → Finset ι) then
            κ ^ rk (Fin.cons w v : Fin (r + 1) → Finset ι) else 0) ≤
            (if ind w ∈ spn v then κ ^ rk v else 0) + κ * κ ^ rk v := by
          intro w
          by_cases hs : ind w ∈ spn v
          · rw [ite_eq_left hs]
            refine le_add_of_le_of_nonneg ?_ (by positivity)
            split_ifs
            · exact pow_le_pow_of_le_one hκ hκ1 (rk_le_cons v w)
            · positivity
          · rw [ite_eq_right hs, zero_add, ← pow_succ']
            split_ifs
            · exact pow_le_pow_of_le_one hκ hκ1 (rk_lt_cons v w hs)
            · positivity
        refine (sum_le_sum fun w _ => h2 w).trans ?_
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
          card_univ, Fintype.card_finset]
        have h3 : ((univ.filter fun D : Finset ι => ind D ∈ spn v).card : ℝ) ≤ 2 ^ r := by
          exact_mod_cast card_in_span v
        push_cast
        have : 0 ≤ κ ^ rk v := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h3 this]
      · rw [ite_eq_right (fun h => hn h.1), zero_add]
        refine (sum_nonpos fun w _ => ?_).trans nn
        rw [ite_eq_right fun h => hn h.1.tail]
  refine (sum_le_sum fun v _ => h1 v).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← sum_filter, mul_sum]
  · rw [sum_comm, ← Fintype.sum_prod_type (f := fun x : Finset ι × (Fin r → Finset ι) =>
      if ¬ Good P (Fin.cons x.1 x.2 : Fin (r + 1) → Finset ι) then κ ^ (r + 1) else 0)]
    refine ((Fin.consEquiv fun _ : Fin (r + 1) => Finset ι).sum_comp
      (fun v => if ¬ Good P v then κ ^ (r + 1) else 0)).le.trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h4 := card_not_good' P (r + 1) hP
    calc _ ≤ (2 ^ Fintype.card ι) ^ (r + 1) * dlt P.card (r + 1) * κ ^ (r + 1) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by rw [mul_pow]; ring

end GriffithsRestrictedSums
