import Conjectures.LocRamProb
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A lower tail bound for monotone events

For events saying that all bits in a set `C i` are true, the chance that none
occurs is at most the exponential of minus the total probability plus the
correlations. Passing to a random subfamily improves the bound.
-/

namespace LocRam

open Finset

variable {K ι : Type*} {p : K → ℝ}

/-- The indicator that all bits in `Z` are true. -/
def all (Z : Finset K) (x : K → Bool) : ℝ := if ∀ k ∈ Z, x k = true then 1 else 0

/-- The indicator that no set `C i`, `i ∈ S`, has all its bits true. -/
def none (C : ι → Finset K) (S : Finset ι) (x : K → Bool) : ℝ :=
  if ∀ i ∈ S, ∃ k ∈ C i, x k = false then 1 else 0

/-- The correlation of two events that share a bit. -/
def corr [DecidableEq K] (p : K → ℝ) (C : ι → Finset K) (i j : ι) : ℝ :=
  if Disjoint (C i) (C j) then 0 else ∏ k ∈ C i ∪ C j, p k

theorem all_nonneg (Z : Finset K) (x : K → Bool) : 0 ≤ all Z x := by
  unfold all; split <;> norm_num

theorem none_mem (C : ι → Finset K) (S : Finset ι) (x : K → Bool) :
    0 ≤ none C S x ∧ none C S x ≤ 1 := by
  unfold none; split <;> norm_num

theorem all_mono (Z : Finset K) : Monotone (all Z) := by
  intro x y h
  unfold all
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (fun k hk => by have := h k; rw [h1 k hk] at this; exact top_le_iff.mp this) h2
  · exact zero_le_one
  · exact le_rfl

theorem none_anti (C : ι → Finset K) (S : Finset ι) : Antitone (none C S) := by
  intro x y h
  unfold none
  split_ifs with h1 h2 h2
  · exact le_rfl
  · refine absurd (fun i hi => ?_) h2
    obtain ⟨k, hk, hy⟩ := h1 i hi
    have := h k
    rw [hy] at this
    exact ⟨k, hk, le_bot_iff.mp this⟩
  · exact zero_le_one
  · exact le_rfl

variable [Fintype K] [DecidableEq K] [DecidableEq ι]

omit [DecidableEq ι] in
theorem ex_all (Z : Finset K) : ex p (all Z) = ∏ k ∈ Z, p k := by
  have h : all Z = fun x : K → Bool => if ∀ k ∈ Z, x k = true then (1:ℝ) else 0 := by
    funext x; unfold all; congr
  rw [h, ex_cylinder Z fun _ => true]
  exact prod_congr rfl fun _ _ => ite_eq_left rfl

theorem none_insert (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1) (C : ι → Finset K) (S : Finset ι)
    (a : ι) : ex p (none C (insert a S)) ≤
      ex p (none C S)*Real.exp (-(∏ k ∈ C a, p k-∑ j ∈ S, corr p C a j)) := by
  let far := S.filter fun j => Disjoint (C a) (C j)
  let near := S.filter fun j => ¬Disjoint (C a) (C j)
  set m := ∏ k ∈ C a, p k-∑ j ∈ S, corr p C a j
  have hN : 0 ≤ ex p (none C S) := ex_nonneg h0 h1 fun x => (none_mem C S x).1
  -- the events far from `a` are independent of it
  have e1 : ex p (fun x => all (C a) x*none C far x) = ex p (all (C a))*ex p (none C far) := by
    refine ex_mul_of_disjoint (C a) (fun x y => ?_) fun x y => ?_
    · unfold all; congr 1; exact propext (forall₂_congr fun k hk => by simp [mix, hk])
    · unfold none; congr 1
      refine propext (forall₂_congr fun i hi => exists_congr fun k => and_congr_right fun hk => ?_)
      have := disjoint_right.mp (mem_filter.mp hi).2 hk
      simp [mix, this]
  have e2 (j : ι) (hj : j ∈ near) :
      ex p (fun x => all (C a ∪ C j) x*none C far x) ≤ corr p C a j*ex p (none C far) := by
    have h2 := harris h0 h1 (all_nonneg (C a ∪ C j)) (all_mono _) (fun x => (none_mem C far x).2)
      (none_anti C far)
    have h3 : corr p C a j = ∏ k ∈ C a ∪ C j, p k := ite_eq_right (mem_filter.mp hj).2
    rwa [ex_all, ← h3] at h2
  have e3 : ex p (fun x => all (C a) x*none C far x-∑ j ∈ near, all (C a ∪ C j) x*none C far x) ≤
      ex p (none C S)-ex p (none C (insert a S)) := by
    rw [← ex_sub]
    refine ex_mono h0 h1 fun x => ?_
    by_cases hf : ∀ i ∈ far, ∃ k ∈ C i, x k = false
    · have nf : none C far x = 1 := ite_eq_left hf
      simp only [nf, mul_one]
      by_cases ha : ∀ k ∈ C a, x k = true
      · have na : none C (insert a S) x = 0 := ite_eq_right fun h => by
          obtain ⟨k, hk, hx⟩ := h a (mem_insert_self _ _)
          rw [ha k hk] at hx; exact absurd hx (by decide)
        rw [na, sub_zero, show all (C a) x = 1 from ite_eq_left ha]
        by_cases hs : ∀ i ∈ S, ∃ k ∈ C i, x k = false
        · rw [show none C S x = 1 from ite_eq_left hs]
          have := sum_nonneg fun j (_ : j ∈ near) => all_nonneg (C a ∪ C j) x
          linarith
        · push Not at hs
          obtain ⟨j, hj, hx⟩ := hs
          have hn : j ∈ near := mem_filter.mpr ⟨hj, fun hd => by
            obtain ⟨k, hk, h⟩ := hf j (mem_filter.mpr ⟨hj, hd⟩)
            exact hx k hk h⟩
          have h2 : all (C a ∪ C j) x = 1 := ite_eq_left fun k hk => by
            rcases mem_union.mp hk with hk | hk
            · exact ha k hk
            · exact Bool.eq_true_of_not_eq_false (hx k hk)
          have h3 := single_le_sum (fun j _ => all_nonneg (C a ∪ C j) x) hn
          have h4 := (none_mem C S x).1
          simp only [h2] at h3
          linarith
      · have : none C (insert a S) x ≤ none C S x := by
          unfold none; split_ifs with h2 h3 h3
          · exact le_rfl
          · exact absurd (fun i hi => h2 i (mem_insert_of_mem hi)) h3
          · exact zero_le_one
          · exact le_rfl
        have h2 := sum_nonneg fun j (_ : j ∈ near) => all_nonneg (C a ∪ C j) x
        rw [show all (C a) x = 0 from ite_eq_right ha]
        linarith
    · have nf : none C far x = 0 := ite_eq_right hf
      have : none C (insert a S) x ≤ none C S x := by
        unfold none; split_ifs with h2 h3 h3
        · exact le_rfl
        · exact absurd (fun i hi => h2 i (mem_insert_of_mem hi)) h3
        · exact zero_le_one
        · exact le_rfl
      simp only [nf, mul_zero, sum_const_zero, sub_zero]
      linarith
  rw [ex_sub, e1, ex_sum, ex_all] at e3
  have e4 : ∑ j ∈ near, corr p C a j = ∑ j ∈ S, corr p C a j :=
    sum_filter_of_ne fun j _ hj hd => hj (ite_eq_left hd)
  have e5 : m*ex p (none C far) ≤ ex p (none C S)-ex p (none C (insert a S)) := by
    refine le_trans ?_ e3
    rw [sub_mul, ← e4, sum_mul]
    exact sub_le_sub_left (sum_le_sum e2) _
  have e6 : ex p (none C S) ≤ ex p (none C far) := by
    refine ex_mono h0 h1 fun x => ?_
    unfold none; split_ifs with h2 h3 h3
    · exact le_rfl
    · exact absurd (fun i hi => h2 i (mem_filter.mp hi).1) h3
    · exact zero_le_one
    · exact le_rfl
  have e7 : ex p (none C (insert a S)) ≤ ex p (none C S) := by
    refine ex_mono h0 h1 fun x => ?_
    unfold none; split_ifs with h2 h3 h3
    · exact le_rfl
    · exact absurd (fun i hi => h2 i (mem_insert_of_mem hi)) h3
    · exact zero_le_one
    · exact le_rfl
  rcases le_total m 0 with hm | hm
  · exact e7.trans (le_mul_of_one_le_right hN (Real.one_le_exp (by linarith)))
  · have h2 := Real.add_one_le_exp (-m)
    nlinarith [mul_le_mul_of_nonneg_left e6 hm, mul_le_mul_of_nonneg_left h2 hN]

/-- The lower tail bound for a whole family. -/
theorem none_le (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1) (C : ι → Finset K) (S : Finset ι) :
    ex p (none C S) ≤ Real.exp (-(∑ i ∈ S, ∏ k ∈ C i, p k-
      (∑ i ∈ S, ∑ j ∈ S.erase i, corr p C i j)/2)) := by
  induction S using Finset.induction_on with
  | empty =>
    have : none C ∅ = fun _ : K → Bool => (1:ℝ) := funext fun x => ite_eq_left (by simp)
    rw [this, ex_const]; simp
  | insert a S ha ih =>
    refine (none_insert h0 h1 C S a).trans ?_
    refine (mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    have h2 : ∑ i ∈ S, ∑ j ∈ (insert a S).erase i, corr p C i j =
        ∑ i ∈ S, ∑ j ∈ S.erase i, corr p C i j+∑ i ∈ S, corr p C a i := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have : a ≠ i := fun h => ha (h ▸ hi)
      rw [erase_insert_of_ne this, sum_insert (fun h => ha (mem_of_mem_erase h)), add_comm]
      congr 1
      simp only [corr, disjoint_comm, union_comm]
    rw [sum_insert ha, sum_insert ha, h2, erase_insert ha]
    ring

/-- The same bound after thinning the family by a factor `z`. -/
theorem none_thin [Fintype ι] (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1) (C : ι → Finset K)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ex p (none C univ) ≤ Real.exp (-(z*∑ i, ∏ k ∈ C i, p k-
      z^2*(∑ i, ∑ j ∈ univ.erase i, corr p C i j)/2)) := by
  let f (x : ι → Bool) : ℝ := (∑ i, ∑ j ∈ univ.erase i, corr p C i j*all {i, j} x)/2-
    ∑ i, (∏ k ∈ C i, p k)*all {i} x
  have e : ex (fun _ : ι => z) f = z^2*(∑ i, ∑ j ∈ univ.erase i, corr p C i j)/2-
      z*∑ i, ∏ k ∈ C i, p k := by
    have h2 : ex (fun _ : ι => z) (fun x => (∑ i, ∑ j ∈ univ.erase i, corr p C i j*all {i, j} x)/2)
        = z^2*(∑ i, ∑ j ∈ univ.erase i, corr p C i j)/2 := by
      simp only [div_eq_mul_inv]
      rw [ex_mul_right, ex_sum, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [ex_sum, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [ex_mul_left, ex_all, prod_const, card_pair (ne_of_mem_erase hj).symm, mul_comm]
    have h3 : ex (fun _ : ι => z) (fun x => ∑ i, (∏ k ∈ C i, p k)*all {i} x) =
        z*∑ i, ∏ k ∈ C i, p k := by
      rw [ex_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [ex_mul_left, ex_all, prod_const, card_singleton, pow_one, mul_comm]
    rw [ex_sub, h2, h3]
  obtain ⟨x, hx⟩ : ∃ x, f x ≤ ex (fun _ : ι => z) f := by
    by_contra! h
    have : ex (fun _ : ι => z) (fun _ => ex (fun _ : ι => z) f) < ex (fun _ : ι => z) f := by
      have hw : ∑ x, wt (fun _ : ι => z) x = 1 := sum_wt
      have hne : ∃ x ∈ (univ : Finset (ι → Bool)), 0 < wt (fun _ : ι => z) x := by
        by_contra! hc
        have h3 : ∑ x, wt (fun _ : ι => z) x ≤ 0 := sum_nonpos hc
        rw [hw] at h3; linarith
      obtain ⟨x, -, hpos⟩ := hne
      refine sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (h y).le
        (wt_nonneg (fun _ => hz0) (fun _ => hz1) y)) ⟨x, mem_univ _, ?_⟩
      exact mul_lt_mul_of_pos_left (h x) hpos
    rw [ex_const] at this
    exact lt_irrefl _ this
  let S := univ.filter fun i => x i = true
  have h2 : ex p (none C univ) ≤ ex p (none C S) := by
    refine ex_mono h0 h1 fun x => ?_
    unfold none; split_ifs with h2 h3 h3
    · exact le_rfl
    · exact absurd (fun i _ => h2 i (mem_univ _)) h3
    · exact zero_le_one
    · exact le_rfl
  refine h2.trans ((none_le h0 h1 C S).trans (Real.exp_le_exp.mpr ?_))
  rw [e] at hx
  have h3 : ∑ i, (∏ k ∈ C i, p k)*all {i} x = ∑ i ∈ S, ∏ k ∈ C i, p k := by
    rw [sum_filter]; refine sum_congr rfl fun i _ => ?_
    simp only [all, mem_singleton, forall_eq, mul_ite, mul_one, mul_zero]
  have h4 : ∑ i, ∑ j ∈ univ.erase i, corr p C i j*all {i, j} x =
      ∑ i ∈ S, ∑ j ∈ S.erase i, corr p C i j := by
    rw [sum_filter]; refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [← filter_erase, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      simp only [all, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, hi, true_and,
        mul_ite, mul_one, mul_zero]
    · refine sum_eq_zero fun j _ => ?_
      simp [all, hi]
  change _/2-_ ≤ _ at hx
  rw [h3, h4] at hx
  linarith

end LocRam
