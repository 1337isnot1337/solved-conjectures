import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First recipients and the number of pairs sharing a recipient

These are the finite inequalities used in MULTI.md, Section 4 and STAR.md,
Sections 2 and 3.  A coordinate order is recorded in reverse, so a label's
rank is the number of its successors.  The graph-theoretic arguments that
give such orders and the asymptotic estimates are separate written proofs.
-/

namespace TwinRecipients
open Finset

variable {α : Type*} [Fintype α]

section Fibers
variable [DecidableEq α]

private lemma twice_pairs (n : ℕ) : n.choose 2 * 2 = n * (n - 1) := by
  simpa using Nat.choose_succ_right_eq n 1

/-- For a fixed-point-free recipient map the maximum number of unordered
pairs with common image is attained exactly when all labels other than one
send to that one. -/
theorem shared_pairs (f : α → α) (hne : ∀ i, f i ≠ i) (hk : 3 ≤ Fintype.card α) :
    (∑ a, (univ.filter fun i => f i = a).card.choose 2) ≤ (Fintype.card α - 1).choose 2 ∧
    ((∑ a, (univ.filter fun i => f i = a).card.choose 2) = (Fintype.card α - 1).choose 2 ↔
      ∃ a, ∀ i, i ≠ a → f i = a) := by
  let T (a : α) := univ.filter fun i => f i = a
  have sub (a : α) : T a ⊆ univ.erase a := by
    intro i hi
    obtain ⟨h, he⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨fun e => hne i (he.trans e.symm), h⟩
  by_cases center : ∃ a, ∀ i, i ≠ a → f i = a
  · obtain ⟨a, ha⟩ := center
    have eq : T a = univ.erase a := by
      refine Subset.antisymm (sub a) ?_
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, ha i (mem_erase.mp hi).1⟩
    have count : (∑ b, (T b).card.choose 2) = (Fintype.card α - 1).choose 2 := by
      rw [sum_eq_single a]
      · rw [eq, card_erase_of_mem (mem_univ _), card_univ]
      · intro b _ hb
        have small : T b ⊆ {a} := by
          intro i hi
          refine mem_singleton.mpr (by_contra fun h => ?_)
          exact hb ((mem_filter.mp hi).2.symm.trans (ha i h))
        apply Nat.choose_eq_zero_of_lt
        have := card_le_card small
        rw [card_singleton] at this
        omega
      · exact fun h => False.elim (h (mem_univ a))
    exact ⟨count.le, iff_of_true count ⟨a, ha⟩⟩
  -- Without a common center each fiber has size at most k−2.
  -- Twice the pair count is then at most k(k−3), strictly below (k−1)(k−2).
  · have small (a : α) : (T a).card ≤ Fintype.card α - 2 := by
      have strict : T a ⊂ univ.erase a := by
        refine ⟨sub a, fun h => center ⟨a, fun i hi => ?_⟩⟩
        exact (mem_filter.mp (h (mem_erase.mpr ⟨hi, mem_univ _⟩))).2
      have := card_lt_card strict
      rw [card_erase_of_mem (mem_univ _), card_univ] at this
      omega
    have total : (∑ a, (T a).card) = Fintype.card α := by
      rw [← card_univ]
      exact (card_eq_sum_card_fiberwise (f := f) (fun i _ => mem_univ _)).symm
    have strict : (∑ a, (T a).card.choose 2) * 2 < (Fintype.card α - 1).choose 2 * 2 := by
      calc
        _ ≤ ∑ a, (T a).card * (Fintype.card α - 3) := by
          rw [sum_mul]
          apply sum_le_sum
          intro a _
          rw [twice_pairs]
          have := small a
          exact Nat.mul_le_mul_left _ (by omega)
        _ = Fintype.card α * (Fintype.card α - 3) := by rw [← sum_mul, total]
        _ < _ := by
          rw [twice_pairs]
          obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hk
          rw [hn, add_comm 3]
          simp only [Nat.add_sub_cancel, show n + 3 - 1 = n + 2 by omega,
            show n + 2 - 1 = n + 1 by omega]
          nlinarith
    have lt : (∑ a, (T a).card.choose 2) < (Fintype.card α - 1).choose 2 := by omega
    exact ⟨lt.le, iff_of_false lt.ne center⟩
end Fibers

variable {m q : ℕ}

private lemma amgm (hm : 0 < m) (u z : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hz : ∀ i, 0 ≤ z i)
    (hp : (∏ i, z i) = (∏ i, u i) ^ m) :
    (m : ℝ) * (∏ i, u i) ≤ ∑ i, z i := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h := Real.geom_mean_le_arith_mean univ (fun _ => 1) z
    (fun _ _ => zero_le_one) (by simpa using hm') (fun i _ => hz i)
  simp only [Real.rpow_one, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, one_mul] at h
  rw [hp, Real.pow_rpow_inv_natCast (prod_nonneg fun i _ => hu i) hm.ne'] at h
  rw [mul_comm]
  exact (le_div_iff₀ hm').mp h

/-- Replacing two entries by their geometric mean keeps the product and
gives an explicit lower bound on the loss in AM–GM. -/
private lemma amgm_gap (hm : 0 < m) (u : Fin m → ℝ) (hu : ∀ i, 0 ≤ u i)
    (s t : Fin m) :
    (m : ℝ) * (∏ i, u i) + (Real.sqrt (u s ^ m) - Real.sqrt (u t ^ m)) ^ 2
      ≤ ∑ i, u i ^ m := by
  let w (i : Fin m) := u i ^ m
  have hw (i) : 0 ≤ w i := pow_nonneg (hu i) _
  by_cases h : s = t
  · subst t
    simpa using amgm hm u w hu hw (prod_pow univ m u)
  let a := Real.sqrt (w s)
  let b := Real.sqrt (w t)
  have ha : a ^ 2 = w s := Real.sq_sqrt (hw s)
  have hb : b ^ 2 = w t := Real.sq_sqrt (hw t)
  let z (i : Fin m) := if i = s ∨ i = t then a * b else w i
  have hz (i) : 0 ≤ z i := by
    unfold z
    split
    · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · exact hw i
  have ht : t ∈ univ.erase s := mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩
  have ez (i) (hi : i ∈ (univ.erase s).erase t) : z i = w i := by
    simp [z, (mem_erase.mp (mem_erase.mp hi).2).1, (mem_erase.mp hi).1]
  have hs' : z s = a * b := by simp [z]
  have ht' : z t = a * b := by simp [z]
  have hp : (∏ i, z i) = (∏ i, u i) ^ m := by
    apply Eq.trans _ (prod_pow univ m u)
    change (∏ i, z i) = ∏ i, w i
    rw [← mul_prod_erase _ z (mem_univ s), ← mul_prod_erase _ z ht,
      ← mul_prod_erase _ w (mem_univ s), ← mul_prod_erase _ w ht,
      prod_congr rfl ez, hs', ht', ← ha, ← hb]
    ring
  have hs : (∑ i, z i) + (a - b) ^ 2 = ∑ i, w i := by
    rw [← add_sum_erase _ z (mem_univ s), ← add_sum_erase _ z ht,
      ← add_sum_erase _ w (mem_univ s), ← add_sum_erase _ w ht,
      sum_congr rfl ez, hs', ht', ← ha, ← hb]
    ring
  exact (add_le_add_left (amgm hm u z hu hz hp) ((a - b) ^ 2)).trans_eq hs

section Words

variable (ord : Fin m → α ≃ Fin (q + 1)) (W : α → Finset (Fin m → α))
  (later : ∀ a, ∀ w ∈ W a, ∀ s, ord s (w s) < ord s a)
include later

omit [Fintype α] in
private lemma words_le (a : α) :
    (W a).card ≤ ∏ i, (ord i a).val := by
  let boxes := Fintype.piFinset (δ := fun _ => ℕ) fun i => range (ord i a).val
  have cnt : boxes.card = ∏ i, (ord i a).val := by
    simp only [boxes, Fintype.card_piFinset, card_range]
  rw [← cnt]
  apply card_le_card_of_injOn (fun (w : Fin m → α) i => (ord i (w i)).val)
  · intro w hw
    exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr (later a w hw i)
  · intro w _ v _ h
    exact funext fun i => (ord i).injective (Fin.ext (congrFun h i))

/-- For any label and two positions, the difference of the square roots
of the corresponding powers gives a deficit in the total word count. -/
theorem word_gap (hm : 0 < m) (a : α) (s t : Fin m) :
    (m : ℝ) * ((∑ b, (W b).card : ℕ) : ℝ) +
      (Real.sqrt (((ord s a).val : ℝ) ^ m) - Real.sqrt (((ord t a).val : ℝ) ^ m)) ^ 2
      ≤ (m : ℝ) * ((∑ i ∈ range (q + 1), i ^ m : ℕ) : ℝ) := by
  let u (b : α) (i : Fin m) := ((ord i b).val : ℝ)
  let g (b : α) := (Real.sqrt (u b s ^ m) - Real.sqrt (u b t ^ m)) ^ 2
  have byLabel (b : α) :
      (m : ℝ) * (W b).card + g b ≤ ∑ i, u b i ^ m := by
    have hw : ((W b).card : ℝ) ≤ ∏ i, u b i := by
      unfold u
      exact_mod_cast words_le ord W later b
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg m)) _).trans
      (amgm_gap hm (u b) (fun _ => Nat.cast_nonneg _) s t)
  have byPosition (i : Fin m) :
      (∑ b, u b i ^ m) = ∑ j ∈ range (q + 1), (j : ℝ) ^ m := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact (ord i).sum_comp (fun j => (j.val : ℝ) ^ m)
  have total := sum_le_sum (s := univ) fun b _ => byLabel b
  rw [sum_add_distrib, ← mul_sum, sum_comm] at total
  simp_rw [byPosition] at total
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  have ga : g a ≤ ∑ b, g b := single_le_sum (f := g) (fun _ _ => sq_nonneg _) (mem_univ a)
  push_cast
  exact (add_le_add_right ga _).trans total

/-- If every letter is after its source label in the corresponding
coordinate order, the total number of distinct words across the labels
is at most the sum of the powers of all successor counts. -/
theorem word_bound (hm : 0 < m) :
    (∑ b, (W b).card) ≤ ∑ i ∈ range (q + 1), i ^ m := by
  let s : Fin m := ⟨0, hm⟩
  have h := word_gap ord W later hm ((ord s).symm (Fin.last q)) s s
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  exact_mod_cast le_of_mul_le_mul_left h hm'

/-- Near the optimum, all coordinate orders must have the same first
label.  The strict hypothesis uses a lower bound on the deficit for losing
one successor at one position in a row that has q successors elsewhere. -/
theorem first_recipient (hm : 0 < m)
    (near : (m : ℝ) * ((∑ i ∈ range (q + 1), i ^ m : ℕ) : ℝ) <
      (m : ℝ) * ((∑ b, (W b).card : ℕ) : ℝ) +
        (Real.sqrt ((q : ℝ) ^ m) - Real.sqrt (((q - 1 : ℕ) : ℝ) ^ m)) ^ 2) :
    ∃ a, ∀ t, ord t a = Fin.last q := by
  let s : Fin m := ⟨0, hm⟩
  let a := (ord s).symm (Fin.last q)
  have has : (ord s a).val = q := by simp [a]
  refine ⟨a, fun t => ?_⟩
  by_contra bad
  have hne : (ord t a).val ≠ q := fun he => bad (Fin.ext he)
  have hle : (ord t a).val ≤ q - 1 := by
    have := (ord t a).isLt
    omega
  have mono (x y : ℕ) (h : x ≤ y) :
      Real.sqrt ((x : ℝ) ^ m) ≤ Real.sqrt ((y : ℝ) ^ m) := by
    exact Real.sqrt_le_sqrt (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) m)
  have loss := word_gap ord W later hm a s t
  rw [has] at loss
  apply (not_le_of_gt near)
  refine le_trans (add_le_add_right ?_ _) loss
  apply sq_le_sq'
  · linarith [mono _ _ hle, mono _ _ (Nat.sub_le q 1)]
  · exact sub_le_sub_left (mono _ _ hle) _

end Words
end TwinRecipients
