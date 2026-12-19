module

public import Conjectures.MajorityRegular.Gains

/-!
# Counting exceptional conflicting occurrences after marking
-/

@[expose] public section

namespace RegularMajority.Smooth
noncomputable section
open Finset
open scoped Classical

variable {V I : Type*} [Fintype V] {t : Tests V I} {S : System V I} {n : ℕ}

def clash (t : Tests V I) (T : Finset V) (b : Draw V) (i : I) : Finset V :=
  T.filter fun v => v ∈ t.trials i ∧ t.word i v ≠ b v

def costly (t : Tests V I) (T : Finset V) (b : Draw V) (D : Finset V) (v : V) (i : I) : Prop :=
  (T \ t.trials i).card ≤ 28 ∧ D ⊆ T \ clash t T b i ∧ v ∈ clash t T b i

def extra [Fintype I] (t : Tests V I) (T : Finset V) (b : Draw V) (D : Finset V) : ℝ :=
  ∑ v ∈ T, ∑ i, mark (costly t T b D v i)

def missTest (m a : ℕ) : Bool :=
  decide (2 * a * (m-a).choose 18 ≤ 3 * m.choose 18)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem miss_check :
    checkBelow (fun r => checkBelow (missTest (75+r)) (75+r+1)) 8 = true := by
  decide +kernel

lemma miss_bound {m a : ℕ} (hm : 75 ≤ m) (hm' : m ≤ 82) (ha : a ≤ m) :
    2 * a * (m-a).choose 18 ≤ 3 * m.choose 18 := by
  have h := checked miss_check (show m-75 < 8 by omega)
  rw [show 75+(m-75) = m by omega] at h
  simpa only [missTest,decide_eq_true_eq] using checked h (show a < m+1 by omega)

section Counts
variable {T D : Finset V}

omit [Fintype V] in
/-- A test contributing exceptions meets at least 47 trials. If it
conflicts at a of them, at most a occurrences can be charged, and all
18 marks must avoid these a trials. -/
lemma count_one (t : Tests V I) (b : Draw V) (i : I)
    (hm : 75 ≤ T.card) (hm' : T.card ≤ 82) :
    94 * (∑ D ∈ T.powersetCard 18, ∑ v ∈ T, mark (costly t T b D v i)) ≤
      3 * ((T.powersetCard 18).card : ℝ) * (T ∩ t.trials i).card := by
  by_cases h : (T \ t.trials i).card ≤ 28
  · let A := clash t T b i
    have hA : A ⊆ T := filter_subset _ _
    have width : 47 ≤ (T ∩ t.trials i).card := by
      have := card_sdiff_add_card_inter T (t.trials i)
      omega
    have one (D : Finset V) (hd : D ∈ T.powersetCard 18) :
        (∑ v ∈ T, mark (costly t T b D v i)) ≤
          (if D ∈ (T \ A).powersetCard 18 then (1:ℝ) else 0) * A.card := by
      by_cases hd' : D ⊆ T \ A
      · have md := mem_powersetCard.mpr ⟨hd',(mem_powersetCard.mp hd).2⟩
        rw [ite_eq_left md,one_mul]
        have e : T.filter (· ∈ A) = A := by
          ext x
          simp only [mem_filter]
          exact ⟨And.right,fun ha => ⟨hA ha,ha⟩⟩
        change (∑ v ∈ T, mark ((T \ t.trials i).card ≤ 28 ∧ D ⊆ T \ A ∧ v ∈ A)) ≤ _
        simp only [mark,h,hd',true_and,sum_boole,e,le_refl]
      · refine le_trans (b := (0:ℝ)) ?_ (by split <;> positivity)
        apply le_of_eq
        apply sum_eq_zero
        intro v _
        exact ite_eq_right (fun he : costly t T b D v i => hd' he.2.1)
    have total : (∑ D ∈ T.powersetCard 18, ∑ v ∈ T, mark (costly t T b D v i)) ≤
        ((T \ A).powersetCard 18).card * (A.card : ℝ) := by
      refine (sum_le_sum one).trans ?_
      rw [← sum_mul,sum_boole]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_le_card (show (T.powersetCard 18).filter
        (· ∈ (T \ A).powersetCard 18) ⊆ (T \ A).powersetCard 18 from
          fun _ he => (mem_filter.mp he).2)
    refine (mul_le_mul_of_nonneg_left total (by norm_num : (0:ℝ) ≤ 94)).trans ?_
    rw [card_powersetCard,card_sdiff_of_subset hA,card_powersetCard]
    have hh : 2 * (A.card : ℝ) * (T.card-A.card).choose 18 ≤ 3 * (T.card.choose 18 : ℝ) :=
      by exact_mod_cast miss_bound hm hm' (card_le_card hA)
    have hw : (47:ℝ) ≤ (T ∩ t.trials i).card := by exact_mod_cast width
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
    linarith only [hh]
  · simp only [costly,h,false_and,mark,ite_false,sum_const_zero,mul_zero]
    positivity

variable [Fintype I]

lemma sum_mark {Ω : Type*} (E : Finset Ω) (p : Ω → Prop) [DecidablePred p] :
    ∑ i ∈ E, mark (p i) = ((E.filter p).card : ℝ) := by
  rw [← sum_boole p E]
  apply sum_congr rfl
  intro i _
  by_cases hi : p i <;> simp [mark,hi]

omit [Fintype V] in
lemma total_width (ht : Setup t) (T : Finset V) :
    ∑ i, ((T ∩ t.trials i).card : ℝ) ≤ T.card * (252:ℝ) := by
  have eq (i : I) : ((T ∩ t.trials i).card : ℝ) =
      ∑ v ∈ T, mark (v ∈ t.trials i) := by
    rw [sum_mark]
    congr 2
  simp_rw [eq]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro v _
  obtain ⟨J,hJ,hcover⟩ := ht.allTrials v
  rw [sum_mark]
  exact_mod_cast (card_le_card (show univ.filter (fun i => v ∈ t.trials i) ⊆ J from
    fun i hi => hcover i (mem_filter.mp hi).2)).trans hJ

omit [Fintype V] in
/-- On average there are at most 10.6 exceptional charges per
unmarked position, among at most 168 opposing occurrences. -/
theorem count_extra (ht : Setup t) (b : Draw V) (hm : 75 ≤ T.card) (hm' : T.card ≤ 82) :
    (∑ D ∈ T.powersetCard 18, extra t T b D) ≤
      ((T.powersetCard 18).card : ℝ) * (((T.card-18 : ℕ) : ℝ) * (53/5)) := by
  unfold extra
  simp_rw [sum_comm (s := T) (t := (univ : Finset I))]
  rw [sum_comm]
  have h := sum_le_sum (s := univ) fun i _ => count_one t b i hm hm'
  rw [← mul_sum,← mul_sum] at h
  have hw := h.trans (mul_le_mul_of_nonneg_left (total_width ht T) (by positivity))
  have m : (75:ℝ) ≤ T.card := by exact_mod_cast hm
  have hmul := mul_le_mul_of_nonneg_left m
    (show (0:ℝ) ≤ (T.powersetCard 18).card by positivity)
  rw [Nat.cast_sub (by omega : 18 ≤ T.card)]
  push_cast
  linarith only [hw,hmul,show (0:ℝ) ≤ (T.powersetCard 18).card by positivity]
end Counts

end
end RegularMajority.Smooth
