import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
Finite weighted counting for a sample in which each point is kept
independently with weight `θ`.  No measure theory is used.
-/

namespace ChaeLeeThreefoldSumsets

open Finset
open scoped Classical

noncomputable section

section Prob

variable {α : Type*} [Fintype α]

/-- The product weight of a sample. -/
def wt (θ : ℝ) (B : Finset α) : ℝ := θ ^ B.card * (1 - θ) ^ (Bᶜ).card

/-- Weighted sum over all samples. -/
def ex (θ : ℝ) (g : Finset α → ℝ) : ℝ := ∑ B, wt θ B * g B

/-- Total weight of the samples with a property. -/
def pr (θ : ℝ) (A : Finset α → Prop) : ℝ := ex θ (fun B => if A B then 1 else 0)

lemma wt_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (B : Finset α) : 0 ≤ wt θ B :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

lemma ex_mono {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {f g : Finset α → ℝ} (h : ∀ B, f B ≤ g B) :
    ex θ f ≤ ex θ g :=
  Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (h B) (wt_nonneg h0 h1 B)

lemma ex_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {f : Finset α → ℝ} (h : ∀ B, 0 ≤ f B) :
    0 ≤ ex θ f :=
  Finset.sum_nonneg fun B _ => mul_nonneg (wt_nonneg h0 h1 B) (h B)

lemma pr_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (A : Finset α → Prop) : 0 ≤ pr θ A :=
  ex_nonneg h0 h1 fun B => by split_ifs <;> norm_num

lemma pr_mono {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {A A' : Finset α → Prop} (h : ∀ B, A B → A' B) :
    pr θ A ≤ pr θ A' := by
  refine ex_mono h0 h1 fun B => ?_
  by_cases hA : A B
  · simp [hA, h B hA]
  · simp only [hA, ite_false]; split_ifs <;> norm_num

lemma ex_sum {ι : Type*} (θ : ℝ) (s : Finset ι) (f : ι → Finset α → ℝ) :
    ex θ (fun B => ∑ i ∈ s, f i B) = ∑ i ∈ s, ex θ (f i) := by
  unfold ex; simp_rw [Finset.mul_sum]; exact Finset.sum_comm

lemma ex_sub (θ : ℝ) (f g : Finset α → ℝ) :
    ex θ (fun B => f B - g B) = ex θ f - ex θ g := by
  unfold ex; simp_rw [mul_sub]; exact Finset.sum_sub_distrib _ _

lemma pr_union {ι : Type*} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (s : Finset ι)
    {A : Finset α → Prop} (Q : ι → Finset α → Prop) (h : ∀ B, A B → ∃ i ∈ s, Q i B) :
    pr θ A ≤ ∑ i ∈ s, pr θ (Q i) := by
  unfold pr; rw [← ex_sum]
  refine ex_mono h0 h1 fun B => ?_
  have hn : ∀ i ∈ s, (0:ℝ) ≤ if Q i B then 1 else 0 := fun i _ => by split_ifs <;> norm_num
  by_cases hA : A B
  · obtain ⟨i, hi, hq⟩ := h B hA
    simp only [hA, ite_true]
    calc (1:ℝ) = if Q i B then 1 else 0 := by simp [hq]
      _ ≤ _ := Finset.single_le_sum hn hi
  · simp only [hA, ite_false]; exact Finset.sum_nonneg hn

lemma split_sum (x : α) (f : Finset α → ℝ) :
    ∑ B, f B = ∑ C ∈ (univ.erase x).powerset, (f C + f (insert x C)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_powerset_insert (Finset.notMem_erase x univ),
    Finset.insert_erase (Finset.mem_univ x), Finset.powerset_univ]

lemma ex_one (θ : ℝ) : ex θ (fun _ : Finset α => 1) = 1 := by
  unfold ex wt
  have := Finset.prod_add (fun _ : α => θ) (fun _ => 1 - θ) univ
  simp only [Finset.prod_const, add_sub_cancel, one_pow, Finset.powerset_univ] at this
  refine Eq.trans ?_ this.symm
  refine Finset.sum_congr rfl fun B _ => ?_
  simp only [mul_one, Finset.compl_eq_univ_sdiff]

lemma ex_single (θ : ℝ) (x : α) (g : Finset α → ℝ) :
    ex θ (fun B => if x ∈ B then g B else 0) = θ * ex θ (fun B => g (insert x B)) := by
  unfold ex
  rw [split_sum x, split_sum x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hx : x ∉ C := fun h => by
    have := Finset.mem_powerset.1 hC h; simp at this
  have e1 : (insert x C).card = C.card + 1 := Finset.card_insert_of_notMem hx
  have e2 : (Cᶜ).card = ((insert x C)ᶜ).card + 1 := by
    have h1 := Finset.card_compl_add_card C
    have h2 := Finset.card_compl_add_card (insert x C)
    omega
  simp only [hx, ite_false, Finset.mem_insert_self, ite_true, Finset.insert_idem]
  unfold wt
  rw [e1, e2]; ring

lemma ex_subset (θ : ℝ) (S : Finset α) (g : Finset α → ℝ) :
    ex θ (fun B => if S ⊆ B then g B else 0) = θ ^ S.card * ex θ (fun B => g (B ∪ S)) := by
  induction S using Finset.induction_on generalizing g with
  | empty => simp
  | insert x S hx ih =>
    have h1 : (fun B : Finset α => if insert x S ⊆ B then g B else 0) =
        fun B => if S ⊆ B then (if x ∈ B then g B else 0) else 0 := by
      funext B
      by_cases h1 : S ⊆ B <;> by_cases h2 : x ∈ B <;> simp [Finset.insert_subset_iff, h1, h2]
    rw [h1, ih]
    have h2 : (fun B : Finset α => if x ∈ B ∪ S then g (B ∪ S) else 0) =
        fun B => if x ∈ B then g (B ∪ S) else 0 := by
      funext B; simp [hx]
    rw [h2, ex_single θ x (fun B => g (B ∪ S)), Finset.card_insert_of_notMem hx, pow_succ, mul_assoc]
    congr 3
    funext B; congr 1; ext a; simp

lemma pr_subset (θ : ℝ) (S : Finset α) : pr θ (fun B => S ⊆ B) = θ ^ S.card := by
  have := ex_subset θ S (fun _ => 1)
  rw [ex_one, mul_one] at this
  rw [← this]; unfold pr; congr 1; funext B
  by_cases h : S ⊆ B <;> simp [h]

set_option maxHeartbeats 1000000 in
/-- The elementary absence estimate behind Janson's inequality. -/
lemma absence {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (r : ℕ) (F : Finset (Finset α))
    (hc : ∀ E ∈ F, E.card = r)
    (hov : ∀ E ∈ F, ∑ E' ∈ F.filter (fun E' => E' ≠ E ∧ ¬ Disjoint E' E), θ ^ (E' \ E).card ≤ 1 / 2) :
    pr θ (fun B => ∀ E ∈ F, ¬ E ⊆ B) ≤ (1 - θ ^ r / 2) ^ F.card := by
  induction F using Finset.induction_on with
  | empty => simp [pr, ex_one]
  | insert E F hE ih =>
    have hr1 : θ ^ r ≤ 1 := pow_le_one₀ h0 h1
    have hr0 : 0 ≤ θ ^ r := pow_nonneg h0 r
    have hmono : ∀ E₁ ∈ F, ∑ E' ∈ F.filter (fun E' => E' ≠ E₁ ∧ ¬ Disjoint E' E₁),
        θ ^ (E' \ E₁).card ≤ 1 / 2 := by
      intro E₁ h
      refine le_trans ?_ (hov E₁ (Finset.mem_insert_of_mem h))
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
        (fun _ _ _ => pow_nonneg h0 _)
    have IH := ih (fun E' h => hc E' (Finset.mem_insert_of_mem h)) hmono
    set A : Finset α → Prop := fun B => ∀ E ∈ F, ¬ E ⊆ B with hA
    set D0 : Finset α → Prop := fun B => ∀ E' ∈ F, Disjoint E' E → ¬ E' ⊆ B with hD0
    set O := F.filter (fun E' => E' ≠ E ∧ ¬ Disjoint E' E) with hO
    -- decomposition
    have hdec : pr θ (fun B => ∀ E' ∈ insert E F, ¬ E' ⊆ B)
        = pr θ A - θ ^ r * ex θ (fun B => if A (B ∪ E) then 1 else 0) := by
      rw [← hc E (Finset.mem_insert_self _ _), ← ex_subset θ E (fun B => if A B then 1 else 0)]
      unfold pr; rw [← ex_sub]
      congr 1; funext B
      simp only [Finset.forall_mem_insert]
      change (if ¬ E ⊆ B ∧ A B then (1:ℝ) else 0) = _
      by_cases h₁ : E ⊆ B <;> by_cases h₂ : A B <;> simp [h₁, h₂]
    have hlow : pr θ D0 / 2 ≤ ex θ (fun B => if A (B ∪ E) then 1 else 0) := by
      have hpt : ∀ B : Finset α, (if D0 B then (1:ℝ) else 0)
          - ∑ E' ∈ O, (if E' \ E ⊆ B then (if D0 B then (1:ℝ) else 0) else 0)
          ≤ if A (B ∪ E) then 1 else 0 := by
        intro B
        have hn : ∀ E' ∈ O, (0:ℝ) ≤ (if E' \ E ⊆ B then (if D0 B then (1:ℝ) else 0) else 0) := by
          intro E' _; split_ifs <;> norm_num
        have hs := Finset.sum_nonneg hn
        by_cases hd : D0 B
        · by_cases ha : A (B ∪ E)
          · simp only [hd, ha, ite_true] at hs ⊢; linarith
          · simp only [hA] at ha; push Not at ha
            obtain ⟨E', hE', hsub⟩ := ha
            have hnd : ¬ Disjoint E' E := by
              intro hdis
              refine hd E' hE' hdis fun a haE => ?_
              rcases Finset.mem_union.1 (hsub haE) with h | h
              · exact h
              · exact absurd h (Finset.disjoint_left.1 hdis haE)
            have hmem : E' ∈ O := by
              simp only [hO, Finset.mem_filter]
              exact ⟨hE', fun h => hE (h ▸ hE'), hnd⟩
            have h2 : E' \ E ⊆ B := by
              intro a ha
              rw [Finset.mem_sdiff] at ha
              rcases Finset.mem_union.1 (hsub ha.1) with h | h
              · exact h
              · exact absurd h ha.2
            have := Finset.single_le_sum hn hmem
            simp only [h2, hd, ite_true] at this ⊢
            split_ifs <;> linarith
        · simp only [hd, ite_false, ite_self, Finset.sum_const_zero, sub_zero]
          split_ifs <;> norm_num
      have h3 := ex_mono h0 h1 hpt
      rw [ex_sub, ex_sum] at h3
      have h4 : ∑ E' ∈ O, ex θ (fun B => if E' \ E ⊆ B then (if D0 B then (1:ℝ) else 0) else 0)
          ≤ ∑ E' ∈ O, θ ^ (E' \ E).card * pr θ D0 := by
        refine Finset.sum_le_sum fun E' _ => ?_
        rw [ex_subset θ (E' \ E) (fun B => if D0 B then 1 else 0)]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0 _)
        refine ex_mono h0 h1 fun B => ?_
        have hi : D0 (B ∪ (E' \ E)) → D0 B :=
          fun hB E'' h h' hs => hB E'' h h' (hs.trans Finset.subset_union_left)
        by_cases h1 : D0 (B ∪ (E' \ E))
        · simp [h1, hi h1]
        · simp only [h1, ite_false]; split_ifs <;> norm_num
      rw [← Finset.sum_mul] at h4
      have h5 : ∑ E' ∈ O, θ ^ (E' \ E).card ≤ 1 / 2 := by
        refine le_trans ?_ (hov E (Finset.mem_insert_self _ _))
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
          (fun _ _ _ => pow_nonneg h0 _)
      have h6 := mul_le_mul_of_nonneg_right h5 (pr_nonneg h0 h1 D0)
      have h9 : pr θ D0 = ex θ (fun B => if D0 B then (1:ℝ) else 0) := by
        unfold pr; congr 1; funext B; congr
      linarith
    have hAD : pr θ A ≤ pr θ D0 := pr_mono h0 h1 fun B hB E' h _ => hB E' h
    rw [hdec, Finset.card_insert_of_notMem hE, pow_succ]
    have h7 : θ ^ r * (pr θ A / 2) ≤ θ ^ r * ex θ (fun B => if A (B ∪ E) then 1 else 0) :=
      mul_le_mul_of_nonneg_left (by linarith) hr0
    have h8 := mul_le_mul_of_nonneg_right IH (by linarith : 0 ≤ 1 - θ ^ r / 2)
    nlinarith

/-- Disjoint occurrence of members of a family. -/
lemma disjoint_occurrence {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (Q : Finset (Finset α)) (u : ℕ) :
    pr θ (fun B => ∃ φ : Fin u → Finset α, (∀ i, φ i ∈ Q) ∧ (∀ i j, i ≠ j → Disjoint (φ i) (φ j)) ∧
      ∀ i, φ i ⊆ B) ≤ (∑ V ∈ Q, θ ^ V.card) ^ u := by
  have h := pr_union h0 h1 (Fintype.piFinset fun _ : Fin u => Q)
    (A := fun B => ∃ φ : Fin u → Finset α, (∀ i, φ i ∈ Q) ∧
      (∀ i j, i ≠ j → Disjoint (φ i) (φ j)) ∧ ∀ i, φ i ⊆ B)
    (fun φ B => (∀ i j, i ≠ j → Disjoint (φ i) (φ j)) ∧ ∀ i, φ i ⊆ B)
    (fun B ⟨φ, a, b, c⟩ => ⟨φ, Fintype.mem_piFinset.2 a, b, c⟩)
  refine h.trans ?_
  have e : (∑ V ∈ Q, θ ^ V.card) ^ u = ∑ φ ∈ Fintype.piFinset (fun _ : Fin u => Q), ∏ i, θ ^ (φ i).card := by
    have := Finset.prod_univ_sum (fun _ : Fin u => Q) (fun _ V => θ ^ V.card)
    simpa using this
  rw [e]
  refine Finset.sum_le_sum fun φ _ => ?_
  by_cases hd : ∀ i j, i ≠ j → Disjoint (φ i) (φ j)
  · have hcard : (univ.biUnion φ).card = ∑ i, (φ i).card :=
      Finset.card_biUnion fun i _ j _ hij => hd i j hij
    rw [Finset.prod_pow_eq_pow_sum, ← hcard, ← pr_subset]
    exact pr_mono h0 h1 fun B hB => Finset.biUnion_subset.2 fun i _ => hB.2 i
  · have : pr θ (fun B => (∀ i j, i ≠ j → Disjoint (φ i) (φ j)) ∧ ∀ i, φ i ⊆ B) = 0 := by
      simp [pr, ex, hd]
    rw [this]; exact Finset.prod_nonneg fun _ _ => pow_nonneg h0 _

/-- If the total weight of the bad samples is below one, a good sample exists. -/
lemma exists_of_pr_lt_one {θ : ℝ} {A : Finset α → Prop}
    (h : pr θ A < 1) : ∃ B, ¬ A B := by
  by_contra hc; push Not at hc
  have : pr θ A = 1 := by simp [pr, hc, ex_one]
  linarith

end Prob

/-- A weak sunflower lemma: a fixed core of bounded size can be removed so that many sets
become pairwise disjoint. -/
lemma sunflower {ι α : Type*} (A s : ℕ) (hs : 1 ≤ s) (a : ℕ) (ha : a ≤ A) (I : Finset ι)
    (H : ι → Finset α) (hH : ∀ i ∈ I, (H i).card ≤ a) (hI : ((A + 1) * s) ^ (a + 1) ≤ I.card) :
    ∃ K : Finset α, K.card ≤ a ∧ ∃ J ⊆ I, s ≤ J.card ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (H i \ K) (H j \ K) := by
  induction a generalizing I H with
  | zero =>
    refine ⟨∅, by simp, I, subset_rfl, ?_, fun i hi j hj _ => ?_⟩
    · refine le_trans ?_ hI; simp only [zero_add, pow_one]; nlinarith
    · have : H i = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (hH i hi))
      simp [this]
  | succ a ih =>
    -- a maximal disjoint subfamily
    obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image
      (I.powerset.filter fun J => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (H i) (H j)) Finset.card
      ⟨∅, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_powerset] at hJ hmax
    by_cases hJs : s ≤ J.card
    · exact ⟨∅, by simp, J, hJ.1, hJs, by simpa using hJ.2⟩
    push Not at hJs
    set L := (A + 1) * s with hL
    set X := J.biUnion H with hX
    have hXc : X.card ≤ s * (a + 1) := by
      refine (Finset.card_biUnion_le_card_mul J H (a + 1) fun i hi => hH i (hJ.1 hi)).trans ?_
      exact Nat.mul_le_mul_right _ hJs.le
    have hcov : ∀ i ∈ I \ J, ∃ x ∈ X, x ∈ H i := by
      intro i hi
      rw [Finset.mem_sdiff] at hi
      by_contra hcon; push Not at hcon
      have hd : ∀ j ∈ J, Disjoint (H i) (H j) := by
        intro j hj
        rw [Finset.disjoint_left]; intro x hx hx'
        exact hcon x (Finset.mem_biUnion.2 ⟨j, hj, hx'⟩) hx
      have := hmax (insert i J) ⟨Finset.insert_subset hi.1 hJ.1, by
        intro p hp q hq hpq
        rcases Finset.mem_insert.1 hp with rfl | hp <;> rcases Finset.mem_insert.1 hq with rfl | hq
        · exact absurd rfl hpq
        · exact hd q hq
        · exact (hd p (by assumption)).symm
        · exact hJ.2 p hp q hq hpq⟩
      rw [Finset.card_insert_of_notMem hi.2] at this
      omega
    have hLpos : 1 ≤ L := by rw [hL]; nlinarith
    -- pigeonhole
    have hex : ∃ x ∈ X, L ^ (a + 1) ≤ (I.filter fun i => x ∈ H i).card := by
      by_contra hcon; push Not at hcon
      have h1 : (I \ J).card ≤ ∑ x ∈ X, (I.filter fun i => x ∈ H i).card := by
        refine le_trans (Finset.card_le_card ?_) (Finset.card_biUnion_le (s := X)
          (t := fun x => I.filter fun i => x ∈ H i))
        intro i hi
        obtain ⟨x, hx, hxi⟩ := hcov i hi
        exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hi).1, hxi⟩⟩
      have h2 : ∑ x ∈ X, (I.filter fun i => x ∈ H i).card ≤ X.card * L ^ (a + 1) := by
        rw [← smul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (hcon x hx).le
      have h3 : I.card ≤ (I \ J).card + J.card := by
        have := Finset.card_sdiff_add_card_inter I J
        have h' := Finset.card_le_card (Finset.inter_subset_right (s₁ := I) (s₂ := J))
        omega
      have h4 : X.card * L ^ (a + 1) ≤ s * (a + 1) * L ^ (a + 1) := Nat.mul_le_mul_right _ hXc
      have h5 : s ≤ s * L ^ (a + 1) := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
      have h6 : s * (a + 1) * L ^ (a + 1) + s * L ^ (a + 1) ≤ L ^ (a + 1 + 1) := by
        rw [pow_succ L (a + 1), ← add_mul, mul_comm]
        refine Nat.mul_le_mul_left _ ?_
        rw [hL]; nlinarith
      omega
    obtain ⟨x, _, hx⟩ := hex
    obtain ⟨K, hK, J', hJ', hs', hdis⟩ := ih (by omega) (I.filter fun i => x ∈ H i)
      (fun i => (H i).erase x) (fun i hi => by
        rw [Finset.mem_filter] at hi
        rw [Finset.card_erase_of_mem hi.2]; have := hH i hi.1; omega) hx
    refine ⟨insert x K, (Finset.card_insert_le _ _).trans (by omega), J',
      hJ'.trans (Finset.filter_subset _ _), hs', fun i hi j hj hij => ?_⟩
    have := hdis i hi j hj hij
    have e : ∀ S : Finset α, S \ insert x K = S.erase x \ K := by
      intro S; ext y; simp; tauto
    rw [e, e]; exact this

end

end ChaeLeeThreefoldSumsets
