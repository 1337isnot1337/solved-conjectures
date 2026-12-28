/-
The estimate `(1 + 2^(-12 k^2) - k/n) W k ≤ W (k+1)`.
-/
import Conjectures.PetrovPairTripleSums.Asymptotic

namespace PetrovPairTripleSums

open Finset

/-- The values that occur at order `k + 1` only. -/
def newSums (k : ℕ) (A : Finset ℤ) : Finset ℤ := S (k + 1) A \ S k A

lemma card_newSums_neg (k : ℕ) (A : Finset ℤ) :
    (newSums k (A.image (- ·))).card = (newSums k A).card := by
  have h : ∀ j, S j (A.image (- ·)) = (S j A).image (- ·) := fun j =>
    S_image j A (- ·) (- ·) neg_injective (fun T _ _ => sum_neg_distrib _)
  rw [newSums, newSums, h, h, ← image_sdiff _ _ neg_injective,
    card_image_of_injective _ neg_injective]

/-- There is always a new sum. -/
lemma newSums_nonempty (k : ℕ) (A : Finset ℤ) (hA : 2 * k + 2 ≤ A.card) :
    (newSums k A).Nonempty := by
  have pos : ∀ B : Finset ℤ, k + 1 ≤ (B.filter (fun x => 0 < x)).card → (newSums k B).Nonempty := by
    intro B hB
    set F := B.filter (fun x => 0 < x) with hF
    have hne : (S (k + 1) B).Nonempty := by
      obtain ⟨T, hT, hc⟩ := exists_subset_card_eq hB
      exact ⟨_, mem_S.2 ⟨T, hT.trans (filter_subset _ _), hc, rfl⟩⟩
    set q := (S (k + 1) B).max' hne with hq
    refine ⟨q, mem_sdiff.2 ⟨max'_mem _ _, fun h => ?_⟩⟩
    obtain ⟨T, hT, hc, hs⟩ := mem_S.1 h
    obtain ⟨v, hvF, hvT⟩ : ∃ v ∈ F, v ∉ T := by
      by_contra hcon
      push Not at hcon
      have := card_le_card (show F ⊆ T from hcon)
      omega
    rw [hF, mem_filter] at hvF
    have : ∑ x ∈ insert v T, x ∈ S (k + 1) B :=
      mem_S.2 ⟨_, insert_subset hvF.1 hT, by rw [card_insert_of_notMem hvT, hc], rfl⟩
    have h9 : ∑ x ∈ insert v T, x ≤ q := le_max' _ _ this
    rw [sum_insert hvT, hs] at h9
    omega
  by_cases h : k + 1 ≤ (A.filter (fun x => 0 < x)).card
  · exact pos A h
  have h' : k + 1 ≤ ((A.image (- ·)).filter (fun x => 0 < x)).card := by
    have h1 : (A.image (- ·)).filter (fun x => 0 < x)
        = (A.filter (fun x => x < 0)).image (- ·) := by
      rw [filter_image]
      congr 1
      exact filter_congr fun x _ => neg_pos
    rw [h1, card_image_of_injective _ neg_injective]
    have h2 : A ⊆ A.filter (fun x => 0 < x) ∪ A.filter (fun x => x < 0) ∪ {0} := by
      intro x hx
      simp only [mem_union, mem_filter, mem_singleton]
      rcases lt_trichotomy x 0 with h | h | h
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
    have := (card_le_card h2).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [card_singleton] at this
    omega
  have := (pos _ h').card_pos
  rw [card_newSums_neg] at this
  exact card_pos.1 this

/-! ### Comparable magnitudes -/

/-- A list of the set in order of decreasing absolute value, extended by zeros. -/
lemma exists_enum (A : Finset ℤ) : ∃ e : ℕ → ℤ, Set.InjOn e (range A.card) ∧
    (range A.card).image e = A ∧ (∀ i j, i ≤ j → |e j| ≤ |e i|) := by
  set le : ℤ → ℤ → Bool := fun a b => decide (|b| ≤ |a|) with hle
  set l := A.toList.mergeSort le with hl
  have hperm : l.Perm A.toList := List.mergeSort_perm _ _
  have hnd : l.Nodup := hperm.nodup_iff.2 A.nodup_toList
  have hlen : l.length = A.card := by rw [hperm.length_eq, length_toList]
  have hpw : l.Pairwise (fun a b => le a b = true) := by
    refine List.pairwise_mergeSort (fun a b c h1 h2 => ?_) (fun a b => ?_) _
    · simp only [hle, decide_eq_true_eq] at *
      omega
    · simp only [hle, Bool.or_eq_true, decide_eq_true_eq]
      omega
  set e : ℕ → ℤ := fun i => l.getD i 0 with he
  have hget : ∀ i (h : i < l.length), e i = l[i] := fun i h => by simp [he, h]
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i hi j hj h
    rw [coe_range, Set.mem_Iio, ← hlen] at hi hj
    rw [hget i hi, hget j hj] at h
    exact (List.Nodup.getElem_inj_iff hnd).1 h
  · ext x
    rw [mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [mem_range, ← hlen] at hi
      rw [hget i hi, ← mem_toList]
      exact hperm.subset (List.getElem_mem _)
    · intro hx
      rw [← mem_toList] at hx
      obtain ⟨i, hi, h⟩ := List.getElem_of_mem (hperm.symm.subset hx)
      exact ⟨i, mem_range.2 (hlen ▸ hi), by rw [hget i hi, h]⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · rfl
    by_cases hj : j < l.length
    · have := (List.pairwise_iff_getElem.1 hpw) i j (by omega) hj hij
      rw [hget i (by omega), hget j hj]
      simpa [hle] using this
    · have : e j = 0 := by
        simp [he, List.getElem?_eq_none (show l.length ≤ j by omega)]
      rw [this, abs_zero]
      exact abs_nonneg _

/-- A sum of an antitone sequence over `m` indices from `s` on is at most the sum over the
first `m` of them. -/
lemma sum_le_sum_range (f : ℕ → ℤ) (hf : ∀ i j, i ≤ j → f j ≤ f i) (s : ℕ) (I : Finset ℕ)
    (hI : ∀ i ∈ I, s ≤ i) : ∑ i ∈ I, f i ≤ ∑ i ∈ range I.card, f (s + i) := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert a I hlt ih =>
    have ha : a ∉ I := fun h => lt_irrefl _ (hlt a h)
    rw [sum_insert ha, card_insert_of_notMem ha, sum_range_succ,
      add_comm (∑ i ∈ range I.card, f (s + i))]
    refine add_le_add (hf _ _ ?_) (ih fun i hi => hI i (mem_insert_of_mem hi))
    have h1 : I ⊆ Ico s a := fun i hi =>
      mem_Ico.2 ⟨hI i (mem_insert_of_mem hi), hlt i hi⟩
    have := card_le_card h1
    rw [Nat.card_Ico] at this
    have := hI a (mem_insert_self _ _)
    omega

/-- The sum of `k + 1` consecutive magnitudes. -/
def window (e : ℕ → ℤ) (k j : ℕ) : ℤ := ∑ i ∈ range (k + 1), |e (j + i)|

lemma abs_sum_le_window {e : ℕ → ℤ} {n k s : ℕ} (hinj : Set.InjOn e (range n))
    (hmono : ∀ i j, i ≤ j → |e j| ≤ |e i|) (T : Finset ℤ)
    (hT : T ⊆ (Ico s n).image e) (hk : T.card ≤ k + 1) : |∑ x ∈ T, x| ≤ window e k s := by
  obtain ⟨I, hI, rfl⟩ := subset_image_iff.1 hT
  have hI' : ∀ i ∈ I, s ≤ i ∧ i < n := fun i hi => mem_Ico.1 (hI hi)
  have hinj' : Set.InjOn e I := hinj.mono fun i hi => by
    rw [coe_range, Set.mem_Iio]; exact (hI' i hi).2
  rw [card_image_of_injOn hinj'] at hk
  rw [sum_image hinj']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum_range (fun i => |e i|) hmono s I fun i hi => (hI' i hi).1).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ => abs_nonneg _

/-- Adding large terms of one sign to a `k`-sum must leave the set of `k`-sums. -/
lemma chain (k : ℕ) (A V : Finset ℤ) (σ T0 lam : ℤ) (hσ : σ = 1 ∨ σ = -1) (hVA : V ⊆ A)
    (hV : V.card = k + 1) (hVlam : ∀ v ∈ V, lam ≤ σ * v) (hP : ∀ p ∈ S k A, |p| ≤ T0) (M : ℕ)
    (p : ℤ) (hp : p ∈ S k A) (hM : T0 < σ * p + M * lam) :
    ∃ q ∈ newSums k A, ∃ c : ℤ → ℕ, (∀ v, c v ≤ M) ∧ q = p + ∑ v ∈ V, (c v : ℤ) * v := by
  have habs : ∀ p ∈ S k A, σ * p ≤ T0 := by
    intro p hp
    have := hP p hp
    rw [abs_le] at this
    rcases hσ with rfl | rfl <;> omega
  induction M generalizing p with
  | zero =>
    have := habs p hp
    simp at hM
    omega
  | succ M ih =>
    obtain ⟨T, hTA, hTc, hTs⟩ := mem_S.1 hp
    obtain ⟨v, hvV, hvT⟩ : ∃ v ∈ V, v ∉ T := by
      by_contra hcon
      push Not at hcon
      have := card_le_card (show V ⊆ T from hcon)
      omega
    have hq : p + v ∈ S (k + 1) A := mem_S.2 ⟨insert v T, insert_subset (hVA hvV) hTA,
      by rw [card_insert_of_notMem hvT, hTc], by rw [sum_insert hvT, hTs, add_comm]⟩
    have hsum : ∀ c : ℤ → ℕ, ∑ w ∈ V, ((c w + if w = v then 1 else 0 : ℕ) : ℤ) * w
        = (∑ w ∈ V, (c w : ℤ) * w) + v := by
      intro c
      have : ∀ w ∈ V, ((c w + if w = v then 1 else 0 : ℕ) : ℤ) * w
          = (c w : ℤ) * w + if w = v then w else 0 := by
        intro w _
        split_ifs <;> push_cast <;> ring
      rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq' V v (fun w => w), ite_eq_left hvV]
    by_cases h : p + v ∈ S k A
    · obtain ⟨q, hq', c, hc, e⟩ := ih (p + v) h (by
        have := hVlam v hvV
        push_cast at hM
        nlinarith)
      refine ⟨q, hq', fun w => c w + if w = v then 1 else 0, fun w => ?_, ?_⟩
      · have := hc w
        show c w + (if w = v then 1 else 0) ≤ M + 1
        split_ifs <;> omega
      · rw [hsum, e]; ring
    · refine ⟨p + v, mem_sdiff.2 ⟨hq, h⟩, fun w => 0 + if w = v then 1 else 0, fun w => ?_, ?_⟩
      · show 0 + (if w = v then 1 else 0) ≤ M + 1
        split_ifs <;> omega
      · rw [hsum (fun _ => 0)]; simp

lemma comparable_const (k : ℕ) (hk : 1 ≤ k) :
    (2 * (k + 1) * 9 ^ k + 2) ^ (k + 1) ≤ 2 ^ (12 * k ^ 2) := by
  have h6 : ∀ m, 1 ≤ m → 2 * m + 4 ≤ 6 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m _ ih => rw [pow_succ]; omega
  have h1 : 2 * (k + 1) * 9 ^ k + 2 ≤ 64 ^ k := by
    have h9 : 1 ≤ 9 ^ k := Nat.one_le_pow _ _ (by norm_num)
    calc 2 * (k + 1) * 9 ^ k + 2 ≤ (2 * k + 4) * 9 ^ k := by nlinarith
      _ ≤ 6 ^ k * 9 ^ k := Nat.mul_le_mul_right _ (h6 k hk)
      _ = 54 ^ k := (mul_pow 6 9 k).symm
      _ ≤ 64 ^ k := Nat.pow_le_pow_left (by norm_num) k
  calc (2 * (k + 1) * 9 ^ k + 2) ^ (k + 1) ≤ (64 ^ k) ^ (k + 1) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ (6 * (k * (k + 1))) := by
        rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_mul]
    _ ≤ 2 ^ (12 * k ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

lemma comparable_case (k : ℕ) (hk : 1 ≤ k) (A : Finset ℤ) (hA : 2 * k + 2 ≤ A.card)
    (e : ℕ → ℤ) (hinj : Set.InjOn e (range A.card)) (himg : (range A.card).image e = A)
    (hmono : ∀ i j, i ≤ j → |e j| ≤ |e i|)
    (hcomp : ∀ j < 2 * k, |e j| ≤ 2 * window e k (j + 1)) :
    (S k A).card ≤ 2 ^ (12 * k ^ 2) * (newSums k A).card := by
  set lam := |e (2 * k)| with hlam
  set T0 := window e k 0 with hT0
  have hstep : ∀ j < 2 * k, window e k j ≤ 3 * window e k (j + 1) := by
    intro j hj
    have h1 : window e k j ≤ |e j| + window e k (j + 1) := by
      unfold window
      rw [sum_range_succ', sum_range_succ (fun i => |e (j + 1 + i)|), add_zero, add_comm]
      refine add_le_add le_rfl (le_add_of_le_of_nonneg (le_of_eq ?_) (abs_nonneg _))
      exact sum_congr rfl fun i _ => by rw [add_comm i 1, add_assoc]
    have := hcomp j hj
    omega
  have hiter : ∀ m ≤ 2 * k, T0 ≤ 3 ^ m * window e k m := by
    intro m hm
    induction m with
    | zero => simp [hT0]
    | succ m ih =>
      refine (ih (by omega)).trans ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hstep m (by omega)) (by positivity)
  have hT0le : T0 ≤ 9 ^ k * ((k + 1) * lam) := by
    refine (hiter _ le_rfl).trans ?_
    rw [pow_mul, show (3 : ℤ) ^ 2 = 9 by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_card_nsmul _ _ lam fun i _ => hmono _ _ (by omega)).trans_eq ?_
    rw [card_range, nsmul_eq_mul]
    push_cast
    ring
  have hmemA : ∀ i < A.card, e i ∈ A := fun i hi =>
    himg ▸ mem_image_of_mem _ (mem_range.2 hi)
  have h0 : 0 < |e 0| := by
    have h1 : e 0 ≠ e 1 := fun h => by
      have := hinj (mem_coe.2 (mem_range.2 (show 0 < A.card by omega)))
        (mem_coe.2 (mem_range.2 (show 1 < A.card by omega))) h
      omega
    have h2 := hmono 0 1 (by omega)
    rw [abs_pos]
    intro h
    rw [h, abs_zero] at h2
    exact h1 (by rw [h, abs_nonpos_iff.1 h2])
  have hT0pos : 0 < T0 := by
    refine lt_of_lt_of_le h0 ?_
    rw [hT0]
    exact single_le_sum (f := fun i => |e (0 + i)|) (fun _ _ => abs_nonneg _)
      (mem_range.2 (Nat.succ_pos k))
  have hlampos : 0 < lam := by
    rcases (abs_nonneg (e (2 * k))).lt_or_eq with h | h
    · exact h
    · rw [hlam, ← h] at hT0le
      simp at hT0le
      omega
  -- a set of `k + 1` large terms of one sign
  set F := (range (2 * k + 1)).image e with hF
  have hFc : F.card = 2 * k + 1 := by
    rw [hF, card_image_of_injOn, card_range]
    refine hinj.mono fun i hi => ?_
    simp only [coe_range, Set.mem_Iio] at hi ⊢
    omega
  have hFbig : ∀ v ∈ F, lam ≤ |v| := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
    rw [mem_range] at hi
    exact hmono _ _ (by omega)
  have hFA : F ⊆ A := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
    rw [mem_range] at hi
    exact hmemA i (by omega)
  obtain ⟨σ, hσ, V, hVF, hVc, hVlam⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∃ V ⊆ F, V.card = k + 1 ∧
      ∀ v ∈ V, lam ≤ σ * v := by
    have hsplit := card_filter_add_card_filter_not (s := F) (fun v => 0 < v)
    have hor : k + 1 ≤ (F.filter (fun v => 0 < v)).card ∨
        k + 1 ≤ (F.filter (fun v => ¬0 < v)).card := by omega
    rcases hor with h | h
    · obtain ⟨V, hV, hc⟩ := exists_subset_card_eq h
      refine ⟨1, Or.inl rfl, V, hV.trans (filter_subset _ _), hc, fun v hv => ?_⟩
      have := mem_filter.1 (hV hv)
      have h1 := hFbig v this.1
      rw [abs_of_pos this.2] at h1
      omega
    · obtain ⟨V, hV, hc⟩ := exists_subset_card_eq h
      refine ⟨-1, Or.inr rfl, V, hV.trans (filter_subset _ _), hc, fun v hv => ?_⟩
      have := mem_filter.1 (hV hv)
      have h1 := hFbig v this.1
      rw [abs_of_nonpos (by omega)] at h1
      omega
  have hPbd : ∀ p ∈ S k A, |p| ≤ T0 := by
    intro p hp
    obtain ⟨T, hTA, hTc, rfl⟩ := mem_S.1 hp
    refine abs_sum_le_window hinj hmono T ?_ (by omega)
    rw [← range_eq_Ico, himg]
    exact hTA
  set M := 2 * (k + 1) * 9 ^ k + 1 with hM
  have hch : ∀ p ∈ S k A, ∃ q ∈ newSums k A, ∃ c : ℤ → ℕ, (∀ v, c v ≤ M) ∧
      q = p + ∑ v ∈ V, (c v : ℤ) * v := by
    intro p hp
    refine chain k A V σ T0 lam hσ (hVF.trans hFA) hVc hVlam hPbd M p hp ?_
    have h1 := hPbd p hp
    rw [abs_le] at h1
    have h2 : -T0 ≤ σ * p := by rcases hσ with rfl | rfl <;> omega
    have h3 : (M : ℤ) * lam = 2 * (9 ^ k * ((k + 1) * lam)) + lam := by
      rw [hM]; push_cast; ring
    omega
  choose! q hq c hc heq using hch
  have hinj' : (S k A).card ≤ (newSums k A ×ˢ V.pi (fun _ => range (M + 1))).card := by
    refine card_le_card_of_injOn (fun p => (q p, fun v _ => c p v)) (fun p hp => ?_)
      (fun p hp p' hp' h => ?_)
    · rw [mem_coe] at hp ⊢
      exact mem_product.2 ⟨hq p hp, mem_pi.2 fun v _ => mem_range.2 (Nat.lt_succ_of_le (hc p hp v))⟩
    · rw [mem_coe] at hp hp'
      rw [Prod.mk.injEq] at h
      have hcc : ∑ v ∈ V, (c p v : ℤ) * v = ∑ v ∈ V, (c p' v : ℤ) * v :=
        sum_congr rfl fun v hv => by
          rw [show c p v = c p' v from congrFun (congrFun h.2 v) hv]
      have h1 := heq p hp
      have h2 := heq p' hp'
      have h3 := h.1
      omega
  rw [card_product, card_pi, prod_const, card_range, hVc, mul_comm] at hinj'
  refine hinj'.trans (Nat.mul_le_mul_right _ ?_)
  exact comparable_const k hk

/-! ### A gap between magnitudes -/

/-- The gap case, after reflecting so that at least half of the large elements are
positive. -/
lemma gap_case (k : ℕ) (hk : 1 ≤ k)
    (IH : ∀ i, 1 ≤ i → i < k → ∀ A : Finset ℤ, 2 * i + 2 ≤ A.card →
      (S i A).card ≤ 2 ^ (12 * i ^ 2) * (newSums i A).card)
    (A H U : Finset ℤ) (hHU : H ∪ U = A) (hdisj : Disjoint H U) (τ : ℤ)
    (hU : ∀ T ⊆ U, T.card ≤ k + 1 → |∑ x ∈ T, x| ≤ τ) (hH : ∀ x ∈ H, 2 * τ < |x|)
    (hHk : H.card ≤ 2 * k) (hH1 : 1 ≤ H.card) (hHr : H.card ≤ 2 * (H.filter (fun x => 0 < x)).card)
    (hA : 2 * k + 2 ≤ A.card) :
    (S k A).card ≤ 2 ^ (12 * k ^ 2) * (newSums k A).card := by
  set Hp := H.filter (fun x => 0 < x) with hHp
  set Dn := (newSums k A).card with hDn
  set r := Hp.card with hr
  set h := H.card with hh
  have hDn1 : 1 ≤ Dn := (newSums_nonempty k A hA).card_pos
  have hτ : 0 ≤ τ := by simpa using hU ∅ (empty_subset _) (by simp)
  have hHA : H ⊆ A := hHU ▸ subset_union_left
  have hUA : U ⊆ A := hHU ▸ subset_union_right
  have hUcard : h + U.card = A.card := by
    rw [← hHU, card_union_of_disjoint hdisj]
  have hsplit : ∀ T ⊆ A, ∑ x ∈ T, x = (∑ x ∈ T ∩ H, x) + ∑ x ∈ T ∩ U, x ∧
      (T ∩ H).card + (T ∩ U).card = T.card := by
    intro T hT
    have e : T ∩ H ∪ T ∩ U = T := by rw [← inter_union_distrib_left, hHU, inter_eq_left.2 hT]
    have d : Disjoint (T ∩ H) (T ∩ U) := hdisj.mono inter_subset_right inter_subset_right
    constructor
    · rw [← sum_union d, e]
    · rw [← card_union_of_disjoint d, e]
  have hjoin : ∀ W ⊆ H, ∀ T ⊆ U, ∑ x ∈ W ∪ T, x = (∑ x ∈ W, x) + ∑ x ∈ T, x ∧
      (W ∪ T).card = W.card + T.card ∧ W ∪ T ⊆ A := by
    intro W hW T hT
    have d : Disjoint W T := hdisj.mono hW hT
    exact ⟨sum_union d, card_union_of_disjoint d, union_subset (hW.trans hHA) (hT.trans hUA)⟩
  have hrh : r ≤ h := card_filter_le _ _
  have hr1 : 1 ≤ r := by omega
  have hpos : ∀ x ∈ Hp, 2 * τ < x := by
    intro x hx
    rw [hHp, mem_filter] at hx
    have := hH x hx.1
    rwa [abs_of_pos hx.2] at this
  have hnonpos : ∀ x ∈ H, x ∉ Hp → 2 * τ < -x := by
    intro x hx hxp
    have h0 : ¬0 < x := fun h => hxp (mem_filter.2 ⟨hx, h⟩)
    have := hH x hx
    rwa [abs_of_nonpos (by omega)] at this
  -- the sum of all positive elements beats every other subset of `H`
  set x := ∑ y ∈ Hp, y with hx
  have gapW : ∀ W ⊆ H, W ≠ Hp → 2 * τ < x - ∑ y ∈ W, y := by
    intro W hW hne
    have e := sum_sdiff_sub_sum_sdiff (s₁ := Hp) (s₂ := W) (f := fun y : ℤ => y)
    have h1 : ∀ y ∈ Hp \ W, 2 * τ < y := fun y hy => hpos y (mem_sdiff.1 hy).1
    have h2 : ∀ y ∈ W \ Hp, 2 * τ < -y := fun y hy =>
      hnonpos y (hW (mem_sdiff.1 hy).1) (mem_sdiff.1 hy).2
    have n1 : 0 ≤ ∑ y ∈ Hp \ W, y := sum_nonneg fun y hy => by
      have := h1 y hy; omega
    have n2 : 0 ≤ ∑ y ∈ W \ Hp, -y := sum_nonneg fun y hy => by
      have := h2 y hy; omega
    rw [sum_neg_distrib] at n2
    have : (Hp \ W).Nonempty ∨ (W \ Hp).Nonempty := by
      by_contra hcon
      rw [not_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset,
        sdiff_eq_empty_iff_subset] at hcon
      exact hne (Subset.antisymm hcon.2 hcon.1)
    rcases this with ⟨y, hy⟩ | ⟨y, hy⟩
    · have : y ≤ ∑ z ∈ Hp \ W, z :=
        single_le_sum (f := fun z : ℤ => z) (fun z hz => by have := h1 z hz; omega) hy
      have := h1 y hy
      omega
    · have : -y ≤ ∑ z ∈ W \ Hp, -z :=
        single_le_sum (f := fun z : ℤ => -z) (fun z hz => by have := h2 z hz; omega) hy
      rw [sum_neg_distrib] at this
      have := h2 y hy
      omega
  set t := k - r with ht
  set f : ℕ → ℕ := fun i => (S i U).card with hf
  set B : ℕ → ℕ := fun s => max Dn ((range (s + 1)).sup f) with hB
  have hfB : ∀ i s, i ≤ s → f i ≤ B s := fun i s hi =>
    le_trans (le_sup (f := f) (mem_range.2 (Nat.lt_succ_of_le hi))) (le_max_right _ _)
  have hDB : ∀ s, Dn ≤ B s := fun s => le_max_left _ _
  -- bounding `B t`
  have hBt : B t ≤ 2 ^ (12 * t ^ 2 + t) * Dn := by
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · have : B 0 = Dn := by
        simp only [hB, hf, zero_add, range_one, sup_singleton, S_zero, card_singleton]
        omega
      simp [ht0, this]
    have htk : t < k := by omega
    have htr : r + t = k := by omega
    have hsub : (newSums t U).card ≤ Dn := by
      refine card_le_card_of_injOn (fun w => x + w) (fun w hw => ?_)
        (add_right_injective x).injOn
      rw [mem_coe, newSums, mem_sdiff] at hw ⊢
      obtain ⟨T, hT, hTc, rfl⟩ := mem_S.1 hw.1
      have j := hjoin Hp (filter_subset _ _) T hT
      refine ⟨mem_S.2 ⟨Hp ∪ T, j.2.2, by omega, j.1⟩, fun hP => hw.2 ?_⟩
      obtain ⟨T', hT', hT'c, hT's⟩ := mem_S.1 hP
      dsimp only at hT's
      have s' := hsplit T' hT'
      have hW : T' ∩ H = Hp := by
        by_contra hne
        have g := gapW _ inter_subset_right hne
        have u1 := hU (T' ∩ U) inter_subset_right (by omega)
        have u2 := hU T hT (by omega)
        rw [abs_le] at u1 u2
        omega
      rw [hW] at s'
      exact mem_S.2 ⟨T' ∩ U, inter_subset_right, by omega, by omega⟩
    have hUt : 2 * t + 2 ≤ U.card := by omega
    have hft : f t ≤ 2 ^ (12 * t ^ 2) * Dn :=
      (IH t htpos htk U hUt).trans (Nat.mul_le_mul_left _ hsub)
    have hdouble : ∀ i < t, f i ≤ 2 * f (i + 1) := by
      intro i hi
      have hrep : ∀ p ∈ S i U, ∃ T ⊆ U, T.card = i ∧ ∑ x ∈ T, x = p := fun p hp => mem_S.1 hp
      choose! T hTU hTc hTs using hrep
      have h1 : ((S i U).sigma (fun p => U \ T p)).card = f i * (U.card - i) := by
        rw [card_sigma, sum_congr rfl (g := fun _ => U.card - i) (fun p hp => by
          rw [card_sdiff_of_subset (hTU p hp), hTc p hp]), sum_const, smul_eq_mul]
      have h2 : ((S i U).sigma (fun p => U \ T p)).card ≤ (S (i + 1) U ×ˢ U).card := by
        refine card_le_card_of_injOn (fun q => (q.1 + q.2, q.2)) (fun q hq => ?_)
          (fun q _ q' _ e => ?_)
        · rw [mem_coe, mem_sigma, mem_sdiff] at hq
          refine mem_coe.2 (mem_product.2 ⟨mem_S.2 ⟨insert q.2 (T q.1),
            insert_subset hq.2.1 (hTU _ hq.1), by rw [card_insert_of_notMem hq.2.2, hTc _ hq.1],
            by rw [sum_insert hq.2.2, hTs _ hq.1, add_comm]⟩, hq.2.1⟩)
        · rw [Prod.mk.injEq] at e
          obtain ⟨a, b⟩ := q
          obtain ⟨a', b'⟩ := q'
          obtain ⟨e1, rfl⟩ := e
          obtain rfl : a = a' := by simpa using e1
          rfl
      rw [h1, card_product] at h2
      have h3 : f i * U.card ≤ f i * (2 * (U.card - i)) := Nat.mul_le_mul_left _ (by omega)
      have h4 : f i * U.card ≤ (2 * f (i + 1)) * U.card := by
        calc f i * U.card ≤ f i * (2 * (U.card - i)) := h3
          _ = 2 * (f i * (U.card - i)) := by ring
          _ ≤ 2 * (f (i + 1) * U.card) := Nat.mul_le_mul_left _ h2
          _ = (2 * f (i + 1)) * U.card := by ring
      exact Nat.le_of_mul_le_mul_right h4 (by omega)
    have hdown : ∀ d ≤ t, f (t - d) ≤ 2 ^ d * f t := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := hdouble (t - (d + 1)) (by omega)
        rw [show t - (d + 1) + 1 = t - d by omega] at h1
        refine h1.trans ?_
        rw [pow_succ', mul_assoc]
        exact Nat.mul_le_mul_left _ (ih (by omega))
    have hbound : 2 ^ t * (2 ^ (12 * t ^ 2) * Dn) = 2 ^ (12 * t ^ 2 + t) * Dn := by
      rw [pow_add]; ring
    refine max_le (Nat.le_mul_of_pos_left _ (by positivity)) (Finset.sup_le fun i hi => ?_)
    rw [mem_range] at hi
    have h1 := hdown (t - i) (by omega)
    rw [show t - (t - i) = i by omega] at h1
    refine h1.trans (hbound ▸ Nat.mul_le_mul ?_ hft)
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  -- from `B (s - 1)` to `B s`
  have hstep : ∀ s, t ≤ s → s < k → B (s + 1) ≤ 2 ^ (h + 1) * B s := by
    intro s hts hsk
    have hm : k - s ≤ r := by omega
    obtain ⟨Z, hZ, hZc, hZup⟩ := exists_top Hp (k - s) hm
    set z := ∑ y ∈ Z, y with hz
    have hZH : Z ⊆ H := hZ.trans (filter_subset _ _)
    -- `z` beats every subset of `H` with fewer elements
    have gapZ : ∀ W ⊆ H, W.card < Z.card → 2 * τ < z - ∑ y ∈ W, y := by
      intro W hW hWc
      set V := W.filter (fun y => 0 < y) with hV
      have hVHp : V ⊆ Hp := fun y hy => by
        rw [hV, mem_filter] at hy
        exact mem_filter.2 ⟨hW hy.1, hy.2⟩
      have hWV : ∑ y ∈ W, y ≤ ∑ y ∈ V, y := by
        rw [← sum_filter_add_sum_filter_not W (fun y => 0 < y), ← hV]
        have : ∑ y ∈ W.filter (fun y => ¬0 < y), y ≤ 0 := sum_nonpos fun y hy => by
          have := (mem_filter.1 hy).2; omega
        omega
      have hVc : V.card < Z.card := lt_of_le_of_lt (card_filter_le _ _) hWc
      have hZne : Z.Nonempty := card_pos.1 (by omega)
      set m := Z.min' hZne with hm'
      have hmZ : m ∈ Z := min'_mem _ _
      have hm2 : 2 * τ < m := hpos m (hZ hmZ)
      have h1 : ∑ y ∈ V \ Z, y ≤ (V \ Z).card • m := sum_le_card_nsmul _ _ _ fun y hy => by
        rw [mem_sdiff] at hy
        exact hZup m hmZ y (hVHp hy.1) hy.2
      have h2 : (Z \ V).card • m ≤ ∑ y ∈ Z \ V, y := card_nsmul_le_sum _ _ _ fun y hy =>
        min'_le _ _ (mem_sdiff.1 hy).1
      have h3 : (V \ Z).card < (Z \ V).card := by
        have a := card_sdiff_add_card_inter V Z
        have b := card_sdiff_add_card_inter Z V
        rw [inter_comm] at b
        omega
      rw [nsmul_eq_mul] at h1 h2
      have h4 : (((V \ Z).card : ℤ) + 1) * m ≤ ((Z \ V).card : ℤ) * m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h3) (by omega)
      rw [add_mul, one_mul] at h4
      have e := sum_sdiff_sub_sum_sdiff (s₁ := Z) (s₂ := V) (f := fun y : ℤ => y)
      omega
    have hfs : f (s + 1) ≤ Dn + 2 ^ h * B s := by
      have hsplit' := card_filter_add_card_filter_not (s := S (s + 1) U)
        (fun w => z + w ∈ S k A)
      have h1 : ((S (s + 1) U).filter (fun w => z + w ∉ S k A)).card ≤ Dn := by
        refine card_le_card_of_injOn (fun w => z + w) (fun w hw => ?_) (add_right_injective z).injOn
        rw [mem_coe, mem_filter] at hw
        obtain ⟨T, hT, hTc, hTs⟩ := mem_S.1 hw.1
        have j := hjoin Z hZH T hT
        rw [mem_coe, newSums, mem_sdiff]
        exact ⟨mem_S.2 ⟨Z ∪ T, j.2.2, by omega, by rw [j.1, hTs]⟩, hw.2⟩
      have h2 : ((S (s + 1) U).filter (fun w => z + w ∈ S k A)).card ≤ 2 ^ h * B s := by
        set F : Finset ℤ → Finset ℤ := fun W =>
          if W.card ≤ k ∧ k - W.card ≤ s then
            (S (k - W.card) U).image (fun w => (∑ y ∈ W, y) + w - z) else ∅ with hF
        have hsub : (S (s + 1) U).filter (fun w => z + w ∈ S k A) ⊆ H.powerset.biUnion F := by
          intro w hw
          rw [mem_filter] at hw
          obtain ⟨T, hT, hTc, hTs⟩ := mem_S.1 hw.1
          obtain ⟨T', hT', hT'c, hT's⟩ := mem_S.1 hw.2
          have s' := hsplit T' hT'
          have hfew : (T' ∩ U).card ≤ s := by
            by_contra hcon
            have g := gapZ (T' ∩ H) inter_subset_right (by omega)
            have u1 := hU (T' ∩ U) inter_subset_right (by omega)
            have u2 := hU T hT (by omega)
            rw [abs_le] at u1 u2
            omega
          refine mem_biUnion.2 ⟨T' ∩ H, mem_powerset.2 inter_subset_right, ?_⟩
          have hc : (T' ∩ H).card ≤ k ∧ k - (T' ∩ H).card ≤ s := by omega
          simp only [hF, ite_eq_left hc, mem_image]
          exact ⟨∑ y ∈ T' ∩ U, y, mem_S.2 ⟨_, inter_subset_right, by omega, rfl⟩, by omega⟩
        refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
        refine (sum_le_card_nsmul _ _ (B s) fun W _ => ?_).trans_eq (by
          rw [card_powerset, smul_eq_mul])
        simp only [hF]
        split_ifs with hc
        · exact card_image_le.trans (hfB _ _ hc.2)
        · simp
      simp only [hf]
      omega
    have h2h : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have hbig : Dn + 2 ^ h * B s ≤ 2 ^ (h + 1) * B s := by
      have h1 : Dn ≤ 2 ^ h * B s := (hDB s).trans (Nat.le_mul_of_pos_left _ (by omega))
      rw [pow_succ]
      nlinarith
    have hBs : B s ≤ 2 ^ (h + 1) * B s := Nat.le_mul_of_pos_left _ (by positivity)
    refine max_le ((hDB s).trans hBs) (Finset.sup_le fun i hi => ?_)
    rw [mem_range] at hi
    rcases Nat.lt_or_ge i (s + 1) with h' | h'
    · exact (hfB i s (by omega)).trans hBs
    · obtain rfl : i = s + 1 := by omega
      exact hfs.trans hbig
  have hBk : ∀ d, t + d ≤ k → B (t + d) ≤ 2 ^ ((h + 1) * d) * B t := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      refine (hstep (t + d) (by omega) (by omega)).trans ?_
      refine (Nat.mul_le_mul_left _ (ih (by omega))).trans_eq ?_
      rw [Nat.mul_succ, pow_add]
      ring
  have hP : (S k A).card ≤ 2 ^ h * B k := by
    set F : Finset ℤ → Finset ℤ := fun W =>
      if W.card ≤ k then (S (k - W.card) U).image (fun w => (∑ y ∈ W, y) + w) else ∅ with hF
    have hsub : S k A ⊆ H.powerset.biUnion F := by
      intro p hp
      obtain ⟨T, hT, hTc, rfl⟩ := mem_S.1 hp
      have s' := hsplit T hT
      refine mem_biUnion.2 ⟨T ∩ H, mem_powerset.2 inter_subset_right, ?_⟩
      have hc : (T ∩ H).card ≤ k := by omega
      simp only [hF, ite_eq_left hc, mem_image]
      exact ⟨∑ y ∈ T ∩ U, y, mem_S.2 ⟨_, inter_subset_right, by omega, rfl⟩, by omega⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ (B k) fun W _ => ?_).trans_eq (by
      rw [card_powerset, smul_eq_mul])
    simp only [hF]
    split_ifs with hc
    · exact card_image_le.trans (hfB _ _ (Nat.sub_le _ _))
    · simp
  have hexp : h + ((h + 1) * (k - t) + (12 * t ^ 2 + t)) ≤ 12 * k ^ 2 := by
    obtain ⟨d, hd⟩ : ∃ d, k = t + d := ⟨k - t, by omega⟩
    have hd1 : 1 ≤ d := by omega
    have h1 : (h + 1) * (k - t) ≤ (2 * k + 1) * d := by
      rw [show k - t = d by omega]
      exact Nat.mul_le_mul_right _ (by omega)
    have h2 : t ≤ t * d := Nat.le_mul_of_pos_right _ hd1
    have h3 : d ≤ d * d := Nat.le_mul_of_pos_right _ hd1
    have h4 : 12 * k ^ 2 = 12 * (t + d) ^ 2 := by rw [← hd]
    have h5 : k - t = d := by omega
    rw [h4, h5]
    rw [h5] at h1
    nlinarith
  have htk : t ≤ k := Nat.sub_le _ _
  have hBk' := hBk (k - t) (by omega)
  rw [show t + (k - t) = k by omega] at hBk'
  calc (S k A).card ≤ 2 ^ h * B k := hP
    _ ≤ 2 ^ h * (2 ^ ((h + 1) * (k - t)) * (2 ^ (12 * t ^ 2 + t) * Dn)) :=
        Nat.mul_le_mul_left _ (hBk'.trans (Nat.mul_le_mul_left _ hBt))
    _ = 2 ^ (h + ((h + 1) * (k - t) + (12 * t ^ 2 + t))) * Dn := by
        simp only [pow_add]; ring
    _ ≤ 2 ^ (12 * k ^ 2) * Dn :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hexp)

/-- **The bound before translation.** `|S_k| ≤ 2^(12 k²) |S_{k+1} \ S_k|`. -/
theorem card_S_le (k : ℕ) (hk : 1 ≤ k) (A : Finset ℤ) (hA : 2 * k + 2 ≤ A.card) :
    (S k A).card ≤ 2 ^ (12 * k ^ 2) * (newSums k A).card := by
  induction k using Nat.strong_induction_on generalizing A with
  | _ k IH =>
    obtain ⟨e, hinj, himg, hmono⟩ := exists_enum A
    by_cases hcomp : ∀ j < 2 * k, |e j| ≤ 2 * window e k (j + 1)
    · exact comparable_case k hk A hA e hinj himg hmono hcomp
    push Not at hcomp
    obtain ⟨j, hj, hgap⟩ := hcomp
    set H := (range (j + 1)).image e with hH
    set U := (Ico (j + 1) A.card).image e with hUdef
    have hHU : H ∪ U = A := by
      rw [hH, hUdef, ← image_union]
      conv_rhs => rw [← himg]
      congr 1
      rw [range_eq_Ico, Ico_union_Ico_eq_Ico (by omega) (by omega), ← range_eq_Ico]
    have hinjH : Set.InjOn e (range (j + 1)) :=
      hinj.mono (by rw [coe_subset]; exact range_mono (by omega))
    have hdisj : Disjoint H U := by
      rw [disjoint_left]
      intro v hv hv'
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
      obtain ⟨b, hb, h⟩ := mem_image.1 hv'
      rw [mem_range] at ha
      rw [mem_Ico] at hb
      have := hinj (mem_coe.2 (mem_range.2 (show b < A.card by omega)))
        (mem_coe.2 (mem_range.2 (show a < A.card by omega))) h
      omega
    have hHc : H.card = j + 1 := by rw [hH, card_image_of_injOn hinjH, card_range]
    set τ := window e k (j + 1) with hτ
    have hUs : ∀ T ⊆ U, T.card ≤ k + 1 → |∑ x ∈ T, x| ≤ τ := fun T hT hc =>
      abs_sum_le_window hinj hmono T hT hc
    have hHs : ∀ x ∈ H, 2 * τ < |x| := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      rw [mem_range] at ha
      exact lt_of_lt_of_le hgap (hmono a j (by omega))
    have hτ0 : 0 ≤ τ := sum_nonneg fun _ _ => abs_nonneg _
    have IH' : ∀ i, 1 ≤ i → i < k → ∀ A : Finset ℤ, 2 * i + 2 ≤ A.card →
        (S i A).card ≤ 2 ^ (12 * i ^ 2) * (newSums i A).card :=
      fun i hi hik A hA => IH i hik hi A hA
    by_cases hsign : H.card ≤ 2 * (H.filter (fun x => 0 < x)).card
    · exact gap_case k hk IH' A H U hHU hdisj τ hUs hHs (by omega) (by omega) hsign hA
    -- reflect
    have hneg : ∀ m, (S m (A.image (- ·))).card = (S m A).card := fun m => W_neg m A
    have h := gap_case k hk IH' (A.image (- ·)) (H.image (- ·)) (U.image (- ·))
      (by rw [← image_union, hHU]) ((disjoint_image neg_injective).2 hdisj) τ
      (fun T hT hc => by
        obtain ⟨T', hT', rfl⟩ := subset_image_iff.1 hT
        rw [card_image_of_injective _ neg_injective] at hc
        rw [sum_image neg_injective.injOn, sum_neg_distrib, abs_neg]
        exact hUs T' hT' hc)
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        rw [abs_neg]
        exact hHs y hy)
      (by rw [card_image_of_injective _ neg_injective]; omega)
      (by rw [card_image_of_injective _ neg_injective]; omega)
      (by
        have h1 : (H.image (- ·)).filter (fun x => 0 < x)
            = (H.filter (fun x => ¬0 < x)).image (- ·) := by
          rw [filter_image]
          congr 1
          refine filter_congr fun x hx => ?_
          have h2 := hHs x hx
          have h3 : x ≠ 0 := by
            rintro rfl
            rw [abs_zero] at h2
            omega
          omega
        rw [h1, card_image_of_injective _ neg_injective,
          card_image_of_injective _ neg_injective]
        have := card_filter_add_card_filter_not (s := H) (fun x => 0 < x)
        omega)
      (by rwa [card_image_of_injective _ neg_injective])
    rwa [hneg, card_newSums_neg] at h

/-! ### Choosing the translation -/

/-- **The uniform growth estimate.** -/
theorem uniform_growth (k : ℕ) (hk : 1 ≤ k) (A : Finset ℤ) (hA : 2 * k + 2 ≤ A.card) :
    (1 + 1 / (2 : ℝ) ^ (12 * k ^ 2) - k / A.card) * W k A ≤ W (k + 1) A := by
  have hrep : ∀ p ∈ S k A, ∃ T ⊆ A, T.card = k ∧ ∑ x ∈ T, x = p := fun p hp => mem_S.1 hp
  choose! T hTA hTc hTs using hrep
  set h : ℤ → ℕ := fun v => ((S k A).filter (fun p => v ∈ T p)).card with hh
  have hsum : ∑ v ∈ A, h v = k * W k A := by
    have e : ∀ v ∈ A, h v = ∑ p ∈ S k A, if v ∈ T p then 1 else 0 := fun v _ => by
      rw [hh]; exact card_filter _ _
    rw [sum_congr rfl e, sum_comm, W, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p hp => ?_
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (hTA p hp), hTc p hp]
  obtain ⟨b, hbA, hbmin⟩ := exists_min_image A h (card_pos.1 (by omega))
  have hb : A.card * h b ≤ k * W k A := by
    rw [← hsum, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hbmin
  set P' := (S k A).image (b + ·) with hP'
  have hP'c : P'.card = W k A := card_image_of_injective _ (add_right_injective b)
  have h1 : W k A ≤ (S (k + 1) A ∩ P').card + h b := by
    have h2 : ((S k A).filter (fun p => b ∉ T p)).card ≤ (S (k + 1) A ∩ P').card := by
      refine card_le_card_of_injOn (fun p => b + p) (fun p hp => ?_) (add_right_injective b).injOn
      rw [mem_coe, mem_filter] at hp
      refine mem_coe.2 (mem_inter.2 ⟨mem_S.2 ⟨insert b (T p), insert_subset hbA (hTA p hp.1),
        by rw [card_insert_of_notMem hp.2, hTc p hp.1], ?_⟩, mem_image_of_mem _ hp.1⟩)
      rw [sum_insert hp.2, hTs p hp.1]
    have h3 := card_filter_add_card_filter_not (s := S k A) (fun p => b ∈ T p)
    simp only [hh]
    unfold W
    omega
  -- apply the previous bound to `A - b`
  have h4 : W k A ≤ 2 ^ (12 * k ^ 2) * (S (k + 1) A \ P').card := by
    set c : ℤ := -b with hc
    have h5 := card_S_le k hk (A.image (c + ·))
      (by rwa [card_image_of_injective _ (add_right_injective c)])
    have e : newSums k (A.image (c + ·)) = (S (k + 1) A \ P').image (((k + 1 : ℕ) : ℤ) * c + ·) := by
      rw [newSums, S_translate, S_translate, image_sdiff _ _ (add_right_injective _), hP',
        image_image]
      congr 1
      apply image_congr
      intro p _
      simp only [Function.comp, hc]
      push_cast
      ring
    rw [e, card_image_of_injective _ (add_right_injective _)] at h5
    have h6 : (S k (A.image (c + ·))).card = W k A := W_translate k A c
    rwa [h6] at h5
  have h7 := card_sdiff_add_card_inter (S (k + 1) A) P'
  have hn : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  have h2pow : (0 : ℝ) < 2 ^ (12 * k ^ 2) := by positivity
  have r1 : (W k A : ℝ) ≤ (S (k + 1) A ∩ P').card + h b := by exact_mod_cast h1
  have r4 : (W k A : ℝ) / 2 ^ (12 * k ^ 2) ≤ (S (k + 1) A \ P').card := by
    rw [div_le_iff₀ h2pow, mul_comm]
    exact_mod_cast h4
  have rb : (h b : ℝ) ≤ k * W k A / A.card := by
    rw [le_div_iff₀ hn, mul_comm]
    exact_mod_cast hb
  have r7 : ((S (k + 1) A \ P').card : ℝ) + (S (k + 1) A ∩ P').card = W (k + 1) A := by
    exact_mod_cast h7
  have e : (1 + 1 / (2 : ℝ) ^ (12 * k ^ 2) - k / A.card) * W k A
      = W k A + W k A / 2 ^ (12 * k ^ 2) - k * W k A / A.card := by ring
  rw [e]
  linarith

/-- In particular the number of sums grows strictly once `n > k 2^(12 k²)`. -/
theorem strict_growth (k : ℕ) (hk : 1 ≤ k) (A : Finset ℤ) (hA : k * 2 ^ (12 * k ^ 2) < A.card) :
    W k A < W (k + 1) A := by
  have h4096 : 4096 ≤ 2 ^ (12 * k ^ 2) := by
    calc 4096 = 2 ^ 12 := by norm_num
      _ ≤ 2 ^ (12 * k ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hA2 : 2 * k + 2 ≤ A.card := by
    have : k * 4096 ≤ k * 2 ^ (12 * k ^ 2) := Nat.mul_le_mul_left _ h4096
    omega
  have h := uniform_growth k hk A hA2
  have hW : 0 < W k A := by
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (show k ≤ A.card by omega)
    exact card_pos.2 ⟨_, mem_S.2 ⟨T, hT, hc, rfl⟩⟩
  have hn : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  have h1 : (k : ℝ) / A.card < 1 / 2 ^ (12 * k ^ 2) := by
    rw [div_lt_div_iff₀ hn (by positivity), one_mul]
    exact_mod_cast hA
  have h2 : (W k A : ℝ) < W (k + 1) A := by
    refine lt_of_lt_of_le ?_ h
    have : (1 : ℝ) < 1 + 1 / (2 : ℝ) ^ (12 * k ^ 2) - k / A.card := by linarith
    exact lt_mul_of_one_lt_left (by exact_mod_cast hW) this
  exact_mod_cast h2

end PetrovPairTripleSums
