import Conjectures.JohnsonNearlySidonBlocks.Params
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Counting for the construction

* the coarse sumset `rB - sB` has at least `q^{(h)} m^h / (r! s!)` elements (signed tag sums
  and the progression steps separate representations with distinct colours);
* the cardinality of `A` and its dependence on the padding.
-/

namespace JohnsonNearlySidonBlocks

open Finset

lemma sum_mem_iterSum {ι : Type*} [DecidableEq ι] (B : Finset ℤ) (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, f i ∈ B) : ∑ i ∈ s, f i ∈ iterSum B s.card := by
  induction s using Finset.induction_on with
  | empty => simp [iterSum]
  | insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    simp only [iterSum, mem_image₂]
    exact ⟨_, ih fun i hi => hf i (mem_insert_of_mem hi), f a, hf a (mem_insert_self a s),
      add_comm _ _⟩

/-- Fin-indexed version of uniqueness of base-`K` expansions. -/
lemma eq_zero_of_base_sum_fin (K : ℤ) (hK : 0 < K) {n : ℕ} (w : Fin n → ℤ)
    (hw : ∀ j, |w j| < K) (hs : ∑ j : Fin n, K ^ (j : ℕ) * w j = 0) : ∀ j, w j = 0 := by
  set w' : ℕ → ℤ := fun j => if hj : j < n then w ⟨j, hj⟩ else 0 with hw'
  have h1 : ∑ j ∈ range n, K ^ j * w' j = 0 := by
    rw [← hs, ← Fin.sum_univ_eq_sum_range (fun j => K ^ j * w' j) n]
    refine sum_congr rfl fun j _ => ?_
    simp [hw', j.2]
  have := eq_zero_of_base_sum K hK n w' (fun j hj => by simp [hw', hj, hw]) h1
  intro j
  have := this j j.2
  simpa [hw', j.2] using this

variable (h q m : ℕ)

/-- The signed coarse sum attached to disjoint colour sets `P`, `N` and indices `x`. -/
def sig (P N : Finset (Fin q)) (x : Fin q → ℤ) : ℤ :=
  ∑ i ∈ P, ypt (Wc h q m) (Pc h q m) i (x i) - ∑ i ∈ N, ypt (Wc h q m) (Pc h q m) i (x i)

/-- The index family: `r` positive colours, `s` disjoint negative colours, and indices in
`[0, m)` on the used colours (zero elsewhere). -/
def Omega (r s : ℕ) : Finset (Σ _ : Finset (Fin q), Σ _ : Finset (Fin q), (Fin q → ℤ)) :=
  (powersetCard r (univ : Finset (Fin q))).sigma fun P =>
    (powersetCard s (univ \ P)).sigma fun N =>
      Fintype.piFinset fun i => if i ∈ P ∪ N then Ico (0 : ℤ) m else {0}

lemma card_Omega (r s : ℕ) :
    (Omega q m r s).card = q.choose r * (q - r).choose s * m ^ (r + s) := by
  unfold Omega
  rw [card_sigma]
  have hinner : ∀ P ∈ powersetCard r (univ : Finset (Fin q)),
      ((powersetCard s (univ \ P)).sigma fun N =>
        Fintype.piFinset fun i => if i ∈ P ∪ N then Ico (0 : ℤ) m else {0}).card =
      (q - r).choose s * m ^ (r + s) := by
    intro P hP
    rw [mem_powersetCard] at hP
    rw [card_sigma]
    have hpi : ∀ N ∈ powersetCard s (univ \ P),
        (Fintype.piFinset fun i => if i ∈ P ∪ N then Ico (0 : ℤ) m else {0}).card = m ^ (r + s) := by
      intro N hN
      rw [mem_powersetCard] at hN
      rw [Fintype.card_piFinset]
      have : ∀ i, (if i ∈ P ∪ N then Ico (0 : ℤ) m else {0}).card = if i ∈ P ∪ N then m else 1 := by
        intro i; split_ifs <;> simp
      simp_rw [this]
      rw [prod_ite, prod_const_one, mul_one, prod_const]
      congr 1
      have hdisj : Disjoint P N := by
        rw [disjoint_left]; intro a ha haN
        have := hN.1 haN; simp [ha] at this
      rw [filter_mem_eq_inter, univ_inter, card_union_of_disjoint hdisj, hP.2, hN.2]
    rw [sum_congr rfl hpi, sum_const, card_powersetCard, card_sdiff_of_subset (subset_univ _), hP.2]
    simp
  rw [sum_congr rfl hinner, sum_const, card_powersetCard]
  simp [mul_assoc]

lemma mem_Omega {r s : ℕ} {P N : Finset (Fin q)} {x : Fin q → ℤ} :
    (⟨P, ⟨N, x⟩⟩ : Σ _ : Finset (Fin q), Σ _ : Finset (Fin q), (Fin q → ℤ)) ∈ Omega q m r s ↔
      P.card = r ∧ N ⊆ univ \ P ∧ N.card = s ∧
        ∀ i, (i ∈ P ∪ N → 0 ≤ x i ∧ x i < m) ∧ (i ∉ P ∪ N → x i = 0) := by
  simp only [Omega, mem_sigma, mem_powersetCard, subset_univ, true_and, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hP, ⟨hN, hNc⟩, hx⟩
    refine ⟨hP, hN, hNc, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · have := hx i; simp only [hi, ↓reduceIte] at this; simpa using this
    · have := hx i; simp only [hi, ↓reduceIte] at this; simpa using this
  · rintro ⟨hP, hN, hNc, hx⟩
    refine ⟨hP, ⟨hN, hNc⟩, fun i => ?_⟩
    by_cases hi : i ∈ P ∪ N
    · simp only [hi, ↓reduceIte]; simpa using (hx i).1 hi
    · simp only [hi, ↓reduceIte]; simpa using (hx i).2 hi

lemma ypt_mem_Bset {i : Fin q} {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < m) :
    ypt (Wc h q m) (Pc h q m) i x ∈ Bset h q m := by
  simp only [Bset, coarseSet, mem_image, idx, mem_product, mem_range, mem_Ico]
  exact ⟨((i : ℕ), x), ⟨i.2, hx0, hx1⟩, rfl⟩

lemma sig_mem {r s : ℕ} {ω : Σ _ : Finset (Fin q), Σ _ : Finset (Fin q), (Fin q → ℤ)}
    (hω : ω ∈ Omega q m r s) : sig h q m ω.1 ω.2.1 ω.2.2 ∈ signedSumset (Bset h q m) r s := by
  obtain ⟨P, N, x⟩ := ω
  rw [mem_Omega] at hω
  obtain ⟨hP, -, hN, hx⟩ := hω
  simp only [signedSumset, mem_image₂, sig]
  refine ⟨_, ?_, _, ?_, rfl⟩
  · rw [← hP]
    exact sum_mem_iterSum _ _ _ fun i hi =>
      ypt_mem_Bset h q m ((hx i).1 (mem_union_left _ hi)).1 ((hx i).1 (mem_union_left _ hi)).2
  · rw [← hN]
    exact sum_mem_iterSum _ _ _ fun i hi =>
      ypt_mem_Bset h q m ((hx i).1 (mem_union_right _ hi)).1 ((hx i).1 (mem_union_right _ hi)).2

lemma tag_sum_eq (P : Finset (Fin q)) :
    ∑ i ∈ P, (3 : ℤ) ^ (i : ℕ) = ∑ i : Fin q, 3 ^ (i : ℕ) * (if i ∈ P then 1 else 0) := by
  rw [sum_congr rfl (fun (i : Fin q) _ => (by split_ifs <;> simp :
    (3 : ℤ) ^ (i : ℕ) * (if i ∈ P then 1 else 0) = if i ∈ P then 3 ^ (i : ℕ) else 0)),
    sum_ite_mem, univ_inter]

lemma eq_of_delta {α : Type*} [DecidableEq α] (P N P' N' : Finset α) (hd : Disjoint P N)
    (hd' : Disjoint P' N')
    (hδ : ∀ i, ((if i ∈ P then (1 : ℤ) else 0) - (if i ∈ N then 1 else 0)) =
      (if i ∈ P' then 1 else 0) - (if i ∈ N' then 1 else 0)) : P = P' ∧ N = N' := by
  have key : ∀ i, (i ∈ P ↔ i ∈ P') ∧ (i ∈ N ↔ i ∈ N') := by
    intro i
    have := hδ i
    have d1 : i ∈ P → i ∉ N := fun h1 h2 => disjoint_left.1 hd h1 h2
    have d2 : i ∈ P' → i ∉ N' := fun h1 h2 => disjoint_left.1 hd' h1 h2
    by_cases h1 : i ∈ P <;> by_cases h2 : i ∈ P' <;> by_cases h3 : i ∈ N <;>
      by_cases h4 : i ∈ N' <;> simp only [h1, h2, h3, h4, ↓reduceIte] at this ⊢ <;>
      first | trivial | omega | exact absurd h3 (d1 h1) | exact absurd h4 (d2 h2)
  exact ⟨Finset.ext fun i => (key i).1, Finset.ext fun i => (key i).2⟩

lemma sig_inj {r s : ℕ} (hrs : r + s = h) (hh : 1 ≤ h) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    Set.InjOn (fun ω : Σ _ : Finset (Fin q), Σ _ : Finset (Fin q), (Fin q → ℤ) =>
      sig h q m ω.1 ω.2.1 ω.2.2) (Omega q m r s) := by
  rintro ⟨P, N, x⟩ hω ⟨P', N', x'⟩ hω' hsig
  rw [mem_coe, mem_Omega] at hω hω'
  obtain ⟨hP, hNP, hN, hx⟩ := hω
  obtain ⟨hP', hNP', hN', hx'⟩ := hω'
  simp only at hsig
  set W := Wc h q m
  set Pm := Pmax h q m
  have hdisj : Disjoint P N := by
    rw [disjoint_right]; intro a ha haP; have := hNP ha; simp [haP] at this
  have hdisj' : Disjoint P' N' := by
    rw [disjoint_right]; intro a ha haP; have := hNP' ha; simp [haP] at this
  -- decomposition `sig = W T + X`
  have hdec : ∀ (P N : Finset (Fin q)) (x : Fin q → ℤ), sig h q m P N x =
      W * (∑ i ∈ P, (3 : ℤ) ^ (i : ℕ) - ∑ i ∈ N, (3 : ℤ) ^ (i : ℕ)) +
        (∑ i ∈ P, Pc h q m i * x i - ∑ i ∈ N, Pc h q m i * x i) := by
    intro P N x
    simp only [sig, ypt, sum_add_distrib, mul_sum, mul_sub]
    ring
  have hPc : ∀ i : Fin q, 1 ≤ Pc h q m i ∧ Pc h q m i ≤ Pm := fun i =>
    ⟨Pc_pos h q m hh hq i.2, Pc_le_Pmax h q m hh hq i.2⟩
  have hterm : ∀ (x : Fin q → ℤ) (i : Fin q), 0 ≤ x i → x i < m →
      0 ≤ Pc h q m i * x i ∧ Pc h q m i * x i ≤ Pm * (m - 1) := by
    intro x i h0 h1
    refine ⟨mul_nonneg (by linarith [(hPc i).1]) h0, ?_⟩
    have : x i ≤ (m : ℤ) - 1 := by omega
    calc Pc h q m i * x i ≤ Pm * x i := mul_le_mul_of_nonneg_right (hPc i).2 h0
      _ ≤ Pm * (m - 1) := mul_le_mul_of_nonneg_left this (by linarith [(hPc i).1, (hPc i).2])
  have hXb : ∀ (P N : Finset (Fin q)) (x : Fin q → ℤ),
      (∀ i ∈ P ∪ N, 0 ≤ x i ∧ x i < m) →
      0 ≤ ∑ i ∈ P, Pc h q m i * x i ∧ ∑ i ∈ P, Pc h q m i * x i ≤ P.card * (Pm * (m - 1)) ∧
      0 ≤ ∑ i ∈ N, Pc h q m i * x i ∧ ∑ i ∈ N, Pc h q m i * x i ≤ N.card * (Pm * (m - 1)) := by
    intro P N x hx
    refine ⟨sum_nonneg fun i hi => (hterm x i (hx i (mem_union_left _ hi)).1
        (hx i (mem_union_left _ hi)).2).1, ?_,
      sum_nonneg fun i hi => (hterm x i (hx i (mem_union_right _ hi)).1
        (hx i (mem_union_right _ hi)).2).1, ?_⟩
    · have := sum_le_card_nsmul P (fun i => Pc h q m i * x i) (Pm * (m - 1)) fun i hi =>
        (hterm x i (hx i (mem_union_left _ hi)).1 (hx i (mem_union_left _ hi)).2).2
      simpa using this
    · have := sum_le_card_nsmul N (fun i => Pc h q m i * x i) (Pm * (m - 1)) fun i hi =>
        (hterm x i (hx i (mem_union_right _ hi)).1 (hx i (mem_union_right _ hi)).2).2
      simpa using this
  obtain ⟨a1, a2, a3, a4⟩ := hXb P N x fun i hi => (hx i).1 hi
  obtain ⟨b1, b2, b3, b4⟩ := hXb P' N' x' fun i hi => (hx' i).1 hi
  rw [hP] at a2
  rw [hN] at a4
  rw [hP'] at b2
  rw [hN'] at b4
  rw [hdec, hdec] at hsig
  set T := ∑ i ∈ P, (3 : ℤ) ^ (i : ℕ) - ∑ i ∈ N, (3 : ℤ) ^ (i : ℕ) with hT
  set T' := ∑ i ∈ P', (3 : ℤ) ^ (i : ℕ) - ∑ i ∈ N', (3 : ℤ) ^ (i : ℕ) with hT'
  set X := ∑ i ∈ P, Pc h q m i * x i - ∑ i ∈ N, Pc h q m i * x i with hX
  set X' := ∑ i ∈ P', Pc h q m i * x' i - ∑ i ∈ N', Pc h q m i * x' i with hX'
  have hhrs : ((h : ℕ) : ℤ) = r + s := by rw [← hrs]; push_cast; ring
  have hW : (h : ℤ) * (Pm * (m - 1)) < W := by
    have : 0 ≤ Pm := by linarith [(hPc ⟨0, by omega⟩).1, (hPc ⟨0, by omega⟩).2]
    simp only [W, Wc]
    nlinarith
  have hXX : |X - X'| < W := by
    rw [abs_lt]
    have e1 : (r : ℤ) * (Pm * (m - 1)) + s * (Pm * (m - 1)) = h * (Pm * (m - 1)) := by
      rw [hhrs]; ring
    constructor <;> linarith
  have hTT : T = T' := by
    by_contra hne
    have hW0 : 0 < W := by linarith [abs_nonneg (X - X')]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : W * T + W ≤ W * T' := by nlinarith
      rw [abs_lt] at hXX; linarith
    · have : W * T' + W ≤ W * T := by nlinarith
      rw [abs_lt] at hXX; linarith
  have hXeq : X = X' := by rw [hTT] at hsig; linarith
  -- the colour sets agree
  set δ : Finset (Fin q) → Finset (Fin q) → Fin q → ℤ :=
    fun P N i => (if i ∈ P then 1 else 0) - (if i ∈ N then 1 else 0)
  have hTδ : ∀ P N : Finset (Fin q), ∑ i ∈ P, (3 : ℤ) ^ (i : ℕ) - ∑ i ∈ N, (3 : ℤ) ^ (i : ℕ) =
      ∑ i : Fin q, 3 ^ (i : ℕ) * δ P N i := by
    intro P N
    rw [tag_sum_eq, tag_sum_eq, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => by simp only [δ]; ring
  have hδeq : ∀ i, δ P N i = δ P' N' i := by
    have h0 : ∑ i : Fin q, (3 : ℤ) ^ (i : ℕ) * (δ P N i - δ P' N' i) = 0 := by
      simp only [mul_sub, sum_sub_distrib]
      rw [← hTδ, ← hTδ]; simp only [T, T'] at hTT; linarith
    have := eq_zero_of_base_sum_fin 3 (by norm_num) (fun i => δ P N i - δ P' N' i)
      (fun i => by simp only [δ]; split_ifs <;> norm_num) h0
    intro i; have := this i; linarith
  obtain ⟨hPP, hNN⟩ := eq_of_delta P N P' N' hdisj hdisj' hδeq
  subst hPP hNN
  -- the indices agree
  set I := P ∪ N
  set z : Fin q → ℤ := fun i => (if i ∈ P then 1 else -1) * (x i - x' i)
  have hzsum : ∑ i ∈ I, z i * Pc h q m i = 0 := by
    rw [sum_union hdisj]
    have e1 : ∑ i ∈ P, z i * Pc h q m i = ∑ i ∈ P, Pc h q m i * x i - ∑ i ∈ P, Pc h q m i * x' i := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun i hi => by simp only [z, hi, ↓reduceIte]; ring
    have e2 : ∑ i ∈ N, z i * Pc h q m i =
        -(∑ i ∈ N, Pc h q m i * x i - ∑ i ∈ N, Pc h q m i * x' i) := by
      rw [← sum_sub_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun i hi => ?_
      have : i ∉ P := fun h => disjoint_left.1 hdisj h hi
      simp only [z, this, ↓reduceIte]; ring
    rw [e1, e2]; simp only [X, X'] at hXeq; linarith
  set K := Kc h q m
  have hK : 0 < K := Kc_pos h q m hq
  have hexp : ∑ i ∈ I, z i * Pc h q m i =
      ∑ j ∈ range h, K ^ j * ∑ i ∈ I, z i * anode q i ^ j := by
    simp only [Pc, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have hIcard : I.card = h := by rw [card_union_of_disjoint hdisj, hP, hN, hrs]
  have hzb : ∀ i ∈ I, |z i| ≤ (m : ℤ) - 1 := by
    intro i hi
    have h1 := (hx i).1 hi
    have h2 := (hx' i).1 hi
    simp only [z]
    split_ifs <;> rw [abs_le] <;> constructor <;> omega
  have hamax := one_le_amax q hq
  have hcoef : ∀ j < h, |∑ i ∈ I, z i * anode q i ^ j| < K := by
    intro j hj
    have hpow : ∀ i ∈ I, |anode q i ^ j| ≤ amax q ^ (h - 1) := by
      intro i _
      have ha := anode_pos q i.2
      rw [abs_of_pos (pow_pos ha _)]
      calc anode q i ^ j ≤ amax q ^ j := pow_le_pow_left₀ ha.le (anode_le_amax q i.2) _
        _ ≤ amax q ^ (h - 1) := pow_le_pow_right₀ hamax (by omega)
    calc |∑ i ∈ I, z i * anode q i ^ j| ≤ ∑ i ∈ I, |z i * anode q i ^ j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I, ((m : ℤ) - 1) * amax q ^ (h - 1) := sum_le_sum fun i hi => by
          rw [abs_mul]
          exact mul_le_mul (hzb i hi) (hpow i hi) (abs_nonneg _) (by omega)
      _ = (h : ℤ) * (((m : ℤ) - 1) * amax q ^ (h - 1)) := by rw [sum_const, hIcard]; simp
      _ < K := by
          simp only [K, Kc]
          have : 0 < amax q ^ (h - 1) := pow_pos (by omega) _
          nlinarith
  have hcz := eq_zero_of_base_sum K hK h (fun j => ∑ i ∈ I, z i * anode q i ^ j) hcoef
    (by rw [← hexp]; exact hzsum)
  have hz0 := eq_zero_of_power_sums I (fun i => anode q i) z
    (fun i _ j _ hij => Fin.ext (by
      by_contra hne; exact anode_ne q i.2 j.2 hne hij))
    (fun j hj => hcz j (by rw [hIcard] at hj; exact hj))
  have hxx : x = x' := by
    funext i
    by_cases hi : i ∈ I
    · have := hz0 i hi
      simp only [z] at this
      split_ifs at this <;> linarith
    · rw [(hx i).2 hi, (hx' i).2 hi]
  subst hxx
  rfl

/-- **Lower bound for the coarse sumset**: `|rB - sB| r! s! ≥ q^{(h)} m^h`. -/
theorem card_Bsumset_ge {r s : ℕ} (hrs : r + s = h) (hh : 1 ≤ h) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    q.descFactorial h * m ^ h ≤ (signedSumset (Bset h q m) r s).card * (r.factorial * s.factorial) := by
  have h1 : (Omega q m r s).card ≤ (signedSumset (Bset h q m) r s).card :=
    card_le_card_of_injOn _ (fun ω hω => sig_mem h q m hω) (sig_inj h q m hrs hh hq hm)
  rw [card_Omega, hrs] at h1
  have h2 : q.choose r * (q - r).choose s * (r.factorial * s.factorial) = q.descFactorial h := by
    rw [← hrs, ← Nat.descFactorial_mul_descFactorial (show r ≤ r + s by omega),
      Nat.add_sub_cancel_left, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose]
    ring
  calc q.descFactorial h * m ^ h = q.choose r * (q - r).choose s * m ^ h * (r.factorial * s.factorial) := by
        rw [← h2]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ h1

end JohnsonNearlySidonBlocks
