import Conjectures.BscReliability.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination

/-!
# Codes, decoders, the pair sum and the random subset bound

For a binary code `C` (a finset of distinct words) and a deterministic decoder
`dec : Word n → Word n`, `condErr p dec x` is the conditional block error of message `x`,
`avgErr p C dec` the average block error for equiprobable messages, `IsML p C dec` says `dec` is
a maximum-likelihood decoder for `C`, and `energy p C` is the ordered pair sum
`S(C) = (1/M) ∑_{x ≠ x'} z^{d(x,x')}` with `z = 2 √(p(1-p))`.
-/

namespace BscReliability

open Finset

variable {n : ℕ}

/-- The Bhattacharyya parameter `z = 2 √(p(1-p))`. -/
noncomputable def z (p : ℝ) : ℝ := 2 * Real.sqrt (p * (1 - p))

lemma z_nonneg (p : ℝ) : 0 ≤ z p := by unfold z; positivity

lemma z_le_one (p : ℝ) : z p ≤ 1 := by
  unfold z
  have : Real.sqrt (p * (1 - p)) ≤ 1 / 2 :=
    (Real.sqrt_le_left (by norm_num)).2 (by nlinarith [sq_nonneg (p - 1 / 2)])
  linarith

lemma sqrt_prod_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, Real.sqrt_mul (hf a (mem_insert_self a s)),
      ih (fun i hi => hf i (mem_insert_of_mem hi))]

lemma zpow_eq_prod (p : ℝ) (x x' : Word n) :
    z p ^ hammingDist x x' = ∏ i, (if x i = x' i then 1 else z p) := by
  rw [prod_ite_eq_pow, one_pow, one_mul]

/-- The Bhattacharyya identity `∑_y √(W_x(y) W_{x'}(y)) = z^{d(x,x')}`. -/
theorem bhattacharyya {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x x' : Word n) :
    ∑ y, Real.sqrt (W p x y * W p x' y) = z p ^ hammingDist x x' := by
  have h1 : 0 ≤ 1 - p := by linarith
  have hy : ∀ y : Word n, Real.sqrt (W p x y * W p x' y) =
      ∏ i, Real.sqrt ((if x i = y i then 1 - p else p) * (if x' i = y i then 1 - p else p)) := by
    intro y
    rw [W_eq_prod, W_eq_prod, ← prod_mul_distrib, sqrt_prod_eq]
    intro i _
    split_ifs <;> positivity
  simp_rw [hy]
  rw [sum_prod_word (fun i b => Real.sqrt ((if x i = b then 1 - p else p) *
    (if x' i = b then 1 - p else p))), zpow_eq_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  have e1 : Real.sqrt ((1 - p) * (1 - p)) = 1 - p := Real.sqrt_mul_self h1
  have e2 : Real.sqrt (p * p) = p := Real.sqrt_mul_self hp0
  have e3 : Real.sqrt ((1 - p) * p) = Real.sqrt (p * (1 - p)) := by rw [mul_comm]
  cases hx : x i <;> cases hx' : x' i <;> simp [e1, e2, e3, z] <;> ring

/-- Summing the kernel against one fixed word over the whole cube gives `(1+z)^n`. -/
lemma sum_zpow (p : ℝ) (x : Word n) : ∑ x', z p ^ hammingDist x x' = (1 + z p) ^ n := by
  simp_rw [zpow_eq_prod]
  rw [sum_prod_word (fun i b => if x i = b then 1 else z p)]
  have : ∀ i, ∑ b : Bool, (if x i = b then (1 : ℝ) else z p) = 1 + z p := by
    intro i; rw [Fintype.sum_bool]; cases x i <;> simp [add_comm]
  simp_rw [this]
  simp

/-- The output law is a probability distribution. -/
lemma sum_W (p : ℝ) (x : Word n) : ∑ y, W p x y = 1 := by
  simp_rw [W_eq_prod]
  rw [sum_prod_word (fun i b => if x i = b then 1 - p else p)]
  have : ∀ i, ∑ b : Bool, (if x i = b then 1 - p else p) = 1 := by
    intro i; rw [Fintype.sum_bool]; cases x i <;> simp
  simp_rw [this]
  simp

/-! ## Codes and decoders -/

/-- Conditional block error of message `x` under decoder `dec`. -/
noncomputable def condErr (p : ℝ) (dec : Word n → Word n) (x : Word n) : ℝ :=
  ∑ y ∈ univ.filter (fun y => dec y ≠ x), W p x y

/-- Average block error of code `C` with equiprobable messages under decoder `dec`. -/
noncomputable def avgErr (p : ℝ) (C : Finset (Word n)) (dec : Word n → Word n) : ℝ :=
  (∑ x ∈ C, condErr p dec x) / C.card

/-- `dec` is a maximum-likelihood decoder for `C`: it always outputs a codeword, of largest
likelihood among the codewords (ties broken in any fixed deterministic way). -/
def IsML (p : ℝ) (C : Finset (Word n)) (dec : Word n → Word n) : Prop :=
  ∀ y, dec y ∈ C ∧ ∀ x ∈ C, W p x y ≤ W p (dec y) y

/-- Sum of the pair weights `z^{d(x,x')}` from `x` to the other codewords. -/
noncomputable def pairSum (p : ℝ) (C : Finset (Word n)) (x : Word n) : ℝ :=
  ∑ x' ∈ C.erase x, z p ^ hammingDist x x'

/-- The ordered pair sum `S(C) = (1/M) ∑_{x ∈ C} ∑_{x' ∈ C, x' ≠ x} z^{d(x,x')}`. -/
noncomputable def energy (p : ℝ) (C : Finset (Word n)) : ℝ :=
  (∑ x ∈ C, pairSum p C x) / C.card

lemma condErr_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (dec : Word n → Word n) (x : Word n) :
    0 ≤ condErr p dec x :=
  sum_nonneg fun y _ => W_nonneg hp0 hp1 x y

lemma avgErr_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (C : Finset (Word n))
    (dec : Word n → Word n) : 0 ≤ avgErr p C dec :=
  div_nonneg (sum_nonneg fun x _ => condErr_nonneg hp0 hp1 dec x) (Nat.cast_nonneg _)

lemma pairSum_nonneg (p : ℝ) (C : Finset (Word n)) (x : Word n) : 0 ≤ pairSum p C x :=
  sum_nonneg fun _ _ => pow_nonneg (z_nonneg p) _

lemma energy_nonneg (p : ℝ) (C : Finset (Word n)) : 0 ≤ energy p C :=
  div_nonneg (sum_nonneg fun x _ => pairSum_nonneg p C x) (Nat.cast_nonneg _)

/-- A maximum-likelihood decoder exists for every nonempty code. -/
theorem exists_isML (p : ℝ) {C : Finset (Word n)} (hC : C.Nonempty) : ∃ dec, IsML p C dec := by
  have h := fun y : Word n => exists_max_image C (fun x => W p x y) hC
  choose dec hdec hmax using h
  exact ⟨dec, fun y => ⟨hdec y, hmax y⟩⟩

lemma condErr_eq_one_sub {p : ℝ} (dec : Word n → Word n) (x : Word n) :
    condErr p dec x = 1 - ∑ y ∈ univ.filter (fun y => dec y = x), W p x y := by
  rw [← sum_W p x, ← sum_filter_add_sum_filter_not univ (fun y => dec y = x)]
  unfold condErr; ring

lemma sum_success (p : ℝ) (C : Finset (Word n)) (dec : Word n → Word n) :
    ∑ x ∈ C, ∑ y ∈ univ.filter (fun y => dec y = x), W p x y =
      ∑ y, if dec y ∈ C then W p (dec y) y else 0 := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  exact sum_ite_eq C (dec y) (fun x => W p x y)

/-- Maximum-likelihood decoders minimize the average error among all deterministic decoders. -/
theorem avgErr_ML_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {C : Finset (Word n)}
    {dec0 : Word n → Word n} (h0 : IsML p C dec0) (dec : Word n → Word n) :
    avgErr p C dec0 ≤ avgErr p C dec := by
  unfold avgErr
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [condErr_eq_one_sub, sum_sub_distrib, sum_success]
  gcongr with y _
  by_cases hy : dec y ∈ C
  · simp only [hy, (h0 y).1, ↓reduceIte]; exact (h0 y).2 _ hy
  · simp only [hy, (h0 y).1, ↓reduceIte]; exact W_nonneg hp0 hp1 _ _

/-! ## The pair bound -/

lemma le_sqrt_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ≤ Real.sqrt (a * b) := by
  calc a = Real.sqrt (a * a) := (Real.sqrt_mul_self ha).symm
    _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hab ha)

lemma condErr_le_split (p : ℝ) {C : Finset (Word n)} {dec : Word n → Word n}
    (hdec : ∀ y, dec y ∈ C) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Word n) :
    condErr p dec x ≤ ∑ x' ∈ C.erase x, ∑ y ∈ univ.filter (fun y => dec y = x'), W p x y := by
  unfold condErr
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun y => dec y ≠ x)) (t := C.erase x)
    (g := dec) (fun y hy => mem_erase.2 ⟨(mem_filter.1 hy).2, hdec y⟩)]
  refine sum_le_sum fun x' _ => ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
    (fun y _ _ => W_nonneg hp0 hp1 x y)

lemma ML_term_le {p : ℝ} {C : Finset (Word n)} {dec : Word n → Word n} (hML : IsML p C dec)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x x' : Word n) (hx : x ∈ C) :
    ∑ y ∈ univ.filter (fun y => dec y = x'), W p x y ≤
      ∑ y ∈ univ.filter (fun y => dec y = x'), Real.sqrt (W p x y * W p x' y) := by
  refine sum_le_sum fun y hy => ?_
  have hy' : dec y = x' := (mem_filter.1 hy).2
  have := (hML y).2 x hx
  rw [hy'] at this
  exact le_sqrt_of_le (W_nonneg hp0 hp1 x y) this

/-- For an ML decoder the conditional error of each codeword is at most its pair sum. -/
theorem condErr_le_pairSum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {C : Finset (Word n)}
    {dec : Word n → Word n} (hML : IsML p C dec) {x : Word n} (hx : x ∈ C) :
    condErr p dec x ≤ pairSum p C x := by
  refine (condErr_le_split p (fun y => (hML y).1) hp0 hp1 x).trans ?_
  unfold pairSum
  refine sum_le_sum fun x' _ => (ML_term_le hML hp0 hp1 x x' hx).trans ?_
  rw [← bhattacharyya hp0 hp1 x x']
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun y _ _ => Real.sqrt_nonneg _)

lemma sum_erase_swap (C : Finset (Word n)) (f : Word n → Word n → ℝ) :
    ∑ x ∈ C, ∑ x' ∈ C.erase x, f x x' = ∑ x ∈ C, ∑ x' ∈ C.erase x, f x' x := by
  simp only [← filter_ne', sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
  by_cases h : x = x'
  · simp [h]
  · simp [h, Ne.symm h]

/-- The pair bound `P ≤ S(C)/2` for maximum-likelihood decoding. -/
theorem avgErr_le_half_energy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {C : Finset (Word n)}
    {dec : Word n → Word n} (hML : IsML p C dec) : avgErr p C dec ≤ energy p C / 2 := by
  set a : Word n → Word n → ℝ := fun x x' =>
    ∑ y ∈ univ.filter (fun y => dec y = x'), Real.sqrt (W p x y * W p x' y) with ha
  have h1 : ∑ x ∈ C, condErr p dec x ≤ ∑ x ∈ C, ∑ x' ∈ C.erase x, a x x' :=
    sum_le_sum fun x hx => (condErr_le_split p (fun y => (hML y).1) hp0 hp1 x).trans
      (sum_le_sum fun x' _ => ML_term_le hML hp0 hp1 x x' hx)
  have hpair : ∀ x x' : Word n, x' ≠ x → a x x' + a x' x ≤ z p ^ hammingDist x x' := by
    intro x x' hne
    rw [← bhattacharyya hp0 hp1 x x', ha]
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have hs : Real.sqrt (W p x' y * W p x y) = Real.sqrt (W p x y * W p x' y) := by
      rw [mul_comm]
    rw [hs]
    by_cases h1 : dec y = x'
    · simp [h1, hne]
    · by_cases h2 : dec y = x
      · simp [h2, Ne.symm hne]
      · simp [h1, h2, Real.sqrt_nonneg]
  have h2 : 2 * ∑ x ∈ C, ∑ x' ∈ C.erase x, a x x' ≤ ∑ x ∈ C, pairSum p C x := by
    rw [two_mul]
    nth_rewrite 2 [sum_erase_swap]
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun x' hx' => hpair x x' (mem_erase.1 hx').1
  unfold avgErr energy
  rw [div_div, mul_comm (C.card : ℝ) 2, ← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

/-! ## Optimal codes of a given size -/

/-- The smallest average error `P*` over codes of exactly `M` distinct words of length `n` and
all deterministic decoders. -/
noncomputable def optErr (n : ℕ) (p : ℝ) (M : ℕ) : ℝ :=
  sInf {e | ∃ (C : Finset (Word n)) (dec : Word n → Word n), C.card = M ∧ avgErr p C dec = e}

/-- The smallest ordered pair sum `S*` over codes of exactly `M` distinct words. -/
noncomputable def optEnergy (n : ℕ) (p : ℝ) (M : ℕ) : ℝ :=
  sInf {e | ∃ C : Finset (Word n), C.card = M ∧ energy p C = e}

/-- Pure error detection: the probability, for a uniformly chosen message, that the output of
the channel with crossover `q` is a codeword different from the transmitted one. -/
noncomputable def detErr (q : ℝ) (C : Finset (Word n)) : ℝ :=
  (∑ x ∈ C, ∑ x' ∈ C.erase x, W q x x') / C.card

/-- The smallest undetected error `U*` over codes of exactly `M` distinct words. -/
noncomputable def optDet (n : ℕ) (q : ℝ) (M : ℕ) : ℝ :=
  sInf {e | ∃ C : Finset (Word n), C.card = M ∧ detErr q C = e}

lemma isLeast_sInf {S : Set ℝ} (hne : S.Nonempty) (hfin : S.Finite) : IsLeast S (sInf S) :=
  ⟨hne.csInf_mem hfin, fun _ h => csInf_le hfin.bddBelow h⟩

lemma card_word (n : ℕ) : Fintype.card (Word n) = 2 ^ n := by simp

lemma exists_code {M : ℕ} (hM : M ≤ 2 ^ n) : ∃ C : Finset (Word n), C.card = M := by
  obtain ⟨C, _, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Word n))) (n := M)
    (by rw [card_univ, card_word]; exact hM)
  exact ⟨C, hC⟩

lemma energy_set_finite (p : ℝ) (M : ℕ) :
    {e | ∃ C : Finset (Word n), C.card = M ∧ energy p C = e}.Finite :=
  (Set.finite_range (fun C : Finset (Word n) => energy p C)).subset
    (fun _ ⟨C, _, hC⟩ => ⟨C, hC⟩)

lemma optEnergy_isLeast (p : ℝ) {M : ℕ} (hM : M ≤ 2 ^ n) :
    IsLeast {e | ∃ C : Finset (Word n), C.card = M ∧ energy p C = e} (optEnergy n p M) := by
  obtain ⟨C, hC⟩ := exists_code (n := n) hM
  exact isLeast_sInf ⟨_, C, hC, rfl⟩ (energy_set_finite p M)

lemma optErr_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {M : ℕ} {C : Finset (Word n)}
    (hC : C.card = M) (dec : Word n → Word n) : optErr n p M ≤ avgErr p C dec := by
  refine csInf_le ⟨0, ?_⟩ ⟨C, dec, hC, rfl⟩
  rintro _ ⟨C', dec', _, rfl⟩
  exact avgErr_nonneg hp0 hp1 C' dec'

/-- `P* ≤ S*/2`. -/
theorem optErr_le_half_optEnergy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {M : ℕ} (hM1 : 1 ≤ M)
    (hM : M ≤ 2 ^ n) : optErr n p M ≤ optEnergy n p M / 2 := by
  obtain ⟨⟨C, hC, hE⟩, _⟩ := optEnergy_isLeast (n := n) p hM
  have hne : C.Nonempty := card_pos.1 (by omega)
  obtain ⟨dec, hdec⟩ := exists_isML p hne
  rw [← hE]
  exact (optErr_le hp0 hp1 hC dec).trans (avgErr_le_half_energy hp0 hp1 hdec)

/-! ## Detection at crossover `q = z/(1+z)` -/

lemma W_q_eq (p : ℝ) (x x' : Word n) :
    W (z p / (1 + z p)) x x' = z p ^ hammingDist x x' / (1 + z p) ^ n := by
  have hz := z_nonneg p
  have h1 : (0 : ℝ) < 1 + z p := by linarith
  have hd : hammingDist x x' ≤ n := by
    simpa using hammingDist_le_card_fintype (x := x) (y := x')
  have e : 1 - z p / (1 + z p) = 1 / (1 + z p) := by field_simp; ring
  rw [W, e, div_pow, one_div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' hd, mul_one]

/-- `U(C) = S(C)/(1+z)^n` for the detection channel `q = z/(1+z)`. -/
theorem detErr_eq (p : ℝ) (C : Finset (Word n)) :
    detErr (z p / (1 + z p)) C = energy p C / (1 + z p) ^ n := by
  unfold detErr energy pairSum
  simp_rw [W_q_eq, ← sum_div]
  rw [div_div, div_div, mul_comm]

/-- `U* = (1+z)^{-n} S*`, at every blocklength and message count. -/
theorem optDet_eq (p : ℝ) (M : ℕ) :
    optDet n (z p / (1 + z p)) M = optEnergy n p M / (1 + z p) ^ n := by
  have hpos : (0 : ℝ) < (1 + z p) ^ n := pow_pos (by linarith [z_nonneg p]) n
  have hset : {e | ∃ C : Finset (Word n), C.card = M ∧ detErr (z p / (1 + z p)) C = e} =
      (fun e => e / (1 + z p) ^ n) '' {e | ∃ C : Finset (Word n), C.card = M ∧ energy p C = e} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨C, hC, rfl⟩; exact ⟨_, ⟨C, hC, rfl⟩, (detErr_eq p C).symm⟩
    · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩; exact ⟨C, hC, detErr_eq p C⟩
  unfold optDet
  rw [hset]
  by_cases hM : M ≤ 2 ^ n
  · obtain ⟨hmem, hlow⟩ := optEnergy_isLeast (n := n) p hM
    refine IsLeast.csInf_eq ⟨⟨_, hmem, rfl⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact div_le_div_of_nonneg_right (hlow he) hpos.le
  · have hempty : {e | ∃ C : Finset (Word n), C.card = M ∧ energy p C = e} = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro C hC
      have := card_le_univ C
      rw [card_word] at this
      omega
    unfold optEnergy
    rw [hempty, Set.image_empty, Real.sInf_empty, zero_div]

/-! ## The random subset bound -/

lemma card_filter_pair {α : Type*} [DecidableEq α] (s : Finset α) {a b : α} (ha : a ∈ s)
    (hb : b ∈ s) (hab : a ≠ b) {M : ℕ} (hM : 2 ≤ M) :
    #((powersetCard M s).filter (fun C => a ∈ C ∧ b ∈ C)) = (#s - 2).choose (M - 2) := by
  have hb' : b ∈ s.erase a := mem_erase.2 ⟨Ne.symm hab, hb⟩
  have hcard : #((s.erase a).erase b) = #s - 2 := by
    rw [card_erase_of_mem hb', card_erase_of_mem ha]; omega
  rw [← hcard, ← card_powersetCard]
  refine card_nbij' (fun C => (C.erase a).erase b) (fun D => insert a (insert b D)) ?_ ?_ ?_ ?_
  · intro C hC
    simp only [mem_coe, mem_filter, mem_powersetCard] at hC
    obtain ⟨⟨hCs, hCM⟩, haC, hbC⟩ := hC
    have hbC' : b ∈ C.erase a := mem_erase.2 ⟨Ne.symm hab, hbC⟩
    simp only [mem_coe, mem_powersetCard]
    refine ⟨erase_subset_erase _ (erase_subset_erase _ hCs), ?_⟩
    rw [card_erase_of_mem hbC', card_erase_of_mem haC, hCM]; omega
  · intro D hD
    simp only [mem_coe, mem_powersetCard] at hD
    obtain ⟨hDs, hDM⟩ := hD
    have hbD : b ∉ D := fun h => by simpa using hDs h
    have haD : a ∉ insert b D := by
      rw [mem_insert]; rintro (h | h)
      · exact hab h
      · have := hDs h; simp at this
    simp only [mem_coe, mem_filter, mem_powersetCard, mem_insert, true_or, or_true,
      and_true]
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [mem_insert] at hc
      rcases hc with rfl | rfl | hc
      · exact ha
      · exact hb
      · exact mem_of_mem_erase (mem_of_mem_erase (hDs hc))
    · rw [card_insert_of_notMem haD, card_insert_of_notMem hbD, hDM]; omega
  · intro C hC
    simp only [mem_coe, mem_filter, mem_powersetCard] at hC
    obtain ⟨_, haC, hbC⟩ := hC
    have hbC' : b ∈ C.erase a := mem_erase.2 ⟨Ne.symm hab, hbC⟩
    simp only
    rw [insert_erase hbC', insert_erase haC]
  · intro D hD
    simp only [mem_coe, mem_powersetCard] at hD
    have hbD : b ∉ D := fun h => by simpa using hD.1 h
    have haD : a ∉ insert b D := by
      rw [mem_insert]; rintro (h | h)
      · exact hab h
      · have := hD.1 h; simp at this
    simp only
    rw [erase_insert haD, erase_insert hbD]

lemma sum_univ_ite_mem (C : Finset (Word n)) (g : Word n → ℝ) :
    ∑ x, (if x ∈ C then g x else 0) = ∑ x ∈ C, g x := by
  rw [← sum_filter]; congr 1; ext; simp

lemma sum_code_pairs (C : Finset (Word n)) (f : Word n → Word n → ℝ) :
    ∑ x ∈ C, ∑ x' ∈ C.erase x, f x x' =
      ∑ x, ∑ x', if x ∈ C ∧ x' ∈ C ∧ x' ≠ x then f x x' else 0 := by
  rw [← sum_univ_ite_mem]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ C
  · simp only [hx, ↓reduceIte, true_and]
    rw [← filter_ne', sum_filter, ← sum_univ_ite_mem]
    refine sum_congr rfl fun x' _ => ?_
    by_cases h1 : x' ∈ C <;> by_cases h2 : x' ≠ x <;> simp [h1, h2]
  · simp [hx]

lemma sum_ne_zpow (p : ℝ) (x : Word n) :
    ∑ x', (if x' ≠ x then z p ^ hammingDist x x' else 0) = (1 + z p) ^ n - 1 := by
  rw [← sum_filter, filter_ne', sum_erase_eq_sub (mem_univ x), sum_zpow, hammingDist_self,
    pow_zero]

lemma choose_two_mul (m : ℕ) : m.choose 2 * 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd

/-- The random subset bound `S* ≤ (M-1)((1+z)^n - 1)/(2^n - 1)` for `2 ≤ M ≤ 2^n`. -/
theorem optEnergy_le_random (p : ℝ) {M : ℕ} (hM2 : 2 ≤ M) (hM : M ≤ 2 ^ n) :
    optEnergy n p M ≤ (M - 1) * ((1 + z p) ^ n - 1) / (2 ^ n - 1) := by
  set N : ℕ := 2 ^ n with hN
  set K : ℕ := (N - 2).choose (M - 2) with hK
  set 𝒞 := powersetCard M (univ : Finset (Word n)) with h𝒞
  have hcardU : #(univ : Finset (Word n)) = N := by rw [card_univ, card_word]
  -- double counting
  have hsum : ∑ C ∈ 𝒞, ∑ x ∈ C, pairSum p C x = K * (N * ((1 + z p) ^ n - 1)) := by
    unfold pairSum
    simp_rw [sum_code_pairs]
    rw [sum_comm]
    simp_rw [sum_comm (s := 𝒞)]
    have hin : ∀ x x' : Word n, ∑ C ∈ 𝒞,
        (if x ∈ C ∧ x' ∈ C ∧ x' ≠ x then z p ^ hammingDist x x' else 0) =
        K * (if x' ≠ x then z p ^ hammingDist x x' else 0) := by
      intro x x'
      by_cases h : x' = x
      · simp [h]
      · have hc := card_filter_pair (univ : Finset (Word n)) (mem_univ x) (mem_univ x')
          (Ne.symm h) hM2
        rw [hcardU] at hc
        simp only [h, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
        rw [← sum_filter, sum_const, nsmul_eq_mul, h𝒞, hc]
    simp_rw [hin, ← mul_sum, sum_ne_zpow, sum_const, card_univ, card_word, nsmul_eq_mul]
    rw [hN]
  have hE : ∑ C ∈ 𝒞, energy p C = K * (N * ((1 + z p) ^ n - 1)) / M := by
    rw [← hsum, sum_div]
    refine sum_congr rfl fun C hC => ?_
    unfold energy; rw [(mem_powersetCard.1 hC).2]
  have hcard𝒞 : #𝒞 = N.choose M := by rw [h𝒞, card_powersetCard, hcardU]
  have h𝒞ne : 𝒞.Nonempty := by
    rw [← card_pos, hcard𝒞]; exact Nat.choose_pos hM
  have hcpos : (0 : ℝ) < N.choose M := by exact_mod_cast Nat.choose_pos hM
  obtain ⟨C, hC, hCle⟩ := exists_le_of_sum_le h𝒞ne
    (g := fun _ => (K * (N * ((1 + z p) ^ n - 1)) / M) / N.choose M)
    (by rw [hE, sum_const, hcard𝒞, nsmul_eq_mul]; field_simp; rfl)
  have hopt : optEnergy n p M ≤ energy p C :=
    (optEnergy_isLeast (n := n) p hM).2 ⟨C, (mem_powersetCard.1 hC).2, rfl⟩
  refine hopt.trans (hCle.trans (le_of_eq ?_))
  -- arithmetic: K N / (M c) = (M-1)/(N-1)
  have hnat : N.choose M * (M * (M - 1)) = K * (N * (N - 1)) := by
    have h := Nat.choose_mul (n := N) (k := M) (s := 2) hM2
    rw [← choose_two_mul M, ← choose_two_mul N, ← mul_assoc, h]; ring
  have hN2 : 2 ≤ N := hM2.trans hM
  have hreal : (N.choose M : ℝ) * (M * ((M : ℝ) - 1)) = K * (N * ((N : ℝ) - 1)) := by
    have := congrArg (fun k : ℕ => (k : ℝ)) hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : 1 ≤ N)] at this
    exact this
  have hNr : (N : ℝ) = 2 ^ n := by rw [hN]; push_cast; rfl
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  rw [← hNr]
  field_simp
  linear_combination (-((1 + z p) ^ n - 1)) * hreal

/-- The normalized ratio `S*/(M ((1+z)/2)^n)` is at most one. -/
theorem optEnergy_le_mul (p : ℝ) {M : ℕ} (hM2 : 2 ≤ M) (hM : M ≤ 2 ^ n) :
    optEnergy n p M ≤ M * ((1 + z p) / 2) ^ n := by
  refine (optEnergy_le_random p hM2 hM).trans ?_
  have hz0 := z_nonneg p
  have hz1 := z_le_one p
  have hA1 : 1 ≤ (1 + z p) ^ n := one_le_pow₀ (by linarith)
  have hAN : (1 + z p) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
  have hN2 : (2 : ℝ) ≤ 2 ^ n := by exact_mod_cast hM2.trans hM
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rw [div_pow, div_le_iff₀ (by linarith)]
  rw [show (M : ℝ) * ((1 + z p) ^ n / 2 ^ n) * (2 ^ n - 1) =
    M * (1 + z p) ^ n * (2 ^ n - 1) / 2 ^ n by ring]
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hAN hM0, mul_nonneg hM0 (sub_nonneg.2 hA1),
    mul_nonneg (sub_nonneg.2 hA1) (sub_nonneg.2 hN2)]

end BscReliability
