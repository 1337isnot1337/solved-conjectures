import Conjectures.HallTenenbaumMinimum.Classes
import Conjectures.HallTenenbaumMinimum.Primes

/-!
# Hall–Tenenbaum minimum: sequences of distinct primes with bounded product

The reciprocal sum over sequences of primes, weighted by the reciprocal of their product, is
only slightly reduced by requiring distinct entries and a bounded product (`sum_draws_ge`).
The file also counts the residue classes used in the lower comparison: exact divisibility, and
divisibility of some shift.
-/

namespace HallTenenbaumMinimum

open Finset
open scoped Classical

variable {J : Type*} [Fintype J]

theorem sum_pi_const (S : Finset ℕ) (w : J → ℕ → ℝ) :
    ∑ g ∈ Fintype.piFinset (fun _ : J => S), ∏ j, w j (g j) = ∏ j, ∑ p ∈ S, w j p :=
  (prod_univ_sum _ _).symm

theorem biUnion_sum_le {α β : Type*} [DecidableEq β] (A : Finset α) (T : α → Finset β) {w : β → ℝ}
    (hw : ∀ g, 0 ≤ w g) : ∑ g ∈ A.biUnion T, w g ≤ ∑ q ∈ A, ∑ g ∈ T q, w g := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h1 := sum_union_inter (s₁ := T a) (s₂ := s.biUnion T) (f := w)
    have h2 : 0 ≤ ∑ g ∈ T a ∩ s.biUnion T, w g := sum_nonneg fun g _ => hw g
    linarith

theorem sum_pair_eq_le (S : Finset ℕ) {lam : ℝ} (hlam : lam = ∑ p ∈ S, 1 / (p : ℝ))
    (h0 : 0 < lam) {s t : J} (hst : s ≠ t) :
    ∑ g ∈ (Fintype.piFinset (fun _ : J => S)).filter (fun g => g s = g t),
      ∏ j, 1 / (g j : ℝ) = lam ^ Fintype.card J * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) / lam ^ 2 := by
  rw [← sum_fiberwise_of_maps_to (g := fun g : J → ℕ => g s) (t := S)
    (fun g hg => Fintype.mem_piFinset.1 (mem_filter.1 hg).1 s), mul_div_assoc, sum_div, mul_sum]
  apply sum_congr rfl
  intro p hp
  have e : ((Fintype.piFinset (fun _ : J => S)).filter (fun g => g s = g t)).filter
      (fun g => g s = p) = Fintype.piFinset (fun j => if j = s ∨ j = t then {p} else S) := by
    ext g
    simp only [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ j
      split_ifs with hj
      · rcases hj with rfl | rfl
        · simp [h3]
        · simp [← h2, h3]
      · exact h1 j
    · intro h1
      have hs := h1 s
      have ht := h1 t
      simp only [true_or, or_true, ite_true, mem_singleton] at hs ht
      refine ⟨⟨fun j => ?_, by rw [hs, ht]⟩, hs⟩
      by_cases hj : j = s ∨ j = t
      · rcases hj with rfl | rfl
        · rw [hs]; exact hp
        · rw [ht]; exact hp
      · have := h1 j; rwa [ite_eq_right hj] at this
  rw [e, ← prod_univ_sum (fun j => if j = s ∨ j = t then {p} else S) (fun _ q => 1 / (q : ℝ))]
  have h2 : ∀ j, ∑ q ∈ (if j = s ∨ j = t then {p} else S), 1 / (q : ℝ) =
      lam * ((if j = s then 1 / (p : ℝ) / lam else 1) * (if j = t then 1 / (p : ℝ) / lam else 1)) := by
    intro j
    by_cases hs : j = s
    · subst hs
      simp only [true_or, ite_true, sum_singleton, ite_eq_right hst]
      field_simp
    · by_cases ht : j = t
      · subst ht
        simp only [or_true, ite_true, sum_singleton, ite_eq_right hs]
        field_simp
      · simp [hs, ht, hlam]
  simp_rw [h2]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, prod_ite_eq' univ s,
    prod_ite_eq' univ t, ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]
  field_simp

theorem sum_noninjective_le {P : ℕ} (hP : 1 ≤ P) (S : Finset ℕ) (hS : ∀ p ∈ S, P < p) {lam : ℝ}
    (hlam : lam = ∑ p ∈ S, 1 / (p : ℝ)) (h0 : 0 < lam) :
    ∑ g ∈ (Fintype.piFinset (fun _ : J => S)).filter (fun g => ¬ Function.Injective g),
      ∏ j, 1 / (g j : ℝ) ≤
    lam ^ Fintype.card J * ((Fintype.card J : ℝ) ^ 2 / (lam ^ 2 * P)) := by
  have hw : ∀ g : J → ℕ, 0 ≤ ∏ j, 1 / (g j : ℝ) := fun g => prod_nonneg fun j _ => by positivity
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  let A := (univ : Finset (J × J)).filter (fun q => q.1 ≠ q.2)
  let T : J × J → Finset (J → ℕ) := fun q =>
    (Fintype.piFinset (fun _ : J => S)).filter (fun g => g q.1 = g q.2)
  have hsub : (Fintype.piFinset (fun _ : J => S)).filter (fun g => ¬ Function.Injective g) ⊆
      A.biUnion T := by
    intro g hg
    rw [mem_filter] at hg
    obtain ⟨hg1, hg2⟩ := hg
    simp only [Function.Injective, not_forall] at hg2
    obtain ⟨s, t, h3, h4⟩ := hg2
    exact mem_biUnion.2 ⟨(s, t), by simp [A, h4], mem_filter.2 ⟨hg1, h3⟩⟩
  have hT : ∀ q ∈ A, ∑ g ∈ T q, ∏ j, 1 / (g j : ℝ) ≤
      lam ^ Fintype.card J * (1 / P) / lam ^ 2 := by
    intro q hq
    have h1 := sum_pair_eq_le (J := J) S hlam h0 (mem_filter.1 hq).2
    have h2 := sum_inv_sq_le hP S hS
    refine h1.le.trans ?_
    gcongr
  have hAc : (A.card : ℝ) ≤ (Fintype.card J : ℝ) ^ 2 := by
    have h6 : A.card ≤ Fintype.card J * Fintype.card J := by
      refine (card_filter_le _ _).trans ?_
      rw [card_univ, Fintype.card_prod]
    rw [sq]; exact_mod_cast h6
  have h3 := sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => hw g)
  have h4 := biUnion_sum_le A T hw
  have h5 := sum_le_sum hT
  rw [sum_const, nsmul_eq_mul] at h5
  have h6 : (A.card : ℝ) * (lam ^ Fintype.card J * (1 / P) / lam ^ 2) ≤
      (Fintype.card J : ℝ) ^ 2 * (lam ^ Fintype.card J * (1 / P) / lam ^ 2) :=
    mul_le_mul_of_nonneg_right hAc (by positivity)
  have h7 : (Fintype.card J : ℝ) ^ 2 * (lam ^ Fintype.card J * (1 / P) / lam ^ 2) =
      lam ^ Fintype.card J * ((Fintype.card J : ℝ) ^ 2 / (lam ^ 2 * P)) := by field_simp
  exact h3.trans (h4.trans (h5.trans (h6.trans h7.le)))

theorem sum_log_draw (S : Finset ℕ) {lam : ℝ} (hlam : lam = ∑ p ∈ S, 1 / (p : ℝ))
    (h0 : 0 < lam) (t : J) :
    ∑ g ∈ Fintype.piFinset (fun _ : J => S), Real.log (g t) * ∏ j, 1 / (g j : ℝ) =
      lam ^ Fintype.card J * (∑ p ∈ S, Real.log p / p) / lam := by
  have h1 : ∀ g : J → ℕ, Real.log (g t) * ∏ j, 1 / (g j : ℝ) =
      ∏ j, ((if j = t then Real.log (g j) else 1) * (1 / (g j : ℝ))) := by
    intro g
    rw [prod_mul_distrib, prod_ite_eq' univ t, ite_eq_left (mem_univ _)]
  simp_rw [h1]
  rw [sum_pi_const S (fun j p => (if j = t then Real.log p else 1) * (1 / (p : ℝ)))]
  have h2 : ∀ j, ∑ p ∈ S, (if j = t then Real.log p else 1) * (1 / (p : ℝ)) =
      lam * (if j = t then (∑ p ∈ S, Real.log p / p) / lam else 1) := by
    intro j
    by_cases hj : j = t
    · simp only [hj, ite_true]
      rw [mul_div_cancel₀ _ h0.ne']
      exact sum_congr rfl fun p _ => by ring
    · simp [hj, hlam]
  simp_rw [h2]
  rw [prod_mul_distrib, prod_const, card_univ, prod_ite_eq' univ t, ite_eq_left (mem_univ _),
    mul_div_assoc]

/-- Sequences of distinct primes with product at most `X`. -/
noncomputable def draws (J : Type*) [Fintype J] (S : Finset ℕ) (X : ℝ) : Finset (J → ℕ) :=
  (Fintype.piFinset (fun _ : J => S)).filter
    (fun g => Function.Injective g ∧ ∏ j, (g j : ℝ) ≤ X)

theorem mem_draws {S : Finset ℕ} {X : ℝ} {g : J → ℕ} : g ∈ draws J S X ↔
    (∀ j, g j ∈ S) ∧ Function.Injective g ∧ ∏ j, (g j : ℝ) ≤ X := by
  rw [draws, mem_filter, Fintype.mem_piFinset]

/-- Distinctness and the bound for the product remove at most half of the weight. -/
theorem sum_draws_ge {P : ℕ} (hP : 1 ≤ P) (S : Finset ℕ) (hS : ∀ p ∈ S, P < p) {lam X : ℝ}
    (hlam : lam = ∑ p ∈ S, 1 / (p : ℝ)) (h0 : 0 < lam) (hX : 1 < X)
    (h1 : (Fintype.card J : ℝ) ^ 2 / (lam ^ 2 * P) ≤ 1 / 4)
    (h2 : (Fintype.card J : ℝ) * (∑ p ∈ S, Real.log p / p) / (lam * Real.log X) ≤ 1 / 4) :
    lam ^ Fintype.card J / 2 ≤ ∑ g ∈ draws J S X, ∏ j, 1 / (g j : ℝ) := by
  set Ω := Fintype.piFinset (fun _ : J => S) with hΩ
  set M := Fintype.card J
  have hlX : 0 < Real.log X := Real.log_pos hX
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hw : ∀ g : J → ℕ, 0 ≤ ∏ j, 1 / (g j : ℝ) := fun g => prod_nonneg fun j _ => by positivity
  have hall : ∑ g ∈ Ω, ∏ j, 1 / (g j : ℝ) = lam ^ M := by
    rw [sum_pi_const S (fun _ p => 1 / (p : ℝ)), prod_const, card_univ, hlam]
  have hgpos : ∀ g ∈ Ω, ∀ j, 1 ≤ (g j : ℝ) := by
    intro g hg j
    have := hS _ (Fintype.mem_piFinset.1 hg j)
    exact_mod_cast (by omega : 1 ≤ g j)
  have hA : ∑ g ∈ Ω.filter (fun g => ¬ Function.Injective g), ∏ j, 1 / (g j : ℝ) ≤
      lam ^ M / 4 := by
    refine (sum_noninjective_le hP S hS hlam h0).trans ?_
    calc _ ≤ lam ^ M * (1 / 4) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  -- large products
  have hB : ∑ g ∈ Ω.filter (fun g => X < ∏ j, (g j : ℝ)), ∏ j, 1 / (g j : ℝ) ≤ lam ^ M / 4 := by
    calc _ ≤ ∑ g ∈ Ω.filter (fun g => X < ∏ j, (g j : ℝ)),
          (∑ t, Real.log (g t)) / Real.log X * ∏ j, 1 / (g j : ℝ) := by
          apply sum_le_sum
          intro g hg
          obtain ⟨hg1, hg2⟩ := mem_filter.1 hg
          apply le_mul_of_one_le_left (hw g)
          rw [one_le_div hlX, ← Real.log_prod (fun j _ => by linarith [hgpos g hg1 j])]
          exact Real.log_le_log (by linarith) hg2.le
      _ ≤ ∑ g ∈ Ω, (∑ t, Real.log (g t)) / Real.log X * ∏ j, 1 / (g j : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro g hg _
          exact mul_nonneg (div_nonneg (sum_nonneg fun t _ => Real.log_nonneg (hgpos g hg t))
            hlX.le) (hw g)
      _ = (∑ t : J, ∑ g ∈ Ω, Real.log (g t) * ∏ j, 1 / (g j : ℝ)) / Real.log X := by
          rw [sum_comm, sum_div]
          apply sum_congr rfl
          intro g _
          rw [← sum_mul]; ring
      _ = lam ^ M * ((M : ℝ) * (∑ p ∈ S, Real.log p / p) / (lam * Real.log X)) := by
          simp_rw [hΩ, sum_log_draw S hlam h0]
          rw [sum_const, card_univ, nsmul_eq_mul]
          change (M : ℝ) * (lam ^ M * _ / lam) / _ = _
          field_simp
      _ ≤ lam ^ M * (1 / 4) := by gcongr
      _ = _ := by ring
  have hcover : Ω ⊆ draws J S X ∪ (Ω.filter (fun g => ¬ Function.Injective g) ∪
      Ω.filter (fun g => X < ∏ j, (g j : ℝ))) := by
    intro g hg
    by_cases h3 : Function.Injective g
    · by_cases h4 : ∏ j, (g j : ℝ) ≤ X
      · exact mem_union_left _ (mem_filter.2 ⟨hg, h3, h4⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hg, not_le.1 h4⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hg, h3⟩))
  have h5 := sum_le_sum_of_subset_of_nonneg hcover (fun g _ _ => hw g)
  have h6 : ∀ A B : Finset (J → ℕ), ∑ g ∈ A ∪ B, ∏ j, 1 / (g j : ℝ) ≤
      ∑ g ∈ A, ∏ j, 1 / (g j : ℝ) + ∑ g ∈ B, ∏ j, 1 / (g j : ℝ) := by
    intro A B
    rw [← sum_union_inter]
    have : 0 ≤ ∑ g ∈ A ∩ B, ∏ j, 1 / (g j : ℝ) := sum_nonneg fun g _ => hw g
    linarith
  have h7 := h6 (draws J S X) (Ω.filter (fun g => ¬ Function.Injective g) ∪
      Ω.filter (fun g => X < ∏ j, (g j : ℝ)))
  have h8 := h6 (Ω.filter (fun g => ¬ Function.Injective g))
      (Ω.filter (fun g => X < ∏ j, (g j : ℝ)))
  rw [hall] at h5
  linarith

/-! ## Residue classes -/

/-- A property modulo `q` as a property modulo `q m`. -/
theorem Classes.mul_right {E : ℕ → Prop} {q r : ℕ} (h : Classes E q r) {m : ℕ} (hm : 0 < m) :
    Classes E (q * m) (r * m) where
  pos := Nat.mul_pos h.pos hm
  mod n := by rw [h.mod n, h.mod (n % (q * m)), Nat.mod_mul_right_mod]
  card := by
    clear hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.count_eq_card_filter_range] at ih ⊢
      rw [mul_add, mul_one, Nat.count_add, ih, mul_add, mul_one]
      congr 1
      rw [← h.card, Nat.count_eq_card_filter_range]
      congr 1
      ext k
      simp only [mem_filter]
      rw [h.mod (q * m + k), Nat.mul_add_mod, ← h.mod]

/-- Exact divisibility of a shift by a prime. -/
theorem classes_exact {p : ℕ} (hp : 1 < p) (h : ℕ) :
    Classes (fun n => p ∣ n + h ∧ ¬ p ^ 2 ∣ n + h) (p ^ 2) (p - 1) := by
  have h1 : Classes (fun n => p ∣ n + h) (p ^ 2) p := by
    have := (classes_dvd p h (by omega)).mul_right (m := p) (by omega)
    rwa [one_mul, ← sq] at this
  have h2 := classes_dvd (p ^ 2) h (by positivity)
  refine ⟨h1.pos, fun n => ?_, ?_⟩
  · rw [h1.mod n, h2.mod n]
  · have h3 : (range (p ^ 2)).filter (fun n => p ∣ n + h ∧ ¬ p ^ 2 ∣ n + h) =
        (range (p ^ 2)).filter (fun n => p ∣ n + h) \
          (range (p ^ 2)).filter (fun n => p ^ 2 ∣ n + h) := by
      ext n; simp only [mem_filter, mem_sdiff, mem_range]; tauto
    have h4 : ((range (p ^ 2)).filter (fun n => p ∣ n + h)).card = p := by convert h1.card
    have h5 : ((range (p ^ 2)).filter (fun n => p ^ 2 ∣ n + h)).card = 1 := by convert h2.card
    have h6 : (range (p ^ 2)).filter (fun n => p ^ 2 ∣ n + h) ⊆
        (range (p ^ 2)).filter (fun n => p ∣ n + h) := by
      intro n hn
      rw [mem_filter] at hn ⊢
      exact ⟨hn.1, (dvd_pow_self p two_ne_zero).trans hn.2⟩
    have h7 := congrArg Finset.card h3
    rw [card_sdiff_of_subset h6, h4, h5] at h7
    convert h7

/-- A prime above all shifts divides at most one of the shifted integers. -/
theorem shift_unique {ι : Type*} {h : ι → ℕ} (hh : Function.Injective h) {p n : ℕ}
    (hp : ∀ i, h i < p) {i j : ι} (hi : p ∣ n + h i) (hj : p ∣ n + h j) : i = j := by
  apply hh
  have h1 : n + h i ≡ n + h j [MOD p] :=
    ((Nat.modEq_zero_iff_dvd).2 hi).trans ((Nat.modEq_zero_iff_dvd).2 hj).symm
  have h2 : h i ≡ h j [MOD p] := Nat.ModEq.add_left_cancel' n h1
  exact Nat.ModEq.eq_of_lt_of_lt h2 (hp i) (hp j)

/-- Divisibility of some shift by `p` is `k` residue classes. -/
theorem classes_exists {ι : Type*} [Fintype ι] {h : ι → ℕ} (hh : Function.Injective h) {p : ℕ}
    (hp0 : 0 < p) (hp : ∀ i, h i < p) :
    Classes (fun n => ∃ i, p ∣ n + h i) p (Fintype.card ι) where
  pos := hp0
  mod n := exists_congr fun i => (classes_dvd p (h i) hp0).mod n
  card := by
    have e : (range p).filter (fun n => ∃ i, p ∣ n + h i) =
        univ.biUnion (fun i => (range p).filter (fun n => p ∣ n + h i)) := by
      ext n; simp only [mem_filter, mem_biUnion, mem_univ, true_and]; tauto
    have h1 : (univ.biUnion (fun i => (range p).filter (fun n => p ∣ n + h i))).card =
        Fintype.card ι := by
      rw [card_biUnion]
      · have h2 : ∀ i, ((range p).filter (fun n => p ∣ n + h i)).card = 1 := fun i => by
          have := (classes_dvd p (h i) hp0).card
          convert this
        simp [h2]
      · intro i _ j _ hij
        refine disjoint_left.2 fun n h1 h2 => hij ?_
        exact shift_unique hh hp (mem_filter.1 h1).2 (mem_filter.1 h2).2
    rw [← h1, ← e]
    congr!

end HallTenenbaumMinimum
