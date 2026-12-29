import Conjectures.ErdosTuranConjugacyClassOrders.Approx
import Mathlib.NumberTheory.Chebyshev

/-!
# The observed sizes are sparse

Chebyshev's bound shows that `delta t (obsA a R)` is small.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory

namespace ErdosTuranConjugacyClassOrders

lemma sum_union_le (S T : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ S ∪ T, f k ≤ ∑ k ∈ S, f k + ∑ k ∈ T, f k := by
  have h1 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := f)
  have h2 : 0 ≤ ∑ k ∈ S ∩ T, f k := Finset.sum_nonneg fun k _ => hf k
  linarith

/-- Chebyshev's bound with a simple constant. -/
lemma pi_le {x : ℝ} (hx : 1 < x) : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 5 * x / log x := by
  have h := Chebyshev.pi_le_log4_mul_div hx
  have hl : 0 < log x := log_pos hx
  have hs : log √x = log x / 2 := log_sqrt (by linarith)
  have hsq : √x * √x = x := mul_self_sqrt (by linarith)
  have h0 : 0 < √x := sqrt_pos.2 (by linarith)
  have h1 : log x ≤ 2 * √x := by
    have := log_le_sub_one_of_pos h0
    linarith
  have h4 : log 4 ≤ 1.39 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    have := log_two_lt_d9
    push_cast; linarith
  refine h.trans ?_
  rw [hs, le_div_iff₀ hl, add_mul]
  have e : log 4 * x / (log x / 2) * log x = 2 * log 4 * x := by field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h1 h0.le]

lemma card_primesR (x : ℝ) : (primesR x).card = Nat.primeCounting ⌊x⌋₊ := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, primesR]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.pos, by omega⟩, h2⟩

lemma mem_primesR {x : ℝ} {p : ℕ} : p ∈ primesR x ↔ (p : ℝ) ≤ x ∧ p.Prime := by
  rw [primesR, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨(Nat.le_floor_iff' (by omega)).1 h2, h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2.pos, Nat.le_floor h1⟩, h2⟩

/-- Reciprocals of the primes in `[a, 2^j a]`. -/
lemma dyadic {a : ℝ} (ha : 1 < a) (j : ℕ) :
    ∑ p ∈ (primesR (2 ^ j * a)).filter (fun p : ℕ => a ≤ p), (1 : ℝ) / p ≤ 10 * (j + 1) / log a := by
  have hl := log_pos ha
  induction j with
  | zero =>
    calc _ ≤ ∑ p ∈ (primesR (2 ^ 0 * a)).filter (fun p : ℕ => a ≤ p), 1 / a :=
          Finset.sum_le_sum fun p hp => by
            have := (Finset.mem_filter.1 hp).2
            gcongr
      _ ≤ (primesR a).card * (1 / a) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          rw [pow_zero, one_mul]; exact Finset.filter_subset _ _
      _ ≤ 5 * a / log a * (1 / a) := by
          rw [card_primesR]; gcongr; exact pi_le ha
      _ ≤ _ := by
          rw [show 5 * a / log a * (1 / a) = 5 / log a by field_simp]
          gcongr; norm_num
  | succ j ih =>
    have hx : a ≤ 2 ^ j * a := by nlinarith [one_le_pow₀ (n := j) (by norm_num : (1 : ℝ) ≤ 2)]
    have hsub : (primesR (2 ^ (j + 1) * a)).filter (fun p : ℕ => a ≤ p) ⊆
        (primesR (2 ^ j * a)).filter (fun p : ℕ => a ≤ p) ∪
          (primesR (2 ^ (j + 1) * a)).filter (fun p : ℕ => 2 ^ j * a ≤ p) := by
      intro p hp
      rw [Finset.mem_filter, mem_primesR] at hp
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, mem_primesR, mem_primesR]
      rcases le_total (p : ℝ) (2 ^ j * a) with h | h
      · exact Or.inl ⟨⟨h, hp.1.2⟩, hp.2⟩
      · exact Or.inr ⟨hp.1, h⟩
    have h2 : ∑ p ∈ (primesR (2 ^ (j + 1) * a)).filter (fun p : ℕ => 2 ^ j * a ≤ p),
        (1 : ℝ) / p ≤ 10 / log a := by
      have hy : a ≤ 2 ^ (j + 1) * a := by rw [pow_succ]; nlinarith
      calc _ ≤ ∑ p ∈ (primesR (2 ^ (j + 1) * a)).filter (fun p : ℕ => 2 ^ j * a ≤ p),
            1 / (2 ^ j * a) := Finset.sum_le_sum fun p hp => by
              have := (Finset.mem_filter.1 hp).2
              gcongr
        _ ≤ (primesR (2 ^ (j + 1) * a)).card * (1 / (2 ^ j * a)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            gcongr
            exact Finset.filter_subset _ _
        _ ≤ 5 * (2 ^ (j + 1) * a) / log a * (1 / (2 ^ j * a)) := by
            rw [card_primesR]; gcongr
            refine (pi_le (by linarith)).trans ?_
            gcongr
        _ = _ := by rw [pow_succ]; field_simp; norm_num
    calc _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ _ := sum_union_le _ _ _ fun _ => by positivity
      _ ≤ _ := add_le_add ih h2
      _ = _ := by push_cast; ring

/-- The sum of `1/d_p` over the first powers up to `R`. -/
noncomputable def recipSum (a R : ℝ) : ℝ :=
  ∑ p ∈ (primesR R).filter (fun p : ℕ => (p : ℝ) ^ firstPow a p ≤ R), 1 / (p : ℝ) ^ firstPow a p

lemma recipSum_le {a R : ℝ} (ha : 1 < a) (j : ℕ) (hj : R ≤ 2 ^ j * a) :
    recipSum a R ≤ 10 * (j + 2) / log a := by
  have hl := log_pos ha
  set S := (primesR R).filter (fun p : ℕ => (p : ℝ) ^ firstPow a p ≤ R) with hS
  have h1 : S ⊆ primesR a ∪ (primesR (2 ^ j * a)).filter (fun p : ℕ => a ≤ p) := by
    intro p hp
    rw [hS, Finset.mem_filter, mem_primesR] at hp
    rw [Finset.mem_union, Finset.mem_filter, mem_primesR, mem_primesR]
    rcases le_total (p : ℝ) a with h | h
    · exact Or.inl ⟨h, hp.1.2⟩
    · exact Or.inr ⟨⟨hp.1.1.trans hj, hp.1.2⟩, h⟩
  calc recipSum a R ≤ ∑ p ∈ primesR a ∪ (primesR (2 ^ j * a)).filter (fun p : ℕ => a ≤ p),
        1 / (p : ℝ) ^ firstPow a p :=
        Finset.sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => by positivity
    _ ≤ _ := sum_union_le _ _ _ fun _ => by positivity
    _ ≤ 10 / log a + 10 * (j + 1) / log a := by
        refine add_le_add ?_ ((Finset.sum_le_sum fun p hp => ?_).trans (dyadic ha j))
        · calc _ ≤ ∑ p ∈ primesR a, 1 / a := Finset.sum_le_sum fun p hp => by
                have := (firstPow_mem (mem_primesR.1 hp).2 a).2
                gcongr
            _ = (primesR a).card * (1 / a) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 5 * a / log a * (1 / a) := by
                rw [card_primesR]; gcongr; exact pi_le ha
            _ ≤ _ := by
                rw [show 5 * a / log a * (1 / a) = 5 / log a by field_simp]
                gcongr; norm_num
        · rw [Finset.mem_filter, mem_primesR] at hp
          have h3 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.2.one_lt.le
          have h4 : (p : ℝ) ≤ (p : ℝ) ^ firstPow a p :=
            le_self_pow₀ h3 (by have := (firstPow_mem hp.1.2 a).1; omega)
          gcongr
    _ = _ := by ring

section
variable {t : ℝ} (ht : 0 < t)
include ht

/-- Multiples of `d` up to `R` contribute at most `34/d`. -/
lemma delta_multiples {d : ℕ} (hd : 0 < d) (N : ℕ) :
    delta t ((Finset.Icc 1 N).filter (d ∣ ·)) ≤ 34 / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (((Finset.Icc 1 N).filter (d ∣ ·)).filter fun k : ℕ => (k : ℝ) ≤ 2 / t).card ≤
      2 / (t * d) := by
    have hsub : (((Finset.Icc 1 N).filter (d ∣ ·)).filter fun k : ℕ => (k : ℝ) ≤ 2 / t) ⊆
        (Finset.Icc 1 ⌊2 / (t * d)⌋₊).image (· * d) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨⟨hk1, _⟩, c, rfl⟩, hk2⟩ := hk
      rw [Finset.mem_image]
      refine ⟨c, Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hk1), ?_⟩, by ring⟩
      refine Nat.le_floor ?_
      push_cast at hk2
      rw [le_div_iff₀ ht] at hk2
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h2
    exact (Nat.cast_le.2 h2).trans (Nat.floor_le (by positivity))
  have h2 : ∑ k ∈ (Finset.Icc 1 N).filter (d ∣ ·), varW t k ≤ 32 / (t ^ 3 * d) := by
    have hsub : (Finset.Icc 1 N).filter (d ∣ ·) ⊆ (Finset.Icc 1 N).image (· * d) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hk3⟩, c, rfl⟩ := hk
      refine Finset.mem_image.2 ⟨c, Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero
        (by rintro rfl; simp at hk1), ?_⟩, by ring⟩
      nlinarith
    calc _ ≤ ∑ k ∈ (Finset.Icc 1 N).image (· * d), varW t k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => varW_nonneg k
      _ = ∑ j ∈ Finset.Icc 1 N, varW t (j * d) := Finset.sum_image fun i _ j _ h =>
          Nat.eq_of_mul_eq_mul_right hd h
      _ ≤ ∑ j ∈ Finset.Icc 1 N, 16 / t ^ 2 * exp (-((t * d / 2) * j)) :=
          Finset.sum_le_sum fun j hj => by
            have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.1 hj).1; omega
            refine (varW_le ht (Nat.mul_ne_zero hj0 hd.ne')).trans_eq ?_
            push_cast; congr 2; ring
      _ = 16 / t ^ 2 * ∑ j ∈ Finset.Icc 1 N, exp (-((t * d / 2) * j)) := by rw [Finset.mul_sum]
      _ ≤ 16 / t ^ 2 * (1 / (t * d / 2)) := by
          gcongr
          exact sum_exp_le (t := t * d / 2) (by positivity) (by simp)
      _ = _ := by field_simp; norm_num
  unfold delta
  calc _ ≤ t * (2 / (t * d)) + t ^ 3 * (32 / (t ^ 3 * d)) := by gcongr
    _ = _ := by field_simp; norm_num

lemma delta_union (A B : Finset ℕ) : delta t (A ∪ B) ≤ delta t A + delta t B := by
  unfold delta
  rw [Finset.filter_union]
  have h1 : ((A.filter fun k : ℕ => (k : ℝ) ≤ 2 / t) ∪ (B.filter fun k : ℕ => (k : ℝ) ≤ 2 / t)).card
      ≤ ((A.filter fun k : ℕ => (k : ℝ) ≤ 2 / t).card : ℝ) +
        (B.filter fun k : ℕ => (k : ℝ) ≤ 2 / t).card := by exact_mod_cast Finset.card_union_le _ _
  have h2 : ∑ k ∈ A ∪ B, varW t k ≤ ∑ k ∈ A, varW t k + ∑ k ∈ B, varW t k :=
    sum_union_le _ _ _ varW_nonneg
  calc _ ≤ t * (((A.filter fun k : ℕ => (k : ℝ) ≤ 2 / t).card : ℝ) +
        (B.filter fun k : ℕ => (k : ℝ) ≤ 2 / t).card) +
        t ^ 3 * (∑ k ∈ A, varW t k + ∑ k ∈ B, varW t k) := by gcongr
    _ = _ := by ring

lemma delta_obsA (a R : ℝ) : delta t (obsA a R) ≤ 34 * recipSum a R := by
  have h1 : ∀ S : Finset ℕ, delta t (S.biUnion (Ap a R)) ≤ ∑ p ∈ S, delta t (Ap a R p) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [delta]
    | insert p S hp ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hp]
      exact (delta_union ht _ _).trans (by linarith)
  refine (h1 _).trans ?_
  rw [recipSum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpp := (mem_primesR.1 hp).2
  split_ifs with h
  · refine (delta_multiples ht (pow_pos hpp.pos (firstPow a p)) ⌊R⌋₊).trans_eq ?_
    push_cast; ring
  · have : Ap a R p = ∅ := by
      rw [Ap, Finset.filter_eq_empty_iff]
      intro k hk hd
      rw [Finset.mem_Icc] at hk
      have h2 := (Nat.le_of_dvd (by omega) hd).trans hk.2
      have h3 := (Nat.le_floor_iff' (pow_pos hpp.pos _).ne').1 h2
      exact h (by exact_mod_cast h3)
    rw [this]; simp [delta]

end

end ErdosTuranConjugacyClassOrders
