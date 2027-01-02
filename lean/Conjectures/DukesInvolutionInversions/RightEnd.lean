import Conjectures.DukesInvolutionInversions.Checker

/-!
# The last 128 places (written proof, `RIGHT.md`, "The last 128 places")

Write `rev n d = count n (n.choose 2 - d)` for the coefficient `d` places below the top.
For `d ≤ n` the recurrence becomes a prefix sum in each parity class:
`rev (n+2) (d+2) = rev (n+2) d + rev n (d+2)` (`rev_step`).  Prefix sums of a positive
log-concave sequence are positive and strictly log-concave (`prefix_strict`).  A kernel check
of positivity and log-concavity at the ranks 130 and 131 therefore propagates, and gives for
every `n ≥ 132` and `2 ≤ d ≤ 128` the strict step-two inequality at the index
`n.choose 2 - d` (`strict_right`).  This covers the range `d ≤ 128` of the written proof
for all `n ≥ 132`, by a different argument (the written proof uses partition bounds and
`n ≥ 4096`).
-/

namespace DukesInvolutionInversions

open Finset

/-- The coefficient `d` places below the top of the row of rank `n`. -/
noncomputable def rev (n d : ℕ) : ℕ := count n (n.choose 2 - d)

lemma choose_two_ge (n : ℕ) (hn : 3 ≤ n) : n ≤ n.choose 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [choose_two_succ]; omega

lemma ite_t {p : Prop} [Decidable p] {a b : ℕ} (h : p) : (if p then a else b) = a :=
  by simp [h]

lemma ite_f {p : Prop} [Decidable p] {a b : ℕ} (h : ¬ p) : (if p then a else b) = b :=
  by simp [h]

/-- The recurrence near the top: for `d ≤ n`,
`rev (n+2) d = ∑_{2s ≤ d} rev n (d - 2s)`. -/
lemma rev_rec (n d : ℕ) (hn : 3 ≤ n) (hd : d ≤ n) :
    rev (n+2) d = ∑ s ∈ range (n+1), if 2*s ≤ d then rev n (d - 2*s) else 0 := by
  have h1 : (n+2).choose 2 = n.choose 2 + (2*n+1) := choose_two_succ_succ n
  have h2 : (n+1).choose 2 = n.choose 2 + n := choose_two_succ n
  have h3 := choose_two_ge n hn
  unfold rev
  rw [count_rec, count_eq_zero (n+1) _ (by omega), zero_add, ← sum_range_reflect]
  refine sum_congr rfl fun s hs => ?_
  have hs := mem_range.mp hs
  rw [show n + 1 - 1 - s = n - s by omega, ite_t (by omega)]
  by_cases h : 2*s ≤ d
  · rw [ite_t h]; congr 1; omega
  · rw [ite_f h]; exact count_eq_zero n _ (by omega)

lemma rev_low (n d : ℕ) (hn : 3 ≤ n) (hd : d ≤ 1) : rev (n+2) d = rev n d := by
  rw [rev_rec n d hn (by omega), sum_range_succ']
  rw [sum_eq_zero fun s _ => ite_f (by omega)]
  simp

lemma rev_step (n d : ℕ) (hn : 3 ≤ n) (hd : d + 2 ≤ n) :
    rev (n+2) (d+2) = rev (n+2) d + rev n (d+2) := by
  rw [rev_rec n (d+2) hn hd, rev_rec n d hn (by omega), sum_range_succ',
    sum_range_succ (fun s => if 2*s ≤ d then rev n (d - 2*s) else 0) n]
  have hA : (if 2*0 ≤ d+2 then rev n (d+2-2*0) else 0) = rev n (d+2) := by simp
  have hB : (if 2*n ≤ d then rev n (d - 2*n) else 0) = 0 := ite_f (by omega)
  rw [hA, hB, add_zero]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  by_cases h : 2*k ≤ d
  · rw [ite_t (by omega), ite_t h]; congr 1; omega
  · rw [ite_f (by omega), ite_f h]

/-! ### Prefix sums of log-concave sequences -/

lemma ratio_mono (c : ℕ → ℕ) (K : ℕ) (hpos : ∀ k ≤ K, 0 < c k)
    (hlc : ∀ k, k + 2 ≤ K → c k * c (k+2) ≤ c (k+1) ^ 2) (j : ℕ) :
    ∀ k, j ≤ k → k + 1 ≤ K → c (k+1) * c j ≤ c k * c (j+1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _; rw [mul_comm]
  | succ k hjk ih =>
    intro hK
    have h1 := ih (by omega)
    have h2 := hlc k (by omega)
    have hck := hpos k (by omega)
    have : c (k+2) * c j * c k ≤ c (k+1) * c (j+1) * c k := by
      calc c (k+2) * c j * c k = (c k * c (k+2)) * c j := by ring
        _ ≤ c (k+1)^2 * c j := Nat.mul_le_mul_right _ h2
        _ = c (k+1) * (c (k+1) * c j) := by ring
        _ ≤ c (k+1) * (c k * c (j+1)) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hck

/-- Prefix sums of a positive log-concave sequence are positive and strictly log-concave. -/
lemma prefix_strict (c : ℕ → ℕ) (K : ℕ) (hpos : ∀ k ≤ K, 0 < c k)
    (hlc : ∀ k, k + 2 ≤ K → c k * c (k+2) ≤ c (k+1) ^ 2) :
    (∀ k ≤ K, 0 < ∑ j ∈ range (k+1), c j) ∧
    ∀ k, k + 2 ≤ K → (∑ j ∈ range (k+1), c j) * (∑ j ∈ range (k+3), c j) <
      (∑ j ∈ range (k+2), c j) ^ 2 := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [sum_range_succ]; have := hpos k hk; omega
  · set S := fun m => ∑ j ∈ range (m+1), c j with hSdef
    have e1 : ∑ j ∈ range (k+2), c j = S k + c (k+1) := sum_range_succ _ _
    have e2 : ∑ j ∈ range (k+3), c j = S k + c (k+1) + c (k+2) := by
      rw [sum_range_succ, e1]
    -- `c (k+2) * S k + c (k+1) * c 0 ≤ c (k+1) * (S k + c (k+1))`
    have key : c (k+2) * S k + c (k+1) * c 0 ≤ c (k+1) * (S k + c (k+1)) := by
      have hsum : c (k+2) * S k ≤ ∑ j ∈ range (k+1), c (k+1) * c (j+1) := by
        simp only [hSdef, mul_sum]
        refine sum_le_sum fun j hj => ?_
        have := ratio_mono c K hpos hlc j (k+1) (by simp at hj; omega) (by omega)
        linarith
      have hsum2 : ∑ j ∈ range (k+1), c (k+1) * c (j+1) + c (k+1) * c 0 =
          c (k+1) * (S k + c (k+1)) := by
        rw [← mul_sum, ← mul_add, hSdef]
        simp only
        rw [← sum_range_succ' c (k+1), ← sum_range_succ c (k+1)]
      omega
    have h0 := hpos 0 (by omega)
    have h1 := hpos (k+1) (by omega)
    have hp : 0 < c (k+1) * c 0 := Nat.mul_pos h1 h0
    show S k * (∑ j ∈ range (k+3), c j) < (∑ j ∈ range (k+2), c j) ^ 2
    rw [e1, e2]
    nlinarith

/-! ### Propagation in steps of two ranks -/

/-- Positivity and log-concavity of `k ↦ rev n (σ + 2k)` for `k ≤ K`. -/
def GoodAt (n σ K : ℕ) : Prop :=
  (∀ k ≤ K, 0 < rev n (σ + 2*k)) ∧
    ∀ k, k + 2 ≤ K → rev n (σ + 2*k) * rev n (σ + 2*(k+2)) ≤ rev n (σ + 2*(k+1)) ^ 2

/-- Strict log-concavity of `k ↦ rev n (σ + 2k)` for `k ≤ K`. -/
def StrictGoodAt (n σ K : ℕ) : Prop :=
  (∀ k ≤ K, 0 < rev n (σ + 2*k)) ∧
    ∀ k, k + 2 ≤ K → rev n (σ + 2*k) * rev n (σ + 2*(k+2)) < rev n (σ + 2*(k+1)) ^ 2

lemma prefix_rev (n σ K : ℕ) (hn : 3 ≤ n) (hK : σ + 2*K ≤ n)
    (hσ : rev (n+2) σ = rev n σ) :
    ∀ k ≤ K, rev (n+2) (σ + 2*k) = ∑ j ∈ range (k+1), rev n (σ + 2*j) := by
  intro k hk
  induction k with
  | zero => simp [hσ]
  | succ k ih =>
    rw [show σ + 2*(k+1) = (σ + 2*k) + 2 by ring, rev_step n _ hn (by omega), ih (by omega),
      sum_range_succ _ (k+1), show σ + 2*(k+1) = σ + 2*k + 2 by ring]

lemma strictGood_step (n σ K : ℕ) (hn : 3 ≤ n) (hK : σ + 2*K ≤ n)
    (hσ : rev (n+2) σ = rev n σ) (h : GoodAt n σ K) : StrictGoodAt (n+2) σ K := by
  have hp := prefix_rev n σ K hn hK hσ
  obtain ⟨hpos, hlc⟩ := prefix_strict (fun k => rev n (σ + 2*k)) K h.1 h.2
  refine ⟨fun k hk => by rw [hp k hk]; exact hpos k hk, fun k hk => ?_⟩
  rw [hp k (by omega), hp (k+2) hk, hp (k+1) (by omega)]
  exact hlc k hk

lemma good_of_strict {n σ K : ℕ} (h : StrictGoodAt n σ K) : GoodAt n σ K :=
  ⟨h.1, fun k hk => (h.2 k hk).le⟩

lemma strictGood_propagate (σ K n0 : ℕ) (hn0 : 3 ≤ n0) (hK : σ + 2*K ≤ n0)
    (hσ : ∀ t, rev (n0 + 2*t + 2) σ = rev (n0 + 2*t) σ) (h : GoodAt n0 σ K) :
    ∀ t, StrictGoodAt (n0 + 2*(t+1)) σ K := by
  intro t
  induction t with
  | zero => exact strictGood_step n0 σ K hn0 hK (by simpa using hσ 0) h
  | succ t ih =>
    have := strictGood_step (n0 + 2*(t+1)) σ K (by omega) (by omega) (hσ (t+1))
      (good_of_strict ih)
    rwa [show n0 + 2*(t+1) + 2 = n0 + 2*(t+1+1) by ring] at this

/-! ### The kernel check at the ranks 130 and 131 -/

/-- Positivity and log-concavity of the digits `N - σ - 2k`, `k ≤ K`, of a packed row. -/
def goodCheck (W N σ K F : ℕ) : Bool :=
  (List.range (K+1)).all (fun k => decide (0 < digit W F (N - (σ + 2*k)))) &&
  (List.range (K-1)).all (fun k => decide (digit W F (N - (σ + 2*k)) *
      digit W F (N - (σ + 2*(k+2))) ≤ digit W F (N - (σ + 2*(k+1))) ^ 2))

lemma goodAt_of_check (W n σ K : ℕ) (hb : gf n (1 : ℕ) < 2^W)
    (h : goodCheck W (n.choose 2) σ K (row W n) = true) : GoodAt n σ K := by
  simp only [goodCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, digit_row W n _ hb] at h
  exact ⟨fun k hk => h.1 k (by omega), fun k hk => h.2 k (by omega)⟩

lemma total_131_right : (totalPair 131).1 < 2^384 := by decide +kernel

lemma check_130_131 :
    goodCheck 384 8385 0 65 (rowPair 384 130).1 = true ∧
    goodCheck 384 8385 1 64 (rowPair 384 130).1 = true ∧
    goodCheck 384 8515 0 65 (rowPair 384 130).2 = true ∧
    goodCheck 384 8515 3 63 (rowPair 384 130).2 = true := by
  decide +kernel

lemma good_base :
    GoodAt 130 0 65 ∧ GoodAt 130 1 64 ∧ GoodAt 131 0 65 ∧ GoodAt 131 3 63 := by
  have e := rowPair_eq 384 130 (by norm_num)
  have t := total_131_right
  rw [totalPair_eq] at t
  simp only at t
  have t130 : gf 130 (1 : ℕ) < 2^384 := lt_of_le_of_lt (total_mono 130) t
  have c1 : Nat.choose 130 2 = 8385 := by norm_num [Nat.choose_two_right]
  have c2 : Nat.choose 131 2 = 8515 := by norm_num [Nat.choose_two_right]
  obtain ⟨h1, h2, h3, h4⟩ := check_130_131
  rw [e] at h1 h2 h3 h4
  simp only at h1 h2 h3 h4
  rw [← c1] at h1 h2
  rw [← c2] at h3 h4
  exact ⟨goodAt_of_check _ _ _ _ t130 h1, goodAt_of_check _ _ _ _ t130 h2,
    goodAt_of_check _ _ _ _ t h3, goodAt_of_check _ _ _ _ t h4⟩

lemma rev_one_odd (m : ℕ) (hm : 3 ≤ m) (ho : m % 2 = 1) : rev m 1 = 0 :=
  count_top_sub_one m hm ho

/-- Strict log-concavity in each parity class near the top, for every rank `n ≥ 132`. -/
lemma strict_classes (t : ℕ) :
    StrictGoodAt (130 + 2*(t+1)) 0 65 ∧ StrictGoodAt (130 + 2*(t+1)) 1 64 ∧
    StrictGoodAt (131 + 2*(t+1)) 0 65 ∧ StrictGoodAt (131 + 2*(t+1)) 3 63 := by
  obtain ⟨g1, g2, g3, g4⟩ := good_base
  refine ⟨strictGood_propagate 0 65 130 (by norm_num) (by norm_num)
      (fun t => rev_low _ 0 (by omega) (by omega)) g1 t,
    strictGood_propagate 1 64 130 (by norm_num) (by norm_num)
      (fun t => rev_low _ 1 (by omega) (by omega)) g2 t,
    strictGood_propagate 0 65 131 (by norm_num) (by norm_num)
      (fun t => rev_low _ 0 (by omega) (by omega)) g3 t,
    strictGood_propagate 3 63 131 (by norm_num) (by norm_num) (fun t => ?_) g4 t⟩
  rw [show (3:ℕ) = 1 + 2 from rfl, rev_step _ 1 (by omega) (by omega),
    rev_one_odd (131 + 2*t + 2) (by omega) (by omega), zero_add]

/-- Written proof, `RIGHT.md`, "The last 128 places", for every `n ≥ 132`: the step-two
inequality at an index `k` with `2 ≤ n.choose 2 - k ≤ 128` is strict. -/
theorem strict_right (n k : ℕ) (hn : 132 ≤ n) (hk : 2 ≤ k) (hk' : k + 2 ≤ n.choose 2)
    (hd : n.choose 2 ≤ k + 128) :
    count n (k-2) * count n (k+2) < count n k ^ 2 := by
  set N := n.choose 2 with hN
  obtain ⟨d, hdk⟩ : ∃ d, k = N - d ∧ 2 ≤ d ∧ d ≤ 128 := ⟨N - k, by omega, by omega, by omega⟩
  obtain ⟨rfl, hd2, hd128⟩ := hdk
  have hk2 : N - d - 2 = N - (d+2) := by omega
  have hk3 : N - d + 2 = N - (d-2) := by omega
  rw [hk2, hk3]
  show rev n (d+2) * rev n (d-2) < rev n d ^ 2
  obtain ⟨t, ht⟩ : ∃ t, n = 130 + 2*(t+1) ∨ n = 131 + 2*(t+1) := ⟨(n - 132)/2, by omega⟩
  obtain ⟨s1, s2, s3, s4⟩ := strict_classes t
  have hcls : ∀ σ K, StrictGoodAt n σ K → ∀ j, σ + 2*(j+1) = d → j + 2 ≤ K →
      rev n (d+2) * rev n (d-2) < rev n d ^ 2 := by
    intro σ K hs j hj hjK
    have := hs.2 j hjK
    rw [show σ + 2*(j+2) = d+2 by omega, show σ + 2*j = d-2 by omega,
      show σ + 2*(j+1) = d by omega] at this
    rw [mul_comm]; exact this
  rcases Nat.even_or_odd d with ⟨e, he⟩ | ⟨e, he⟩
  · rcases ht with rfl | rfl
    · exact hcls 0 65 s1 (e-1) (by omega) (by omega)
    · exact hcls 0 65 s3 (e-1) (by omega) (by omega)
  · rcases ht with rfl | rfl
    · exact hcls 1 64 s2 (e-1) (by omega) (by omega)
    · rcases Nat.lt_or_ge d 5 with h5 | h5
      · have hd3 : d = 3 := by omega
        subst hd3
        rw [show 3 - 2 = 1 from rfl, rev_one_odd _ (by omega) (by omega), mul_zero]
        have := s4.1 0 (by omega)
        positivity
      · exact hcls 3 63 s4 (e-2) (by omega) (by omega)

end DukesInvolutionInversions
