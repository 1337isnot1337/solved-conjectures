import Conjectures.DukesInvolutionInversions.Coefficients

/-!
# A packed-integer checker for the initial ranks

`row W n = gf n (2^W)` packs the row of rank `n` into one natural number, with the
coefficient `count n k` in the base-`2^W` digit `k` as long as the total number of
involutions is below `2^W` (`digit_row`).  `nextRow` is the recurrence on packed rows.
`scan` runs through consecutive ranks and tests every interior step-two comparison, reading
the digits in chunks of `B` (`outer`, `inner`);
`scan_sound` turns a successful run (evaluated by the kernel) into the comparisons.
The digit lemma and the geometric sums `rep` come from `DukesSignedInvolutions.Checker`.
-/

namespace DukesInvolutionInversions

open Finset
open DukesSignedInvolutions (rep rep_eq digit_sum)

/-- The packed row of rank `n`. -/
noncomputable def row (W n : ℕ) : ℕ := gf n (2^W : ℕ)

/-- The packed row of rank `n+2` from the rows of ranks `n` and `n+1`. -/
def nextRow (W n A B : ℕ) : ℕ := B + (rep (2*W) (n+1) <<< W) * A

lemma sum_odd_pow {R : Type*} [CommSemiring R] (n : ℕ) (x : R) :
    (∑ r : Fin (n+1), x ^ (2*(n - r.val)+1)) = x * ∑ i ∈ range (n+1), (x^2)^i := by
  rw [Fin.sum_univ_eq_sum_range (fun r => x ^ (2*(n - r)+1)), mul_sum,
    ← sum_range_reflect (fun i => x * (x^2)^i)]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  have : n + 1 - 1 - i = n - i := by omega
  rw [this, pow_add, pow_one, pow_mul, mul_comm]

lemma row_next (W n : ℕ) (hW : 0 < W) : nextRow W n (row W n) (row W (n+1)) = row W (n+2) := by
  unfold nextRow row
  rw [gf_rec n (2^W : ℕ), sum_odd_pow, rep_eq _ _ (by omega), Nat.shiftLeft_eq]
  have e2 : (2^W : ℕ)^2 = 2^(2*W) := by rw [← pow_mul, mul_comm]
  rw [e2]; ring

/-- The packed rows of ranks `n` and `n+1`, computed by the recurrence. -/
def rowPair (W : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n+1 => ((rowPair W n).2, nextRow W n (rowPair W n).1 (rowPair W n).2)

lemma rowPair_eq (W n : ℕ) (hW : 0 < W) : rowPair W n = (row W n, row W (n+1)) := by
  induction n with
  | zero => simp [rowPair, row, gf_zero, gf_one]
  | succ n ih => rw [rowPair, ih, row_next W n hW]

/-- The total numbers of involutions of ranks `n` and `n+1`. -/
def totalPair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n+1 => ((totalPair n).2, (totalPair n).2 + (n+1) * (totalPair n).1)

lemma totalPair_eq (n : ℕ) : totalPair n = (gf n (1 : ℕ), gf (n+1) (1 : ℕ)) := by
  induction n with
  | zero => simp [totalPair, gf_zero, gf_one]
  | succ n ih =>
    rw [totalPair, ih, gf_rec n (1 : ℕ)]
    simp

/-- Base-`2^W` digit `k`. -/
def digit (W F k : ℕ) : ℕ := (F >>> (W*k)) % 2^W

lemma digit_row (W n k : ℕ) (hb : gf n (1 : ℕ) < 2^W) : digit W (row W n) k = count n k := by
  have hW : 0 < 2^W := by positivity
  have hd : ∀ i, count n i < 2^W := fun i => lt_of_le_of_lt (count_le_total n i) hb
  unfold digit row
  rw [gf_eq_sum n (n.choose 2 + k + 1) (by omega), Nat.shiftRight_eq_div_pow, pow_mul]
  simp only [Nat.cast_id]
  exact digit_sum (2^W) hW k (count n) _ hd (by omega)

/-- The exceptional pairs `(n, i)` of equality. -/
def tie (n c : ℕ) : Bool := (n == 4 && (c == 2 || c == 4)) || (n == 6 && (c == 3 || c == 5))

/-- The test at the centre `c`, with neighbours `d0` at `c-2` and `d4` at `c+2`. -/
def okC (n c d0 d2 d4 : ℕ) : Bool :=
  decide (0 < d2) && (if tie n c then d2*d2 == d0*d4 else decide (d0*d4 < d2*d2))

/-- Scan `m` centres `j+2, j+3, …` with the digits from `j+4` on read from the chunk `C`;
return whether all tests passed and the last four digits read. -/
def inner (W n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ × ℕ × ℕ
  | 0, _, _, d0, d1, d2, d3 => (true, d0, d1, d2, d3)
  | m+1, j, C, d0, d1, d2, d3 =>
    if okC n (j+2) d0 d2 (C % 2^W) then inner W n m (j+1) (C >>> W) d1 d2 d3 (C % 2^W)
    else (false, 0, 0, 0, 0)

/-- Scan `k` centres from `j+2` on, cutting the remaining digits `R` (from `j+4` on) into
chunks of `B` digits, so that each step of `inner` only shifts a short number. -/
def outer (W B n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, _, _, _, _, _, _ => k == 0
  | f+1, k, j, R, d0, d1, d2, d3 =>
    let r := inner W n (min B k) j (R % 2^(W*B)) d0 d1 d2 d3
    r.1 && outer W B n f (k - min B k) (j + min B k) (R >>> (W*B)) r.2.1 r.2.2.1 r.2.2.2.1
      r.2.2.2.2

/-- All interior centres `2 ≤ c ≤ N-2` of a row, `N = n(n-1)/2`, in chunks of `B` digits. -/
def rowOK (W B n F : ℕ) : Bool :=
  outer W B n (n*(n-1)/2 / B + 1) (n*(n-1)/2 - 3) 0 (F >>> (W*4)) (digit W F 0) (digit W F 1)
    (digit W F 2) (digit W F 3)

lemma digit_eq (W F k : ℕ) : digit W F k = F / 2^(W*k) % 2^W := by
  rw [digit, Nat.shiftRight_eq_div_pow]

lemma inner_sound (W n F : ℕ) : ∀ m j C, (∀ t < m, C / 2^(W*t) % 2^W = digit W F (j+4+t)) →
    ∀ b e0 e1 e2 e3, inner W n m j C (digit W F j) (digit W F (j+1)) (digit W F (j+2))
      (digit W F (j+3)) = (b, e0, e1, e2, e3) → b = true →
    (∀ t < m, okC n (j+t+2) (digit W F (j+t)) (digit W F (j+t+2)) (digit W F (j+t+4)) = true) ∧
      e0 = digit W F (j+m) ∧ e1 = digit W F (j+m+1) ∧ e2 = digit W F (j+m+2) ∧
      e3 = digit W F (j+m+3) := by
  intro m
  induction m with
  | zero =>
    intro j C _ b e0 e1 e2 e3 h _
    simp only [inner, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨fun t ht => absurd ht (Nat.not_lt_zero _), rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    intro j C hC b e0 e1 e2 e3 h hb
    have h0 : C % 2^W = digit W F (j+4) := by simpa using hC 0 (by omega)
    have hC' : ∀ t < m, C >>> W / 2^(W*t) % 2^W = digit W F ((j+1)+4+t) := by
      intro t ht
      rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
        show W + W*t = W*(t+1) by ring, hC (t+1) (by omega)]
      congr 1; ring
    simp only [inner, h0] at h
    split_ifs at h with hok
    · have := ih (j+1) (C >>> W) hC' b e0 e1 e2 e3 (by simpa [add_assoc] using h) hb
      obtain ⟨h1, r0, r1, r2, r3⟩ := this
      refine ⟨fun t ht => ?_, by rw [r0]; congr 1; ring, by rw [r1]; congr 1; ring,
        by rw [r2]; congr 1; ring, by rw [r3]; congr 1; ring⟩
      rcases t with _ | t
      · simpa using hok
      · have := h1 t (by omega)
        simpa [show j + 1 + t = j + (t+1) by ring] using this
    · simp only [Prod.mk.injEq] at h
      exact absurd (h.1.trans hb) (by simp)

lemma chunk_digit (W B a t : ℕ) (ht : t < B) :
    a % 2^(W*B) / 2^(W*t) % 2^W = a / 2^(W*t) % 2^W := by
  have e : (2:ℕ)^(W*B) = 2^(W*t) * 2^(W*(B-t)) := by
    rw [← pow_add]; congr 1; rw [← mul_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  exact pow_dvd_pow 2 (Nat.le_mul_of_pos_right W (by omega))

lemma outer_sound (W B n F : ℕ) : ∀ f k j R, (0 < k → R = F / 2^(W*(j+4))) →
    outer W B n f k j R (digit W F j) (digit W F (j+1)) (digit W F (j+2))
      (digit W F (j+3)) = true →
    ∀ t < k, okC n (j+t+2) (digit W F (j+t)) (digit W F (j+t+2)) (digit W F (j+t+4)) = true := by
  intro f
  induction f with
  | zero =>
    intro k j R _ h t ht
    simp only [outer, beq_iff_eq] at h
    omega
  | succ f ih =>
    intro k j R hR h t ht
    have hR := hR (by omega)
    simp only [outer, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    set m := min B k with hm
    have hC : ∀ t < m, R % 2^(W*B) / 2^(W*t) % 2^W = digit W F (j+4+t) := by
      intro t ht
      rw [chunk_digit W B R t (by omega), hR, Nat.div_div_eq_div_mul, ← pow_add, digit_eq]
      congr 2; ring
    rcases hi : inner W n m j (R % 2^(W*B)) (digit W F j) (digit W F (j+1))
      (digit W F (j+2)) (digit W F (j+3)) with ⟨b, e0, e1, e2, e3⟩
    rw [hi] at h1 h2
    simp only at h1 h2
    obtain ⟨hok, r0, r1, r2, r3⟩ := inner_sound W n F m j _ hC b e0 e1 e2 e3 hi h1
    rcases Nat.lt_or_ge t m with htm | htm
    · exact hok t htm
    · rw [r0, r1, r2, r3, show j + m + 1 = (j+m) + 1 from rfl] at h2
      have hR' : 0 < k - m → R >>> (W*B) = F / 2^(W*((j+m)+4)) := by
        intro hk
        have : m = B := by omega
        rw [Nat.shiftRight_eq_div_pow, hR, Nat.div_div_eq_div_mul, ← pow_add, this]
        congr 2; ring
      have := ih (k - m) (j+m) (R >>> (W*B)) hR' h2 (t - m) (by omega)
      rwa [show j + m + (t - m) = j + t by omega] at this

lemma rowOK_sound (W B n F : ℕ) (h : rowOK W B n F = true) (c : ℕ) (hc : 2 ≤ c)
    (hc' : c + 2 ≤ n.choose 2) :
    okC n c (digit W F (c-2)) (digit W F c) (digit W F (c+2)) = true := by
  rw [Nat.choose_two_right] at hc'
  have := outer_sound W B n F _ _ 0 (F >>> (W*4))
    (fun _ => by rw [Nat.shiftRight_eq_div_pow]) (by simpa [rowOK] using h) (c-2) (by omega)
  simpa [show c - 2 + 2 = c by omega, show c - 2 + 4 = c + 2 by omega] using this

/-- Test the ranks `n, n+1, …, n+k-1` from 4 on, starting from the rows `A`, `Y` of ranks `n`, `n+1`. -/
def scan (W B : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, n, A, Y => (decide (n < 4) || rowOK W B n A) && scan W B k (n+1) Y (nextRow W n A Y)

lemma scan_sound (W B : ℕ) (hW : 0 < W) : ∀ k n, scan W B k n (row W n) (row W (n+1)) = true →
    ∀ m, n ≤ m → m < n + k → 4 ≤ m → rowOK W B m (row W m) = true := by
  intro k
  induction k with
  | zero => intro n _ m h1 h2; omega
  | succ k ih =>
    intro n h m h1 h2 h4
    simp only [scan, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [row_next W n hW] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · rcases h.1 with h' | h'
      · omega
      · exact h'
    · exact ih (n+1) h.2 m (by omega) (by omega) h4

/-- The comparisons certified by a successful scan of the ranks `a ≤ n ≤ b`. -/
lemma okC_of_scan (W B a b : ℕ) (hW : 0 < W) (hb : (totalPair b).1 < 2^W)
    (h : scan W B (b + 1 - a) a (rowPair W a).1 (rowPair W a).2 = true)
    (n c : ℕ) (hn : 4 ≤ n) (ha : a ≤ n) (hnb : n ≤ b) (hc : 2 ≤ c) (hc' : c + 2 ≤ n.choose 2) :
    okC n c (count n (c-2)) (count n c) (count n (c+2)) = true := by
  rw [rowPair_eq W a hW] at h
  rw [totalPair_eq] at hb
  have hbn : gf n (1 : ℕ) < 2^W := lt_of_le_of_lt (total_mono_le hnb) hb
  have := rowOK_sound W B n _ (scan_sound W B hW _ a h n ha (by omega) hn) c hc hc'
  simpa only [digit_row W n _ hbn] using this

end DukesInvolutionInversions
