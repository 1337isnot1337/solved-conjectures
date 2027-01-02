import Conjectures.DukesInvolutionInversions.Coefficients

/-!
# The first sixty places (written proof, `LEFT.md`, "The first 60 places")

For `n ≥ 4096` and `2 ≤ i ≤ 60` the step-two inequality at `i` is strict (`strict_left`).

With `B n m = (n-m).choose m`, the number of matchings of size `m` on a path with `n`
vertices, the recurrence gives `B n j ≤ count n j` (`B_le_count`) and
`count n j ≤ Q n j = ∑_m B n m * comp j m` (`count_le_Q`), where `comp j m` counts the
compositions of `j` into `m` odd parts (the digits without their upper caps).  For
`n ≥ 4096` and `m ≤ j ≤ 62`, `62^(j-m) B n m ≤ B n j` (`pow_mul_B_le`), so
`Q n j * 62^j ≤ B n j * T j` with `T j = ∑_m comp j m * 62^m`.  The ratio bound
`B n (i-2) B n (i+2) (i+1)(i+2) ≤ B n i ^ 2 i (i-1)` (`B_ratio`) and a kernel check of
`T (i-2) T (i+2) i (i-1) < 62^(2i) (i+1)(i+2)` for `2 ≤ i ≤ 60` finish the proof.  This
replaces the written bound `a_{n,j} ≤ 1.017 B_j` (via `exp`) by the exact numbers `T j`.
-/

namespace DukesInvolutionInversions

open Finset

/-- The number of matchings of size `m` on a path with `n` vertices. -/
def B (n m : ℕ) : ℕ := (n - m).choose m

lemma B_pascal (n m : ℕ) : B (n+2) (m+1) = B (n+1) (m+1) + B n m := by
  unfold B
  rcases le_or_gt m n with h | h
  · rw [show n + 2 - (m+1) = (n - m) + 1 by omega, show n + 1 - (m+1) = n - m by omega,
      Nat.choose_succ_succ', add_comm]
  · rw [show n + 2 - (m+1) = 0 by omega, show n + 1 - (m+1) = 0 by omega,
      show n - m = 0 by omega]
    simp [Nat.choose_eq_zero_of_lt (show 0 < m by omega)]

lemma B_zero_right (n : ℕ) : B n 0 = 1 := by simp [B]

/-- Lower bound: all digits equal to one. -/
lemma B_le_count (n j : ℕ) : B n j ≤ count n j := by
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    rcases j with _ | m
    · rw [B_zero_right, count_zero]
    match n, ih with
    | 0, _ => simp [B]
    | 1, _ => simp [B]
    | n+2, ih =>
      rw [B_pascal, count_rec, sum_range_succ']
      have h1 := ih (n+1) (by omega) (m+1)
      have h2 := ih n (by omega) m
      simp only [show 2*0+1 ≤ m+1 by omega, ite_true, show m + 1 - (2*0+1) = m by omega]
      omega

/-- The number of compositions of `j` into `m` odd parts. -/
def comp : ℕ → ℕ → ℕ
  | j, 0 => if j = 0 then 1 else 0
  | j, m+1 => ∑ h ∈ range j, if 2*h+1 ≤ j then comp (j - (2*h+1)) m else 0

lemma comp_eq_zero : ∀ m j, j < m → comp j m = 0 := by
  intro m
  induction m with
  | zero => intro j h; omega
  | succ m ih =>
    intro j h
    simp only [comp]
    refine sum_eq_zero fun h' _ => ?_
    split_ifs with hh
    · exact ih _ (by omega)
    · rfl

/-- `∑_{m ≤ j} g m * comp j m`. -/
def wsum (g : ℕ → ℕ) (j : ℕ) : ℕ := ∑ m ∈ range (j+1), g m * comp j m

lemma wsum_ext (g : ℕ → ℕ) (j M : ℕ) (hM : j < M) :
    ∑ m ∈ range M, g m * comp j m = wsum g j := by
  unfold wsum
  symm
  refine sum_subset (range_subset_range.mpr (by omega)) fun m hm hm' => ?_
  rw [comp_eq_zero m j (by simp at hm'; omega), mul_zero]

/-- Splitting off the first odd part. -/
lemma sum_comp_succ (g : ℕ → ℕ) (j : ℕ) :
    ∑ m ∈ range j, g m * comp j (m+1) =
      ∑ h ∈ range j, if 2*h+1 ≤ j then wsum g (j - (2*h+1)) else 0 := by
  simp only [comp, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  split_ifs with hh
  · exact wsum_ext g _ j (by omega)
  · simp

/-- The bound from uncapped digits. -/
def Q (n j : ℕ) : ℕ := wsum (B n) j

lemma Q_rec (n j : ℕ) :
    Q (n+2) j = Q (n+1) j + ∑ h ∈ range j, if 2*h+1 ≤ j then Q n (j - (2*h+1)) else 0 := by
  unfold Q
  rw [wsum, wsum, sum_range_succ', sum_range_succ', ← sum_comp_succ]
  simp only [B_pascal, B_zero_right, add_mul, sum_add_distrib]
  ring

lemma sum_range_ite_le (f : ℕ → ℕ) (N j : ℕ) :
    ∑ r ∈ range N, (if 2*r+1 ≤ j then f (j - (2*r+1)) else 0) ≤
      ∑ r ∈ range j, (if 2*r+1 ≤ j then f (j - (2*r+1)) else 0) := by
  calc ∑ r ∈ range N, (if 2*r+1 ≤ j then f (j - (2*r+1)) else 0)
      ≤ ∑ r ∈ range (N + j), (if 2*r+1 ≤ j then f (j - (2*r+1)) else 0) :=
        sum_le_sum_of_subset (range_subset_range.mpr (by omega))
    _ = _ := by
        symm
        refine sum_subset (range_subset_range.mpr (by omega)) fun r hr hr' => ?_
        simp only [mem_range] at hr'
        rw [ite_eq_right_iff]; intro h; omega

lemma count_le_Q (n j : ℕ) : count n j ≤ Q n j := by
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    rcases j with _ | m
    · rw [count_zero, Q, wsum]; simp [comp, B]
    match n, ih with
    | 0, _ => simp [count_zero_n]
    | 1, _ => simp [count_one_n]
    | n+2, ih =>
      rw [count_rec, Q_rec]
      refine Nat.add_le_add (ih (n+1) (by omega) _) ?_
      refine le_trans (sum_le_sum fun r _ => ?_) (sum_range_ite_le (Q n) (n+1) (m+1))
      split_ifs
      · exact ih n (by omega) _
      · exact le_rfl

/-! ### Ratios of matching numbers -/

lemma B_step (n k : ℕ) (hk : 2*k+2 ≤ n) :
    B n k * ((n-2*k-1)*(n-2*k)) = B n (k+1) * ((n-k)*(k+1)) := by
  unfold B
  obtain ⟨b, hb⟩ : ∃ b, n - k = b + 1 := ⟨n-k-1, by omega⟩
  have hb' : n - (k+1) = b := by omega
  rw [hb, hb', show n - 2*k - 1 = b - k by omega, show n - 2*k = b + 1 - k by omega]
  have e1 := Nat.choose_succ_right_eq b k
  have e2 := Nat.choose_mul_succ_eq b k
  calc (b+1).choose k * ((b-k)*(b+1-k)) = ((b+1).choose k * (b+1-k)) * (b-k) := by ring
    _ = (b.choose k * (b+1)) * (b-k) := by rw [e2]
    _ = (b.choose k * (b-k)) * (b+1) := by ring
    _ = (b.choose (k+1) * (k+1)) * (b+1) := by rw [e1]
    _ = _ := by ring

/-- `B_step` with `n = 2k + 2 + c`. -/
lemma B_step' (k c : ℕ) :
    B (2*k+2+c) k * ((c+1)*(c+2)) = B (2*k+2+c) (k+1) * ((k+2+c)*(k+1)) := by
  have := B_step (2*k+2+c) k (by omega)
  rwa [show 2*k+2+c-2*k-1 = c+1 by omega, show 2*k+2+c-2*k = c+2 by omega,
    show 2*k+2+c-k = k+2+c by omega] at this

lemma B_pos (n m : ℕ) (h : 2*m ≤ n) : 0 < B n m := Nat.choose_pos (by omega)

lemma B_ratio_62 (n k : ℕ) (hn : 4096 ≤ n) (hk : k ≤ 61) : 62 * B n k ≤ B n (k+1) := by
  obtain ⟨c, rfl⟩ : ∃ c, n = 2*k + 2 + c := ⟨n - 2*k - 2, by omega⟩
  have hs := B_step' k c
  have hc : 3971 ≤ c := by omega
  have hD : 0 < (c+1)*(c+2) := by positivity
  have key : 62 * ((k+2+c)*(k+1)) ≤ (c+1)*(c+2) := by nlinarith
  refine le_of_mul_le_mul_right ?_ hD
  calc 62 * B (2*k+2+c) k * ((c+1)*(c+2)) = 62 * (B (2*k+2+c) (k+1) * ((k+2+c)*(k+1))) := by
        rw [← hs]; ring
    _ ≤ B (2*k+2+c) (k+1) * ((c+1)*(c+2)) := by nlinarith

lemma pow_mul_B_le (n : ℕ) (hn : 4096 ≤ n) (m : ℕ) : ∀ j, m ≤ j → j ≤ 62 →
    62^(j-m) * B n m ≤ B n j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; simp
  | succ j hmj ih =>
    intro hj
    have := B_ratio_62 n j hn (by omega)
    rw [show j + 1 - m = (j - m) + 1 by omega, pow_succ]
    nlinarith [ih (by omega)]

/-- `T j = ∑_m comp j m * 62^m`. -/
def T (j : ℕ) : ℕ := wsum (fun m => 62^m) j

lemma Q_mul_le (n j : ℕ) (hn : 4096 ≤ n) (hj : j ≤ 62) : Q n j * 62^j ≤ B n j * T j := by
  unfold Q T wsum
  rw [sum_mul, mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hm := mem_range.mp hm
  have := pow_mul_B_le n hn m j (by omega) hj
  have e : (62:ℕ)^j = 62^(j-m) * 62^m := by rw [← pow_add]; congr 1; omega
  rw [e]
  calc B n m * comp j m * (62^(j-m) * 62^m) = (62^(j-m) * B n m) * (comp j m * 62^m) := by ring
    _ ≤ B n j * (comp j m * 62^m) := Nat.mul_le_mul_right _ this
    _ = _ := by ring

/-- `O j = ∑_h T (j - (2h+1))`, so that `T j = [j = 0] + 62 O j`. -/
def O (j : ℕ) : ℕ := ∑ h ∈ range j, if 2*h+1 ≤ j then T (j - (2*h+1)) else 0

lemma T_eq (j : ℕ) : T j = (if j = 0 then 1 else 0) + 62 * O j := by
  have h := sum_comp_succ (fun m => 62^m) j
  have e : ∑ m ∈ range j, 62^(m+1) * comp j (m+1) = 62 * ∑ m ∈ range j, 62^m * comp j (m+1) := by
    rw [mul_sum]; refine sum_congr rfl fun m _ => by ring
  rw [show T j = wsum (fun m => 62^m) j from rfl, wsum, sum_range_succ', e, h]
  rw [show comp j 0 = if j = 0 then 1 else 0 from rfl, pow_zero, one_mul, add_comm]
  rfl

lemma O_succ_succ (j : ℕ) : O (j+2) = T (j+1) + O j := by
  unfold O
  rw [sum_range_succ' _ (j+1), sum_range_succ _ j]
  have h0 : (if 2*0+1 ≤ j+2 then T (j + 2 - (2*0+1)) else 0) = T (j+1) := by
    split_ifs <;> first | rfl | (exfalso; omega)
  have hj : (if 2*(j+1)+1 ≤ j+2 then T (j + 2 - (2*(j+1)+1)) else 0) = 0 := by
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [h0, hj, add_zero, add_comm]
  congr 1
  refine sum_congr rfl fun h _ => ?_
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- `(T j, T (j+1), O j, O (j+1))` by the two-term recurrence. -/
def TO : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 62, 0, 1)
  | j+1 =>
    let t := TO j
    (t.2.1, 62 * (t.2.1 + t.2.2.1), t.2.2.2, t.2.1 + t.2.2.1)

lemma O_zero : O 0 = 0 := by simp [O]
lemma T_zero : T 0 = 1 := by rw [T_eq, O_zero]; simp
lemma O_one : O 1 = 1 := by simp [O, T_zero]

lemma TO_eq (j : ℕ) : TO j = (T j, T (j+1), O j, O (j+1)) := by
  induction j with
  | zero => rw [TO, T_eq 1, O_one, T_zero, O_zero]; rfl
  | succ j ih =>
    rw [TO, ih]
    simp only [Prod.mk.injEq, true_and]
    rw [T_eq (j+2), O_succ_succ]
    simp

lemma left_check : ∀ p ∈ List.range 59,
    (TO p).1 * (TO (p+4)).1 * ((p+2)*(p+1)) < 62^(2*p+4) * ((p+3)*(p+4)) := by
  decide +kernel

/-- `B (i-2) B (i+2) (i+1)(i+2) ≤ B i ^ 2 i (i-1)`, written with `p = i - 2`. -/
lemma B_ratio (n p : ℕ) (hn : 2*p + 8 ≤ n) :
    B n p * B n (p+4) * ((p+3)*(p+4)) ≤ B n (p+2) ^ 2 * ((p+2)*(p+1)) := by
  obtain ⟨c, rfl⟩ : ∃ c, n = 2*p + 8 + c := ⟨n - 2*p - 8, by omega⟩
  have I1 := B_step' p (c+6)
  have I2 := B_step' (p+1) (c+4)
  have I3 := B_step' (p+2) (c+2)
  have I4 := B_step' (p+3) c
  rw [show 2*p+2+(c+6) = 2*p+8+c by ring] at I1
  rw [show 2*(p+1)+2+(c+4) = 2*p+8+c by ring] at I2
  rw [show 2*(p+2)+2+(c+2) = 2*p+8+c by ring] at I3
  rw [show 2*(p+3)+2+c = 2*p+8+c by ring] at I4
  rw [show c+6+1 = c+7 by ring, show c+6+2 = c+8 by ring, show p+2+(c+6) = p+8+c by ring] at I1
  rw [show c+4+1 = c+5 by ring, show c+4+2 = c+6 by ring, show p+1+2+(c+4) = p+7+c by ring,
    show p+1+1 = p+2 by ring] at I2
  rw [show c+2+1 = c+3 by ring, show c+2+2 = c+4 by ring, show p+2+2+(c+2) = p+6+c by ring,
    show p+2+1 = p+3 by ring] at I3
  rw [show p+3+2+c = p+5+c by ring, show p+3+1 = p+4 by ring] at I4
  set b0 := B (2*p+8+c) p
  set b1 := B (2*p+8+c) (p+1)
  set b2 := B (2*p+8+c) (p+2)
  set b3 := B (2*p+8+c) (p+3)
  set b4 := B (2*p+8+c) (p+4)
  -- the two products of ratios
  have L : b0 * ((c+7)*(c+8)) * ((c+5)*(c+6)) = b2 * ((p+8+c)*(p+1)) * ((p+7+c)*(p+2)) := by
    calc b0 * ((c+7)*(c+8)) * ((c+5)*(c+6)) = b1 * ((p+8+c)*(p+1)) * ((c+5)*(c+6)) := by rw [I1]
      _ = b1 * ((c+5)*(c+6)) * ((p+8+c)*(p+1)) := by ring
      _ = b2 * ((p+7+c)*(p+2)) * ((p+8+c)*(p+1)) := by rw [I2]
      _ = _ := by ring
  have R : b2 * ((c+3)*(c+4)) * ((c+1)*(c+2)) = b4 * ((p+6+c)*(p+3)) * ((p+5+c)*(p+4)) := by
    calc b2 * ((c+3)*(c+4)) * ((c+1)*(c+2)) = b3 * ((p+6+c)*(p+3)) * ((c+1)*(c+2)) := by
          rw [I3]
      _ = b3 * ((c+1)*(c+2)) * ((p+6+c)*(p+3)) := by ring
      _ = b4 * ((p+5+c)*(p+4)) * ((p+6+c)*(p+3)) := by rw [I4]
      _ = _ := by ring
  -- the comparison of the polynomial factors
  have f1 : (p+8+c) * ((c+3)*(c+4)) ≤ (p+6+c) * ((c+7)*(c+8)) := by nlinarith
  have f2 : (p+7+c) * ((c+1)*(c+2)) ≤ (p+5+c) * ((c+5)*(c+6)) := by nlinarith
  have X0 : 0 < ((c+7)*(c+8)) * ((c+5)*(c+6)) * ((p+6+c)*(p+5+c)) := by positivity
  refine le_of_mul_le_mul_right ?_ X0
  have hL : b0 * b4 * ((p+3)*(p+4)) * (((c+7)*(c+8)) * ((c+5)*(c+6)) * ((p+6+c)*(p+5+c))) =
      b2 * b2 * ((p+1)*(p+2)) * ((p+8+c)*(p+7+c)*((c+3)*(c+4))*((c+1)*(c+2))) := by
    have : b0 * ((c+7)*(c+8)) * ((c+5)*(c+6)) * (b4 * ((p+6+c)*(p+3)) * ((p+5+c)*(p+4))) =
        b2 * ((p+8+c)*(p+1)) * ((p+7+c)*(p+2)) * (b2 * ((c+3)*(c+4)) * ((c+1)*(c+2))) := by
      rw [L, R]
    calc b0 * b4 * ((p+3)*(p+4)) * (((c+7)*(c+8)) * ((c+5)*(c+6)) * ((p+6+c)*(p+5+c)))
        = b0 * ((c+7)*(c+8)) * ((c+5)*(c+6)) * (b4 * ((p+6+c)*(p+3)) * ((p+5+c)*(p+4))) := by
          ring
      _ = b2 * ((p+8+c)*(p+1)) * ((p+7+c)*(p+2)) * (b2 * ((c+3)*(c+4)) * ((c+1)*(c+2))) := this
      _ = _ := by ring
  rw [hL]
  have hf : ((p+8+c)*(p+7+c)*((c+3)*(c+4))*((c+1)*(c+2))) ≤
      ((c+7)*(c+8)) * ((c+5)*(c+6)) * ((p+6+c)*(p+5+c)) := by
    calc ((p+8+c)*(p+7+c)*((c+3)*(c+4))*((c+1)*(c+2)))
        = ((p+8+c) * ((c+3)*(c+4))) * ((p+7+c) * ((c+1)*(c+2))) := by ring
      _ ≤ ((p+6+c) * ((c+7)*(c+8))) * ((p+5+c) * ((c+5)*(c+6))) := Nat.mul_le_mul f1 f2
      _ = _ := by ring
  calc b2 * b2 * ((p+1)*(p+2)) * ((p+8+c)*(p+7+c)*((c+3)*(c+4))*((c+1)*(c+2)))
      ≤ b2 * b2 * ((p+1)*(p+2)) *
          (((c+7)*(c+8)) * ((c+5)*(c+6)) * ((p+6+c)*(p+5+c))) := Nat.mul_le_mul_left _ hf
    _ = _ := by ring

/-- Written proof, `LEFT.md`, "The first 60 places": for `n ≥ 4096` and `2 ≤ i ≤ 60` the
step-two inequality at `i` is strict. -/
theorem strict_left (n i : ℕ) (hn : 4096 ≤ n) (hi : 2 ≤ i) (hi' : i ≤ 60) :
    count n (i-2) * count n (i+2) < count n i ^ 2 := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 2 := ⟨i-2, by omega⟩
  simp only [show p + 2 - 2 = p by omega, show p + 2 + 2 = p + 4 by omega]
  have hp : p < 59 := by omega
  have hc := left_check p (List.mem_range.mpr hp)
  rw [TO_eq, TO_eq] at hc
  simp only at hc
  have q0 := Q_mul_le n p hn (by omega)
  have q4 := Q_mul_le n (p+4) hn (by omega)
  have c0 := count_le_Q n p
  have c4 := count_le_Q n (p+4)
  have hB := B_ratio n p (by omega)
  have hb2 : 0 < B n (p+2) := B_pos n _ (by omega)
  have l2 := B_le_count n (p+2)
  set K : ℕ := 62^(2*p+4)
  have hK : 62^p * 62^(p+4) = K := by rw [← pow_add]; congr 1; ring
  -- count product times K
  have s1 : count n p * count n (p+4) * K ≤ B n p * T p * (B n (p+4) * T (p+4)) := by
    rw [← hK]
    calc count n p * count n (p+4) * (62^p * 62^(p+4))
        = (count n p * 62^p) * (count n (p+4) * 62^(p+4)) := by ring
      _ ≤ (Q n p * 62^p) * (Q n (p+4) * 62^(p+4)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ c0) (Nat.mul_le_mul_right _ c4)
      _ ≤ _ := Nat.mul_le_mul q0 q4
  have s2 : count n p * count n (p+4) * K * ((p+3)*(p+4)) <
      B n (p+2) ^ 2 * K * ((p+3)*(p+4)) := by
    calc count n p * count n (p+4) * K * ((p+3)*(p+4))
        ≤ B n p * T p * (B n (p+4) * T (p+4)) * ((p+3)*(p+4)) := Nat.mul_le_mul_right _ s1
      _ = (B n p * B n (p+4) * ((p+3)*(p+4))) * (T p * T (p+4)) := by ring
      _ ≤ (B n (p+2) ^ 2 * ((p+2)*(p+1))) * (T p * T (p+4)) := Nat.mul_le_mul_right _ hB
      _ = B n (p+2) ^ 2 * (T p * T (p+4) * ((p+2)*(p+1))) := by ring
      _ < B n (p+2) ^ 2 * (K * ((p+3)*(p+4))) :=
          Nat.mul_lt_mul_of_pos_left hc (by positivity)
      _ = _ := by ring
  have s3 : count n p * count n (p+4) < B n (p+2) ^ 2 := by
    have hpos : 0 < K * ((p+3)*(p+4)) := by positivity
    have : count n p * count n (p+4) * (K * ((p+3)*(p+4))) <
        B n (p+2) ^ 2 * (K * ((p+3)*(p+4))) := by
      simpa only [mul_assoc] using s2
    exact lt_of_mul_lt_mul_right this (Nat.zero_le _)
  exact lt_of_lt_of_le s3 (Nat.pow_le_pow_left l2 2)

end DukesInvolutionInversions
