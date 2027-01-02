import Conjectures.MatroidBasisMatching.Ordinary

/-!
# The additive inequality for thresholds at least two

The written `H_t(c)` is `F (c + 1) r t n`, the largest threshold family with threshold `t` and
cost `c`.  For thresholds `t i ≥ 2` and costs with `∑ c i ≤ q` the sum of the `H_{t i}(c i)` is at
most `max_{2 ≤ t ≤ r} H_t(q)` (`additive_bound` in `Covers.lean`).  This file treats thresholds
at least three.
-/

namespace MatroidBasisMatching

open Finset

/-- The number of `r`-sets whose `t`-th element is the vertex `i` (vertices are `0, 1, …`),
with `a = t - 1` and `b = r - t`. -/
def col (n a b i : ℕ) : ℕ := i.choose a * (n - 1 - i).choose b

theorem thrCount_eq_sum_col {n r t : ℕ} (ht : 1 ≤ t) (htr : t ≤ r) : ∀ m, m ≤ n →
    thrCount n m r t = ∑ i ∈ range m, col n (t - 1) (r - t) i := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [thrCount, range_zero, sum_empty]
    refine sum_eq_zero fun j hj => ?_
    rw [mem_Icc] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < j), zero_mul]
  | succ m ih =>
    intro hm
    rw [thrCount_succ_core hm ht htr, ih (by omega), sum_range_succ, col]

section Unimodal

lemma col_step {n a b i : ℕ} (hi : a ≤ i) (hn : i + 1 < n) :
    (col n a b (i + 1) : ℤ) * (((i : ℤ) + 1 - a) * (n - 1 - i)) =
      col n a b i * (((i : ℤ) + 1) * (n - 1 - i - b)) := by
  have h1 := Nat.choose_mul_succ_eq i a
  have h2 := Nat.choose_mul_succ_eq (n - 1 - (i + 1)) b
  rw [show n - 1 - (i + 1) + 1 = n - 1 - i by omega] at h2
  have h1' : (i.choose a : ℤ) * (i + 1) = (i + 1).choose a * ((i : ℤ) + 1 - a) := by
    have : ((i + 1 - a : ℕ) : ℤ) = (i : ℤ) + 1 - a := by omega
    rw [← this]; exact_mod_cast h1
  have h2' : ((n - 1 - (i + 1)).choose b : ℤ) * ((n : ℤ) - 1 - i) =
      (n - 1 - i).choose b * ((n : ℤ) - 1 - i - b) := by
    have e1 : ((n - 1 - i : ℕ) : ℤ) = (n : ℤ) - 1 - i := by omega
    rcases Nat.lt_or_ge (n - 1 - i) b with h | h
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    · have e2 : ((n - 1 - i - b : ℕ) : ℤ) = (n : ℤ) - 1 - i - b := by omega
      rw [← e2, ← e1]; exact_mod_cast h2
  rw [col, col]
  push_cast
  linear_combination (-((n - 1 - (i + 1)).choose b : ℤ) * (n - 1 - i)) * h1' +
    ((i.choose a : ℤ) * (i + 1)) * h2'

lemma col_up {n a b i : ℕ} (hn : i + 1 < n) (h : b * (i + 1) ≤ a * (n - 1 - i)) :
    col n a b i ≤ col n a b (i + 1) := by
  rcases Nat.lt_or_ge i a with hi | hi
  · rw [col, Nat.choose_eq_zero_of_lt hi, zero_mul]; exact Nat.zero_le _
  have hs := col_step (b := b) hi hn
  have e1 : ((n - 1 - i : ℕ) : ℤ) = (n : ℤ) - 1 - i := by omega
  have h' : (b : ℤ) * (i + 1) ≤ a * ((n : ℤ) - 1 - i) := by rw [← e1]; exact_mod_cast h
  have hpos : 0 < ((i : ℤ) + 1 - a) * (n - 1 - i) := mul_pos (by omega) (by omega)
  have h3 : ((i : ℤ) + 1 - a) * (n - 1 - i) ≤ ((i : ℤ) + 1) * (n - 1 - i - b) := by nlinarith
  have h4 : (col n a b i : ℤ) * (((i : ℤ) + 1 - a) * (n - 1 - i)) ≤
      col n a b (i + 1) * (((i : ℤ) + 1 - a) * (n - 1 - i)) := by
    rw [hs]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  exact_mod_cast le_of_mul_le_mul_right h4 hpos

lemma col_down {n a b i : ℕ} (hi : a ≤ i) (hn : i + 1 < n) (h : a * (n - 1 - i) ≤ b * (i + 1)) :
    col n a b (i + 1) ≤ col n a b i := by
  have hs := col_step (b := b) hi hn
  have e1 : ((n - 1 - i : ℕ) : ℤ) = (n : ℤ) - 1 - i := by omega
  have h' : (a : ℤ) * ((n : ℤ) - 1 - i) ≤ b * (i + 1) := by rw [← e1]; exact_mod_cast h
  have hpos : 0 < ((i : ℤ) + 1 - a) * (n - 1 - i) := mul_pos (by omega) (by omega)
  have h3 : ((i : ℤ) + 1) * (n - 1 - i - b) ≤ ((i : ℤ) + 1 - a) * (n - 1 - i) := by nlinarith
  have h4 : (col n a b (i + 1) : ℤ) * (((i : ℤ) + 1 - a) * (n - 1 - i)) ≤
      col n a b i * (((i : ℤ) + 1 - a) * (n - 1 - i)) := by
    rw [hs]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  exact_mod_cast le_of_mul_le_mul_right h4 hpos

/-- An upward step is preceded only by upward steps. -/
lemma col_mono_of_up {n a b k : ℕ} (hn : k + 1 < n) (h : b * (k + 1) ≤ a * (n - 1 - k)) :
    ∀ {i j}, i ≤ j → j ≤ k + 1 → col n a b i ≤ col n a b j := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j _ ih =>
    intro hj
    refine (ih (by omega)).trans (col_up (by omega) ?_)
    calc b * (j + 1) ≤ b * (k + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ a * (n - 1 - k) := h
      _ ≤ a * (n - 1 - j) := Nat.mul_le_mul_left _ (by omega)

/-- A downward step is followed only by downward steps. -/
lemma col_anti_of_down {n a b k : ℕ} (hk : a ≤ k) (h : a * (n - 1 - k) ≤ b * (k + 1)) :
    ∀ {i j}, k ≤ i → i ≤ j → j < n → col n a b j ≤ col n a b i := by
  intro i j hki hij
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j _ ih =>
    intro hj
    refine le_trans (col_down (by omega) hj ?_) (ih (by omega))
    calc a * (n - 1 - j) ≤ a * (n - 1 - k) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ b * (k + 1) := h
      _ ≤ b * (j + 1) := Nat.mul_le_mul_left _ (by omega)

lemma col_min {n a b i j k : ℕ} (hi : a ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hk : k < n) :
    min (col n a b i) (col n a b k) ≤ col n a b j := by
  rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
  · exact min_le_right _ _
  rcases le_total (b * (j + 1)) (a * (n - 1 - j)) with h | h
  · exact (min_le_left _ _).trans (col_mono_of_up (by omega) h hij (by omega))
  · exact (min_le_right _ _).trans (col_anti_of_down (by omega) h le_rfl hjk hk)

end Unimodal

section AtLeastThree

lemma tail_numeric {t u : ℝ} (ht : t = 3 ∨ 4 ≤ t) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    (1 + t / (t + 1) * (1 + (t - 2 * u) / (t + 2) * ((t + 3) / (3 * (1 + u))))) *
      (t + (t - 1) * u) ≤ t ^ 2 := by
  have ht3 : 3 ≤ t := by rcases ht with h | h <;> linarith
  have h1 : (t - 2 * u) / (t + 2) * ((t + 3) / (3 * (1 + u))) ≤
      2 * (t - 2 * u) / (5 * (1 + u)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (t - 2 * u) * (1 + u) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hpos : 0 < t + (t - 1) * u := by nlinarith
  have h2 : 1 + t / (t + 1) * (1 + (t - 2 * u) / (t + 2) * ((t + 3) / (3 * (1 + u)))) ≤
      1 + t / (t + 1) * (1 + 2 * (t - 2 * u) / (5 * (1 + u))) := by gcongr
  refine (mul_le_mul_of_nonneg_right h2 hpos.le).trans ?_
  rcases ht with rfl | h4
  · have e : 1 + (3 : ℝ) / (3 + 1) * (1 + 2 * (3 - 2 * u) / (5 * (1 + u))) =
        (53 + 23 * u) / (20 * (1 + u)) := by field_simp; ring
    rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · have h3 : 1 + t / (t + 1) * (1 + 2 * (t - 2 * u) / (5 * (1 + u))) ≤ t / (1 + u) := by
      have e : 1 + t / (t + 1) * (1 + 2 * (t - 2 * u) / (5 * (1 + u))) =
        (5 * (1 + u) * (t + 1) + t * (5 * (1 + u) + 2 * (t - 2 * u))) /
          (5 * (1 + u) * (t + 1)) := by field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 5 * (1 + u) * (t + 1) + t * (5 * (1 + u) + 2 * (t - 2 * u)) ≤ t * (5 * (t + 1)) := by
        nlinarith
      nlinarith
    calc _ ≤ t / (1 + u) * (t + (t - 1) * u) := mul_le_mul_of_nonneg_right h3 hpos.le
      _ ≤ t / (1 + u) * (t * (1 + u)) := by gcongr; nlinarith
      _ = t ^ 2 := by field_simp

lemma geom_tail {S : ℕ → ℝ} {ρ : ℝ}
    (hS : ∀ i, 0 ≤ S i) (h : ∀ i, S (i + 1) ≤ ρ * S i) (n : ℕ) :
    (∑ i ∈ range n, S i) * (1 - ρ) ≤ S 0 := by
  have key : (∑ i ∈ range n, S i) * (1 - ρ) ≤ S 0 - S n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; have := h n; nlinarith
  linarith [hS n]

/-- The whole threshold family compared with its members having exactly `t` core vertices. -/
lemma first_term_bound {n r t c : ℕ} (ht : 3 ≤ t) (htr : t ≤ r) (hc : 2 ≤ c)
    (hn : (c + 1) * r ≤ n + 1) :
    F (c + 1) r t n * ((c + 1) * t - 1) ≤
      c * t ^ 2 * (((c + 1) * t - 1).choose t * (n - ((c + 1) * t - 1)).choose (r - t)) := by
  set m := (c + 1) * t - 1 with hm
  set N := n - m with hN
  have hct : (c + 1) * t = c * t + t := by ring
  have hc2 : 2 * t ≤ c * t := Nat.mul_le_mul_right _ hc
  have hNr : (c + 1) * (r - t) ≤ N := by
    have : (c + 1) * t + (c + 1) * (r - t) = (c + 1) * r := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' htr]
    omega
  set u : ℝ := 1 / c with hu
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hcu : (c : ℝ) * u = 1 := by rw [hu]; field_simp
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu2 : u ≤ 1 / 2 := by
    rw [hu, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  let T : ℕ → ℝ := fun i => ((m.choose (t + i) * (if i ≤ r - t then N.choose (r - t - i) else 0) : ℕ) : ℝ)
  have hT0 : ∀ i, 0 ≤ T i := fun i => Nat.cast_nonneg _
  have hstep : ∀ i : ℕ, T (i + 1) * (t + i + 1) ≤ T i * (t - (i + 1) * u) := by
    intro i
    simp only [T]
    by_cases hi : i + 1 ≤ r - t
    swap
    · rw [ite_eq_right hi]
      simp only [mul_zero, Nat.cast_zero, zero_mul]
      by_cases hi' : i ≤ r - t
      swap
      · rw [ite_eq_right hi']; simp
      · rcases Nat.lt_or_ge m (t + i) with h | h
        · rw [Nat.choose_eq_zero_of_lt h]; simp
        · refine mul_nonneg (Nat.cast_nonneg _) ?_
          have h1 : (i : ℝ) + 1 ≤ c * t := by exact_mod_cast (by omega : i + 1 ≤ c * t)
          have := mul_le_mul_of_nonneg_right h1 hu0.le
          nlinarith
    rw [ite_eq_left hi, ite_eq_left (by omega)]
    rcases Nat.lt_or_ge m (t + i) with h | h
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : m < t + (i + 1))]; simp
    have e1 := Nat.choose_succ_right_eq m (t + i)
    obtain ⟨k, hk⟩ : ∃ k, r - t - i = k + 1 := ⟨r - t - i - 1, by omega⟩
    have e2 := Nat.choose_succ_right_eq N k
    rw [show r - t - (i + 1) = k by omega, hk, ← add_assoc t i 1]
    have e1' : (m.choose (t + i + 1) : ℝ) * (t + i + 1) = m.choose (t + i) * (c * t - 1 - i) := by
      have : ((m - (t + i) : ℕ) : ℝ) = c * t - 1 - i := by
        have h1 : m - (t + i) + (1 + i) = c * t := by omega
        have : ((m - (t + i) : ℕ) : ℝ) + (1 + i) = c * t := by exact_mod_cast h1
        linarith
      rw [← this]; exact_mod_cast e1
    have hkN : c * (k + 1) ≤ N - k := by
      have h1 : c * (k + 1) ≤ c * (r - t) := Nat.mul_le_mul_left _ (by omega)
      have : (c + 1) * (r - t) = c * (r - t) + (r - t) := by ring
      omega
    have e2' : (N.choose k : ℝ) * c ≤ N.choose (k + 1) := by
      have h1 : N.choose k * (c * (k + 1)) ≤ N.choose (k + 1) * (k + 1) := by
        rw [e2]; exact Nat.mul_le_mul_left _ hkN
      have h2 : N.choose k * c ≤ N.choose (k + 1) :=
        Nat.le_of_mul_le_mul_right (by rw [mul_assoc]; exact h1) (Nat.succ_pos k)
      exact_mod_cast h2
    have h3 : (0 : ℝ) ≤ c * t - 1 - i := by
      have : (i : ℝ) + 1 ≤ c * t := by exact_mod_cast (by omega : i + 1 ≤ c * t)
      linarith
    push_cast
    calc _ = ((m.choose (t + i + 1) : ℝ) * (t + i + 1)) * N.choose k := by ring
      _ = (m.choose (t + i) * (c * t - 1 - i)) * u * (N.choose k * c) := by
          rw [e1']; linear_combination
            (-(m.choose (t + i) : ℝ) * (c * t - 1 - i) * N.choose k) * hcu
      _ ≤ (m.choose (t + i) * (c * t - 1 - i)) * u * N.choose (k + 1) := by gcongr
      _ = _ := by linear_combination
                    ((m.choose (t + i) : ℝ) * N.choose (k + 1) * t) * hcu
  have hF : (F (c + 1) r t n : ℝ) = ∑ i ∈ range (r - t + 1), T i := by
    rw [F, thrCount, ← hm, ← hN, show Icc t r = Ico t (r + 1) by ext; simp,
      sum_Ico_eq_sum_range, show r + 1 - t = r - t + 1 by omega]
    push_cast
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    simp only [T]
    rw [ite_eq_left (by omega), show r - (t + i) = r - t - i by omega]; push_cast; rfl
  have s0 := hstep 0
  have s1 := hstep 1
  push_cast at s0 s1
  have r1 : T 1 ≤ t / (t + 1) * T 0 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have := mul_nonneg (hT0 0) hu0.le
    nlinarith
  have r2 : T 2 ≤ (t - 2 * u) / (t + 2) * T 1 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
  have rtail := geom_tail (S := fun i => T (i + 2)) (ρ := (t - 3 * u) / (t + 3))
    (fun i => hT0 _) (by
      intro i
      have h := hstep (i + 2)
      have hi : (0 : ℝ) ≤ i := by positivity
      push_cast at h
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      have h1 := hT0 (i + 2)
      have h2 := hT0 (i + 2 + 1)
      have h3 : T (i + 2) * (t - (i + 2 + 1) * u) ≤ T (i + 2) * (t - 3 * u) := by
        gcongr; linarith
      have h4 : T (i + 2 + 1) * (t + 3) ≤ T (i + 2 + 1) * (t + (i + 2) + 1) := by
        gcongr ?_ * ?_; linarith
      simp only [show i + 1 + 2 = i + 2 + 1 by omega]
      linarith) (r - t + 1)
  have e1ρ : 1 - ((t : ℝ) - 3 * u) / (t + 3) = 3 * (1 + u) / (t + 3) := by field_simp; ring
  rw [e1ρ] at rtail
  have rtail' : ∑ i ∈ range (r - t + 1), T (i + 2) ≤ (t + 3) / (3 * (1 + u)) * T 2 := by
    have h3 : (0 : ℝ) < 3 * (1 + u) := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h3]
    rw [mul_div_assoc', div_le_iff₀ (by linarith)] at rtail
    simp only [zero_add] at rtail
    linarith
  have hsum : ∑ i ∈ range (r - t + 1), T i ≤ T 0 + T 1 + ∑ i ∈ range (r - t + 1), T (i + 2) := by
    have h1 : ∑ i ∈ range (r - t + 1), T i ≤ ∑ i ∈ range (r - t + 1 + 2), T i :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun i _ _ => hT0 i
    have h2 : ∑ i ∈ range (r - t + 1 + 2), T i =
        ∑ i ∈ range (r - t + 1), T (i + 2) + T 1 + T 0 := by
      rw [sum_range_succ', sum_range_succ']
    linarith
  have hfinal : ∑ i ∈ range (r - t + 1), T i ≤
      (1 + t / (t + 1) * (1 + (t - 2 * u) / (t + 2) * ((t + 3) / (3 * (1 + u))))) * T 0 := by
    have p1 : 0 ≤ ((t : ℝ) - 2 * u) / (t + 2) := div_nonneg (by linarith) (by linarith)
    have p2 : 0 ≤ ((t : ℝ) + 3) / (3 * (1 + u)) := by positivity
    calc _ ≤ T 0 + T 1 + (t + 3) / (3 * (1 + u)) * T 2 := by linarith
      _ ≤ T 0 + T 1 + (t + 3) / (3 * (1 + u)) * ((t - 2 * u) / (t + 2) * T 1) := by gcongr
      _ = T 0 + (1 + (t - 2 * u) / (t + 2) * ((t + 3) / (3 * (1 + u)))) * T 1 := by ring
      _ ≤ T 0 + (1 + (t - 2 * u) / (t + 2) * ((t + 3) / (3 * (1 + u)))) *
            (t / (t + 1) * T 0) := by gcongr
      _ = _ := by ring
  have hnum := tail_numeric (t := (t : ℝ)) (u := u)
    (by rcases Nat.eq_or_lt_of_le ht with h | h
        · left; exact_mod_cast h.symm
        · right; exact_mod_cast h) hu0.le hu2
  have hmr : (m : ℝ) = c * (t + (t - 1) * u) := by
    have h1 : m + 1 = c * t + t := by omega
    have : (m : ℝ) + 1 = c * t + t := by exact_mod_cast h1
    linear_combination this - ((t : ℝ) - 1) * hcu
  have hT00 : T 0 = m.choose t * N.choose (r - t) := by simp [T]
  have hgoal : (F (c + 1) r t n : ℝ) * m ≤ c * t ^ 2 * (m.choose t * N.choose (r - t)) := by
    have hp : 0 ≤ (t : ℝ) + (t - 1) * u := by nlinarith
    rw [hF, hmr, ← hT00]
    calc _ ≤ ((1 + t / (t + 1) * (1 + (t - 2 * u) / (t + 2) * ((t + 3) / (3 * (1 + u))))) *
          T 0) * (c * (t + (t - 1) * u)) := by gcongr
      _ = c * T 0 * ((1 + t / (t + 1) * (1 + (t - 2 * u) / (t + 2) *
            ((t + 3) / (3 * (1 + u))))) * (t + (t - 1) * u)) := by ring
      _ ≤ c * T 0 * t ^ 2 := mul_le_mul_of_nonneg_left hnum (mul_nonneg (by positivity) (hT0 0))
      _ = _ := by ring
  exact_mod_cast hgoal

/-- **Thresholds at least three**: `H_t(c) / c` is nondecreasing, one step, cross-multiplied. -/
theorem H_ratio_step {n r t c : ℕ} (ht : 3 ≤ t) (htr : t ≤ r) (hc : 2 ≤ c)
    (hn : (c + 1) * r ≤ n + 1) : c * F c r t n ≤ (c - 1) * F (c + 1) r t n := by
  have hct : (c + 1) * t = c * t + t := by ring
  have hc2 : 2 * t ≤ c * t := Nat.mul_le_mul_right _ hc
  have hmn := F_core_le htr hn
  have hfb := first_term_bound ht htr hc hn
  set m := (c + 1) * t - 1 with hm
  have hm0 : c * t - 1 + t = m := by omega
  set φ := col n (t - 1) (r - t) with hφ
  have hH : F (c + 1) r t n = ∑ i ∈ range m, φ i := by
    rw [F]; exact thrCount_eq_sum_col (by omega) htr m hmn
  have hH0 : F c r t n = ∑ i ∈ range (c * t - 1), φ i := by
    rw [F]; exact thrCount_eq_sum_col (by omega) htr _ (by omega)
  have hsplit : F (c + 1) r t n = F c r t n + ∑ i ∈ Ico (c * t - 1) m, φ i := by
    rw [hH, hH0, sum_range_add_sum_Ico _ (by omega)]
  have hcard : #(Ico (c * t - 1) m) = t := by rw [Nat.card_Ico]; omega
  have block_ge : ∀ x, (∀ i ∈ Ico (c * t - 1) m, x ≤ φ i) → t * x ≤ ∑ i ∈ Ico (c * t - 1) m, φ i := by
    intro x hx
    have := card_nsmul_le_sum _ φ x hx
    rwa [hcard, smul_eq_mul] at this
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  suffices h : F (d + 1) r t n ≤ d * ∑ i ∈ Ico ((d + 1) * t - 1) m, φ i by
    rw [hsplit]; nlinarith
  have hdt : (d + 1) * t = d * t + t := by ring
  have early : (∀ i < (d + 1) * t - 1, φ i ≤ φ ((d + 1) * t - 1)) →
      (∀ i ∈ Ico ((d + 1) * t - 1) m, φ ((d + 1) * t - 1) ≤ φ i) →
      F (d + 1) r t n ≤ d * ∑ i ∈ Ico ((d + 1) * t - 1) m, φ i := by
    intro h1 h2
    have h3 := block_ge _ h2
    have h4 : F (d + 1) r t n ≤ (d * t) * φ ((d + 1) * t - 1) := by
      rw [hH0, ← sum_range_add_sum_Ico _ (show t - 1 ≤ (d + 1) * t - 1 by omega)]
      rw [sum_eq_zero (s := range (t - 1)), zero_add]
      · have := sum_le_card_nsmul (Ico (t - 1) ((d + 1) * t - 1)) φ _
          fun i hi => h1 i (mem_Ico.1 hi).2
        rwa [Nat.card_Ico, show (d + 1) * t - 1 - (t - 1) = d * t by omega, smul_eq_mul] at this
      · intro i hi
        rw [mem_range] at hi
        rw [hφ, col, Nat.choose_eq_zero_of_lt hi, zero_mul]
    calc _ ≤ (d * t) * φ ((d + 1) * t - 1) := h4
      _ = d * (t * φ ((d + 1) * t - 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3
  have late : (∀ i ∈ Ico ((d + 1) * t - 1) m, φ (m - 1) ≤ φ i) →
      F (d + 1) r t n ≤ d * ∑ i ∈ Ico ((d + 1) * t - 1) m, φ i := by
    intro h1
    have h2 := block_ge _ h1
    have e : φ (m - 1) * m = t * (m.choose t * (n - m).choose (r - t)) := by
      have := Nat.add_one_mul_choose_eq (m - 1) (t - 1)
      rw [show m - 1 + 1 = m by omega, show t - 1 + 1 = t by omega] at this
      rw [hφ, col, show n - 1 - (m - 1) = n - m by omega]
      calc _ = (m * (m - 1).choose (t - 1)) * (n - m).choose (r - t) := by ring
        _ = _ := by rw [this]; ring
    have h3 : F (d + 1 + 1) r t n ≤ (d + 1) * (t * φ (m - 1)) := by
      refine Nat.le_of_mul_le_mul_right (c := m) (hfb.trans (le_of_eq ?_)) (by omega)
      calc _ = (d + 1) * t * (t * (m.choose t * (n - m).choose (r - t))) := by ring
        _ = _ := by rw [← e]; ring
    have h4 := Nat.mul_le_mul_left (d + 1) h2
    rw [hsplit] at h3
    nlinarith
  have hm1 : m - 1 < n := by omega
  rcases le_total ((r - t) * ((d + 1) * t - 1 + 1)) ((t - 1) * (n - 1 - ((d + 1) * t - 1)))
    with hup | hdown
  · have h1 : ∀ i < (d + 1) * t - 1, φ i ≤ φ ((d + 1) * t - 1) := fun i hi =>
      col_mono_of_up (by omega) hup hi.le (by omega)
    rcases le_total (φ ((d + 1) * t - 1)) (φ (m - 1)) with h | h
    · refine early h1 fun i hi => ?_
      rw [mem_Ico] at hi
      have := col_min (n := n) (a := t - 1) (b := r - t) (i := (d + 1) * t - 1) (j := i)
        (k := m - 1) (by omega) hi.1 (by omega) hm1
      rwa [← hφ, min_eq_left h] at this
    · refine late fun i hi => ?_
      rw [mem_Ico] at hi
      have := col_min (n := n) (a := t - 1) (b := r - t) (i := (d + 1) * t - 1) (j := i)
        (k := m - 1) (by omega) hi.1 (by omega) hm1
      rwa [← hφ, min_eq_right h] at this
  · refine late fun i hi => ?_
    rw [mem_Ico] at hi
    exact col_anti_of_down (by omega) hdown hi.1 (by omega) hm1

/-- **Thresholds at least three**: `H_t(c) / c ≤ H_t(q) / q` for `1 ≤ c ≤ q`. -/
theorem H_ratio_mono {n r t c q : ℕ} (ht : 3 ≤ t) (htr : t ≤ r) (hc : 1 ≤ c) (hcq : c ≤ q)
    (hn : (q + 1) * r ≤ n + 1) : q * F (c + 1) r t n ≤ c * F (q + 1) r t n := by
  induction q, hcq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hq ih =>
    have h1 := ih (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
    have h2 := H_ratio_step (c := q + 1) ht htr (by omega) hn
    simp only [Nat.add_sub_cancel] at h2
    refine Nat.le_of_mul_le_mul_left (c := q) ?_ (by omega)
    calc q * ((q + 1) * F (c + 1) r t n) = (q + 1) * (q * F (c + 1) r t n) := by ring
      _ ≤ (q + 1) * (c * F (q + 1) r t n) := Nat.mul_le_mul_left _ h1
      _ = c * ((q + 1) * F (q + 1) r t n) := by ring
      _ ≤ c * (q * F (q + 1 + 1) r t n) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring

end AtLeastThree

end MatroidBasisMatching
