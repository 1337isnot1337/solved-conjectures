import Conjectures.Erdos954RosenSequence.Prefix

/-!
# Rosen's greedy pair count is at most five fourths of its argument

Rosen's sequence starts with `0, 1`. Whenever fewer than `n` pairs of the terms so far have sum
at most `n`, the first such `n` is appended. Pairs are unordered, a term may be paired with
itself, and `(0, 0)` is left out. `R n` counts the pairs in the infinite sequence with sum at most
`n`. Erdős problem 954 asks whether `R n - n` is `O(n ^ (1 / 4 + ε))` for every `ε > 0`.

This module proves the partial result of `results/erdos-954-rosen-sequence`.

* `rosen_five_fourths`: `n ≤ R n ≤ (5 / 4) n` for every natural number `n`.
* `R_le`: `R n ≤ 1.247 n + 3 √n` for every natural number `n`.
* `limsup_R_div_le`: `limsup R n / n ≤ 1.247`.

It does not settle whether `R n / n` tends to `1`, or the fourth-root estimate.
-/

namespace Erdos954RosenSequence

open Finset MeasureTheory intervalIntegral

/-! ### The last rows -/

/-- The polynomial that bounds the excess of the last rows. -/
noncomputable def φ (v : ℝ) : ℝ :=
  193 / 100 * (1 + v ^ 2 / 2 - v ^ 4 / 12) - √2 * v - 13 / 10

/-- `ψ = -φ'`. -/
noncomputable def ψ (v : ℝ) : ℝ := √2 - 193 / 100 * (v - v ^ 3 / 3)

theorem integral_ψ (v : ℝ) : ∫ t in v..1, ψ t = φ v - φ 1 := by
  have h : ∀ x ∈ Set.uIcc v 1, HasDerivAt (fun t => -φ t) (ψ x) x := fun x _ => by
    have h1 := ((((hasDerivAt_pow 2 x).div_const 2).const_add 1).sub
      ((hasDerivAt_pow 4 x).div_const 12)).const_mul (193 / 100)
    have h2 := ((h1.sub ((hasDerivAt_id x).const_mul √2)).sub_const (13 / 10)).neg
    refine h2.congr_deriv ?_
    simp only [ψ]; push_cast; ring
  rw [integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by unfold ψ; fun_prop) _ _)]
  ring

theorem integral_linear_ψ (r : ℝ) : ∫ t in 0..1, (r * t + 1) * ψ t =
    r * (√2 / 2 - 193 / 100 * (4 / 15)) + (√2 - 193 / 100 * (5 / 12)) := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ =>
      r * (√2 / 2 * t ^ 2 - 193 / 100 * (t ^ 3 / 3 - t ^ 5 / 15)) +
        (√2 * t - 193 / 100 * (t ^ 2 / 2 - t ^ 4 / 12))) ((r * x + 1) * ψ x) x := fun x _ => by
    have h1 := (((hasDerivAt_pow 2 x).const_mul (√2 / 2)).sub
      ((((hasDerivAt_pow 3 x).div_const 3).sub
        ((hasDerivAt_pow 5 x).div_const 15)).const_mul (193 / 100))).const_mul r
    have h2 := ((hasDerivAt_id x).const_mul √2).sub
      ((((hasDerivAt_pow 2 x).div_const 2).sub
        ((hasDerivAt_pow 4 x).div_const 12)).const_mul (193 / 100))
    refine (h1.add h2).congr_deriv ?_
    simp only [ψ]; push_cast; ring
  rw [integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by unfold ψ; fun_prop) _ _)]
  ring

theorem sqrt_two_bounds : 1.4142 < √2 ∧ √2 < 1.4143 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

theorem ψ_nonneg {v : ℝ} (h0 : 0 ≤ v) : 0 ≤ ψ v := by
  have := sqrt_two_bounds.1
  have h3 : v - v ^ 3 / 3 ≤ 2 / 3 := by
    nlinarith [mul_nonneg (sq_nonneg (1 - v)) (show 0 ≤ v + 2 by linarith)]
  unfold ψ
  linarith

/-- Summing `φ` over points whose counting function is at most `L (r v + 1)`. -/
theorem sum_φ_le {ι : Type*} (S : Finset ι) (v : ι → ℝ) {r : ℝ}
    (h0 : ∀ i ∈ S, 0 ≤ v i) (h1 : ∀ i ∈ S, v i ≤ 1) (hS : (#S : ℝ) ≤ 13 / 10 * r)
    (hM : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (#{i ∈ S | v i ≤ t} : ℝ) ≤ 13 / 10 * (r * t + 1)) :
    ∑ i ∈ S, φ (v i) ≤ 13 / 10 * (r * (193 / 100 * (23 / 20) - √2 / 2 - 13 / 10) +
      (√2 - 193 / 100 * (5 / 12))) := by
  have hψ : IntervalIntegrable ψ volume 0 1 :=
    Continuous.intervalIntegrable (by unfold ψ; fun_prop) _ _
  have hc := fun i (hi : i ∈ S) => integral_cut (h0 i hi) (h1 i hi) hψ
  have e : ∑ i ∈ S, φ (v i) = #S * φ 1 +
      ∫ t in 0..1, ∑ i ∈ S, (if v i ≤ t then ψ t else 0) := by
    rw [integral_finsetSum fun i hi => (hc i hi).1, ← nsmul_eq_mul, ← sum_const,
      ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [(hc i hi).2, integral_ψ]; ring
  have le : ∫ t in 0..1, ∑ i ∈ S, (if v i ≤ t then ψ t else 0) ≤
      ∫ t in 0..1, 13 / 10 * ((r * t + 1) * ψ t) := by
    refine integral_mono_on zero_le_one (integrable_sum fun i hi => (hc i hi).1)
      (Continuous.intervalIntegrable (by unfold ψ; fun_prop) _ _) fun t ht => ?_
    have h2 : ∑ i ∈ S, (if v i ≤ t then ψ t else 0) = #{i ∈ S | v i ≤ t} * ψ t := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [h2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hM t ht.1 ht.2) (ψ_nonneg ht.1)
  rw [intervalIntegral.integral_const_mul, integral_linear_ψ] at le
  have p1 : 0 ≤ φ 1 := by
    have := sqrt_two_bounds.2
    unfold φ; linarith
  have h3 := mul_le_mul_of_nonneg_right hS p1
  rw [e]
  refine (add_le_add h3 le).trans (le_of_eq ?_)
  unfold φ; ring

theorem sqrt_one_add_le {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    √(1 + v ^ 2) ≤ 1 + v ^ 2 / 2 - v ^ 4 / 12 := by
  have a : v ^ 2 ≤ 1 := by nlinarith
  have b : 0 ≤ v ^ 2 := sq_nonneg v
  have e : v ^ 4 = v ^ 2 * v ^ 2 := by ring
  rw [e]
  set w := v ^ 2
  have hw : w * w ≤ 1 := by nlinarith
  rw [Real.sqrt_le_left (by nlinarith)]
  have : (1 + w / 2 - w * w / 12) ^ 2 - (1 + w) = w ^ 2 * (1 / 12 - w / 12 + w ^ 2 / 144) := by
    ring
  have h2 : 0 ≤ w ^ 2 * (1 / 12 - w / 12 + w ^ 2 / 144) :=
    mul_nonneg (sq_nonneg w) (by nlinarith)
  linarith

/-- One of the last rows, `u < s`. -/
theorem last_row_le {u s : ℝ} (hu : 0 ≤ u) (hs : 0 < s) (hus : u ≤ s) :
    193 / 100 * √(u + s) - √(2 * u) ≤ 13 / 10 * √s + √s * φ (√u / √s) := by
  have s0 : 0 < √s := Real.sqrt_pos.mpr hs
  have h1 := sqrt_one_add_le (v := √u / √s) (by positivity)
    ((div_le_one s0).mpr (Real.sqrt_le_sqrt hus))
  have e1 : √(u + s) = √s * √(1 + (√u / √s) ^ 2) := by
    rw [← Real.sqrt_mul hs.le]
    congr 1
    rw [div_pow, Real.sq_sqrt hu, Real.sq_sqrt hs.le]; field_simp; ring
  have e2 : √(2 * u) = √s * (√2 * (√u / √s)) := by
    rw [Real.sqrt_mul (by norm_num)]; field_simp
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left h1 s0.le
  unfold φ
  linarith

/-! ### Counting new sums -/

/-- The case where the next term is not far from the last one. -/
theorem R_sub_le {k n s : ℕ} (hk : A n = k) (hn : n = rosen k + s) (hs : 1 ≤ s)
    (h2 : 2 * s ≤ rosen k) : 2 * ((R n : ℝ) - rosen k) ≤
      13 / 10 * k * √s - 7 / 10 * s + 6 * √s := by
  set y := rosen k with hy
  have hAy : A y = k := A_rosen k
  have hT : T n = T y := (eq_of_subset_of_card_le (T_subset (by omega))
    (by change A n ≤ A y; omega)).symm
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs
  have r0 : 0 < √(s : ℝ) := Real.sqrt_pos.mpr s0
  -- the diagonal
  have hd : (A (n / 2) : ℝ) - A (y / 2) ≤ 13 / 10 * √s := by
    have h := window_bound (x := y / 2) (h := n / 2 - y / 2) (by omega)
    rw [show y / 2 + (n / 2 - y / 2) = n / 2 by omega] at h
    refine h.trans ?_
    gcongr
    omega
  -- the rows
  set last := {x ∈ T y | y - x < s} with hlast
  have row : ∀ x ∈ T y, (A (n - x) : ℝ) - A (y - x) ≤ 13 / 10 * √s -
      (if x ≤ s then 13 / 10 * (√s - √x) else 0) +
      (if y - x < s then 3 / 2 + √s * φ (√((y - x : ℕ) : ℝ) / √s) else 0) := fun x hx => by
    have hx := T_bounds hx
    rcases Nat.lt_or_ge s x with h | h
    · rw [ite_eq_right (by omega), sub_zero]
      rcases Nat.lt_or_ge (y - x) s with h' | h'
      · rw [ite_eq_left h']
        have a1 := A_bound (Nat.cast_nonneg (α := ℝ) (n - x))
        have a2 := sqrt_le_A ((y - x : ℕ) : ℝ)
        rw [Nat.floor_natCast] at a1 a2
        have a3 := last_row_le (Nat.cast_nonneg (α := ℝ) (y - x)) s0 (by exact_mod_cast h'.le)
        rw [show n - x = y - x + s by omega] at a1 ⊢
        push_cast at a1
        linarith
      · rw [ite_eq_right (by omega), add_zero]
        have := window_bound h'
        rwa [show y - x + s = n - x by omega] at this
    · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
      have h3 := window_bound (x := y - x) (h := x) (by omega)
      rw [show y - x + x = y by omega] at h3
      have h4 : (A (n - x) : ℝ) ≤ A y := by
        exact_mod_cast (A_mono (Nat.sub_le n x)).trans (by omega)
      linarith
  have hO : (O n : ℝ) - O y ≤ 13 / 10 * k * √s - 13 / 10 * J s +
      (3 / 2 * #last + √s * ∑ x ∈ last, φ (√((y - x : ℕ) : ℝ) / √s)) := by
    rw [O_eq, O_eq, hT]
    push_cast
    rw [← sum_sub_distrib]
    refine (sum_le_sum row).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_sub_distrib, ← sum_filter, ← sum_filter, T_filter (by omega),
      ← hlast, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, sum_const, J, Nat.floor_natCast,
      nsmul_eq_mul, nsmul_eq_mul]
    have hc : (#(T y) : ℝ) = k := by exact_mod_cast hAy
    rw [hc, mul_sum (s := last)]; ring
  -- how many last rows
  have near : ∀ h ≤ s, #{x ∈ T y | y - x < h} = A y - A (y - h) := fun h hh => by
    rw [A_sub (Nat.sub_le y h)]
    congr 1
    ext x
    rw [mem_filter, mem_sdiff]
    refine and_congr_right fun hx => ?_
    have hb := T_bounds hx
    rw [← T_filter (Nat.sub_le y h), mem_filter, not_and]
    exact ⟨fun h _ => by omega, fun h' => by have := h' hx; omega⟩
  have near' : ∀ h ≤ s, (#{x ∈ T y | y - x < h} : ℝ) ≤ 13 / 10 * √h := fun h hh => by
    rw [near h hh, Nat.cast_sub (A_mono (Nat.sub_le y h))]
    have := window_bound (x := y - h) (h := h) (by omega)
    rwa [show y - h + h = y by omega] at this
  have c1 : (#last : ℝ) ≤ 13 / 10 * √s := near' s le_rfl
  have c2 := sum_φ_le last (fun x => √((y - x : ℕ) : ℝ) / √s) (r := √s)
    (fun x _ => by positivity)
    (fun x hx => by
      rw [hlast, mem_filter] at hx
      exact (div_le_one r0).mpr (Real.sqrt_le_sqrt (by exact_mod_cast hx.2.le)))
    c1 (fun t t0 t1 => by
      set h := min s (⌊(s : ℝ) * t ^ 2⌋₊ + 1) with hh
      have p0 : 0 ≤ (s : ℝ) * t ^ 2 := by positivity
      have q1 : #{x ∈ last | √((y - x : ℕ) : ℝ) / √s ≤ t} ≤ #{x ∈ T y | y - x < h} := by
        refine card_le_card fun x hx => ?_
        rw [mem_filter, hlast, mem_filter] at hx
        obtain ⟨⟨h3, h4⟩, h5⟩ := hx
        rw [mem_filter]
        refine ⟨h3, lt_min h4 (Nat.lt_succ_of_le ((Nat.le_floor_iff p0).mpr ?_))⟩
        rw [div_le_iff₀ r0] at h5
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
        rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, Real.sq_sqrt s0.le] at this
        linarith
      have q2 : √(h : ℝ) ≤ √s * t + 1 := by
        have p1 : 0 ≤ √(s : ℝ) * t := by positivity
        rw [Real.sqrt_le_left (by positivity)]
        have q3 : (h : ℝ) ≤ ⌊(s : ℝ) * t ^ 2⌋₊ + 1 := by exact_mod_cast min_le_right _ _
        have q4 := Nat.floor_le p0
        have q5 := Real.sq_sqrt s0.le
        have : (√(s : ℝ) * t + 1) ^ 2 = √(s : ℝ) ^ 2 * t ^ 2 + 2 * (√(s : ℝ) * t) + 1 := by ring
        rw [this, q5]
        linarith
      have q6 := near' h (min_le_left _ _)
      have q7 : (#{x ∈ last | √((y - x : ℕ) : ℝ) / √s ≤ t} : ℝ) ≤
          #{x ∈ T y | y - x < h} := by exact_mod_cast q1
      linarith)
  have hJ := weighted_lower s0.le
  have e1 : (2 * R n : ℝ) = O n + A (n / 2) + 2 * A n := by exact_mod_cast two_mul_R_eq n
  have e2 : (2 * y : ℝ) = O y + A (y / 2) + 2 * k := by exact_mod_cast two_mul_rosen k
  have e3 : (A n : ℝ) = k := by exact_mod_cast hk
  obtain ⟨b1, b2⟩ := sqrt_two_bounds
  have c3 := mul_le_mul_of_nonneg_left c2 r0.le
  have hr := Real.sq_sqrt s0.le
  have c4 : √(s : ℝ) * (13 / 10 * (√s * (193 / 100 * (23 / 20) - √2 / 2 - 13 / 10) +
      (√2 - 193 / 100 * (5 / 12)))) ≤ 3 / 10 * s + 8 / 10 * √s := by
    have d1 : √(s : ℝ) * (13 / 10 * (√s * (193 / 100 * (23 / 20) - √2 / 2 - 13 / 10) +
      (√2 - 193 / 100 * (5 / 12)))) = 13 / 10 * (193 / 100 * (23 / 20) - √2 / 2 - 13 / 10) *
        √(s : ℝ) ^ 2 + 13 / 10 * (√2 - 193 / 100 * (5 / 12)) * √s := by ring
    rw [d1, hr]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ s0.le)
      (mul_le_mul_of_nonneg_right ?_ r0.le) <;> linarith
  linarith

/-- The explicit upper bound, at every `n`. -/
theorem R_le (n : ℕ) : (R n : ℝ) ≤ 1.247 * n + 3 * √n := by
  obtain ⟨k, hk⟩ : ∃ k, k = A n := ⟨_, rfl⟩
  have hyn : rosen k ≤ n := by rw [hk]; exact rosen_A_le n
  obtain ⟨s, hs⟩ : ∃ s, n = rosen k + s := ⟨n - rosen k, by omega⟩
  have hB := A_bound (Nat.cast_nonneg (α := ℝ) (rosen k))
  rw [Nat.floor_natCast, A_rosen] at hB
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have en : (n : ℝ) = rosen k + s := by exact_mod_cast hs
  have hrn := Real.sq_sqrt n0
  have rn0 := Real.sqrt_nonneg (n : ℝ)
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · rw [add_zero] at hs
    rw [hs, R_rosen, ← hs]
    linarith
  have hy0 : (0 : ℝ) ≤ rosen k := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hry := Real.sq_sqrt hy0
  have hrs := Real.sq_sqrt hs0
  have ry0 := Real.sqrt_nonneg (rosen k : ℝ)
  have rs0 := Real.sqrt_nonneg (s : ℝ)
  rcases Nat.lt_or_ge (rosen k) (2 * s) with h | h
  · -- few terms in all
    have h1 : O n ≤ k * k := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product]; change A n * A n ≤ _; rw [hk]
    have h2 : A (n / 2) ≤ k := by rw [hk]; exact A_mono (Nat.div_le_self n 2)
    have h3 : 2 * R n ≤ k * k + 3 * k := by have := two_mul_R_eq n; omega
    have h3' : (2 * R n : ℝ) ≤ k * k + 3 * k := by exact_mod_cast h3
    have h4 : (3 * rosen k : ℝ) ≤ 2 * n := by exact_mod_cast (show 3 * rosen k ≤ 2 * n by omega)
    have h5 : (k : ℝ) * k ≤ (193 / 100) ^ 2 * rosen k := by
      rw [← hry, ← mul_pow, ← sq]
      exact pow_le_pow_left₀ (Nat.cast_nonneg k) hB 2
    have h6 : √(rosen k : ℝ) ≤ 5 / 6 * √n := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, hry, hrn]; linarith
    nlinarith
  · have h1 := R_sub_le hk.symm hs hs1 h
    have h2 : √(s : ℝ) ≤ √n := Real.sqrt_le_sqrt (by linarith)
    have h3 := mul_le_mul_of_nonneg_right hB rs0
    nlinarith [sq_nonneg (√(rosen k : ℝ) - 2.54 * √s)]

/-- **The five-fourths bound.** The pair count of Rosen's sequence lies between `n` and
`(5 / 4) n` for every natural number `n`. -/
theorem rosen_five_fourths (n : ℕ) : n ≤ R n ∧ (R n : ℝ) ≤ 5 / 4 * n := by
  refine ⟨le_R n, ?_⟩
  rcases Nat.lt_or_ge 1000000 n with h | h
  · have h1 := R_le n
    have h2 : (1000000 : ℝ) ≤ n := by exact_mod_cast h.le
    have h3 : 1000 ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    have h4 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    nlinarith
  · have : (4 * R n : ℝ) ≤ 5 * n := by exact_mod_cast R_le_small h
    linarith

/-- The count as a finite one: pairs with sum at most `n` have both indices at most `n`. -/
theorem R_eq_pairCount (n : ℕ) : R n = pairCount rosen n n :=
  R_eq ((Nat.lt_succ_self n).trans_le rosen_strictMono.le_apply)

/-- The same bound for any sequence that obeys the greedy rule, in integers. -/
theorem IsGreedy.five_fourths {a : ℕ → ℕ} (h : IsGreedy a) (n : ℕ) :
    n ≤ pairCount a n n ∧ 4 * pairCount a n n ≤ 5 * n := by
  rw [h.eq_rosen, ← R_eq_pairCount]
  obtain ⟨h1, h2⟩ := rosen_five_fourths n
  refine ⟨h1, ?_⟩
  have : (4 * R n : ℝ) ≤ 5 * n := by linarith
  exact_mod_cast this

/-- For every `ε > 0` the ratio is eventually at most `1.247 + ε`. -/
theorem eventually_R_div_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (R n : ℝ) / n ≤ 1.247 + ε := by
  filter_upwards [Filter.eventually_ge_atTop (⌈(3 / ε) ^ 2⌉₊ + 1)] with n hn
  have h1 := R_le n
  have h2 : (3 / ε) ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  have h3 : 3 / ε ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le h2
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h4 := Real.sq_sqrt n0.le
  rw [div_le_iff₀ hε] at h3
  rw [div_le_iff₀ n0]
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

/-- `limsup R(n) / n ≤ 1.247`. -/
theorem limsup_R_div_le :
    Filter.limsup (fun n : ℕ => (R n : ℝ) / n) Filter.atTop ≤ 1.247 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine Filter.limsup_le_of_le ?_ (eventually_R_div_le hε)
  exact Filter.isCoboundedUnder_le_of_le Filter.atTop (x := 0) fun n => by positivity

/-- The rule in the wording of the question: `a (k + 1)` is the least `n` for which fewer than
`n` pairs from the first `k + 1` terms have sum at most `n`. -/
theorem rosen_succ (k : ℕ) (hk : 1 ≤ k) :
    pairCount rosen k (rosen (k + 1)) < rosen (k + 1) ∧
      ∀ n < rosen (k + 1), n ≤ pairCount rosen k n :=
  ⟨(rosen_isGreedy.2.2 k hk).1, fun _ hn =>
    not_lt.mp fun h => absurd ((rosen_isGreedy.2.2 k hk).2 h) (not_le.mpr hn)⟩

/-- `J` is half the integral of `A t / √t`, as in the written proof. -/
theorem J_eq_integral {s : ℝ} (hs : 0 ≤ s) :
    J s = 1 / 2 * ∫ t in (0 : ℝ)..s, (A ⌊t⌋₊ : ℝ) * t ^ (-(1 / 2) : ℝ) := by
  linarith [(integral_A_div hs).2]

/-- The intermediate weighted estimate of the written proof, for every `s ≥ 4`. -/
theorem J_lower_explicit {s : ℝ} (hs : 4 ≤ s) :
    (1 / √2 + (1 - Real.pi / 4) / (2 + √2)) * s - 3 * √s ≤ J s := by
  have c := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  obtain ⟨b1, b2⟩ := sqrt_two_bounds
  have s0 : 0 < s := by linarith
  have h := J_lower (β := 2) s0 (by linarith) fun t t0 _ => A_le_two_sqrt t0
  have r2 : 2 ≤ √s := Real.le_sqrt_of_sq_le (by linarith)
  have hr := Real.sq_sqrt s0.le
  have e1 : 1 / √2 = √2 / 2 := by field_simp; linarith
  have h1 : (1 - Real.pi / 4) * s - 2 - 2 * (4 + √2) / 3 * √s ≤
      (√2 + 2) * (J s - √2 / 2 * s + 3 / 2 * √s) := by
    refine le_of_mul_le_mul_left ?_ s0
    linarith
  have p : 0 < 2 + √2 := by linarith
  have h2 : 2 + 2 * (4 + √2) / 3 * √s ≤ (2 + √2) * (3 / 2 * √s) := by nlinarith
  have h3 : (1 - Real.pi / 4) / (2 + √2) * s ≤ J s - √2 / 2 * s + 3 * √s := by
    rw [div_mul_eq_mul_div, div_le_iff₀ p]
    linarith
  rw [e1]
  linarith

end Erdos954RosenSequence
