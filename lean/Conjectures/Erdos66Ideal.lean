module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Ideal.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66Arcsine
public import Conjectures.Erdos66Counting

/-! The ideal weights of §§1, 6 and 8, including control of the omitted
ends of the antidiagonal. At zero the total division convention gives zero. -/

@[expose] public section
open Finset Real Filter
open scoped Topology Classical

noncomputable section
namespace Erdos66
open Arcsine

def weight (c : ℝ) (x : ℕ) : ℝ := √(c * log ((x : ℝ) + 2) / (π * x))

def ideal (c : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n, weight c p.1 * weight c p.2

@[simp] theorem weight_zero (c : ℝ) : weight c 0 = 0 := by simp [weight]
theorem weight_nonneg (c : ℝ) (x : ℕ) : 0 ≤ weight c x := sqrt_nonneg _

theorem weight_sq {c : ℝ} (hc : 0 < c) (x : ℕ) :
    weight c x ^ 2 = c * log ((x : ℝ) + 2) / (π * x) := by
  have hl : 0 ≤ log ((x : ℝ) + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x])
  exact sq_sqrt (by positivity)

theorem weight_lower {c : ℝ} (hc : 0 < c) {m x : ℕ} (hm : 0 < m) (hx : m ≤ x) :
    √(c * log ((m : ℝ) + 2)) * b x ≤ weight c x := by
  have hx0 : 0 < x := hm.trans_le hx
  have hl : 0 ≤ log ((m : ℝ) + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have he := log_le_log (by positivity : 0 < (m : ℝ) + 2)
    (add_le_add_left (Nat.cast_le.mpr hx) 2)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
  calc
    _ = c * log ((m : ℝ) + 2) * (π * x * b x ^ 2) := by ring
    _ ≤ c * log ((m : ℝ) + 2) := mul_le_of_le_one_right (by positivity) (upper x)
    _ ≤ _ := mul_le_mul_of_nonneg_left he hc.le

theorem weight_upper {c : ℝ} (hc : 0 < c) {x n : ℕ} (hx : x+1 ≤ n) :
    weight c (x+1) ≤ √(c * log ((n : ℝ) + 2)) * b x := by
  have hl : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have he := log_le_log (by positivity : 0 < ((x+1 : ℕ) : ℝ) + 2)
    (add_le_add_left (Nat.cast_le.mpr hx) 2)
  apply (sqrt_le_left (mul_nonneg (sqrt_nonneg _) (pos x).le)).mpr
  rw [mul_pow, sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
  calc
    _ ≤ c * log ((n : ℝ) + 2) := mul_le_mul_of_nonneg_left he hc.le
    _ ≤ c * log ((n : ℝ) + 2) * (π * ((x : ℝ)+1) * b x ^ 2) :=
      le_mul_of_one_le_right (by positivity) (lower x)
    _ = _ := by rw [Nat.cast_succ]; ring

theorem ideal_shift (c : ℝ) (n : ℕ) :
    ideal c (n + 2) = ∑ p ∈ antidiagonal n, weight c (p.1+1) * weight c (p.2+1) := by
  rw [ideal, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp

theorem shifted_product_le {c : ℝ} (hc : 0 < c) {p : ℕ × ℕ} {n : ℕ}
    (hp : p ∈ antidiagonal n) :
    weight c (p.1+1) * weight c (p.2+1) ≤
    (c * log (((n+2 : ℕ) : ℝ) + 2)) * (b p.1 * b p.2) := by
  have he := mem_antidiagonal.mp hp
  have h1 := weight_upper hc (by omega : p.1+1 ≤ n+2)
  have h2 := weight_upper hc (by omega : p.2+1 ≤ n+2)
  refine (mul_le_mul h1 h2 (weight_nonneg _ _) (mul_nonneg (sqrt_nonneg _) (pos _).le)).trans ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt]
  exact mul_nonneg hc.le (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n+2)]))

theorem ideal_upper {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    ideal c n ≤ c * log ((n : ℝ) + 2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ideal_shift]
  refine (sum_le_sum fun _ hp ↦ shifted_product_le hc hp).trans ?_
  rw [← mul_sum, convolution, mul_one]

theorem ideal_lower {c : ℝ} (hc : 0 < c) {n m K : ℕ} (hk : 0 < K) (hm : 0 < m)
    (h : (K ^ 2 + 1) * m ≤ n) :
    c * log ((m : ℝ) + 2) * (1 - 4 / (K : ℝ)) ≤ ideal c n := by
  have hl : 0 ≤ log ((m : ℝ) + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have h0 := mul_nonneg hc.le hl
  refine (mul_le_mul_of_nonneg_left (central_mass hk h) h0).trans ?_
  rw [mul_sum, ideal]
  refine sum_le_sum fun p _ ↦ ?_
  split_ifs with hp
  · have hh := mul_le_mul (weight_lower hc hm hp.1) (weight_lower hc hm hp.2)
      (mul_nonneg (sqrt_nonneg _) (pos _).le) (weight_nonneg _ _)
    rwa [mul_mul_mul_comm, Real.mul_self_sqrt h0] at hh
  · rw [mul_zero]
    exact mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _)


theorem ideal_fixed_lower {c : ℝ} (hc : 0 < c) {n K : ℕ}
    (hk : 4 ≤ K) (hn : K^2 + 1 ≤ n) :
    c * (log n - log ((K^2+1 : ℕ) : ℝ)) * (1 - 4 / (K : ℝ)) ≤ ideal c n := by
  let d := K^2+1
  have hd : 0 < d := Nat.succ_pos _
  have hm : 0 < n / d := Nat.div_pos hn hd
  have hu : n ≤ d * (n/d + 2) := by
    rw [mul_add]
    have h := Nat.mod_add_div n d
    have h' := Nat.mod_lt n hd
    omega
  have hu' : (n : ℝ) ≤ (d : ℝ) * (((n/d : ℕ) : ℝ) + 2) := by exact_mod_cast hu
  have hl := log_le_log (show 0 < (n : ℝ) from by exact_mod_cast hd.trans_le hn) hu'
  rw [log_mul (by positivity) (by positivity)] at hl
  have hk' : (4 : ℝ) ≤ K := by exact_mod_cast hk
  have hk'' : 0 < (K : ℝ) := by linarith
  refine le_trans ?_ (ideal_lower hc (by omega : 0 < K) hm (Nat.mul_div_le n d))
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ((div_le_one hk'').mpr hk'))
  apply mul_le_mul_of_nonneg_left _ hc.le
  change log n - log (d : ℝ) ≤ _
  linarith

theorem log_add_two_ratio :
    Tendsto (fun n : ℕ ↦ log ((n : ℝ) + 2) / log n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ log ((n : ℝ) + 2) - log n) atTop (𝓝 0) :=
    (tendsto_log_comp_add_sub_log 2).comp tendsto_natCast_atTop_atTop
  have hh := (h.div_atTop tendsto_log_nat).add_const 1
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n hn
  rw [sub_div, div_self hn.ne', sub_add_cancel]

theorem tendsto_ideal {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ ideal c n / log n) atTop (𝓝 c) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hk : Tendsto (fun K : ℕ ↦ c * (1 - 4 / (K : ℝ))) atTop (𝓝 c) := by
      have h := (((tendsto_const_nhds (x := (4 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_sub 1).const_mul c
      simpa using h
    obtain ⟨K, hk4, hak⟩ :=
      ((eventually_ge_atTop (4 : ℕ)).and (hk.eventually (lt_mem_nhds ha))).exists
    let d : ℕ := K^2+1
    have hh : Tendsto (fun n : ℕ ↦ c * (1 - log d / log n) * (1 - 4 / (K : ℝ)))
        atTop (𝓝 (c * (1 - 4 / (K : ℝ)))) := by
      have h := ((((tendsto_const_nhds (x := log d)).div_atTop
        tendsto_log_nat).const_sub 1).const_mul c).mul_const (1 - 4 / (K : ℝ))
      simpa using h
    filter_upwards [hh.eventually (lt_mem_nhds hak), eventually_ge_atTop d,
      tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n han hn hlog
    refine lt_of_lt_of_le han ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right (ideal_fixed_lower hc hk4 hn) hlog.le)
    change c * (1 - log d / log n) * (1 - 4 / (K : ℝ)) ≤
      c * (log n - log d) * (1 - 4 / (K : ℝ)) / log n
    rw [show 1 - log d / log n = (log n - log d) / log n by
      rw [sub_div, div_self hlog.ne']]
    exact le_of_eq (by ring)
  · intro a ha
    have hh := log_add_two_ratio.const_mul c
    rw [mul_one] at hh
    filter_upwards [hh.eventually (gt_mem_nhds ha), eventually_ge_atTop (2 : ℕ),
      tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n han hn hlog
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (ideal_upper hc hn) hlog.le) ?_
    rwa [mul_div_assoc]

end Erdos66
