import Conjectures.EdgePolytopeEhrhart.Check

/-!
# Exact linear coefficients and negative quadratic coefficients of explicit graphs
-/

namespace EdgePolytopeEhrhart

open Polynomial

theorem linD_value {a : Fin 4 → ℕ} (ha : ∀ i, 3 ≤ a i)
    (hn : 32 * ((a 0 + a 1 + a 2 + a 3 + 63) / 64) ≤ a 0 + a 1 + a 2 + a 3 - 1) {n m : ℕ}
    (hm : m ≠ 0) (h : (linD (a 0) (a 1) (a 2) (a 3)).1 * m + n * fac (a 0 + a 1 + a 2 + a 3 - 1) =
      (linD (a 0) (a 1) (a 2) (a 3)).2 * m) :
    harmonic (a 0 + a 1 + a 2 + a 3 - 1) + lin (a 0 + a 1 + a 2 + a 3 - 1) (numD a) =
      -(n : ℚ) / m := by
  have h1 := linD_spec ha hn
  have h2 := congrArg (Nat.cast (R := ℚ)) h
  rw [fac_eq] at h2
  push_cast at h2
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hf : ((a 0 + a 1 + a 2 + a 3 - 1).factorial : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hm']
  apply mul_left_cancel₀ hf
  linear_combination h2 - m * h1

theorem linC_value {a : Fin 4 → ℕ} (ha : ∀ i, 3 ≤ a i)
    (hn : 32 * ((a 0 + a 1 + a 2 + a 3 + 63) / 64) ≤ a 0 + a 1 + a 2 + a 3) {n m : ℕ}
    (hm : m ≠ 0) (h : (linC (a 0) (a 1) (a 2) (a 3)).1 * m + n * fac (a 0 + a 1 + a 2 + a 3) =
      (linC (a 0) (a 1) (a 2) (a 3)).2 * m) :
    harmonic (a 0 + a 1 + a 2 + a 3) + lin (a 0 + a 1 + a 2 + a 3) (numC a) = -(n : ℚ) / m := by
  have h1 := linC_spec ha hn
  have h2 := congrArg (Nat.cast (R := ℚ)) h
  rw [fac_eq] at h2
  push_cast at h2
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hf : ((a 0 + a 1 + a 2 + a 3).factorial : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hm']
  apply mul_left_cancel₀ hf
  linear_combination h2 - m * h1

theorem value_disjoint_14 : harmonic 55 + lin 55 (numD fun _ : Fin 4 => 14) =
    -44540345206323063105829 / 82124679362518912719600 := by
  exact_mod_cast linD_value (a := fun _ => 14) (by decide) (by decide)
    (n := 44540345206323063105829) (m := 82124679362518912719600) (by norm_num) (by decide +kernel)

theorem value_disjoint_14_14_14_13 : harmonic 54 + lin 54 (numD ![14, 14, 14, 13]) =
    -470512422240278156693 / 4830863491912877218800 := by
  exact_mod_cast linD_value (a := ![14, 14, 14, 13]) (by decide) (by decide)
    (n := 470512422240278156693) (m := 4830863491912877218800) (by norm_num) (by decide +kernel)

theorem value_hub_15 : harmonic 60 + lin 60 (numC fun _ : Fin 4 => 15) =
    -870459552167710813339397 / 1384387452111033100130400 := by
  exact_mod_cast linC_value (a := fun _ => 15) (by decide) (by decide)
    (n := 870459552167710813339397) (m := 1384387452111033100130400) (by norm_num)
    (by decide +kernel)

theorem value_hub_15_15_15_14 : harmonic 59 + lin 59 (numC ![15, 15, 15, 14]) =
    -4179611989172140587767 / 21534915921727181557584 := by
  exact_mod_cast linC_value (a := ![15, 15, 15, 14]) (by decide) (by decide)
    (n := 4179611989172140587767) (m := 21534915921727181557584) (by norm_num) (by decide +kernel)

/-! ## The quadratic coefficient -/

/-- `n!` times the second elementary symmetric function of `1, 1/2, ..., 1/n`. -/
def facSec : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) * facSec n + facHarm n

theorem facHarm_eq' (n : ℕ) : (binomCore n 0).coeff 1 = facHarm n := by
  rw [facHarm_eq, (coeff_binomCore_zero n).2]

theorem coeff_two_binomCore_zero (n : ℕ) : (binomCore n 0).coeff 2 = facSec n := by
  induction n with
  | zero => simp [binomCore, facSec, coeff_one]
  | succ n ih =>
    have h : binomCore (n + 1) 0 = binomCore n 0 * X + C (n + 1 : ℚ) * binomCore n 0 := by
      simp only [binomCore, Finset.prod_range_succ]; ring
    rw [h, coeff_add, coeff_C_mul, coeff_mul_X, ih, facHarm_eq', facSec]
    push_cast; ring

theorem coeff_falling (j : ℕ) :
    (∏ r ∈ Finset.range j, (X - C (r + 1 : ℚ))).coeff 0 = (-1 : ℚ) ^ j * j.factorial ∧
    (∏ r ∈ Finset.range j, (X - C (r + 1 : ℚ))).coeff 1 = -((-1 : ℚ) ^ j * facHarm j) := by
  induction j with
  | zero => simp [facHarm, coeff_one]
  | succ j ih =>
    rw [Finset.prod_range_succ, mul_sub, coeff_sub, coeff_sub, coeff_mul_X, coeff_mul_X_zero,
      coeff_mul_C, coeff_mul_C, ih.1, ih.2, facHarm, fac_eq, Nat.factorial_succ]
    push_cast
    constructor <;> ring

/-- The integer weight of the quadratic coefficient. -/
def secWeight (d j : ℕ) : ℤ :=
  fac j * facHarm (d - (j + 1)) - facHarm j * fac (d - (j + 1))

theorem coeff_two_binomCore_succ (d j : ℕ) :
    (binomCore d (j + 1)).coeff 2 = (-1) ^ j * secWeight d j := by
  have h : binomCore d (j + 1) = X * (binomCore (d - (j + 1)) 0 *
      ∏ r ∈ Finset.range j, (X - C (r + 1 : ℚ))) := rfl
  rw [h, coeff_X_mul, mul_coeff_one, (coeff_falling j).1, (coeff_falling j).2, facHarm_eq',
    (coeff_binomCore_zero _).1, secWeight, fac_eq, fac_eq]
  push_cast; ring

/-- Alternating weighted digit sum for the quadratic coefficient. -/
def secLoop (B d : ℕ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | f + 1, j, N => (N % B : ℕ) * secWeight d j - secLoop B d f (j + 1) (N / B ^ 2)

theorem secLoop_spec {B d : ℕ} : ∀ f j N : ℕ, secLoop B d f j N =
    ∑ i ∈ Finset.range f, (-1) ^ i * (dg B N (2 * i) : ℤ) * secWeight d (j + i) := by
  intro f
  induction f with
  | zero => intro j N; simp [secLoop]
  | succ f ih =>
    intro j N
    rw [Finset.sum_range_succ', secLoop, ih]
    have e : ∑ i ∈ Finset.range f, (-1 : ℤ) ^ (i + 1) * (dg B N (2 * (i + 1)) : ℤ) *
        secWeight d (j + (i + 1)) = -∑ i ∈ Finset.range f, (-1) ^ i *
          (dg B (N / B ^ 2) (2 * i) : ℤ) * secWeight d (j + 1 + i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dg_div, show 2 * (i + 1) = 2 + 2 * i by ring, show j + (i + 1) = j + 1 + i by ring]
      ring
    rw [e]
    simp only [dg, Nat.mul_zero, pow_zero, Nat.div_one, one_mul, add_zero]
    ring

/-- The contribution of the positive powers to the quadratic coefficient, times `d!`. -/
noncomputable def sec (d : ℕ) (S : ℚ[X]) : ℚ :=
  ∑ j ∈ Finset.range d, S.coeff (2 * (j + 1)) * ((-1) ^ j * secWeight d j)

theorem coeff_two_ehr (d : ℕ) (S : ℚ[X]) :
    (ehr d S).coeff 2 = (d.factorial : ℚ)⁻¹ * (S.coeff 0 * facSec d + sec d S) := by
  rw [ehr, coeff_C_mul, finsetSum_coeff, Finset.sum_range_succ', add_comm, sec]
  congr 2
  · rw [coeff_C_mul, coeff_two_binomCore_zero]
  · exact Finset.sum_congr rfl fun j _ => by rw [coeff_C_mul, coeff_two_binomCore_succ]

theorem secLoop_eq {d K : ℕ} (p : ℕ[X]) (hp : p.eval 1 < 2 ^ K) :
    (secLoop (2 ^ K) d d 0 (p.eval (2 ^ K) / (2 ^ K) ^ 2) : ℚ) =
      sec d (p.map (Nat.castRingHom ℚ)) := by
  rw [secLoop_spec, sec]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := dg_eval (B := 2 ^ K) (by positivity) (2 * (i + 1)) p (coeff_lt_of_eval_one hp)
  rw [dg_div, show 2 + 2 * i = 2 * (i + 1) by ring, h, coeff_map, zero_add]
  simp only [eq_natCast]
  ring

theorem sec_add (d : ℕ) (S T : ℚ[X]) : sec d (S + T) = sec d S + sec d T := by
  simp only [sec, coeff_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem quadratic_disjoint_15 : (ehr 59 (numD fun _ : Fin 4 => 15)).coeff 2 < 0 := by
  obtain ⟨p, h1, h2, -, h4⟩ := exists_numD (a := fun _ : Fin 4 => 15) (fun _ => by norm_num)
  have h0 : (numD fun _ : Fin 4 => 15).coeff 0 = 1 := by
    simp [numD, coeff_zero_eq_eval_zero]
  have h5 := secLoop_eq (d := 59) p h2
  rw [h1, h4] at h5
  rw [coeff_two_ehr, h0, ← h5, one_mul]
  apply mul_neg_of_pos_of_neg (by positivity)
  have : (facSec 59 : ℤ) + secLoop (2 ^ 68) 59 59 0 (qVal 15 15 (2 ^ 68) * qVal 15 15 (2 ^ 68) *
      (qVal 15 15 (2 ^ 68) * qVal 15 15 (2 ^ 68)) / (2 ^ 68) ^ 2) < 0 := by decide +kernel
  exact_mod_cast this

theorem quadratic_hub_16 : (ehr 64 (numC fun _ : Fin 4 => 16)).coeff 2 < 0 := by
  obtain ⟨p, r, h1, h2, g2, -, -, h4, g4⟩ :=
    exists_numC (a := fun _ : Fin 4 => 16) (fun _ => by norm_num)
  have h0 : (numC fun _ : Fin 4 => 16).coeff 0 = 1 := by
    simp [numC, coeff_zero_eq_eval_zero]
  have h5 := secLoop_eq (d := 64) p h2
  have g5 := secLoop_eq (d := 64) r g2
  rw [← h1, sec_add, h4] at h5
  rw [g4] at g5
  rw [coeff_two_ehr, h0, eq_sub_of_add_eq h5.symm, ← g5, one_mul]
  apply mul_neg_of_pos_of_neg (by positivity)
  have : (facSec 64 : ℤ) + (secLoop (2 ^ 72) 64 64 0 ((1 + 2 ^ 72) *
      (qVal 16 15 (2 ^ 72) * qVal 16 15 (2 ^ 72) * (qVal 16 15 (2 ^ 72) * qVal 16 15 (2 ^ 72))) /
        (2 ^ 72) ^ 2) - secLoop (2 ^ 72) 64 64 0 (2 ^ 72 * ((1 + 2 ^ 72) *
      (rVal 15 (2 ^ 72) * rVal 15 (2 ^ 72) * (rVal 15 (2 ^ 72) * rVal 15 (2 ^ 72)))) /
        (2 ^ 72) ^ 2)) < 0 := by decide +kernel
  exact_mod_cast this

end EdgePolytopeEhrhart
