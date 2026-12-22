import Conjectures.Erdos187Cohen.Labels
import Mathlib.NumberTheory.Chebyshev

/-!
# The parameters of the levels
-/

namespace Erdos187Cohen

open Finset

/-- Binary logarithm of the first step of band `j`. -/
def al (j : ℕ) : ℕ := j * 2 ^ (40 * j - 200)

/-- Binary logarithm of the ratio of consecutive circles. -/
def be (j : ℕ) : ℕ := 4 * (j + 1) * 2 ^ (36 * j - 160)

/-- The parameters of level `j`; its length scale is `2 ^ (40 * j)`. -/
def lv (j : ℕ) : Lv where
  B := 2 ^ al (j - 1)
  S := 2 ^ (al j - al (j - 1) - 480 * j - 1)
  q := 2 ^ be j
  D := 2 ^ (4 * j)
  H := 2 ^ (480 * j)
  M := (2 ^ (20 * j)).factorial
  L := Nat.lcmUpto (2 ^ (40 * j - 100))

theorem pow_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h

theorem lt_pow (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

theorem quad_pow {j : ℕ} (hj : 100 ≤ j) : (4 * j + 14) ^ 2 * 2 ^ 15 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have : (4 * (n + 1) + 14) ^ 2 ≤ (4 * n + 14) ^ 2 * 2 := by nlinarith
    calc _ ≤ ((4 * n + 14) ^ 2 * 2) * 2 ^ 15 := by gcongr
      _ = ((4 * n + 14) ^ 2 * 2 ^ 15) * 2 := by ring
      _ ≤ _ := by gcongr

theorem al_step {j : ℕ} (hj : 6 ≤ j) : 2 ^ 40 * al (j - 1) ≤ al j := by
  unfold al
  have e : 40 * j - 200 = (40 * (j - 1) - 200) + 40 := by omega
  rw [e, pow_add]
  calc 2 ^ 40 * ((j - 1) * 2 ^ (40 * (j - 1) - 200)) =
      (j - 1) * (2 ^ (40 * (j - 1) - 200) * 2 ^ 40) := by ring
    _ ≤ _ := by gcongr; omega

theorem al_succ {j : ℕ} (hj : 6 ≤ j) : 2 ^ 40 * al j ≤ al (j + 1) :=
  al_step (j := j + 1) (by omega)

theorem al_mono {i j : ℕ} (h : i ≤ j) : al i ≤ al j := by
  unfold al; gcongr

theorem al_ge {j : ℕ} (hj : 1000 ≤ j) : 2 ^ (39 * j) ≤ al j := by
  unfold al
  calc 2 ^ (39 * j) ≤ 2 ^ (40 * j - 200) := pow_mono (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

theorem al_le (j : ℕ) : al (j + 1) ≤ 2 ^ (41 * j - 160) ∨ j < 4 := by
  by_cases h : j < 4
  · exact Or.inr h
  left
  unfold al
  have e : 41 * j - 160 = j + (40 * (j + 1) - 200) := by omega
  rw [e, pow_add]; gcongr; exact lt_pow j

theorem be_le {j : ℕ} (hj : 1000 ≤ j) : be j ≤ 2 ^ (37 * j - 158) := by
  unfold be
  have e : 37 * j - 158 = 2 + j + (36 * j - 160) := by omega
  rw [e, pow_add, pow_add]
  gcongr
  · norm_num
  · exact lt_pow j

theorem be_ge {j : ℕ} (hj : 1000 ≤ j) : 2 ^ (35 * j) ≤ be j := by
  unfold be
  calc 2 ^ (35 * j) ≤ 2 ^ (36 * j - 160) := pow_mono (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

theorem lin_small {j c : ℕ} (hj : 1000 ≤ j) (hc : c ≤ 2000) : c * j ≤ 2 ^ (2 * j) := by
  calc c * j ≤ 2 ^ 11 * 2 ^ j := by
        gcongr
        · norm_num; omega
        · have := lt_pow j; omega
    _ = 2 ^ (11 + j) := by rw [pow_add]
    _ ≤ _ := pow_mono (by omega)

/-- The gap between consecutive starting exponents dominates the other parameters. -/
theorem al_gap {j : ℕ} (hj : 1000 ≤ j) : be j + 485 * j ≤ al j - al (j - 1) := by
  have h1 := al_step (j := j) (by omega)
  have h2 := be_le hj
  have h3 := lin_small (c := 485) hj (by norm_num)
  have h4 := al_ge hj
  have h5 : 2 ^ (39 * j) = 2 ^ (39 * j - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have h6 : 2 ^ (37 * j - 158) ≤ 2 ^ (39 * j - 2) := pow_mono (by omega)
  have h7 : 2 ^ (2 * j) ≤ 2 ^ (39 * j - 2) := pow_mono (by omega)
  have h8 : 2 * al (j - 1) ≤ al j := by
    refine le_trans ?_ h1; gcongr; norm_num
  omega

theorem lv_ok {j : ℕ} (hj : 1000 ≤ j) : (lv j).Ok where
  B := by simp only [lv]; exact Nat.two_pow_pos _
  S := by simp only [lv]; exact Nat.two_pow_pos _
  q := by
    have : 1 ≤ be j := (Nat.one_le_two_pow).trans (be_ge hj)
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ be j := pow_mono this
  D := by simp only [lv]; exact Nat.two_pow_pos _
  H := by simp only [lv]; exact Nat.two_pow_pos _
  M := Nat.factorial_pos _
  L := Nat.lcmUpto_pos _
  err := by
    have := al_gap hj
    simp only [lv]
    rw [← pow_add, ← pow_succ', ← pow_add]
    exact pow_mono (by omega)

theorem two_H (j : ℕ) : 2 * (lv j).H = 2 ^ (480 * j + 1) := by
  simp only [lv]; rw [pow_succ]; ring

/-- The first circle has the length of the first step of the band. -/
theorem lv_A {j : ℕ} (hj : 1000 ≤ j) : (lv j).B * (2 * (lv j).H * (lv j).S) = 2 ^ al j := by
  have := al_gap hj
  rw [two_H]
  simp only [lv]
  rw [← pow_add, ← pow_add]
  exact congrArg (fun x => 2 ^ x) (by omega)

theorem be_D (j : ℕ) (hj : 1000 ≤ j) : be j * 2 ^ (4 * j) = 4 * al (j + 1) := by
  have hj' := hj
  unfold be al
  have e : 40 * (j + 1) - 200 = (36 * j - 160) + 4 * j := by omega
  rw [e, pow_add]; ring

/-- The full period. -/
theorem lv_P {j : ℕ} (hj : 1000 ≤ j) :
    (lv j).B * (lv j).Q (lv j).D = 2 ^ (al j + 4 * al (j + 1)) := by
  have h : (lv j).B * (lv j).Q (lv j).D =
      ((lv j).B * (2 * (lv j).H * (lv j).S)) * (lv j).q ^ (lv j).D := by unfold Lv.Q; ring
  rw [h, lv_A hj]
  simp only [lv]
  rw [← pow_mul, be_D j hj, ← pow_add]

theorem al_five (j : ℕ) : al j + 4 * al (j + 1) ≤ 5 * al (j + 1) := by
  have := al_mono (show j ≤ j + 1 by omega); omega

theorem lv_pi {j : ℕ} (hj : 1000 ≤ j) :
    (lv j).H * ((lv j).S * (lv j).q ^ (lv j).D) ≤ 2 ^ (5 * al (j + 1)) := by
  calc _ ≤ (lv j).B * (lv j).Q (lv j).D := by
        unfold Lv.Q
        have : 1 ≤ (lv j).B := (lv_ok hj).B
        calc _ = 1 * (1 * (lv j).H * ((lv j).S * (lv j).q ^ (lv j).D)) := by ring
          _ ≤ _ := by gcongr; norm_num
    _ = _ := lv_P hj
    _ ≤ _ := pow_mono (al_five j)

theorem lv_zeta {j : ℕ} (hj : 1000 ≤ j) :
    2 * (lv j).H * (5 * al (j + 1)) + 1 ≤ 2 ^ (521 * j + 2) := by
  rcases al_le j with h | h
  · rw [two_H]
    have h1 : 5 * al (j + 1) ≤ 2 ^ (41 * j) := by
      calc 5 * al (j + 1) ≤ 2 ^ 3 * 2 ^ (41 * j - 160) := by gcongr; norm_num
        _ = 2 ^ (3 + (41 * j - 160)) := by rw [pow_add]
        _ ≤ _ := pow_mono (by omega)
    calc _ ≤ 2 ^ (480 * j + 1) * 2 ^ (41 * j) + 1 := by gcongr
      _ = 2 ^ (521 * j + 1) + 1 := by rw [← pow_add]; congr 2; omega
      _ ≤ 2 ^ (521 * j + 1) + 2 ^ (521 * j + 1) := by gcongr; exact Nat.one_le_two_pow
      _ = _ := by rw [pow_succ 2 (521 * j + 1)]; ring
  · omega

theorem lcm_bound (n : ℕ) : Nat.lcmUpto n ≤ 2 ^ (8 * n) := by
  have h1 := Chebyshev.psi_eq_log_lcmUpto n
  have h2 := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) (by positivity)
  rw [h1] at h2
  have hp : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n
  have l2 := Real.log_two_gt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h3 : Real.log (Nat.lcmUpto n) ≤ Real.log (2 ^ (8 * n)) := by
    rw [Real.log_pow]
    refine h2.trans ?_
    rw [h4]
    push_cast
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith
  exact_mod_cast (Real.log_le_log_iff hp (by positivity)).1 h3

theorem lv_L {j : ℕ} (hj : 1000 ≤ j) :
    (lv j).L * (2 * (lv j).H) ≤ 2 ^ (2 ^ (40 * j - 97) + 480 * j + 1) := by
  rw [two_H, add_assoc, pow_add 2 (2 ^ (40 * j - 97))]
  gcongr
  have := lcm_bound (2 ^ (40 * j - 100))
  have e : 8 * 2 ^ (40 * j - 100) = 2 ^ (40 * j - 97) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  rw [e] at this
  exact this

theorem lv_M (j : ℕ) :
    (lv j).M * (2 * (lv j).H) ≤ 2 ^ (20 * j * 2 ^ (20 * j) + 480 * j + 1) := by
  rw [two_H, add_assoc, pow_add 2 (20 * j * 2 ^ (20 * j))]
  gcongr
  have := Nat.factorial_le_pow (2 ^ (20 * j))
  rw [← pow_mul] at this
  exact this

theorem dvd_M {j g : ℕ} (hg : 0 < g) (h : g ≤ 2 ^ (20 * j)) : g ∣ (lv j).M :=
  Nat.dvd_factorial hg h

theorem dvd_L {j g : ℕ} (hg : 0 < g) (h : g ≤ 2 ^ (40 * j - 100)) : g ∣ (lv j).L :=
  by
  have := Finset.dvd_lcm (f := id) (mem_Icc.2 ⟨hg, h⟩ : g ∈ Icc 1 (2 ^ (40 * j - 100)))
  simpa only [lv, Nat.lcmUpto, id] using this

/-- Higher grids are coarser. -/
theorem B_dvd {i j : ℕ} (h : i + 3 ≤ j) : 2 ^ al (i + 2) ∣ (lv j).B :=
  Nat.pow_dvd_pow 2 (al_mono (by omega))

/-- A progression in band `i` is short compared with the grid of level `i + 3`. -/
theorem span_lt {i d : ℕ} (hi : 1000 ≤ i) (hd : d < 2 ^ al (i + 1)) :
    2 * 2 ^ (40 * i) * d < 2 ^ al (i + 2) := by
  have h1 := al_succ (j := i + 1) (by omega)
  have h2 := al_ge (j := i + 1) (by omega)
  have h3 := lin_small (c := 41) hi (by norm_num)
  have h4 : 2 ^ (2 * i) ≤ 2 ^ (39 * (i + 1)) := pow_mono (by omega)
  calc _ < 2 * 2 ^ (40 * i) * 2 ^ al (i + 1) := by gcongr
    _ = 2 ^ (1 + 40 * i + al (i + 1)) := by rw [pow_add, pow_add, pow_one]
    _ ≤ _ := pow_mono (by
      have : 2 * al (i + 1) ≤ al (i + 2) := by refine le_trans ?_ h1; gcongr; norm_num
      omega)

theorem band_P {i d : ℕ} (hi : 1000 ≤ i) (hd : d < 2 ^ al (i + 1)) :
    2 * (2 ^ (40 * i) * d) ≤ (lv i).B * (lv i).Q (lv i).D := by
  rw [lv_P hi]
  have h2 := al_ge (j := i + 1) (by omega)
  have h3 := lin_small (c := 41) hi (by norm_num)
  have h4 : 2 ^ (2 * i) ≤ 2 ^ (39 * (i + 1)) := pow_mono (by omega)
  calc _ ≤ 2 * (2 ^ (40 * i) * 2 ^ al (i + 1)) := by gcongr
    _ = 2 ^ (1 + 40 * i + al (i + 1)) := by rw [pow_add, pow_add, pow_one]; ring
    _ ≤ _ := pow_mono (by omega)

end Erdos187Cohen
