import Conjectures.ChaeLeeThreefoldSumsets.Sampling

/-!
Numerical choice of all the parameters in the sampling lemma.
-/

namespace ChaeLeeThreefoldSumsets

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

/-- Constant from the coefficient patterns. -/
def kOne (r : ℕ) : ℕ := (r + 1) ^ (2 * r) * r * (r ^ r * 2 ^ r)

/-- Lower threshold for the loss parameter. -/
def uZero (r : ℕ) : ℕ :=
  2 * kOne r + 2 ^ (r + 1) * r + 2 * r + (r + 1) ^ (2 * r) + (4 * r + 2) ^ (2 * r + 1) +
    8 * (r + 3) + 3 ^ (4 * r + 3)

/-- Sampling probability. -/
def theta (r : ℕ) (H U : ℝ) : ℝ := H / (H ^ r * U ^ 20)

lemma theta_X_one (s : ℕ) {H U : ℝ} (hH : 0 < H) (hU : 0 < U) :
    theta (s + 2) H U * (H / U ^ 19) ^ (s + 2 - 1) = 1 / U ^ (19 * (s + 2) + 1) := by
  unfold theta
  rw [show s + 2 - 1 = s + 1 by omega, div_pow, ← pow_mul]
  field_simp
  ring

lemma theta_X_two (s : ℕ) {H U : ℝ} (hH : 0 < H) (hU : 0 < U) :
    theta (s + 2) H U * (H / U ^ 19) ^ (s + 2 - 2) = 1 / (H * U ^ (19 * s + 20)) := by
  unfold theta
  rw [show s + 2 - 2 = s by omega, div_pow, ← pow_mul]
  field_simp
  ring

lemma cost_num (s : ℕ) {H M f : ℝ} {U : ℕ} (hH : 0 < H) (hU : 2 * kOne (s + 2) ≤ U)
    (hU1 : 1 ≤ U) (hM : M = (U : ℝ) ^ (23 * (s + 2) + 7)) (hf0 : 0 ≤ f)
    (hf : f * (U : ℝ) ^ 40 ≤ H ^ 2) :
    petalCost (s + 2) U (theta (s + 2) H U) (H / (U : ℝ) ^ 19) M f ≤ 1 / U := by
  have hUp : (0:ℝ) < U := by exact_mod_cast hU1
  have hU1' : (1:ℝ) ≤ U := by exact_mod_cast hU1
  unfold petalCost
  rw [theta_X_one s hH hUp, theta_X_two s hH hUp]
  have h1 : f * (1 / (H * (U:ℝ) ^ (19 * s + 20))) ^ 2 ≤ 1 / (U:ℝ) ^ (38 * s + 77) := by
    rw [div_pow, one_pow, mul_pow, ← pow_mul, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul]
    calc f * (U:ℝ) ^ (38 * s + 77) ≤ f * (U:ℝ) ^ (40 + (19 * s + 20) * 2) := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1' (by omega)) hf0
      _ = f * (U:ℝ) ^ 40 * (U:ℝ) ^ ((19 * s + 20) * 2) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hf (by positivity)
  have h2 : (U:ℝ) * (1 / (U:ℝ) ^ (19 * (s + 2) + 1)) ^ 2 = 1 / (U:ℝ) ^ (38 * s + 77) := by
    rw [div_pow, one_pow, ← pow_mul, show (19 * (s + 2) + 1) * 2 = (38 * s + 77) + 1 by ring,
      pow_succ (U:ℝ) (38 * s + 77)]
    field_simp
  rw [h2, hM]
  have hk : (2:ℝ) * kOne (s + 2) ≤ U := by exact_mod_cast hU
  have hk' : (((s + 2 : ℕ):ℝ) + 1) ^ (2 * (s + 2)) * ((s + 2 : ℕ) : ℝ) *
      (((s + 2 : ℕ) : ℝ) ^ (s + 2) * 2 ^ (s + 2)) = kOne (s + 2) := by
    unfold kOne; push_cast; ring
  calc _ ≤ (U:ℝ) ^ (23 * (s + 2) + 7) * ((((s + 2 : ℕ):ℝ) + 1) ^ (2 * (s + 2)) * ((s + 2 : ℕ) : ℝ)) *
        (((s + 2 : ℕ) : ℝ) ^ (s + 2) * U * 2 ^ (s + 2)) *
        (1 / (U:ℝ) ^ (38 * s + 77) + 1 / (U:ℝ) ^ (38 * s + 77)) := by gcongr
    _ = (2 * kOne (s + 2)) * ((U:ℝ) ^ (23 * s + 54) / (U:ℝ) ^ (38 * s + 77)) := by
        rw [← hk']; ring
    _ ≤ U * ((U:ℝ) ^ (23 * s + 54) / (U:ℝ) ^ (38 * s + 77)) := by gcongr
    _ ≤ 1 / U := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hUp, one_mul]
        calc (U:ℝ) * U ^ (23 * s + 54) * U = U ^ (23 * s + 56) := by ring
          _ ≤ _ := pow_le_pow_right₀ hU1' (by omega)

lemma tail_num (r : ℕ) {n x : ℝ} {U : ℕ} (hr : 2 ≤ r) (hU : uZero r ≤ U) (hn0 : 0 < n)
    (hn : n ≤ Real.exp U) (hx : (U:ℝ) ^ (2 * r + 5) / 8 ≤ x) :
    ((U ^ (2 * r + 2) : ℕ) : ℝ) * (n ^ r) ^ (U ^ (2 * r + 2)) * Real.exp (-x) +
      ((2 * r + 1 : ℕ) * n ^ (2 * r)) * (1 / (U:ℝ)) ^ U < 1 / n := by
  have hU8 : 8 * (r + 3) ≤ U := by
    unfold uZero at hU; generalize 3 ^ (4 * r + 3) = w at *; omega
  have hU3 : 3 ^ (4 * r + 3) ≤ U := by
    unfold uZero at hU; generalize 3 ^ (4 * r + 3) = w at *; omega
  have hU1 : 1 ≤ U := by omega
  have hUp : (0:ℝ) < U := by exact_mod_cast hU1
  have hU1' : (1:ℝ) ≤ U := by exact_mod_cast hU1
  have hU8' : (8:ℝ) * (r + 3) ≤ U := by exact_mod_cast hU8
  set R := U ^ (2 * r + 2) with hR
  have hRr : (R:ℝ) = (U:ℝ) ^ (2 * r + 2) := by rw [hR]; push_cast; ring
  have hR1 : (R:ℝ) ≤ Real.exp R := by have := Real.add_one_le_exp (R:ℝ); linarith
  have hnR : (n ^ r) ^ R ≤ Real.exp (U * r * R) := by
    rw [← pow_mul]
    calc n ^ (r * R) ≤ Real.exp U ^ (r * R) := pow_le_pow_left₀ hn0.le hn _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have t1 : (R:ℝ) * (n ^ r) ^ R * Real.exp (-x) ≤ Real.exp (-U - 1) := by
    calc (R:ℝ) * (n ^ r) ^ R * Real.exp (-x) ≤ Real.exp R * Real.exp (U * r * R) * Real.exp (-x) := by
          gcongr
      _ = Real.exp (R + U * r * R - x) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1
      _ ≤ _ := by
          rw [Real.exp_le_exp]
          have h1 : (1:ℝ) ≤ (U:ℝ) ^ (2 * r + 2) := one_le_pow₀ hU1'
          have h2 : (U:ℝ) ^ (2 * r + 5) = (U:ℝ) ^ (2 * r + 2) * U * U * U := by
            rw [show 2 * r + 5 = 2 * r + 2 + 1 + 1 + 1 by ring, pow_succ, pow_succ, pow_succ]
          set P := (U:ℝ) ^ (2 * r + 2) with hP
          have hPp : 0 < P := by linarith
          have h3 : P * U * U * (8 * (r + 3)) ≤ P * U * U * U := by gcongr
          have h4 : P * U ≤ P * U * U := le_mul_of_one_le_right (by positivity) hU1'
          have h5 : P ≤ P * U := le_mul_of_one_le_right hPp.le hU1'
          have h6 : (U:ℝ) ≤ P * U := le_mul_of_one_le_left hUp.le h1
          have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
          have h7 : P * U * r ≤ P * U * U * r := by gcongr
          rw [hRr]
          rw [h2] at hx
          nlinarith
  have hexp : 1 / (U:ℝ) ≤ Real.exp (-(4 * r + 3)) := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (Real.exp_pos _) ?_
    have e3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    calc Real.exp (4 * r + 3) = Real.exp 1 ^ (4 * r + 3) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ 3 ^ (4 * r + 3) := pow_le_pow_left₀ (Real.exp_pos _).le e3 _
      _ ≤ U := by exact_mod_cast hU3
  have t2 : ((2 * r + 1 : ℕ) * n ^ (2 * r)) * (1 / (U:ℝ)) ^ U ≤ Real.exp (-U - 1) := by
    have h1 : ((2 * r + 1 : ℕ) : ℝ) ≤ Real.exp (2 * r + 1) := by
      have := Real.add_one_le_exp (2 * r + 1 : ℝ); push_cast; linarith
    have h2 : n ^ (2 * r) ≤ Real.exp (U * (2 * r)) := by
      calc n ^ (2 * r) ≤ Real.exp U ^ (2 * r) := pow_le_pow_left₀ hn0.le hn _
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : (1 / (U:ℝ)) ^ U ≤ Real.exp (U * -(4 * r + 3)) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hexp _
    calc _ ≤ Real.exp (2 * r + 1) * Real.exp (U * (2 * r)) * Real.exp (U * -(4 * r + 3)) := by gcongr
      _ = Real.exp (2 * r + 1 + U * (2 * r) + U * -(4 * r + 3)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := by
          rw [Real.exp_le_exp]
          have : (2 * r + 2 : ℝ) * 1 ≤ (2 * r + 2) * U := by gcongr
          nlinarith
  have hlast : 2 * Real.exp (-U - 1) < 1 / n := by
    have h1 : Real.exp (-U - 1) = Real.exp (-U) / Real.exp 1 := by rw [Real.exp_sub]
    have h2 : (2:ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have h3 : Real.exp (-(U:ℝ)) ≤ 1 / n := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ hn0 hn
    refine lt_of_lt_of_le ?_ h3
    rw [h1, mul_div_assoc', div_lt_iff₀ (Real.exp_pos 1), mul_comm]
    exact mul_lt_mul_of_pos_left h2 (Real.exp_pos _)
  linarith

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The sampling lemma with parameters inserted. -/
theorem sampling_num (D Y F : Finset G) (Λ : G → Finset G) {r U : ℕ} (hr : 2 ≤ r)
    (hUz : uZero r ≤ U) {H : ℝ} (hn : H ^ (r + 2) = Fintype.card G)
    (hUH : (U : ℝ) ^ (23 * r + 8) ≤ H) (hnU : (Fintype.card G : ℝ) ≤ Real.exp U)
    (hU : ∀ a, 1 ≤ a → a ≤ r → (∀ x : G, a • x = 0) ∨ ker G a ≤ U)
    (hΛ : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → Disjoint (Λ y) (Λ y')) (hΛy : ∀ y ∈ Y, y ∉ Λ y)
    (hΛc : ∀ y ∈ Y, (Λ y).card ≤ U)
    (hYc : Y.card = U ^ (23 * r + 7))
    (hD1 : H ^ r ≤ D.card * U) (hD2 : (D.card : ℝ) ≤ H ^ r * U)
    (hF : (F.card : ℝ) * (U : ℝ) ^ 40 ≤ H ^ 2)
    (he : ∀ y ∈ Y, (D.card : ℝ) ^ (r - 1) / (U : ℝ) ^ 3 ≤ (edges D r y).card) :
    0 ≤ theta r H U ∧ theta r H U ≤ 1 ∧
    pr (theta r H U) (fun B => ∀ y ∈ Y, ∀ E ∈ edges D r y, E ⊆ B → Spoiled D r Λ F B E)
      < 1 / (Fintype.card G : ℝ) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hz := hUz
  unfold uZero at hz
  generalize 3 ^ (4 * (s + 2) + 3) = w3 at hz
  have z1 : 2 * kOne (s + 2) ≤ U := by omega
  have z2 : 2 ^ (s + 2 + 1) * (s + 2) ≤ U := by omega
  have z3 : 2 * (s + 2) + (s + 2 + 1) ^ (2 * (s + 2)) ≤ U := by omega
  have z4 : (4 * (s + 2) + 2) ^ (2 * (s + 2) + 1) ≤ U := by omega
  have z5 : 8 * (s + 2 + 3) ≤ U := by omega
  have hU1 : 1 ≤ U := by omega
  have hUp : (0:ℝ) < U := by exact_mod_cast hU1
  have hU1' : (1:ℝ) ≤ U := by exact_mod_cast hU1
  have hH1 : 1 ≤ H := (one_le_pow₀ hU1').trans hUH
  have hHp : 0 < H := by linarith
  have hθ0 : 0 ≤ theta (s + 2) H U := by unfold theta; positivity
  have hθ1 : theta (s + 2) H U ≤ 1 := by
    unfold theta; rw [div_le_one (by positivity)]
    calc H = H ^ 1 * 1 := by ring
      _ ≤ H ^ (s + 2) * (U:ℝ) ^ 20 := by
          have := pow_le_pow_right₀ hH1 (by omega : 1 ≤ s + 2)
          have := one_le_pow₀ (n := 20) hU1'
          gcongr
  refine ⟨hθ0, hθ1, ?_⟩
  have hX : (D.card:ℝ) * theta (s + 2) H U ≤ H / (U:ℝ) ^ 19 := by
    calc (D.card:ℝ) * theta (s + 2) H U ≤ (H ^ (s + 2) * U) * theta (s + 2) H U := by gcongr
      _ = _ := by unfold theta; field_simp
  have hX1 : 1 ≤ H / (U:ℝ) ^ 19 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_right₀ hU1' (by omega)).trans hUH
  have hY : (Y.card : ℝ) = (U:ℝ) ^ (23 * (s + 2) + 7) := by rw [hYc]; push_cast; ring
  set R := U ^ (2 * (s + 2) + 2) with hR
  have hRr : (R:ℝ) = (U:ℝ) ^ (2 * (s + 2) + 2) := by rw [hR]; push_cast; ring
  have z2' : (2:ℝ) ^ (s + 2) * ((s + 2 : ℕ) : ℝ) * 2 ≤ U := by
    have : (2 ^ (s + 2 + 1) * (s + 2 : ℕ) : ℝ) ≤ U := by exact_mod_cast z2
    calc _ = (2 ^ (s + 2 + 1) * (s + 2 : ℕ) : ℝ) := by ring
      _ ≤ _ := this
  have hov : (Y.card : ℝ) * (2 ^ (s + 2) * ((s + 2 : ℕ) : ℝ)) *
      (theta (s + 2) H U * (H / (U:ℝ) ^ 19) ^ (s + 2 - 2)) ≤ 1 / 2 := by
    rw [theta_X_two s hHp hUp, hY, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    calc (U:ℝ) ^ (23 * (s + 2) + 7) * (2 ^ (s + 2) * ((s + 2 : ℕ) : ℝ)) * 2
        = (U:ℝ) ^ (23 * (s + 2) + 7) * (2 ^ (s + 2) * ((s + 2 : ℕ) : ℝ) * 2) := by ring
      _ ≤ (U:ℝ) ^ (23 * (s + 2) + 7) * U := by gcongr
      _ = (U:ℝ) ^ (23 * (s + 2) + 8) := by ring
      _ ≤ H := hUH
      _ ≤ H * (U:ℝ) ^ (19 * s + 20) := le_mul_of_one_le_right hHp.le (one_le_pow₀ hU1')
  have hRb : ((2 * (s + 2) + 1) * (U + 2 * (s + 2) + (s + 2 + 1) ^ (2 * (s + 2)))) ^ (2 * (s + 2) + 1)
      ≤ R := by
    calc _ ≤ ((2 * (s + 2) + 1) * (U + U)) ^ (2 * (s + 2) + 1) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = (4 * (s + 2) + 2) ^ (2 * (s + 2) + 1) * U ^ (2 * (s + 2) + 1) := by rw [← mul_pow]; congr 1; ring
      _ ≤ U * U ^ (2 * (s + 2) + 1) := by gcongr
      _ = R := by rw [hR]; ring
  have hRY : 2 * R ≤ Y.card := by
    rw [hYc, hR]
    calc 2 * U ^ (2 * (s + 2) + 2) ≤ U * U ^ (2 * (s + 2) + 2) := Nat.mul_le_mul_right _ (by omega)
      _ = U ^ (2 * (s + 2) + 3) := by ring
      _ ≤ _ := Nat.pow_le_pow_right hU1 (by omega)
  -- size of `D`
  have hbig : 2 * ((s + 2 : ℕ) : ℝ) * R * (U:ℝ) ^ 3 ≤ D.card := by
    have h1 : 2 * ((s + 2 : ℕ) : ℝ) ≤ U := by exact_mod_cast (by omega : 2 * (s + 2) ≤ U)
    have h2 : (2 * ((s + 2 : ℕ) : ℝ) * R * (U:ℝ) ^ 3) * U ≤ D.card * U := by
      calc _ ≤ (U * R * (U:ℝ) ^ 3) * U := by gcongr
        _ = (U:ℝ) ^ (2 * (s + 2) + 7) := by rw [hRr]; ring
        _ ≤ (U:ℝ) ^ (23 * (s + 2) + 8) := pow_le_pow_right₀ hU1' (by omega)
        _ ≤ H := hUH
        _ ≤ H ^ (s + 2) := le_self_pow₀ hH1 (by omega)
        _ ≤ _ := hD1
    exact le_of_mul_le_mul_right h2 hUp
  have hDp : (0:ℝ) < D.card := by
    have : (0:ℝ) < R := by rw [hRr]; positivity
    refine lt_of_lt_of_le ?_ hbig; positivity
  set e := (D.card : ℝ) ^ (s + 2 - 1) / (U : ℝ) ^ 3 with he'
  have hep : 0 < e := by positivity
  have hloss : ((s + 2 : ℕ) : ℝ) * R * (D.card : ℝ) ^ (s + 2 - 2) ≤ e / 2 := by
    rw [he', show s + 2 - 1 = (s + 2 - 2) + 1 by omega, pow_succ, div_div,
      le_div_iff₀ (by positivity)]
    calc _ = (D.card : ℝ) ^ (s + 2 - 2) * (2 * ((s + 2 : ℕ) : ℝ) * R * (U:ℝ) ^ 3) := by ring
      _ ≤ _ := by gcongr
  have hRY' : 2 * (R:ℝ) ≤ Y.card := by exact_mod_cast hRY
  have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg _
  have hmain := sampling D Y F Λ (u := U) (R := R) (θ := theta (s + 2) H U) (X := H / (U:ℝ) ^ 19)
    (e := e) (m := (Y.card / 2) * (e / 2)) hr hU hΛ hΛy hΛc hRb hθ0 hθ1 hX hX1 hov he (by omega)
    (by linarith) (by
      refine mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith))
  refine lt_of_le_of_lt hmain ?_
  have hn0 : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hc := cost_num s (M := Y.card) (f := F.card) hHp z1 hU1 hY (Nat.cast_nonneg _) hF
  have hc0 : 0 ≤ petalCost (s + 2) U (theta (s + 2) H U) (H / (U : ℝ) ^ 19) Y.card F.card := by
    unfold petalCost; positivity
  refine lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hc0 hc U) (by positivity))) ?_
  refine tail_num (s + 2) hr hUz hn0 hnU ?_
  -- the exponent
  have hbt : 1 / (U:ℝ) ^ (21 * s + 41) ≤ (D.card:ℝ) ^ (s + 2 - 1) * theta (s + 2) H U ^ (s + 2) := by
    have h1 : H ^ (s + 2) / U ≤ D.card := by rwa [div_le_iff₀ hUp]
    calc 1 / (U:ℝ) ^ (21 * s + 41) = (H ^ (s + 2) / U) ^ (s + 1) * theta (s + 2) H U ^ (s + 2) := by
          unfold theta
          rw [div_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          field_simp
          ring
      _ ≤ _ := by rw [show s + 2 - 1 = s + 1 by omega]; gcongr
  calc (U:ℝ) ^ (2 * (s + 2) + 5) / 8 = (U:ℝ) ^ (23 * (s + 2) + 7) / (8 * (U:ℝ) ^ 3) *
        (1 / (U:ℝ) ^ (21 * s + 41)) := by
        field_simp
        ring
    _ ≤ (U:ℝ) ^ (23 * (s + 2) + 7) / (8 * (U:ℝ) ^ 3) *
        ((D.card:ℝ) ^ (s + 2 - 1) * theta (s + 2) H U ^ (s + 2)) := by gcongr
    _ = _ := by rw [he', hY]; field_simp; ring

end

end ChaeLeeThreefoldSumsets
