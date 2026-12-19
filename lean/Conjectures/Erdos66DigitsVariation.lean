module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsVariation.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsColumns

/-! Variation of the ideal weights on adjacent whole columns. -/

@[expose] public section

open Real
noncomputable section

namespace Erdos66.Digit

def rounded (d x : ℕ) := d * (x / d)

def InColumn (q a x : ℕ) : Prop := q*a ≤ x ∧ x < q*(a+1)

theorem in_column {q x : ℕ} (hx : x < q) (a : ℕ) :
    InColumn q a (x + q*a) := by
  unfold InColumn
  rw [Nat.mul_succ]
  omega

theorem InColumn.round {q a x d : ℕ} (h : InColumn q a x) (hd : d ∣ q) :
    InColumn q a (rounded d x) := by
  have hl : d ∣ q*a := dvd_mul_of_dvd_left hd a
  refine ⟨?_, lt_of_le_of_lt (Nat.mul_div_le _ _) h.2⟩
  unfold rounded
  calc
    q*a = d * (q*a / d) := (Nat.mul_div_cancel' hl).symm
    _ ≤ d * (x / d) := Nat.mul_le_mul_left _ (Nat.div_le_div_right h.1)

theorem InColumn.lower {q a x k : ℕ} (h : InColumn q a x) (hk : k ≤ a) : q*k ≤ x :=
  (Nat.mul_le_mul_left q hk).trans h.1

theorem InColumn.close {q a b x y : ℕ} (hx : InColumn q a x) (hy : InColumn q b y)
    (hab : a ≤ b+1) : x ≤ y + 2*q := by
  have hh := hx.2.trans_le (Nat.mul_le_mul_left q (Nat.succ_le_succ hab))
  rw [Nat.mul_succ, Nat.mul_succ] at hh
  have h := hy.1
  omega

theorem ratio_of_columns {q a b x y k : ℕ} {η : ℝ}
    (hη : 0 ≤ η) (hk : 2 ≤ η*k) (hkb : k ≤ b)
    (hx : InColumn q a x) (hy : InColumn q b y) (hab : a ≤ b+1) :
    (x : ℝ) ≤ (1+η) * y := by
  have hu : (x : ℝ) ≤ y + 2*(q : ℝ) := by exact_mod_cast hx.close hy hab
  have hl : (q : ℝ) * k ≤ (y : ℝ) := by exact_mod_cast hy.lower hkb
  have hc : 2*(q : ℝ) ≤ η*y := calc
    _ ≤ (η*(k : ℝ))*q := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg q)
    _ = η*(q*k : ℝ) := by ring
    _ ≤ η*y := mul_le_mul_of_nonneg_left hl hη
  linarith

theorem log_relative {x y η : ℝ} (hx : 0 ≤ x) (hy : 2 ≤ y)
    (hη : 0 ≤ η) (hxy : x ≤ (1+η) * y) :
    log (x+2) ≤ (1+η) * log (y+2) := by
  have h₂ : 1 ≤ log (y+2) := by
    calc
      1 ≤ log (2*2) := by
        rw [log_mul (by norm_num) (by norm_num)]
        linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
      _ ≤ _ := log_le_log (by norm_num) (by linarith)
  calc
    log (x+2) ≤ log ((1+η)*(y+2)) :=
      log_le_log (by linarith) (by linarith)
    _ = log (1+η) + log (y+2) := log_mul (by linarith) (by linarith)
    _ ≤ _ := by
      linarith [log_le_sub_one_of_pos (by linarith : 0 < 1+η),
        mul_le_mul_of_nonneg_left h₂ hη]

theorem weight_relative {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η)
    {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hxy : (x : ℝ) ≤ (1+η) * y)
    (hyx : (y : ℝ) ≤ (1+η) * x) :
    weight c x ≤ (1+η) * weight c y := by
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hy' : (2:ℝ) ≤ y := by exact_mod_cast hy
  have hlog := log_relative (by linarith) hy' hη hxy
  have hl : 0 ≤ log ((y : ℝ)+2) := log_nonneg (by linarith)
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (weight_nonneg _ _))
  rw [weight_sq hc, mul_pow, weight_sq hc, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ c * ((1+η) * log ((y : ℝ)+2)) * (π * ((1+η)*x)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog hc.le)
        (mul_le_mul_of_nonneg_left hyx pi_pos.le) (by positivity) (by positivity)
    _ = _ := by ring

theorem weight_close {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η)
    {q a b x y k : ℕ} (hq : 0 < q) (hk : 2 ≤ k) (he : 2 ≤ η*k)
    (hka : k ≤ a) (hkb : k ≤ b) (ha : a ≤ b+1) (hb : b ≤ a+1)
    (hx : InColumn q a x) (hy : InColumn q b y) :
    weight c x ≤ (1+η) * weight c y := by
  have hl : 2 ≤ q*k := hk.trans (Nat.le_mul_of_pos_left _ hq)
  exact weight_relative hc hη (hl.trans (hx.lower hka)) (hl.trans (hy.lower hkb))
    (ratio_of_columns hη he hkb hx hy ha) (ratio_of_columns hη he hka hy hx hb)

theorem weight_sq_small {c : ℝ} (hc : 0 < c) {x n d : ℕ}
    (hd : 0 < d) (hlo : d ≤ x) (hhi : x ≤ n) :
    weight c x ^ 2 ≤ c * log ((n : ℝ)+2) / d := by
  have hx := hd.trans_le hlo
  have hlo' : (d : ℝ) ≤ x := by exact_mod_cast hlo
  have hhi' : (x : ℝ) ≤ n := by exact_mod_cast hhi
  have hlog := log_le_log (by positivity : (0:ℝ) < x+2) (show (x:ℝ)+2 ≤ n+2 by linarith)
  have hl : 0 ≤ log ((n : ℝ)+2) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hπ : (1:ℝ) ≤ π := by linarith [two_le_pi]
  rw [weight_sq hc, div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hlog hc.le)
    (hlo'.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hπ)) (by positivity) (by positivity)

theorem weight_pair_small {c : ℝ} (hc : 0 < c) {x y n q k : ℕ}
    (hq : 0 < q) (hk : 0 < k) (hx : q*k ≤ x) (hy : q*k ≤ y)
    (hxn : x ≤ n) (hyn : y ≤ n) :
    weight c x * weight c y ≤ (c * log ((n : ℝ)+2) / k) / q := by
  have h₁ := weight_sq_small hc (Nat.mul_pos hq hk) hx hxn
  have h₂ := weight_sq_small hc (Nat.mul_pos hq hk) hy hyn
  rw [div_div]
  rw [Nat.cast_mul] at h₁ h₂
  rw [mul_comm (k : ℝ) (q : ℝ)]
  nlinarith [sq_nonneg (weight c x - weight c y)]

end Erdos66.Digit
