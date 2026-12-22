import Conjectures.Erdos1033Defs

/-!
# Cubic factorization and the butterfly parameters

The scalar bound and its equality case are proved in Erdos1033Cut.
-/

namespace Erdos1033

noncomputable section

def U (L : ℝ) : ℝ := 2 + 1 / L
def V (L : ℝ) : ℝ := 1 + 2 / L
def W (L : ℝ) : ℝ := 2 * (L - 1) ^ 2
def F (y L : ℝ) : ℝ := 2 + (y - 1) / L
def detQ (L : ℝ) : ℝ := 4 * U L * W L - (V L) ^ 2

def Q (y L a c : ℝ) : ℝ :=
  F y L * a + c - U L * a ^ 2 - V L * a * c - W L * c ^ 2

/-- Cubic polynomial `R(y, L) = L^2 * (Δ - 2 * (W F^2 + U - V F))`. -/
def Rpoly (y L : ℝ) : ℝ :=
  4 * (L - 1) ^ 2 * ((6 - 4 * y) * L - (y - 1) ^ 2) - L ^ 2 + 2 * y * L + 4 * (y - 2)

/-- Coefficients of `Rpoly y L = b3 y * L^3 + b2 y * L^2 + b1 y * L + b0 y`. -/
def b3 (y : ℝ) : ℝ := 24 - 16 * y
def b2 (y : ℝ) : ℝ := -4 * y ^ 2 + 40 * y - 53
def b1 (y : ℝ) : ℝ := 8 * y ^ 2 - 30 * y + 32
def b0 (y : ℝ) : ℝ := -4 * y ^ 2 + 12 * y - 12

lemma Rpoly_coeffs (y L : ℝ) :
    Rpoly y L = b3 y * L ^ 3 + b2 y * L ^ 2 + b1 y * L + b0 y := by
  unfold Rpoly b3 b2 b1 b0
  ring

lemma Rpoly_eq_unconstrained {y L : ℝ} (hL : L ≠ 0) :
    Rpoly y L = L ^ 2 * (detQ L - 2 * (W L * (F y L) ^ 2 + U L - V L * F y L)) := by
  unfold Rpoly detQ U V W F
  field_simp [hL]
  ring

/-- The cubic discriminant of `R(y, L)` in `L` equals `4 * P(y)`. -/
theorem Rpoly_discriminant (y : ℝ) :
    (b2 y) ^ 2 * (b1 y) ^ 2 - 4 * b3 y * (b1 y) ^ 3 - 4 * (b2 y) ^ 3 * b0 y -
      27 * (b3 y) ^ 2 * (b0 y) ^ 2 + 18 * b3 y * b2 y * b1 y * b0 y = 4 * P y := by
  unfold b3 b2 b1 b0 P
  ring

lemma four_U_half_sub_Q (y L a c : ℝ) :
    4 * U L * (1 / 2 - Q y L a c) =
      (2 * U L * a + V L * c - F y L) ^ 2 + (2 * U L - (F y L) ^ 2) +
        2 * (F y L * V L - 2 * U L) * c + detQ L * c ^ 2 := by
  unfold Q detQ
  ring

lemma boundary_identity (L r c h : ℝ) (hL : L = 1 + r) (hL0 : L ≠ 0) :
    L * (1 / 2 - Q (3 / 2 - 2 * h) L (1 / 2 - h - c) c) =
      r * (1 + 2 * r + 2 * r ^ 2) * c ^ 2 +
        (h - r * (1 / 2 - 3 * h)) * c + h * (1 / 2 + h + 2 * r * h) := by
  subst hL
  unfold Q U V W F
  field_simp [hL0]
  ring

/-- Helper Hessian/quadratic denominator `D2 = b2^2 - 3 b3 b1` at `yConst`. -/
def D2 (y : ℝ) : ℝ := (b2 y) ^ 2 - 3 * b3 y * b1 y

/-- Exact double root `L₀` of `R(yConst, L)`. -/
def L0 : ℝ :=
  (9 * b3 yConst * b0 yConst - b2 yConst * b1 yConst) / (2 * D2 yConst)

/-- The simple root `L₁` of `R(yConst, L)`. -/
def L1 : ℝ := -b2 yConst / b3 yConst - 2 * L0

lemma b3_bounds : (5779643 / 10 ^ 7 : ℝ) < b3 yConst ∧ b3 yConst < (5779644 / 10 ^ 7 : ℝ) := by
  unfold b3
  have h1 := yConst_gt; have h2 := yConst_lt
  constructor <;> linarith

lemma b2_bounds : (-30166571 / 10 ^ 7 : ℝ) < b2 yConst ∧ b2 yConst < (-30166570 / 10 ^ 7 : ℝ) := by
  unfold b2
  have h1 := yConst_gt; have h2 := yConst_lt
  constructor <;> nlinarith

lemma b1_bounds : (52271754 / 10 ^ 7 : ℝ) < b1 yConst ∧ b1 yConst < (52271755 / 10 ^ 7 : ℝ) := by
  unfold b1
  have h1 := yConst_gt; have h2 := yConst_lt
  constructor <;> nlinarith

lemma b0_bounds : (-30052195 / 10 ^ 7 : ℝ) < b0 yConst ∧ b0 yConst < (-30052194 / 10 ^ 7 : ℝ) := by
  unfold b0
  have h1 := yConst_gt; have h2 := yConst_lt
  constructor <;> nlinarith

private lemma y_tight :
    (14638772269613257 / 10 ^ 16 : ℝ) < yConst ∧
      yConst < (14638772269613258 / 10 ^ 16 : ℝ) := by
  have hmem : yConst ∈ Set.Icc yLo yHi := ⟨yConst_gt.le, yConst_lt.le⟩
  constructor
  · apply (strictMonoOn_P.lt_iff_lt (by norm_num [yLo, yHi]) hmem).mp
    rw [P_yConst]
    norm_num [P]
  · apply (strictMonoOn_P.lt_iff_lt hmem (by norm_num [yLo, yHi])).mp
    rw [P_yConst]
    norm_num [P]

private lemma y_powers (n : ℕ) (hn : n ≠ 0) :
    (14638772269613257 / 10 ^ 16 : ℝ) ^ n < yConst ^ n ∧
      yConst ^ n < (14638772269613258 / 10 ^ 16 : ℝ) ^ n :=
  ⟨pow_lt_pow_left₀ y_tight.1 (by norm_num) hn,
    pow_lt_pow_left₀ y_tight.2 (by linarith [yConst_gt]) hn⟩

lemma D2_bounds : (368563 / 10 ^ 7 : ℝ) < D2 yConst ∧ D2 yConst < (368564 / 10 ^ 7 : ℝ) := by
  unfold D2 b3 b2 b1
  obtain ⟨h1, h2⟩ := y_tight
  obtain ⟨h3, h4⟩ := y_powers 2 (by decide)
  obtain ⟨h5, h6⟩ := y_powers 3 (by decide)
  obtain ⟨h7, h8⟩ := y_powers 4 (by decide)
  constructor <;> linarith

lemma L0_bounds : (1850538 / 10 ^ 6 : ℝ) < L0 ∧ L0 < (1850540 / 10 ^ 6 : ℝ) := by
  unfold L0
  have hden : 0 < 2 * D2 yConst := by linarith [D2_bounds.1]
  rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
  unfold D2 b0 b1 b2 b3
  obtain ⟨h1, h2⟩ := y_tight
  obtain ⟨h3, h4⟩ := y_powers 2 (by decide)
  obtain ⟨h5, h6⟩ := y_powers 3 (by decide)
  obtain ⟨h7, h8⟩ := y_powers 4 (by decide)
  constructor <;> linarith

/-- Whenever a cubic `b3*L^3 + b2*L^2 + b1*L + b0` has discriminant `0`, it factors as
`b3 * (L - L0)^2 * (L - L1)` with `L0 = (9 b3 b0 - b2 b1) / (2 (b2^2 - 3 b3 b1))`. -/
lemma cubic_double_root_factor {c3 c2 c1 c0 L : ℝ}
    (hc3 : c3 ≠ 0) (hD : c2 ^ 2 - 3 * c3 * c1 ≠ 0)
    (hdisc : c2 ^ 2 * c1 ^ 2 - 4 * c3 * c1 ^ 3 - 4 * c2 ^ 3 * c0 -
      27 * c3 ^ 2 * c0 ^ 2 + 18 * c3 * c2 * c1 * c0 = 0) :
    let r0 := (9 * c3 * c0 - c2 * c1) / (2 * (c2 ^ 2 - 3 * c3 * c1))
    let r1 := -c2 / c3 - 2 * r0
    c3 * L ^ 3 + c2 * L ^ 2 + c1 * L + c0 = c3 * (L - r0) ^ 2 * (L - r1) := by
  intro r0 r1
  have h2D : 2 * (c2 ^ 2 - 3 * c3 * c1) ≠ 0 := mul_ne_zero two_ne_zero hD
  have hr : 2 * (c2 ^ 2 - 3 * c3 * c1) * r0 = 9 * c3 * c0 - c2 * c1 :=
    mul_div_cancel₀ _ h2D
  have hp : 3 * c3 * r0 ^ 2 + 2 * c2 * r0 + c1 = 0 := by
    apply (mul_eq_zero.mp (show (2 * (c2 ^ 2 - 3 * c3 * c1)) ^ 2 *
      (3 * c3 * r0 ^ 2 + 2 * c2 * r0 + c1) = 0 from ?_)).resolve_left (pow_ne_zero _ h2D)
    linear_combination -9 * c3 * hdisc +
      (3 * c3 * (2 * (c2 ^ 2 - 3 * c3 * c1) * r0 + (9 * c3 * c0 - c2 * c1)) +
        4 * c2 * (c2 ^ 2 - 3 * c3 * c1)) * hr
  have h0 : c3 * r0 ^ 3 + c2 * r0 ^ 2 + c1 * r0 + c0 = 0 := by
    apply (mul_eq_zero.mp (show (9 * c3) *
      (c3 * r0 ^ 3 + c2 * r0 ^ 2 + c1 * r0 + c0) = 0 from ?_)).resolve_left (by positivity)
    linear_combination (3 * c3 * r0 + c2) * hp - hr
  have hlin : c3 * (L - r1) = c3 * L + c2 + 2 * c3 * r0 := by
    dsimp only [r1]
    field_simp
    ring
  rw [mul_right_comm c3 ((L - r0) ^ 2) (L - r1), hlin]
  linear_combination (L - r0) * hp + h0

lemma Rpoly_factor (L : ℝ) :
    Rpoly yConst L = b3 yConst * (L - L0) ^ 2 * (L - L1) := by
  rw [Rpoly_coeffs]
  have hc3 : b3 yConst ≠ 0 := by linarith [b3_bounds.1]
  have hD : D2 yConst ≠ 0 := by linarith [D2_bounds.1]
  exact cubic_double_root_factor hc3 hD (by rw [Rpoly_discriminant, P_yConst, mul_zero])

lemma Rpoly_opt : Rpoly yConst L0 = 0 := by simp [Rpoly_factor]

lemma Rpoly_151_neg : Rpoly yConst (151 / 100) < 0 := by
  rw [Rpoly_coeffs]
  have ⟨h3l, h3u⟩ := b3_bounds
  have ⟨h2l, h2u⟩ := b2_bounds
  have ⟨h1l, h1u⟩ := b1_bounds
  have ⟨h0l, h0u⟩ := b0_bounds
  linarith

lemma Rpoly_152_pos : 0 < Rpoly yConst (152 / 100) := by
  rw [Rpoly_coeffs]
  have ⟨h3l, h3u⟩ := b3_bounds
  have ⟨h2l, h2u⟩ := b2_bounds
  have ⟨h1l, h1u⟩ := b1_bounds
  have ⟨h0l, h0u⟩ := b0_bounds
  linarith

/-- Optimal butterfly construction parameters at `(yConst, L0)`. -/
def aOpt : ℝ := (2 * W L0 * F yConst L0 - V L0) / detQ L0
def cOpt : ℝ := (2 * U L0 - V L0 * F yConst L0) / detQ L0
def tOpt : ℝ := aOpt + cOpt
def sOpt : ℝ := (L0 - 1) * cOpt
def DOpt : ℝ := yConst - 2 * tOpt
def xOpt : ℝ := cOpt + sOpt
def mOpt : ℝ := aOpt * (1 - aOpt - DOpt) / xOpt
def pOpt : ℝ := cOpt - sOpt + mOpt
def wOpt : ℝ := 1 - aOpt - pOpt - xOpt
def thetaOpt : ℝ := 1 - mOpt / aOpt

lemma U_L0_bounds : (254038 / 10 ^ 5 : ℝ) < U L0 ∧ U L0 < (254039 / 10 ^ 5 : ℝ) := by
  unfold U
  have ⟨hL1, hL2⟩ := L0_bounds
  have hLpos : 0 < L0 := by linarith
  constructor
  · rw [show (254038 / 10 ^ 5 : ℝ) = 2 + 54038 / 10 ^ 5 by norm_num]
    have : (54038 / 10 ^ 5 : ℝ) < 1 / L0 := by rw [lt_div_iff₀ hLpos]; linarith
    linarith
  · rw [show (254039 / 10 ^ 5 : ℝ) = 2 + 54039 / 10 ^ 5 by norm_num]
    have : 1 / L0 < (54039 / 10 ^ 5 : ℝ) := by rw [div_lt_iff₀ hLpos]; linarith
    linarith

lemma V_L0_bounds : (208076 / 10 ^ 5 : ℝ) < V L0 ∧ V L0 < (208078 / 10 ^ 5 : ℝ) := by
  unfold V
  have ⟨hL1, hL2⟩ := L0_bounds
  have hLpos : 0 < L0 := by linarith
  constructor
  · have : (108076 / 10 ^ 5 : ℝ) < 2 / L0 := by rw [lt_div_iff₀ hLpos]; linarith
    linarith
  · have : 2 / L0 < (108078 / 10 ^ 5 : ℝ) := by rw [div_lt_iff₀ hLpos]; linarith
    linarith

lemma W_L0_bounds : (144682 / 10 ^ 5 : ℝ) < W L0 ∧ W L0 < (144685 / 10 ^ 5 : ℝ) := by
  unfold W
  have ⟨hL1, hL2⟩ := L0_bounds
  constructor <;> nlinarith

lemma F_L0_bounds : (225067 / 10 ^ 5 : ℝ) < F yConst L0 ∧ F yConst L0 < (225068 / 10 ^ 5 : ℝ) := by
  unfold F
  have ⟨hL1, hL2⟩ := L0_bounds
  have hLpos : 0 < L0 := by linarith
  have hy1 := yConst_gt; have hy2 := yConst_lt
  constructor
  · have : (25067 / 10 ^ 5 : ℝ) < (yConst - 1) / L0 := by rw [lt_div_iff₀ hLpos]; linarith
    linarith
  · have : (yConst - 1) / L0 < (25068 / 10 ^ 5 : ℝ) := by rw [div_lt_iff₀ hLpos]; linarith
    linarith

lemma detQ_L0_bounds : (10372 / 10 ^ 3 : ℝ) < detQ L0 ∧ detQ L0 < (10373 / 10 ^ 3 : ℝ) := by
  unfold detQ
  have ⟨hU1, hU2⟩ := U_L0_bounds
  have ⟨hV1, hV2⟩ := V_L0_bounds
  have ⟨hW1, hW2⟩ := W_L0_bounds
  constructor <;> nlinarith

lemma aOpt_bounds : (4272 / 10 ^ 4 : ℝ) < aOpt ∧ aOpt < (4274 / 10 ^ 4 : ℝ) := by
  unfold aOpt
  have ⟨hV1, hV2⟩ := V_L0_bounds
  have ⟨hW1, hW2⟩ := W_L0_bounds
  have ⟨hF1, hF2⟩ := F_L0_bounds
  have ⟨hd1, hd2⟩ := detQ_L0_bounds
  have hdpos : 0 < detQ L0 := by linarith
  rw [lt_div_iff₀ hdpos, div_lt_iff₀ hdpos]
  constructor <;> nlinarith

lemma cOpt_bounds : (383 / 10 ^ 4 : ℝ) < cOpt ∧ cOpt < (384 / 10 ^ 4 : ℝ) := by
  unfold cOpt
  have ⟨hU1, hU2⟩ := U_L0_bounds
  have ⟨hV1, hV2⟩ := V_L0_bounds
  have ⟨hF1, hF2⟩ := F_L0_bounds
  have ⟨hd1, hd2⟩ := detQ_L0_bounds
  have hdpos : 0 < detQ L0 := by linarith
  rw [lt_div_iff₀ hdpos, div_lt_iff₀ hdpos]
  constructor <;> nlinarith

lemma xOpt_eq : xOpt = cOpt * L0 := by
  unfold xOpt sOpt
  ring

lemma xOpt_bounds : (708 / 10 ^ 4 : ℝ) < xOpt ∧ xOpt < (711 / 10 ^ 4 : ℝ) := by
  rw [xOpt_eq]
  have ⟨hc1, hc2⟩ := cOpt_bounds
  have ⟨hL1, hL2⟩ := L0_bounds
  constructor <;> nlinarith

lemma DOpt_bounds : (5322 / 10 ^ 4 : ℝ) < DOpt ∧ DOpt < (5329 / 10 ^ 4 : ℝ) := by
  unfold DOpt tOpt
  have ⟨ha1, ha2⟩ := aOpt_bounds
  have ⟨hc1, hc2⟩ := cOpt_bounds
  have hy1 := yConst_gt; have hy2 := yConst_lt
  constructor <;> linarith

lemma mOpt_bounds : (239 / 10 ^ 3 : ℝ) < mOpt ∧ mOpt < (245 / 10 ^ 3 : ℝ) := by
  have ha := aOpt_bounds
  have hc := cOpt_bounds
  have hx := xOpt_bounds
  have hh : 0 < xOpt := by linarith [hx.1]
  have h : 1 - aOpt - DOpt = 1 + aOpt + 2 * cOpt - yConst := by
    unfold DOpt tOpt
    ring
  unfold mOpt
  rw [h, lt_div_iff₀ hh, div_lt_iff₀ hh]
  have hb : (3992 / 10 ^ 5 : ℝ) < 1 + aOpt + 2 * cOpt - yConst ∧
      1 + aOpt + 2 * cOpt - yConst < (4033 / 10 ^ 5 : ℝ) :=
    ⟨by linarith [ha.1, hc.1, yConst_lt], by linarith [ha.2, hc.2, yConst_gt]⟩
  constructor
  · nlinarith [hb.1, ha.1, hx.2]
  · nlinarith [hb.1, hb.2, ha.2, hx.1]

lemma pOpt_bounds : (244 / 10 ^ 3 : ℝ) < pOpt ∧ pOpt < (251 / 10 ^ 3 : ℝ) := by
  unfold pOpt sOpt
  have ⟨hc1, hc2⟩ := cOpt_bounds
  have ⟨hL1, hL2⟩ := L0_bounds
  have ⟨hm1, hm2⟩ := mOpt_bounds
  constructor <;> nlinarith

lemma wOpt_bounds : (250 / 10 ^ 3 : ℝ) < wOpt ∧ wOpt < (258 / 10 ^ 3 : ℝ) := by
  unfold wOpt
  have ⟨ha1, ha2⟩ := aOpt_bounds
  have ⟨hp1, hp2⟩ := pOpt_bounds
  have ⟨hx1, hx2⟩ := xOpt_bounds
  constructor <;> linarith

/-- Key strict inequalities needed for the butterfly upper-bound rounding in `PROOF.md`. -/
lemma butterfly_feasibility :
    0 < aOpt ∧ 0 < pOpt ∧ 0 < xOpt ∧ aOpt / xOpt < 7 ∧
    0 < thetaOpt ∧ thetaOpt < 1 ∧ 0 < cOpt ∧ cOpt < wOpt ∧
    (1 / 4 : ℝ) < wOpt ∧ 3 * tOpt < yConst := by
  have ⟨ha1, ha2⟩ := aOpt_bounds
  have ⟨hc1, hc2⟩ := cOpt_bounds
  have ⟨hp1, hp2⟩ := pOpt_bounds
  have ⟨hx1, hx2⟩ := xOpt_bounds
  have ⟨hm1, hm2⟩ := mOpt_bounds
  have ⟨hw1, hw2⟩ := wOpt_bounds
  have hy1 := yConst_gt
  have hax : aOpt / xOpt < 7 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have htheta1 : 0 < thetaOpt := by
    unfold thetaOpt
    have : mOpt / aOpt < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have htheta2 : thetaOpt < 1 := by
    unfold thetaOpt
    have : 0 < mOpt / aOpt := div_pos (by linarith) (by linarith)
    linarith
  refine ⟨by linarith, by linarith, by linarith, hax, htheta1, htheta2,
    by linarith, by linarith, ?_, ?_⟩
  · linarith
  · unfold tOpt; linarith

/-- The weighted mean degree of the butterfly equals the quadratic objective. -/
lemma mean_degree_eq_Q :
    aOpt * DOpt + (1 - aOpt) * tOpt + sOpt * (pOpt - xOpt) = Q yConst L0 aOpt cOpt := by
  have hLpos : L0 ≠ 0 := by linarith [L0_bounds.1]
  unfold Q U V W F pOpt mOpt DOpt tOpt sOpt
  rw [xOpt_eq]
  have hcpos : cOpt ≠ 0 := by have ⟨h, _⟩ := cOpt_bounds; linarith
  field_simp [hLpos, hcpos]
  ring

end

end Erdos1033
