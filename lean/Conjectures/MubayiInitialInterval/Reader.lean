import Conjectures.MubayiInitialInterval.Tree

/-!
# The maximum of a weighted sum of cubic components

This is the finite case of Theorem 3.6 of Li and Liu, with the path exchanges replaced by the
successor and predecessor maps of the path.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset

namespace MubayiInitialInterval

theorem fin3_sum (g : Fin 3 → ℝ) (τ : Fin 3) : ∑ σ, g σ = g τ + g (τ + 1) + g (τ + 2) := by
  rw [Fin.sum_univ_three]; fin_cases τ <;> simp <;> ring

/-! ## Deficits of the controls -/

section deficits
variable {I : Type} [Fintype I] {X : Fin 3 → I → ℝ}

theorem ctl_deficit (f : I → I) (τ : Fin 3) (hs : ∑ σ, cls X σ = 3) :
    1 - Hval f τ X = (cls X τ - 1) ^ 2 * (4 - cls X τ) / 4
      + ∑ i, X τ i * (X (τ + 1) (f i) - X (τ + 2) (f i)
          - (cls X (τ + 1) - cls X (τ + 2)) / 2) ^ 2 := by
  rw [fin3_sum _ τ] at hs
  have h1 : Hval f τ X = ∑ i, X τ i * (((3 - cls X τ) / 2) ^ 2 - (X (τ + 1) (f i)
      - X (τ + 2) (f i) - (cls X (τ + 1) - cls X (τ + 2)) / 2) ^ 2) := by
    unfold Hval
    refine sum_congr rfl fun i _ => ?_
    rw [show cls X τ = 3 - cls X (τ + 1) - cls X (τ + 2) by linarith]
    ring
  rw [h1]
  simp only [mul_sub (X τ _), sum_sub_distrib, ← sum_mul]
  rw [show ∑ i, X τ i = cls X τ from rfl]
  ring

theorem cls_nonneg (hX : ∀ τ i, 0 ≤ X τ i) (τ : Fin 3) : 0 ≤ cls X τ := sum_nonneg fun _ _ => hX _ _

theorem le_cls (hX : ∀ τ i, 0 ≤ X τ i) (τ : Fin 3) (i : I) : X τ i ≤ cls X τ :=
  single_le_sum (f := X τ) (fun _ _ => hX _ _) (mem_univ i)

theorem ctl_ge (hX : ∀ τ i, 0 ≤ X τ i) (f : I → I) (τ : Fin 3) (hs : ∑ σ, cls X σ = 3) :
    (cls X τ - 1) ^ 2 / 4 ≤ 1 - Hval f τ X := by
  rw [ctl_deficit f τ hs]
  rw [fin3_sum _ τ] at hs
  have h1 : 0 ≤ ∑ i, X τ i * (X (τ + 1) (f i) - X (τ + 2) (f i)
          - (cls X (τ + 1) - cls X (τ + 2)) / 2) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hX _ _) (sq_nonneg _)
  have h2 : cls X τ ≤ 3 := by linarith [cls_nonneg hX (τ + 1), cls_nonneg hX (τ + 2)]
  have := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 4 - cls X τ by linarith)
    (sq_nonneg (cls X τ - 1))
  linarith

/-- Each type rescaled to total weight one. -/
noncomputable def nrm (X : Fin 3 → I → ℝ) : Fin 3 → I → ℝ := fun τ i => X τ i / cls X τ

theorem nrm_nonneg (hX : ∀ τ i, 0 ≤ X τ i) (τ : Fin 3) (i : I) : 0 ≤ nrm X τ i :=
  div_nonneg (hX _ _) (cls_nonneg hX _)

theorem cls_nrm (hp : ∀ τ, 0 < cls X τ) (τ : Fin 3) : cls (nrm X) τ = 1 := by
  change ∑ i, X τ i / cls X τ = 1
  rw [← sum_div]; exact div_self (hp τ).ne'

/-- The square of one normalized control. -/
noncomputable def sqt (f : I → I) (τ : Fin 3) (X : Fin 3 → I → ℝ) : ℝ :=
  ∑ i, X τ i * (X (τ + 1) (f i) - X (τ + 2) (f i)) ^ 2

theorem sqt_sum (f : I → I) (X : Fin 3 → I → ℝ) : ∑ τ, sqt f τ X = ∑ i, DD X i (f i) := by
  unfold sqt
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three]; rfl

theorem sqt_le_one (hX : ∀ τ i, 0 ≤ X τ i) (hp : ∀ τ, cls X τ = 1) (f : I → I) (τ : Fin 3) :
    sqt f τ X ≤ 1 := by
  rw [← hp τ]
  refine sum_le_sum fun i _ => ?_
  have h1 := le_cls hX (τ + 1) (f i)
  have h2 := le_cls hX (τ + 2) (f i)
  rw [hp] at h1 h2
  refine mul_le_of_le_one_right (hX _ _) ?_
  rw [sq_le_one_iff_abs_le_one, abs_le]
  constructor <;> linarith [hX (τ + 1) (f i), hX (τ + 2) (f i)]

theorem sqt_nrm_le (hX : ∀ τ i, 0 ≤ X τ i) (hp : ∀ τ, 1 / 2 ≤ cls X τ) (hs : ∑ σ, cls X σ = 3)
    (f : I → I) (τ : Fin 3) :
    sqt f τ (nrm X) ≤ 16 * (1 - Hval f τ X) + 2 * (cls X (τ + 1) - cls X (τ + 2)) ^ 2 := by
  have hA := hp τ
  have hB := hp (τ + 1)
  have hC := hp (τ + 2)
  have e := ctl_deficit f τ hs
  have h3 : cls X τ ≤ 3 := by
    rw [fin3_sum _ τ] at hs; linarith
  set A := cls X τ with hAd
  set B := cls X (τ + 1) with hBd
  set C := cls X (τ + 2) with hCd
  have h0 : 0 ≤ (A - 1) ^ 2 * (4 - A) / 4 := by
    have : 0 ≤ 4 - A := by linarith
    positivity
  have key : ∀ i, nrm X τ i * (nrm X (τ + 1) (f i) - nrm X (τ + 2) (f i)) ^ 2
      ≤ 16 * (X τ i * (X (τ + 1) (f i) - X (τ + 2) (f i) - (B - C) / 2) ^ 2)
        + 2 * (B - C) ^ 2 * (X τ i / A) := by
    intro i
    have hb := hX (τ + 1) (f i)
    have hc := hX (τ + 2) (f i)
    have hc' := le_cls hX (τ + 2) (f i)
    have ha := hX τ i
    change X τ i / A * (X (τ + 1) (f i) / B - X (τ + 2) (f i) / C) ^ 2 ≤ _
    set b := X (τ + 1) (f i)
    set c := X (τ + 2) (f i)
    have hA0 : 0 < A := by linarith
    have hB0 : 0 < B := by linarith
    have hC0 : 0 < C := by linarith
    have hr0 : 0 ≤ c / C := by positivity
    have hr1 : c / C ≤ 1 := by rw [div_le_one hC0]; exact hc'
    have e1 : b / B - c / C = (b - c - (B - C) / 2) / B + (B - C) / B * (1 / 2 - c / C) := by
      field_simp; ring
    have hBi : 1 / B ≤ 2 := by rw [div_le_iff₀ hB0]; linarith
    have hAi : 1 / A ≤ 2 := by rw [div_le_iff₀ hA0]; linarith
    have hBi0 : 0 < 1 / B := by positivity
    have hBi2 : (1 / B) ^ 2 ≤ 4 := by nlinarith
    have hq : (1 / 2 - c / C) ^ 2 ≤ 1 / 4 := by nlinarith
    have e2 : (b / B - c / C) ^ 2 ≤ 8 * (b - c - (B - C) / 2) ^ 2 + 2 * (B - C) ^ 2 := by
      rw [e1]
      have g1 : ((b - c - (B - C) / 2) / B) ^ 2 ≤ 4 * (b - c - (B - C) / 2) ^ 2 := by
        rw [div_eq_mul_one_div, mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right hBi2 (sq_nonneg _)
      have g2 : ((B - C) / B * (1 / 2 - c / C)) ^ 2 ≤ (B - C) ^ 2 := by
        rw [div_eq_mul_one_div, mul_pow, mul_pow, mul_assoc]
        refine mul_le_of_le_one_right (sq_nonneg _) ?_
        calc (1 / B) ^ 2 * (1 / 2 - c / C) ^ 2 ≤ 4 * (1 / 4) :=
              mul_le_mul hBi2 hq (sq_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      nlinarith [sq_nonneg ((b - c - (B - C) / 2) / B - (B - C) / B * (1 / 2 - c / C))]
    have ha' : 0 ≤ X τ i / A := by positivity
    have g3 := mul_le_mul_of_nonneg_left e2 ha'
    have g4 : X τ i / A * (8 * (b - c - (B - C) / 2) ^ 2)
        ≤ 16 * (X τ i * (b - c - (B - C) / 2) ^ 2) := by
      have : X τ i / A ≤ 2 * X τ i := by
        rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right hAi ha
      have := mul_le_mul_of_nonneg_right this (sq_nonneg (b - c - (B - C) / 2))
      linarith
    linarith
  have h1 := sum_le_sum fun i (_ : i ∈ (univ : Finset I)) => key i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div,
    show (∑ i, X τ i) = A from rfl, div_self (by linarith), mul_one] at h1
  unfold sqt
  linarith

end deficits

/-! ## The upper bound -/

section upper
variable {h : ℕ} {d : ℕ → ℕ} {X : Fin 3 → Idx h → ℝ}

/-- The total control deficit without normalization. -/
def DefC (X : Fin 3 → Idx h → ℝ) : ℝ := ∑ l : Lab, ∑ τ, (1 - Hval (fm l) τ X)

theorem DefN_eq (X : Fin 3 → Idx h → ℝ) : DefN X = ∑ l : Lab, ∑ τ, sqt (fm l) τ X := by
  unfold DefN; exact sum_congr rfl fun l _ => (sqt_sum _ _).symm

theorem DefN_nrm_le (hX : ∀ τ i, 0 ≤ X τ i) (hp : ∀ τ, 0 < cls X τ) (hs : ∑ σ, cls X σ = 3) :
    DefN (nrm X) ≤ 2500 * DefC X := by
  have hg : ∀ (l : Lab) τ, (cls X τ - 1) ^ 2 / 4 ≤ 1 - Hval (fm l) τ X :=
    fun l τ => ctl_ge hX _ τ hs
  rw [DefN_eq]; unfold DefC; rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  have h0 := hg l 0
  have h1 := hg l 1
  have h2 := hg l 2
  have hs' := hs
  rw [Fin.sum_univ_three] at hs'
  by_cases hh : ∀ τ, 1 / 2 ≤ cls X τ
  · have k := fun τ => sqt_nrm_le hX hh hs (fm l) τ
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [show (0:Fin 3) + 1 = 1 from rfl, show (0:Fin 3) + 2 = 2 from rfl,
      show (1:Fin 3) + 1 = 2 from rfl, show (1:Fin 3) + 2 = 0 from rfl,
      show (2:Fin 3) + 1 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl] at k0 k1 k2
    have e : (cls X 1 - cls X 2) ^ 2 + (cls X 2 - cls X 0) ^ 2 + (cls X 0 - cls X 1) ^ 2
        = 3 * ((cls X 0 - 1) ^ 2 + (cls X 1 - 1) ^ 2 + (cls X 2 - 1) ^ 2) := by
      rw [show cls X 2 = 3 - cls X 0 - cls X 1 by linarith]; ring
    linarith [sq_nonneg (cls X 0 - 1), sq_nonneg (cls X 1 - 1), sq_nonneg (cls X 2 - 1)]
  · push Not at hh
    obtain ⟨τ, hτ⟩ := hh
    have k := fun τ => sqt_le_one (nrm_nonneg hX) (cls_nrm hp) (fm l) τ
    have hb : ∑ τ, sqt (fm l) τ (nrm X) ≤ 3 := by
      rw [Fin.sum_univ_three]; linarith [k 0, k 1, k 2]
    have hl : 1 / 16 ≤ ∑ τ, (1 - Hval (fm l) τ X) := by
      refine le_trans ?_ (single_le_sum (f := fun τ => 1 - Hval (fm l) τ X)
        (fun σ _ => (by positivity : (0:ℝ) ≤ (cls X σ - 1) ^ 2 / 4).trans (hg l σ)) (mem_univ τ))
      refine le_trans ?_ (hg l τ)
      nlinarith
    linarith

theorem root_scalar {x y z β k : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hβ : 0 < β)
    (hk : 0 < k) : β * (x * y + x * z + y * z) - k * (x * y * z) ≤ 4 * β ^ 3 / k ^ 2
      + k / 9 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by
  set S := x + y + z with hS
  have hS0 : 0 ≤ S := by positivity
  have hP : 0 ≤ x * y + x * z + y * z := by positivity
  have e : β * (x * y + x * z + y * z) - k * (x * y * z)
      - k / 9 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2)
      = (β - k * S / 9) * (x * y + x * z + y * z) := by rw [hS]; ring
  have hr : 0 < 4 * β ^ 3 / k ^ 2 := by positivity
  suffices (β - k * S / 9) * (x * y + x * z + y * z) ≤ 4 * β ^ 3 / k ^ 2 by linarith
  rcases le_total (β - k * S / 9) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hP).trans hr.le
  · have h1 : x * y + x * z + y * z ≤ S ^ 2 / 3 := by
      rw [hS]; nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
    refine (mul_le_mul_of_nonneg_left h1 h).trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h2 : 4 * β ^ 3 - (β - k * S / 9) * (S ^ 2 / 3) * k ^ 2
        = (k * S - 6 * β) ^ 2 * (k * S + 3 * β) / 27 := by ring
    have h3 : 0 ≤ (k * S - 6 * β) ^ 2 * (k * S + 3 * β) / 27 := by positivity
    linarith

/-- The three noncontrol components with coefficients `γ, ν, β`. -/
def Npol (d : ℕ → ℕ) (γ ν β : ℝ) (X : Fin 3 → Idx h → ℝ) : ℝ :=
  γ * (cls X 0 * cls X 1 * cls X 2 - ∑ x, mm X x)
    + ν * (∑ x, ∑ y, if par d x y then sy X x y + sy X y x else 0)
    + β * (X 0 (nd 0) * X 1 (nd 0) * (cls X 2 - X 2 (nd 0))
      + X 0 (nd 0) * X 2 (nd 0) * (cls X 1 - X 1 (nd 0))
      + X 1 (nd 0) * X 2 (nd 0) * (cls X 0 - X 0 (nd 0)))

/-- The root term of the maximum. -/
noncomputable def rootT (ν β e : ℝ) : ℝ := 4 * β ^ 3 / (9 * (ν * e + β) ^ 2)

theorem rootT_eq {ν β e : ℝ} : 4 * β ^ 3 / (3 * ν * e + 3 * β) ^ 2 = rootT ν β e := by
  unfold rootT; congr 1; ring

theorem rootT_pos {ν β e : ℝ} (hν : 0 < ν) (hβ : 0 < β) (he : 0 < e) : 0 < rootT ν β e := by
  unfold rootT; positivity

theorem Npol_norm_le {s γ ν β : ℝ} {e : Fin (h + 1) → ℝ} (H : EffRec h d s e)
    (hX : ∀ τ i, 0 ≤ X τ i) (hc : ∀ τ, cls X τ = 1) (hν : 0 < ν) (hβ : 0 < β)
    (hγ : γ = 3 * ν * s) :
    Npol d γ ν β X ≤ γ + rootT ν β (e 0) + (100 * ν + β) * DefN X := by
  have hc' := tree_certificate H hX
  have he := (H.er 0).pos
  have he' := (H.er 0).2
  have hk : 0 < 3 * ν * e 0 + 3 * β := by positivity
  have hr := root_scalar (hX 0 (nd 0)) (hX 1 (nd 0)) (hX 2 (nd 0)) hβ hk
  rw [rootT_eq] at hr
  have hD : DD X (nd 0) (nd 0) ≤ DefN X := by
    have h1 : ∑ x, DD X x (fm (Sum.inl 0) x) ≤ DefN X :=
      single_le_sum (f := fun l : Lab => ∑ x, DD X x (fm l x))
        (fun l _ => sum_nonneg fun x _ => DD_nonneg hX _ _) (mem_univ (Sum.inl 0))
    exact (single_le_sum (f := fun x => DD X x (fm (Sum.inl 0) x)) (fun x _ => DD_nonneg hX _ _)
      (mem_univ (nd 0))).trans h1
  have hD0 : 0 ≤ DefN X := (DD_nonneg hX _ _).trans hD
  have h3 : (3 * ν * e 0 + 3 * β) / 9 * DD X (nd 0) (nd 0) ≤ (4 * ν + β) * DefN X := by
    refine mul_le_mul ?_ hD (DD_nonneg hX _ _) (by positivity)
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ 3 * ν)
  unfold Npol
  rw [hc, hc, hc, hγ]
  unfold DD at h3
  unfold mm at h4 ⊢
  linarith

theorem Npol_scale (γ ν β : ℝ) (g : Fin 3 → ℝ) (Z : Fin 3 → Idx h → ℝ) :
    Npol d γ ν β (fun τ i => g τ * Z τ i) = g 0 * g 1 * g 2 * Npol d γ ν β Z := by
  have h1 : ∀ τ, cls (fun τ i => g τ * Z τ i) τ = g τ * cls Z τ := fun τ => by
    unfold cls; rw [mul_sum]
  have h2 : ∀ x, mm (fun τ i => g τ * Z τ i) x = g 0 * g 1 * g 2 * mm Z x := fun x => by
    unfold mm; ring
  have h3 : ∀ x y, (if par d x y then sy (fun τ i => g τ * Z τ i) x y
      + sy (fun τ i => g τ * Z τ i) y x else 0)
      = g 0 * g 1 * g 2 * if par d x y then sy Z x y + sy Z y x else 0 := fun x y => by
    unfold sy; split_ifs <;> ring
  unfold Npol
  simp only [h1, h2, h3, ← mul_sum]
  ring

/-- **Upper bound** in the maximum formula. -/
theorem reader_upper {s γ ν β M : ℝ} {μ : Lab → Fin 3 → ℝ} {e : Fin (h + 1) → ℝ}
    (H : EffRec h d s e) (hX : ∀ τ i, 0 ≤ X τ i) (hs : ∑ σ, cls X σ = 3) (hν : 0 < ν)
    (hβ : 0 < β) (hγ : γ = 3 * ν * s) (hμ : ∀ l τ, M ≤ μ l τ)
    (hM : 2500 * (100 * ν + β) ≤ M) :
    (∑ l, ∑ τ, μ l τ * Hval (fm l) τ X) + Npol d γ ν β X
      ≤ (∑ l, ∑ τ, μ l τ) + γ + rootT ν β (e 0) := by
  have hg : ∀ (l : Lab) τ, 0 ≤ 1 - Hval (fm l) τ X :=
    fun l τ => (by positivity : (0:ℝ) ≤ (cls X τ - 1) ^ 2 / 4).trans (ctl_ge hX _ τ hs)
  have h1 : (∑ l, ∑ τ, μ l τ * Hval (fm l) τ X) ≤ (∑ l, ∑ τ, μ l τ) - M * DefC X := by
    unfold DefC
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun l _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun τ _ => ?_
    have := mul_le_mul_of_nonneg_right (hμ l τ) (hg l τ)
    linarith
  have hD : 0 ≤ DefC X := sum_nonneg fun l _ => sum_nonneg fun τ _ => hg l τ
  have hsp := H.sr.er.pos
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hr := rootT_pos hν hβ (H.er 0).pos
  have hMD := mul_le_mul_of_nonneg_right hM hD
  have hMD0 : 0 ≤ 2500 * (100 * ν + β) * DefC X := by positivity
  suffices Npol d γ ν β X ≤ γ + rootT ν β (e 0) + 2500 * (100 * ν + β) * DefC X by linarith
  by_cases hp : ∀ τ, 0 < cls X τ
  · have e1 : X = fun τ i => cls X τ * nrm X τ i := by
      funext τ i; unfold nrm; rw [mul_div_cancel₀ _ (hp τ).ne']
    have h2 : Npol d γ ν β X = cls X 0 * cls X 1 * cls X 2 * Npol d γ ν β (nrm X) := by
      conv_lhs => rw [e1]
      rw [Npol_scale]
    have h3 := Npol_norm_le H (nrm_nonneg hX) (cls_nrm hp) hν hβ hγ
    have h4 := DefN_nrm_le hX hp hs
    have h5 : cls X 0 * cls X 1 * cls X 2 ≤ 1 := by
      have := amgm3 (hp 0).le (hp 1).le (hp 2).le
      rw [Fin.sum_univ_three] at hs
      rw [hs] at this; norm_num at this; exact this
    have h6 : 0 < cls X 0 * cls X 1 * cls X 2 := mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)
    have h7 : Npol d γ ν β (nrm X) ≤ γ + rootT ν β (e 0) + 2500 * (100 * ν + β) * DefC X := by
      have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 100 * ν + β)
      linarith
    rw [h2]
    have h8 := mul_le_mul_of_nonneg_left h7 h6.le
    have h9 : cls X 0 * cls X 1 * cls X 2 * (γ + rootT ν β (e 0) + 2500 * (100 * ν + β) * DefC X)
        ≤ 1 * (γ + rootT ν β (e 0) + 2500 * (100 * ν + β) * DefC X) :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    linarith
  · push Not at hp
    obtain ⟨τ, hτ⟩ := hp
    have h0 : cls X τ = 0 := le_antisymm hτ (cls_nonneg hX τ)
    have e1 : X = fun σ i => (if σ = τ then 0 else 1) * X σ i := by
      funext σ i
      split_ifs with hh
      · subst hh
        have := le_cls hX σ i
        rw [h0] at this; rw [zero_mul]; exact le_antisymm this (hX _ _)
      · rw [one_mul]
    have h2 : Npol d γ ν β X = 0 := by
      rw [e1, Npol_scale]
      fin_cases τ <;> simp
    rw [h2]; positivity

end upper

/-! ## A maximizing weighting -/

section attain
variable {h : ℕ} {d : ℕ → ℕ} {s : ℝ} {e : Fin (h + 1) → ℝ}

/-- Weights on the path. -/
noncomputable def Uw (e : Fin (h + 1) → ℝ) (u0 : ℝ) (i : Fin (h + 1)) : ℝ :=
  Fin.induction u0 (fun i u => cc (e i.succ) * u) i

theorem Uw_zero (u0 : ℝ) : Uw e u0 0 = u0 := rfl
theorem Uw_succ (u0 : ℝ) (i : Fin h) : Uw e u0 i.succ = cc (e i.succ) * Uw e u0 i.castSucc := by
  unfold Uw; rw [Fin.induction_succ]

theorem Uw_bound (H : EffRec h d s e) {u0 : ℝ} (hu : 0 ≤ u0) (i : Fin (h + 1)) :
    0 ≤ Uw e u0 i ∧ Uw e u0 i ≤ (24 / 25) ^ i.val * u0 := by
  induction i using Fin.induction with
  | zero => simp [Uw_zero, hu]
  | succ i ih =>
    have h1 := cc_pos (H.er i.succ).pos
    have h2 := (H.er i.succ).cc_le
    rw [Uw_succ]
    refine ⟨mul_nonneg h1.le ih.1, ?_⟩
    rw [Fin.val_succ, pow_succ]
    calc cc (e i.succ) * Uw e u0 i.castSucc ≤ 24 / 25 * ((24 / 25) ^ i.val * u0) :=
          mul_le_mul h2 ih.2 ih.1 (by norm_num)
      _ = _ := by ring

theorem geom_bound (m : ℕ) : ∑ i ∈ range m, (24 / 25 : ℝ) ^ i ≤ 25 := by
  rw [geom_sum_eq (by norm_num)]
  have : (0:ℝ) < (24 / 25) ^ m := by positivity
  rw [div_le_iff_of_neg (by norm_num)]; linarith

/-- Weights on the tree and its unused leaf slots. -/
noncomputable def Tw (d : ℕ → ℕ) (s : ℝ) (e : Fin (h + 1) → ℝ) (u0 : ℝ) :
    Fin (h + 1) × Option (Fin 48) → ℝ
  | (i, none) => Uw e u0 i
  | (i, some k) => if k.val < d i then cc s * Uw e u0 i else 0

/-- The maximizing weighting, with the unused weight of each type at its own reserve index. -/
noncomputable def Xw (d : ℕ → ℕ) (s : ℝ) (e : Fin (h + 1) → ℝ) (u0 : ℝ) :
    Fin 3 → Idx h → ℝ
  | _, .inl x => Tw d s e u0 x
  | τ, .inr r => if r = τ then 1 - ∑ x, Tw d s e u0 x else 0

theorem Tw_nonneg (H : EffRec h d s e) {u0 : ℝ} (hu : 0 ≤ u0) (x) : 0 ≤ Tw d s e u0 x := by
  have hc := cc_pos H.sr.er.pos
  rcases x with ⟨i, _ | k⟩
  · exact (Uw_bound H hu i).1
  · have := (Uw_bound H hu i).1
    simp only [Tw]; split_ifs <;> positivity

theorem Tw_sum (H : EffRec h d s e) {u0 : ℝ} (hu : 0 ≤ u0) :
    ∑ x, Tw d s e u0 x ≤ 875 / 3 * u0 := by
  have h1 : ∀ i : Fin (h + 1), ∑ o, Tw d s e u0 (i, o) ≤ 35 / 3 * ((24 / 25) ^ i.val * u0) := by
    intro i
    have hb := Uw_bound H hu i
    rw [Fintype.sum_option]
    simp only [Tw]
    rw [sum_lt _ (H.le i)]
    have h3 : (d i : ℝ) * (cc s * Uw e u0 i) ≤ 48 * (2 / 9 * Uw e u0 i) := by
      refine mul_le_mul (by exact_mod_cast H.le i) (mul_le_mul_of_nonneg_right H.sr.cc_le hb.1)
        (mul_nonneg (cc_pos H.sr.er.pos).le hb.1) (by norm_num)
    linarith [hb.2]
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← mul_sum, ← sum_mul, Fin.sum_univ_eq_sum_range fun i => (24 / 25 : ℝ) ^ i]
  have := mul_le_mul_of_nonneg_right (geom_bound (h + 1)) hu
  linarith

/-- **Attainment** in the maximum formula. -/
theorem reader_attain {γ ν β : ℝ} {μ : Lab → Fin 3 → ℝ} (H : EffRec h d s e) (hν : 0 < ν)
    (hβ : 0 < β) (hγ : γ = 3 * ν * s) (hβν : 1750 * β / (9 * ν) < 1) :
    ∃ X : Fin 3 → Idx h → ℝ, (∀ τ i, 0 ≤ X τ i) ∧ ∑ σ, cls X σ = 3 ∧
      (∑ l, ∑ τ, μ l τ * Hval (fm l) τ X) + Npol d γ ν β X
        = (∑ l, ∑ τ, μ l τ) + γ + rootT ν β (e 0) := by
  have he := H.er 0
  have hk : 0 < 3 * ν * e 0 + 3 * β := by have := he.pos; positivity
  set u0 := 2 * β / (3 * ν * e 0 + 3 * β) with hu0
  have hu : 0 ≤ u0 := by positivity
  have hsum : ∑ x, Tw d s e u0 x ≤ 1 := by
    refine (Tw_sum H hu).trans ?_
    have : u0 ≤ 2 * β / (3 * ν) := by
      rw [hu0]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      nlinarith [he.one_le]
    have e1 : 875 / 3 * (2 * β / (3 * ν)) = 1750 * β / (9 * ν) := by field_simp; norm_num
    linarith
  set X := Xw d s e u0 with hXd
  have hX : ∀ τ i, 0 ≤ X τ i := by
    intro τ i
    rcases i with x | r
    · exact Tw_nonneg H hu x
    · change 0 ≤ if r = τ then _ else (0:ℝ)
      split_ifs <;> linarith
  have hcl : ∀ τ, cls X τ = 1 := by
    intro τ
    unfold cls
    rw [Fintype.sum_sum_type]
    change ∑ x, Tw d s e u0 x + ∑ r : Fin 3, (if r = τ then 1 - ∑ x, Tw d s e u0 x else 0) = 1
    simp
  have hs3 : ∑ σ, cls X σ = 3 := by simp [hcl]
  refine ⟨X, hX, hs3, ?_⟩
  have hH : ∀ (l : Lab) τ, Hval (fm l) τ X = 1 := by
    intro l τ
    have h1 := ctl_deficit (X := X) (fm l) τ hs3
    rw [hcl, hcl, hcl] at h1
    have h2 : ∑ i, X τ i * (X (τ + 1) (fm l i) - X (τ + 2) (fm l i) - (1 - 1) / 2) ^ 2 = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rcases i with x | r
      · obtain ⟨y, hy⟩ : ∃ y, fm l (.inl x : Idx h) = .inl y := by
          rcases x with ⟨i, _ | k⟩ <;> rcases l with l | l
          · fin_cases l <;> exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
          · fin_cases l <;> exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        rw [hy]
        change _ * (Tw d s e u0 y - Tw d s e u0 y - (1 - 1) / 2) ^ 2 = 0
        ring
      · have hy : fm l (.inr r : Idx h) = .inr r := by
          rcases l with l | l
          · fin_cases l <;> rfl
          · rfl
        rw [hy]
        change (if r = τ then _ else (0:ℝ)) * ((if r = τ + 1 then _ else 0)
          - (if r = τ + 2 then _ else 0) - (1 - 1) / 2) ^ 2 = 0
        by_cases hr : r = τ
        · subst hr; simp [t01, t02]
        · simp [hr]
    rw [h2] at h1
    linarith
  simp only [hH, mul_one]
  suffices Npol d γ ν β X = γ + rootT ν β (e 0) by linarith
  have hid := tree_identity H X
  have hR : ∀ (a u : ℝ) (i j : Idx h), 0 < a → (∀ τ, X τ i = u) → (∀ τ, X τ j = cc a * u) →
      Rem X a i j = 0 := by
    intro a u i j ha hi hj
    rw [Rem_eq X ha, hi, hi, hi, hj, hj, hj]; ring
  have r1 : ∑ i : Fin h, Rem X (e i.succ) (nd i.castSucc) (nd i.succ) = 0 :=
    sum_eq_zero fun i _ => hR _ (Uw e u0 i.castSucc) _ _ (H.er _).pos (fun τ => rfl)
      fun τ => Uw_succ u0 i
  have r2 : ∑ i : Fin (h + 1), ∑ k : Fin 48,
      (if k.val < d i then Rem X s (nd i) (lf i k) else 0) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun k _ => ?_
    split_ifs with hk
    · refine hR _ (Uw e u0 i) _ _ H.sr.er.pos (fun τ => rfl) fun τ => ?_
      change (if k.val < d i then _ else (0:ℝ)) = _
      rw [ite_eq_left hk]
    · rfl
  have r3 : ∑ i : Fin (h + 1), ∑ k : Fin 48, (if k.val < d i then 0 else mm X (lf i k)) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun k _ => ?_
    split_ifs with hk
    · rfl
    · have : ∀ τ, X τ (lf i k) = 0 := fun τ => by
        change (if k.val < d i then _ else (0:ℝ)) = _
        rw [ite_eq_right hk]
      unfold mm; rw [this]; ring
  have r4 : ∑ r : Fin 3, mm X (.inr r) = 0 := by
    have : ∀ τ r, X τ (.inr r) = if r = τ then 1 - ∑ x, Tw d s e u0 x else 0 := fun _ _ => rfl
    rw [Fin.sum_univ_three]; unfold mm; simp [this]
  rw [r1, r2, r3, r4] at hid
  have h0 : ∀ τ, X τ (nd 0) = u0 := fun τ => rfl
  unfold Npol
  rw [hcl, hcl, hcl, h0, h0, h0, ← rootT_eq, hγ]
  have hm0 : mm X (nd 0) = u0 ^ 3 := by unfold mm; rw [h0, h0, h0]; ring
  rw [hm0] at hid
  have hfin : 3 * β * u0 ^ 2 - (3 * ν * e 0 + 3 * β) * u0 ^ 3
      = 4 * β ^ 3 / (3 * ν * e 0 + 3 * β) ^ 2 := by
    rw [hu0]; field_simp; ring
  linear_combination (-3 * ν) * hid + hfin

end attain

end MubayiInitialInterval
