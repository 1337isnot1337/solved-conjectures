import Conjectures.BBKQProductMonotonicity.MainArc
import Conjectures.BBKQProductMonotonicity.PhaseSeries

/-!
# The lemmas of Section 5

Formulas (4.3), (5.1) and (5.2) and Lemmas 5.1 to 5.5 of the written proof, in its notation. The proof
of Theorem 2 in these files uses the versions for one factor and other numerical constants, so no
other module needs this one.
-/

namespace BBKQProductMonotonicity

open Real Finset Filter Topology

/-! ### The functions of Section 4 -/

/-- `h(β) = (β/2)² / sinh²(β/2)`. -/
noncomputable def hFun (β : ℝ) : ℝ := (β / 2) ^ 2 / sinh (β / 2) ^ 2

/-- `g₃(β) = 2 (β/2)³ cosh(β/2) / sinh³(β/2)`. -/
noncomputable def gThree (β : ℝ) : ℝ := 2 * (β / 2) ^ 3 * cosh (β / 2) / sinh (β / 2) ^ 3

/-- `d_η(β) = ½ log (1 + sin²(ηβ/2) / sinh²(β/2))`. -/
noncomputable def dEta (η β : ℝ) : ℝ :=
  1 / 2 * log (1 + sin (η * β / 2) ^ 2 / sinh (β / 2) ^ 2)

/-- The function `ℰ(α, β)` of (5.1). -/
noncomputable def Ecal (α β : ℝ) : ℝ :=
  (1 - cos α) * (β * (cosh (β / 2) / sinh (β / 2)) - α * (cos (α / 2) / sin (α / 2))) /
    (2 * (cosh β - cos α))

theorem dEta_eq (η β : ℝ) : dEta η β = ell 1 η (β / 2) := by
  rw [dEta, ell, mul_one, show η * β / 2 = β / 2 * η by ring]

theorem Ecal_eq {α β : ℝ} (h0 : 0 < α) (h1 : α < 2 * π) (hβ : 0 < β) :
    Ecal α β = decay (α / 2) (β / 2) := by
  have hs : 0 < sin (α / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hS : 0 < sinh (β / 2) := sinh_pos_iff.2 (by linarith)
  have e1 : cos α = 1 - 2 * sin (α / 2) ^ 2 := by
    have := cos_sq' (α / 2)
    have h2 := cos_two_mul (α / 2)
    rw [mul_div_cancel₀ α two_ne_zero] at h2
    linarith
  have e2 : cosh β = 1 + 2 * sinh (β / 2) ^ 2 := by
    have := cosh_sq (β / 2)
    have h2 := cosh_two_mul (β / 2)
    rw [mul_div_cancel₀ β two_ne_zero] at h2
    linarith
  rw [Ecal, decay, e1, e2]
  have h3 : sinh (β / 2) ^ 2 + sin (α / 2) ^ 2 ≠ 0 := by positivity
  have h4 : 2 * (1 + 2 * sinh (β / 2) ^ 2 - (1 - 2 * sin (α / 2) ^ 2)) =
      4 * (sinh (β / 2) ^ 2 + sin (α / 2) ^ 2) := by ring
  rw [h4]
  field_simp
  ring

theorem hasDerivAt_dEta {η β : ℝ} (hβ : 0 < β) :
    HasDerivAt (dEta η) (-(decay (η * β / 2) (β / 2) / β)) β := by
  have h1 := (hasDerivAt_ell (σ := 1) (θ := η) one_pos (show 0 < β / 2 by linarith)).comp β
    ((hasDerivAt_id β).div_const 2)
  have e : dEta η = ell 1 η ∘ fun β => id β / 2 := funext fun β => dEta_eq η β
  rw [e]
  refine h1.congr_deriv ?_
  rw [mul_one, show β / 2 * η = η * β / 2 by ring]
  field_simp

theorem hasDerivAt_hFun {β : ℝ} (hβ : 0 < β) : HasDerivAt hFun
    (-(2 * (β / 2) ^ 2 * (β / 2 * cosh (β / 2) / sinh (β / 2) - 1) / sinh (β / 2) ^ 2 / β)) β := by
  have hS : 0 < sinh (β / 2) := sinh_pos_iff.2 (by linarith)
  have h0 : HasDerivAt (fun β : ℝ => β / 2) (1 / 2) β := (hasDerivAt_id β).div_const 2
  have h1 : HasDerivAt (fun β : ℝ => (β / 2) ^ 2) (2 * (β / 2) * (1 / 2)) β :=
    (h0.fun_pow 2).congr_deriv (by simp)
  have h2 : HasDerivAt (fun β : ℝ => sinh (β / 2) ^ 2) (2 * sinh (β / 2) * (cosh (β / 2) * (1 / 2)))
      β := (h0.sinh.fun_pow 2).congr_deriv (by simp)
  refine (h1.div h2 (by positivity)).congr_deriv ?_
  field_simp
  ring

/-- **Formula (5.1)** for `d_η`. -/
theorem formula_5_1 {η β : ℝ} (hη : 0 < η) (hβ : 0 < β) (h : η * β < 2 * π) :
    -β * deriv (dEta η) β = Ecal (η * β) β := by
  rw [(hasDerivAt_dEta hβ).deriv, Ecal_eq (by positivity) h hβ]
  field_simp

/-- **Formula (5.1)** for `h`. -/
theorem formula_5_1_h {β : ℝ} (hβ : 0 < β) : -β * deriv hFun β =
    β ^ 2 * (β * (cosh (β / 2) / sinh (β / 2)) - 2) / (2 * (cosh β - 1)) := by
  have hS : 0 < sinh (β / 2) := sinh_pos_iff.2 (by linarith)
  have e2 : cosh β - 1 = 2 * sinh (β / 2) ^ 2 := by
    have := cosh_sq (β / 2)
    have h2 := cosh_two_mul (β / 2)
    rw [mul_div_cancel₀ β two_ne_zero] at h2
    linarith
  rw [(hasDerivAt_hFun hβ).deriv, e2]
  field_simp

/-! ### The function `D` -/

/-- The value of `D(0, θ)` by continuity. -/
noncomputable def gainZero (A B : ℕ) (θ : ℝ) : ℝ :=
  ∑ i ∈ range A, log ((zz i + B) * sin (zz i * θ) / (zz i * sin ((zz i + B) * θ)))

/-- The function `D(σ, θ)` of (4.3) for `σ ≥ 0`. -/
noncomputable def Dfun (A B : ℕ) (σ θ : ℝ) : ℝ := if σ = 0 then gainZero A B θ else gain A B σ θ

theorem Dfun_of_pos {A B : ℕ} {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) : Dfun A B σ θ = gain A B σ θ :=
  ite_eq_right hσ.ne'

/-- **Formula (4.3)**, with `x = 2 z`. -/
theorem formula_4_3 {A B : ℕ} {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) : Dfun A B σ θ =
    ∑ i ∈ range A, (dEta (θ / σ) (2 * zz i * σ) - dEta (θ / σ) (2 * (zz i + B) * σ)) := by
  rw [Dfun_of_pos hσ, gain]
  refine sum_congr rfl fun i _ => ?_
  rw [dEta_eq, dEta_eq, ell_eq hσ, ell_eq (r := zz i + B) hσ]
  congr 2 <;> ring

theorem zz_le_top {A i : ℕ} (hi : i ∈ range A) : zz i ≤ A + 3 / 2 := by
  have : (i : ℝ) + 1 ≤ A := by exact_mod_cast mem_range.1 hi
  rw [zz]; linarith

theorem tendsto_sinh_div {r : ℝ} : Tendsto (fun σ => sinh (r * σ) / σ) (𝓝[>] 0) (𝓝 r) := by
  have h : HasDerivAt (fun σ => sinh (r * σ)) r 0 :=
    ((hasDerivAt_const_mul (x := (0 : ℝ)) r).sinh).congr_deriv (by simp)
  have h1 := h.tendsto_slope.mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) => hx.ne')
  refine h1.congr fun σ => ?_
  rw [slope_def_field]
  simp

theorem tendsto_gain {A B : ℕ} {θ : ℝ} (hθ : 0 < θ) (h : (2 * (A + B : ℝ) + 3) * θ < 2 * π) :
    Tendsto (fun σ => gain A B σ θ) (𝓝[>] 0) (𝓝 (gainZero A B θ)) := by
  refine tendsto_finsetSum _ fun i hi => ?_
  have hz := zz_pos i
  have hw := zzB_pos B i
  have hwθ : (zz i + B) * θ < π := by
    have := mul_le_mul_of_nonneg_right (zz_le_top hi) hθ.le
    linarith
  have hB : (0 : ℝ) ≤ B := by positivity
  have hzθ : zz i * θ < π := by nlinarith
  have hs1 : 0 < sin (zz i * θ) := sin_pos_of_pos_of_lt_pi (by positivity) hzθ
  have hs2 : 0 < sin ((zz i + B) * θ) := sin_pos_of_pos_of_lt_pi (by positivity) hwθ
  have hS : ∀ r : ℝ, Tendsto (fun σ => sinh (r * σ) ^ 2) (𝓝[>] 0) (𝓝 0) := fun r => by
    have : Continuous fun σ => sinh (r * σ) ^ 2 := by fun_prop
    have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h2
  have h1 : Tendsto (fun σ => 1 / 2 * log ((sinh (zz i * σ) ^ 2 + sin (zz i * θ) ^ 2) /
      (sinh ((zz i + B) * σ) ^ 2 + sin ((zz i + B) * θ) ^ 2)) +
      log (sinh ((zz i + B) * σ) / σ / (sinh (zz i * σ) / σ))) (𝓝[>] 0)
      (𝓝 (1 / 2 * log ((0 + sin (zz i * θ) ^ 2) / (0 + sin ((zz i + B) * θ) ^ 2)) +
        log ((zz i + B) / zz i))) := by
    refine Tendsto.add (Tendsto.const_mul _ (Tendsto.log (((hS _).add_const _).div
      ((hS _).add_const _) (by positivity)) (by positivity))) (Tendsto.log
        (tendsto_sinh_div.div tendsto_sinh_div hz.ne') (by positivity))
  have e1 : 1 / 2 * log ((0 + sin (zz i * θ) ^ 2) / (0 + sin ((zz i + B) * θ) ^ 2)) +
      log ((zz i + B) / zz i) =
      log ((zz i + B) * sin (zz i * θ) / (zz i * sin ((zz i + B) * θ))) := by
    rw [zero_add, zero_add, ← div_pow, log_pow, ← mul_assoc]
    norm_num
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [e1] at h1
  refine h1.congr' (eventually_of_mem self_mem_nhdsWithin fun σ (hσ : 0 < σ) => ?_)
  have hS1 : 0 < sinh (zz i * σ) := sinh_pos_iff.2 (by positivity)
  have hS2 : 0 < sinh ((zz i + B) * σ) := sinh_pos_iff.2 (by positivity)
  have e2 : sinh ((zz i + B) * σ) / σ / (sinh (zz i * σ) / σ) =
      sinh ((zz i + B) * σ) / sinh (zz i * σ) := by field_simp
  have e3 : log (sinh ((zz i + B) * σ) / sinh (zz i * σ)) =
      1 / 2 * log ((sinh ((zz i + B) * σ) / sinh (zz i * σ)) ^ 2) := by
    rw [log_pow]; push_cast; ring
  rw [e2, e3, ← mul_add, ← log_mul (by positivity) (by positivity)]
  simp only [ell]
  rw [← mul_sub, ← log_div (by positivity) (by positivity)]
  congr 2
  field_simp

/-- A bound for `D(σ, θ)` with `σ > 0` passes to `σ = 0`. -/
theorem Dfun_zero_le {A B : ℕ} {θ c : ℝ} (hθ : 0 < θ) (h : (2 * (A + B : ℝ) + 3) * θ < 2 * π)
    (hc : ∀ σ > 0, gain A B σ θ ≤ c) : Dfun A B 0 θ ≤ c := by
  rw [Dfun, ite_eq_left rfl]
  exact le_of_tendsto (tendsto_gain hθ h) (eventually_of_mem self_mem_nhdsWithin hc)

/-! ### Lemma 5.1 -/

/-- **Lemma 5.1** for `ℰ`. -/
theorem lemma_5_1_E {α : ℝ} (h0 : 0 < α) (h1 : α < 2 * π) :
    (∀ β > 0, 0 < Ecal α β) ∧ AntitoneOn (Ecal α) (Set.Ioi 0) := by
  refine ⟨fun β hβ => ?_, fun β hβ γ hγ hβγ => ?_⟩
  · rw [Ecal_eq h0 h1 hβ, decay]
    have hs : 0 < sin (α / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h2 := sin_cube_le (x := α / 2) (by linarith) (by linarith)
    have h3 := one_le_mul_coth (v := β / 2) (by linarith [hβ.lt])
    have h4 : sin (α / 2) ≤ sin (α / 2) * (β / 2 * cosh (β / 2) / sinh (β / 2)) :=
      le_mul_of_one_le_right hs.le h3
    have h5 : 0 < sin (α / 2) ^ 3 := by positivity
    exact div_pos (mul_pos hs (by linarith)) (by positivity)
  · have hβ' : 0 < β := hβ
    have hγ' : 0 < γ := hγ
    rw [Ecal_eq h0 h1 hβ', Ecal_eq h0 h1 hγ']
    exact decay_anti (by linarith) (by linarith) (by linarith) (by linarith)

/-- **Lemma 5.1** for `D`. -/
theorem lemma_5_1 {A B : ℕ} {θ : ℝ} (hθ : 0 < θ) (h : (2 * (A + B : ℝ) + 3) * θ < 2 * π) :
    AntitoneOn (fun σ => Dfun A B σ θ) (Set.Ici 0) := by
  have key : ∀ σ μ : ℝ, 0 < σ → σ ≤ μ → gain A B μ θ ≤ gain A B σ θ := fun σ μ hσ hσμ =>
    sum_le_sum fun i hi => ell_sub_mono hσ hσμ hθ.le (zz_pos i) (by simp) (by
      have := mul_le_mul_of_nonneg_right (zz_le_top hi) hθ.le
      linarith)
  intro σ hσ μ hμ hσμ
  have hσ' : 0 ≤ σ := hσ
  have hμ' : 0 ≤ μ := hμ
  dsimp only
  rcases hσ'.eq_or_lt with rfl | hσ0
  · rcases hμ'.eq_or_lt with rfl | hμ0
    · exact le_rfl
    · rw [Dfun_of_pos hμ0, Dfun, ite_eq_left rfl]
      refine ge_of_tendsto (tendsto_gain hθ h) (eventually_of_mem (Ioo_mem_nhdsGT hμ0) ?_)
      exact fun σ hσ => key σ μ hσ.1 hσ.2.le
  · rw [Dfun_of_pos hσ0, Dfun_of_pos (hσ0.trans_le hσμ)]
    exact key σ μ hσ0 hσμ

/-! ### Lemma 5.2 -/

/-- **Lemma 5.2.** Here `sinc r = sin r / r`. -/
theorem lemma_5_2 {η β : ℝ} (hη : 0 < η) (hβ : 0 < β) (h : η * β < 2 * π) :
    1 / 2 * η ^ 2 * (sin (η * β / 2) / (η * β / 2)) ^ 2 * -deriv hFun β ≤ -deriv (dEta η) β := by
  have hv : 0 < β / 2 := by linarith
  have hS := sinh_pos_iff.2 hv
  have hs : 0 < sin (η * β / 2) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  rw [(hasDerivAt_dEta hβ).deriv, (hasDerivAt_hFun hβ).deriv, neg_neg, neg_neg]
  have h1 := sin_cube_le (x := η * β / 2) (by positivity) (by linarith)
  have h2 : β / 2 * cosh (β / 2) / sinh (β / 2) ≤ 1 + sinh (β / 2) ^ 2 / 3 := by
    have h3 := (div_le_iff₀ hS).2 (mul_cosh_le hv.le)
    have h4 : (β / 2) ^ 2 ≤ sinh (β / 2) ^ 2 :=
      pow_le_pow_left₀ hv.le (self_le_sinh_iff.2 hv.le) 2
    linarith
  have e : 1 / 2 * η ^ 2 * (sin (η * β / 2) / (η * β / 2)) ^ 2 *
      (2 * (β / 2) ^ 2 * (β / 2 * cosh (β / 2) / sinh (β / 2) - 1) / sinh (β / 2) ^ 2 / β) =
      sin (η * β / 2) ^ 2 * (β / 2 * cosh (β / 2) / sinh (β / 2) - 1) / sinh (β / 2) ^ 2 / β := by
    field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hβ.le
  rw [decay, div_le_div_iff₀ (by positivity) (by positivity)]
  generalize β / 2 * cosh (β / 2) / sinh (β / 2) = C at *
  generalize sin (η * β / 2) = s at *
  generalize sinh (β / 2) = S at *
  generalize η * β / 2 * cos (η * β / 2) = k at *
  have h5 : s ^ 3 * (C - 1) ≤ s ^ 3 * (S ^ 2 / 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 : s ^ 3 / 3 * S ^ 2 ≤ (s - k) * S ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
  have h7 : 0 ≤ s * ((s - k) * S ^ 2 - s ^ 3 * (C - 1)) := mul_nonneg hs.le (by linarith)
  nlinarith

/-! ### Lemma 5.3 -/

theorem sinh_mul_le {l x : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (hx : 0 ≤ x) : sinh (l * x) ≤ l * sinh x := by
  have := nonneg_of_hasDerivAt (f := fun x => l * sinh x - sinh (l * x))
    (f' := fun x => l * cosh x - cosh (l * x) * l)
    (fun x => ((hasDerivAt_sinh x).const_mul l).sub (hasDerivAt_const_mul l).sinh) (by simp)
    (fun x hx => by
      have : cosh (l * x) ≤ cosh x := cosh_le_cosh.2 (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg hx]
        exact mul_le_of_le_one_left hx h1)
      nlinarith) hx
  linarith

theorem le_sin_mul {l x : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ π) :
    l * sin x ≤ sin (l * x) := by
  have := strictConcaveOn_sin_Icc.concaveOn.2 (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show x ∈ Set.Icc 0 π from ⟨hx, hx'⟩) (show 0 ≤ 1 - l by linarith) h0 (by ring)
  simpa using this

theorem mul_cot_anti {y w : ℝ} (hy : 0 < y) (hyw : y ≤ w) (hw : w < π) :
    w * cos w / sin w ≤ y * cos y / sin y := by
  have hs : ∀ x ∈ Set.Icc y w, 0 < sin x := fun x hx =>
    sin_pos_of_pos_of_lt_pi (hy.trans_le hx.1) (hx.2.trans_lt hw)
  have hd : ∀ x ∈ Set.Icc y w, HasDerivAt (fun x => x * cos x / sin x)
      (((1 * cos x + x * -sin x) * sin x - x * cos x * cos x) / sin x ^ 2) x := fun x hx =>
    ((hasDerivAt_id x).mul (hasDerivAt_cos x)).div (hasDerivAt_sin x) (hs x hx).ne'
  have hm : AntitoneOn (fun x => x * cos x / sin x) (Set.Icc y w) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc y w)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx' := interior_subset hx
    have hx0 : 0 < x := hy.trans_le hx'.1
    rw [(hd x hx').deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have h1 := sin_le (show 0 ≤ 2 * x by positivity)
    rw [sin_two_mul] at h1
    have h2 : (1 * cos x + x * -sin x) * sin x - x * cos x * cos x =
        sin x * cos x - x * (sin x ^ 2 + cos x ^ 2) := by ring
    rw [h2, sin_sq_add_cos_sq]
    linarith
  exact hm (Set.left_mem_Icc.2 hyw) (Set.right_mem_Icc.2 hyw) hyw

/-- The function `K` in the proof of Lemma 5.3 decreases. -/
theorem K_anti {σ θ z w : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) (hz : 0 < z) (hzw : z ≤ w)
    (hz' : z * θ ≤ π / 2) (hw : w * θ < π) :
    w * (sin (w * θ) * cos (w * θ)) / (sinh (w * σ) ^ 2 + sin (w * θ) ^ 2) ≤
      z * (sin (z * θ) * cos (z * θ)) / (sinh (z * σ) ^ 2 + sin (z * θ) ^ 2) := by
  have hw0 := hz.trans_le hzw
  have hS1 : 0 < sinh (z * σ) := sinh_pos_iff.2 (by positivity)
  have hS2 : 0 < sinh (w * σ) := sinh_pos_iff.2 (by positivity)
  have hzθ : z * θ ≤ w * θ := mul_le_mul_of_nonneg_right hzw hθ.le
  have hs1 : 0 < sin (z * θ) := sin_pos_of_pos_of_lt_pi (by positivity) (hzθ.trans_lt hw)
  have hs2 : 0 < sin (w * θ) := sin_pos_of_pos_of_lt_pi (by positivity) hw
  have hc1 : 0 ≤ cos (z * θ) := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by have : 0 < z * θ := by positivity
        linarith [pi_pos]) hz'
  rcases le_total (π / 2) (w * θ) with h | h
  · have hc2 : cos (w * θ) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
    refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)) (by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos hw0.le (mul_nonpos_of_nonneg_of_nonpos hs2.le hc2)
  have hc2 : 0 ≤ cos (w * θ) := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by have : 0 < w * θ := by positivity
        linarith [pi_pos]) h
  set l := z / w with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := (div_le_one hw0).2 hzw
  have h1 := sinh_mul_le hl0.le hl1 (show 0 ≤ w * σ by positivity)
  have h2 := le_sin_mul hl0.le hl1 (show 0 ≤ w * θ by positivity) hw.le
  have h3 := mul_cot_anti (show 0 < z * θ by positivity) hzθ hw
  rw [show l * (w * σ) = z * σ by rw [hl]; field_simp] at h1
  rw [show l * (w * θ) = z * θ by rw [hl]; field_simp] at h2
  have h4 : w * (cos (w * θ) / sin (w * θ)) ≤ z * (cos (z * θ) / sin (z * θ)) := by
    refine le_of_mul_le_mul_right ?_ hθ
    convert h3 using 1 <;> ring
  have h5 : sinh (z * σ) / sin (z * θ) ≤ sinh (w * σ) / sin (w * θ) := by
    rw [div_le_div_iff₀ hs1 hs2]
    calc sinh (z * σ) * sin (w * θ) ≤ l * sinh (w * σ) * sin (w * θ) := by gcongr
      _ = sinh (w * σ) * (l * sin (w * θ)) := by ring
      _ ≤ _ := by gcongr
  have e : ∀ r : ℝ, 0 < sin (r * θ) → r * (sin (r * θ) * cos (r * θ)) /
      (sinh (r * σ) ^ 2 + sin (r * θ) ^ 2) = r * (cos (r * θ) / sin (r * θ)) /
        ((sinh (r * σ) / sin (r * θ)) ^ 2 + 1) := fun r hr => by field_simp
  rw [e w hs2, e z hs1]
  exact div_le_div₀ (by positivity) h4 (by positivity) (by gcongr)

/-- **Lemma 5.3**, under the assumption `80 ≤ A ≤ B` of Section 4. -/
theorem lemma_5_3 {A B : ℕ} (hA : 80 ≤ A) (hAB : A ≤ B) {σ : ℝ} (hσ : 0 ≤ σ) :
    MonotoneOn (Dfun A B σ) (Set.Icc 0 (1.5 / B)) := by
  have hA' : (80 : ℝ) ≤ A := by exact_mod_cast hA
  have hAB' : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hB0 : (0 : ℝ) < B := by linarith
  have hπ := pi_gt_d2
  have hsmall : ∀ θ : ℝ, θ ≤ 1.5 / B → (A + 3 / 2 : ℝ) * θ ≤ π / 2 ∧ (A + B + 3 / 2 : ℝ) * θ < π := by
    intro θ hθ
    have h1 : (A + 3 / 2 : ℝ) * (1.5 / B) ≤ 1.53 := by
      rw [← mul_div_assoc, div_le_iff₀ hB0]; linarith
    have h2 : (A + B + 3 / 2 : ℝ) * (1.5 / B) ≤ 3.03 := by
      rw [← mul_div_assoc, div_le_iff₀ hB0]; linarith
    have h3 := mul_le_mul_of_nonneg_left hθ (show (0 : ℝ) ≤ A + 3 / 2 by positivity)
    have h4 := mul_le_mul_of_nonneg_left hθ (show (0 : ℝ) ≤ A + B + 3 / 2 by positivity)
    constructor <;> linarith
  have key : ∀ σ : ℝ, 0 < σ → MonotoneOn (gain A B σ) (Set.Icc 0 (1.5 / B)) := by
    intro σ hσ
    have hd : ∀ θ, HasDerivAt (gain A B σ) (∑ i ∈ range A,
        (zz i * (sin (zz i * θ) * cos (zz i * θ)) / (sinh (zz i * σ) ^ 2 + sin (zz i * θ) ^ 2) -
          (zz i + B) * (sin ((zz i + B) * θ) * cos ((zz i + B) * θ)) /
            (sinh ((zz i + B) * σ) ^ 2 + sin ((zz i + B) * θ) ^ 2))) θ := fun θ =>
      HasDerivAt.fun_sum fun i _ =>
        (hasDerivAt_ell_theta hσ (zz_pos i) θ).sub (hasDerivAt_ell_theta hσ (zzB_pos B i) θ)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun θ hθ => ?_
    rw [interior_Icc] at hθ
    obtain ⟨h1, h2⟩ := hsmall θ hθ.2.le
    rw [(hd θ).deriv]
    refine sum_nonneg fun i hi => sub_nonneg.2 ?_
    have h3 := mul_le_mul_of_nonneg_right (zz_le_top hi) hθ.1.le
    exact K_anti hσ hθ.1 (zz_pos i) (by simp) (h3.trans h1) (by linarith)
  rcases hσ.eq_or_lt with rfl | hσ0
  · intro θ hθ θ' hθ' h
    rcases hθ.1.eq_or_lt with rfl | hθ0
    · rcases h.eq_or_lt with rfl | h'
      · exact le_rfl
      · have e : Dfun A B 0 0 = 0 := by simp [Dfun, gainZero]
        rw [e, Dfun, ite_eq_left rfl]
        refine ge_of_tendsto (tendsto_gain h' (by linarith [(hsmall θ' hθ'.2).2]))
          (eventually_of_mem self_mem_nhdsWithin fun σ (hσ : 0 < σ) => ?_)
        have := key σ hσ hθ hθ' h
        have e2 : gain A B σ 0 = 0 := by simp [gain, ell]
        rwa [e2] at this
    · rw [Dfun, Dfun, ite_eq_left rfl, ite_eq_left rfl]
      exact le_of_tendsto_of_tendsto (tendsto_gain hθ0 (by linarith [(hsmall θ hθ.2).2]))
        (tendsto_gain (hθ0.trans_le h) (by linarith [(hsmall θ' hθ'.2).2]))
        (eventually_of_mem self_mem_nhdsWithin fun σ (hσ : 0 < σ) => key σ hσ hθ hθ' h)
  · have : Dfun A B σ = gain A B σ := funext (Dfun_of_pos hσ0)
    rw [this]
    exact key σ hσ0

/-! ### Lemma 5.4 -/

/-- **Lemma 5.4 (i)**, with `x = 2 z`. -/
theorem lemma_5_4_i (A B : ℕ) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    Dfun A B σ θ ≤ 1 / 2 * (θ / σ) ^ 2 * ∑ i ∈ range A, hFun (2 * zz i * σ) := by
  rw [Dfun_of_pos hσ, gain, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h1 := ell_le_sq (θ := θ) hσ (zz_pos i)
  have h2 := ell_nonneg σ θ (zz i + B)
  rw [hFun, show 2 * zz i * σ / 2 = zz i * σ by ring]
  linarith

theorem sin_sub_le_two {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1.5141) :
    sin x - x * cos x ≤ 0.4 * x ^ 2 * sin x := by
  have h1 := sin_le_five hx
  have h2 := six_le_cos hx
  have hp : x ^ 2 ≤ 2.2926 := by nlinarith
  have h3 : 0 ≤ 1 - 0.4 * x ^ 2 := by linarith
  have h4 := mul_le_mul_of_nonneg_left h1 h3
  have h5 := mul_le_mul_of_nonneg_left h2 hx
  have h6 : 0 ≤ x ^ 3 * (1 / 15 - x ^ 2 / 30 + 7 * x ^ 4 / 3600) := by
    refine mul_nonneg (by positivity) ?_
    nlinarith [sq_nonneg x]
  nlinarith

theorem decay_le_two {y v : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1.5141) (hv : 0 < v) :
    decay y v ≤ 0.4 * y ^ 2 := by
  have h1 := sin_nonneg_of_nonneg_of_le_pi hy (by linarith [pi_gt_three])
  have h2 := sin_sub_le_two hy hy'
  have hSv := sinh_pos_iff.2 hv
  have h3 : v * cosh v / sinh v ≤ 1 + v ^ 2 / 3 := (div_le_iff₀ hSv).2 (mul_cosh_le hv.le)
  have h4 : v ^ 2 ≤ sinh v ^ 2 := pow_le_pow_left₀ hv.le (self_le_sinh_iff.2 hv.le) 2
  have h5 : sin y ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ h1 (sin_le hy) 2
  rw [decay, div_le_iff₀ (by positivity)]
  have h6 : sin y * (v * cosh v / sinh v) - y * cos y ≤
      sin y * (sinh v ^ 2 / 3) + 0.4 * y ^ 2 * sin y := by
    nlinarith
  calc _ ≤ sin y * (sin y * (sinh v ^ 2 / 3) + 0.4 * y ^ 2 * sin y) :=
        mul_le_mul_of_nonneg_left h6 h1
    _ = sin y ^ 2 * (sinh v ^ 2 / 3) + 0.4 * y ^ 2 * sin y ^ 2 := by ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg (sinh v))]

theorem ell_sub_le_two {σ θ z w : ℝ} (hσ : 0 < σ) (hθ : 0 ≤ θ) (hz : 0 < z) (hzw : z ≤ w)
    (hw : w * θ ≤ 1.5141) : ell σ θ z - ell σ θ w ≤ 0.2 * θ ^ 2 * (w ^ 2 - z ^ 2) := by
  have hpos : ∀ x ∈ Set.Icc z w, 0 < x := fun x hx => hz.trans_le hx.1
  have hd : ∀ x ∈ Set.Icc z w, HasDerivAt (fun x => ell σ θ x + 0.2 * θ ^ 2 * x ^ 2)
      (-(decay (x * θ) (x * σ) / x) + 0.2 * θ ^ 2 * (2 * x)) x := fun x hx =>
    (hasDerivAt_ell hσ (hpos x hx)).add (by simpa using (hasDerivAt_pow 2 x).const_mul _)
  have hm : MonotoneOn (fun x => ell σ θ x + 0.2 * θ ^ 2 * x ^ 2) (Set.Icc z w) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc z w)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx' := interior_subset hx
    have h0 := hpos x hx'
    rw [(hd x hx').deriv]
    have h1 := decay_le_two (y := x * θ) (v := x * σ) (by positivity)
      ((mul_le_mul_of_nonneg_right hx'.2 hθ).trans hw) (by positivity)
    have h2 : decay (x * θ) (x * σ) / x ≤ 0.4 * θ ^ 2 * x := by
      rw [div_le_iff₀ h0]
      linarith
    linarith
  have := hm (Set.left_mem_Icc.2 hzw) (Set.right_mem_Icc.2 hzw) hzw
  simp only at this
  linarith

/-- The points `z'` are at most `S + 3/2`. -/
theorem zzB_mul_le {A B i : ℕ} (hA : 80 ≤ A) (hAB : A ≤ B) (hi : i ∈ range A) {τ c : ℝ} (hτ : 0 ≤ τ)
    (h : τ ≤ c / (A + B)) : (zz i + B) * τ ≤ c * 1.009375 := by
  have hA' : (80 : ℝ) ≤ A := by exact_mod_cast hA
  have hAB' : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hS : (0 : ℝ) < A + B := by linarith
  have h1 : τ * (A + B) ≤ c := (le_div_iff₀ hS).1 h
  have h2 : (zz i + B) * τ ≤ (A + B) * 1.009375 * τ :=
    mul_le_mul_of_nonneg_right (by linarith [zz_le_top hi]) hτ
  linarith

theorem Dfun_neg (A B : ℕ) (σ θ : ℝ) : Dfun A B σ (-θ) = Dfun A B σ θ := by
  simp [Dfun, gainZero, gain, ell, neg_div_neg_eq]

/-- **Lemma 5.4 (ii)**, where `V = ∑ (z'² - z²) / 3` and `S = A + B`. -/
theorem lemma_5_4_ii {A B : ℕ} (hA : 80 ≤ A) (hAB : A ≤ B) {σ θ : ℝ} (hσ : 0 ≤ σ)
    (hθ : |θ| ≤ 1.5 / (A + B)) :
    Dfun A B σ θ ≤ 0.6 * (∑ i ∈ range A, ((zz i + B) ^ 2 - zz i ^ 2) / 3) * θ ^ 2 := by
  have hA' : (80 : ℝ) ≤ A := by exact_mod_cast hA
  have hAB' : (A : ℝ) ≤ B := by exact_mod_cast hAB
  wlog h0 : 0 ≤ θ with H
  · have := H hA hAB hσ (θ := -θ) (by rwa [abs_neg]) hA' hAB' (by linarith)
    rwa [Dfun_neg, neg_sq] at this
  rw [abs_of_nonneg h0] at hθ
  have key : ∀ σ > 0, gain A B σ θ ≤
      0.6 * (∑ i ∈ range A, ((zz i + B) ^ 2 - zz i ^ 2) / 3) * θ ^ 2 := by
    intro σ hσ
    rw [gain, mul_sum, sum_mul]
    refine sum_le_sum fun i hi => ?_
    refine (ell_sub_le_two hσ h0 (zz_pos i) (by simp) ?_).trans (le_of_eq (by ring))
    exact (zzB_mul_le hA hAB hi h0 hθ).trans (by norm_num)
  rcases hσ.eq_or_lt with rfl | hσ0
  · rcases h0.eq_or_lt with rfl | h1
    · simp [Dfun, gainZero]
    · refine Dfun_zero_le h1 ?_ key
      have hS : (0 : ℝ) < A + B := by linarith
      have h2 := (le_div_iff₀ hS).1 hθ
      have h3 : θ * 160 ≤ θ * (A + B) := mul_le_mul_of_nonneg_left (by linarith) h0
      linarith [pi_gt_three]
  · rw [Dfun_of_pos hσ0]
    exact key σ hσ0

/-! ### Lemma 5.5 -/

theorem deficit_neg (σ r τ : ℝ) : deficit σ r (-τ) = deficit σ r τ := by simp [deficit, turn]

theorem psi_neg (A B : ℕ) (σ θ : ℝ) : psi A B σ (-θ) = -psi A B σ θ := by
  rw [psi, psi]
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := θ)
    (fun τ => ∑ i ∈ range A, (deficit σ (zz i) τ - deficit σ (zz i + B) τ))
  simp only [deficit_neg, neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

theorem psi_eq_sum {A B : ℕ} {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) : psi A B σ θ =
    ∑ i ∈ range A, (∫ τ in (0 : ℝ)..θ, deficit σ (zz i) τ) -
      ∑ i ∈ range A, ∫ τ in (0 : ℝ)..θ, deficit σ (zz i + B) τ := by
  have h1 : ∀ i, IntervalIntegrable (deficit σ (zz i)) MeasureTheory.volume 0 θ := fun i =>
    (continuous_deficit hσ (zz_pos i)).intervalIntegrable _ _
  have h2 : ∀ i, IntervalIntegrable (deficit σ (zz i + B)) MeasureTheory.volume 0 θ := fun i =>
    (continuous_deficit hσ (zzB_pos B i)).intervalIntegrable _ _
  rw [psi, intervalIntegral.integral_finsetSum fun i _ => (h1 i).sub (h2 i), ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => intervalIntegral.integral_sub (h1 i) (h2 i)

theorem gthree_anti {v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) : gthree w ≤ gthree v := by
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt gthree
      (((3 * x ^ 2 * cosh x + x ^ 3 * sinh x) * sinh x ^ 3 -
        x ^ 3 * cosh x * (3 * sinh x ^ 2 * cosh x)) / (sinh x ^ 3) ^ 2) x := fun x hx => by
    have hS : sinh x ^ 3 ≠ 0 := (pow_pos (sinh_pos_iff.2 hx) 3).ne'
    have h1 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    have h2 : HasDerivAt (fun y => sinh y ^ 3) (3 * sinh x ^ 2 * cosh x) x :=
      ((hasDerivAt_sinh x).fun_pow 3).congr_deriv (by simp)
    exact (h1.mul (hasDerivAt_cosh x)).div h2 hS
  have hm : AntitoneOn gthree (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    rw [interior_Ioi] at hx
    have hx0 : 0 < x := hx
    have hS := sinh_pos_iff.2 hx0
    rw [(hd x hx).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have h1 := three_sinh_le (show 0 ≤ 2 * x by positivity)
    rw [sinh_two_mul, cosh_two_mul] at h1
    have h2 := cosh_sq x
    have h3 : 3 * (sinh x * cosh x) + x * sinh x ^ 2 - 3 * x * cosh x ^ 2 ≤ 0 := by nlinarith
    have h4 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x ^ 2 * sinh x ^ 2 by positivity) h3
    refine le_trans (le_of_eq ?_) h4
    ring
  exact hm hv (hv.trans_le hvw) hvw

theorem gThree_eq (r σ : ℝ) : gThree (2 * r * σ) = 2 * gthree (r * σ) := by
  rw [gThree, gthree, show 2 * r * σ / 2 = r * σ by ring]
  ring

theorem abs_sub_le_of_mem {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ M) (hb' : b ≤ M) :
    |a - b| ≤ M := abs_le.2 ⟨by linarith, by linarith⟩

/-- **Lemma 5.5 (i)**, with `x = 2 z`. -/
theorem lemma_5_5_i (A B : ℕ) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    |psi A B σ θ| ≤ 1 / 6 * |θ / σ| ^ 3 * ∑ i ∈ range A, gThree (2 * zz i * σ) := by
  wlog h0 : 0 ≤ θ with H
  · have := H A B hσ (-θ) (by linarith)
    rwa [psi_neg, abs_neg, neg_div, abs_neg] at this
  have key : ∀ r : ℝ, 0 < r → 0 ≤ (∫ τ in (0 : ℝ)..θ, deficit σ r τ) ∧
      (∫ τ in (0 : ℝ)..θ, deficit σ r τ) ≤ 1 / 3 * (θ / σ) ^ 3 * gthree (r * σ) := by
    intro r hr
    refine ⟨intervalIntegral.integral_nonneg h0 fun τ _ => deficit_nonneg hσ hr τ, ?_⟩
    refine (integral_le_of_deriv (g := fun τ => gthree (r * σ) / σ ^ 3 * τ ^ 2)
      (G := fun τ => gthree (r * σ) / σ ^ 3 * (τ ^ 3 / 3)) h0
      ((continuous_deficit hσ hr).intervalIntegrable _ _) (fun x _ => ?_) (by fun_prop)
      fun x _ => ?_).trans (le_of_eq (by ring))
    · have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
      exact ((h1.div_const 3).const_mul _).congr_deriv (by ring)
    · exact (deficit_le hσ hr x).trans (le_of_eq (by ring))
  have hq : 0 ≤ θ / σ := by positivity
  have e : 1 / 6 * |θ / σ| ^ 3 * ∑ i ∈ range A, gThree (2 * zz i * σ) =
      ∑ i ∈ range A, 1 / 3 * (θ / σ) ^ 3 * gthree (zz i * σ) := by
    rw [abs_of_nonneg hq, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [gThree_eq]; ring
  rw [psi_eq_sum hσ, e]
  refine abs_sub_le_of_mem (sum_nonneg fun i _ => (key _ (zz_pos i)).1)
    (sum_nonneg fun i _ => (key _ (zzB_pos B i)).1) (sum_le_sum fun i _ => (key _ (zz_pos i)).2)
    (sum_le_sum fun i _ => (key _ (zzB_pos B i)).2.trans ?_)
  have hz := zz_pos i
  exact mul_le_mul_of_nonneg_left (gthree_anti (by positivity)
    (mul_le_mul_of_nonneg_right (by simp) hσ.le)) (by positivity)

/-- **Lemma 5.5 (ii)**, where `S = A + B`. -/
theorem lemma_5_5_ii {A B : ℕ} (hA : 80 ≤ A) (hAB : A ≤ B) {σ θ : ℝ} (hσ : 0 < σ)
    (hS : (A + B) * σ ≤ 2) (hθ : |θ| ≤ 1.5 / (A + B)) :
    |psi A B σ θ| ≤ 1.29 / 45 * σ * |θ| ^ 3 * ∑ i ∈ range A, (zz i + B) ^ 4 := by
  wlog h0 : 0 ≤ θ with H
  · have := H hA hAB hσ hS (θ := -θ) (by rwa [abs_neg]) (by linarith)
    rwa [psi_neg, abs_neg, abs_neg] at this
  rw [abs_of_nonneg h0] at hθ ⊢
  have hA' : (80 : ℝ) ≤ A := by exact_mod_cast hA
  have hAB' : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hS0 : (0 : ℝ) < A + B := by linarith
  have hσ' : σ ≤ 2 / (A + B) := by rw [le_div_iff₀ hS0]; linarith
  have hq : Continuous fun τ : ℝ => 1 / σ * (τ ^ 2 / (σ ^ 2 + τ ^ 2)) :=
    continuous_const.mul ((continuous_pow 2).div (by fun_prop) fun τ => by positivity)
  set Λ : ℝ → ℝ := fun r => ∫ τ in (0 : ℝ)..θ, (1 / σ * (τ ^ 2 / (σ ^ 2 + τ ^ 2)) - deficit σ r τ)
    with hΛ
  have key : ∀ r : ℝ, 0 < r → r * σ ≤ 2.02 → r * θ ≤ 1.5141 →
      0 ≤ Λ r ∧ Λ r ≤ 1.29 / 45 * σ * θ ^ 3 * r ^ 4 := by
    intro r hr h1 h2
    have h3 : ∀ τ, 0 ≤ τ → τ ≤ θ →
        0 ≤ 1 / σ * (τ ^ 2 / (σ ^ 2 + τ ^ 2)) - deficit σ r τ ∧
        1 / σ * (τ ^ 2 / (σ ^ 2 + τ ^ 2)) - deficit σ r τ ≤ r * σ * (r * phaseMajor (r * τ)) := by
      intro τ h4 h5
      obtain ⟨h6, h7⟩ := phase_bounds (v := r * σ) (y := r * τ) (by positivity) h1 (by positivity)
        ((mul_le_mul_of_nonneg_left h5 hr.le).trans h2)
      have hSh : 0 < sinh (r * σ) := sinh_pos_iff.2 (by positivity)
      have h8 := turn_denom_pos hσ hr τ
      have e : 1 / σ * (τ ^ 2 / (σ ^ 2 + τ ^ 2)) - deficit σ r τ =
          1 / σ * ((r * τ) ^ 2 / ((r * σ) ^ 2 + (r * τ) ^ 2) - r * σ * cosh (r * σ) / sinh (r * σ) *
            (sin (r * τ) ^ 2 / (sinh (r * σ) ^ 2 + sin (r * τ) ^ 2))) := by
        have e1 : (r * τ) ^ 2 / ((r * σ) ^ 2 + (r * τ) ^ 2) = τ ^ 2 / (σ ^ 2 + τ ^ 2) := by
          field_simp
        rw [deficit_eq hσ hr, e1, mul_sub]
        congr 1
        field_simp
      rw [e]
      refine ⟨mul_nonneg (by positivity) h6,
        (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq ?_)⟩
      field_simp
    have h9 : ∀ τ ∈ Set.Icc 0 θ, π ^ 2 - (r * τ) ^ 2 ≠ 0 := fun τ hτ => by
      have h10 := (mul_le_mul_of_nonneg_left hτ.2 hr.le).trans h2
      have h11 : 0 ≤ r * τ := mul_nonneg hr.le hτ.1
      nlinarith [pi_gt_three]
    refine ⟨intervalIntegral.integral_nonneg h0 fun τ hτ => (h3 τ hτ.1 hτ.2).1, ?_⟩
    have h12 := integral_le_of_deriv (g := fun τ => r * σ * (r * phaseMajor (r * τ)))
      (G := fun τ => r * σ * phaseMajorInt (r * τ)) h0
      ((hq.sub (continuous_deficit hσ hr)).intervalIntegrable _ _) (fun x hx => ?_) (fun x hx => ?_)
      fun x hx => (h3 x hx.1.le hx.2.le).2
    · refine h12.trans ?_
      have h13 := phaseMajorInt_le (y := r * θ) (by positivity) h2
      have h14 : phaseMajorInt (r * 0) = 0 := by simp [phaseMajorInt]
      rw [h14]
      have h15 := mul_le_mul_of_nonneg_left h13 (show 0 ≤ r * σ by positivity)
      refine le_trans (le_of_eq (by ring)) (h15.trans (le_of_eq (by ring)))
    · refine (((hasDerivAt_phaseMajorInt (h9 x hx)).comp x (hasDerivAt_const_mul r)).const_mul
        (r * σ)).congr_deriv (by ring)
    · have h16 := h9 x hx
      refine ContinuousAt.continuousWithinAt ?_
      have h17 : π ^ 2 * (π ^ 2 - (r * x) ^ 2) ^ 2 ≠ 0 := by positivity
      unfold phaseMajor
      fun_prop (disch := exact h17)
  have hr : ∀ i ∈ range A, (zz i + B) * σ ≤ 2.02 ∧ (zz i + B) * θ ≤ 1.5141 := fun i hi =>
    ⟨(zzB_mul_le hA hAB hi hσ.le hσ').trans (by norm_num),
      (zzB_mul_le hA hAB hi h0 hθ).trans (by norm_num)⟩
  have hz : ∀ i ∈ range A, 0 ≤ Λ (zz i) ∧ Λ (zz i) ≤ 1.29 / 45 * σ * θ ^ 3 * (zz i + B) ^ 4 := by
    intro i hi
    have hz0 := zz_pos i
    have hle : zz i ≤ zz i + B := by simp
    obtain ⟨h1, h2⟩ := key (zz i) hz0 ((mul_le_mul_of_nonneg_right hle hσ.le).trans (hr i hi).1)
      ((mul_le_mul_of_nonneg_right hle h0).trans (hr i hi).2)
    exact ⟨h1, h2.trans (by gcongr)⟩
  have e : psi A B σ θ = ∑ i ∈ range A, Λ (zz i + B) - ∑ i ∈ range A, Λ (zz i) := by
    rw [psi_eq_sum hσ, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi := hq.intervalIntegrable (μ := MeasureTheory.volume) 0 θ
    rw [hΛ]
    simp only
    rw [intervalIntegral.integral_sub hi ((continuous_deficit hσ (zz_pos i)).intervalIntegrable _ _),
      intervalIntegral.integral_sub hi
        ((continuous_deficit hσ (zzB_pos B i)).intervalIntegrable _ _)]
    ring
  rw [e, mul_sum]
  exact abs_sub_le_of_mem (sum_nonneg fun i hi => (key _ (zzB_pos B i) (hr i hi).1 (hr i hi).2).1)
    (sum_nonneg fun i hi => (hz i hi).1)
    (sum_le_sum fun i hi => (key _ (zzB_pos B i) (hr i hi).1 (hr i hi).2).2)
    (sum_le_sum fun i hi => (hz i hi).2)

/-! ### Counting -/

/-- **Formula (5.2)**, where `S = A + B`. -/
theorem formula_5_2 {A B : ℕ} (hAB : A ≤ B) (r : ℝ) :
    max 0 (min r (min A (A + B - r))) - 5 / 2 ≤
      (#{i ∈ range A | zz i ≤ r ∧ r < zz i + B} : ℝ) := by
  have h0 : (0 : ℝ) ≤ #{i ∈ range A | zz i ≤ r ∧ r < zz i + B} := Nat.cast_nonneg _
  rcases le_total (min r (min (A : ℝ) (A + B - r))) 0 with h | h
  · rw [max_eq_left h]; linarith
  rw [max_eq_right h]
  have h1 : min r (min (A : ℝ) (A + B - r)) ≤ r := min_le_left _ _
  have h2 : min r (min (A : ℝ) (A + B - r)) ≤ A := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : min r (min (A : ℝ) (A + B - r)) ≤ A + B - r := (min_le_right _ _).trans (min_le_right _ _)
  generalize min r (min (A : ℝ) (A + B - r)) = M at *
  rcases lt_or_ge r (5 / 2) with hr | hr
  · linarith
  set f := ⌊r - 5 / 2⌋₊ with hf
  have h4 : (f : ℝ) ≤ r - 5 / 2 := Nat.floor_le (by linarith)
  have h5 : r - 5 / 2 < f + 1 := Nat.lt_floor_add_one _
  have hsub : Ico (f + 1 - B) (min A (f + 1)) ⊆ {i ∈ range A | zz i ≤ r ∧ r < zz i + B} := by
    intro i hi
    rw [mem_Ico, lt_min_iff] at hi
    obtain ⟨hi1, hi2, hi3⟩ := hi
    have hi4 : (i : ℝ) ≤ f := by exact_mod_cast Nat.lt_succ_iff.1 hi3
    have hi5 : (f : ℝ) + 1 ≤ i + B := by exact_mod_cast (show f + 1 ≤ i + B by omega)
    rw [mem_filter, mem_range, zz]
    exact ⟨hi2, by linarith, by linarith⟩
  have h6 := card_le_card hsub
  rw [Nat.card_Ico] at h6
  have h7 : A ≤ min A (f + 1) - (f + 1 - B) ∨ f + 1 ≤ min A (f + 1) - (f + 1 - B) ∨
      A + B ≤ min A (f + 1) - (f + 1 - B) + (f + 1) := by omega
  have h8 : ((min A (f + 1) - (f + 1 - B) : ℕ) : ℝ) ≤
      #{i ∈ range A | zz i ≤ r ∧ r < zz i + B} := by exact_mod_cast h6
  rcases h7 with h7 | h7 | h7
  · have : (A : ℝ) ≤ (min A (f + 1) - (f + 1 - B) : ℕ) := by exact_mod_cast h7
    linarith
  · have : (f + 1 : ℝ) ≤ (min A (f + 1) - (f + 1 - B) : ℕ) := by exact_mod_cast h7
    linarith
  · have : (A + B : ℝ) ≤ (min A (f + 1) - (f + 1 - B) : ℕ) + (f + 1) := by exact_mod_cast h7
    linarith

end BBKQProductMonotonicity
