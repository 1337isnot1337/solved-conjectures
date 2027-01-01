import Conjectures.ChaudharyKhmiriMazhouda.Certificate
import Conjectures.ChaudharyKhmiriMazhouda.HeckeL
import Conjectures.ChaudharyKhmiriMazhouda.Twist

/-!
# The Chaudhary–Khmiri–Mazhouda conjecture on Li coefficients is false

The conjecture says that the real parts of the Li coefficients `λ_π(n)` of an automorphic
L-function are positive and increasing in `n`. Here `λ_π(n)` is the limit, as `T → ∞`, of the sum
of `1 - (1 - 1/ρ)^n` over the zeros `ρ` of the completed L-function with `|Im ρ| ≤ T`, counted with
multiplicity (`liCutoff`).

Let `π₈` be the twist of the quadratic character modulo three by the idele norm to the power `8i`.
It is a unitary character of the idele class group of `ℚ` and `L(s, π₈) = L(s + 8i, χ)`. We prove
that all its Li coefficients exist and that `Re λ(2) - Re λ(1) < -3/2`. Hence monotonicity fails for
the unitary Hecke characters of `ℚ`, which is the case `GL₁` of the conjecture, and for the
analytic class `S♯♭` of the source. No hypothesis on the location of zeros is used.
-/

namespace ChaudharyKhmiriMazhouda

open Complex Filter Topology DirichletCharacter

/-! ### Constant factors -/

lemma liCutoff_const_mul {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} (hc : c ≠ 0) :
    liCutoff (fun s => c * F s) = liCutoff F := by
  funext n T
  have h1 : ∀ ρ, mult (fun s => c * F s) ρ = mult F ρ := by
    intro ρ
    have h2 : analyticOrderAt (fun _ : ℂ => c) ρ = 0 :=
      analyticAt_const.analyticOrderAt_eq_zero.2 hc
    have h3 := analyticOrderAt_mul (f := fun _ => c) (g := F) (z₀ := ρ) analyticAt_const
      (hF.analyticAt ρ)
    rw [h2, zero_add] at h3
    exact congrArg ENat.toNat h3
  simp only [liCutoff, h1, mul_eq_zero, hc, false_or]

/-! ### The completed function of the twist -/

/-- The completed function `ξ(s, π₈) = 3^(s/2) Γ_ℝ(s + 1 + 8i) L(s + 8i, χ)` in the normalization
of the source, as an entire function. -/
noncomputable def xi (s : ℂ) : ℂ := (3 : ℂ) ^ (s / 2) * completedLFunction chi (s + 8 * I)

lemma xi_eq_shifted : xi = fun s => (3 : ℂ) ^ (-(1 + 8 * I) / 2) * shifted 8 s := by
  funext s
  have e : ((8 : ℝ) : ℂ) = 8 := by norm_num
  rw [xi, shifted, Lam, e, ← mul_assoc, ← cpow_add _ _ (by norm_num)]
  ring_nf

lemma three_cpow_ne (z : ℂ) : (3 : ℂ) ^ z ≠ 0 := by simp [cpow_eq_zero_iff]

/-- `xi` is the completed L-function of the Hecke character `π₈`. -/
theorem xi_isCompletedL : twistCharacter.IsCompletedL xi where
  entire := by rw [xi_eq_shifted]; exact (shifted_strip 8).diff.const_mul _
  eq_product := by
    refine ⟨1 + 8 * I, archimedean_twist, fun s hs => ?_⟩
    have h1 : Gammaℝ (s + 8 * I + 1) ≠ 0 :=
      Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    rw [xi, completed_eq h1, conductor_twist, finiteL_twist hs]
    push_cast; ring_nf

lemma xi_zero_ne : xi 0 ≠ 0 := by
  rw [xi_eq_shifted]
  exact mul_ne_zero (three_cpow_ne _) (shifted_strip 8).zero_ne

/-- The functional equation (2) of the source for `π₈`, in contragredient form: the contragredient
is the twist by `-8i`, and the constant has modulus one. The printed form, with complex conjugates, is
`xi_functional_conj`. -/
theorem xi_functional (s : ℂ) : ‖(3 : ℂ) ^ (-(8 * I))‖ = 1 ∧
    xi s = (3 : ℂ) ^ (-(8 * I)) *
      ((3 : ℂ) ^ ((1 - s) / 2) * completedLFunction chi (1 - s - 8 * I)) := by
  constructor
  · have := norm_cpow_eq_rpow_re_of_pos (show (0 : ℝ) < 3 by norm_num) (-(8 * I))
    norm_num at this
    exact this
  · have h1 := Lam_one_sub (s + 8 * I)
    have e : 1 - (s + 8 * I) = 1 - s - 8 * I := by ring
    rw [e, Lam, Lam] at h1
    have h2 : xi s = (3 : ℂ) ^ (-(1 + 8 * I) / 2) *
        ((3 : ℂ) ^ ((s + 8 * I + 1) / 2) * completedLFunction chi (s + 8 * I)) := by
      rw [xi, ← mul_assoc, ← cpow_add _ _ (by norm_num)]; ring_nf
    rw [h2, ← h1, ← mul_assoc, ← mul_assoc, ← cpow_add _ _ (by norm_num),
      ← cpow_add _ _ (by norm_num)]
    ring_nf

/-! ### The Li coefficients of the twist -/

/-- All Li coefficients of the twist exist, as complex limits. -/
theorem exists_li (n : ℕ) : ∃ l : ℂ, Tendsto (liCutoff xi n) atTop (𝓝 l) := by
  rw [xi_eq_shifted, liCutoff_const_mul (shifted_strip 8).diff (three_cpow_ne _)]
  exact (shifted_strip 8).exists_limit (by norm_num) (shifted_conj 8) (shifted_small 8) n

/-- Equations (6) and (7): the two derivatives of `log ξ` at `1` have real part `D`. -/
theorem logDeriv_eq_Dvalue :
    (logDeriv (shifted 8) 1).re + (deriv (logDeriv (shifted 8)) 1).re = Dvalue := by
  have hre : (0 : ℝ) < (1 + 8 * I).re := by simp
  have hL : Lchi (1 + 8 * I) ≠ 0 :=
    LFunction_ne_zero_of_one_le_re chi (Or.inl chi_ne_one) (by simp)
  have e : ((8 : ℝ) : ℂ) = 8 := by norm_num
  have e2 : (1 + 8 * I + 1) / 2 = 1 + 4 * I := by ring
  rw [logDeriv_shifted, deriv_logDeriv_shifted, e, logDeriv_Lam hre hL, deriv_logDeriv_Lam hre hL,
    e2, Dvalue, logDeriv_apply]
  have h2 : ∀ z : ℂ, (1 / 2 * z).re = 1 / 2 * z.re := fun z => by simp
  have h4 : ∀ z : ℂ, (1 / 4 * z).re = 1 / 4 * z.re := fun z => by simp
  simp only [add_re, sub_re, ofReal_re, h2, h4]
  ring

/-- Equations (6), (7): the difference of the first two Li coefficients of any constant multiple of
the twisted completed function is `D`. -/
lemma li_difference {c : ℂ} (hc : c ≠ 0) {l : ℕ → ℂ}
    (hl : ∀ n, 1 ≤ n → Tendsto (liCutoff (fun s => c * shifted 8 s) n) atTop (𝓝 (l n))) :
    (l 2).re - (l 1).re = Dvalue := by
  rw [liCutoff_const_mul (shifted_strip 8).diff hc] at hl
  have h1 := tendsto_nhds_unique ((continuous_re.tendsto _).comp (hl 1 le_rfl))
    (shifted_strip 8).tendsto_li_one
  have h2 := tendsto_nhds_unique ((continuous_re.tendsto _).comp (hl 2 one_le_two))
    (shifted_strip 8).tendsto_li_two
  rw [← logDeriv_eq_Dvalue, h1, h2]; ring

/-- The theorem of the written proof, inequality (2): the Li coefficients `l n` of `π₈` exist, and
`Re λ(2) - Re λ(1) < -3/2`. -/
theorem twist_decrease : ∃ l : ℕ → ℂ, (∀ n, Tendsto (liCutoff xi n) atTop (𝓝 (l n))) ∧
    (l 2).re - (l 1).re = Dvalue ∧ (l 2).re - (l 1).re < -3 / 2 := by
  choose l hl using exists_li
  have h : (l 2).re - (l 1).re = Dvalue := by
    refine li_difference (three_cpow_ne (-(1 + 8 * I) / 2)) fun n _ => ?_
    rw [← xi_eq_shifted]; exact hl n
  exact ⟨l, hl, h, h ▸ Dvalue_lt⟩

/-! ### The conjecture -/

/-- The assertion of the conjecture for one completed L-function `ξ`: the real parts of its Li
coefficients `l n`, `n ≥ 1`, are positive and increasing. -/
def LiPositiveIncreasing (ξ : ℂ → ℂ) : Prop :=
  ∀ l : ℕ → ℂ, (∀ n, 1 ≤ n → Tendsto (liCutoff ξ n) atTop (𝓝 (l n))) →
    ∀ n, 1 ≤ n → 0 < (l n).re ∧ (l n).re < (l (n + 1)).re

/-- Monotonicity alone, in the weak sense. -/
def LiMonotone (ξ : ℂ → ℂ) : Prop :=
  ∀ l : ℕ → ℂ, (∀ n, 1 ≤ n → Tendsto (liCutoff ξ n) atTop (𝓝 (l n))) →
    ∀ n, 1 ≤ n → (l n).re ≤ (l (n + 1)).re

lemma LiPositiveIncreasing.monotone {ξ : ℂ → ℂ} (h : LiPositiveIncreasing ξ) : LiMonotone ξ :=
  fun l hl n hn => (h l hl n hn).2.le

lemma not_monotone {c : ℂ} (hc : c ≠ 0) : ¬LiMonotone (fun s => c * shifted 8 s) := by
  intro h
  have h1 : ∀ n, ∃ l : ℂ, Tendsto (liCutoff (fun s => c * shifted 8 s) n) atTop (𝓝 l) := by
    intro n
    rw [liCutoff_const_mul (shifted_strip 8).diff hc]
    exact (shifted_strip 8).exists_limit (by norm_num) (shifted_conj 8) (shifted_small 8) n
  choose l hl using h1
  have h2 := li_difference hc (fun n _ => hl n)
  have h3 := h l (fun n _ => hl n) 1 le_rfl
  have := Dvalue_lt
  norm_num at h3
  linarith

/-- Weak monotonicity fails for a unitary Hecke character of `ℚ`. -/
theorem hecke_monotonicity_false : ¬∀ (ψ : HeckeCharacter) (ξ : ℂ → ℂ), ψ.IsCompletedL ξ →
    ξ 0 ≠ 0 → LiMonotone ξ := by
  intro h
  have := h twistCharacter xi xi_isCompletedL xi_zero_ne
  rw [xi_eq_shifted] at this
  exact not_monotone (three_cpow_ne _) this

/-- The conjecture is false for the unitary Hecke characters of `ℚ`, the case `GL₁`. -/
theorem conjecture_false : ¬∀ (ψ : HeckeCharacter) (ξ : ℂ → ℂ), ψ.IsCompletedL ξ →
    ξ 0 ≠ 0 → LiPositiveIncreasing ξ := fun h =>
  hecke_monotonicity_false fun ψ ξ h1 h2 => (h ψ ξ h1 h2).monotone

/-- Weak monotonicity fails in the analytic class `S♯♭` of the source. -/
theorem sflat_monotonicity_false : ¬∀ F ξ : ℂ → ℂ, SFlat F ξ → ξ 0 ≠ 0 → LiMonotone ξ := by
  intro h
  obtain ⟨w, hw⟩ := twist_mem_SFlat
  exact not_monotone xiFlat_const_ne (h twistL xiFlat ⟨_, _, _, _, _, w, hw⟩
    (mul_ne_zero xiFlat_const_ne (shifted_strip 8).zero_ne))

/-- Section 6: a vertical shift preserves the real parts of the zeros, so the Riemann hypothesis
for `L(s, χ)` and for the twist are equivalent. -/
theorem riemann_hypothesis_iff : (∀ ρ, xi ρ = 0 → ρ.re = 1 / 2) ↔
    ∀ ρ, completedLFunction chi ρ = 0 → ρ.re = 1 / 2 := by
  have h : ∀ ρ, xi ρ = 0 ↔ completedLFunction chi (ρ + 8 * I) = 0 := fun ρ => by
    simp [xi]
  constructor
  · intro h1 ρ hρ
    have := h1 (ρ - 8 * I) ((h _).2 (by rwa [sub_add_cancel]))
    simpa using this
  · intro h1 ρ hρ
    simpa using h1 _ ((h ρ).1 hρ)

/-! ### Additional checks -/

/-- The refutation as a direct existence statement: some unitary Hecke character of `ℚ` has an entire
completed L-function whose Li coefficients all exist and satisfy `Re λ(2) < Re λ(1) - 3/2`. -/
theorem exists_hecke_decrease : ∃ (ψ : HeckeCharacter) (ξ : ℂ → ℂ) (l : ℕ → ℂ),
    ψ.IsCompletedL ξ ∧ ξ 0 ≠ 0 ∧ (∀ n, Tendsto (liCutoff ξ n) atTop (𝓝 (l n))) ∧
      (l 2).re < (l 1).re - 3 / 2 := by
  obtain ⟨l, hl, -, h⟩ := twist_decrease
  exact ⟨twistCharacter, xi, l, xi_isCompletedL, xi_zero_ne, hl, by linarith⟩

/-- The archimedean parameter of a Hecke character is unique. -/
theorem HeckeCharacter.IsArchimedeanParameter.unique {ψ : HeckeCharacter} {k k' : ℂ}
    (h : ψ.IsArchimedeanParameter k) (h' : ψ.IsArchimedeanParameter k') : k = k' := by
  obtain ⟨e, t, he, rfl, hx⟩ := h
  obtain ⟨e', t', he', rfl, hx'⟩ := h'
  have h1 : e = e' := by
    have h2 := (hx (-1)).symm.trans (hx' (-1))
    interval_cases e <;> interval_cases e' <;> first | rfl | (norm_num at h2)
  have h3 : ∀ u : ℝ, exp (((t - t') * u : ℝ) * I) = 1 := by
    intro u
    have h4 := (hx (Units.mk0 (Real.exp u) (Real.exp_pos u).ne')).symm.trans
      (hx' (Units.mk0 (Real.exp u) (Real.exp_pos u).ne'))
    simp only [Units.val_mk0, (Real.exp_pos u).not_gt, ite_false, one_mul,
      abs_of_pos (Real.exp_pos u), Real.log_exp] at h4
    rw [show (((t - t') * u : ℝ) : ℂ) * I = t * u * I - t' * u * I by push_cast; ring, exp_sub, h4,
      div_self (exp_ne_zero _)]
  have h5 : t = t' := by
    by_contra hne
    have h6 := h3 (Real.pi / (t - t'))
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 hne), exp_pi_mul_I] at h6
    norm_num at h6
  rw [h1, h5]

/-- A Hecke character has at most one entire completed L-function. -/
theorem HeckeCharacter.IsCompletedL.unique {ψ : HeckeCharacter} {ξ η : ℂ → ℂ}
    (h : ψ.IsCompletedL ξ) (h' : ψ.IsCompletedL η) : ξ = η := by
  obtain ⟨k, hk, hp⟩ := h.eq_product
  obtain ⟨k', hk', hp'⟩ := h'.eq_product
  obtain rfl := hk.unique hk'
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 2) (fun z _ => h.entire.analyticAt z)
    (fun z _ => h'.entire.analyticAt z) ?_
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
  rw [hp s hs, hp' s hs]

/-- The functional equation (2) of the source in its printed form,
`ξ(s) = ε conj(ξ(1 - conj s))` with `|ε| = 1`. -/
theorem xi_functional_conj (s : ℂ) :
    xi s = (3 : ℂ) ^ (-(8 * I)) * (starRingEnd ℂ) (xi (1 - (starRingEnd ℂ) s)) := by
  have h1 := (shifted_strip 8).symm s
  rw [one_mul] at h1
  have h2 : (starRingEnd ℂ) ((3 : ℂ) ^ (-(1 + 8 * I) / 2)) = (3 : ℂ) ^ (-(1 - 8 * I) / 2) := by
    have h4 : (3 : ℂ).arg ≠ Real.pi := by
      have := arg_ofReal_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)
      rw [ofReal_ofNat] at this
      rw [this]; exact Real.pi_pos.ne
    have h3 := cpow_conj 3 (-(1 + 8 * I) / 2) h4
    have e3 : (starRingEnd ℂ) (3 : ℂ) = 3 := map_ofNat _ 3
    rw [e3] at h3
    rw [← h3]; congr 1
    simp only [map_div₀, map_neg, map_add, map_mul, map_one, map_ofNat, conj_I]
    ring
  rw [xi_eq_shifted]
  simp only [map_mul]
  rw [← h1, h2, ← mul_assoc, ← cpow_add _ _ (by norm_num)]
  ring_nf

end ChaudharyKhmiriMazhouda
