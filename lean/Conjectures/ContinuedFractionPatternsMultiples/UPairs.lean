import Conjectures.ContinuedFractionPatternsMultiples.Avoid

/-!
# Pairs in a sequence of growing windows

Section 1 of `UNIFORM.md`. Given numbers `α_i` with a common constant of bad approximation and
scales `X_i → ∞`, the pairs for a multiplier `n` are the limits along subsequences in `i` of
`(a_{log X_i + s} U(-n α_i) L_i, L_i)` for a fixed real `s`, the second component taken in every
`ℚ_[p]`. They satisfy the properties of Section 1 of the recurrence proof, and if the uniform
conclusion fails at the scales `X_i` they avoid the open set `V`.
-/

namespace ContinuedFractionPatternsMultiples

open Set Filter Topology Matrix
open QueffelecContinuedFractionNormal

/-- The matrices (4) with index at least `I` and time shift `s`, with their integral bases. -/
def SsetU (αs Xs : ℕ → ℝ) (n : ℕ) (s : ℝ) (I : ℕ) : Set Pair :=
  {z | ∃ i, I ≤ i ∧ ∃ L ∈ Γ, z = (a (Real.log (Xs i) + s) * U (-(n * αs i)) * toR L, toP L)}

/-- The pairs for the multiplier `n`: limits along subsequences in `i` of (4), for some fixed
time shift `s`. -/
def PU (αs Xs : ℕ → ℝ) (n : ℕ) : Set Pair :=
  {z | ∃ s : ℝ, ∀ I : ℕ, z ∈ closure (SsetU αs Xs n s I)}

variable {αs Xs : ℕ → ℝ}

theorem PU_integral {n : ℕ} {z : Pair} (hz : z ∈ PU αs Xs n) : Integral z.2 := by
  obtain ⟨s, hs⟩ := hz
  have h : closure (SsetU αs Xs n s 0) ⊆ {z : Pair | Integral z.2} := by
    refine closure_minimal ?_ (isClosed_integral.preimage continuous_snd)
    rintro _ ⟨i, -, L, hL, rfl⟩
    exact toP_integral hL
  exact h (hs 0)

/-- **Rule (6) for the pairs in windows.** -/
theorem PU_op {n : ℕ} {z : Pair} (hz : z ∈ PU αs Xs n) {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hBn : B ∣ n) {R : ZM} (hR : R.det = A * B ∨ R.det = -(A * B)) (hc : Cond z.2 A B R)
    (s' : ℝ) : op A B s' R z ∈ PU αs Xs (n * A / B) := by
  obtain ⟨s, hs⟩ := hz
  refine ⟨s + s', fun I => ?_⟩
  have h1 := mem_closure_iff_frequently.1 (hs I)
  have h3 : z ∈ closure (SsetU αs Xs n s I ∩ {w | Integral w.2 → Cond w.2 A B R}) :=
    mem_closure_iff_frequently.2 (h1.and_eventually (eventually_cond hA hB R hc))
  refine map_mem_closure (continuous_op A B s' R) h3 ?_
  rintro _ ⟨⟨i, hi, L, hL, rfl⟩, hcL⟩
  obtain ⟨L', hL', hP, hRe⟩ := exists_newBasis hA hB hL hR (hcL (toP_integral hL))
  refine ⟨i, hi, L', hL', ?_⟩
  have e : ((n * A / B : ℕ) : ℝ) * αs i = A * (n * αs i) / B := by
    rw [Nat.cast_div (dvd_mul_of_dvd_left hBn A) (by exact_mod_cast hB.ne')]
    push_cast; ring
  simp only [op, Prod.mk.injEq]
  refine ⟨?_, funext hP⟩
  rw [opR_basis hA hB s' _ _ hRe, e, add_assoc]

/-- The product of the two coordinates of a column of a pair for `n` is at least `c / n`. -/
theorem PU_col {c : ℝ} (hb : ∀ i, Bad c (αs i)) (hX : Tendsto (fun i => Real.log (Xs i)) atTop atTop)
    {n : ℕ} (hn : 0 < n) {z : Pair} (hz : z ∈ PU αs Xs n) (l : Fin 2) :
    c / n ≤ |z.1 0 l * z.1 1 l| := by
  obtain ⟨s, hs⟩ := hz
  by_contra hlt
  push Not at hlt
  set X := |z.1 0 l| + 1
  have hc0 : Continuous fun w : Pair => w.1 0 l :=
    (continuous_apply l).comp ((continuous_apply 0).comp continuous_fst)
  have hc1 : Continuous fun w : Pair => w.1 1 l :=
    (continuous_apply l).comp ((continuous_apply 1).comp continuous_fst)
  have hO : {w : Pair | |w.1 0 l * w.1 1 l| < c / n ∧ |w.1 0 l| < X} ∈ 𝓝 z :=
    ((isOpen_lt (continuous_abs.comp (hc0.mul hc1)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp hc0) continuous_const)).mem_nhds ⟨hlt, by simp [X]⟩
  obtain ⟨I, hI⟩ := eventually_atTop.1 (hX.eventually_ge_atTop (X - s))
  obtain ⟨w, ⟨h1, h2⟩, i, hi, L, hL, rfl⟩ := mem_closure_iff_nhds.1 (hs I) _ hO
  rcases col_bound (bad_mul (hb i) hn) (Real.log (Xs i) + s) hL l with h | h
  · exact absurd h (not_le.2 h1)
  · have h4 := Real.add_one_le_exp (Real.log (Xs i) + s)
    have := hI i hi
    linarith

/-- **Section 1 of `UNIFORM.md`.** The pairs in windows satisfy the properties used in
Sections 2–6 of the recurrence proof. -/
theorem ops_PU {c : ℝ} (hc : 0 < c) (hb : ∀ i, Bad c (αs i))
    (hX : Tendsto (fun i => Real.log (Xs i)) atTop atTop) : Ops (PU αs Xs) where
  integral := fun _ _ _ hz => PU_integral hz
  op := fun _ _ _ hz _ _ hA hB hBn _ hR hcz s => PU_op hz hA hB hBn hR hcz s
  offdiag := by
    intro n z hn hz
    have hc' : 0 < c / n := div_pos hc (by exact_mod_cast hn)
    have h1 := PU_col hb hX hn hz 1
    have h0 := PU_col hb hX hn hz 0
    constructor
    · intro h; rw [h, zero_mul, abs_zero] at h1; linarith
    · intro h; rw [h, mul_zero, abs_zero] at h0; linarith

/-- The failure of the uniform conclusion at the scale `X_i` with `N = L = i + 1`: no multiplier
`n ≤ i + 1` has an occurrence of `w` following a denominator in `[e^{-(i+1)} X_i, e^{i+1} X_i]`. -/
def Fails (αs Xs : ℕ → ℝ) {k : ℕ} (w : Fin k → ℕ) : Prop :=
  ∀ i n : ℕ, 0 < n → n ≤ i + 1 → ∀ m : ℕ,
    Real.exp (-((i + 1 : ℕ) : ℝ)) * Xs i ≤ convDen (n * αs i) m →
    (convDen (n * αs i) m : ℝ) ≤ Real.exp ((i + 1 : ℕ) : ℝ) * Xs i → ¬ Occurs (n * αs i) w m

/-- **Property 2 of `UNIFORM.md`.** If the uniform conclusion fails at the scales `X_i`, no pair
for `n` has real matrix in `V`. -/
theorem PU_avoid {c : ℝ} (hc : 0 < c) (hb : ∀ i, Bad c (αs i)) (hXpos : ∀ i, 0 < Xs i)
    {r₁ r₂ : ℝ} (h1 : 1 < r₁) {k : ℕ} {w : Fin k → ℕ}
    (hcyl : ∀ z ∈ Ioo r₁ r₂, Irrational z → z⁻¹ ∈ cyl (List.ofFn w)) (hF : Fails αs Xs w)
    {n : ℕ} (hn : 0 < n) {z : Pair} (hz : z ∈ PU αs Xs n) : z.1 ∉ Vset r₁ r₂ := by
  rintro ⟨L₀, hL₀, hV⟩
  obtain ⟨s, hs⟩ := hz
  set h₀ := (z.1 * toR L₀) 1 1
  have hh₀ : 0 < h₀ := hV.1.trans hV.2.1
  have hcont : Continuous fun x : Pair => x.1 * toR L₀ := continuous_fst.matrix_mul continuous_const
  have hc11 : Continuous fun x : Pair => (x.1 * toR L₀) 1 1 :=
    (continuous_apply 1).comp ((continuous_apply 1).comp hcont)
  have hO : {x : Pair | x.1 * toR L₀ ∈ V0 r₁ r₂ ∧ h₀ / 2 < (x.1 * toR L₀) 1 1 ∧
      (x.1 * toR L₀) 1 1 < 2 * h₀} ∈ 𝓝 z :=
    (((isOpen_V0 r₁ r₂).preimage hcont).inter ((isOpen_lt continuous_const hc11).inter
      (isOpen_lt hc11 continuous_const))).mem_nhds
      ⟨hV, show h₀ / 2 < h₀ by linarith, show h₀ < 2 * h₀ by linarith⟩
  -- a large index
  set es := Real.exp s
  have hes : 0 < es := Real.exp_pos s
  obtain ⟨I₀, hI₀⟩ := pow_unbounded_of_one_lt (max (2 * h₀ * es) (2 / (h₀ * es)))
    (show (1 : ℝ) < Real.exp 1 by simp)
  set I := max I₀ n
  obtain ⟨x, ⟨hx1, hx2, hx3⟩, i, hi, L, hL, rfl⟩ := mem_closure_iff_nhds.1 (hs I) _ hO
  set M := L * L₀
  set t := Real.log (Xs i) + s
  set β : ℝ := n * αs i
  have hM : (a t * U (-β) * toR L) * toR L₀ = a t * U (-β) * toR M := by
    rw [toR_mul, Matrix.mul_assoc]
  simp only [hM] at hx1 hx2 hx3
  have hβ : Irrational β :=
    irrational_of_bad (div_pos hc (by exact_mod_cast hn)) (bad_mul (hb i) hn)
  obtain ⟨m, hocc, hmd⟩ := occurs_of_mem_V0 hβ h1 hcyl (mul_mem_Γ hL hL₀) hx1
  have hmd' : (convDen β m : ℝ) = M 1 1 := by exact_mod_cast hmd
  rw [(real_entries t β M 1).2] at hx2 hx3
  -- the second height lies in the window
  have het : Real.exp t = Xs i * es := by
    simp only [t, es]; rw [Real.exp_add, Real.exp_log (hXpos i)]
  have hent : Real.exp (-t) = (Xs i * es)⁻¹ := by rw [Real.exp_neg, het]
  have hXe : 0 < Xs i * es := mul_pos (hXpos i) hes
  rw [hent] at hx2 hx3
  have hlo' : h₀ / 2 * (Xs i * es) < M 1 1 := by
    rw [inv_mul_eq_div, lt_div_iff₀ hXe] at hx2; linarith
  have hhi' : (M 1 1 : ℝ) < 2 * h₀ * (Xs i * es) := by
    rw [inv_mul_eq_div, div_lt_iff₀ hXe] at hx3; linarith
  have hiI : I₀ ≤ i := (le_max_left _ _).trans hi
  have hpow : max (2 * h₀ * es) (2 / (h₀ * es)) < Real.exp ((i + 1 : ℕ) : ℝ) := by
    calc max (2 * h₀ * es) (2 / (h₀ * es)) < Real.exp 1 ^ I₀ := hI₀
      _ = Real.exp (I₀ : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp ((i + 1 : ℕ) : ℝ) := Real.exp_le_exp.2 (by exact_mod_cast by omega)
  have hE := Real.exp_pos ((i + 1 : ℕ) : ℝ)
  refine hF i n hn (by omega) m ?_ ?_ hocc
  · rw [hmd', Real.exp_neg]
    have h2 : 2 / (h₀ * es) < Real.exp ((i + 1 : ℕ) : ℝ) := (le_max_right _ _).trans_lt hpow
    rw [div_lt_iff₀ (mul_pos hh₀ hes)] at h2
    have h3 : (Real.exp ((i + 1 : ℕ) : ℝ))⁻¹ * Xs i ≤ h₀ / 2 * (Xs i * es) := by
      rw [inv_mul_eq_div, div_le_iff₀ hE]
      nlinarith [hXpos i]
    linarith
  · rw [hmd']
    have h2 : 2 * h₀ * es < Real.exp ((i + 1 : ℕ) : ℝ) := (le_max_left _ _).trans_lt hpow
    nlinarith [hXpos i]

end ContinuedFractionPatternsMultiples
