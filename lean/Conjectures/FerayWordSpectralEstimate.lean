import Conjectures.FerayWordMixingLimit
import Mathlib.Analysis.MeanInequalitiesPow

/-! Quantitative use of the character and zeta estimates in §2 of the Féray proof. -/

namespace FerayConjugatePowerWord.Mixture

open Filter FerayConjugatePowerWord.Cycles
open scoped Topology

private theorem sum_rpow_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, (f i) ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add_right ih _).trans
      (Real.add_rpow_le_rpow_add (hf a) (Finset.sum_nonneg fun i _ => hf i) hp)

private theorem spectral_sum_bound {ι : Type*} [Fintype ι] (d a b : ι → ℝ)
    (hd : ∀ i, 0 < d i) (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ i, 0 ≤ b i)
    {q : ℝ} (hq : q ≤ 1 / 4) (ha : ∀ i, a i ≤ d i ^ q) (hb : ∀ i, b i ≤ d i ^ q) :
    ∑ i, ((a i * b i) ^ 2 / (d i) ^ 2) ≤ (∑ i, (d i)⁻¹) ^ (2 - 4 * q : ℝ) := by
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    (sum_rpow_bound Finset.univ (fun i => (d i)⁻¹) (fun i => inv_nonneg.mpr (hd i).le) (by linarith))
  have h := mul_le_mul (ha i) (hb i) (hb₀ i) (Real.rpow_nonneg (hd i).le q)
  calc
    (a i * b i) ^ 2 / (d i) ^ 2
        ≤ (d i ^ q * d i ^ q) ^ 2 / (d i) ^ 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (ha₀ i) (hb₀ i)) h 2) (sq_nonneg _)
    _ = ((d i)⁻¹) ^ (2 - 4 * q : ℝ) := by
      rw [← Real.rpow_add (hd i), ← Real.rpow_two (d i ^ (q + q)),
        ← Real.rpow_mul (hd i).le, ← Real.rpow_two (d i),
        ← Real.rpow_sub (hd i), ← Real.rpow_neg_eq_inv_rpow]
      congr 1
      ring

theorem eventually_loglog_ratio_le (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, (Real.log (Real.log n) + a) / Real.log n ≤ b := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₁ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  have h₂ := (tendsto_const_nhds (x := a)).mul (tendsto_inv_atTop_zero.comp hlog)
  have h := (h₁.add h₂).eventually_le_const (show 0 + a * 0 < b by simpa)
  simpa only [Function.comp_apply, id_eq, zero_add, mul_zero, add_div, div_eq_mul_inv, add_mul] using h

private theorem scale_bound {x a B : ℝ} (hx : 1 < x) (hB : 1 ≤ B)
    (q : ℝ) (hq : q = (Real.log (Real.log x) + a) / Real.log x)
    (hn : 0 ≤ q) :
    (B / x) ^ (2 - 4 * q : ℝ) ≤ (B * Real.exp (2 * a) * (Real.log x ^ 2 / x)) ^ 2 := by
  have hx' := (zero_lt_one.trans hx)
  have hl := Real.log_pos hx
  have hp : x ^ q = Real.log x * Real.exp a := by
    rw [Real.rpow_def_of_pos hx', hq, show Real.log x * ((Real.log (Real.log x) + a) / Real.log x) = Real.log (Real.log x) + a by field_simp, Real.exp_add, Real.exp_log hl]
  have hfour : x ^ (4 * q : ℝ) = (Real.log x * Real.exp a) ^ 4 := by
    rw [mul_comm, Real.rpow_mul hx'.le, hp]
    norm_cast
  have hb' : B ^ (2 - 4 * q : ℝ) ≤ B ^ (2 : ℕ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hB (by linarith)
  rw [Real.div_rpow (by linarith) hx'.le, Real.rpow_sub hx', Real.rpow_two, hfour, div_div_eq_mul_div]
  calc
    _ ≤ B ^ 2 * (Real.log x * Real.exp a) ^ 4 / x ^ 2 := by
      gcongr
    _ = _ := by rw [show 2 * a = a + a by ring, Real.exp_add]; ring

/-- The three inequalities used in §2 suffice for the two classes in Féray's word.
The finite index at each size represents the ordinary irreducible characters other than
trivial and sign. Its instantiation, the parity-coset Fourier bound, the uniform
character estimate and the fixed-exponent zeta bound are inputs. -/
theorem typicalClassMixing_of_character_estimates
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (dim : ∀ n, ι n → ℕ) (char : ∀ n, ι n → Equiv.Perm (Fin n) → ℂ)
    (hd : ∀ n i, 0 < dim n i) (A B : ℝ)
    (hFourier : ∀ᶠ n : ℕ in atTop, ∀ c : Equiv.Perm (Fin n),
      4 * atomTV (classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c)) (parityAtom c) ^ 2 ≤
        ∑ i, (‖char n i (c ^ 2)‖ * ‖char n i c‖) ^ 2 / (dim n i : ℝ) ^ 2)
    (hchar : ∀ᶠ n : ℕ in atTop, ∀ (i : ι n) (g : Equiv.Perm (Fin n)),
      ‖char n i g‖ ≤ (dim n i : ℝ) ^ ((Real.log (cycleCount g) + A) / Real.log n))
    (hzeta : ∀ᶠ n : ℕ in atTop, (∑ i : ι n, (dim n i : ℝ)⁻¹) ≤ B / n) :
    TypicalClassMixing := by
  let K : ℝ := 8 / Real.log 2
  have hK : 0 < K := by dsimp [K]; positivity
  let a := Real.log K + A
  let b := max 1 B
  have hb : 1 ≤ b := le_max_left _ _
  refine ⟨b * Real.exp (2 * a), mul_nonneg (by linarith) (Real.exp_pos _).le, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hloglog := Real.tendsto_log_atTop.comp hlog
  filter_upwards [hFourier, hchar, hzeta, eventually_loglog_ratio_le a (b := 1/4) (by norm_num),
    hloglog.eventually_ge_atTop (-a), eventually_ge_atTop 2] with n fourier chars zeta hquarter hlarge hn
  intro c hs hc
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := Real.log_pos hn'
  let q := (Real.log (Real.log n) + a) / Real.log n
  have hq₀ : 0 ≤ q := div_nonneg (by change -a ≤ Real.log (Real.log n) at hlarge; linarith) hl.le
  have hds (i : ι n) : (1 : ℝ) ≤ dim n i := by exact_mod_cast hd n i
  have hp (g : Equiv.Perm (Fin n)) (hg : (cycleCount g : ℝ) ≤ K * Real.log n) (i : ι n) :
      ‖char n i g‖ ≤ (dim n i : ℝ) ^ q := by
    have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid g)) := ⟨Quotient.mk _ ⟨0, by omega⟩⟩
    have hcnt : 0 < cycleCount g := Nat.card_pos
    have hlg := Real.log_le_log (by exact_mod_cast hcnt : (0 : ℝ) < cycleCount g) hg
    rw [Real.log_mul hK.ne' hl.ne'] at hlg
    apply (chars i g).trans
    apply Real.rpow_le_rpow_of_exponent_le (hds i)
    apply div_le_div_of_nonneg_right _ hl.le
    dsimp [a]
    linarith
  have hbase : 8 * Real.logb 2 n = K * Real.log n := by
    rw [Real.logb]; dsimp [K]; ring
  have hg := hp (c ^ 2) (hs.trans_eq hbase)
  have hlogb : 0 ≤ Real.logb 2 n := by rw [Real.logb]; positivity
  have hh := hp c ((hc.trans (by linarith : 4 * Real.logb 2 n ≤ 8 * Real.logb 2 n)).trans_eq hbase)
  have hr := spectral_sum_bound (fun i => (dim n i : ℝ)) (fun i => ‖char n i (c ^ 2)‖) (fun i => ‖char n i c‖)
    (fun i => zero_lt_one.trans_le (hds i)) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hquarter hg hh
  have hzb : (∑ i : ι n, (dim n i : ℝ)⁻¹) ≤ b / n :=
    zeta.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  have hpower := Real.rpow_le_rpow (by positivity) hzb (show 0 ≤ 2 - 4 * q by change q ≤ 1/4 at hquarter; linarith)
  have hfinal := (((fourier c).trans hr).trans hpower).trans (scale_bound hn' hb q rfl hq₀)
  let δ := atomTV (classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c)) (parityAtom c)
  have hδ : 0 ≤ δ := by dsimp [δ, atomTV]; positivity
  have hC : 0 ≤ b * Real.exp (2 * a) * (Real.log n ^ 2 / n) := by
    have : 0 ≤ b := by linarith
    positivity
  apply (sq_le_sq₀ hδ hC).mp
  exact (show δ ^ 2 ≤ 4 * δ ^ 2 by nlinarith [sq_nonneg δ]).trans hfinal

end FerayConjugatePowerWord.Mixture
