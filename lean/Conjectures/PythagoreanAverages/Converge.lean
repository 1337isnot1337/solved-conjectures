import Conjectures.PythagoreanAverages.SameClass
import Conjectures.PythagoreanAverages.Vanishing

/-!
# Pythagorean averages: convergence for phases near Dirichlet characters

The normalized averages converge in norm when almost every phase in the spectral measure of the
first function is near a Dirichlet character, and almost every phase in the spectral measure of
the second is either not pretentious or near a Dirichlet character.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A phase that is near some Dirichlet character. -/
def IsNear (ψ : Phase) : Prop :=
  ∃ (k : ℕ) (_ : NeZero k) (χ : DirichletCharacter ℂ k), NearChar ψ χ

/-- The coefficients of an average on a residue class of valuations, extended by zero. -/
def resCoef (q : Fin 3 → Quad) (c : ℕ) (γ : Phase) {M L : ℕ} (t : Nat.primesLE M → ZMod L) (N : ℕ)
    (x : ℕ × ℕ) : ℂ :=
  if x ∈ tri c N then ((N : ℂ) ^ 2)⁻¹ *
    ((if valRes q M L x = t then (1 : ℂ) else 0) * γ (ratA q x)) else 0

theorem sum_resCoef {E : Type*} [AddCommGroup E] [Module ℂ E] (q : Fin 3 → Quad) (c : ℕ) (γ : Phase)
    {M L : ℕ} (t : Nat.primesLE M → ZMod L) {N : ℕ} {T : Finset (ℕ × ℕ)} (hT : tri c N ⊆ T)
    (v : ℕ × ℕ → E) : ∑ x ∈ T, resCoef q c γ t N x • v x = ∑ x ∈ tri c N, (((N : ℂ) ^ 2)⁻¹ *
      ((if valRes q M L x = t then (1 : ℂ) else 0) * γ (ratA q x))) • v x := by
  rw [← sum_subset hT fun x _ hx => by rw [resCoef, ite_eq_right hx, zero_smul]]
  exact sum_congr rfl fun x hx => by rw [resCoef, ite_eq_left hx]

theorem sum_norm_resCoef (q : Fin 3 → Quad) (c : ℕ) (γ : Phase)
    {M L : ℕ} (t : Nat.primesLE M → ZMod L) {N : ℕ} {T : Finset (ℕ × ℕ)} (hT : tri c N ⊆ T) :
    ∑ x ∈ T, ‖resCoef q c γ t N x‖ ≤ 1 := by
  rw [← sum_subset hT fun x _ hx => by rw [resCoef, ite_eq_right hx, norm_zero]]
  rw [sum_congr rfl fun x hx => by rw [resCoef, ite_eq_left hx]]
  exact sum_coef_le q c γ t N

/-- Convergence of the twisted averages of one function on a residue class of valuations. -/
theorem cauchy_residue_average (hFKM : FKMTheorem) {U : Rep H} (G : H) {q : Fin 3 → Quad}
    (hq : Function.Injective q) {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) (h1 : q 1 ≠ .add) {γ : Phase}
    {k : ℕ} [NeZero k] {χ : DirichletCharacter ℂ k} (hγ : NearChar γ χ)
    (hG : ∀ᵐ ψ ∂specMeasure U G, ψ ∉ pretSet ∨ IsNear ψ) {M L : ℕ} [NeZero L]
    (t : Nat.primesLE M → ZMod L) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀, ∀ N ≥ N₀, ∀ N' ≥ N₀, ‖∑ x ∈ tri c N ∪ tri c N',
      (resCoef q c γ t N x - resCoef q c γ t N' x) • U.op (ratB q x) G‖ ≤ ε := by
  have hν := isSpec_specMeasure U G
  set ν := specMeasure U G
  let w : ℕ → Phase → ℂ := fun N ψ => ∑ x ∈ tri c N, (((N : ℂ) ^ 2)⁻¹ *
      ((if valRes q M L x = t then (1 : ℂ) else 0) * γ (ratA q x))) * (ψ (ratB q x) : ℂ)
  have hwm : ∀ N, Measurable (w N) := fun N =>
    Finset.measurable_sum _ fun x _ => (measurable_eval _).const_mul _
  have hw1 : ∀ N ψ, ‖w N ψ‖ ≤ 1 := by
    intro N ψ
    refine (norm_sum_le_of_le _ fun x _ => ?_).trans (sum_coef_le q c γ t N)
    rw [norm_mul, norm_phase, mul_one]
  have hlim : ∀ᵐ ψ ∂ν, ∃ l : ℂ, Tendsto (fun N => w N ψ) atTop (𝓝 l) := by
    filter_upwards [hG] with ψ hψ
    obtain ⟨l, hl⟩ := scalar_converge_residue hFKM hq hc h1 hγ hψ t
    refine ⟨l, hl.congr fun N => ?_⟩
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  obtain ⟨g, hgm, hg⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun N => (hwm N).aemeasurable) hlim
  have hg1 : ∀ᵐ ψ ∂ν, ‖g ψ‖ ≤ 1 := by
    filter_upwards [hg] with ψ hψ
    exact le_of_tendsto hψ.norm (.of_forall fun N => hw1 N ψ)
  have h4 : ∀ N, ∀ᵐ ψ ∂ν, ‖‖w N ψ - g ψ‖ ^ 2‖ ≤ 4 := fun N => by
    filter_upwards [hg1] with ψ hψ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h5 := (norm_sub_le (w N ψ) (g ψ)).trans (add_le_add (hw1 N ψ) hψ)
    nlinarith [norm_nonneg (w N ψ - g ψ)]
  have hmeas : ∀ N, AEStronglyMeasurable (fun ψ => ‖w N ψ - g ψ‖ ^ 2) ν := fun N =>
    (((hwm N).sub hgm).norm.pow_const 2).aestronglyMeasurable
  have h2 := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun N ψ => ‖w N ψ - g ψ‖ ^ 2) (f := fun _ => 0) (fun _ => 4) hmeas
    (integrable_const 4) h4 (by
      filter_upwards [hg] with ψ hψ
      have h5 := ((tendsto_iff_norm_sub_tendsto_zero.mp hψ).pow 2)
      rwa [zero_pow two_ne_zero] at h5)
  rw [integral_zero] at h2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (h2.eventually_le_const (show 0 < ε ^ 2 / 4 by positivity))
  refine ⟨N₀, fun N hN N' hN' => le_of_sq_le_sq ?_ hε.le⟩
  rw [hν.norm_sum_sq]
  have e : ∀ ψ : Phase, ∑ x ∈ tri c N ∪ tri c N',
      (resCoef q c γ t N x - resCoef q c γ t N' x) * (ψ (ratB q x) : ℂ) = w N ψ - w N' ψ := by
    intro ψ
    have h5 := sum_resCoef q c γ t (N := N) (subset_union_left (s₂ := tri c N'))
      fun x => (ψ (ratB q x) : ℂ)
    have h6 := sum_resCoef q c γ t (N := N') (subset_union_right (s₁ := tri c N))
      fun x => (ψ (ratB q x) : ℂ)
    simp only [smul_eq_mul] at h5 h6
    simp only [sub_mul, sum_sub_distrib, h5, h6]; rfl
  simp only [e]
  have hi : ∀ N, Integrable (fun ψ => ‖w N ψ - g ψ‖ ^ 2) ν := fun N =>
    Integrable.of_bound (hmeas N) 4 (h4 N)
  have h7 : ∫ ψ, ‖w N ψ - w N' ψ‖ ^ 2 ∂ν ≤
      ∫ ψ, (2 * ‖w N ψ - g ψ‖ ^ 2 + 2 * ‖w N' ψ - g ψ‖ ^ 2) ∂ν := by
    refine integral_mono_of_nonneg (.of_forall fun ψ => sq_nonneg _)
      (((hi N).const_mul 2).add ((hi N').const_mul 2)) (.of_forall fun ψ => ?_)
    have h8 := norm_sub_sq_le (w N ψ) (g ψ) (w N' ψ)
    rw [norm_sub_rev (g ψ)] at h8
    exact h8
  rw [integral_add ((hi N).const_mul 2) ((hi N').const_mul 2), integral_const_mul,
    integral_const_mul] at h7
  linarith [hN₀ N hN, hN₀ N' hN']

/-- Convergence of the averages of products on a residue class of valuations. -/
theorem converge_residue (hFKM : FKMTheorem) {U : Rep H} {G : H} (Mu : Multiplier U G) (f : H)
    (r : PosRat) {q : Fin 3 → Quad} (hq : Function.Injective q) {c : ℕ}
    (hc : ∀ j, (q j).slope ≤ c) (h1 : q 1 ≠ .add) {γ : Phase} {k : ℕ} [NeZero k]
    {χ : DirichletCharacter ℂ k} (hγ : NearChar γ χ)
    (hG : ∀ᵐ ψ ∂specMeasure U G, ψ ∉ pretSet ∨ IsNear ψ) {M L : ℕ} [NeZero L]
    (t : Nat.primesLE M → ZMod L) :
    ∃ v : H, Tendsto (fun N : ℕ => ∑ x ∈ tri c N, (((N : ℂ) ^ 2)⁻¹ *
      ((if valRes q M L x = t then (1 : ℂ) else 0) * γ (ratA q x))) •
        Mu.op (ratB q x) (U.op r f)) atTop (𝓝 v) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  obtain ⟨D, hD, happ⟩ := Mu.approx f (ε / 4) (by positivity)
  obtain ⟨N₀, hN₀⟩ := cauchy_residue_average hFKM G hq hc h1 hγ hG t
    (show 0 < ε / (4 * (D + 1)) by positivity)
  refine ⟨N₀, fun N hN N' hN' => ?_⟩
  rw [dist_eq_norm, ← sum_resCoef q c γ t (N := N) (subset_union_left (s₂ := tri c N')),
    ← sum_resCoef q c γ t (N := N') (subset_union_right (s₁ := tri c N)), ← sum_sub_distrib]
  simp only [← sub_smul]
  have h2 : ∑ x ∈ tri c N ∪ tri c N', ‖resCoef q c γ t N x - resCoef q c γ t N' x‖ ≤ 2 := by
    refine (sum_le_sum fun x _ => norm_sub_le _ _).trans ?_
    rw [sum_add_distrib]
    linarith [sum_norm_resCoef q c γ t (N := N) (subset_union_left (s₂ := tri c N')),
      sum_norm_resCoef q c γ t (N := N') (subset_union_right (s₁ := tri c N))]
  refine (happ _ _ (ratB q) r h2).trans_lt ?_
  have h3 := mul_le_mul_of_nonneg_left (hN₀ N hN N' hN') hD
  have h4 : D * (ε / (4 * (D + 1))) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- The averages converge in norm. -/
def Converges {U : Rep H} {G : H} (Mu : Multiplier U G) (q : Fin 3 → Quad) (c : ℕ) (f : H) :
    Prop := ∃ v : H, Tendsto (fun N : ℕ => ((N : ℂ) ^ 2)⁻¹ • pairSum Mu q c f N) atTop (𝓝 v)

/-- **Convergence on a single class**: almost all phases of the first spectral measure are near
one Dirichlet character. -/
theorem converge_single (hFKM : FKMTheorem) {U : Rep H} {f G : H} (Mu : Multiplier U G)
    {k : ℕ} [NeZero k] {χ : DirichletCharacter ℂ k}
    (hf : ∀ᵐ ξ ∂specMeasure U f, NearChar ξ χ)
    (hG : ∀ᵐ ψ ∂specMeasure U G, ψ ∉ pretSet ∨ IsNear ψ) {q : Fin 3 → Quad}
    (hq : Function.Injective q) {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) (h1 : q 1 ≠ .add) :
    Converges Mu q c f := by
  have hν := isSpec_specMeasure U f
  rcases eq_or_ne f 0 with rfl | hf0
  · exact ⟨0, by simp [pairSum]⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, NearChar γ χ := by
    by_contra! hcon
    have h2 : specMeasure U f Set.univ = 0 := by
      refine measure_mono_null (fun ξ _ => hcon ξ) (ae_iff.mp hf)
    have h3 := hν.norm_sq
    rw [Measure.real, h2, ENNReal.toReal_zero] at h3
    exact hf0 (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3))
  have hsame : ∀ᵐ ξ ∂specMeasure U f, Same ξ γ := hf.mono fun ξ hξ => hξ.same hγ
  have hb := Mu.bound_nonneg
  refine exists_lim_of_approx fun ε' hε' => ?_
  set A := 2 * (Mu.bound * ‖f‖) + 2 * Mu.bound + 1 with hA
  have hA0 : 0 < A := by positivity
  set ε := ε' / A with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨M, hM⟩ := exists_twist_close hν hsame hc (show 0 < ε ^ 2 by positivity)
  obtain ⟨k₀, hk₀⟩ := exists_valuation_bound q hc M hε
  set l := k₀ + 1 with hl
  have : NeZero (4 * l) := ⟨by omega⟩
  let Ty := Nat.primesLE M → ZMod (4 * l)
  choose v hv using fun t : Ty => converge_residue hFKM Mu f (repPart M (4 * l) t) hq hc h1 hγ hG t
  refine ⟨_, _, tendsto_finsetSum (univ : Finset Ty) fun t _ =>
    (hv t).const_smul (conj (γ (repPart M (4 * l) t) : ℂ)), ?_⟩
  filter_upwards [hk₀, eventually_ge_atTop (M + 1)] with N hval hMN
  have hN0 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : N ≠ 0))
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  have hMN' : M ≤ 2 * N ^ 2 := by nlinarith
  set term : ℕ × ℕ → H := fun x => Mu.op (ratB q x) (U.op (ratA q x) f)
  set r : ℕ × ℕ → PosRat := fun x => repPart M (4 * l) (valRes q M (4 * l) x)
  set app : ℕ × ℕ → H := fun x => ((γ (ratA q x) : ℂ) * conj (γ (r x) : ℂ)) •
    Mu.op (ratB q x) (U.op (r x) f) with happdef
  have h2 : ∀ x ∈ tri c N, ‖term x - app x‖ ≤
      2 * (Mu.bound * ‖f‖) * (if SmallBad q M l x then 1 else 0) +
        Mu.bound * (ε + ‖twistOp U γ f (bigPart q M N x) - f‖ ^ 2 / ε) := by
    intro x hx
    split_ifs with hs
    · have h3 : ‖term x‖ ≤ Mu.bound * ‖f‖ :=
        (Mu.norm_apply_le _ _).trans_eq (by rw [norm_op])
      have h4 : ‖app x‖ ≤ Mu.bound * ‖f‖ := by
        rw [happdef]
        simp only [norm_smul, norm_mul, norm_phase, RCLike.norm_conj, one_mul]
        exact (Mu.norm_apply_le _ _).trans_eq (by rw [norm_op])
      have h5 := norm_sub_le (term x) (app x)
      have h6 : 0 ≤ Mu.bound * (ε + ‖twistOp U γ f (bigPart q M N x) - f‖ ^ 2 / ε) := by
        positivity
      linarith
    · have hA' := ratA_split hc (k := l) (by omega) hMN' hx hs
      change ratA q x = r x * bigPart q M N x at hA'
      set g := bigPart q M N x
      have e1 : U.op (ratA q x) f = (γ g : ℂ) • U.op (r x) (twistOp U γ f g) := by
        rw [hA', op_mul, twistOp, map_smul, smul_smul, phase_mul_conj, one_smul]
      have e2 : app x = Mu.op (ratB q x) ((γ g : ℂ) • U.op (r x) f) := by
        rw [happdef]
        simp only [map_smul]
        congr 1
        rw [hA', map_mul, Circle.coe_mul]
        linear_combination (γ g : ℂ) * phase_mul_conj γ (r x)
      have e3 : ‖term x - app x‖ ≤ Mu.bound * ‖twistOp U γ f g - f‖ := by
        rw [e2]
        change ‖Mu.op (ratB q x) (U.op (ratA q x) f) - _‖ ≤ _
        rw [e1, ← map_sub, ← smul_sub, ← map_sub]
        refine (Mu.norm_apply_le _ _).trans_eq ?_
        rw [norm_smul, norm_phase, one_mul, norm_op]
      rw [mul_zero, zero_add]
      refine e3.trans (mul_le_mul_of_nonneg_left ?_ hb)
      set y := ‖twistOp U γ f g - f‖
      rw [← sub_nonneg]
      have : ε + y ^ 2 / ε - y = ((y - ε / 2) ^ 2 + 3 / 4 * ε ^ 2) / ε := by field_simp; ring
      rw [this]; positivity
  have h3 : ‖∑ x ∈ tri c N, (term x - app x)‖ ≤
      (2 * (Mu.bound * ‖f‖) + 2 * Mu.bound) * ε * (N : ℝ) ^ 2 := by
    refine (norm_sum_le_of_le _ h2).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul,
      ← sum_div, sum_boole]
    have e1 : (((tri c N).filter (SmallBad q M l)).card : ℝ) ≤ ε * (N : ℝ) ^ 2 := by
      refine (cnt_mono subset_rfl (Q := SmallBad q M k₀) fun x _ h => ?_).trans hval
      obtain ⟨y, hy, hy2⟩ := h
      exact ⟨y, hy, by omega⟩
    have e2 := card_tri_le c N
    have e3 : (∑ x ∈ tri c N, ‖twistOp U γ f (bigPart q M N x) - f‖ ^ 2) / ε ≤
        ε * (N : ℝ) ^ 2 := by
      rw [div_le_iff₀ hε]; refine (hM N).trans (le_of_eq ?_); ring
    have e4 : 2 * (Mu.bound * ‖f‖) * (((tri c N).filter (SmallBad q M l)).card : ℝ) ≤
        2 * (Mu.bound * ‖f‖) * (ε * (N : ℝ) ^ 2) := by gcongr
    have e5 : Mu.bound * (((tri c N).card : ℝ) * ε + (∑ x ∈ tri c N,
        ‖twistOp U γ f (bigPart q M N x) - f‖ ^ 2) / ε) ≤
        Mu.bound * ((N : ℝ) ^ 2 * ε + ε * (N : ℝ) ^ 2) := by gcongr
    linarith
  have h4 : ∑ t : Ty, conj (γ (repPart M (4 * l) t) : ℂ) • ∑ x ∈ tri c N, (((N : ℂ) ^ 2)⁻¹ *
      ((if valRes q M (4 * l) x = t then (1 : ℂ) else 0) * γ (ratA q x))) •
        Mu.op (ratB q x) (U.op (repPart M (4 * l) t) f) =
      ((N : ℂ) ^ 2)⁻¹ • ∑ x ∈ tri c N, app x := by
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single (valRes q M (4 * l) x) (fun t _ ht => by
      rw [ite_eq_right ht.symm]; simp) (fun h => absurd (mem_univ _) h), ite_eq_left rfl]
    rw [happdef]
    simp only [smul_smul]
    congr 1
    ring
  rw [h4, ← smul_sub, pairSum, ← sum_sub_distrib, norm_smul, norm_inv, norm_pow,
    Complex.norm_natCast, inv_mul_le_iff₀ hNpos]
  refine h3.trans ?_
  have h5 : A * ε = ε' := by rw [hεdef]; field_simp
  have h6 : (2 * (Mu.bound * ‖f‖) + 2 * Mu.bound) * ε ≤ ε' := by rw [← h5, hA]; nlinarith
  rw [mul_comm ((N : ℝ) ^ 2)]
  exact mul_le_mul_of_nonneg_right h6 hNpos.le

end PythagoreanAverages

end
