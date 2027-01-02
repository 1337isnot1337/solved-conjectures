import Conjectures.ChromaticTuranSecondLayer.Compare
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The largest eigenvalue as an analytic function

When the multiplicities of the ordinary cells are `p` up to fixed corrections, the largest
eigenvalue divided by `p` is an analytic function of `1 / p` near zero. Hence two such families have
eventually equal eigenvalues, or one of them is eventually larger.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset Filter
open scoped Classical Topology ContDiff

section System

variable {C ι : Type*} [Fintype C] [Fintype ι] (H : SimpleGraph C) (o : ι → C) (l : C → ℝ)

/-- The scaled eigenvalue equations in the variables `1 / p`, the scaled eigenvalue and the scaled
resolvent. -/
noncomputable def scaled (q : ℝ × (ℝ × (C → ℝ))) : ℝ × (C → ℝ) :=
  (∑ i, q.2.2 (o i) + q.1 * ∑ c, l c * q.2.2 c,
    fun c => q.2.1 * q.2.2 c + ∑ i, nb H c (o i) * q.2.2 (o i)
      + q.1 * ∑ c', nb H c c' * (l c' * q.2.2 c'))

lemma contDiff_scaled : ContDiff ℝ ω (scaled H o l) := by
  unfold scaled
  refine ContDiff.prodMk ?_ (contDiff_pi.2 fun c => ?_) <;> fun_prop

/-- The limit of the scaled resolvent. -/
noncomputable def limRes (c : C) : ℝ :=
  lead H o (1 / (Fintype.card ι : ℝ)) c / ((Fintype.card ι : ℝ) - 1)

/-- The base point of the branch. -/
noncomputable def basePt : ℝ × (ℝ × (C → ℝ)) := (0, ((Fintype.card ι : ℝ) - 1, limRes H o))

variable {H o l}

lemma limRes_o (ho : ∀ i j, nb H (o i) (o j) = if i = j then 1 else 0) (hι : 2 ≤ Fintype.card ι)
    (i : ι) : limRes H o (o i) = 1 / Fintype.card ι := by
  have h1 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  have h2 : ((Fintype.card ι : ℝ) - 1) ≠ 0 := by linarith
  have h3 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  simp only [limRes, lead, ho, sum_ite_eq, mem_univ, ite_true, mul_one]
  field_simp

lemma scaled_basePt (ho : ∀ i j, nb H (o i) (o j) = if i = j then 1 else 0)
    (hι : 2 ≤ Fintype.card ι) : scaled H o l (basePt H o) = (1, fun _ => 1) := by
  have h1 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  have h2 : ((Fintype.card ι : ℝ) - 1) ≠ 0 := by linarith
  have h3 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  refine Prod.ext ?_ (funext fun c => ?_)
  · simp only [scaled, basePt, limRes_o ho hι, zero_mul, add_zero, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  · simp only [scaled, basePt, limRes_o ho hι, zero_mul, add_zero]
    rw [limRes, mul_div_cancel₀ _ h2, lead, mul_sum]
    simp only [mul_comm]
    simp

/-- The partial derivative at the base point. -/
lemma scaled_deriv (d : ℝ × (C → ℝ)) :
    (fderiv ℝ (scaled H o l) (basePt H o) ∘L .inr ℝ ℝ (ℝ × (C → ℝ))) d
      = (∑ i, d.2 (o i), fun c => d.1 * limRes H o c + ((Fintype.card ι : ℝ) - 1) * d.2 c
          + ∑ i, nb H c (o i) * d.2 (o i)) := by
  have hF : HasFDerivAt (scaled H o l) (fderiv ℝ (scaled H o l) (basePt H o)) (basePt H o) :=
    ((contDiff_scaled H o l).differentiable (by simp) _).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => basePt H o + s • ((0, d) : ℝ × (ℝ × (C → ℝ)))) (0, d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, d) : ℝ × (ℝ × (C → ℝ)))).const_add (basePt H o)
  have h1 := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun s : ℝ => basePt H o + s • (0, d))
    (l := scaled H o l) (by simpa using hF) hline
  refine h1.unique ?_
  have hlin : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => a + s * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have e : (scaled H o l ∘ fun s : ℝ => basePt H o + s • ((0, d) : ℝ × (ℝ × (C → ℝ))))
      = fun s => (∑ i, (limRes H o (o i) + s * d.2 (o i)), fun c =>
        (((Fintype.card ι : ℝ) - 1) + s * d.1) * (limRes H o c + s * d.2 c)
          + ∑ i, nb H c (o i) * (limRes H o (o i) + s * d.2 (o i))) := by
    funext s
    simp [scaled, basePt]
  rw [e]
  refine HasDerivAt.prodMk ?_ (hasDerivAt_pi.2 fun c => ?_)
  · exact HasDerivAt.fun_sum fun i _ => hlin _ _
  · refine HasDerivAt.add ?_ (HasDerivAt.fun_sum fun i _ => (hlin _ _).const_mul _)
    have h2 := (hlin ((Fintype.card ι : ℝ) - 1) d.1).mul (hlin (limRes H o c) (d.2 c))
    rw [zero_mul, add_zero, zero_mul, add_zero] at h2
    exact h2

lemma scaled_invertible (ho : ∀ i j, nb H (o i) (o j) = if i = j then 1 else 0)
    (hι : 2 ≤ Fintype.card ι) :
    (fderiv ℝ (scaled H o l) (basePt H o) ∘L .inr ℝ ℝ (ℝ × (C → ℝ))).IsInvertible := by
  have h1 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  obtain ⟨A, hA⟩ : ∃ A, A = fderiv ℝ (scaled H o l) (basePt H o) ∘L .inr ℝ ℝ (ℝ × (C → ℝ)) := ⟨_, rfl⟩
  have hd := fun d => hA ▸ scaled_deriv (o := o) (l := l) d
  rw [← hA]
  have hinj : Function.Injective (A : (ℝ × (C → ℝ)) →ₗ[ℝ] (ℝ × (C → ℝ))) := by
    rw [injective_iff_map_eq_zero]
    intro d h0
    have h2 : A d = 0 := h0
    rw [hd] at h2
    have h3 : ∑ i, d.2 (o i) = 0 := congrArg Prod.fst h2
    have h4 : ∀ c, d.1 * limRes H o c + ((Fintype.card ι : ℝ) - 1) * d.2 c
        + ∑ i, nb H c (o i) * d.2 (o i) = 0 := fun c => congrFun (congrArg Prod.snd h2) c
    have h5 : ∀ i, d.1 * (1 / Fintype.card ι) + (Fintype.card ι : ℝ) * d.2 (o i) = 0 := fun i => by
      have := h4 (o i)
      rw [limRes_o ho hι] at this
      simp only [ho, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true] at this
      linarith
    have h6 : d.1 = 0 := by
      have h7 := sum_congr (rfl : (univ : Finset ι) = univ) fun i _ => h5 i
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, h3, sum_const, card_univ, nsmul_eq_mul,
        sum_const_zero] at h7
      field_simp at h7
      simpa using h7
    have h7 : ∀ i, d.2 (o i) = 0 := fun i => by
      have h8 := h5 i
      rw [h6, zero_mul, zero_add] at h8
      exact (mul_eq_zero.1 h8).resolve_left (by linarith)
    have h8 : d.2 = 0 := funext fun c => by
      have h9 := h4 c
      rw [h6, zero_mul, zero_add, sum_eq_zero fun i _ => by rw [h7, mul_zero], add_zero] at h9
      exact (mul_eq_zero.1 h9).resolve_left (by linarith)
    exact Prod.ext h6 h8
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

/-- A resolvent solves the scaled equations. -/
lemma scaled_of_isRes {w : C → ℕ} {p : ℕ} (hp : 0 < p) (hl : corr o w p = l) {t : ℝ} {y : C → ℝ}
    (hy : IsRes H (fun c => w c) t 1 y) :
    scaled H o l ((p : ℝ)⁻¹, (t / p, fun c => p * y c)) = (1, fun _ => 1) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  refine Prod.ext ?_ (funext fun c => ?_)
  · have h1 := hy.total
    rw [corr_spec o w p, hl] at h1
    simp only [scaled]
    rw [← mul_sum, ← h1, mul_sum]
    congr 1
    exact (mul_sum _ _ _).trans (sum_congr rfl fun c _ => by field_simp)
  · have h1 := hy.eq c
    have h2 := corr_spec o w p fun c' => nb H c c' * y c'
    rw [hl] at h2
    have h3 : ∑ c', nb H c c' * ((w c' : ℝ) * y c') = ∑ c', (w c' : ℝ) * (nb H c c' * y c') :=
      sum_congr rfl fun _ _ => by ring
    rw [h3, h2] at h1
    simp only [scaled]
    rw [← h1, add_assoc]
    congr 1
    · field_simp
    · congr 1
      · rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      · rw [mul_sum]; exact sum_congr rfl fun c' _ => by field_simp

/-- Two ordinary cells give a lower bound for the eigenvalue. -/
lemma le_rho_of_two (ho : ∀ i j, nb H (o i) (o j) = if i = j then 1 else 0) (hι : 2 ≤ Fintype.card ι)
    {w : C → ℕ} (hw : ∀ c, 0 < w c) {m : ℝ} (hm : ∀ i, m ≤ w (o i)) : m ≤ rho (blow H w) := by
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  have hadj : H.Adj (o i) (o j) := by
    by_contra h
    have := ho i j
    rw [nb, ite_eq_right h, ite_eq_right hij] at this
    exact one_ne_zero this
  have hne : o i ≠ o j := hadj.ne
  have : Nonempty (Σ c, Fin (w c)) := ⟨⟨o i, ⟨0, hw _⟩⟩⟩
  let f : C → ℝ := fun c => if c = o i ∨ c = o j then 1 else 0
  have hs : ∀ g : C → ℝ, ∑ c, (w c : ℝ) * (f c * g c) = w (o i) * g (o i) + w (o j) * g (o j) := by
    intro g
    rw [Finset.sum_eq_add (o i) (o j) hne (fun c _ hc => by simp [f, hc.1, hc.2]) (by simp) (by simp)]
    simp [f]
  refine le_rho_of_quad _ (x := fun a => f a.1) ?_ ?_
  · intro h
    have := congrFun h ⟨o i, ⟨0, hw _⟩⟩
    simp [f] at this
  · have h1 : ∑ a : Σ c, Fin (w c), f a.1 ^ 2 = w (o i) + w (o j) := by
      rw [sum_blow fun c => f c ^ 2]
      have := hs f
      simp only [← sq] at this
      rw [this]; simp [f]
    have h2 : ∀ a : Σ c, Fin (w c), nsum (blow H w) (fun a => f a.1) a
        = ∑ c, (w c : ℝ) * (f c * if H.Adj a.1 c then 1 else 0) := by
      intro a
      rw [← sum_blow fun c => f c * if H.Adj a.1 c then 1 else 0]
      refine sum_congr rfl fun u _ => ?_
      simp only [blow_adj]; split_ifs <;> simp
    have h3 : quad (blow H w) (fun a => f a.1) = 2 * (w (o i) * w (o j)) := by
      unfold quad
      rw [sum_congr rfl fun a _ => by rw [h2, hs],
        sum_blow fun c => f c * (w (o i) * (if H.Adj c (o i) then 1 else 0)
          + w (o j) * if H.Adj c (o j) then 1 else 0), hs]
      simp [hadj, hadj.symm]; ring
    rw [h1, h3]
    have a1 := mul_le_mul_of_nonneg_right (hm i) (Nat.cast_nonneg (α := ℝ) (w (o j)))
    have a2 := mul_le_mul_of_nonneg_right (hm j) (Nat.cast_nonneg (α := ℝ) (w (o i)))
    linarith

end System

section Limit

variable {C ι : Type*} [Fintype C] [Fintype ι] {H : SimpleGraph C} {o : ι → C} {l : C → ℝ}
  {w : ℕ → C → ℕ} {M L p₀ : ℕ}

/-- **The largest eigenvalue is analytic in `1 / p` after scaling.** -/
theorem exists_branch (hS : ∀ p ≥ p₀, Sys M L H o (w p) p) (hl : ∀ p ≥ p₀, corr o (w p) p = l)
    (hι : 2 ≤ Fintype.card ι) :
    ∃ φ : ℝ → ℝ, AnalyticAt ℝ φ 0 ∧ ∀ᶠ p : ℕ in atTop, rho (blow H (w p)) = p * φ (p : ℝ)⁻¹ := by
  have ho := (hS p₀ le_rfl).ortho
  have hne := (hS p₀ le_rfl).ne
  have hr : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  have hr0 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hr1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ p, t p = rho (blow H (w p)) := ⟨_, fun _ => rfl⟩
  -- the eigenvalue tends to infinity
  have htop : Tendsto t atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-(L : ℝ))
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    filter_upwards [eventually_ge_atTop p₀] with p hp
    rw [ht]
    refine le_rho_of_two ho hι (hS p hp).pos fun i => ?_
    have h1 := (abs_le.1 ((hS p hp).corr_le (o i))).1
    have h2 : ∑ j, (if o j = o i then (1 : ℝ) else 0) = 1 := by
      have h3 : ∀ j, o j = o i ↔ j = i := fun j => by
        refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
        by_contra hji
        have := ho j i
        rw [h, nb_self, ite_eq_right hji] at this
        exact one_ne_zero this
      simp [h3]
    rw [corr, h2] at h1; linarith
  have hinv : Tendsto (fun p => (t p)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp htop
  have hgood : ∀ᶠ p in atTop, p₀ ≤ p ∧ 0 < p ∧ 0 < t p ∧ (t p)⁻¹ * opBound M L ≤ 1 / 2 := by
    have h1 : Tendsto (fun p => (t p)⁻¹ * opBound M L) atTop (𝓝 0) := by
      simpa using hinv.mul_const (opBound M L)
    filter_upwards [eventually_ge_atTop p₀, eventually_gt_atTop 0, htop.eventually_gt_atTop 0,
      h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with p a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  have hex : ∀ p, ∃ y : C → ℝ, p₀ ≤ p → 0 < t p → IsRes H (fun c => w p c) (t p) 1 y := by
    intro p
    by_cases h : p₀ ≤ p ∧ 0 < t p
    · obtain ⟨y, hy⟩ := exists_isRes_rho (H := H) (hS p h.1).pos (ht p ▸ h.2)
      exact ⟨y, fun _ _ => by rw [ht]; exact hy⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose y hy using hex
  have hg : Tendsto (fun p => gPar p (t p)) atTop (𝓝 (1 / Fintype.card ι)) := by
    have h1 : Tendsto (fun p => Fintype.card ι * gPar p (t p) - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hinv.mul_const (expConst M L 0))
      filter_upwards [hgood] with p hp
      exact (hS p hp.1).gPar_close hp.2.2.1 hp.2.2.2 (ht p).symm
    have h2 := (h1.add_const 1).div_const (Fintype.card ι : ℝ)
    simp only [sub_add_cancel, zero_add] at h2
    refine h2.congr fun p => ?_
    field_simp
  have hτ : Tendsto (fun p => t p / p) atTop (𝓝 ((Fintype.card ι : ℝ) - 1)) := by
    have h1 : Tendsto (fun p => (1 - gPar p (t p)) / gPar p (t p)) atTop
        (𝓝 ((1 - 1 / Fintype.card ι) / (1 / Fintype.card ι))) :=
      (hg.const_sub 1).div hg (by positivity)
    have h2 : (1 - 1 / (Fintype.card ι : ℝ)) / (1 / Fintype.card ι) = Fintype.card ι - 1 := by
      field_simp
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [hgood] with p hp
    have a1 : (0 : ℝ) < p := by exact_mod_cast hp.2.1
    have a2 := hp.2.2.1
    have a3 : t p + p ≠ 0 := by positivity
    unfold gPar; field_simp; ring
  have hη : ∀ c, Tendsto (fun p => t p * y p c) atTop (𝓝 (lead H o (1 / Fintype.card ι) c)) := by
    intro c
    have h1 : Tendsto (fun p => lead H o (gPar p (t p)) c) atTop (𝓝 (lead H o (1 / Fintype.card ι) c)) :=
      (hg.mul_const _).const_sub 1
    have h2 : Tendsto (fun p => t p * y p c - lead H o (gPar p (t p)) c) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun p => (t p)⁻¹ * (opBound M L * (2 * (1 + M)))) ?_
        (by simpa using hinv.mul_const (opBound M L * (2 * (1 + M))))
      filter_upwards [hgood] with p hp
      have S := hS p hp.1
      have hz0 : 0 ≤ (t p)⁻¹ := inv_nonneg.2 hp.2.2.1.le
      have h3 := ((isRes_iff (l := corr o (w p) p) S.ortho hp.2.2.1 (Nat.cast_nonneg p)
        (corr_spec o (w p) p) (g := gPar p (t p)) rfl).1 (hy p hp.1 hp.2.2.1)).1
      have h4 := sol_bound (H := H) (o := o) S.card_le S.card_le_idx S.corr_le (gPar_nonneg hp.2.2.1)
        (gPar_le hp.2.2.1) hz0 hp.2.2.2 (η := fun c => t p * y p c) h3
      have h5 := op_bound (H := H) (o := o) S.card_le S.card_le_idx S.corr_le
        (gPar_nonneg (p := p) hp.2.2.1) (gPar_le hp.2.2.1) h4 c
      rw [Real.norm_eq_abs, sub_eq_iff_eq_add'.2 (h3 c), abs_mul, abs_of_nonneg hz0]
      exact mul_le_mul_of_nonneg_left h5 hz0
    simpa using h2.add h1
  have hY : Tendsto (fun (p : ℕ) c => (p : ℝ) * y p c) atTop (𝓝 (limRes H o)) := by
    refine tendsto_pi_nhds.2 fun c => ?_
    refine ((hη c).div hτ hr1).congr' ?_
    filter_upwards [hgood] with p hp
    have a1 : (0 : ℝ) < p := by exact_mod_cast hp.2.1
    have a2 := hp.2.2.1
    change t p * y p c / (t p / p) = _
    field_simp
  have hpt : Tendsto (fun p : ℕ => ((p : ℝ)⁻¹, (t p / p, fun c => (p : ℝ) * y p c))) atTop
      (𝓝 (basePt H o)) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).prodMk_nhds
      (hτ.prodMk_nhds hY)
  have hcd : ContDiffAt ℝ ω (scaled H o l) (basePt H o) := (contDiff_scaled H o l).contDiffAt
  have hinvt := scaled_invertible (l := l) ho hι
  have h1 := hpt.eventually (hcd.eventually_apply_eq_iff_implicitFunction (by simp) hinvt)
  have h2 := hcd.contDiffAt_implicitFunction (by simp) hinvt
  refine ⟨fun x => (hcd.implicitFunction (by simp) hinvt x).1, ?_, ?_⟩
  · exact (contDiffAt_fst.comp _ h2).analyticAt
  · filter_upwards [h1, hgood] with p a1 hp
    have a2 := a1.1 ((scaled_of_isRes hp.2.1 (hl p hp.1) (hy p hp.1 hp.2.2.1)).trans
      (scaled_basePt ho hι).symm)
    have a3 : (p : ℝ) ≠ 0 := by have := hp.2.1; positivity
    rw [a2, ← ht]; field_simp

end Limit

section Compare

/-- An analytic function at zero has a fixed sign on small positive numbers. -/
theorem analytic_sign {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    (∀ᶠ p : ℕ in atTop, f (p : ℝ)⁻¹ = 0) ∨ (∀ᶠ p : ℕ in atTop, 0 < f (p : ℝ)⁻¹) ∨
      ∀ᶠ p : ℕ in atTop, f (p : ℝ)⁻¹ < 0 := by
  have h0 : Tendsto (fun p : ℕ => (p : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  by_cases h : ∀ᶠ z in 𝓝 (0 : ℝ), f z = 0
  · exact Or.inl (h0.eventually h)
  · obtain ⟨n, g, hg, hg0, he⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.2 h
    have h1 := h0.eventually he

    rcases lt_or_gt_of_ne hg0 with h2 | h2
    · refine Or.inr (Or.inr ?_)
      filter_upwards [h1, h0.eventually (hg.continuousAt.eventually_lt_const h2),
        eventually_gt_atTop 0] with p a1 a2 a3
      rw [a1, sub_zero, smul_eq_mul]
      exact mul_neg_of_pos_of_neg (by positivity) a2
    · refine Or.inr (Or.inl ?_)
      filter_upwards [h1, h0.eventually (hg.continuousAt.eventually_const_lt h2),
        eventually_gt_atTop 0] with p a1 a2 a3
      rw [a1, sub_zero, smul_eq_mul]
      exact mul_pos (by positivity) a2

end Compare

end ChromaticTuranSecondLayer
