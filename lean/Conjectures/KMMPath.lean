import Conjectures.KMMOffDiagonal

/-!
# Following spectral subspaces along a path of perturbations

Weak inequalities on the spectral subspaces that always return a uniform
strict margin persist along a norm-continuous path of projections.
-/

namespace KMM

open Complex ContinuousLinearMap Set
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A V : H →L[ℂ] H} {S₀ S₁ : Set ℝ} {D : ℝ}

/-- The forms in `𝒦` are nonpositive on the range of `F`. -/
def Below {ι : Type*} (K : ι → H →L[ℂ] H) (F : H →L[ℂ] H) : Prop :=
  ∀ i x, F x = x → form (K i) x ≤ 0

omit [CompleteSpace H] in
theorem form_perturb (K : H →L[ℂ] H) (x y : H) :
    form K x ≤ form K y+‖K‖*‖x-y‖*(‖x‖+‖y‖) := by
  have e : form K x = form K y+(⟪K (x-y), x⟫_ℂ).re+(⟪K y, x-y⟫_ℂ).re := by
    simp only [form, map_sub, inner_sub_left, inner_sub_right, sub_re]; ring
  have h1 : (⟪K (x-y), x⟫_ℂ).re ≤ ‖K‖*‖x-y‖*‖x‖ :=
    (re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by gcongr; exact K.le_opNorm _))
  have h2 : (⟪K y, x-y⟫_ℂ).re ≤ ‖K‖*‖y‖*‖x-y‖ :=
    (re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by gcongr; exact K.le_opNorm _))
  rw [e]; linarith

omit [CompleteSpace H] in
theorem follow {ι : Type*} [Finite ι] (K : ι → H →L[ℂ] H) (F : ℝ → H →L[ℂ] H) {κ : ℝ} (hκ : 0 < κ)
    (hF : ContinuousOn F (Icc 0 1)) (hF2 : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, F t (F t x) = F t x)
    (start : Below K (F 0))
    (step : ∀ t ∈ Icc (0:ℝ) 1, Below K (F t) → ∀ i x, F t x = x → form (K i) x ≤ -κ*‖x‖^2) :
    ∀ t ∈ Icc (0:ℝ) 1, Below K (F t) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ i, ‖K i‖ ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun i => ‖K i‖).bddAbove
    exact ⟨M, fun i => hM ⟨i, rfl⟩⟩
  let M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  let ε := min (1/2) (κ/(16*(M'+1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1/2 := min_le_left _ _
  have hε2 : ε*(16*(M'+1)) ≤ κ := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF) ε hε
  have go (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (u : ℝ) (hu' : u ∈ Icc (0:ℝ) 1) (htu : dist u t ≤ δ)
      (hb : Below K (F t)) : Below K (F u) := by
    intro i x hx
    set y := F t x with hy
    have hxy : ‖x-y‖ ≤ ε*‖x‖ := by
      have : x-y = (F u-F t) x := by simp [hy, hx]
      rw [this]
      refine ((F u-F t).le_opNorm x).trans ?_
      gcongr
      simpa [dist_eq_norm] using hu u hu' t ht htu
    have h1 := step t ht hb i y (hF2 t ht x)
    have h2 := form_perturb (K i) x y
    have h3 : ‖x‖ ≤ ‖y‖+‖x-y‖ := by simpa [add_comm] using norm_le_norm_add_norm_sub' x y
    have h4 : ‖y‖ ≤ ‖x‖+‖x-y‖ := by
      simpa [norm_sub_rev, add_comm] using norm_le_norm_add_norm_sub' y x
    have hx0 := norm_nonneg x
    have hy0 := norm_nonneg y
    have h5 : 1/2*‖x‖ ≤ ‖y‖ := by nlinarith
    have h6 : ‖y‖ ≤ 2*‖x‖ := by nlinarith
    have h7 : ‖K i‖*‖x-y‖*(‖x‖+‖y‖) ≤ M'*(ε*‖x‖)*(3*‖x‖) := by
      gcongr
      · exact (hM i).trans (le_max_left _ _)
      · linarith
    have h8 : (1/2*‖x‖)^2 ≤ ‖y‖^2 := pow_le_pow_left₀ (by positivity) h5 2
    have h9 : M'*(ε*‖x‖)*(3*‖x‖) ≤ κ/4*‖x‖^2 := by
      have : 3*(M'*ε) ≤ κ/4 := by nlinarith
      nlinarith [sq_nonneg ‖x‖]
    nlinarith
  have all : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1, t ≤ n*δ → Below K (F t) := by
    intro n
    induction n with
    | zero =>
      intro t ht h
      have : t = 0 := le_antisymm (by simpa using h) ht.1
      rwa [this]
    | succ n ih =>
      intro t ht h
      push_cast at h
      have hm : max (t-δ) 0 ∈ Icc (0:ℝ) 1 := ⟨le_max_right _ _, max_le (by linarith [ht.2]) (by simp)⟩
      refine go _ hm t ht ?_ (ih _ hm (max_le (by linarith) (by positivity)))
      rw [Real.dist_eq, abs_le]
      constructor
      · have := max_le (show t-δ ≤ t by linarith) ht.1
        linarith
      · linarith [le_max_left (t-δ) 0]
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (t/δ)
  exact all n t ht ((div_le_iff₀ hδ).mp hn)

/-- A continuous cutoff around one spectral interval. -/
noncomputable def cut (c r D s : ℝ) : ℝ := max 0 (min 1 ((r+D-1/2-|s-c|)/(D-1)))

@[fun_prop] theorem cut_continuous (c r D : ℝ) : Continuous (cut c r D) := by
  unfold cut; fun_prop

theorem cut_inside {c r D s : ℝ} (hD : 1 < D) (h : |s-c| ≤ r+1/2) : cut c r D s = 1 := by
  have : 1 ≤ (r+D-1/2-|s-c|)/(D-1) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [cut, min_eq_left this]; norm_num

theorem cut_outside {c r D s : ℝ} (hD : 1 < D) (h : r+D-1/2 ≤ |s-c|) : cut c r D s = 0 := by
  have : (r+D-1/2-|s-c|)/(D-1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans this)

/-- The assertion that no spectrum of the path leaves the half-unit
neighborhood of the original spectrum. -/
def Inclusion (A V : H →L[ℂ] H) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ spectrum ℝ (A+t • V), ∃ s ∈ spectrum ℝ A, |s-z| < 1/2

/-- The interval of center `c` and radius `r` is isolated in the selected
spectrum, and separated from the opposite one. -/
structure Isolated (S₀ S₁ : Set ℝ) (D c r : ℝ) : Prop where
  nonneg : 0 ≤ r
  opposite : ∀ s ∈ S₀, r+D ≤ |s-c|
  selected : ∀ s ∈ S₁, |s-c| ≤ r ∨ r+2*D ≤ |s-c|

section Local

variable (hS : Split A S₀ S₁ D) (hV : IsSelfAdjoint V) (hi : Inclusion A V) {c r : ℝ}
  (hc : Isolated S₀ S₁ D c r)
include hS hV

theorem path_sa (t : ℝ) : IsSelfAdjoint (A+t • V) :=
  hS.selfAdjoint.add ((IsSelfAdjoint.all _).smul hV)

include hi hc

omit hV in
theorem path_dichotomy {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ z ∈ spectrum ℝ (A+t • V), |z-c| ≤ r+1/2 ∨ r+D-1/2 ≤ |z-c| := by
  intro z hz
  obtain ⟨s, hs, hsz⟩ := hi t ht z hz
  have h1 : |z-c| ≤ |s-z|+|s-c| := by
    rw [abs_sub_comm s z]; exact (abs_sub_le z s c)
  have h2 : |s-c| ≤ |s-z|+|z-c| := abs_sub_le s z c
  have hD := hS.one_lt
  rcases hS.cover hs with h | h
  · right; have := hc.opposite s h; linarith
  · rcases hc.selected s h with h | h
    · left; linarith
    · right; linarith

omit hV in
theorem cut_idem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x : H) :
    cfc (cut c r D) (A+t • V) (cfc (cut c r D) (A+t • V) x) = cfc (cut c r D) (A+t • V) x := by
  have hc' := (cut_continuous c r D).continuousOn (s := spectrum ℝ (A+t • V))
  rw [cfc_apply_mul hc' hc']
  refine cfc_congr_at (fun z hz => ?_) x
  rcases path_dichotomy hS hi hc ht z hz with h | h
  · simp [cut_inside hS.one_lt h]
  · simp [cut_outside hS.one_lt h]

theorem cut_norm {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {x : H}
    (hx : cfc (cut c r D) (A+t • V) x = x) :
    ‖A x-c • x+(t • V) x‖ ≤ (r+1/2)*‖x‖ := by
  have hB := path_sa hS hV t
  have hr := hc.nonneg
  set B := A+t • V with hBdef
  have e : A x-c • x+(t • V) x = cfc (fun s => (s-c)*cut c r D s) B x := by
    rw [← cfc_apply_mul (f := fun s => s-c) (by fun_prop) (by fun_prop), hx, shift_eq hB]
    simp [hBdef]; abel
  rw [e]
  refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (norm_nonneg _))
  rw [norm_cfc_sq (by fun_prop), mul_pow, ← form_const hB]
  refine form_mono (by fun_prop) (by fun_prop) (fun z hz => ?_) x
  rcases path_dichotomy hS hi hc ht z hz with h | h
  · rw [cut_inside hS.one_lt h, mul_one, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  · rw [cut_outside hS.one_lt h, mul_zero, zero_pow two_ne_zero]; positivity

omit hS hV hi hc in
theorem cut_commute {t : ℝ} (hB : IsSelfAdjoint (A+t • V)) {x : H}
    (hx : cfc (cut c r D) (A+t • V) x = x) :
    cfc (cut c r D) (A+t • V) (A x-c • x+(t • V) x) = A x-c • x+(t • V) x := by
  set B := A+t • V with hBdef
  have e : A x-c • x+(t • V) x = cfc (fun s => s-c) B x := by
    rw [shift_eq hB]; simp [hBdef]; abel
  rw [e, cfc_apply_mul (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← hx, cfc_apply_mul (by fun_prop) (by fun_prop)]
  exact cfc_congr_at (fun z _ => mul_comm _ _) x

omit hi hc in
theorem cut_path_continuous :
    ContinuousOn (fun t : ℝ => cfc (cut c r D) (A+t • V)) (Icc 0 1) := by
  let R := ‖A‖+‖V‖
  refine ContinuousOn.cfc' (s := Metric.closedBall (0:ℝ) (R*‖(1 : H →L[ℂ] H)‖))
    (isCompact_closedBall _ _) _ (by fun_prop) (fun t ht => ?_) (fun t _ => path_sa hS hV t)
    (by fun_prop)
  refine (spectrum.subset_closedBall_norm_mul _).trans (Metric.closedBall_subset_closedBall ?_)
  gcongr
  refine (norm_add_le _ _).trans ?_
  refine add_le_add le_rfl ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

end Local

end KMM
