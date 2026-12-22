import Conjectures.KMMResult

/-!
# Sharpness in dimension two

At norm exactly `d/2`, and for off-diagonal perturbations at norm exactly
`√3 d/2`, the projections can be at distance one. The examples have `d = 1`,
`S₀ = {-1/2}` and `S₁ = {1/2}`; the perturbed operators have spectra `{0}` and
`{-1,1}`, which miss the open neighborhood of radius `1/2` of `S₁`.
-/

namespace KMM

open Complex ContinuousLinearMap Filter Set
open scoped InnerProductSpace LinearPMap Topology

section Bounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded operator as a partially defined one with full domain. -/
noncomputable def total (B : H →L[ℂ] H) : H →ₗ.[ℂ] H := (B : H →ₗ[ℂ] H).toPMap ⊤

omit [CompleteSpace H] in
theorem total_apply (B : H →L[ℂ] H) (x : (total B).domain) : total B x = B x := rfl

theorem total_selfAdjoint {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) : IsSelfAdjoint (total B) := by
  rw [LinearPMap.isSelfAdjoint_def, total,
    ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense _ dense_univ, hB.adjoint_eq]

omit [CompleteSpace H] in
theorem perturb_total (B V : H →L[ℂ] H) : perturb (total B) V = total (B+V) := rfl

/-- An operator whose square is `s²` has spectrum in `{s,-s}`. -/
theorem spec_of_sq {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) {s : ℝ}
    (h : ∀ x, B (B x) = s^2 • x) : spec (total B) ⊆ ofReal '' {s, -s} := by
  have hT := total_selfAdjoint hB
  intro z hz
  have hre : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (spec_real hT hz).symm
  refine ⟨z.re, by_contra fun hn => ?_, hre⟩
  rw [mem_insert_iff, mem_singleton_iff, not_or] at hn
  set t := z.re
  have hst : s^2-t^2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (fun k => hn.2 (by linarith)) fun k => hn.1 (by linarith)
  have hp : 0 < |s^2-t^2| := abs_pos.mpr hst
  have hq : 0 < ‖B‖+|t|+1 := by positivity
  refine regular_of_bound hT (z := t) (c := |s^2-t^2|/(‖B‖+|t|+1)) (by positivity) (fun x => ?_)
    (hre.symm ▸ hz)
  rw [total_apply, Complex.coe_smul, div_mul_eq_mul_div, div_le_iff₀ hq]
  let y := B x-t • (x : H)
  have e : (s^2-t^2) • (x : H) = B y+t • y := by
    change _ = B (B x-t • (x : H))+t • (B x-t • (x : H))
    rw [map_sub, h, map_smul_of_tower, smul_sub, smul_smul, sub_smul, pow_two t]; abel
  calc
    |s^2-t^2| * ‖(x : H)‖ = ‖B y+t • y‖ := by rw [← e, norm_smul, Real.norm_eq_abs]
    _ ≤ ‖B‖*‖y‖+|t| * ‖y‖ := by
      refine (norm_add_le _ _).trans (add_le_add (B.le_opNorm y) ?_)
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖y‖*(‖B‖+|t|+1) := by nlinarith [norm_nonneg y]

theorem norm_of_sq [Nontrivial H] {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ x, B (B x) = s^2 • x) : ‖B‖ = s := by
  have h1 : B*B = s^2 • (1 : H →L[ℂ] H) := by ext1 x; exact h x
  have h2 : ‖B‖*‖B‖ = s*s := by
    rw [← pow_two, ← hB.norm_mul_self, h1, norm_smul, norm_one, mul_one, Real.norm_of_nonneg (sq_nonneg s), sq]
  exact (mul_self_inj (norm_nonneg _) hs).mp h2

omit [CompleteSpace H] in
/-- On a range where the operator is a scalar, that scalar is the only
possible spectrum. -/
theorem partSpectrum_scalar {B P : H →L[ℂ] H} {t : ℝ}
    (h : ∀ x, B (P x) = t • P x) : partSpectrum (total B) P ⊆ ofReal '' {t} := by
  intro z hz
  rw [image_singleton, mem_singleton_iff]
  by_contra hn
  have h0 : (t : ℂ)-z ≠ 0 := fun k => hn (sub_eq_zero.mp k).symm
  have key (x : H) (hx : P x = x) : B x-z • x = ((t : ℂ)-z) • x := by
    conv_lhs => rw [← hx, h, hx]
    rw [sub_smul, Complex.coe_smul]
  refine hz ⟨⟨‖(t : ℂ)-z‖, norm_pos_iff.mpr h0, fun x hx => ?_⟩, fun y hy => ?_⟩
  · rw [total_apply, key _ hx, norm_smul]
  · have hx : P (((t : ℂ)-z)⁻¹ • y) = ((t : ℂ)-z)⁻¹ • y := by rw [map_smul, hy]
    refine ⟨⟨((t : ℂ)-z)⁻¹ • y, trivial⟩, hx, ?_⟩
    rw [total_apply, key _ hx, smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- The zero projection belongs to a set that misses the spectrum. -/
theorem zero_projection {B : H →L[ℂ] H} {S : Set ℝ}
    (h : spec (total B) ⊆ ofReal '' Sᶜ) : IsSpectralProjection (total B) S 0 where
  proj := .zero _
  reduces := fun x => ⟨0, rfl, by rw [LinearPMap.map_zero]; rfl⟩
  inside := fun z hz => by
    refine (hz ⟨⟨1, one_pos, fun x hx => ?_⟩, fun y hy => ⟨0, rfl, ?_⟩⟩).elim
    · rw [← hx]; simp
    · rw [← hy, LinearPMap.map_zero]; simp
  outside := by rwa [sub_zero]

theorem neg_sa {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) : IsSelfAdjoint (-B) := hB.neg

end Bounded

/-- The two-dimensional Hilbert space. -/
abbrev Plane := WithLp 2 (ℂ × ℂ)

theorem plane_ext {x y : Plane} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- The real symmetric matrix with rows `(a,b)` and `(b,c)`. -/
noncomputable def mat (a b c : ℝ) : Plane →L[ℂ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (a*x.fst+b*x.snd, b*x.fst+c*x.snd)
      map_add' := fun x y => by
        refine plane_ext ?_ ?_ <;> simp <;> ring
      map_smul' := fun t x => by
        refine plane_ext ?_ ?_ <;> simp <;> ring }

theorem mat_apply (a b c : ℝ) (x : Plane) :
    mat a b c x = WithLp.toLp 2 (a*x.fst+b*x.snd, b*x.fst+c*x.snd) := rfl

theorem mat_selfAdjoint (a b c : ℝ) : IsSelfAdjoint (mat a b c) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪mat a b c x, y⟫_ℂ = ⟪x, mat a b c y⟫_ℂ
  simp only [mat_apply, WithLp.prod_inner_apply, RCLike.inner_apply, map_add, map_mul, conj_ofReal,
    WithLp.fst, WithLp.snd]
  ring

theorem mat_mul (a b c a' b' c' : ℝ) (x : Plane) : mat a b c (mat a' b' c' x) =
    WithLp.toLp 2 (((a*a'+b*b' : ℝ) : ℂ)*x.fst+((a*b'+b*c' : ℝ) : ℂ)*x.snd,
      ((b*a'+c*b' : ℝ) : ℂ)*x.fst+((b*b'+c*c' : ℝ) : ℂ)*x.snd) := by
  simp only [mat_apply]
  refine plane_ext ?_ ?_ <;> simp <;> ring

/-- The unperturbed operator and its projection. -/
noncomputable def base : Plane →L[ℂ] Plane := mat (-1/2) 0 (1/2)

noncomputable def upper : Plane →L[ℂ] Plane := mat 0 0 1

theorem upper_idem (x : Plane) : upper (upper x) = upper x := by
  rw [upper, mat_mul, mat_apply]; norm_num

theorem upper_proj : IsStarProjection upper :=
  ⟨by ext1 x; exact upper_idem x, mat_selfAdjoint _ _ _⟩

theorem base_sq (x : Plane) : base (base x) = ((1/2 : ℝ)^2) • x := by
  rw [base, mat_mul]
  refine plane_ext ?_ ?_ <;> simp <;> norm_num

theorem base_upper (x : Plane) : base (upper x) = (1/2 : ℝ) • upper x := by
  rw [base, upper, mat_mul, mat_apply]
  refine plane_ext ?_ ?_ <;> simp

theorem base_lower (x : Plane) : base ((1-upper) x) = (-1/2 : ℝ) • (1-upper) x := by
  change base (x-upper x) = (-1/2 : ℝ) • (x-upper x)
  rw [upper, base, mat_apply, mat_apply]
  refine plane_ext ?_ ?_ <;> simp

theorem upper_base (x : Plane) : upper (base x) = base (upper x) := by
  rw [base, upper, mat_mul, mat_mul]; norm_num

theorem base_split : SplitSpectrum (total base) {-1/2} {1/2} 1 where
  selfAdjoint := total_selfAdjoint (mat_selfAdjoint _ _ _)
  spectrum_eq := by
    refine subset_antisymm ?_ ?_
    · refine (spec_of_sq (mat_selfAdjoint _ _ _) base_sq).trans (image_mono ?_)
      rintro z (rfl | rfl)
      · exact .inr rfl
      · left; rw [mem_singleton_iff]; norm_num
    · have eig {t : ℝ} {x : Plane} (hx : x ≠ 0) (h : base x = t • x) :
          (t : ℂ) ∈ spec (total base) := fun k => by
        have k := k
        obtain ⟨⟨c, hc, hb⟩, -⟩ := regular_iff.mp (not_not.mpr k)
        have := hb ⟨x, trivial⟩
        rw [total_apply, Complex.coe_smul] at this
        change c*‖x‖ ≤ ‖base x-t • x‖ at this
        rw [h, sub_self, norm_zero] at this
        exact absurd this (not_le.mpr (mul_pos hc (norm_pos_iff.mpr hx)))
      rintro _ ⟨z, rfl | rfl, rfl⟩
      · refine eig (x := WithLp.toLp 2 (1, 0)) (fun k => ?_) ?_
        · simpa using congr(($k).fst)
        · rw [base, mat_apply]; refine plane_ext ?_ ?_ <;> simp
      · refine eig (x := WithLp.toLp 2 (0, 1)) (fun k => ?_) ?_
        · simpa using congr(($k).snd)
        · rw [base, mat_apply]; refine plane_ext ?_ ?_ <;> simp
  closed₀ := isClosed_singleton
  closed₁ := isClosed_singleton
  nonempty₀ := singleton_nonempty _
  nonempty₁ := singleton_nonempty _
  pos := one_pos
  gap := by
    rintro _ rfl _ rfl
    norm_num

theorem base_projection : IsSpectralProjection (total base) {1/2} upper where
  proj := upper_proj
  reduces := fun x => ⟨⟨upper x, trivial⟩, rfl, (upper_base x).symm⟩
  inside := partSpectrum_scalar base_upper
  outside := (partSpectrum_scalar base_lower).trans
    (image_mono (by rintro _ rfl; norm_num))

theorem upper_norm : ‖upper-0‖ = 1 := by
  rw [sub_zero]
  refine le_antisymm (opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact proj_norm upper_proj x) ?_
  let e : Plane := WithLp.toLp 2 (0, 1)
  have he : upper e = e := by rw [upper, mat_apply]; refine plane_ext ?_ ?_ <;> simp [e]
  have hn : 0 < ‖e‖ := norm_pos_iff.mpr fun k => by simpa [e] using congr(($k).snd)
  have := upper.le_opNorm e
  rw [he] at this
  exact (le_mul_iff_one_le_left hn).mp this

theorem missed {s : ℝ} (h : s ≤ 0 ∨ 1 ≤ s) : s ∈ (Metric.thickening (1/2) {(1/2 : ℝ)})ᶜ := by
  rw [Metric.thickening_singleton, mem_compl_iff, Metric.mem_ball, Real.dist_eq, not_lt, le_abs]
  rcases h with h | h
  · right; linarith
  · left; linarith

/-- The generic norm bound `d/2` cannot be weakened to allow equality. -/
theorem half_gap_sharp : ∃ (A : Plane →ₗ.[ℂ] Plane) (V P Q : Plane →L[ℂ] Plane),
    SplitSpectrum A {-1/2} {1/2} 1 ∧ IsSelfAdjoint V ∧ ‖V‖ = 1/2 ∧
      IsSpectralProjection A {1/2} P ∧
      IsSpectralProjection (perturb A V) (Metric.thickening (1/2) {1/2}) Q ∧ ‖P-Q‖ = 1 := by
  have hs : IsSelfAdjoint (-base) := neg_sa (mat_selfAdjoint _ _ _)
  refine ⟨total base, -base, upper, 0, base_split, hs, norm_of_sq hs (by norm_num) fun x => ?_,
    base_projection, ?_, upper_norm⟩
  · change -base (-base x) = _
    rw [map_neg, neg_neg, base_sq]
  · rw [perturb_total, add_neg_cancel]
    refine zero_projection ((spec_of_sq (s := 0) (.zero _) fun x => by simp).trans (image_mono ?_))
    rintro _ (rfl | rfl)
    · exact missed (.inl le_rfl)
    · exact missed (.inl (by simp))

/-- The off-diagonal norm bound `√3 d/2` cannot be weakened to allow equality. -/
theorem off_diagonal_sharp : ∃ (A : Plane →ₗ.[ℂ] Plane) (V P Q : Plane →L[ℂ] Plane),
    SplitSpectrum A {-1/2} {1/2} 1 ∧ IsSelfAdjoint V ∧ IsOffDiagonal P V ∧ ‖V‖ = √3*1/2 ∧
      IsSpectralProjection A {1/2} P ∧
      IsSpectralProjection (perturb A V) (Metric.thickening (1/2) {1/2}) Q ∧ ‖P-Q‖ = 1 := by
  let v := √3*1/2
  have hv : v*v = 3/4 := by
    have := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    change √3*1/2*(√3*1/2) = _
    linarith
  let V := mat 0 v 0
  refine ⟨total base, V, upper, 0, base_split, mat_selfAdjoint _ _ _, ⟨?_, ?_⟩,
    norm_of_sq (mat_selfAdjoint _ _ _) (by positivity) fun x => ?_, base_projection, ?_,
    upper_norm⟩
  · ext1 x
    change upper (V (upper x)) = 0
    rw [upper, mat_mul, mat_apply]; refine plane_ext ?_ ?_ <;> simp
  · ext1 x
    change V (x-upper x)-upper (V (x-upper x)) = 0
    simp only [upper, V, mat_apply]
    refine plane_ext ?_ ?_ <;> simp
  · rw [mat_mul]
    refine plane_ext ?_ ?_ <;> simp [v, sq]
  · rw [perturb_total]
    have hB : base+V = mat (-1/2) v (1/2) := by
      ext1 x
      change base x+V x = _
      simp only [base, V, mat_apply]
      refine plane_ext ?_ ?_
      · simp
      · simp [add_comm]
    rw [hB]
    refine zero_projection ((spec_of_sq (s := 1) (mat_selfAdjoint _ _ _) fun x => ?_).trans
      (image_mono ?_))
    · rw [mat_mul]
      have h1 : (-1/2 : ℝ)*(-1/2)+v*v = 1 := by rw [hv]; norm_num
      have h2 : v*v+(1/2 : ℝ)*(1/2) = 1 := by rw [hv]; norm_num
      have h3 : (-1/2 : ℝ)*v+v*(1/2) = 0 := by ring
      have h4 : v*(-1/2 : ℝ)+1/2*v = 0 := by ring
      rw [h1, h2, h3, h4]
      refine plane_ext ?_ ?_ <;> simp
    · rintro _ (rfl | rfl)
      · exact missed (.inr le_rfl)
      · exact missed (.inl (by norm_num))

end KMM
