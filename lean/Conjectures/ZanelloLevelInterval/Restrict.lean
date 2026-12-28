import Conjectures.ZanelloLevelInterval.Small
import Conjectures.ZanelloLevelInterval.Generic

/-!
# Restriction of cubics to a hyperplane

Either the derivatives of a space of cubics restrict injectively to some hyperplane, or they contain
a product of two independent linear forms with a strong tangency property.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K] {σ τ : Type*}

/-- Restriction of a space of cubics along an inclusion of linear forms that is injective on the
derivatives. -/
theorem Full.restrict [Finite σ] [Finite τ] {φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K}
    (hφ : ∀ i, φ (X i) ∈ Pol σ K 1) (hinj : ∀ l ∈ Pol τ K 1, φ l = 0 → l = 0)
    {W : Submodule K (Fun σ K)} {a t : ℕ} (h : Full W a t)
    (hA : ∀ G ∈ Der 1 W, pull φ G = 0 → G = 0) :
    ∃ a' ≤ a, ∃ W' : Submodule K (Fun τ K), Full W' a' t := by
  have hW0 : ∀ F ∈ W, pull φ F = 0 → F = 0 := by
    intro F hF h0
    -- the restriction of `F` vanishes, so linear forms from `τ` annihilate it
    have h1 : ∀ l ∈ Pol τ K 1, con (φ l) F = 0 := fun l hl =>
      hA _ (con_mem_der (map_mem_pol hφ hl) hF) (by rw [pull_con, h0, map_zero])
    refine eq_zero_of_con_linear (j := 2) (h.le_form hF) fun l hl => ?_
    refine hA _ (con_mem_der hl hF) ?_
    refine eq_zero_of_con_linear (j := 1)
      (pull_mem hφ (con_mem (j := 2) (h.le_form hF) hl rfl)) fun l' hl' => ?_
    rw [← pull_con, con_comm, h1 l' hl', map_zero, map_zero]
  have hle : Der 1 (W.map (pull φ)) ≤ (Der 1 W).map (pull φ) := by
    rw [der_le]
    rintro l hl _ ⟨F, hF, rfl⟩
    rw [← pull_con]
    exact ⟨_, con_mem_der (map_mem_pol hφ hl) hF, rfl⟩
  have hfinA := finite_of_le_form (der_le_form h.le_form (rfl : 1 + 2 = 3))
  refine ⟨finrank K (Der 1 (W.map (pull φ))), ?_, W.map (pull φ), ⟨?_, ?_, rfl, ?_⟩⟩
  · rw [← h.der_eq]
    exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  · rw [Submodule.map_le_iff_le_comap]
    exact fun F hF => pull_mem hφ (h.le_form hF)
  · have hi : Function.Injective ((pull φ).domRestrict W) := by
      rw [injective_iff_map_eq_zero]
      exact fun F hF => Subtype.ext (hW0 F F.2 hF)
    rw [← h.finrank_eq, ← LinearMap.finrank_range_of_inj hi, LinearMap.range_domRestrict]
  · intro l hl h0
    refine hinj l hl (h.radical _ (map_mem_pol hφ hl) fun F hF => ?_)
    refine hA _ (con_mem_der (map_mem_pol hφ hl) hF) ?_
    rw [pull_con]
    exact h0 _ ⟨F, hF, rfl⟩

/-- Quadratic forms are determined by the products of two variables. -/
theorem quad_ext [Fintype σ] {G G' : Fun σ K} (hG : G ∈ Form σ K 2) (hG' : G' ∈ Form σ K 2)
    (h : ∀ i j, G (X i * X j) = G' (X i * X j)) : G = G' := by
  rw [← sub_eq_zero]
  refine form_ext (Submodule.sub_mem _ hG hG') fun d hd => ?_
  obtain ⟨i, hi⟩ := exists_ne_zero_of_degree (m := d) (by omega)
  obtain ⟨j, rfl⟩ := exists_eq_of_degree_two hd hi
  have h1 := h i j
  rw [X, X, monomial_mul_monomial, one_mul] at h1
  rw [LinearMap.sub_apply, h1, sub_self]

/-- The product of two linear forms, given by points. -/
noncomputable def pol2 (v w : σ → K) : Fun σ K := pt 2 (v + w) - pt 2 v - pt 2 w

theorem pol2_mem (v w : σ → K) : pol2 v w ∈ Form σ K 2 :=
  Submodule.sub_mem _ (Submodule.sub_mem _ (pt_mem _ _) (pt_mem _ _)) (pt_mem _ _)

theorem eval_add_of_linear [Fintype σ] {l : MvPolynomial σ K} (hl : l ∈ Pol σ K 1) (v w : σ → K) :
    eval (v + w) l = eval v l + eval w l := by
  have : Pol σ K 1 ≤ LinearMap.ker ((aeval (v + w)).toLinearMap -
      ((aeval v).toLinearMap + (aeval w).toLinearMap) : MvPolynomial σ K →ₗ[K] K) := by
    rw [Pol, homogeneousSubmodule_one_eq_span_X, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simp
  have h1 := this hl
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h1
  exact h1

theorem pol2_mul [Fintype σ] (v w : σ → K) {l m : MvPolynomial σ K} (hl : l ∈ Pol σ K 1)
    (hm : m ∈ Pol σ K 1) :
    pol2 v w (l * m) = eval v l * eval w m + eval v m * eval w l := by
  have h : l * m ∈ Pol σ K 2 := IsHomogeneous.mul hl hm
  rw [pol2, LinearMap.sub_apply, LinearMap.sub_apply, pt_apply _ h, pt_apply _ h, pt_apply _ h,
    map_mul, map_mul, map_mul, eval_add_of_linear hl, eval_add_of_linear hm]
  ring

theorem pol2_X [Fintype σ] (v w : σ → K) (i j : σ) :
    pol2 v w (X i * X j) = v i * w j + v j * w i := by
  rw [pol2_mul v w (isHomogeneous_X K i) (isHomogeneous_X K j)]
  simp only [eval_X]

/-- The product is bilinear. -/
noncomputable def pol2Lin (σ K : Type*) [Field K] [Fintype σ] :
    (σ → K) →ₗ[K] (σ → K) →ₗ[K] Fun σ K :=
  LinearMap.mk₂ K pol2
    (fun v v' w => quad_ext (pol2_mem _ _) (Submodule.add_mem _ (pol2_mem _ _) (pol2_mem _ _))
      fun i j => by
        rw [LinearMap.add_apply, pol2_X, pol2_X, pol2_X, Pi.add_apply, Pi.add_apply]; ring)
    (fun c v w => quad_ext (pol2_mem _ _) (Submodule.smul_mem _ _ (pol2_mem _ _)) fun i j => by
        rw [LinearMap.smul_apply, pol2_X, pol2_X, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, smul_eq_mul]; ring)
    (fun v w w' => quad_ext (pol2_mem _ _) (Submodule.add_mem _ (pol2_mem _ _) (pol2_mem _ _))
      fun i j => by
        rw [LinearMap.add_apply, pol2_X, pol2_X, pol2_X, Pi.add_apply, Pi.add_apply]; ring)
    (fun c v w => quad_ext (pol2_mem _ _) (Submodule.smul_mem _ _ (pol2_mem _ _)) fun i j => by
        rw [LinearMap.smul_apply, pol2_X, pol2_X, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, smul_eq_mul]; ring)

@[simp] theorem pol2Lin_apply [Fintype σ] (v w : σ → K) : pol2Lin σ K v w = pol2 v w := rfl

theorem pt_X [Fintype σ] (v : σ → K) (i j : σ) : pt 2 v (X i * X j) = v i * v j := by
  rw [pt_apply v (IsHomogeneous.mul (isHomogeneous_X K i) (isHomogeneous_X K j)), map_mul, eval_X,
    eval_X]

theorem pol2_smul_self [Fintype σ] (c : K) (v : σ → K) : pol2 v (c • v) = (c * 2) • pt 2 v := by
  refine quad_ext (pol2_mem _ _) (Submodule.smul_mem _ _ (pt_mem _ _)) fun i j => ?_
  rw [LinearMap.smul_apply, pol2_X, pt_X, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- A quadric that vanishes on the hyperplane of a linear form is a multiple of that form. -/
theorem exists_eq_pol2 [Fintype σ] (h2 : (2 : K) ≠ 0) {G : Fun σ K} (hG : G ∈ Form σ K 2)
    {v : σ → K} (hv : v ≠ 0) (h : ∀ l ∈ Pol σ K 1, ∀ m ∈ Pol σ K 1, eval v l = 0 → eval v m = 0 →
      G (l * m) = 0) : ∃ w, G = pol2 v w := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv
  let l₀ : MvPolynomial σ K := (v i₀)⁻¹ • X i₀
  have hl₀ : l₀ ∈ Pol σ K 1 := Submodule.smul_mem _ _ (isHomogeneous_X K i₀)
  have hev : eval v l₀ = 1 := by
    rw [smul_eval, eval_X]; exact inv_mul_cancel₀ hi₀
  let u : σ → MvPolynomial σ K := fun i => X i - v i • l₀
  have hu : ∀ i, u i ∈ Pol σ K 1 := fun i =>
    Submodule.sub_mem _ (isHomogeneous_X K i) (Submodule.smul_mem _ _ hl₀)
  have hu0 : ∀ i, eval v (u i) = 0 := fun i => by
    rw [map_sub, smul_eval, hev, eval_X, mul_one, sub_self]
  refine ⟨fun i => G (l₀ * u i) + v i * (G (l₀ * l₀) / 2), quad_ext hG (pol2_mem _ _) fun i j => ?_⟩
  have h1 : (X i * X j : MvPolynomial σ K) =
      u i * u j + v i • (l₀ * u j) + v j • (l₀ * u i) + (v i * v j) • (l₀ * l₀) := by
    simp only [u, smul_eq_C_mul, map_mul]
    ring
  rw [pol2_X, h1, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    h _ (hu i) _ (hu j) (hu0 i) (hu0 j)]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- Coordinates on the hyperplane of a point. -/
theorem exists_hyperplane {n : ℕ} {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    ∃ φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (n + 1)) K,
      (∀ i, φ (X i) ∈ Pol (Fin (n + 1)) K 1) ∧ (∀ l ∈ Pol (Fin n) K 1, φ l = 0 → l = 0) ∧
      ∀ l ∈ Pol (Fin (n + 1)) K 1, eval v l = 0 → ∃ l' ∈ Pol (Fin n) K 1, φ l' = l := by
  let L : Submodule K (MvPolynomial (Fin (n + 1)) K) :=
    Pol (Fin (n + 1)) K 1 ⊓ LinearMap.ker
      (aeval v : MvPolynomial (Fin (n + 1)) K →ₐ[K] K).toLinearMap
  have hL : ∀ l, l ∈ L ↔ l ∈ Pol (Fin (n + 1)) K 1 ∧ eval v l = 0 := fun l => Iff.rfl
  have hfin : FiniteDimensional K L := Submodule.finiteDimensional_of_le inf_le_left
  have hk : finrank K L = n := by
    have h1 := finrank_map_add_ker
      (aeval v : MvPolynomial (Fin (n + 1)) K →ₐ[K] K).toLinearMap (Pol (Fin (n + 1)) K 1)
    have h3 : (Pol (Fin (n + 1)) K 1).map
        (aeval v : MvPolynomial (Fin (n + 1)) K →ₐ[K] K).toLinearMap = ⊤ := by
      rw [eq_top_iff]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
      intro c _
      refine ⟨(c * (v i)⁻¹) • X i, Submodule.smul_mem _ _ (isHomogeneous_X K i), ?_⟩
      change aeval v ((c * (v i)⁻¹) • X i) = c
      rw [map_smul, aeval_X, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hi, mul_one]
    rw [h3, finrank_top, finrank_self, finrank_pol, Fintype.card_fin,
      Nat.multichoose_one_right] at h1
    change 1 + finrank K L = n + 1 at h1
    omega
  obtain ⟨F, hFli, hFsp⟩ : ∃ F : Fin n → MvPolynomial (Fin (n + 1)) K, LinearIndependent K F ∧
      Submodule.span K (Set.range F) = L := by
    obtain ⟨F, h1, h3⟩ := exists_basis_family L
    refine ⟨F ∘ finCongr hk.symm, h1.comp _ (finCongr hk.symm).injective, ?_⟩
    rw [Set.range_comp, (finCongr hk.symm).surjective.range_eq, Set.image_univ, h3]
  have hF : ∀ i, F i ∈ L := fun i => hFsp ▸ Submodule.subset_span ⟨i, rfl⟩
  let φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (n + 1)) K := aeval F
  have hsum : ∀ c : Fin n → K, φ (∑ i, c i • X i) = ∑ i, c i • F i := by
    intro c
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, aeval_X]
  refine ⟨φ, fun i => ?_, fun l hl h0 => ?_, fun l hl h0 => ?_⟩
  · rw [aeval_X]
    exact ((hL _).1 (hF i)).1
  · rw [Pol, homogeneousSubmodule_one_eq_span_X] at hl
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hl
    rw [hsum] at h0
    have h1 := Fintype.linearIndependent_iff.1 hFli c h0
    exact Finset.sum_eq_zero fun i _ => by rw [h1 i, zero_smul]
  · have h1 : l ∈ Submodule.span K (Set.range F) := by rw [hFsp]; exact (hL l).2 ⟨hl, h0⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h1
    exact ⟨∑ i, c i • X i, Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (isHomogeneous_X K i), hsum c⟩

/-- If the derivatives restrict to no hyperplane injectively, then every linear form divides one of
them. -/
theorem restrict_or_dvd {n : ℕ} (h2 : (2 : K) ≠ 0) {W : Submodule K (Fun (Fin (n + 1)) K)}
    {a t : ℕ} (h : Full W a t) :
    (∃ a' ≤ a, ∃ W' : Submodule K (Fun (Fin n) K), Full W' a' t) ∨
      ∀ v : Fin (n + 1) → K, v ≠ 0 → ∃ w, w ≠ 0 ∧ pol2 v w ∈ Der 1 W := by
  by_contra! hcon
  obtain ⟨h3, v, hv, hw⟩ := hcon
  obtain ⟨φ, hφ, hinj, hsurj⟩ := exists_hyperplane hv
  obtain ⟨a', ha', W', hW'⟩ := h.restrict hφ hinj fun G hG h0 => by
    by_contra hne
    obtain ⟨w, rfl⟩ := exists_eq_pol2 h2 (der_le_form h.le_form (rfl : 1 + 2 = 3) hG) hv
      fun l hl m hm hl0 hm0 => by
        obtain ⟨l', -, rfl⟩ := hsurj l hl hl0
        obtain ⟨m', -, rfl⟩ := hsurj m hm hm0
        rw [← map_mul]
        exact LinearMap.congr_fun h0 (l' * m')
    refine hw w ?_ hG
    rintro rfl
    exact hne (map_zero (pol2Lin (Fin (n + 1)) K v))
  exact h3 a' ha' W' hW'

/-- A polynomial that does not vanish at `v + u` has finitely many zeros on the line through `v`
in the direction `u`. -/
theorem finite_zeros_on_line {q : MvPolynomial σ K} (v u : σ → K) (hq : eval (v + u) q ≠ 0) :
    {c : K | eval (v + c • u) q = 0}.Finite := by
  classical
  let f : σ → Polynomial K := fun i => Polynomial.C (v i) + Polynomial.X * Polynomial.C (u i)
  let p : Polynomial K := eval₂ Polynomial.C f q
  have hp : ∀ c, p.eval c = eval (v + c • u) q := by
    intro c
    change Polynomial.evalRingHom c (eval₂ Polynomial.C f q) = eval₂ (RingHom.id K) (v + c • u) q
    rw [eval₂_comp_left]
    congr 1
    · ext x; simp
    · funext i; simp [f]; ring
  have hp0 : p ≠ 0 := by
    intro h0
    have := hp 1
    rw [h0, Polynomial.eval_zero, one_smul] at this
    exact hq this.symm
  refine p.roots.toFinset.finite_toSet.subset fun c hc => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def, hp]
  exact hc

/-- **The generic product.** -/
theorem exists_generic_product [Infinite K] [Fintype σ] (h2 : (2 : K) ≠ 0)
    {A : Submodule K (Fun σ K)} {q : MvPolynomial σ K} (hq : q ∈ perp 2 A) (hq0 : q ≠ 0)
    (h : ∀ v : σ → K, v ≠ 0 → ∃ w, w ≠ 0 ∧ pol2 v w ∈ A) :
    ∃ v w : σ → K, LinearIndependent K ![v, w] ∧ pol2 v w ∈ A ∧
      ∀ v', ∃ w', pol2 v' w - pol2 v w' ∈ A := by
  classical
  let T : (σ → K) →ₗ[K] (σ → K) →ₗ[K] Fun σ K ⧸ A :=
    (LinearMap.llcomp K (σ → K) (Fun σ K) (Fun σ K ⧸ A) A.mkQ) ∘ₗ pol2Lin σ K
  have hT : ∀ v w, T v w = A.mkQ (pol2 v w) := fun _ _ => rfl
  let ρ : (σ → K) → ℕ := fun v => finrank K ((⊤ : Submodule K (σ → K)).map (T v))
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, ∀ v, ρ v ≤ ρ v₀ := by
    have hbd : (Set.range ρ).Finite := by
      refine (Set.finite_Iic (finrank K (⊤ : Submodule K (σ → K)))).subset ?_
      rintro _ ⟨v, rfl⟩
      exact Submodule.finrank_map_le _ _
    obtain ⟨_, ⟨v₀, rfl⟩, hmax⟩ := hbd.exists_maximal (Set.range_nonempty ρ)
    refine ⟨v₀, fun v => ?_⟩
    by_contra hlt
    exact hlt (hmax ⟨v, rfl⟩ (not_le.1 hlt).le)
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, eval v₁ q ≠ 0 := by
    by_contra! h0
    exact hq0 (MvPolynomial.funext fun v => by rw [h0 v, map_zero])
  have hfin := (finrank_map_perturb ⊤ (T v₀) (T (v₁ - v₀))).union
    (finite_zeros_on_line (q := q) v₀ (v₁ - v₀) (by rwa [add_sub_cancel]))
  obtain ⟨c, hc⟩ := hfin.infinite_compl.nonempty
  simp only [Set.compl_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
    not_lt] at hc
  obtain ⟨hc1, hc2⟩ := hc
  rw [← map_smul, ← map_add] at hc1
  set v := v₀ + c • (v₁ - v₀)
  have hmax : ∀ u, ρ u ≤ ρ v := fun u => (hv₀ u).trans hc1
  have hvA : pt 2 v ∉ A := fun hmem => hc2 (by
    rw [← pt_apply v hq.1]
    exact (Submodule.mem_dualCoannihilator _).1 hq.2 _ hmem)
  have hv : v ≠ 0 := by
    intro h0
    refine hvA ?_
    have : pt 2 v = 0 := quad_ext (pt_mem _ _) (zero_mem _) fun i j => by
      rw [pt_X, h0]; simp
    rw [this]
    exact zero_mem _
  obtain ⟨w, hw, hvw⟩ := h v hv
  refine ⟨v, w, (LinearIndependent.pair_iff' hv).2 fun d hd => ?_, hvw, fun v' => ?_⟩
  · have hd0 : d ≠ 0 := by
      rintro rfl
      exact hw (by rw [← hd, zero_smul])
    rw [← hd, pol2_smul_self] at hvw
    exact hvA ((Submodule.smul_mem_iff _ (mul_ne_zero hd0 h2)).1 hvw)
  · have h1 := map_ker_le_of_maximal ⊤ (T v) (T v') (fun d => by
      rw [← map_smul, ← map_add]; exact hmax _) (x := w) trivial
      (by rw [hT]; exact (Submodule.Quotient.mk_eq_zero A).2 hvw)
    obtain ⟨w', -, hw'⟩ := h1
    refine ⟨w', (Submodule.Quotient.eq A).1 ?_⟩
    exact hw'.symm

end ZanelloLevelInterval
