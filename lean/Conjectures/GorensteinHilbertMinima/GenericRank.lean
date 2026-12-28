import Conjectures.GorensteinHilbertMinima.SkewField
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Ranks of generic linear matrices over the skew polynomial ring

A matrix over `R k` acts on row vectors of skew polynomials of degree less than `H`. This action is
linear over `L k`, and its rank grows like `ρ * H`, where `ρ` is the rank over `E k`. Specializing
the generic coefficients then bounds the rank of every blow-up `∑ a, C a ⊗ M a`.
-/

namespace GorensteinHilbertMinima

open Module nonZeroDivisors

universe u

/-- Independent rows of maximal number. -/
lemma exists_rows {K m V : Type*} [DivisionRing K] [Finite m] [AddCommGroup V] [Module K V]
    (v : m → V) {r : ℕ} (hr : finrank K (Submodule.span K (Set.range v)) = r) :
    ∃ e : Fin r → m, LinearIndependent K (v ∘ e) ∧
        Submodule.span K (Set.range (v ∘ e)) = Submodule.span K (Set.range v) := by
  subst hr
  have : Module.Finite K (Submodule.span K (Set.range v)) :=
    Module.Finite.span_of_finite K (Set.finite_range v)
  obtain ⟨f, hf, hs, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose e he using fun i ↦ hf i
  have : v ∘ e = f := funext he
  exact ⟨e, by rwa [this], by rw [this, hs]⟩

/-- The rank does not go up under specialization. -/
theorem rank_map_le_of_injective {m n D F K : Type*} [Fintype m] [Fintype n] [CommRing D]
    [Field F] [Field K] (N : Matrix m n D) (f : D →+* F) (g : D →+* K)
    (hg : Function.Injective g) : (N.map f).rank ≤ (N.map g).rank := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, (N.map f).rank = r := ⟨_, rfl⟩
  obtain ⟨e, he, -⟩ := exists_rows (K := F) (N.map f).row
    ((N.map f).rank_eq_finrank_span_row.symm.trans hr)
  rw [hr]
  set N₁ := (N.map f).submatrix e id
  have h₁ : N₁.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card he).trans (Fintype.card_fin r)
  obtain ⟨c, hc, -⟩ := exists_rows (K := F) N₁.transpose.row
    (N₁.transpose.rank_eq_finrank_span_row.symm.trans (N₁.rank_transpose.trans h₁))
  set S := N.submatrix e c
  have h₂ : (S.map f).transpose.det ≠ 0 := by
    have : LinearIndependent F (S.map f).transpose.row := hc
    have := Matrix.linearIndependent_row_iff_isUnit.1 this
    exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero
  have h₃ : (S.map g).det ≠ 0 := by
    rw [Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h₂
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    intro h
    rw [← map_zero g] at h
    rw [hg h, map_zero] at h₂
    exact h₂ rfl
  have h₄ := Matrix.rank_of_det_ne_zero h₃
  rw [Fintype.card_fin] at h₄
  rw [← h₄]
  have : S.map g = (N.map g).submatrix e c := rfl
  rw [this]
  exact Matrix.rank_submatrix_le _ _ _

variable {k : Type u} [Field k]

/-- Finitely many fractions have a common denominator on the left. -/
lemma exists_common_denominator {ι : Type*} (s : Finset ι) (w : ι → E k) :
    ∃ q : R k, q ≠ 0 ∧ ∀ i ∈ s, ∃ g, ιE q * w i = ιE g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert i s _ ih =>
    obtain ⟨q, hq, h⟩ := ih
    obtain ⟨p, hp, g, hg⟩ := exists_mul_eq (ιE q * w i)
    refine ⟨p * q, mul_ne_zero hp hq, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ⟨g, by rw [map_mul, mul_assoc, hg]⟩
    · obtain ⟨g', hg'⟩ := h j hj
      exact ⟨p * g', by rw [map_mul, mul_assoc, hg', map_mul]⟩

lemma ιE_ne_zero {q : R k} (hq : q ≠ 0) : ιE q ≠ 0 := by
  rw [← map_zero ιE]
  exact fun h ↦ hq (ιE_injective h)

section Truncation

variable {P Q : Type} [Fintype P] [Fintype Q]

/-- The rank over `E k` of a matrix over `R k`. -/
noncomputable def rankE (T : P → Q → R k) : ℕ :=
  finrank (E k) (Submodule.span (E k) (Set.range fun i j ↦ ιE (T i j)))

/-- The action of `T` on vectors of skew polynomials of degree less than `H`, with the
coefficients of the result in degrees less than `N`. -/
noncomputable def tr (H N : ℕ) (T : P → Q → R k) :
    (P → Fin H → L k) →ₗ[L k] (Q → Fin N → L k) where
  toFun v j n := ∑ i, SkewPolynomial.coeff (R.ofCoeffs H (v i) * T i j) n
  map_add' v w := by
    funext j n
    simp [R.ofCoeffs_add, add_mul, SkewPolynomial.coeff_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext j n
    simp [R.coeff_ofCoeffs_smul_mul, Finset.mul_sum]

omit [Fintype Q] in
lemma tr_apply (H N : ℕ) (T : P → Q → R k) (v : P → Fin H → L k) (j : Q) (n : Fin N) :
    tr H N T v j n = SkewPolynomial.coeff (∑ i, R.ofCoeffs H (v i) * T i j) n :=
  (map_sum (R.coeffHom (k := k) n) _ _).symm

omit [Fintype Q] in
lemma tr_eq_zero {H c : ℕ} {T : P → Q → R k} (hT : ∀ i j, R.DegLT c (T i j))
    {v : P → Fin H → L k} (h : tr H (H + c) T v = 0) (j : Q) :
    ∑ i, R.ofCoeffs H (v i) * T i j = 0 := by
  apply SkewPolynomial.ext
  intro n
  by_cases hn : n < H + c
  · have := congrFun (congrFun h j) ⟨n, hn⟩
    rwa [tr_apply] at this
  · change R.coeffHom n _ = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ ↦
      (R.ofCoeffs_degLT H (v i)).mul (hT i j) n (not_lt.1 hn)

omit [Fintype Q] in
/-- The rank of the truncated action is at least `ρ * H`. -/
theorem rankE_mul_le {c : ℕ} {T : P → Q → R k} (hT : ∀ i j, R.DegLT c (T i j)) (H : ℕ) :
    rankE T * H ≤ finrank (L k) (LinearMap.range (tr H (H + c) T)) := by
  classical
  obtain ⟨e, he, -⟩ := exists_rows (K := E k) (fun (i : P) (j : Q) ↦ ιE (T i j))
    (r := rankE T) rfl
  have hinj : Function.Injective e := fun x y h ↦ he.injective (by simp [h])
  let φ : (Fin (rankE T) → Fin H → L k) →ₗ[L k] (P → Fin H → L k) :=
    LinearMap.funLeft (L k) (Fin H → L k) id |>.comp
      (LinearMap.pi fun i ↦ ∑ x, if e x = i then LinearMap.proj x else 0)
  have hφ : ∀ v i, φ v i = ∑ x, if e x = i then v x else 0 := by
    intro v i
    simp only [φ, LinearMap.comp_apply, LinearMap.funLeft_apply, id, LinearMap.pi_apply,
      LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
  have hφe : ∀ v x, φ v (e x) = v x := by
    intro v x
    rw [hφ, Finset.sum_eq_single x] <;> simp +contextual [hinj.eq_iff]
  have hφ0 : ∀ v i, i ∉ Set.range e → φ v i = 0 := by
    intro v i hi
    rw [hφ]
    exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hi ⟨x, h⟩
  have key : Function.Injective ((tr H (H + c) T).comp φ) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have h1 : ∑ x, ιE (R.ofCoeffs H (v x)) • (fun j ↦ ιE (T (e x) j)) = 0 := by
      funext j
      have h2 := tr_eq_zero hT hv j
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
        Finset.sum_image hinj.injOn] at h2
      · have := congrArg ιE h2
        rw [map_sum, map_zero] at this
        rw [Finset.sum_apply]
        simpa [hφe] using this
      · intro i _ hi
        rw [hφ0 v i (by simpa using hi)]
        have : R.ofCoeffs H (0 : Fin H → L k) = 0 := by
          simp [R.ofCoeffs]
        rw [this, zero_mul]
    have h3 := Fintype.linearIndependent_iff.1 he _ h1
    funext x
    have := h3 x
    rw [← map_zero ιE] at this
    exact R.ofCoeffs_eq_zero (ιE_injective this)
  have h := LinearMap.finrank_range_of_inj key
  rw [Module.finrank_pi_fintype] at h
  simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  rw [← h]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

lemma exists_degLT_finite {ι : Type*} [Finite ι] (f : ι → R k) : ∃ d, ∀ i, R.DegLT d (f i) := by
  cases nonempty_fintype ι
  choose d hd using fun i ↦ R.exists_degLT (f i)
  exact ⟨Finset.univ.sup d, fun i ↦ (hd i).mono (Finset.le_sup (Finset.mem_univ i))⟩

/-- Dimensions of the range of a map and of its composition with a quotient map. -/
lemma finrank_range_le_add {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] [FiniteDimensional K V] [FiniteDimensional K V']
    (τ : V →ₗ[K] V') (W : Submodule K V') (Z : Submodule K V) (hZ : Z.map τ ≤ W) :
    finrank K (LinearMap.range τ) + finrank K Z ≤ finrank K W + finrank K V := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (W.mkQ.comp τ)
  have h2 : finrank K Z ≤ finrank K (LinearMap.ker (W.mkQ.comp τ)) := by
    refine Submodule.finrank_mono fun x hx ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact hZ (Submodule.mem_map_of_mem hx)
  have h3 := LinearMap.finrank_range_add_finrank_ker (W.mkQ.domRestrict (LinearMap.range τ))
  have h4 : LinearMap.range (W.mkQ.domRestrict (LinearMap.range τ))
      = LinearMap.range (W.mkQ.comp τ) := by
    ext y
    simp [LinearMap.mem_range]
  have h5 : finrank K (LinearMap.ker (W.mkQ.domRestrict (LinearMap.range τ))) ≤ finrank K W := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.codRestrict W ((LinearMap.range τ).subtype.comp (Submodule.subtype _))
        fun x ↦ ?_) fun x y hxy ↦ ?_
    · have := x.2
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at this
      exact this
    · exact Subtype.ext (Subtype.ext (congrArg (fun z : W ↦ (z : V')) hxy))
  rw [h4] at h3
  omega

/-- The rank of the truncated action is at most `ρ * H + C`. -/
theorem finrank_tr_le (T : P → Q → R k) : ∃ C d, ∀ H N, d ≤ H →
    finrank (L k) (LinearMap.range (tr H N T)) ≤ rankE T * H + C := by
  classical
  obtain ⟨e, he, hspan⟩ := exists_rows (K := E k) (fun (i : P) (j : Q) ↦ ιE (T i j))
    (r := rankE T) rfl
  have h1 : ∀ i, ∃ (q : R k) (r : Fin (rankE T) → R k), q ≠ 0 ∧
      ∀ j, q * T i j = ∑ s, r s * T (e s) j := by
    intro i
    have hi : (fun j ↦ ιE (T i j)) ∈ Submodule.span (E k) (Set.range fun i j ↦ ιE (T i j)) :=
      Submodule.subset_span ⟨i, rfl⟩
    rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hi
    obtain ⟨x, hx⟩ := hi
    obtain ⟨q, hq, h⟩ := exists_common_denominator Finset.univ x
    choose r hr using fun s ↦ h s (Finset.mem_univ s)
    refine ⟨q, r, hq, fun j ↦ ιE_injective ?_⟩
    have := congrFun hx j
    rw [Finset.sum_apply] at this
    rw [map_mul, ← this, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, ← hr s, mul_assoc]
    rfl
  choose q r hq hqr using h1
  obtain ⟨d₁, hd₁⟩ := exists_degLT_finite q
  obtain ⟨d₂, hd₂⟩ := exists_degLT_finite fun x : P × Fin (rankE T) ↦ r x.1 x.2
  set d := max d₁ d₂
  refine ⟨Fintype.card P * d, d, fun H N hH ↦ ?_⟩
  have hHd : H - d + d = H := Nat.sub_add_cancel hH
  have hdeg : ∀ (g : P → Fin (H - d) → L k) i, R.DegLT H (R.ofCoeffs _ (g i) * q i) := by
    intro g i
    have := (R.ofCoeffs_degLT _ (g i)).mul ((hd₁ i).mono (le_max_left d₁ d₂))
    rwa [hHd] at this
  let μ : (P → Fin (H - d) → L k) →ₗ[L k] (P → Fin H → L k) :=
    { toFun := fun g i l ↦ SkewPolynomial.coeff (R.ofCoeffs _ (g i) * q i) l
      map_add' := fun g g' ↦ by
        funext i l
        simp [R.ofCoeffs_add, add_mul, SkewPolynomial.coeff_add]
      map_smul' := fun c g ↦ by
        funext i l
        simp [R.coeff_ofCoeffs_smul_mul] }
  have hμ : ∀ g i, R.ofCoeffs H (μ g i) = R.ofCoeffs _ (g i) * q i :=
    fun g i ↦ R.ofCoeffs_coeff (hdeg g i)
  have hμinj : Function.Injective μ := by
    refine (injective_iff_map_eq_zero μ).2 fun g hg ↦ ?_
    funext i
    have h := hμ g i
    rw [hg] at h
    have h0 : R.ofCoeffs H ((0 : P → Fin H → L k) i) = 0 := by simp [R.ofCoeffs]
    rw [h0] at h
    exact R.ofCoeffs_eq_zero ((mul_eq_zero.1 h.symm).resolve_right (hq i))
  let W := LinearMap.range (tr H N fun s j ↦ T (e s) j)
  have hW : finrank (L k) W ≤ rankE T * H := by
    refine (LinearMap.finrank_range_le _).trans_eq ?_
    simp [Module.finrank_pi_fintype]
  have key := finrank_range_le_add (tr H N T) W (LinearMap.range μ) (by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    set w : Fin (rankE T) → R k := fun s ↦ ∑ i, R.ofCoeffs _ (g i) * r i s
    have hw : ∀ s, R.DegLT H (w s) := by
      intro s n hn
      change R.coeffHom n _ = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have := (R.ofCoeffs_degLT _ (g i)).mul ((hd₂ (i, s)).mono (le_max_right d₁ d₂))
      rw [hHd] at this
      exact this n hn
    refine ⟨fun s l ↦ SkewPolynomial.coeff (w s) l, ?_⟩
    funext j n
    rw [tr_apply, tr_apply]
    congr 1
    simp_rw [hμ, mul_assoc, hqr, R.ofCoeffs_coeff (hw _), w, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc])
  rw [LinearMap.finrank_range_of_inj hμinj] at key
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] at key
  have : Fintype.card P * H = Fintype.card P * (H - d) + Fintype.card P * d := by
    rw [← mul_add, hHd]
  omega

/-- A linear map given by a matrix has the rank of the matrix. -/
lemma finrank_range_eq_rank {K A B C D : Type*} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] (f : (A → B → K) →ₗ[K] (C → D → K)) (N : Matrix (A × B) (C × D) K)
    (hf : ∀ v c d, f v c d = ∑ a, ∑ b, v a b * N (a, b) (c, d)) :
    finrank K (LinearMap.range f) = N.rank := by
  classical
  rw [Matrix.rank_eq_finrank_span_row, ← range_vecMulLinear]
  have h : (LinearEquiv.curry K K C D).symm.toLinearMap.comp f
      = N.vecMulLinear.comp (LinearEquiv.curry K K A B).symm.toLinearMap := by
    apply LinearMap.ext
    intro v
    funext ⟨c, d⟩
    change f v c d = ∑ x : A × B, v x.1 x.2 * N x (c, d)
    rw [hf, Fintype.sum_prod_type]
  have h1 := congrArg LinearMap.range h
  rw [LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top] at h1
  rw [← h1]
  exact (LinearEquiv.finrank_map_eq _ _).symm

lemma mul_rank_le_rank_blockDiagonal {K A B : Type*} [Field K] [Fintype A] [Fintype B]
    (N : Matrix A B K) (m : ℕ) :
    m * N.rank ≤ (Matrix.blockDiagonal fun _ : Fin m ↦ N).rank := by
  classical
  obtain ⟨e, he, -⟩ := exists_rows (K := K) N.row N.rank_eq_finrank_span_row.symm
  have hind : LinearIndependent K fun x : Fin N.rank × Fin m ↦
      (Matrix.blockDiagonal fun _ : Fin m ↦ N).row (e x.1, x.2) := by
    refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
    rintro ⟨s, μ⟩
    refine Fintype.linearIndependent_iff.1 he (fun s ↦ g (s, μ)) ?_ s
    funext y
    have := congrFun hg (y, μ)
    rw [Finset.sum_apply, Fintype.sum_prod_type] at this
    rw [Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun s _ ↦ ?_) this
    rw [Finset.sum_eq_single μ]
    · simp only [Matrix.blockDiagonal_apply, Matrix.row, Pi.smul_apply, ite_true]
      rfl
    · intro ν _ hν
      simp [Matrix.blockDiagonal_apply, Matrix.row, hν]
    · simp
  rw [Matrix.rank_eq_finrank_span_row (Matrix.blockDiagonal _)]
  have h1 := finrank_span_eq_card hind
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
  rw [mul_comm, ← h1]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨x, rfl⟩
  exact ⟨_, rfl⟩

end Truncation

section Blowup

variable {P Q : Type} [Fintype P] [Fintype Q] (b : ℕ) (M : ℕ → P → Q → k)

/-- Constants as skew polynomials. -/
noncomputable def cst (c : k) : R k := SkewPolynomial.C (algebraMap k (L k) c)

lemma ιE_cst (c : k) : ιE (cst c) = algebraMap k (E k) c := ιE_algebraMap c

lemma coeff_mul_cst (f : R k) (c : k) (n : ℕ) :
    SkewPolynomial.coeff (f * cst c) n = SkewPolynomial.coeff f n * algebraMap k (L k) c := by
  rw [R.coeff_mul, Finset.sum_eq_single (n, 0)]
  · simp [cst, SkewPolynomial.coeff_C, σ_iterate_algebraMap]
  · rintro ⟨x, y⟩ hxy hne
    rw [Finset.mem_antidiagonal] at hxy
    simp only at hxy ⊢
    rw [cst, SkewPolynomial.coeff_C, ite_eq_right, iterate_map_zero, mul_zero]
    rintro rfl
    exact hne (by simpa using hxy)
  · simp

/-- The matrix `∑ a, C a ⊗ M a` over the field `L k`. -/
noncomputable def blowL {κ κ' : Type*} (C : κ → κ' → ℕ → L k) : Matrix (κ × P) (κ' × Q) (L k) :=
  fun x y ↦ ∑ a ∈ Finset.range b, C x.1 y.1 a * algebraMap k (L k) (M a x.2 y.2)

/-- The matrix `∑ a, c a ⊗ M a` over the skew polynomial ring. -/
noncomputable def blowR {κ κ' : Type*} (c : κ → κ' → ℕ → R k) : κ × P → κ' × Q → R k :=
  fun x y ↦ ∑ a ∈ Finset.range b, c x.1 y.1 a * cst (M a x.2 y.2)

/-- The linear matrix `∑ a, z a * M a` over the skew polynomial ring. -/
noncomputable def lin (z : ℕ → R k) : P → Q → R k :=
  fun i j ↦ ∑ a ∈ Finset.range b, z a * cst (M a i j)

/-- Generic coefficients of degree less than `J`. -/
noncomputable def gen (J a : ℕ) : R k := R.ofCoeffs J fun j ↦ t k a j 0

/-- The matrix of the truncated action of the generic linear matrix, over the polynomial ring. -/
noncomputable def genPol (H J : ℕ) : Matrix (P × Fin H) (Q × Fin (H + J)) (Pol k) :=
  fun x y ↦ if (x.2 : ℕ) ≤ y.2 ∧ (y.2 : ℕ) - x.2 < J then
    ∑ a ∈ Finset.range b, MvPolynomial.X (a, (y.2 : ℕ) - x.2, (x.2 : ℕ)) *
      MvPolynomial.C (M a x.1 y.1) else 0

lemma sum_antidiagonal_ofCoeffs (H : ℕ) (v : Fin H → L k) (n : ℕ) (g : ℕ → ℕ → L k) :
    ∑ x ∈ Finset.antidiagonal n, SkewPolynomial.coeff (R.ofCoeffs H v) x.1 * g x.1 x.2
      = ∑ l : Fin H, v l * if (l : ℕ) ≤ n then g l (n - l) else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let G : ℕ → L k := fun l ↦ if h : l < H then v ⟨l, h⟩ else 0
  have h1 : ∀ l : Fin H, v l * (if (l : ℕ) ≤ n then g l (n - l) else 0)
      = G l * if (l : ℕ) ≤ n then g l (n - l) else 0 := by
    intro l
    simp [G]
  rw [Finset.sum_congr rfl fun l _ ↦ h1 l,
    Fin.sum_univ_eq_sum_range fun l ↦ G l * if l ≤ n then g l (n - l) else 0]
  simp only [R.coeff_ofCoeffs]
  change ∑ l ∈ Finset.range (n + 1), G l * g l (n - l) = _
  have h2 : ∀ l ∈ Finset.range (n + 1),
      G l * g l (n - l) = G l * if l ≤ n then g l (n - l) else 0 := by
    intro l hl
    rw [ite_eq_left (Finset.mem_range_succ_iff.1 hl)]
  rw [Finset.sum_congr rfl h2]
  rw [Finset.sum_subset (Finset.range_mono (le_max_left (n + 1) H)),
    ← Finset.sum_subset (Finset.range_mono (le_max_right (n + 1) H))]
  · intro l _ hl
    rw [Finset.mem_range] at hl
    simp [G, hl]
  · intro l _ hl
    rw [Finset.mem_range] at hl
    rw [ite_eq_right (by omega), mul_zero]

lemma σ_iterate_sum {ι : Type*} (s : Finset ι) (f : ι → L k) (n : ℕ) :
    (σ k)^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, (σ k)^[n] (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

/-- The matrix over `L k` of the truncated action of `T`. -/
noncomputable def trMat (H N : ℕ) (T : P → Q → R k) : Matrix (P × Fin H) (Q × Fin N) (L k) :=
  fun x y ↦ if (x.2 : ℕ) ≤ y.2 then
    (σ k)^[x.2] (SkewPolynomial.coeff (T x.1 y.1) (y.2 - x.2)) else 0

lemma finrank_range_tr (H N : ℕ) (T : P → Q → R k) :
    finrank (L k) (LinearMap.range (tr H N T)) = (trMat H N T).rank := by
  apply finrank_range_eq_rank
  intro v j n
  change ∑ i, SkewPolynomial.coeff (R.ofCoeffs H (v i) * T i j) n = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [R.coeff_mul, sum_antidiagonal_ofCoeffs H (v i) n
    fun x y ↦ (σ k)^[x] (SkewPolynomial.coeff (T i j) y)]
  rfl

lemma coeff_gen (J a n : ℕ) :
    SkewPolynomial.coeff (gen (k := k) J a) n = if n < J then t k a n 0 else 0 := by
  rw [gen, R.coeff_ofCoeffs]
  split_ifs <;> rfl

lemma coeff_sum_mul_cst (c : ℕ → R k) (e : ℕ → k) (n : ℕ) :
    SkewPolynomial.coeff (∑ a ∈ Finset.range b, c a * cst (e a)) n
      = ∑ a ∈ Finset.range b, SkewPolynomial.coeff (c a) n * algebraMap k (L k) (e a) := by
  have h2 := map_sum (R.coeffHom (k := k) n) (fun a ↦ c a * cst (e a)) (Finset.range b)
  exact h2.trans (Finset.sum_congr rfl fun a _ ↦ coeff_mul_cst _ _ _)

omit [Fintype P] [Fintype Q] in
lemma trMat_gen (H J : ℕ) :
    trMat H (H + J) (lin b M (gen J)) = (genPol b M H J).map (algebraMap (Pol k) (L k)) := by
  funext x y
  simp only [Matrix.map_apply, genPol, trMat]
  by_cases h1 : (x.2 : ℕ) ≤ y.2
  · rw [ite_eq_left h1, lin, coeff_sum_mul_cst, σ_iterate_sum]
    split_ifs with h2
    · rw [map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [coeff_gen, ite_eq_left h2.2, iterate_map_mul, σ_iterate_t, σ_iterate_algebraMap,
        zero_add, map_mul, t]
      congr 1
    · rw [map_zero]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [coeff_gen, ite_eq_right (by tauto), zero_mul, iterate_map_zero]
  · rw [ite_eq_right h1, ite_eq_right (by tauto), map_zero]

/-- The rank of a blow-up over `L k` is bounded by the generic rank over `E k`. -/
theorem rank_blowL_le {r : ℕ} (hr : ∀ J, rankE (lin b M (gen J)) ≤ r) (K : ℕ)
    (C : Fin K → Fin K → ℕ → L k) : (blowL b M C).rank ≤ r * K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine (Matrix.rank_le_card_height _).trans ?_
    simp
  obtain ⟨C₀, d, hd⟩ := finrank_tr_le (lin b M (gen (2 * K)))
  by_contra! hlt
  set m := max (C₀ + 1) d
  have hm : d ≤ m * K := (le_max_right (C₀ + 1) d).trans (Nat.le_mul_of_pos_right m hK)
  have h1 := hd (m * K) (m * K + 2 * K) hm
  rw [finrank_range_tr, trMat_gen] at h1
  let θ : ℕ × ℕ × ℕ → L k := fun x ↦
    if (x.2.2 + x.2.1) / K = x.2.2 / K + 1 then
      C ⟨x.2.2 % K, Nat.mod_lt _ hK⟩ ⟨(x.2.2 + x.2.1) % K, Nat.mod_lt _ hK⟩ x.1 else 0
  let f : Pol k →+* L k := MvPolynomial.eval₂Hom (algebraMap k (L k)) θ
  have h2 := rank_map_le_of_injective (genPol b M (m * K) (2 * K)) f _ (algebraMap_inj k)
  have h3 := mul_rank_le_rank_blockDiagonal (blowL b M C) m
  have hrow : ∀ (x : Fin K) (μ : Fin m), (μ : ℕ) * K + x < m * K := by
    intro x μ
    have : ((μ : ℕ) + 1) * K ≤ m * K := Nat.mul_le_mul_right K μ.2
    have := x.2
    rw [add_mul] at *
    omega
  have hcol : ∀ (x : Fin K) (μ : Fin m), ((μ : ℕ) + 1) * K + x < m * K + 2 * K := by
    intro x μ
    have := hrow x μ
    rw [add_mul]
    omega
  have h4 : (Matrix.blockDiagonal fun _ : Fin m ↦ blowL b M C)
      = ((genPol b M (m * K) (2 * K)).map f).submatrix
          (fun x ↦ (x.1.2, ⟨x.2 * K + x.1.1, hrow _ _⟩))
          (fun y ↦ (y.1.2, ⟨(y.2 + 1) * K + y.1.1, hcol _ _⟩)) := by
    funext ⟨⟨x, i⟩, μ⟩ ⟨⟨y, j⟩, ν⟩
    have hx := x.2
    have hy := y.2
    have e1 : ((μ : ℕ) * K + x) / K = μ := by
      rw [mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt hx, add_zero]
    have e2 : (((ν : ℕ) + 1) * K + y) / K = ν + 1 := by
      rw [mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt hy, add_zero]
    have e3 : ((μ : ℕ) * K + x) % K = x := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    have e4 : (((ν : ℕ) + 1) * K + y) % K = y := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
    rw [Matrix.blockDiagonal_apply, Matrix.submatrix_apply, Matrix.map_apply, genPol]
    simp only
    by_cases hμ : μ = ν
    · subst hμ
      have hle : (μ : ℕ) * K + x ≤ (μ + 1) * K + y := by rw [add_mul]; omega
      rw [ite_eq_left rfl, ite_eq_left ⟨hle, by rw [add_mul]; omega⟩, blowL, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [f, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
        MvPolynomial.eval₂_C, θ]
      rw [Nat.add_sub_cancel' hle, e1, e2, ite_eq_left rfl]
      simp only [e3, e4]
    · rw [ite_eq_right hμ]
      split_ifs with h
      · rw [map_sum]
        refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
        simp only [f, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
          MvPolynomial.eval₂_C, θ]
        rw [Nat.add_sub_cancel' h.1, e1, e2, ite_eq_right, zero_mul]
        intro h'
        exact hμ (Fin.ext (by omega))
      · rw [map_zero]
  rw [h4] at h3
  have h5 := h3.trans ((Matrix.rank_submatrix_le _ _ _).trans (h2.trans h1))
  have h6 : rankE (lin b M (gen (2 * K))) * (m * K) ≤ r * (m * K) := Nat.mul_le_mul_right _ (hr _)
  have h7 : m * (r * K + 1) ≤ m * (blowL b M C).rank := Nat.mul_le_mul_left _ hlt
  have h8 : m * (r * K + 1) = r * (m * K) + m := by ring
  have h9 : C₀ + 1 ≤ m := le_max_left _ _
  omega

/-- The rank of a blow-up over the skew polynomial ring is bounded by the generic rank. -/
theorem rankE_blowR_le {r : ℕ} (hr : ∀ J, rankE (lin b M (gen J)) ≤ r) (d : ℕ)
    (c : Fin d → Fin d → ℕ → R k) : rankE (blowR b M c) ≤ r * d := by
  obtain ⟨c₀, hc₀⟩ := exists_degLT_finite fun x : (Fin d × P) × (Fin d × Q) ↦ blowR b M c x.1 x.2
  have key : ∀ H, rankE (blowR b M c) * H ≤ r * d * (H + c₀) := by
    intro H
    refine (rankE_mul_le (fun i j ↦ hc₀ (i, j)) H).trans ?_
    rw [finrank_range_tr]
    let e : Fin d × Fin (H + c₀) ≃ Fin (d * (H + c₀)) := finProdFinEquiv
    let C : Fin (d * (H + c₀)) → Fin (d * (H + c₀)) → ℕ → L k := fun x y a ↦
      if ((e.symm x).2 : ℕ) ≤ (e.symm y).2 then (σ k)^[(e.symm x).2]
        (SkewPolynomial.coeff (c (e.symm x).1 (e.symm y).1 a)
          ((e.symm y).2 - (e.symm x).2)) else 0
    have h1 : trMat H (H + c₀) (blowR b M c) = (blowL b M C).submatrix
        (fun x ↦ (e (x.1.1, Fin.castLE (Nat.le_add_right H c₀) x.2), x.1.2))
        (fun y ↦ (e (y.1.1, y.2), y.1.2)) := by
      funext ⟨⟨x, i⟩, h⟩ ⟨⟨y, j⟩, h'⟩
      simp only [trMat, Matrix.submatrix_apply, blowL, blowR, C, Equiv.symm_apply_apply,
        Fin.val_castLE]
      split_ifs
      · rw [coeff_sum_mul_cst, σ_iterate_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [iterate_map_mul, σ_iterate_algebraMap]
      · simp
    rw [h1, mul_assoc]
    exact (Matrix.rank_submatrix_le _ _ _).trans (rank_blowL_le b M hr _ C)
  by_contra! hlt
  have h1 := key (r * d * c₀ + 1)
  have h2 : (r * d + 1) * (r * d * c₀ + 1) ≤ rankE (blowR b M c) * (r * d * c₀ + 1) :=
    Nat.mul_le_mul_right _ hlt
  nlinarith

end Blowup

end GorensteinHilbertMinima
