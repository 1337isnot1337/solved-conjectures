import Conjectures.ZanelloLevelFirstHalf.Gorenstein
import Conjectures.ZanelloLevelInterval.BaseChange
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Level algebras in three variables

The result for Gorenstein algebras extends to every field, because the dimensions are ranks of
matrices. A level algebra embeds in a finite sum of Gorenstein algebras, which gives the result for
all level algebras.
-/

namespace ZanelloLevelFirstHalf

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Fun con con_apply con_mul con_comm Pol Form con_mem form_eq_zero
  pol_eq_span ext ext_monomial ev ev_apply finrank_map_ev finrank_span_algebraMap form_ext
  monomial_apply_form gradedPiece hilbertFunction IsLevelAlgebra dualForms ann mem_ann_dualForms)

variable {K : Type*} [Field K]

section BaseChange

variable {σ : Type*} (L : Type*) [Field L] [Algebra K L]

theorem ext_map (F : Fun σ K) (g : MvPolynomial σ K) :
    ext L F (map (algebraMap K L) g) = algebraMap K L (F g) := by
  rw [g.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : F (monomial d (g.coeff d)) = g.coeff d * F (monomial d 1) := by
    rw [← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have h2 : ext L F (monomial d (algebraMap K L (g.coeff d))) =
      algebraMap K L (g.coeff d) * algebraMap K L (F (monomial d 1)) := by
    rw [← ext_monomial, ← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [map_monomial, h1, h2, map_mul]

theorem ext_mem {F : Fun σ K} {e : ℕ} (hF : F ∈ Form σ K e) : ext L F ∈ Form σ L e :=
  monomial_apply_form fun d hd => by
    rw [ext_monomial, hF _ hd _ (isHomogeneous_monomial 1 rfl), map_zero]

theorem finite_exponents [Finite σ] (j : ℕ) : Finite {d : σ →₀ ℕ // d.degree = j} := by
  have := Fintype.ofFinite σ
  classical
  refine Set.Finite.subset (Finset.finite_toSet
    (Finset.finsuppAntidiag (Finset.univ : Finset σ) j)) fun d hd => ?_
  have hd' : d.degree = j := hd
  simpa [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum] using hd'

/-- The dimension of a space of contractions does not change under extension of the field. -/
theorem finrank_contractions_ext [Finite σ] {F : Fun σ K} {a j e : ℕ} (hF : F ∈ Form σ K e)
    (h : a + j = e) {ι : Type*} (v : ι → MvPolynomial σ K) (hv : ∀ i, v i ∈ Pol σ K a) :
    finrank L ((span L (Set.range fun i => map (algebraMap K L) (v i))).map
      (con.flip (ext L F))) = finrank K ((span K (Set.range v)).map (con.flip F)) := by
  have := finite_exponents (σ := σ) j
  have h1 : (span L (Set.range fun i => map (algebraMap K L) (v i))).map
      (con.flip (ext L F)) ≤ Form σ L j := by
    rw [map_span, span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact con_mem (ext_mem L hF) (IsHomogeneous.map (hv i) _) h
  have h2 : (span K (Set.range v)).map (con.flip F) ≤ Form σ K j := by
    rw [map_span, span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact con_mem hF (hv i) h
  have h3 : ∀ i, ev j (con (map (algebraMap K L) (v i)) (ext L F)) =
      algebraMap K L ∘ ev j (con (v i) F) := by
    intro i
    refine _root_.funext fun d => ?_
    have h4 : (monomial d.1 1 : MvPolynomial σ L) = map (algebraMap K L) (monomial d.1 1) := by
      rw [map_monomial, RingHom.map_one]
    rw [ev_apply, con_apply, h4, ← map_mul, ext_map, Function.comp_apply, ev_apply, con_apply]
  have h5 : ((span L (Set.range fun i => map (algebraMap K L) (v i))).map
      (con.flip (ext L F))).map (ev j) =
        span L (Set.range fun i => algebraMap K L ∘ ev j (con (v i) F)) := by
    rw [map_span, map_span, ← Set.range_comp, ← Set.range_comp, ← _root_.funext h3]
    rfl
  have h6 : ((span K (Set.range v)).map (con.flip F)).map (ev j) =
      span K (Set.range fun i => ev j (con (v i) F)) := by
    rw [map_span, map_span, ← Set.range_comp, ← Set.range_comp]
    rfl
  rw [← finrank_map_ev h1, ← finrank_map_ev h2, h5, h6]
  exact finrank_span_algebraMap L _

theorem pol_mul_span {ι : Type*} (t : ℕ) (v : ι → MvPolynomial σ K) :
    Pol σ K t * span K (Set.range v) =
      span K (Set.range fun x : {d : σ →₀ ℕ // d.degree = t} × ι => monomial x.1.1 1 * v x.2) := by
  rw [pol_eq_span, span_mul_span]
  congr 1
  exact Set.image2_range _ _ _

end BaseChange

/-- The claim for `F` follows from the claim over a larger field. -/
theorem expands_of_ext {σ : Type*} [Finite σ] (L : Type*) [Field L] [Algebra K L] {e i t : ℕ}
    {F : Fun σ K} (hF : F ∈ Form σ K e) (h : i + t ≤ e)
    (hL : Expands con (Pol σ L t) ((Pol σ L i).map (con.flip (ext L F)))) :
    Expands con (Pol σ K t) ((Pol σ K i).map (con.flip F)) := by
  rw [expands_con_iff] at hL ⊢
  intro U hU
  have h1 := hL (span L (Set.range fun u : U => map (algebraMap K L) u.1)) (by
      rw [span_le]
      rintro _ ⟨u, rfl⟩
      exact IsHomogeneous.map (hU u.2) _)
  have h2 := finrank_contractions_ext L hF (show i + (e - i) = e by omega)
    (fun u : U => u.1) fun u => hU u.2
  have h3 := finrank_contractions_ext L hF (show t + i + (e - (t + i)) = e by omega)
    (fun x : {d : σ →₀ ℕ // d.degree = t} × U => monomial x.1.1 1 * x.2.1)
    fun x => mul_mem_pol (isHomogeneous_monomial 1 x.1.2) (hU x.2.2)
  have h4 : span K (Set.range fun u : U => u.1) = U := by simp
  have h5 : ∀ x : {d : σ →₀ ℕ // d.degree = t} × U,
      map (algebraMap K L) (monomial x.1.1 1 * x.2.1) =
        monomial x.1.1 1 * map (algebraMap K L) x.2.1 := fun x => by
    rw [map_mul, map_monomial, RingHom.map_one]
  rw [← pol_mul_span, h4, _root_.funext h5] at h3
  rw [h4] at h2
  rw [h2, pol_mul_span] at h1
  exact h1.trans_eq h3

/-- **Theorem 1 for Gorenstein algebras** over every field. -/
theorem expands_gorenstein_field {e i t : ℕ} {F : Fun (Fin 3) K} (hF : F ∈ Form (Fin 3) K e)
    (h : 2 * i + t ≤ e) :
    Expands con (Pol (Fin 3) K t) ((Pol (Fin 3) K i).map (con.flip F)) := by
  have : Infinite (FractionRing (Polynomial K)) :=
    Infinite.of_injective _ (IsFractionRing.injective (Polynomial K) _)
  exact expands_of_ext (FractionRing (Polynomial K)) hF (by omega)
    (expands_gorenstein i e _ (ext_mem _ hF) t h)

/-- Multiplication of the elements of the quotient by polynomials. -/
noncomputable def quoMul {σ : Type*} (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial σ K →ₗ[K] (MvPolynomial σ K ⧸ I) →ₗ[K] (MvPolynomial σ K ⧸ I) :=
  LinearMap.mul K _ ∘ₗ (Ideal.Quotient.mkₐ K I).toLinearMap

theorem map₂_quoMul {σ : Type*} (I : Ideal (MvPolynomial σ K)) (t : ℕ)
    (U : Submodule K (MvPolynomial σ K ⧸ I)) :
    map₂ (quoMul I) (Pol σ K t) U = gradedPiece I t * U := by
  rw [mul_eq_map₂, gradedPiece, map₂_map_left]
  rfl

/-- The graded pieces multiply as in the polynomial ring. -/
theorem gradedPiece_mul {σ : Type*} (I : Ideal (MvPolynomial σ K)) (a b : ℕ) :
    gradedPiece I a * gradedPiece I b = gradedPiece I (a + b) := by
  have h := pol_mul_pol (σ := σ) (K := K) a b
  change _ = (Pol σ K (a + b)).map _
  rw [← h]
  exact (Submodule.map_mul _ _ (Ideal.Quotient.mkₐ K I)).symm

/-- **Theorem 1.** In a level algebra of socle degree `e` in three variables, multiplication by the
piece of degree `t` does not lower the dimension of a subspace of the piece of degree `i` if
`2 * i + t ≤ e`. -/
theorem finrank_le_finrank_mul {I : Ideal (MvPolynomial (Fin 3) K)} {e : ℕ}
    (hI : IsLevelAlgebra I e) {i t : ℕ} (h : 2 * i + t ≤ e)
    {U : Submodule K (MvPolynomial (Fin 3) K ⧸ I)} (hU : U ≤ gradedPiece I i) :
    finrank K U ≤ finrank K ↥(gradedPiece I t * U) := by
  have : FiniteDimensional K (Form (Fin 3) K e) := by
    have := finite_exponents (σ := Fin 3) e
    refine Module.Finite.of_injective ((ev e).domRestrict (Form (Fin 3) K e)) ?_
    rw [injective_iff_map_eq_zero]
    exact fun F hF => Subtype.ext (form_ext F.2 fun d hd => congrFun hF ⟨d, hd⟩)
  have : FiniteDimensional K (dualForms I e) := finiteDimensional_of_le inf_le_left
  have : FiniteDimensional K (gradedPiece I i) := inferInstanceAs
    (FiniteDimensional K ((Pol (Fin 3) K i).map (Ideal.Quotient.mkₐ K I).toLinearMap))
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule K (dualForms I e)).FG)
  have hker : ∀ F : dualForms I e, I.restrictScalars K ≤ LinearMap.ker (con.flip F.1) :=
    fun F g hg => LinearMap.ext fun u =>
      (mem_dualAnnihilator _).1 F.2.2 _ (I.mul_mem_right u hg)
  let φ : dualForms I e → (MvPolynomial (Fin 3) K ⧸ I) →ₗ[K] Fun (Fin 3) K :=
    fun F => (I.restrictScalars K).liftQ (con.flip F.1) (hker F)
  have hφ : ∀ F g, φ F (Ideal.Quotient.mk I g) = con g F.1 := fun F g => rfl
  have hmain : Expands (quoMul I) (Pol (Fin 3) K t) (gradedPiece I i) := by
    refine expands_of_family s (β' := con) φ (fun F p u => ?_) (fun F _ => ?_) fun u hu h0 => ?_
    · obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective u
      change φ F (Ideal.Quotient.mk I p * Ideal.Quotient.mk I g) = _
      rw [← map_mul, hφ, hφ, con_mul]
    · have h1 : (gradedPiece I i).map (φ F) = (Pol (Fin 3) K i).map (con.flip F.1) := by
        rw [gradedPiece, ← map_comp]
        rfl
      rw [h1]
      exact expands_gorenstein_field F.2.1 h
    · obtain ⟨g, hg, rfl⟩ := hu
      refine Ideal.Quotient.eq_zero_iff_mem.2
        (mem_ann_dualForms hI (e - i) i (by omega) g hg fun F hF => ?_)
      have h1 : (⊤ : Submodule K (dualForms I e)) ≤
          LinearMap.ker (con g ∘ₗ (dualForms I e).subtype) := by
        rw [← hs, span_le]
        exact fun F hF => h0 F hF
      exact h1 (mem_top (x := ⟨F, hF⟩))
  rw [← map₂_quoMul]
  exact hmain U hU

/-- **Theorem 2, first part.** The Hilbert function of a level algebra of socle degree `e` in three
variables satisfies `h_i ≤ h_j` for `i ≤ j ≤ e - i`. -/
theorem hilbertFunction_le {I : Ideal (MvPolynomial (Fin 3) K)} {e : ℕ}
    (hI : IsLevelAlgebra I e) {i j : ℕ} (hij : i ≤ j) (hje : i + j ≤ e) :
    hilbertFunction I i ≤ hilbertFunction I j := by
  have h := finrank_le_finrank_mul hI (i := i) (t := j - i) (by omega) le_rfl
  rwa [gradedPiece_mul, Nat.sub_add_cancel hij] at h

end ZanelloLevelFirstHalf
