import Conjectures.ZanelloLevelInterval.InverseSystem
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Extension of the ground field

The dimensions of the spaces of contractions are ranks of matrices, so a space of forms can be
extended to a larger field with the same Hilbert function.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K] {σ : Type*}

/-- The span of a family of vectors keeps its dimension under extension of the field. -/
theorem finrank_span_algebraMap {ι κ : Type*} [Finite κ] (L : Type*) [Field L] [Algebra K L]
    (v : ι → κ → K) :
    finrank L (Submodule.span L (Set.range fun i => algebraMap K L ∘ v i)) =
      finrank K (Submodule.span K (Set.range v)) := by
  obtain ⟨μ, a, -, hsp, hli⟩ := exists_linearIndependent' K v
  have := hli.finite_of_isNoetherian
  have := Fintype.ofFinite μ
  have hli' : LinearIndependent L fun i => algebraMap K L ∘ v (a i) :=
    linearIndependent_algebraMap_comp_iff.2 hli
  have hsp' : Submodule.span L (Set.range fun i => algebraMap K L ∘ v i) =
      Submodule.span L (Set.range fun i => algebraMap K L ∘ v (a i)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hi : v i ∈ Submodule.span K (Set.range (v ∘ a)) := by
        rw [hsp]; exact Submodule.subset_span ⟨i, rfl⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hi
      refine (Submodule.mem_span_range_iff_exists_fun L).2 ⟨fun j => algebraMap K L (c j), ?_⟩
      ext x
      simp [← hc, Algebra.smul_def]
    · refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨a i, rfl⟩
  rw [hsp', finrank_span_eq_card hli', ← hsp, finrank_span_eq_card hli]

/-- The values of a functional on the monomials of degree `j`. -/
noncomputable def ev (j : ℕ) : Fun σ K →ₗ[K] ({d : σ →₀ ℕ // d.degree = j} → K) :=
  LinearMap.pi fun d => Module.Dual.eval K _ (monomial d.1 1)

@[simp] theorem ev_apply (j : ℕ) (F : Fun σ K) (d : {d : σ →₀ ℕ // d.degree = j}) :
    ev j F d = F (monomial d.1 1) := rfl

theorem pol_eq_span (j : ℕ) : Pol σ K j =
    Submodule.span K (Set.range fun d : {d : σ →₀ ℕ // d.degree = j} => monomial d.1 (1 : K)) := by
  classical
  apply le_antisymm
  · intro u hu
    rw [u.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hd' : d.degree = j := by
      by_contra h
      exact (mem_support_iff.1 hd) (IsHomogeneous.coeff_eq_zero hu h)
    have : monomial d (u.coeff d) = u.coeff d • monomial d (1 : K) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d, hd'⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨d, rfl⟩
    exact isHomogeneous_monomial 1 d.2

theorem form_ext {j : ℕ} {F : Fun σ K} (hF : F ∈ Form σ K j)
    (h : ∀ d : σ →₀ ℕ, d.degree = j → F (monomial d 1) = 0) : F = 0 := by
  refine form_eq_zero hF fun g hg => ?_
  have : Pol σ K j ≤ LinearMap.ker F := by
    rw [pol_eq_span, Submodule.span_le]
    rintro _ ⟨d, rfl⟩
    exact h d.1 d.2
  exact this hg

theorem finrank_map_ev {j : ℕ} {W : Submodule K (Fun σ K)} (hW : W ≤ Form σ K j) :
    finrank K (W.map (ev j)) = finrank K W := by
  have hi : Function.Injective ((ev j).domRestrict W) := by
    rw [injective_iff_map_eq_zero]
    exact fun F hF => Subtype.ext (form_ext (hW F.2) fun d hd => congrFun hF ⟨d, hd⟩)
  rw [← LinearMap.finrank_range_of_inj hi, LinearMap.range_domRestrict]

/-- Contractions of a spanned space are spanned by contractions by monomials. -/
theorem der_span {ι : Type*} (F : ι → Fun σ K) (m : ℕ) :
    Der m (Submodule.span K (Set.range F)) =
      Submodule.span K (Set.range fun x : {d : σ →₀ ℕ // d.degree = m} × ι =>
        con (monomial x.1.1 1) (F x.2)) := by
  rw [Der, pol_eq_span, Submodule.map₂_span_span, Set.image2_range]

theorem monomial_apply_form {j : ℕ} {F : Fun σ K}
    (h : ∀ d : σ →₀ ℕ, d.degree ≠ j → F (monomial d 1) = 0) : F ∈ Form σ K j := by
  intro i hi g hg
  have : Pol σ K i ≤ LinearMap.ker F := by
    rw [pol_eq_span, Submodule.span_le]
    rintro _ ⟨d, rfl⟩
    exact h d.1 (d.2.trans_ne hi)
  exact this hg

/-- Extension of a functional to a larger field, with the same values on monomials. -/
noncomputable def ext (L : Type*) [Field L] [Algebra K L] (F : Fun σ K) : Fun σ L :=
  (basisMonomials σ L).constr L fun d => algebraMap K L (F (monomial d 1))

theorem ext_monomial (L : Type*) [Field L] [Algebra K L] (F : Fun σ K) (d : σ →₀ ℕ) :
    ext L F (monomial d 1) = algebraMap K L (F (monomial d 1)) := by
  have := (basisMonomials σ L).constr_basis L (fun d => algebraMap K L (F (monomial d 1))) d
  rwa [coe_basisMonomials] at this

/-- A system of forms extends to every larger field. -/
theorem IsSystem.exists_baseChange [Finite σ] {W : Submodule K (Fun σ K)} {e : ℕ} {h : ℕ → ℕ}
    (hW : IsSystem W e h) (L : Type*) [Field L] [Algebra K L] :
    ∃ W' : Submodule L (Fun σ L), IsSystem W' e h := by
  let F : W → Fun σ K := fun F => F.1
  have hWF : W = Submodule.span K (Set.range F) := by simp [F]
  let W' := Submodule.span L (Set.range fun i => ext L (F i))
  have hform : W' ≤ Form σ L e := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine monomial_apply_form fun d hd => ?_
    rw [ext_monomial, hW.le_form i.2 _ hd _ (isHomogeneous_monomial 1 rfl), map_zero]
  have hdim : ∀ m j, m + j = e → finrank L (Der m W') = finrank K (Der m W) := by
    intro m j hj
    have : Finite {d : σ →₀ ℕ // d.degree = j} := by
      have := Fintype.ofFinite σ
      classical
      refine Set.Finite.subset (Finset.finite_toSet
        (Finset.finsuppAntidiag (Finset.univ : Finset σ) j)) fun d hd => ?_
      have hd' : d.degree = j := hd
      simpa [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum] using hd'
    rw [← finrank_map_ev (der_le_form hform hj), ← finrank_map_ev (der_le_form hW.le_form hj)]
    conv_rhs => rw [hWF]
    rw [der_span, der_span, Submodule.map_span, Submodule.map_span, ← Set.range_comp,
      ← Set.range_comp]
    conv_rhs => rw [← finrank_span_algebraMap L]
    refine congrArg (fun f : _ → {d : σ →₀ ℕ // d.degree = j} → L =>
      finrank L (Submodule.span L (Set.range f))) (funext fun x => ?_)
    ext d
    simp [ext_monomial, monomial_mul_monomial]
  refine ⟨W', hform, fun h0 => hW.ne_bot ?_, fun m j hj => (hdim m j hj).trans
    (hW.finrank_eq m j hj), hW.eq_zero⟩
  have h1 : ∀ i : W, ext L (F i) = 0 := fun i => by
    have : ext L (F i) ∈ W' := Submodule.subset_span ⟨i, rfl⟩
    rwa [h0, Submodule.mem_bot] at this
  refine eq_bot_iff.2 fun G hG => ?_
  refine form_ext (hW.le_form hG) fun d _ => ?_
  have := LinearMap.congr_fun (h1 ⟨G, hG⟩) (monomial d 1)
  rw [ext_monomial] at this
  exact (algebraMap K L).injective (this.trans (map_zero _).symm)

end ZanelloLevelInterval
