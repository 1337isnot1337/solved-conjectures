import Conjectures.ZanelloLevelUnimodality.Plane
import Conjectures.ZanelloLevelInterval.AddVariable

/-!
# Adding a power of a new variable

Section 3.3: the coefficient of `x ^ e`, where `x` is a new variable, is added to one of the
generators. This raises the dimension by one in every degree between `0` and `e` and does not change
the type.
-/

namespace ZanelloLevelUnimodality

open MvPolynomial Module ZanelloLevelInterval

variable {K : Type*} [Field K] {n : ℕ}

theorem pull_drop_injective : Function.Injective (pull (drop K n)) := by
  refine (injective_iff_map_eq_zero _).2 fun F hF => LinearMap.ext fun g => ?_
  have h : pull (drop K n) F (rename Fin.castSucc g) = F (drop K n (rename Fin.castSucc g)) := rfl
  rw [hF, drop_rename] at h
  exact h.symm

/-- The functionals `F + λ(F) E`, where `E` takes the coefficient of the power of the new
variable. -/
noncomputable def addPower (e : ℕ) (a : Fun (Fin n) K →ₗ[K] K) :
    Fun (Fin n) K →ₗ[K] Fun (Fin (n + 1)) K :=
  pull (drop K n) + a.smulRight (pt e (lastPt K n))

theorem addPower_apply (e : ℕ) (a : Fun (Fin n) K →ₗ[K] K) (F : Fun (Fin n) K) :
    addPower e a F = pull (drop K n) F + a F • pt e (lastPt K n) := rfl

theorem con_addPower {e j l : ℕ} (h : j + l = e) (a : Fun (Fin n) K →ₗ[K] K) (F : Fun (Fin n) K)
    {g : MvPolynomial (Fin (n + 1)) K} (hg : g ∈ Pol (Fin (n + 1)) K j) :
    con g (addPower e a F) = pull (drop K n) (con (drop K n g) F) +
      (a F * eval (lastPt K n) g) • pt l (lastPt K n) := by
  subst h
  rw [addPower_apply, map_add, map_smul, con_pt _ hg, pull_con, smul_smul]

theorem X_last_mem (l : ℕ) :
    (X (Fin.last n) : MvPolynomial (Fin (n + 1)) K) ^ l ∈ Pol (Fin (n + 1)) K l := by
  simpa using IsHomogeneous.pow (isHomogeneous_X K (Fin.last n)) l

theorem pt_last_apply (l : ℕ) : pt l (lastPt K n) (X (Fin.last n) ^ l) = 1 := by
  rw [pt_apply _ (X_last_mem l), map_pow, eval_last_X, one_pow]

theorem pull_drop_apply {l : ℕ} (hl : l ≠ 0) (F : Fun (Fin n) K) :
    pull (drop K n) F (X (Fin.last n) ^ l) = 0 := by
  change F (drop K n (X (Fin.last n) ^ l)) = 0
  rw [map_pow, drop_last, zero_pow hl, map_zero]

/-- **Adding the power of a new variable.** -/
theorem exists_add_power {W : Submodule K (Fun (Fin n) K)} {e : ℕ} (he : e ≠ 0)
    (hW : W ≤ Form (Fin n) K e) (h0 : W ≠ ⊥) :
    ∃ W' ≤ Form (Fin (n + 1)) K e, finrank K W' = finrank K W ∧
      ∀ j l, j + l = e → 1 ≤ j → 1 ≤ l → finrank K (Der j W') = finrank K (Der j W) + 1 := by
  obtain ⟨F₀, hF₀, hF₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨a, ha⟩ : ∃ a : Fun (Fin n) K →ₗ[K] K, a F₀ ≠ 0 := by
    by_contra! hcon
    exact hF₀0 ((Module.forall_dual_apply_eq_zero_iff K F₀).1 hcon)
  have hinj : Function.Injective (addPower e a) := by
    refine (injective_iff_map_eq_zero _).2 fun F hF => ?_
    have h1 := LinearMap.congr_fun hF (X (Fin.last n) ^ e)
    rw [addPower_apply, LinearMap.add_apply, pull_drop_apply he, LinearMap.smul_apply,
      pt_last_apply, zero_add, smul_eq_mul, mul_one] at h1
    rw [addPower_apply, h1, LinearMap.zero_apply, zero_smul, add_zero] at hF
    exact pull_drop_injective (hF.trans (map_zero _).symm)
  refine ⟨W.map (addPower e a), ?_, (Submodule.equivMapOfInjective _ hinj W).finrank_eq.symm,
    fun j l hjl hj hl => ?_⟩
  · rintro _ ⟨F, hF, rfl⟩
    exact add_mem (pull_mem drop_linear (hW hF)) (Submodule.smul_mem _ _ (pt_mem _ _))
  · have hder : Der j (W.map (addPower e a)) =
        (Der j W).map (pull (drop K n)) ⊔ K ∙ pt l (lastPt K n) := by
      apply le_antisymm
      · refine der_le.2 ?_
        rintro g hg _ ⟨F, hF, rfl⟩
        rw [con_addPower hjl a F hg]
        exact add_mem (Submodule.mem_sup_left ⟨_, con_mem_der (map_mem_pol drop_linear hg) hF, rfl⟩)
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      · refine sup_le (Submodule.map_le_iff_le_comap.2 (der_le.2 fun g hg F hF => ?_))
          ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
        · have hg' : rename Fin.castSucc g ∈ Pol (Fin (n + 1)) K j :=
            IsHomogeneous.rename_isHomogeneous hg
          have h1 := con_mem_der hg' (Submodule.mem_map_of_mem (f := addPower e a) hF)
          rwa [con_addPower hjl a F hg', eval_last_rename (by omega) hg, mul_zero, zero_smul,
            add_zero, drop_rename] at h1
        · have h1 := con_mem_der (X_last_mem (K := K) (n := n) j)
            (Submodule.mem_map_of_mem (f := addPower e a) hF₀)
          rw [con_addPower hjl a F₀ (X_last_mem j), map_pow, drop_last, zero_pow (by omega),
            map_zero, LinearMap.zero_apply, map_zero, zero_add, map_pow, eval_last_X, one_pow,
            mul_one] at h1
          have h2 := Submodule.smul_mem _ (a F₀)⁻¹ h1
          rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h2
    have hfin := finite_of_le_form (der_le_form hW hjl)
    rw [hder, finrank_sup_singleton, (Submodule.equivMapOfInjective _ pull_drop_injective
      (Der j W)).finrank_eq]
    rintro ⟨F, -, hF⟩
    have h1 := LinearMap.congr_fun hF (X (Fin.last n) ^ l)
    rw [pull_drop_apply (by omega), pt_last_apply] at h1
    exact zero_ne_one h1

end ZanelloLevelUnimodality
