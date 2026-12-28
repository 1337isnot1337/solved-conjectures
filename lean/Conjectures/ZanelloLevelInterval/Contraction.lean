import Conjectures.ZanelloLevelInterval.Defs
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Forms as functionals and contraction

A form of degree `j` is a linear functional on polynomials that vanishes in all degrees except `j`.
Polynomials act on functionals by contraction. This is the inverse system in divided powers and has
no restriction on the characteristic.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K] {σ : Type*}

/-- Functionals on the polynomial ring. -/
abbrev Fun (σ K : Type*) [Field K] := Module.Dual K (MvPolynomial σ K)

/-- Contraction of a functional by a polynomial. -/
noncomputable def con : MvPolynomial σ K →ₗ[K] Fun σ K →ₗ[K] Fun σ K :=
  LinearMap.mk₂ K (fun g F => F ∘ₗ LinearMap.mulLeft K g)
    (fun g g' F => by ext; simp [add_mul]) (fun c g F => by ext; simp)
    (fun g F F' => by ext; simp) (fun c g F => by ext; simp)

@[simp] theorem con_apply (g : MvPolynomial σ K) (F : Fun σ K) (u : MvPolynomial σ K) :
    con g F u = F (g * u) := rfl

theorem con_mul (g h : MvPolynomial σ K) (F : Fun σ K) : con (g * h) F = con g (con h F) := by
  ext u; simp [mul_assoc, mul_left_comm]

theorem con_comm (g h : MvPolynomial σ K) (F : Fun σ K) : con g (con h F) = con h (con g F) := by
  rw [← con_mul, ← con_mul, mul_comm]

@[simp] theorem con_one (F : Fun σ K) : con 1 F = F := by
  ext u; simp

/-- Polynomials of degree `j`. -/
abbrev Pol (σ K : Type*) [Field K] (j : ℕ) : Submodule K (MvPolynomial σ K) :=
  homogeneousSubmodule σ K j

/-- Forms of degree `j`. -/
def Form (σ K : Type*) [Field K] (j : ℕ) : Submodule K (Fun σ K) where
  carrier := {F | ∀ i, i ≠ j → ∀ g ∈ Pol σ K i, F g = 0}
  zero_mem' _ _ _ _ := rfl
  add_mem' ha hb i hi g hg := by simp [ha i hi g hg, hb i hi g hg]
  smul_mem' c a ha i hi g hg := by simp [ha i hi g hg]

theorem form_apply {F : Fun σ K} {j : ℕ} (hF : F ∈ Form σ K j) (g : MvPolynomial σ K) :
    F g = F (homogeneousComponent j g) := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent g]
  rw [map_sum]
  by_cases hj : j ∈ Finset.range (g.totalDegree + 1)
  · refine Finset.sum_eq_single j (fun i _ hi => hF i hi _ ?_) (fun h => absurd hj h)
    exact homogeneousComponent_isHomogeneous i g
  · rw [homogeneousComponent_eq_zero j g (by simpa [Nat.lt_succ_iff] using hj), map_zero]
    refine Finset.sum_eq_zero fun i hi => hF i ?_ _ (homogeneousComponent_isHomogeneous i g)
    rintro rfl
    exact hj hi

theorem form_eq_zero {F : Fun σ K} {j : ℕ} (hF : F ∈ Form σ K j)
    (h : ∀ g ∈ Pol σ K j, F g = 0) : F = 0 := by
  refine LinearMap.ext fun g => ?_
  rw [form_apply hF]
  exact h _ (homogeneousComponent_isHomogeneous j g)

theorem con_mem {F : Fun σ K} {g : MvPolynomial σ K} {m j e : ℕ} (hF : F ∈ Form σ K e)
    (hg : g ∈ Pol σ K m) (h : m + j = e) : con g F ∈ Form σ K j := by
  intro i hi u hu
  exact hF (m + i) (by omega) _ (IsHomogeneous.mul hg hu)

/-- The span of all contractions of `W` by polynomials of degree `m`. -/
noncomputable def Der (m : ℕ) (W : Submodule K (Fun σ K)) : Submodule K (Fun σ K) :=
  Submodule.map₂ con (Pol σ K m) W

theorem con_mem_der {m : ℕ} {W : Submodule K (Fun σ K)} {g : MvPolynomial σ K} {F : Fun σ K}
    (hg : g ∈ Pol σ K m) (hF : F ∈ W) : con g F ∈ Der m W := Submodule.apply_mem_map₂ _ hg hF

theorem der_le {m : ℕ} {W P : Submodule K (Fun σ K)} :
    Der m W ≤ P ↔ ∀ g ∈ Pol σ K m, ∀ F ∈ W, con g F ∈ P := Submodule.map₂_le

theorem der_le_form {W : Submodule K (Fun σ K)} {m j e : ℕ} (hW : W ≤ Form σ K e)
    (h : m + j = e) : Der m W ≤ Form σ K j :=
  der_le.2 fun _ hg _ hF => con_mem (hW hF) hg h

theorem der_mono {W W' : Submodule K (Fun σ K)} (m : ℕ) (h : W ≤ W') : Der m W ≤ Der m W' :=
  Submodule.map₂_le_map₂_right h

theorem der_zero (W : Submodule K (Fun σ K)) : Der 0 W = W := by
  apply le_antisymm
  · refine der_le.2 fun g hg F hF => ?_
    rw [mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
      totalDegree_eq_zero_iff_eq_C] at hg
    rw [hg, C_eq_smul_one, map_smul, LinearMap.smul_apply, con_one]
    exact W.smul_mem _ hF
  · intro F hF
    rw [← con_one F]
    exact con_mem_der (isHomogeneous_one σ K) hF

/-- Polynomials annihilating every member of `W`. -/
noncomputable def ann (W : Submodule K (Fun σ K)) : Ideal (MvPolynomial σ K) where
  carrier := {g | ∀ F ∈ W, con g F = 0}
  zero_mem' F _ := by simp
  add_mem' ha hb F hF := by simp [ha F hF, hb F hF]
  smul_mem' c a ha F hF := by rw [smul_eq_mul, con_mul, ha F hF, map_zero]

theorem mem_ann {W : Submodule K (Fun σ K)} {g : MvPolynomial σ K} :
    g ∈ ann W ↔ ∀ F ∈ W, con g F = 0 := Iff.rfl

/-- A polynomial of degree `j` annihilates `W` when all contractions of `W` of the complementary
degree vanish at it. -/
theorem mem_ann_iff {W : Submodule K (Fun σ K)} {m j e : ℕ} (hW : W ≤ Form σ K e)
    (h : m + j = e) {g : MvPolynomial σ K} (hg : g ∈ Pol σ K j) :
    g ∈ ann W ↔ ∀ G ∈ Der m W, G g = 0 := by
  constructor
  · intro hgW G hG
    have : Der m W ≤ LinearMap.ker (Module.Dual.eval K _ g) := by
      refine der_le.2 fun u _ F hF => ?_
      have := LinearMap.congr_fun (hgW F hF) u
      simpa [mul_comm] using this
    simpa using this hG
  · intro hgW F hF
    refine form_eq_zero (con_mem (hW hF) hg (by omega : j + m = e)) fun u hu => ?_
    have := hgW _ (con_mem_der hu hF)
    simpa [mul_comm] using this

instance finite_pol [Finite σ] (j : ℕ) : FiniteDimensional K (Pol σ K j) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg (σ := σ) (R := K) j)

theorem finrank_pol [Fintype σ] (j : ℕ) :
    finrank K (Pol σ K j) = Nat.multichoose (Fintype.card σ) j := by
  classical
  have e : (homogeneousSubmodule σ K j) ≃ₗ[K] ({d : σ →₀ ℕ | d.degree = j} →₀ K) := by
    rw [homogeneousSubmodule_eq_finsupp_supported]
    exact AddMonoidAlgebra.supportedEquivFinsupp _
  rw [LinearEquiv.finrank_eq e]
  have hs : {d : σ →₀ ℕ | d.degree = j} = ↑(Finset.finsuppAntidiag (Finset.univ : Finset σ) j) := by
    ext d
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [hs, finrank_finsupp_self]
  simp only [Finset.coe_sort_coe, Fintype.card_coe]
  rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]

/-- Restriction of a form of degree `j` to the polynomials of degree `j`. -/
noncomputable def res (j : ℕ) : Fun σ K →ₗ[K] Module.Dual K (Pol σ K j) :=
  (Pol σ K j).subtype.dualMap

theorem res_injOn (j : ℕ) {F : Fun σ K} (hF : F ∈ Form σ K j) (h : res j F = 0) : F = 0 :=
  form_eq_zero hF fun g hg => LinearMap.congr_fun h ⟨g, hg⟩

instance finite_form [Finite σ] (j : ℕ) : FiniteDimensional K (Form σ K j) := by
  refine FiniteDimensional.of_injective ((res j).domRestrict (Form σ K j)) ?_
  rw [injective_iff_map_eq_zero]
  exact fun F hF => Subtype.ext (res_injOn j F.2 hF)

theorem finite_of_le_form [Finite σ] {j : ℕ} {W : Submodule K (Fun σ K)} (h : W ≤ Form σ K j) :
    FiniteDimensional K W := Submodule.finiteDimensional_of_le h

/-- Members of degree `j` of the common zero space of a family of forms. -/
noncomputable def perp (j : ℕ) (W : Submodule K (Fun σ K)) : Submodule K (MvPolynomial σ K) :=
  Pol σ K j ⊓ W.dualCoannihilator

/-- A space of forms of degree `j` and its zero space have complementary dimensions. -/
theorem finrank_add_perp [Finite σ] {j : ℕ} {W : Submodule K (Fun σ K)} (h : W ≤ Form σ K j) :
    finrank K W + finrank K (perp j W) = finrank K (Pol σ K j) := by
  have := finite_of_le_form h
  have h1 : finrank K (W.map (res j)) = finrank K W := by
    have hi : Function.Injective ((res j).domRestrict W) := by
      rw [injective_iff_map_eq_zero]
      exact fun F hF => Subtype.ext (res_injOn j (h F.2) hF)
    rw [← LinearMap.finrank_range_of_inj hi, LinearMap.range_domRestrict]
  have h2 : perp j W = ((W.map (res j)).dualCoannihilator).map (Pol σ K j).subtype := by
    ext g
    simp only [perp, Submodule.mem_inf, Submodule.mem_dualCoannihilator, Submodule.mem_map,
      Submodule.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨hg, hW⟩
      refine ⟨hg, ?_⟩
      rintro _ ⟨F, hF, rfl⟩
      exact hW F hF
    · rintro ⟨hg, hW⟩
      exact ⟨hg, fun F hF => hW _ ⟨F, hF, rfl⟩⟩
  rw [h2, Submodule.finrank_map_subtype_eq, ← h1]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq _

theorem ann_inf_pol {W : Submodule K (Fun σ K)} {m j e : ℕ} (hW : W ≤ Form σ K e)
    (h : m + j = e) : Pol σ K j ⊓ (ann W).restrictScalars K = perp j (Der m W) := by
  ext g
  simp only [perp, Submodule.mem_inf, Submodule.restrictScalars_mem,
    Submodule.mem_dualCoannihilator]
  exact and_congr_right fun hg => mem_ann_iff hW h hg

/-- The dimension of the contractions of degree `j` and that of the annihilator in degree `j`. -/
theorem finrank_der_add_ann [Finite σ] {W : Submodule K (Fun σ K)} {m j e : ℕ}
    (hW : W ≤ Form σ K e) (h : m + j = e) :
    finrank K (Der m W) + finrank K ↥(Pol σ K j ⊓ (ann W).restrictScalars K) =
      finrank K (Pol σ K j) := by
  rw [ann_inf_pol hW h]
  exact finrank_add_perp (der_le_form hW h)

end ZanelloLevelInterval
