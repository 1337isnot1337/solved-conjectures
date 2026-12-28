import Conjectures.ZanelloLevelUnimodality.Restriction
import Conjectures.ZanelloLevelUnimodality.PointElement
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# A fall followed by a rise

Let the dimensions of the functionals of a level algebra in three variables fall from degree `a - 1`
to `a` and rise from degree `b - 1` to `b`, where `a < b`. The fall gives an element supported at
the generic point, and evaluation on it splits the functionals of degree `b - 1` into two parts.
Counting shows that the type is at least five (`five_le_of_fall_rise`).
-/

namespace ZanelloLevelUnimodality

open MvPolynomial Module ZanelloLevelInterval

variable {K : Type*} [Field K]

theorem prime_lin {v : Fin 3 → K} (hv : v ≠ 0) : Prime (lin v) := by
  refine (irreducible_of_totalDegree_eq_one
    (IsHomogeneous.totalDegree (lin_mem v) (lin_ne_zero hv)) fun x hx => ?_).prime
  refine isUnit_iff_ne_zero.2 fun h0 => lin_ne_zero hv ?_
  ext d
  exact zero_dvd_iff.1 (h0 ▸ hx d)

theorem component_mul {σ : Type*} {g : MvPolynomial σ K} (hg : g ∈ Pol σ K 1)
    (r : MvPolynomial σ K) (m : ℕ) :
    homogeneousComponent (m + 1) (g * r) = g * homogeneousComponent m r := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent r, Finset.mul_sum, map_sum]
  have h : ∀ j, homogeneousComponent (m + 1) (g * homogeneousComponent j r) =
      if m = j then g * homogeneousComponent j r else 0 := fun j => by
    rw [homogeneousComponent_of_mem (IsHomogeneous.mul hg (homogeneousComponent_isHomogeneous j r))]
    exact if_congr (by omega) rfl rfl
  simp only [h, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h1
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), mul_zero]

/-- The contractions of degree `m` of a space of dimension `t` have dimension at most `t P m`. -/
theorem finrank_der_le {σ : Type*} [Finite σ] (m : ℕ) (W : Submodule K (Fun σ K))
    [FiniteDimensional K W] : finrank K (Der m W) ≤ finrank K (Pol σ K m) * finrank K W := by
  let f : TensorProduct K (Pol σ K m) W →ₗ[K] Fun σ K :=
    TensorProduct.lift ((con.domRestrict (Pol σ K m)).compl₂ W.subtype)
  have h : Der m W ≤ LinearMap.range f := der_le.2 fun g hg F hF =>
    ⟨(⟨g, hg⟩ : Pol σ K m) ⊗ₜ[K] (⟨F, hF⟩ : W), by simp [f]⟩
  refine (Submodule.finrank_mono h).trans ((LinearMap.finrank_range_le f).trans ?_)
  have : Module.Free K W := Module.Free.of_divisionRing K W
  rw [finrank_tensorProduct]

/-! ### Scaling the values in the top degree -/

/-- After multiplication by a common factor all values are polynomials and some value is not
divisible by the given linear form. -/
theorem exists_scaling {M : Submodule K (Fun (Fin 3) K)} [FiniteDimensional K M]
    (Ψ : Fun (Fin 3) K →ₗ[K] Fld K) (h0 : ∃ F ∈ M, Ψ F ≠ 0) {v : Fin 3 → K} (hv : v ≠ 0) :
    ∃ c : Fld K, (∀ F ∈ M, ∃ r, c * Ψ F = toFld r) ∧
      ∃ F ∈ M, ∃ p, c * Ψ F = toFld p ∧ ¬ lin v ∣ p := by
  classical
  have key : ∀ n : ℕ, ∀ c : Fld K, (∀ F ∈ M, ∃ r, c * Ψ F = toFld r) →
      (∃ F ∈ M, ∃ p, p ≠ 0 ∧ c * Ψ F = toFld p ∧ p.totalDegree = n) →
      ∃ c : Fld K, (∀ F ∈ M, ∃ r, c * Ψ F = toFld r) ∧
        ∃ F ∈ M, ∃ p, c * Ψ F = toFld p ∧ ¬ lin v ∣ p := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro c hc ⟨F, hF, p, hp, hFp, hpn⟩
      by_cases hdvd : ∀ G ∈ M, ∀ r, c * Ψ G = toFld r → lin v ∣ r
      · have hl0 : toFld (lin v) ≠ 0 := toFld_ne_zero (lin_ne_zero hv)
        have hdiv : ∀ G r, c * Ψ G = toFld (lin v * r) → (toFld (lin v))⁻¹ * c * Ψ G = toFld r :=
          fun G r h => by
            rw [mul_assoc, h, toFld_mul,
              inv_mul_cancel_left₀ hl0]
        obtain ⟨p', rfl⟩ := hdvd F hF p hFp
        have hp' := right_ne_zero_of_mul hp
        refine ih p'.totalDegree ?_ ((toFld (lin v))⁻¹ * c) (fun G hG => ?_)
          ⟨F, hF, p', hp', hdiv F p' hFp, rfl⟩
        · rw [← hpn, totalDegree_mul_of_isDomain (lin_ne_zero hv) hp',
            IsHomogeneous.totalDegree (lin_mem v) (lin_ne_zero hv)]
          omega
        · obtain ⟨r, hr⟩ := hc G hG
          obtain ⟨r', rfl⟩ := hdvd G hG r hr
          exact ⟨r', hdiv G r' hr⟩
      · push Not at hdvd
        obtain ⟨G, hG, r, hr, hr'⟩ := hdvd
        exact ⟨c, hc, G, hG, r, hr, hr'⟩
  have : Module.Free K M := Module.Free.of_divisionRing K M
  let β := finBasis K M
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MvPolynomial (Fin 3) K)) fun i => Ψ (β i)
  have hc' : ∀ F ∈ M, ∃ r, toFld (c : MvPolynomial (Fin 3) K) * Ψ F = toFld r := by
    intro F hF
    choose r hr using hc
    have h1 := congrArg Subtype.val (β.sum_equivFun ⟨F, hF⟩)
    rw [Submodule.coe_sum] at h1
    change _ = F at h1
    refine ⟨∑ i, β.equivFun ⟨F, hF⟩ i • r i, ?_⟩
    conv_lhs => rw [← h1]
    rw [map_sum, Finset.mul_sum, show toFld (∑ i, β.equivFun ⟨F, hF⟩ i • r i) =
      ∑ i, toFld (β.equivFun ⟨F, hF⟩ i • r i) from map_sum _ _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, map_smul, mul_smul_comm, toFld_smul]
    congr 1
    rw [show toFld (r i) = _ from hr i]
    exact (Algebra.smul_def _ _).symm
  obtain ⟨F, hF, hF0⟩ := h0
  obtain ⟨r, hr⟩ := hc' F hF
  refine key _ _ hc' ⟨F, hF, r, ?_, hr, rfl⟩
  rintro rfl
  rw [show toFld (0 : MvPolynomial (Fin 3) K) = 0 from map_zero _] at hr
  exact mul_ne_zero (toFld_ne_zero (nonZeroDivisors.ne_zero c.2)) hF0 hr

/-! ### The fall -/

section Kernels

variable {M₀ M₁ M₂ : Submodule K (Fun (Fin 3) K)} [FiniteDimensional K M₀] [FiniteDimensional K M₁]

/-- If the cokernel of a linear form drops from one degree to the next, then a second linear form
does not make up for the difference. -/
theorem not_le_sup (h₁ : ∀ g ∈ Pol (Fin 3) K 1, ∀ F ∈ M₁, con g F ∈ M₀)
    (h₂ : ∀ g ∈ Pol (Fin 3) K 1, ∀ F ∈ M₂, con g F ∈ M₁) {v : Fin 3 → K}
    (hlt : finrank K M₁ + finrank K (M₁.map (con (lin v))) <
      finrank K M₀ + finrank K (M₂.map (con (lin v)))) (w : Fin 3 → K) :
    ¬ M₀ ≤ M₁.map (con (lin v)) ⊔ M₁.map (con (lin w)) := by
  intro hle
  set A := M₁.map (con (lin v))
  have hA : A ≤ M₀ := Submodule.map_le_iff_le_comap.2 fun F hF => h₁ _ (lin_mem v) F hF
  have hB : M₂.map (con (lin v)) ≤ M₁ :=
    Submodule.map_le_iff_le_comap.2 fun F hF => h₂ _ (lin_mem v) F hF
  have h3 := rank_nullity A.mkQ M₀
  rw [Submodule.ker_mkQ, inf_eq_right.2 hA] at h3
  have h4 := rank_nullity (A.mkQ ∘ₗ con (lin w)) M₁
  have h5 : M₂.map (con (lin v)) ≤ M₁ ⊓ LinearMap.ker (A.mkQ ∘ₗ con (lin w)) := by
    refine le_inf hB ?_
    rintro _ ⟨F, hF, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, con_comm, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Submodule.mem_map_of_mem (h₂ _ (lin_mem w) F hF)
  have h6 : M₀.map A.mkQ ≤ M₁.map (A.mkQ ∘ₗ con (lin w)) := by
    refine (Submodule.map_mono hle).trans ?_
    rw [Submodule.map_sup, Submodule.map_comp]
    refine sup_le ?_ le_rfl
    rintro _ ⟨F, hF, rfl⟩
    rw [LinearMap.mem_ker.1 (by rwa [Submodule.ker_mkQ] : F ∈ LinearMap.ker A.mkQ)]
    exact zero_mem _
  have h7 := Submodule.finrank_mono h6
  have h8 := Submodule.finrank_mono h5
  omega

end Kernels

namespace Tower

variable {M : ℕ → Submodule K (Fun (Fin 3) K)} {e : ℕ}

theorem finite (h : Tower M e) (l : ℕ) : FiniteDimensional K (M l) :=
  finite_of_le_form (h.le_form l)

/-- After a general line loses a functional its dimensions do not increase. -/
theorem beta_le [Infinite K] (h : Tower M e) {a : ℕ} {v : Fin 3 → K} (hv : v ≠ 0)
    (ha : beta (M a) v ≤ a) {l l' : ℕ} (hal : a ≤ l) (hl : l ≤ l') (hle : l' ≤ e) :
    beta (M l') v ≤ beta (M l) v ∧ beta (M l') v ≤ a := by
  have h1 : ∀ l, a ≤ l → l ≤ e → beta (M l) v ≤ a := by
    intro l hal
    induction l, hal using Nat.le_induction with
    | base => exact fun _ => ha
    | succ l hl ih =>
      intro h2
      have h3 := ih (by omega)
      rcases beta_succ_le (h.le_form l) (h.le_form (l + 1))
        (fun g hg F hF => h.con_mem (by omega) hg hF) hv with h4 | h4 <;> omega
  refine ⟨?_, h1 l' (by omega) hle⟩
  induction l', hl using Nat.le_induction with
  | base => exact le_rfl
  | succ l' hl ih =>
    have h3 := h1 l' (by omega) (by omega)
    have h5 := ih (by omega)
    rcases beta_succ_le (h.le_form l') (h.le_form (l' + 1))
      (fun g hg F hF => h.con_mem (by omega) hg hF) hv with h4 | h4 <;> omega

/-- A fall and a later rise give an element supported at the generic point. -/
theorem exists_point_of_fall [Infinite K] (h : Tower M e) {a i : ℕ} (hai : a + 1 ≤ i) (hie : i < e)
    (hfall : finrank K (M (a + 1)) < finrank K (M a))
    (hrise : finrank K (M i) < finrank K (M (i + 1))) :
    ∃ s, s + 1 ≤ i ∧ ∃ Ψ : Fun (Fin 3) K →ₗ[K] Fld K, (∃ F ∈ M s, Ψ F ≠ 0) ∧
      ∀ i j, ∀ F ∈ M (s + 1), toFld (X i) * Ψ (con (X j) F) = toFld (X j) * Ψ (con (X i) F) := by
  classical
  have hfin := h.finite
  by_contra! hcon
  have hgen : ∀ s, s + 1 ≤ i → Gen fun v => ∃ w,
      M s ≤ (M (s + 1)).map (con (lin v)) ⊔ (M (s + 1)).map (con (lin w)) := by
    intro s hs
    by_contra hbad
    obtain ⟨Ψ, h1, h2⟩ := exists_point (M := M s) (M' := M (s + 1))
      (fun j F hF => h.con_mem (by omega) (isHomogeneous_X K j) hF) hbad
    obtain ⟨j, j', F, hF, h3⟩ := hcon s hs Ψ h1
    exact h3 (h2 j j' F hF)
  have hne : M (a + 1) ≠ Form (Fin 3) K (a + 1) := by
    intro h0
    rw [h0, finrank_form] at hfall
    have h1 := Submodule.finrank_mono (h.le_form a)
    rw [finrank_form] at h1
    have := P_succ a
    omega
  obtain ⟨v, ⟨hv0, hva⟩, hv⟩ := ((gen_ne_zero.and (gen_beta_le (h.le_form _) hne)).and
    (Gen.forall_mem (Finset.range i) fun s hs => hgen s (Finset.mem_range.1 hs))).exists
  -- the cokernel does not drop in any degree
  have hstep : ∀ s, s + 1 ≤ i → finrank K (M s) + finrank K ((M (s + 2)).map (con (lin v))) ≤
      finrank K (M (s + 1)) + finrank K ((M (s + 1)).map (con (lin v))) := by
    intro s hs
    obtain ⟨w, hw⟩ := hv s (Finset.mem_range.2 hs)
    by_contra hlt
    exact not_le_sup (fun g hg F hF => h.con_mem (by omega) hg hF)
      (fun g hg F hF => h.con_mem (by omega) hg hF) (not_le.1 hlt) w hw
  have hr := fun l => rank_add_beta (h.le_form l) v
  have hchain : ∀ l, a ≤ l → l ≤ i → finrank K (M a) + finrank K ((M (l + 1)).map (con (lin v))) ≤
      finrank K (M l) + finrank K ((M (a + 1)).map (con (lin v))) := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ l hl ih =>
      intro h1
      have := ih (by omega)
      have := hstep l h1
      change _ + finrank K ((M (l + 2)).map (con (lin v))) ≤ _
      omega
  have h1 := hchain i (by omega) le_rfl
  have h2 := (h.beta_le hv0 hva (le_refl (a + 1)) (show a + 1 ≤ i + 1 by omega) hie).1
  have h3 := hr (a + 1)
  have h4 := hr (i + 1)
  omega

section Bounds

variable {s : ℕ} {Ψ : Fun (Fin 3) K →ₗ[K] Fld K}

/-- The lower bound of Section 2.2 for the cokernel of a linear form. Here `s + n = i` and
`e = i + 1 + m`. -/
theorem cokernel_ge (h : Tower M e)
    (hΨ : ∀ i j, ∀ F ∈ M (s + 1), toFld (X i) * Ψ (con (X j) F) = toFld (X j) * Ψ (con (X i) F))
    (h0 : ∃ F ∈ M s, Ψ F ≠ 0) {n m : ℕ} (he : s + n + 1 + m = e) {v : Fin 3 → K} (hv : v ≠ 0) :
    finrank K ((M (s + n + 1)).map (con (lin v))) + (m + 2) ≤ finrank K (M (s + n)) := by
  have hfin := h.finite
  obtain ⟨c, hc, F₀, hF₀, p, hp, hpv⟩ := exists_scaling (M := M e) (lift Ψ (n + (m + 1)))
    (by
      have := h.lift_ne_zero hΨ h0 (n + (m + 1)) (by omega)
      rwa [show s + (n + (m + 1)) = e by omega] at this) hv
  -- the polynomials divisible by the linear form
  let Q : Submodule K (Fld K) := LinearMap.range
    (LinearMap.mulLeft K (toFld (lin v)) ∘ₗ
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin 3) K) (Fld K)).toLinearMap)
  have hQ : ∀ r, toFld r ∈ Q ↔ lin v ∣ r := by
    intro r
    constructor
    · rintro ⟨r', hr'⟩
      exact ⟨r', toFld_injective (hr'.symm.trans (toFld_mul _ _).symm)⟩
    · rintro ⟨r', rfl⟩
      exact ⟨r', (toFld_mul _ _).symm⟩
  let Θ : Fun (Fin 3) K →ₗ[K] Fld K ⧸ Q := Q.mkQ ∘ₗ LinearMap.mulLeft K c ∘ₗ lift Ψ n
  have hΘ : ∀ F, Θ F = 0 ↔ c * lift Ψ n F ∈ Q := fun F => by
    change Q.mkQ (c * lift Ψ n F) = 0 ↔ _
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have h1 : (M (s + n + 1)).map (con (lin v)) ≤ M (s + n) ⊓ LinearMap.ker Θ := by
    refine le_inf (Submodule.map_le_iff_le_comap.2 fun F hF =>
      h.con_mem (by omega) (lin_mem v) hF) ?_
    rw [Submodule.map_le_iff_le_comap, h.eq_der (l := s + n + 1) (q := m) (by omega), he]
    refine der_le.2 fun g hg F hF => ?_
    rw [Submodule.mem_comap, LinearMap.mem_ker, hΘ, ← con_mul]
    have h2 : lin v * g ∈ Pol (Fin 3) K (m + 1) := by
      rw [add_comm]
      exact IsHomogeneous.mul (lin_mem v) hg
    rw [h.lift_con hΨ (m + 1) (by omega) h2 (by rwa [show s + n + (m + 1) = e by omega])]
    obtain ⟨r, hr⟩ := hc F hF
    have h3 : c * (toFld (lin v * g) * lift Ψ (n + (m + 1)) F) = toFld (lin v * (g * r)) := by
      rw [mul_left_comm, hr, ← toFld_mul, mul_assoc]
    rw [h3, hQ]
    exact dvd_mul_right _ _
  have h2 := rank_nullity Θ (M (s + n))
  have h3 := Submodule.finrank_mono h1
  -- the image contains the multiples of `p`
  have h4 : (Pol (Fin 3) K (m + 1)).map (Θ ∘ₗ con.flip F₀) ≤ (M (s + n)).map Θ := by
    rw [Submodule.map_comp]
    refine Submodule.map_mono ?_
    rintro _ ⟨g, hg, rfl⟩
    exact h.con_mem_pol (by omega) hg (by rwa [show s + n + (m + 1) = e by omega])
  have h5 := Submodule.finrank_mono h4
  have h6 := rank_nullity (Θ ∘ₗ con.flip F₀) (Pol (Fin 3) K (m + 1))
  have h7 : Pol (Fin 3) K (m + 1) ⊓ LinearMap.ker (Θ ∘ₗ con.flip F₀) ≤
      (Pol (Fin 3) K m).map (LinearMap.mulLeft K (lin v)) := by
    classical
    rintro g ⟨hg, hg'⟩
    have h8 : c * lift Ψ n (con g F₀) ∈ Q := (hΘ _).1 hg'
    rw [h.lift_con hΨ (m + 1) (by omega) hg (by rwa [show s + n + (m + 1) = e by omega]),
      mul_left_comm, hp, ← toFld_mul, hQ] at h8
    obtain ⟨r, rfl⟩ := ((prime_lin hv).dvd_or_dvd h8).resolve_right hpv
    refine ⟨homogeneousComponent m r, homogeneousComponent_isHomogeneous m r, ?_⟩
    rw [LinearMap.mulLeft_apply, ← component_mul (lin_mem v), homogeneousComponent_of_mem hg,
      ite_eq_left rfl]
  have h8 := (Submodule.finrank_mono h7).trans (Submodule.finrank_map_le _ _)
  rw [finrank_pol_three] at h6 h8
  have h9 := P_succ m
  omega

/-- **Inequality (8).** -/
theorem finrank_ge [Infinite K] (h : Tower M e)
    (hΨ : ∀ i j, ∀ F ∈ M (s + 1), toFld (X i) * Ψ (con (X j) F) = toFld (X j) * Ψ (con (X i) F))
    (h0 : ∃ F ∈ M s, Ψ F ≠ 0) {n q d : ℕ} (he : s + (n + 1) + q = e)
    (hd : Gen fun v => d ≤ beta (M (s + (n + 1))) v) :
    phi d (s + (n + 1)) + P q ≤ finrank K (M (s + (n + 1))) := by
  have hfin := h.finite
  have h1 := rank_nullity (lift Ψ (n + 1)) (M (s + (n + 1)))
  have h2 : phi d (s + (n + 1)) ≤
      finrank K ↥(M (s + (n + 1)) ⊓ LinearMap.ker (lift Ψ (n + 1))) := by
    refine le_finrank_of_general _ (inf_le_left.trans (h.le_form _)) ((hd.and gen_ne_zero).mono
      fun v ⟨hv, hv0⟩ => hv.trans ?_)
    have : FiniteDimensional K ↥(M (s + (n + 1)) ⊓ LinearMap.ker (lift Ψ (n + 1)) ⊓
        LinearMap.ker (con (lin v))) :=
      finite_of_le_form ((inf_le_left.trans inf_le_left).trans (h.le_form _))
    refine Submodule.finrank_mono ?_
    rintro F ⟨hF, hF0⟩
    refine ⟨⟨hF, ?_⟩, hF0⟩
    have h3 := h.lift_con hΨ 1 (n := n) (by omega) (lin_mem v) hF
    rw [LinearMap.mem_ker.1 hF0, map_zero] at h3
    exact (mul_eq_zero.1 h3.symm).resolve_left (toFld_ne_zero (lin_ne_zero hv0))
  obtain ⟨F₀, hF₀, hF₀0⟩ := h.lift_ne_zero hΨ h0 (n + 1 + q) (by omega)
  rw [← add_assoc] at hF₀
  have h3 : P q ≤ finrank K ((M (s + (n + 1))).map (lift Ψ (n + 1))) := by
    rw [← finrank_pol_three (K := K)]
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (lift Ψ (n + 1) ∘ₗ con.flip F₀).restrict fun g hg =>
        Submodule.mem_map_of_mem (h.con_mem_pol (by omega) hg hF₀)) ?_
    rw [injective_iff_map_eq_zero]
    rintro ⟨g, hg⟩ hg0
    have h4 : lift Ψ (n + 1) (con g F₀) = 0 := congrArg Subtype.val hg0
    rw [h.lift_con hΨ q (by omega) hg hF₀] at h4
    exact Subtype.ext (by
      by_contra hne
      exact mul_ne_zero (toFld_ne_zero hne) hF₀0 h4)
  omega

end Bounds

/-- The count of Section 2.4. -/
theorem count {t m i d : ℕ} (hd : d = m + 3) (hdi : d ≤ i)
    (h1 : phi d i + P (m + 1) ≤ P i) (h2 : phi d i + P (m + 1) ≤ P (m + 1) * t) : 5 ≤ t := by
  have h3 := phi_add_P hdi
  have h4 : m + 1 ≤ i - d := P_mono.le_iff_le.1 (by omega)
  have h5 := two_mul_phi (d := d) (n := i) (by omega)
  have h6 := two_mul_P (m + 1)
  obtain ⟨k, rfl⟩ : ∃ k, i = 2 * m + 4 + k := ⟨i - (2 * m + 4), by omega⟩
  subst hd
  by_contra hlt
  have h7 : P (m + 1) * t ≤ P (m + 1) * 4 := Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- **A fall followed by a rise forces type at least five.** -/
theorem five_le_of_fall_rise [Infinite K] (h : Tower M e) {a i : ℕ} (hai : a + 1 ≤ i) (hie : i < e)
    (hfall : finrank K (M (a + 1)) < finrank K (M a))
    (hrise : finrank K (M i) < finrank K (M (i + 1))) : 5 ≤ finrank K (M e) := by
  have hfin := h.finite
  obtain ⟨s, hs, Ψ, h0, hΨ⟩ := h.exists_point_of_fall hai hie hfall hrise
  obtain ⟨n, rfl⟩ : ∃ n, i = s + (n + 1) := ⟨i - s - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, e = s + (n + 1) + 1 + m := ⟨e - (s + (n + 1) + 1), by omega⟩
  have hne : M (a + 1) ≠ Form (Fin 3) K (a + 1) := by
    intro h0
    rw [h0, finrank_form] at hfall
    have h1 := Submodule.finrank_mono (h.le_form a)
    rw [finrank_form] at h1
    have := P_succ a
    omega
  have hd : Gen fun v => m + 3 ≤ beta (M (s + (n + 1))) v ∧ m + 3 ≤ s + (n + 1) := by
    refine (gen_ne_zero.and (gen_beta_le (h.le_form _) hne)).mono fun v ⟨hv0, hva⟩ => ?_
    have h1 := h.cokernel_ge hΨ h0 (n := n + 1) (m := m) rfl hv0
    have h2 := rank_add_beta (h.le_form (s + (n + 1) + 1)) v
    have h3 := h.beta_le hv0 hva hai (Nat.le_add_right _ 1) hie
    constructor <;> omega
  obtain ⟨-, -, hdi⟩ := hd.exists
  have h1 := h.finrank_ge hΨ h0 (q := m + 1) (by omega) (hd.mono fun v hv => hv.1)
  have h2 := Submodule.finrank_mono (h.le_form (s + (n + 1)))
  rw [finrank_form] at h2
  have h3 := finrank_der_le (m + 1) (M (s + (n + 1) + 1 + m))
  have h4 := h.eq_der (l := s + (n + 1)) (q := m + 1) (by omega)
  rw [show s + (n + 1) + (m + 1) = s + (n + 1) + 1 + m by omega] at h4
  rw [← h4, finrank_pol_three] at h3
  exact count rfl hdi (h1.trans h2) (h1.trans h3)

end Tower

end ZanelloLevelUnimodality
