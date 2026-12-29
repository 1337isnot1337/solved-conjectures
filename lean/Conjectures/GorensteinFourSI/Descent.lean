import Conjectures.GorensteinFourSI.Jacobian
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Derivation.Lie

/-!
# Stationary points on the generic line

Let `γ` be an irreducible binary form over the generic frame and let `E` be the function field of
its zero set. If `γ` divides the restrictions of enough forms in two planes through the line, all
derivations of `E` move the corresponding point of projective three-space in directions of a fixed
hyperplane. Hence the point satisfies an equation over the ground field.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol)

variable {K : Type*} [Field K]

theorem move_pderiv (j l i : Fin 4) (f : Sf K) :
    move j l (pderiv i f) = pderiv i (move j l f) - if i = l then pderiv j f else 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [move_C]
  | add f g hf hg =>
    simp only [map_add, hf, hg]
    split_ifs <;> ring
  | mul_X f m hf =>
    have h1 : ∀ a : Fin 4, move j l (pderiv i (X m : Sf K)) = 0 := by
      intro _
      rw [pderiv_X]
      by_cases h : i = m
      · subst h; simp
      · simp [Ne.symm h]
    have h2 : pderiv i (move j l (X m : Sf K)) = if i = l then pderiv j (X m) else 0 := by
      rw [move_X]
      simp only [pderiv_X, Pi.single_apply]
      split_ifs <;> simp_all [pderiv_X, Pi.single_apply]
    simp only [Derivation.leibniz, map_add, smul_eq_mul, h1 0, h2, hf]
    split_ifs <;> ring

section Plane

variable {E : Type*} [Field E] {T : Sf K →+* E} {μ ν : Fin 4}

/-- **Moving points.** A space of forms, stable under the moves that keep `X ν`, vanishes on the
plane `X ν = 0` if it vanishes at a point that moves in that plane. -/
theorem mem_span_of_moving [CharZero K] (hall : ∀ i, i = 0 ∨ i = 1 ∨ i = μ ∨ i = ν)
    (hμν : μ ≠ ν) (h0ν : 0 ≠ ν) (h1ν : 1 ≠ ν)
    (h0 : T (X 0) ≠ 0) (hTμ : T (X μ) = 0) (hTν : T (X ν) = 0) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    {w : Fin 4 → E} (hw : w 0 * T (X 1) - w 1 * T (X 0) ≠ 0)
    (hrel : ∀ l : Fin 4, (l = 0 ∨ l = 1) → ∀ f, T f = 0 → T (move μ l f) = 0 →
      T (pderiv 1 f) * w l = T (X l) * T (pderiv μ f)) :
    ∀ (n : ℕ) (S : Submodule (Fr K) (Sf K)), S ≤ Pol (Fin 4) (Fr K) n →
      (∀ j l, j ≠ ν → ∀ f ∈ S, move j l f ∈ S) → (∀ f ∈ S, T f = 0) →
        ∀ f ∈ S, f ∈ Ideal.span {(X ν : Sf K)} := by
  have : CharZero (Fr K) := charZero_of_injective_algebraMap (algebraMap K (Fr K)).injective
  intro n
  induction n with
  | zero =>
    intro S hS _ hT f hf
    have h1 := hS hf
    rw [mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
      totalDegree_eq_zero_iff_eq_C] at h1
    have h2 := hT f hf
    rw [h1] at h2
    have h3 : f.coeff 0 = 0 := (map_eq_zero (T.comp C)).1 h2
    rw [h1, h3, map_zero]
    exact zero_mem _
  | succ n ih =>
    intro S hS hmove hT
    -- all first derivatives vanish at the point
    have heuler : ∀ f ∈ S, ∑ i, X i * pderiv i f = (n + 1) • f := fun f hf =>
      IsHomogeneous.sum_X_mul_pderiv (hS hf)
    have hder : ∀ f ∈ S, ∀ i, i ≠ ν → T (pderiv i f) = 0 := by
      intro f hf
      have h1 := hrel 0 (Or.inl rfl) f (hT f hf) (hT _ (hmove μ 0 hμν f hf))
      have h2 := hrel 1 (Or.inr rfl) f (hT f hf) (hT _ (hmove μ 1 hμν f hf))
      have h3 : T (pderiv 1 f) = 0 := by
        refine (mul_eq_zero.1 (?_ : T (pderiv 1 f) * (w 0 * T (X 1) - w 1 * T (X 0)) = 0)).resolve_right hw
        linear_combination T (X 1) * h1 - T (X 0) * h2
      have h4 : T (pderiv μ f) = 0 := by
        rw [h3, zero_mul] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_left h0
      have h5 : T (pderiv 0 f) = 0 := by
        have h6 := congrArg T (heuler f hf)
        rw [map_nsmul, hT f hf, smul_zero, map_sum] at h6
        rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _), map_mul] at h6
        · exact (mul_eq_zero.1 h6).resolve_left h0
        · intro i _ hi
          rw [map_mul]
          rcases hall i with rfl | rfl | rfl | rfl
          · exact absurd rfl hi
          · rw [h3, mul_zero]
          · rw [h4, mul_zero]
          · rw [hTν, zero_mul]
      intro i hi
      rcases hall i with rfl | rfl | rfl | rfl
      · exact h5
      · exact h3
      · exact h4
      · exact absurd rfl hi
    let S' : Submodule (Fr K) (Sf K) := span (Fr K) {g | ∃ f ∈ S, ∃ i, i ≠ ν ∧ g = pderiv i f}
    have h1 : ∀ g ∈ S', g ∈ Ideal.span {(X ν : Sf K)} := by
      refine ih S' ?_ ?_ ?_
      · rw [span_le]
        rintro _ ⟨f, hf, i, -, rfl⟩
        exact IsHomogeneous.pderiv (hS hf)
      · intro j l hj g hg
        refine span_induction (p := fun g _ => move j l g ∈ S') ?_ (by rw [map_zero]; exact zero_mem _)
          (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb) (fun c a ha' ha => ?_) hg
        · rintro _ ⟨f, hf, i, hi, rfl⟩
          rw [move_pderiv]
          refine sub_mem (subset_span ⟨_, hmove j l hj f hf, i, hi, rfl⟩) ?_
          split_ifs
          · exact subset_span ⟨f, hf, j, hj, rfl⟩
          · exact zero_mem _
        · rw [move_smul]
          exact add_mem (smul_mem _ _ ha') (smul_mem _ _ ha)
      · intro g hg
        refine span_induction (p := fun g _ => T g = 0) ?_ (map_zero _)
          (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero]) (fun c a _ ha => ?_) hg
        · rintro _ ⟨f, hf, i, hi, rfl⟩
          exact hder f hf i hi
        · rw [smul_eq_C_mul, map_mul, ha, mul_zero]
    intro f hf
    have h2 : ((n + 1 : ℕ) : Fr K) • f ∈ Ideal.span {(X ν : Sf K)} := by
      rw [Nat.cast_smul_eq_nsmul, ← heuler f hf]
      refine sum_mem fun i _ => ?_
      by_cases hi : i = ν
      · subst hi
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      · exact Ideal.mul_mem_left _ _ (h1 _ (subset_span ⟨f, hf, i, hi, rfl⟩))
    have h3 : ((n + 1 : ℕ) : Fr K) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
    have h4 := Ideal.mul_mem_left (Ideal.span {(X ν : Sf K)}) (C ((n + 1 : ℕ) : Fr K)⁻¹) h2
    rwa [← smul_eq_C_mul, smul_smul, inv_mul_cancel₀ h3, one_smul] at h4

end Plane

section Point

variable {γ : MvPolynomial (Fin 2) (Fr K)} {E : Type*} [Field E]
  [Algebra (MvPolynomial (Fin 2) (Fr K) ⧸ Ideal.span {γ}) E]

/-- The evaluation at the generic zero of `γ`. -/
noncomputable def evz (γ : MvPolynomial (Fin 2) (Fr K)) (E : Type*) [Field E]
    [Algebra (MvPolynomial (Fin 2) (Fr K) ⧸ Ideal.span {γ}) E] :
    MvPolynomial (Fin 2) (Fr K) →+* E :=
  (algebraMap (MvPolynomial (Fin 2) (Fr K) ⧸ Ideal.span {γ}) E).comp
    (Ideal.Quotient.mk (Ideal.span {γ}))

theorem evz_eq_zero [IsFractionRing (MvPolynomial (Fin 2) (Fr K) ⧸ Ideal.span {γ}) E]
    {f : MvPolynomial (Fin 2) (Fr K)} : evz γ E f = 0 ↔ γ ∣ f := by
  rw [evz, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ E),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- A homomorphism to the square-zero extension that kills `γ` gives a derivation. -/
theorem exists_derivation_point [IsDomain (MvPolynomial (Fin 2) (Fr K) ⧸ Ideal.span {γ})]
    [IsFractionRing (MvPolynomial (Fin 2) (Fr K) ⧸ Ideal.span {γ}) E]
    (H : MvPolynomial (Fin 2) (Fr K) →+* TrivSqZeroExt E E) (hf : ∀ a, (H a).fst = evz γ E a)
    (hγ : H γ = 0) : ∃ D : Derivation ℤ E E, ∀ a, D (evz γ E a) = (H a).snd := by
  let R := MvPolynomial (Fin 2) (Fr K) ⧸ Ideal.span {γ}
  let h : R →+* TrivSqZeroExt E E := Ideal.Quotient.lift (Ideal.span {γ}) H fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, hγ, zero_mul]
  have hh : ∀ a, h (Ideal.Quotient.mk _ a) = H a := fun a => Ideal.Quotient.lift_mk _ _ _
  have hfst : ∀ a : R, (h a).fst = algebraMap R E a := by
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hh, hf]
    rfl
  have hu : ∀ y : nonZeroDivisors R, IsUnit (h y) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hfst, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R E)).2 (nonZeroDivisors.coe_ne_zero y)
  let G : E →+* TrivSqZeroExt E E := IsLocalization.lift (S := E) hu
  have hG : ∀ a, G (algebraMap R E a) = h a := IsLocalization.lift_eq hu
  have hid : ∀ x, (G x).fst = x := by
    have h1 : ((TrivSqZeroExt.fstHom ℤ E E).toRingHom.comp G) = RingHom.id E := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors R) (RingHom.ext fun a => ?_)
      change (G (algebraMap R E a)).fst = algebraMap R E a
      rw [hG, hfst]
    exact fun x => RingHom.congr_fun h1 x
  exact ⟨derivationOfHom G hid, fun a =>
    congrArg TrivSqZeroExt.snd ((hG (Ideal.Quotient.mk _ a)).trans (hh a))⟩

/-- The derivation along `move j l`, corrected by a multiple of the second partial derivative. -/
noncomputable def pointHom (γ : MvPolynomial (Fin 2) (Fr K)) (E : Type*) [Field E]
    [Algebra (MvPolynomial (Fin 2) (Fr K) ⧸ Ideal.span {γ}) E] (j l : Fin 4) (w : E) :
    MvPolynomial (Fin 2) (Fr K) →+* TrivSqZeroExt E E where
  toFun a := TrivSqZeroExt.inl (evz γ E a) + TrivSqZeroExt.inr
    (evz γ E (lineRestr K (move j l (incl 0 1 a))) + evz γ E (pderiv 1 a) * w)
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by
    ext
    · simp
    · simp
      ring
  map_mul' a b := by
    have h : ∀ u : MvPolynomial (Fin 2) (Fr K), lineRestr K (incl 0 1 u) = u :=
      restr_incl (by decide)
    ext
    · simp
    · simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, h, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      ring

/-- The chain rule for a derivation of the function field of the zero set. -/
theorem point_chain {T : Sf K →+* E} {N : Derivation ℤ (Sf K) (Sf K)}
    {D : Derivation ℤ E E}
    (hD : ∀ c, D (T (C c)) = T (N (C c))) (f : Sf K) :
    D (T f) = T (N f) + ∑ i, T (pderiv i f) * (D (T (X i)) - T (N (X i))) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [hD]
  | add f g hf hg =>
    simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X f m hf =>
    have h1 : ∑ i, T (pderiv i (f * X m)) * (D (T (X i)) - T (N (X i))) =
        T (X m) * ∑ i, T (pderiv i f) * (D (T (X i)) - T (N (X i))) +
          T f * (D (T (X m)) - T (N (X m))) := by
      have h0 : ∑ i, (if i = m then T f * (D (T (X i)) - T (N (X i))) else 0) =
          T f * (D (T (X m)) - T (N (X m))) := by simp
      rw [Finset.mul_sum, ← h0, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, pderiv_X]
      by_cases h : i = m
      · subst h
        simp
        ring
      · simp [h, Ne.symm h]
        ring
    rw [h1, map_mul, Derivation.leibniz, hf, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    ring

theorem derivation_sum_apply {ι : Type*} (s : Finset ι) (D : ι → Derivation ℤ E E) (x : E) :
    (∑ i ∈ s, D i) x = ∑ i ∈ s, D i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

/-- A derivation that kills the constants and the entries of the generic matrix kills all rational
functions of them. -/
theorem derivation_eq_zero {τ : Fr K →+* E} {D : Derivation ℤ E E}
    (hc : ∀ c : K, D (τ (algebraMap K (Fr K) c)) = 0) (hg : ∀ k m, D (τ (gmat K k m)) = 0)
    (x : Fr K) : D (τ x) = 0 := by
  have h1 : ∀ a : Par K, D (τ (algebraMap (Par K) (Fr K) a)) = 0 := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      rw [← algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact hc c
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_zero]
    | mul_X a m ha =>
      rw [map_mul, map_mul, Derivation.leibniz, ha, ← gmat_apply, hg, smul_zero, smul_zero, add_zero]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Par K) x
  have hb0 : algebraMap (Par K) (Fr K) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero hb)
  have h2 := h1 a
  rw [← div_mul_cancel₀ (algebraMap (Par K) (Fr K) a) hb0, map_mul, Derivation.leibniz, h1 b,
    smul_zero, zero_add, smul_eq_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left ((map_ne_zero _).2 hb0)

theorem restr_pderiv_incl (h : MvPolynomial (Fin 2) (Fr K)) :
    lineRestr K (pderiv 0 (incl 0 1 h)) = pderiv 0 h ∧
      lineRestr K (pderiv 1 (incl 0 1 h)) = pderiv 1 h := by
  have h0 : ∀ u : MvPolynomial (Fin 2) (Fr K), lineRestr K (incl 0 1 u) = u :=
    restr_incl (by decide)
  induction h using MvPolynomial.induction_on with
  | C c =>
    rw [← algebraMap_eq, AlgHom.commutes]
    simp [algebraMap_eq]
  | add f g hf hg => simp only [map_add, hf.1, hf.2, hg.1, hg.2, and_self]
  | mul_X f m hf =>
    have h1 : incl (F := Fr K) 0 1 (X m) = X (if m = 0 then 0 else 1) := by
      fin_cases m <;> simp [incl]
    constructor <;>
    · simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, h0, hf.1, hf.2]
      rw [h1]
      fin_cases m <;> simp

/-- **Stationary points satisfy an equation over the ground field.** Let `γ` be an irreducible
binary form that is preserved by the moves which do not change the line. Suppose that in each of the
planes `X 3 = 0` and `X 2 = 0` there is a stable space of forms, not all zero on the plane, whose
restrictions to the line are multiples of `γ`. Then `γ` divides the restriction of a nonzero form
over the ground field. -/
theorem exists_equation_of_stationary [CharZero K] {m : ℕ}
    [IsFractionRing (MvPolynomial (Fin 2) (Fr K) ⧸ Ideal.span {γ}) E] [Algebra K E]
    [Algebra.EssFiniteType K E]
    (hKE : ∀ c : K, algebraMap K E c = evz γ E (C (algebraMap K (Fr K) c)))
    (hγ : γ ∈ Pol (Fin 2) (Fr K) m) (hirr : Irreducible γ)
    (hin : ∀ j l : Fin 4, (j = 0 ∨ j = 1) ∨ (l = 2 ∨ l = 3) →
      γ ∣ lineRestr K (move j l (incl 0 1 γ)))
    (hS : ∀ ν : Fin 4, ν = 2 ∨ ν = 3 → ∃ (n : ℕ) (S : Submodule (Fr K) (Sf K)),
      S ≤ Pol (Fin 4) (Fr K) n ∧ (∀ j l, j ≠ ν → ∀ f ∈ S, move j l f ∈ S) ∧
        (∀ f ∈ S, γ ∣ lineRestr K f) ∧ ∃ f ∈ S, f ∉ Ideal.span {(X ν : Sf K)}) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ γ ∣ lineMap K F := by
  have : CharZero (Fr K) := charZero_of_injective_algebraMap (algebraMap K (Fr K)).injective
  have hprime : (Ideal.span {γ}).IsPrime :=
    (Ideal.span_singleton_prime hirr.ne_zero).2 hirr.prime
  have : IsDomain (MvPolynomial (Fin 2) (Fr K) ⧸ Ideal.span {γ}) := Ideal.Quotient.isDomain _
  let ε : MvPolynomial (Fin 2) (Fr K) →+* E := evz γ E
  let T : Sf K →+* E := ε.comp (lineRestr K : Sf K →+* MvPolynomial (Fin 2) (Fr K))
  have hε : ∀ f, ε f = 0 ↔ γ ∣ f := fun f => evz_eq_zero
  have hT : ∀ f, T f = 0 ↔ γ ∣ lineRestr K f := fun f => hε _
  have hr0 : lineRestr K (X 0) = X 0 := by simp [restr]
  have hr1 : lineRestr K (X 1) = X 1 := by simp [restr]
  have hr2 : lineRestr K (X 2) = 0 := by simp [restr]
  have hr3 : lineRestr K (X 3) = 0 := by simp [restr]
  have hi0 : incl (F := Fr K) 0 1 (X 0) = X 0 := by simp [incl]
  have hi1 : incl (F := Fr K) 0 1 (X 1) = X 1 := by simp [incl]
  have hT2 : T (X 2) = 0 := (hT _).2 (by rw [hr2]; exact dvd_zero _)
  have hT3 : T (X 3) = 0 := (hT _).2 (by rw [hr3]; exact dvd_zero _)
  have hinc : ∀ u : MvPolynomial (Fin 2) (Fr K), lineRestr K (incl 0 1 u) = u :=
    restr_incl (by decide)
  have hTγ : T (incl 0 1 γ) = 0 := (hT _).2 (by rw [hinc])
  -- the first coordinate does not vanish
  have hp0 : T (X 0) ≠ 0 := by
    intro h
    have h1 := (hT _).1 h
    rw [hr0] at h1
    obtain ⟨u, hu⟩ := h1
    have h2 := congrArg (fun f => lineRestr K (move 0 1 (incl 0 1 f))) hu
    simp only [hi0, map_mul, Derivation.leibniz, smul_eq_mul, map_add, hinc, move_X, ite_true,
      hr1] at h2
    have h3 : γ ∣ X 1 := by
      rw [h2]
      exact dvd_add (dvd_mul_right _ _) (Dvd.dvd.mul_left (hin 0 1 (Or.inl (Or.inl rfl))) _)
    have h4 : (X 0 : MvPolynomial (Fin 2) (Fr K)) ∣ X 1 :=
      (((X_prime (R := Fr K) (i := (0 : Fin 2))).irreducible.dvd_iff.1 ⟨u, hu⟩).resolve_left
        hirr.not_isUnit).dvd.trans h3
    rw [X_dvd_X] at h4
    simp at h4
  -- the partial derivative does not vanish
  have hd1 : ε (pderiv 1 γ) ≠ 0 := by
    have hm : m ≠ 0 := by
      rintro rfl
      have h1 := hγ
      rw [mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
        totalDegree_eq_zero_iff_eq_C] at h1
      refine hirr.not_isUnit ?_
      rw [h1]
      refine (IsUnit.mk0 _ fun h3 => hirr.ne_zero ?_).map C
      rw [h1, h3, map_zero]
    have h1 : ∀ i, γ ∣ pderiv i γ → pderiv i γ = 0 := by
      rintro i ⟨u, hu⟩
      by_contra h0
      have h2 : pderiv i γ ∈ Pol (Fin 2) (Fr K) (m - 1) := IsHomogeneous.pderiv hγ
      rw [hu] at h2 h0
      obtain ⟨m', hm', h3, -⟩ := homogeneous_of_mul h2 h0
      have := IsHomogeneous.inj_right hγ h3 hirr.ne_zero
      omega
    intro h
    have h2 := h1 1 ((hε _).1 h)
    have h3 := IsHomogeneous.sum_X_mul_pderiv hγ
    rw [Fin.sum_univ_two, h2, mul_zero, add_zero] at h3
    have h4 := congrArg ε h3
    rw [map_mul, map_nsmul, (hε γ).2 dvd_rfl, smul_zero] at h4
    have h5 : ε (X 0) ≠ 0 := by
      have := hp0
      change ε (lineRestr K (X 0)) ≠ 0 at this
      rwa [hr0] at this
    have h6 := h1 0 ((hε _).1 ((mul_eq_zero.1 h4).resolve_left h5))
    rw [h6, mul_zero] at h3
    exact smul_ne_zero hm hirr.ne_zero h3.symm
  -- the derivations of the function field
  let w : Fin 4 → Fin 4 → E := fun j l =>
    -ε (lineRestr K (move j l (incl 0 1 γ))) / ε (pderiv 1 γ)
  have hw0 : ∀ j l : Fin 4, (j = 0 ∨ j = 1) ∨ (l = 2 ∨ l = 3) → w j l = 0 := by
    intro j l h
    change -ε _ / _ = 0
    rw [(hε _).2 (hin j l h), neg_zero, zero_div]
  have hD : ∀ j l, ∃ D : Derivation ℤ E E, ∀ a, D (ε a) =
      ε (lineRestr K (move j l (incl 0 1 a))) + ε (pderiv 1 a) * w j l := by
    intro j l
    obtain ⟨D, hD⟩ := exists_derivation_point (γ := γ) (E := E) (pointHom γ E j l (w j l))
      (fun a => by simp [pointHom]) (by
        ext
        · simpa [pointHom] using (hε γ).2 dvd_rfl
        · have : ε (lineRestr K (move j l (incl 0 1 γ))) + ε (pderiv 1 γ) * w j l = 0 := by
            change _ + _ * (-_ / _) = _
            rw [mul_div_cancel₀ _ hd1, add_neg_cancel]
          simpa [pointHom] using this)
    exact ⟨D, fun a => by rw [hD]; simp [pointHom, ε]⟩
  choose D hD using hD
  have hDC : ∀ j l c, D j l (T (C c)) = T (move j l (C c)) := by
    intro j l c
    have h1 : lineRestr K (C c) = C c := by rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
    have h2 : incl (F := Fr K) 0 1 (C c) = C c := by
      rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
    change D j l (ε (lineRestr K (C c))) = _
    rw [h1, hD, h2, pderiv_C, map_zero, zero_mul, add_zero]
    rfl
  have hω0 : ∀ j l, D j l (T (X 0)) - T (move j l (X 0)) = 0 := by
    intro j l
    change D j l (ε (lineRestr K (X 0))) - _ = 0
    rw [hr0, hD, hi0, pderiv_X_of_ne (by decide), map_zero, zero_mul, add_zero]
    exact sub_self _
  have hω1 : ∀ j l, D j l (T (X 1)) - T (move j l (X 1)) = w j l := by
    intro j l
    change D j l (ε (lineRestr K (X 1))) - _ = _
    rw [hr1, hD, hi1, pderiv_X_self, map_one, one_mul]
    exact add_sub_cancel_left _ _
  have hω2 : ∀ j l, D j l (T (X 2)) - T (move j l (X 2)) = if 2 = j then -T (X l) else 0 := by
    intro j l
    rw [hT2, map_zero, move_X, zero_sub]
    split_ifs <;> simp
  have hω3 : ∀ j l, D j l (T (X 3)) - T (move j l (X 3)) = if 3 = j then -T (X l) else 0 := by
    intro j l
    rw [hT3, map_zero, move_X, zero_sub]
    split_ifs <;> simp
  have hchain : ∀ j l f, D j l (T f) = T (move j l f) + (T (pderiv 1 f) * w j l +
      (T (pderiv 2 f) * (if 2 = j then -T (X l) else 0) +
        T (pderiv 3 f) * (if 3 = j then -T (X l) else 0))) := by
    intro j l f
    rw [point_chain (hDC j l) f, Fin.sum_univ_four, hω0, hω1, hω2, hω3]
    ring
  -- the point is stationary in both planes
  have hκ2 : w 2 0 * T (X 1) - w 2 1 * T (X 0) = 0 := by
    by_contra hne
    obtain ⟨n, S, h1, h2, h3, f, hf, hf'⟩ := hS 3 (Or.inr rfl)
    refine hf' (mem_span_of_moving (T := T) (μ := 2) (by decide) (by decide) (by decide) (by decide)
      hp0 hT2 hT3 (by decide) (by decide) (w := w 2) hne ?_ n S h1 h2
      (fun f hf => (hT f).2 (h3 f hf)) f hf)
    intro l _ f hf0 hf1
    have h4 := hchain 2 l f
    rw [hf0, hf1, map_zero, ite_eq_left rfl, ite_eq_right (by decide)] at h4
    linear_combination -h4
  have hκ3 : w 3 0 * T (X 1) - w 3 1 * T (X 0) = 0 := by
    by_contra hne
    obtain ⟨n, S, h1, h2, h3, f, hf, hf'⟩ := hS 2 (Or.inl rfl)
    refine hf' (mem_span_of_moving (T := T) (μ := 3) (by decide) (by decide) (by decide) (by decide)
      hp0 hT3 hT2 (by decide) (by decide) (w := w 3) hne ?_ n S h1 h2
      (fun f hf => (hT f).2 (h3 f hf)) f hf)
    intro l _ f hf0 hf1
    have h4 := hchain 3 l f
    rw [hf0, hf1, map_zero, ite_eq_left rfl, ite_eq_right (by decide)] at h4
    linear_combination -h4
  -- the coordinates of the point are dependent
  let Q : Fin 4 → E := fun k => T (phi K (X k))
  have hdep : ¬ AlgebraicIndependent K Q := by
    intro hQ
    obtain ⟨D₁, hD₁K, hD₁⟩ := exists_derivation_of_independent hQ fun k => T (C (gmat K k 1))
    -- subtract a combination of the moves to get a derivation that kills the frame
    let τ : Fr K →+* E := T.comp C
    have hτD : ∀ j l c, D j l (τ c) = τ (move₀ j l c) := fun j l c => by
      change D j l (T (C c)) = T (C _)
      rw [hDC, move_C]
    let c : Fin 4 → Fin 4 → E := fun j l => -∑ k, τ ((gmat K)⁻¹ j k) * D₁ (τ (gmat K k l))
    let D₂ : Derivation ℤ E E := D₁ - ∑ j, ∑ l, c j l • D j l
    have hD₂ : ∀ x, D₂ x = D₁ x - ∑ j, ∑ l, c j l * D j l x := by
      intro x
      simp only [D₂, Derivation.sub_apply, derivation_sum_apply, Derivation.smul_apply, smul_eq_mul]
    have hτ : ∀ x, D₂ (τ x) = 0 := by
      refine derivation_eq_zero (fun a => ?_) fun k m => ?_
      · rw [hD₂]
        simp only [hτD, move₀_algebraMap, map_zero, mul_zero, Finset.sum_const_zero, sub_zero]
        have h1 : lineRestr K (C (algebraMap K (Fr K) a)) = C (algebraMap K (Fr K) a) := by
          rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
        have h2 : τ (algebraMap K (Fr K) a) = algebraMap K E a := by
          rw [hKE]
          exact congrArg ε h1
        rw [h2]
        exact hD₁K a
      · rw [hD₂]
        have h1 : ∀ j, ∑ l, c j l * D j l (τ (gmat K k m)) = -(c j m * τ (gmat K k j)) := by
          intro j
          rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
          · rw [hτD, move₀_gmat, ite_eq_left rfl, map_neg, mul_neg]
          · intro l _ hl
            rw [hτD, move₀_gmat, ite_eq_right (Ne.symm hl), map_zero, mul_zero]
        simp only [h1, Finset.sum_neg_distrib, sub_neg_eq_add]
        have h2 : ∑ j, c j m * τ (gmat K k j) =
            -∑ k', τ ((gmat K * (gmat K)⁻¹) k k') * D₁ (τ (gmat K k' m)) := by
          simp only [c, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Matrix.mul_apply, map_sum,
            map_mul]
          rw [Finset.sum_comm]
          refine congrArg _ (Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun j _ => ?_)
          ring
        rw [h2, Matrix.mul_nonsing_inv _ (isUnit_det_gmat K)]
        simp [Matrix.one_apply]
    -- the velocity of the point in the frame
    let Ω : Fin 4 → E := fun i =>
      D₂ (T (X i)) + ∑ j, ∑ l, c j l * (D j l (T (X i)) - T (move j l (X i)))
    have hpd : ∀ k i, T (pderiv i (phi K (X k))) = τ (gmat K k i) := by
      intro k i
      rw [phi_X, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [Derivation.map_smul, pderiv_X_self, smul_eq_C_mul, mul_one]
        rfl
      · intro a _ ha
        rw [Derivation.map_smul, pderiv_X_of_ne ha, smul_zero]
    have hvel : ∀ k, τ (gmat K k 1) = ∑ i, τ (gmat K k i) * Ω i := by
      intro k
      have h1 := hD₂ (T (phi K (X k)))
      have h2 := hD₁ k
      change D₁ (T (phi K (X k))) = τ _ at h2
      have h3 := point_chain (T := T) (N := 0) (D := D₂) (fun a => by
        rw [Derivation.zero_apply, map_zero]
        exact hτ a) (phi K (X k))
      have h4 : ∀ j l, D j l (T (phi K (X k))) =
          ∑ i, τ (gmat K k i) * (D j l (T (X i)) - T (move j l (X i))) := by
        intro j l
        rw [point_chain (N := move j l) (hDC j l), move_phi, map_zero, zero_add]
        simp only [hpd]
      simp only [Derivation.zero_apply, map_zero, sub_zero, zero_add, hpd] at h3
      rw [h2, h3] at h1
      have h5 : ∑ j, ∑ l, c j l * D j l (T (phi K (X k))) = ∑ i, τ (gmat K k i) *
          ∑ j, ∑ l, c j l * (D j l (T (X i)) - T (move j l (X i))) := by
        simp only [h4, Finset.mul_sum]
        rw [Finset.sum_comm (t := Finset.univ (α := Fin 4))]
        refine Eq.trans ?_ (Finset.sum_comm)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        ring
      rw [h5] at h1
      simp only [Ω, mul_add, Finset.sum_add_distrib]
      rw [h1]
      ring
    have hΩ : ∀ i, Ω i = if i = 1 then 1 else 0 := by
      intro i
      have h1 : ∑ k, τ ((gmat K)⁻¹ i k) * τ (gmat K k 1) =
          ∑ k, τ ((gmat K)⁻¹ i k) * ∑ i', τ (gmat K k i') * Ω i' :=
        Finset.sum_congr rfl fun k _ => by rw [hvel k]
      have h2 : ∀ a, ∑ k, τ ((gmat K)⁻¹ i k) * τ (gmat K k a) = if i = a then 1 else 0 := by
        intro a
        have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_det_gmat K)) i) a
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        rw [← map_one τ, ← map_zero τ, ← apply_ite τ, ← this, map_sum]
        simp only [map_mul]
      rw [h2] at h1
      rw [h1]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← mul_assoc, ← Finset.sum_mul, h2]
      simp
    -- the velocity lies in a fixed plane
    have hγ2 : T (X 0) * D₂ (T (X 1)) = T (X 1) * D₂ (T (X 0)) := by
      have h3 := point_chain (T := T) (N := 0) (D := D₂) (fun a => by
        rw [Derivation.zero_apply, map_zero]
        exact hτ a) (incl 0 1 γ)
      simp only [Derivation.zero_apply, map_zero, sub_zero, zero_add, hTγ, Fin.sum_univ_four, hT2,
        hT3, mul_zero, add_zero] at h3
      have h4 : T (pderiv 0 (incl 0 1 γ)) = ε (pderiv 0 γ) := congrArg ε (restr_pderiv_incl γ).1
      have h5 : T (pderiv 1 (incl 0 1 γ)) = ε (pderiv 1 γ) := congrArg ε (restr_pderiv_incl γ).2
      rw [h4, h5] at h3
      have h6 := congrArg ε (IsHomogeneous.sum_X_mul_pderiv hγ)
      have h7 : ε (m • γ) = 0 := by
        rw [map_nsmul, (hε γ).2 dvd_rfl, smul_zero]
      have h8 : ε (X 0) = T (X 0) := congrArg ε hr0.symm
      have h9 : ε (X 1) = T (X 1) := congrArg ε hr1.symm
      rw [h7, Fin.sum_univ_two, map_add, map_mul, map_mul, h8, h9] at h6
      refine mul_left_cancel₀ hd1 ?_
      linear_combination -T (X 0) * h3 - D₂ (T (X 0)) * h6
    have hvan : ∀ j l, T (X 0) * (D j l (T (X 1)) - T (move j l (X 1))) -
        T (X 1) * (D j l (T (X 0)) - T (move j l (X 0))) +
          w 2 0 * (D j l (T (X 2)) - T (move j l (X 2))) +
            w 3 0 * (D j l (T (X 3)) - T (move j l (X 3))) = 0 := by
      intro j l
      rw [hω0, hω1, hω2, hω3]
      have hl : (l = 0 ∨ l = 1) ∨ (l = 2 ∨ l = 3) := by fin_cases l <;> simp
      have hj : (j = 0 ∨ j = 1) ∨ (j = 2 ∨ j = 3) := by fin_cases j <;> simp
      rcases hj with hj | rfl | rfl
      · rw [hw0 j l (Or.inl hj), ite_eq_right (by rcases hj with rfl | rfl <;> decide),
          ite_eq_right (by rcases hj with rfl | rfl <;> decide)]
        ring
      · rw [ite_eq_left rfl, ite_eq_right (by decide)]
        rcases hl with (rfl | rfl) | hl
        · ring
        · linear_combination -hκ2
        · rw [hw0 2 l (Or.inr hl)]
          rcases hl with rfl | rfl
          · rw [hT2]; ring
          · rw [hT3]; ring
      · rw [ite_eq_right (by decide), ite_eq_left rfl]
        rcases hl with (rfl | rfl) | hl
        · ring
        · linear_combination -hκ3
        · rw [hw0 3 l (Or.inr hl)]
          rcases hl with rfl | rfl
          · rw [hT2]; ring
          · rw [hT3]; ring
    have hzero : T (X 0) * Ω 1 - T (X 1) * Ω 0 + w 2 0 * Ω 2 + w 3 0 * Ω 3 = 0 := by
      have h1 : ∑ j, ∑ l, c j l * (T (X 0) * (D j l (T (X 1)) - T (move j l (X 1))) -
          T (X 1) * (D j l (T (X 0)) - T (move j l (X 0))) +
            w 2 0 * (D j l (T (X 2)) - T (move j l (X 2))) +
              w 3 0 * (D j l (T (X 3)) - T (move j l (X 3)))) = 0 :=
        Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => by rw [hvan, mul_zero]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        mul_left_comm (c _ _), ← Finset.mul_sum] at h1
      have h2 : D₂ (T (X 2)) = 0 := by rw [hT2, map_zero]
      have h3 : D₂ (T (X 3)) = 0 := by rw [hT3, map_zero]
      simp only [Ω, h2, h3, zero_add, mul_add, mul_sub, Finset.sum_sub_distrib]
      linear_combination h1 + hγ2
    rw [hΩ 0, hΩ 1, hΩ 2, hΩ 3] at hzero
    simp at hzero
    exact hp0 hzero
  have hQ : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ aeval Q F = 0 := by
    by_contra! h
    exact hdep ((injective_iff_map_eq_zero _).2 fun F hF => by
      by_contra h0
      exact h F h0 hF)
  obtain ⟨F, hF0, hF⟩ := hQ
  refine ⟨F, hF0, (hT _).1 ?_⟩
  rw [← hF]
  have h1 : T.comp (phi K) = (aeval Q : MvPolynomial (Fin 4) K →ₐ[K] E).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun k => ?_
    · rw [RingHom.comp_apply, phi_C]
      change _ = aeval Q (C a)
      rw [aeval_C, hKE]
      refine congrArg ε ?_
      change lineRestr K (C _) = _
      rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
    · change _ = aeval Q (X k)
      rw [aeval_X]
      rfl
  exact RingHom.congr_fun h1 F

/-- **Stationary factors come from the ground field**, in terms of forms. -/
theorem exists_form_of_stationary [CharZero K] {γ : MvPolynomial (Fin 2) (Fr K)} {m : ℕ}
    (hγ : γ ∈ Pol (Fin 2) (Fr K) m) (hirr : Irreducible γ)
    (hin : ∀ j l : Fin 4, (j = 0 ∨ j = 1) ∨ (l = 2 ∨ l = 3) →
      γ ∣ lineRestr K (move j l (incl 0 1 γ)))
    (hS : ∀ ν : Fin 4, ν = 2 ∨ ν = 3 → ∃ (n : ℕ) (S : Submodule (Fr K) (Sf K)),
      S ≤ Pol (Fin 4) (Fr K) n ∧ (∀ j l, j ≠ ν → ∀ f ∈ S, move j l f ∈ S) ∧
        (∀ f ∈ S, γ ∣ lineRestr K f) ∧ ∃ f ∈ S, f ∉ Ideal.span {(X ν : Sf K)}) :
    ∃ (n : ℕ), ∃ F ∈ Pol (Fin 4) K n, F ≠ 0 ∧ γ ∣ lineMap K F := by
  have hprime : (Ideal.span {γ}).IsPrime :=
    (Ideal.span_singleton_prime hirr.ne_zero).2 hirr.prime
  have : IsDomain (MvPolynomial (Fin 2) (Fr K) ⧸ Ideal.span {γ}) := Ideal.Quotient.isDomain _
  have : Algebra.EssFiniteType K (Fr K) :=
    inferInstanceAs (Algebra.EssFiniteType K (FractionRing (Par K)))
  have : Algebra.EssFiniteType K (MvPolynomial (Fin 2) (Fr K)) :=
    Algebra.EssFiniteType.comp K (Fr K) _
  have : Algebra.EssFiniteType K (FractionRing (MvPolynomial (Fin 2) (Fr K) ⧸ Ideal.span {γ})) :=
    inferInstance
  obtain ⟨F, hF0, hF⟩ := exists_equation_of_stationary
    (E := FractionRing (MvPolynomial (Fin 2) (Fr K) ⧸ Ideal.span {γ})) (fun c => rfl) hγ hirr hin hS
  obtain ⟨n, hn⟩ : ∃ n, homogeneousComponent n F ≠ 0 := by
    by_contra! h
    refine hF0 ?_
    rw [← sum_homogeneousComponent F]
    exact Finset.sum_eq_zero fun n _ => h n
  refine ⟨n, _, homogeneousComponent_isHomogeneous n F, hn, ?_⟩
  have h1 : homogeneousComponent n (lineMap K F) = lineMap K (homogeneousComponent n F) := by
    conv_lhs => rw [← sum_homogeneousComponent F, map_sum, map_sum]
    have h2 : ∀ i, homogeneousComponent n (lineMap K (homogeneousComponent i F)) =
        if n = i then lineMap K (homogeneousComponent i F) else 0 := fun i =>
      homogeneousComponent_of_mem (lineMap_mem (homogeneousComponent_isHomogeneous i F))
    simp only [h2, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h3
    · rfl
    · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
  rw [← h1]
  exact Ideal.mem_span_singleton.1
    (homogeneousComponent_mem_of_mem (span_isHomogeneous hγ) (Ideal.mem_span_singleton.2 hF) n)

end Point

end GorensteinFourSI
