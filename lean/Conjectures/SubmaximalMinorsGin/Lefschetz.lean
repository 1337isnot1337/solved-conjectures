import Conjectures.SubmaximalMinorsGin.Revlex
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Lefschetz properties from standard monomials

We continue with the setting of `TailFree`. The last `N - r` variables are a linear system of
parameters and a regular sequence. If the standard monomials in the first `r` variables satisfy a
combinatorial condition for the multiplication by powers of the last of these variables, the
quotient has the strong Lefschetz property. All this is transported along a linear change of
variables.
-/

namespace SubmaximalMinorsGin

open MvPolynomial Finset
open scoped MonomialOrder

variable {σ : Type*} {K : Type*} [Field K] {N : ℕ}

/-! ### Regular sequences, elementwise -/

theorem mem_smul_top_iff {A : Type*} [CommRing A] (J I : Ideal A) (f : A) :
    J.mkQ f ∈ (I • ⊤ : Submodule A (A ⧸ J)) ↔ f ∈ J ⊔ I := by
  have h : (I • ⊤ : Submodule A (A ⧸ J)) = Submodule.map J.mkQ I := by
    conv_rhs => rw [← Ideal.mul_top I, ← smul_eq_mul, Submodule.map_smul'']
    rw [Submodule.map_top, Submodule.range_mkQ]
  rw [h, ← Submodule.mem_comap, Submodule.comap_map_mkQ]

theorem isSMulRegular_of_forall {A : Type*} [CommRing A] {J I : Ideal A} {x : A}
    (h : ∀ f, x * f ∈ J ⊔ I → f ∈ J ⊔ I) :
    IsSMulRegular ((A ⧸ J) ⧸ (I • ⊤ : Submodule A (A ⧸ J))) x := by
  intro a b hab
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨a, rfl⟩ := J.mkQ_surjective a
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
  obtain ⟨b, rfl⟩ := J.mkQ_surjective b
  have h1 : Submodule.mkQ (I • ⊤ : Submodule A (A ⧸ J)) (J.mkQ (x * (a - b))) = 0 := by
    rw [← smul_eq_mul, map_smul, map_smul, map_sub, map_sub, smul_sub]
    exact sub_eq_zero.mpr hab
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_smul_top_iff] at h1
  have h2 := h _ h1
  rw [← mem_smul_top_iff, map_sub, ← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
    sub_eq_zero] at h2
  exact h2

theorem isRegular_ofFn {A : Type*} [CommRing A] {J : Ideal A} {D : ℕ} {θ : Fin D → A}
    (h : ∀ i f, θ i * f ∈ J ⊔ Ideal.span (θ '' {k | k < i}) →
      f ∈ J ⊔ Ideal.span (θ '' {k | k < i}))
    (h1 : J ⊔ Ideal.span (Set.range θ) ≠ ⊤) :
    RingTheory.Sequence.IsRegular (A ⧸ J) (List.ofFn θ) := by
  constructor
  · constructor
    intro i hi
    have hi' : i < D := by simpa using hi
    have e : Ideal.ofList ((List.ofFn θ).take i) = Ideal.span (θ '' {k | k < ⟨i, hi'⟩}) := by
      rw [Ideal.ofList]
      congr 1
      ext x
      simp only [Set.mem_ofPred_eq, List.mem_take_iff_getElem, List.getElem_ofFn, Set.mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, _⟩, Fin.mk_lt_mk.mpr (by omega), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j.1, by have := Fin.lt_def.mp hj; simp at this ⊢; omega, rfl⟩
    rw [e, List.getElem_ofFn]
    exact isSMulRegular_of_forall (h ⟨i, hi'⟩)
  · intro hc
    apply h1
    rw [Ideal.eq_top_iff_one, ← mem_smul_top_iff]
    have e : Ideal.ofList (List.ofFn θ) = Ideal.span (Set.range θ) := by
      rw [Ideal.ofList]
      congr 1
      ext x
      simp [List.mem_ofFn]
    rw [← e, ← hc]
    trivial

/-! ### The Krull dimension -/

namespace TailFree

variable {r : ℕ} {J : Ideal (MvPolynomial (Fin N) K)}

theorem sup_tail_ne_top (h : TailFree r J) (j : ℕ) : J ⊔ tail K N j ≠ ⊤ := by
  classical
  intro hc
  have h1 : (1 : MvPolynomial (Fin N) K) ∈ J ⊔ tail K N j := hc ▸ trivial
  refine one_ne_zero (eq_zero_of_std_tail h.hom h1 fun ν hν => ?_)
  rw [← C_1, ← monomial_zero'] at hν
  have := mem_singleton.mp (support_monomial_subset hν)
  subst this
  exact ⟨h.zero, fun _ _ => rfl⟩

theorem tail_succ {j : ℕ} (hj : j < N) :
    tail K N j = tail K N (j + 1) ⊔ Ideal.span {X ⟨j, hj⟩} := by
  rw [tail, tail, ← Ideal.span_union]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.eq_or_lt_of_le hi with h | h
    · exact .inr (by congr 1; exact Fin.ext h.symm)
    · exact .inl ⟨i, h, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨_, le_rfl, rfl⟩

theorem le_dim (h : TailFree r J) : ∀ k, r + k ≤ N →
    (k : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin N) K ⧸ (J ⊔ tail K N (r + k))) := by
  intro k
  induction k with
  | zero =>
    intro _
    have := Ideal.Quotient.nontrivial_iff.mpr (h.sup_tail_ne_top (r + 0))
    exact ringKrullDim_nonneg_of_nontrivial
  | succ k ih =>
    intro hk
    have hle : J ⊔ tail K N (r + (k + 1)) ≤ J ⊔ tail K N (r + k) := by
      rw [tail_succ (j := r + k) (by omega)]
      exact sup_le_sup_left le_sup_left _
    refine le_trans ?_ (ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle)
      (Ideal.Quotient.factor_surjective hle)
      (r := Ideal.Quotient.mk _ (X ⟨r + k, by omega⟩)) ?_ ?_)
    · push_cast
      gcongr
      exact ih (by omega)
    · rw [mem_nonZeroDivisors_iff_right]
      intro x hx
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_comm] at hx
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact h.mem_of_mul_mem (j := ⟨r + k, by omega⟩) (by simp) hx
    · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.mem_sup_right (Ideal.subset_span ⟨_, ?_, rfl⟩)
      simp

/-- The inclusion of the last `N - r` variables. -/
noncomputable def tailHom (r : ℕ) (J : Ideal (MvPolynomial (Fin N) K)) :
    MvPolynomial {i : Fin N // r ≤ i.1} K →ₐ[K] MvPolynomial (Fin N) K ⧸ J :=
  (Ideal.Quotient.mkₐ K J).comp (rename Subtype.val)

theorem mk_monomial_eq (r : ℕ) (J : Ideal (MvPolynomial (Fin N) K)) (ν : Fin N →₀ ℕ) (c : K) :
    Ideal.Quotient.mk J (monomial ν c) = (tailHom r J).toRingHom
      (monomial (ν.subtypeDomain fun i => r ≤ i.1) c) *
        Ideal.Quotient.mk J (monomial (low r ν) 1) := by
  have e1 : Finsupp.mapDomain Subtype.val (ν.subtypeDomain fun i => r ≤ i.1) + low r ν = ν := by
    ext i
    rw [Finsupp.add_apply, low_apply]
    by_cases hi : r ≤ i.1
    · rw [ite_eq_right (by omega), add_zero]
      have h2 := Finsupp.mapDomain_apply_of_injective (M := ℕ)
        (f := (Subtype.val : {i : Fin N // r ≤ i.1} → Fin N)) Subtype.val_injective
        (ν.subtypeDomain fun i => r ≤ i.1) ⟨i, hi⟩
      rw [Finsupp.subtypeDomain_apply] at h2
      exact h2
    · rw [ite_eq_left (by omega), Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hi),
        zero_add]
  change _ = Ideal.Quotient.mk J (rename Subtype.val _) * _
  rw [rename_monomial, ← map_mul, monomial_mul_monomial, mul_one, e1]

theorem finite_tailHom (h : TailFree r J) : (tailHom r J).toRingHom.Finite := by
  classical
  let _ : Algebra (MvPolynomial {i : Fin N // r ≤ i.1} K) (MvPolynomial (Fin N) K ⧸ J) :=
    (tailHom r J).toRingHom.toAlgebra
  change Module.Finite _ _
  refine ⟨⟨(h.fin.image fun ν => Ideal.Quotient.mk J (monomial ν 1)).toFinset, ?_⟩⟩
  rw [eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, h1, h2⟩ := exists_std_tail' h.hom N f
  have h0 : tail K N N = ⊥ := by
    rw [tail]
    have : {i : Fin N | N ≤ i.1} = ∅ := by ext i; simp
    rw [this, Set.image_empty, Ideal.span_empty]
  rw [h0, sup_bot_eq] at h2
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mpr h2, g.as_sum, map_sum]
  refine Submodule.sum_mem _ fun ν hν => ?_
  have e : Ideal.Quotient.mk J (monomial ν (g.coeff ν)) =
      (monomial (ν.subtypeDomain fun i => r ≤ i.1) (g.coeff ν) :
        MvPolynomial {i : Fin N // r ≤ i.1} K) • Ideal.Quotient.mk J (monomial (low r ν) 1) := by
    rw [Algebra.smul_def, mk_monomial_eq r J ν (g.coeff ν)]
    rfl
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [Set.Finite.coe_toFinset]
  refine ⟨low r ν, ⟨(h.free ν).mp (h1 ν hν).1, fun i hi => ?_⟩, rfl⟩
  rw [low_apply, ite_eq_right (by omega)]

theorem dim_le (h : TailFree r J) :
    ringKrullDim (MvPolynomial (Fin N) K ⧸ J) ≤ ((N - r : ℕ) : WithBot ℕ∞) := by
  let _ : Algebra (MvPolynomial {i : Fin N // r ≤ i.1} K) (MvPolynomial (Fin N) K ⧸ J) :=
    (tailHom r J).toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial {i : Fin N // r ≤ i.1} K)
      (MvPolynomial (Fin N) K ⧸ J) := ⟨h.finite_tailHom.to_isIntegral⟩
  have h1 : ringKrullDim (MvPolynomial (Fin N) K ⧸ J) ≤
      ringKrullDim (MvPolynomial {i : Fin N // r ≤ i.1} K) :=
    Order.krullDim_le_of_strictMono
      (PrimeSpectrum.comap (algebraMap _ (MvPolynomial (Fin N) K ⧸ J)))
      fun P Q hPQ => Ideal.IsIntegral.under_lt_under (I := P.asIdeal) (J := Q.asIdeal) hPQ
  refine h1.trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add]
  have : Nat.card {i : Fin N // r ≤ i.1} = N - r := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have e : (univ.filter fun i : Fin N => r ≤ i.1) =
        univ \ (univ.filter fun i : Fin N => i.1 < r) := by ext i; simp
    rw [e, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      Fin.card_filter_val_lt, min_eq_right h.le]
  rw [this]

theorem dim_eq (h : TailFree r J) :
    ringKrullDim (MvPolynomial (Fin N) K ⧸ J) = ((N - r : ℕ) : WithBot ℕ∞) := by
  refine le_antisymm h.dim_le ?_
  refine (h.le_dim (N - r) (by have := h.le; omega)).trans ?_
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor (le_sup_left : J ≤ _))
    (Ideal.Quotient.factor_surjective _)

theorem finite_quotient (h : TailFree r J) :
    Module.Finite K (MvPolynomial (Fin N) K ⧸ (J ⊔ tail K N r)) := by
  refine ⟨⟨(h.fin.image fun ν => Ideal.Quotient.mk (J ⊔ tail K N r) (monomial ν 1)).toFinset, ?_⟩⟩
  rw [eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, h1, h2⟩ := exists_std_tail' h.hom r f
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mpr h2, g.as_sum, map_sum]
  refine Submodule.sum_mem _ fun ν hν => ?_
  have e : Ideal.Quotient.mk (J ⊔ tail K N r) (monomial ν (g.coeff ν)) =
      g.coeff ν • Ideal.Quotient.mk (J ⊔ tail K N r) (monomial ν 1) := by
    rw [← Ideal.Quotient.mkₐ_eq_mk K, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [Set.Finite.coe_toFinset]
  exact ⟨ν, h1 ν hν, rfl⟩

/-! ### The Lefschetz condition -/

/-- The combinatorial Lefschetz condition: for standard monomials in the first `ℓ + 1` variables
and the multiplication by `Y ℓ ^ s` from degree `e` to degree `e + s`, all products are standard or
all targets are products. -/
def LefschetzCond (J : Ideal (MvPolynomial (Fin N) K)) (ℓ : Fin N) (s e : ℕ) : Prop :=
  (∀ ν ∈ std (revLex N) J, (∀ i : Fin N, ℓ.1 + 1 ≤ i.1 → ν i = 0) → ν.degree = e →
    Finsupp.single ℓ s + ν ∈ std (revLex N) J) ∨
  (∀ ν ∈ std (revLex N) J, (∀ i : Fin N, ℓ.1 + 1 ≤ i.1 → ν i = 0) → ν.degree = e + s → s ≤ ν ℓ)

theorem hasMaxRank (hJ : HomIdeal J) {ℓ : Fin N} {s e : ℕ} (h : LefschetzCond J ℓ s e) :
    HasMaxRank (J ⊔ tail K N (ℓ.1 + 1)) (X ℓ) s e := by
  classical
  rcases h with h | h
  · left
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    change Ideal.Quotient.mk _ a = Ideal.Quotient.mk _ b
    change Ideal.Quotient.mk _ (X ℓ) ^ s * Ideal.Quotient.mk _ a =
      Ideal.Quotient.mk _ (X ℓ) ^ s * Ideal.Quotient.mk _ b at hab
    rw [← map_pow, ← map_mul, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← mul_sub] at hab
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    have hab' : (a - b).IsHomogeneous e := IsHomogeneous.sub ha hb
    obtain ⟨g, h1, h2, h3⟩ := exists_std_tail hJ (ℓ.1 + 1) hab'
    have h4 : monomial (Finsupp.single ℓ s) 1 * g ∈ J ⊔ tail K N (ℓ.1 + 1) := by
      have := Ideal.sub_mem _ hab (Ideal.mul_mem_left _ (X ℓ ^ s) h3)
      rwa [← mul_sub, sub_sub_cancel, X_pow_eq_monomial] at this
    have h5 : monomial (Finsupp.single ℓ s) 1 * g = 0 := by
      refine eq_zero_of_std_tail hJ h4 fun ν hν => ?_
      rw [mem_support_iff, coeff_monomial_mul'] at hν
      split_ifs at hν with hle
      · rw [one_mul] at hν
        obtain ⟨h6, h7⟩ := h2 _ (mem_support_iff.mpr hν)
        have hd : (ν - Finsupp.single ℓ s).degree = e := by
          by_contra hc
          exact hν (h1.coeff_eq_zero hc)
        have h8 := h _ h6 h7 hd
        rw [add_tsub_cancel_of_le hle] at h8
        refine ⟨h8, fun i hi => ?_⟩
        have h9 := h7 i hi
        rwa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by rintro rfl; omega), tsub_zero] at h9
      · exact absurd rfl hν
    have h6 : g = 0 := (mul_eq_zero.mp h5).resolve_left (by simp)
    rwa [h6, sub_zero] at h3
  · right
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, h1, h2, h3⟩ := exists_std_tail hJ (ℓ.1 + 1) (hf : f.IsHomogeneous (e + s))
    have hle : ∀ ν ∈ g.support, Finsupp.single ℓ s ≤ ν := by
      intro ν hν
      rw [Finsupp.single_le_iff]
      refine h ν (h2 ν hν).1 (h2 ν hν).2 ?_
      by_contra hc
      exact mem_support_iff.mp hν (h1.coeff_eq_zero hc)
    refine ⟨Ideal.Quotient.mk _ (∑ ν ∈ g.support,
      monomial (ν - Finsupp.single ℓ s) (g.coeff ν)), ⟨_, ?_, rfl⟩, ?_⟩
    · refine IsHomogeneous.sum _ _ _ fun ν hν => isHomogeneous_monomial _ ?_
      have hd : ν.degree = e + s := by
        by_contra hc
        exact mem_support_iff.mp hν (h1.coeff_eq_zero hc)
      have := congrArg Finsupp.degree (tsub_add_cancel_of_le (hle ν hν))
      rw [map_add, Finsupp.degree_single] at this
      omega
    · change Ideal.Quotient.mk _ (X ℓ) ^ s * Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ f
      rw [← map_pow, ← map_mul, eq_comm, X_pow_eq_monomial, mul_sum]
      have e1 : ∑ ν ∈ g.support, monomial (Finsupp.single ℓ s) 1 *
          monomial (ν - Finsupp.single ℓ s) (g.coeff ν) = g := by
        conv_rhs => rw [g.as_sum]
        refine sum_congr rfl fun ν hν => ?_
        rw [monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (hle ν hν)]
      rw [e1]
      exact Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mpr h3

end TailFree

/-! ### Linear changes of variables -/

theorem subst_X (g : Matrix σ (Fin N) K) (s : σ) :
    subst g (X s) = ∑ j, C (g s j) * X j := aeval_X _ _

theorem isHomogeneous_subst {τ : Type*} [Fintype τ] (g : Matrix σ τ K) {f : MvPolynomial σ K}
    {n : ℕ} (hf : f.IsHomogeneous n) : (subst g f).IsHomogeneous n := by
  have := hf.aeval (fun s => ∑ j, C (g s j) * X j : σ → MvPolynomial τ K) (n := 1)
    fun s => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
  rwa [one_mul] at this

theorem homogeneousComponent_subst {τ : Type*} [Fintype τ] (g : Matrix σ τ K)
    (f : MvPolynomial σ K) (n : ℕ) :
    homogeneousComponent n (subst g f) = subst g (homogeneousComponent n f) := by
  conv_lhs => rw [← sum_homogeneousComponent f, map_sum, map_sum]
  have h : ∀ i ∈ range (f.totalDegree + 1),
      homogeneousComponent n (subst g (homogeneousComponent i f)) =
        if n = i then subst g (homogeneousComponent n f) else 0 := by
    intro i _
    rw [homogeneousComponent_of_mem (isHomogeneous_subst g
      (homogeneousComponent_isHomogeneous i f))]
    split_ifs with hi
    · rw [hi]
    · rfl
  rw [sum_congr rfl h, sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by rw [mem_range] at hn; omega), map_zero]

theorem homIdeal_map_subst (g : Matrix σ (Fin N) K) (hg : Function.Surjective (subst g))
    {I : Ideal (MvPolynomial σ K)} (hI : HomIdeal I) : HomIdeal (I.map (subst g)) := by
  intro f hf n
  obtain ⟨h, h1, rfl⟩ := (Ideal.mem_map_iff_of_surjective (subst g) hg).mp hf
  rw [homogeneousComponent_subst]
  exact Ideal.mem_map_of_mem _ (hI h h1 n)

theorem finite_of_equiv {A B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (φ : A ≃ₐ[K] B) {Q : Ideal A} {Q' : Ideal B} (h : Q' = Q.map (φ : A →+* B))
    (h' : Module.Finite K (B ⧸ Q')) : Module.Finite K (A ⧸ Q) :=
  Module.Finite.equiv (Ideal.quotientEquivAlg Q Q' φ h).symm.toLinearEquiv

/-- Transport of the strong Lefschetz property along an invertible linear change of variables. -/
theorem hasSLP_of_subst {I : Ideal (MvPolynomial σ K)} {g : Matrix σ (Fin N) K}
    (hg : Function.Bijective (subst g)) (ℓ : Fin N)
    (h : TailFree (ℓ.1 + 1) (I.map (subst g)))
    (hL : ∀ s e, TailFree.LefschetzCond (I.map (subst g)) ℓ s e) : HasSLP I := by
  set φ : MvPolynomial σ K ≃ₐ[K] MvPolynomial (Fin N) K := AlgEquiv.ofBijective (subst g) hg
  have hφ : ∀ f, φ f = subst g f := fun _ => rfl
  have hsymm : ∀ {n : ℕ} {f : MvPolynomial (Fin N) K}, f.IsHomogeneous n →
      (φ.symm f).IsHomogeneous n := by
    intro n f hf
    have : homogeneousComponent n (φ.symm f) = φ.symm f := by
      apply φ.injective
      rw [hφ, ← homogeneousComponent_subst, ← hφ, φ.apply_symm_apply,
        homogeneousComponent_eq_self hf]
    rw [← this]
    exact homogeneousComponent_isHomogeneous _ _
  have hmap : ∀ (I' : Ideal (MvPolynomial σ K)) (f), φ f ∈ I'.map (subst g) ↔ f ∈ I' := by
    intro I' f
    constructor
    · intro hf
      obtain ⟨f', h1, h2⟩ := (Ideal.mem_map_iff_of_surjective (subst g) hg.2).mp hf
      rwa [← hg.1 (h2 : subst g f' = subst g f)]
    · exact fun hf => Ideal.mem_map_of_mem _ hf
  set θ : Fin (N - (ℓ.1 + 1)) → MvPolynomial σ K :=
    fun i => φ.symm (X ⟨N - 1 - i.1, by omega⟩)
  have hθ : ∀ i, φ (θ i) = X ⟨N - 1 - i.1, by omega⟩ := fun i => φ.apply_symm_apply _
  -- the images of the ideals generated by `θ`
  have hspan : ∀ k ≤ N - (ℓ.1 + 1), (I ⊔ Ideal.span (θ '' {i | i.1 < k})).map (subst g) =
      I.map (subst g) ⊔ tail K N (N - k) := by
    intro k hk
    rw [Ideal.map_sup, Ideal.map_span, tail]
    congr 2
    ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨_, by change N - k ≤ N - 1 - i.1; omega, (hθ i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨_, ⟨⟨N - 1 - i.1, by omega⟩, by change N - 1 - i.1 < k; omega, rfl⟩, ?_⟩
      refine (hθ _).trans ?_
      congr 1
      apply Fin.ext
      change N - 1 - (N - 1 - i.1) = i.1
      omega
  have hrange : (I ⊔ Ideal.span (Set.range θ)).map (subst g) =
      I.map (subst g) ⊔ tail K N (ℓ.1 + 1) := by
    have h1 := hspan _ le_rfl
    have h2 : θ '' {i | i.1 < N - (ℓ.1 + 1)} = Set.range θ := by
      rw [← Set.image_univ]
      congr 1
      ext i
      simp
    rw [h2] at h1
    rwa [show N - (N - (ℓ.1 + 1)) = ℓ.1 + 1 by omega] at h1
  have hdim : ringKrullDim (MvPolynomial σ K ⧸ I) =
      ringKrullDim (MvPolynomial (Fin N) K ⧸ I.map (subst g)) :=
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv I _ φ.toRingEquiv rfl)
  set Q := I ⊔ Ideal.span (Set.range θ)
  refine ⟨N - (ℓ.1 + 1), θ, φ.symm (X ℓ), ⟨fun i => hsymm (isHomogeneous_X K _), ?_, ?_, ?_⟩,
    hsymm (isHomogeneous_X K _), fun s e => ?_⟩
  · rw [hdim, h.dim_eq]
  · have h1 := h.finite_quotient
    rw [← hrange] at h1
    exact finite_of_equiv φ rfl h1
  · refine isRegular_ofFn (fun i f hf => ?_) fun hc => ?_
    · have e1 : {k : Fin (N - (ℓ.1 + 1)) | k < i} = {k | k.1 < i.1} := rfl
      rw [e1] at hf ⊢
      rw [← hmap, hspan _ i.2.le] at hf ⊢
      rw [map_mul, hθ] at hf
      have e2 : N - i.1 = N - 1 - i.1 + 1 := by omega
      rw [e2] at hf ⊢
      exact h.mem_of_mul_mem (j := ⟨N - 1 - i.1, by omega⟩)
        (by change ℓ.1 + 1 ≤ N - 1 - i.1; omega) hf
    · refine h.sup_tail_ne_top (ℓ.1 + 1) ?_
      rw [← hrange, show Q = ⊤ from hc, Ideal.map_top]
  · have h1 := TailFree.hasMaxRank h.hom (hL s e)
    rw [← hrange] at h1
    have hL' : φ (φ.symm (X ℓ)) = X ℓ := φ.apply_symm_apply _
    rcases h1 with h1 | h1
    · left
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      change Ideal.Quotient.mk _ a = Ideal.Quotient.mk _ b
      change Ideal.Quotient.mk _ _ ^ s * Ideal.Quotient.mk _ a =
        Ideal.Quotient.mk _ _ ^ s * Ideal.Quotient.mk _ b at hab
      rw [← map_pow, ← map_mul, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← hmap] at hab
      rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← hmap, map_sub,
        ← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      refine h1 ⟨φ a, isHomogeneous_subst g ha, rfl⟩ ⟨φ b, isHomogeneous_subst g hb, rfl⟩ ?_
      change Ideal.Quotient.mk _ _ ^ s * Ideal.Quotient.mk _ (φ a) =
        Ideal.Quotient.mk _ _ ^ s * Ideal.Quotient.mk _ (φ b)
      rw [← map_pow, ← map_mul, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      rwa [map_sub, map_mul, map_mul, map_pow, hL'] at hab
    · right
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨_, ⟨b, hb, rfl⟩, hb'⟩ := h1 ⟨φ f, isHomogeneous_subst g hf, rfl⟩
      refine ⟨Ideal.Quotient.mk _ (φ.symm b), ⟨φ.symm b, hsymm hb, rfl⟩, ?_⟩
      change Ideal.Quotient.mk _ _ ^ s * Ideal.Quotient.mk _ b = Ideal.Quotient.mk _ (φ f) at hb'
      change Ideal.Quotient.mk _ _ ^ s * Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ f
      rw [← map_pow, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hb' ⊢
      rw [← hmap, map_sub, map_mul, map_pow, hL', φ.apply_symm_apply]
      exact hb'

end SubmaximalMinorsGin
