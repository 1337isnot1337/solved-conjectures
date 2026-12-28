import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Conjectures.UnexpectedParametersAcyclic.Defs

/-!
# Hilbert functions of face rings and of their quotients by powers of the variables

The dimensions are numbers of monomials. The generating functions are sums over the faces.
-/

namespace UnexpectedParametersAcyclic

open Finset MvPolynomial HollebenSkeletonQuestions

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]
  {Δ : PreAbstractSimplicialComplex V}

omit [Fintype V] in
theorem hasExponents_stanleyReisnerIdeal (Δ : PreAbstractSimplicialComplex V) :
    HasExponents (stanleyReisnerIdeal K Δ) {u | ¬ IsFace Δ u.support} := by
  have h : stanleyReisnerIdeal K Δ =
      Ideal.span ((fun u => monomial u (1 : K)) '' (ind '' {s | ¬ IsFace Δ s})) := by
    rw [stanleyReisnerIdeal, facetIdeal, Set.image_image]
    congr 1
    exact Set.image_congr fun s _ => xσ_eq s
  intro f
  rw [h, mem_ideal_span_monomial_image]
  refine forall₂_congr fun u _ => ?_
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hle⟩ hu
    refine hs (hu.mono fun v hv => ?_)
    have := hle v
    rw [ind_apply, ite_eq_left hv] at this
    exact Finsupp.mem_support_iff.mpr (by omega)
  · intro hu
    refine ⟨_, ⟨u.support, hu, rfl⟩, fun v => ?_⟩
    rw [ind_apply]
    split_ifs with hv
    · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    · exact Nat.zero_le _

omit [Fintype V] in
theorem hasExponents_powerIdeal (Δ : PreAbstractSimplicialComplex V) (a : ℕ) :
    HasExponents (powerIdeal K Δ a) {u | (∃ v, a ≤ u v) ∨ ¬ IsFace Δ u.support} := by
  have h : powerIdeal K Δ a = Ideal.span ((fun u => monomial u (1 : K)) ''
      (ind '' {s | ¬ IsFace Δ s} ∪ Set.range fun v => Finsupp.single v a)) := by
    rw [powerIdeal, stanleyReisnerIdeal, facetIdeal, ← Ideal.span_union, Set.image_union,
      Set.image_image, ← Set.range_comp]
    congr 2
    · exact Set.image_congr fun s _ => xσ_eq s
    · congr 1; funext v; exact X_pow_eq_monomial
  intro f
  rw [h, mem_ideal_span_monomial_image]
  refine forall₂_congr fun u _ => ?_
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩ | ⟨v, rfl⟩, hle⟩
    · refine .inr fun hu => hs (hu.mono fun v hv => ?_)
      have := hle v
      rw [ind_apply, ite_eq_left hv] at this
      exact Finsupp.mem_support_iff.mpr (by omega)
    · exact .inl ⟨v, by simpa using hle v⟩
  · rintro (⟨v, hv⟩ | hu)
    · exact ⟨_, .inr ⟨v, rfl⟩, Finsupp.single_le_iff.mpr hv⟩
    · refine ⟨_, .inl ⟨u.support, hu, rfl⟩, fun v => ?_⟩
      rw [ind_apply]
      split_ifs with hv
      · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
      · exact Nat.zero_le _

omit [DecidableEq V] in
theorem finite_degree (j : ℕ) : {u : V →₀ ℕ | u.degree = j}.Finite := by
  classical
  refine ((univ : Finset V).finsuppAntidiag j).finite_toSet.subset fun u hu => ?_
  rw [mem_coe, mem_finsuppAntidiag]
  exact ⟨by rw [← hu, Finsupp.degree_eq_sum], subset_univ _⟩

omit [DecidableEq V] in
/-- The dimension of a graded piece of the quotient by a monomial ideal is the number of the
remaining monomials. -/
theorem finrank_gradedPiece {I : Ideal (MvPolynomial V K)} {E : Set (V →₀ ℕ)}
    (h : HasExponents I E) (j : ℕ) :
    Module.finrank K (gradedPiece I j) = {u | u ∉ E ∧ u.degree = j}.ncard := by
  classical
  have hfin : {u | u ∉ E ∧ u.degree = j}.Finite := (finite_degree j).subset fun u hu => hu.2
  have : Fintype {u | u ∉ E ∧ u.degree = j} := hfin.fintype
  let e : {u | u ∉ E ∧ u.degree = j} → MvPolynomial V K ⧸ I := fun u =>
    Ideal.Quotient.mkₐ K I (monomial u.1 1)
  have hli : LinearIndependent K e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg u
    have h1 : Ideal.Quotient.mk I (∑ t, g t • monomial t.1 (1 : K)) = 0 := by
      rw [map_sum, ← hg]; rfl
    rw [Ideal.Quotient.eq_zero_iff_mem, h] at h1
    by_contra hne
    refine u.2.1 (h1 u.1 (mem_support_iff.mpr ?_))
    rw [coeff_sum, sum_eq_single u]
    · simpa using hne
    · intro t _ htu
      have : t.1 ≠ u.1 := fun h => htu (Subtype.ext h)
      simp [coeff_monomial, this]
    · simp
  have hsp : gradedPiece I j = Submodule.span K (Set.range e) := by
    apply le_antisymm
    · rintro _ ⟨p, hp, rfl⟩
      rw [p.as_sum, map_sum]
      refine Submodule.sum_mem _ fun u hu => ?_
      have hd : u.degree = j := by
        by_contra h'
        exact mem_support_iff.mp hu (hp.coeff_eq_zero h')
      by_cases huE : u ∈ E
      · have : (monomial u (p.coeff u) : MvPolynomial V K) ∈ I := by
          rw [h]
          intro w hw
          rwa [mem_singleton.mp (support_monomial_subset hw)]
        have h0 : (Ideal.Quotient.mkₐ K I).toLinearMap (monomial u (p.coeff u)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr this
        rw [h0]; exact Submodule.zero_mem _
      · have h1 : (monomial u (p.coeff u) : MvPolynomial V K) = p.coeff u • monomial u 1 := by
          rw [smul_monomial, smul_eq_mul, mul_one]
        rw [h1, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨u, huE, hd⟩, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      exact ⟨_, isHomogeneous_monomial _ u.2.2, rfl⟩
  rw [hsp, finrank_span_eq_card hli, ← Nat.card_eq_fintype_card]
  rfl

/-! ### Generating functions -/

/-- The power series `∑ q^n` over the `n ≥ 1` with the property `Q`. -/
noncomputable def expSeries (Q : ℕ → Prop) : PowerSeries ℤ := by
  classical exact PowerSeries.mk fun n => if n ≠ 0 ∧ Q n then 1 else 0

omit [Fintype V] in
theorem coeff_expSeries_pow (Q : ℕ → Prop) (s : Finset V) (j : ℕ) :
    PowerSeries.coeff j (expSeries Q ^ #s) =
      {u : V →₀ ℕ | u.support = s ∧ (∀ v ∈ s, Q (u v)) ∧ u.degree = j}.ncard := by
  classical
  rw [← prod_const, PowerSeries.coeff_prod]
  have h1 : ∀ l ∈ s.finsuppAntidiag j, ∏ v ∈ s, PowerSeries.coeff (l v) (expSeries Q) =
      if ∀ v ∈ s, l v ≠ 0 ∧ Q (l v) then 1 else 0 := fun l _ => by
    simp only [expSeries, PowerSeries.coeff_mk]
    rw [prod_ite_zero, prod_const_one]
  rw [sum_congr rfl h1, sum_boole, ← Set.ncard_coe_finset]
  congr 2
  ext u
  simp only [coe_filter, mem_finsuppAntidiag, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h2, h3⟩, h4⟩
    have hs : u.support = s := h3.antisymm fun v hv => Finsupp.mem_support_iff.mpr (h4 v hv).1
    exact ⟨hs, fun v hv => (h4 v hv).2, by rw [← h2, Finsupp.degree_apply, hs]⟩
  · rintro ⟨rfl, h3, h4⟩
    exact ⟨⟨h4, Subset.rfl⟩, fun v hv => ⟨Finsupp.mem_support_iff.mp hv, h3 v hv⟩⟩

/-- The sum of a function of the size over all faces, with the empty face. -/
noncomputable def faceSum {R : Type*} [AddCommMonoid R] (Δ : PreAbstractSimplicialComplex V)
    (f : ℕ → R) : R := by
  classical exact ∑ s : Finset V with IsFace Δ s, f #s

omit [DecidableEq V] in
theorem faceSum_eq {R : Type*} [CommSemiring R] {N : ℕ} (hN : ∀ s, IsFace Δ s → #s < N)
    (f : ℕ → R) : faceSum Δ f = ∑ j ∈ range N, (faceCount Δ j : R) * f j := by
  classical
  rw [faceSum, ← sum_fiberwise_of_maps_to (t := range N) (g := card)]
  · refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl (g := fun _ => f j) fun s hs => by rw [(mem_filter.mp hs).2],
      sum_const, nsmul_eq_mul, filter_filter, faceCount, Set.ncard_eq_toFinset_card']
    simp
  · intro s hs
    simpa using hN s (by simpa using hs)

theorem ncard_exponents (Δ : PreAbstractSimplicialComplex V) (Q : ℕ → Prop) (j : ℕ) :
    ({u : V →₀ ℕ | (IsFace Δ u.support ∧ ∀ v ∈ u.support, Q (u v)) ∧ u.degree = j}.ncard : ℤ) =
      PowerSeries.coeff j (faceSum Δ fun k => expSeries Q ^ k) := by
  classical
  have hfin : {u : V →₀ ℕ | (IsFace Δ u.support ∧ ∀ v ∈ u.support, Q (u v)) ∧
      u.degree = j}.Finite := (finite_degree j).subset fun u hu => hu.2
  rw [faceSum, map_sum, Set.ncard_eq_toFinset_card _ hfin,
    card_eq_sum_card_fiberwise (f := Finsupp.support) (t := {s : Finset V | IsFace Δ s})]
  · push_cast
    refine sum_congr rfl fun s hs => ?_
    rw [coeff_expSeries_pow, ← Set.ncard_coe_finset]
    congr 2
    ext u
    simp only [coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨rfl, h2, h3⟩
    · rintro ⟨rfl, h2, h3⟩; exact ⟨⟨⟨(mem_filter.mp hs).2, h2⟩, h3⟩, rfl⟩
  · intro u hu
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq] at hu
    simpa using hu.1.1

/-- The generating function of the algebra `A(a)`. -/
theorem powerDim_eq (K : Type*) [Field K] (Δ : PreAbstractSimplicialComplex V) {a : ℕ} (ha : 0 < a)
    (j : ℕ) : (powerDim K Δ a j : ℤ) =
      PowerSeries.coeff j (faceSum Δ fun k => expSeries (· < a) ^ k) := by
  rw [← ncard_exponents, powerDim, finrank_gradedPiece (hasExponents_powerIdeal Δ a)]
  congr 2
  ext u
  simp only [Set.mem_ofPred_eq, not_or, not_exists, not_le, not_not]
  refine and_congr_left fun _ => ⟨fun h => ⟨h.2, fun v _ => h.1 v⟩, fun h => ⟨fun v => ?_, h.1⟩⟩
  by_cases hv : v ∈ u.support
  · exact h.2 v hv
  · rw [Finsupp.notMem_support_iff.mp hv]; exact ha

/-- The dimension of the part of degree `j` of the face ring. -/
noncomputable def faceDim (K : Type*) [Field K] (Δ : PreAbstractSimplicialComplex V) (j : ℕ) : ℕ :=
  Module.finrank K (gradedPiece (stanleyReisnerIdeal K Δ) j)

theorem faceDim_eq (K : Type*) [Field K] (Δ : PreAbstractSimplicialComplex V) (j : ℕ) :
    (faceDim K Δ j : ℤ) =
      PowerSeries.coeff j (faceSum Δ fun k => expSeries (fun _ => True) ^ k) := by
  rw [← ncard_exponents, faceDim, finrank_gradedPiece (hasExponents_stanleyReisnerIdeal Δ)]
  congr 2
  ext u
  simp

theorem expSeries_true_mul : expSeries (fun _ => True) * (1 - PowerSeries.X) = PowerSeries.X := by
  ext n
  rw [mul_sub, mul_one, map_sub]
  rcases n with _ | n
  · simp [expSeries]
  · rw [PowerSeries.coeff_succ_mul_X]
    rcases n with _ | n <;> simp [expSeries, PowerSeries.coeff_X]

/-- The `h`-polynomial is the numerator of the Hilbert series of the face ring of a complex whose
faces have at most `d + 1` elements. -/
theorem hilbertSeries_mul_one_sub_pow (K : Type*) [Field K] {d : ℕ}
    (hd : ∀ s ∈ Δ, #s ≤ d + 1) :
    PowerSeries.mk (fun j => (faceDim K Δ j : ℤ)) * (1 - PowerSeries.X) ^ (d + 1) =
      (hPolynomial Δ d : PowerSeries ℤ) := by
  have hN : ∀ s, IsFace Δ s → #s < d + 2 := by
    rintro s (rfl | hs)
    · simp
    · have := hd s hs; omega
  have h1 : PowerSeries.mk (fun j => (faceDim K Δ j : ℤ)) =
      faceSum Δ fun k => expSeries (fun _ => True) ^ k := by
    ext j; rw [PowerSeries.coeff_mk, faceDim_eq]
  rw [h1, faceSum_eq hN, sum_mul, hPolynomial, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : d + 1 = j + (d + 1 - j) := by have := mem_range.mp hj; omega
  rw [map_mul, map_mul, map_natCast, map_pow, map_pow, map_sub, map_one,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  nth_rw 1 [hj']
  rw [pow_add, mul_assoc, ← mul_assoc (expSeries _ ^ j), ← mul_pow, expSeries_true_mul, mul_assoc]

omit [DecidableEq V] in
theorem hPolynomial_eq_faceSum {d : ℕ} (hd : ∀ s ∈ Δ, #s ≤ d + 1) : hPolynomial Δ d =
    faceSum Δ fun j => Polynomial.X ^ j * (1 - Polynomial.X) ^ (d + 1 - j) := by
  rw [faceSum_eq (N := d + 2)]
  · exact sum_congr rfl fun j _ => mul_assoc _ _ _
  · rintro s (rfl | hs)
    · simp
    · have := hd s hs; omega

/-! ### Exponents one and two -/

theorem powerDim_two (K : Type*) [Field K] (Δ : PreAbstractSimplicialComplex V) (j : ℕ) :
    powerDim K Δ 2 j = faceCount Δ j := by
  have h1 : expSeries (· < 2) = PowerSeries.X := by
    ext n
    simp only [expSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X]
    congr 1
    simp only [eq_iff_iff]; omega
  have h := powerDim_eq K Δ two_pos j
  rw [h1, faceSum_eq (N := Fintype.card V + 1) fun s _ => Nat.lt_succ_of_le (card_le_univ s),
    map_sum] at h
  have h2 : ∀ k, PowerSeries.coeff j ((faceCount Δ k : PowerSeries ℤ) * PowerSeries.X ^ k) =
      if j = k then (faceCount Δ k : ℤ) else 0 := fun k => by
    rw [← nsmul_eq_mul, map_nsmul, PowerSeries.coeff_X_pow]; simp
  simp only [h2, sum_ite_eq, mem_range] at h
  split_ifs at h with hj
  · exact_mod_cast h
  · have h0 : faceCount Δ j = 0 := by
      rw [faceCount, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
      rintro s ⟨-, hs⟩
      have := card_le_univ s
      omega
    rw [h0]; exact_mod_cast h

/-! ### Finite length -/

omit [DecidableEq V] in
/-- If the ideal contains a power of each variable, then the quotient is finite-dimensional. -/
theorem finite_quotient {I : Ideal (MvPolynomial V K)} {a : ℕ} (h : ∀ v, X v ^ a ∈ I) :
    Module.Finite K (MvPolynomial V K ⧸ I) := by
  classical
  have hfin : {u : V →₀ ℕ | ∀ v, u v ≤ a}.Finite :=
    (Set.Finite.pi' fun _ : V => Set.finite_Iic a).preimage DFunLike.coe_injective.injOn
  refine ⟨⟨hfin.toFinset.image fun u => Ideal.Quotient.mkₐ K I (monomial u 1), ?_⟩⟩
  rw [eq_top_iff]
  rintro x -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mkₐ K I p ∈ _
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun u _ => ?_
  have h1 : (monomial u (p.coeff u) : MvPolynomial V K) = p.coeff u • monomial u 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul]
  refine Submodule.smul_mem _ _ ?_
  by_cases hu : ∀ v, u v ≤ a
  · exact Submodule.subset_span (by
      rw [coe_image]; exact ⟨u, by simpa using hu, rfl⟩)
  · push Not at hu
    obtain ⟨v, hv⟩ := hu
    have h2 : (monomial u 1 : MvPolynomial V K) ∈ I := by
      have : (monomial u 1 : MvPolynomial V K) =
          monomial (u - Finsupp.single v a) 1 * X v ^ a := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hv.le)]
      rw [this]
      exact I.mul_mem_left _ (h v)
    have h0 : Ideal.Quotient.mkₐ K I (monomial u 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h2
    rw [h0]; exact Submodule.zero_mem _

end UnexpectedParametersAcyclic
