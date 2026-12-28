import Conjectures.ZanelloLevelInterval.Vary

/-!
# Cubics with a common space of quadrics

Several cubics, each a sum of products of new variables with quadratic monomials from a common set,
and cubic monomials with all quadratic divisors in that set.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K]

variable {k : ℕ} {ι : Type*} {Q : ι → Finset (Fin k →₀ ℕ)}

/-- The variables: `k` base variables and one for each form and each of its quadrics. -/
abbrev Var (Q : ι → Finset (Fin k →₀ ℕ)) : Type _ := Fin k ⊕ Σ i, Q i

/-- A base monomial among all monomials. -/
noncomputable def low (Q : ι → Finset (Fin k →₀ ℕ)) (b : Fin k →₀ ℕ) : Var Q →₀ ℕ :=
  b.mapDomain Sum.inl

theorem low_injective : Function.Injective (low Q) := Finsupp.mapDomain_injective Sum.inl_injective

@[simp] theorem low_inl (b : Fin k →₀ ℕ) (i : Fin k) : low Q b (Sum.inl i) = b i :=
  Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ _

@[simp] theorem low_inr (b : Fin k →₀ ℕ) (x : Σ i, Q i) : low Q b (Sum.inr x) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

theorem low_add (b c : Fin k →₀ ℕ) : low Q (b + c) = low Q b + low Q c := Finsupp.mapDomain_add

theorem low_single (i : Fin k) (n : ℕ) :
    low Q (Finsupp.single i n) = Finsupp.single (Sum.inl i) n := Finsupp.mapDomain_single

variable [Fintype ι]

theorem degree_low (b : Fin k →₀ ℕ) : (low Q b).degree = b.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simp

/-- The cubic monomial of a quadric and its variable. -/
noncomputable def tall (i : ι) (q : Q i) : Var Q →₀ ℕ :=
  low Q q.1 + Finsupp.single (Sum.inr ⟨i, q⟩) 1

/-- The cubic form number `i`. -/
noncomputable def qform (K : Type*) [Field K] (Q : ι → Finset (Fin k →₀ ℕ)) (i : ι) :
    Fun (Var Q) K := ∑ q : Q i, lc K (tall i q)

omit [Fintype ι] in
theorem tall_inr (i j : ι) (q : Q i) (q' : Q j) [DecidableEq ι] :
    tall i q (Sum.inr ⟨j, q'⟩) = if (⟨i, q⟩ : Σ i, Q i) = ⟨j, q'⟩ then 1 else 0 := by
  classical
  rw [tall, Finsupp.add_apply, low_inr, zero_add, Finsupp.single_apply]
  simp only [Sum.inr.injEq]

omit [Fintype ι] in
theorem tall_injective {i j : ι} {q : Q i} {q' : Q j} (h : tall i q = tall j q') :
    (⟨i, q⟩ : Σ i, Q i) = ⟨j, q'⟩ := by
  classical
  have h1 := DFunLike.congr_fun h (Sum.inr ⟨j, q'⟩)
  rw [tall_inr, tall_inr, ite_eq_left rfl] at h1
  by_contra h2
  rw [ite_eq_right h2] at h1
  exact absurd h1 (by omega)

theorem degree_tall (hQ : ∀ i, ∀ q ∈ Q i, q.degree = 2) (i : ι) (q : Q i) :
    (tall i q).degree = 3 := by
  rw [tall, map_add, degree_low, Finsupp.degree_single, hQ i q q.2]

omit [Fintype ι] in
theorem lc_monomial [DecidableEq ι] (a b : Var Q →₀ ℕ) :
    lc K a (monomial b 1) = if b = a then 1 else 0 := by
  classical
  rw [lc_apply, coeff_monomial]

omit [Fintype ι] in
theorem qform_tall [DecidableEq ι] (i j : ι) (q : Q j) :
    qform K Q i (monomial (tall j q) 1) = if i = j then 1 else 0 := by
  classical
  rw [qform, LinearMap.sum_apply]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single q]
    · rw [lc_monomial, ite_eq_left rfl]
    · intro q' _ hq'
      rw [lc_monomial, ite_eq_right fun h => hq' ?_]
      have := tall_injective h
      simpa using this.symm
    · exact fun h => absurd (Finset.mem_univ q) h
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun q' _ => ?_
    rw [lc_monomial, ite_eq_right fun h' => h ?_]
    exact (congrArg Sigma.fst (tall_injective h')).symm

omit [Fintype ι] in
theorem qform_low (i : ι) (m : Fin k →₀ ℕ) : qform K Q i (monomial (low Q m) 1) = 0 := by
  classical
  rw [qform, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun q' _ => ?_
  rw [lc_monomial, ite_eq_right fun h' => ?_]
  have h1 := DFunLike.congr_fun h' (Sum.inr ⟨i, q'⟩)
  rw [low_inr, tall_inr, ite_eq_left rfl] at h1
  exact absurd h1 (by omega)

omit [Fintype ι] in
/-- Contraction by a new variable. -/
theorem con_side [DecidableEq ι] (i j : ι) (q : Q j) :
    con (X (Sum.inr ⟨j, q⟩)) (qform K Q i) = if i = j then lc K (low Q q.1) else 0 := by
  classical
  have h1 : ∀ q' : Q i, con (X (Sum.inr ⟨j, q⟩)) (lc K (tall i q')) =
      if (⟨i, q'⟩ : Σ i, Q i) = ⟨j, q⟩ then lc K (low Q q'.1) else 0 := by
    intro q'
    split_ifs with h
    · rw [← h]
      exact con_monomial_lc_add (low Q q'.1) _
    · refine con_monomial_lc_of_not_le ?_
      rw [Finsupp.single_le_iff, tall_inr, ite_eq_right h]
      omega
  rw [qform, map_sum, Finset.sum_congr rfl fun q' _ => h1 q']
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single q]
    · rw [ite_eq_left rfl]
    · intro q' _ hq'
      rw [ite_eq_right fun h => hq' (by simpa using h)]
    · exact fun h => absurd (Finset.mem_univ q) h
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun q' _ => ite_eq_right fun h' => h (congrArg Sigma.fst h')

omit [Fintype ι] in
/-- Contraction by a base variable that does not occur. -/
theorem con_base_eq_zero {i : ι} {v : Fin k} (h : ∀ q ∈ Q i, q v = 0) :
    con (X (Sum.inl v)) (qform K Q i) = 0 := by
  classical
  rw [qform, map_sum]
  refine Finset.sum_eq_zero fun q _ => con_monomial_lc_of_not_le ?_
  rw [Finsupp.single_le_iff, tall, Finsupp.add_apply, low_inl, h q q.2,
    Finsupp.single_eq_of_ne Sum.inl_ne_inr]
  omega

theorem coeff_linear {σ : Type*} (l : MvPolynomial σ K) (a : σ →₀ ℕ) (x : σ) :
    lc K (a + Finsupp.single x 1) (l * monomial a 1) = l.coeff (Finsupp.single x 1) := by
  rw [lc_apply, add_comm, coeff_mul_monomial, mul_one]

/-- The space spanned by the forms and by base monomials. -/
noncomputable def qspace (K : Type*) [Field K] (Q : ι → Finset (Fin k →₀ ℕ))
    (T : Finset (Fin k →₀ ℕ)) : Submodule K (Fun (Var Q) K) :=
  Submodule.span K (Set.range (Sum.elim (qform K Q) fun m : T => lc K (low Q m.1)))

variable {i₀ : ι} {T : Finset (Fin k →₀ ℕ)} {C : ι → Finset (Fin k)}

theorem qspace_finrank (hne : ∀ i, (Q i).Nonempty) :
    finrank K (qspace K Q T) = Fintype.card ι + T.card := by
  classical
  have hli : LinearIndependent K (Sum.elim (qform K Q) fun m : T => lc K (low Q m.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    simp only [Sum.elim_inl, Sum.elim_inr] at hc
    rintro (i | m)
    · obtain ⟨q, hq⟩ := hne i
      have h1 := LinearMap.congr_fun hc (monomial (tall i ⟨q, hq⟩) 1)
      rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply,
        Finset.sum_eq_single i, Finset.sum_eq_zero] at h1
      · rw [LinearMap.smul_apply, qform_tall, ite_eq_left rfl, smul_eq_mul, mul_one,
          add_zero] at h1
        exact h1
      · intro m _
        rw [LinearMap.smul_apply, lc_monomial, ite_eq_right fun h => ?_, smul_zero]
        have h2 := DFunLike.congr_fun h (Sum.inr ⟨i, ⟨q, hq⟩⟩)
        rw [low_inr, tall_inr, ite_eq_left rfl] at h2
        omega
      · intro j _ hj
        rw [LinearMap.smul_apply, qform_tall, ite_eq_right hj, smul_zero]
      · exact fun h => absurd (Finset.mem_univ i) h
    · have h1 := LinearMap.congr_fun hc (monomial (low Q m.1) 1)
      rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply,
        Finset.sum_eq_zero, Finset.sum_eq_single m] at h1
      · rw [LinearMap.smul_apply, lc_monomial, ite_eq_left rfl, smul_eq_mul, mul_one,
          zero_add] at h1
        exact h1
      · intro m' _ hm'
        rw [LinearMap.smul_apply, lc_monomial, ite_eq_right fun h => hm' ?_, smul_zero]
        exact Subtype.ext (low_injective h).symm
      · exact fun h => absurd (Finset.mem_univ m) h
      · intro j _
        rw [LinearMap.smul_apply, qform_low, smul_zero]
  rw [qspace, finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_coe]

theorem qspace_le (hQ : ∀ i, ∀ q ∈ Q i, q.degree = 2) (hT : ∀ m ∈ T, m.degree = 3) :
    qspace K Q T ≤ Form (Var Q) K 3 := by
  rw [qspace, Submodule.span_le]
  rintro _ ⟨i | m, rfl⟩
  · exact Submodule.sum_mem _ fun q _ => lc_mem_form (degree_tall hQ i q)
  · exact lc_mem_form (by rw [degree_low]; exact hT m m.2)

theorem qspace_radical (hdeg : ∀ i, ∀ q ∈ Q i, q.degree = 2)
    (hv : ∀ v, ∃ y, Finsupp.single v 1 + Finsupp.single y 1 ∈ Q i₀)
    {l : MvPolynomial (Var Q) K} (hl : l ∈ Pol (Var Q) K 1)
    (h : ∀ F ∈ qspace K Q T, con l F = 0) : l = 0 := by
  classical
  have hform : ∀ i, con l (qform K Q i) = 0 := fun i =>
    h _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
  refine linear_eq_zero hl fun x => ?_
  rcases x with v | ⟨i, q⟩
  · obtain ⟨y, hy⟩ := hv v
    let q : Q i₀ := ⟨_, hy⟩
    let a : Var Q →₀ ℕ := Finsupp.single (Sum.inl y) 1 + Finsupp.single (Sum.inr ⟨i₀, q⟩) 1
    have ha : tall i₀ q = a + Finsupp.single (Sum.inl v) 1 := by
      simp only [tall, a, q]
      rw [low_add, low_single, low_single]
      abel
    have h1 := LinearMap.congr_fun (hform i₀) (monomial a 1)
    rw [con_apply, qform, LinearMap.sum_apply, Finset.sum_eq_single q, ha, coeff_linear] at h1
    · exact h1
    · intro q' _ hq'
      rw [lc_apply, coeff_mul_monomial', ite_eq_right fun hle => hq' ?_]
      have h2 := hle (Sum.inr ⟨i₀, q⟩)
      rw [tall_inr] at h2
      simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne Sum.inr_ne_inl] at h2
      by_contra h3
      rw [ite_eq_right fun h4 => h3 (by simpa using h4)] at h2
      omega
    · exact fun h => absurd (Finset.mem_univ q) h
  · have h1 := LinearMap.congr_fun (hform i) (monomial (low Q q.1) 1)
    rw [con_apply, qform, LinearMap.sum_apply, Finset.sum_eq_single q, tall, coeff_linear] at h1
    · exact h1
    · intro q' _ hq'
      rw [lc_apply, coeff_mul_monomial', ite_eq_right fun hle => hq' ?_]
      have h2 : q.1 ≤ q'.1 := fun v => by
        have h3 := hle (Sum.inl v)
        rwa [tall, Finsupp.add_apply, low_inl, low_inl, Finsupp.single_eq_of_ne Sum.inl_ne_inr,
          add_zero] at h3
      have h3 := congrArg Finsupp.degree (tsub_add_cancel_of_le h2)
      rw [map_add, hdeg i _ q.2, hdeg i _ q'.2] at h3
      have h4 := tsub_add_cancel_of_le h2
      rw [(Finsupp.degree_eq_zero_iff _).1 (by omega : (q'.1 - q.1).degree = 0), zero_add] at h4
      exact Subtype.ext h4.symm
    · exact fun h => absurd (Finset.mem_univ q) h

theorem qspace_der [DecidableEq ι] (hsub : ∀ i, Q i ⊆ Q i₀) (hT : T ⊆ cubics (Q i₀))
    (hC : ∀ i, ∀ q ∈ Q i, ∀ v, q v ≠ 0 → v ∈ C i) :
    finrank K (Der 1 (qspace K Q T)) ≤ (Q i₀).card + ∑ i, (C i).card := by
  classical
  let B : Finset (Fun (Var Q) K) := (Q i₀).image (fun q => lc K (low Q q)) ∪
    Finset.univ.biUnion fun i => (C i).image fun v => con (X (Sum.inl v)) (qform K Q i)
  have hB1 : ∀ q ∈ Q i₀, lc K (low Q q) ∈ Submodule.span K (B : Set (Fun (Var Q) K)) :=
    fun q hq => Submodule.subset_span (Finset.mem_coe.2
      (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun q => lc K (low Q q)) hq)))
  have hle : Der 1 (qspace K Q T) ≤ Submodule.span K (B : Set (Fun (Var Q) K)) := by
    refine der_le.2 fun l hl F hF => ?_
    have h1 : Pol (Var Q) K 1 ≤ (Submodule.span K (B : Set (Fun (Var Q) K))).comap
        (con.flip F) := by
      rw [Pol, homogeneousSubmodule_one_eq_span_X, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      change con (X x) F ∈ Submodule.span K (B : Set (Fun (Var Q) K))
      rw [qspace] at hF
      induction hF using Submodule.span_induction with
      | mem F hF =>
        obtain ⟨i | m, rfl⟩ := hF
        · change con (X x) (qform K Q i) ∈ _
          rcases x with v | ⟨j, q⟩
          · by_cases hv : v ∈ C i
            · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_union_right _
                (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem
                  (fun v => con (X (Sum.inl v)) (qform K Q i)) hv⟩)))
            · rw [con_base_eq_zero fun q hq => by
                by_contra h0
                exact hv (hC i q hq v h0)]
              exact zero_mem _
          · rw [con_side]
            split_ifs
            · exact hB1 _ (hsub j q.2)
            · exact zero_mem _
        · change con (X x) (lc K (low Q m.1)) ∈ _
          have hm := (mem_cubics.1 (hT m.2)).2
          rcases x with v | x
          · by_cases hv : m.1 v = 0
            · have h2 : con (X (Sum.inl v)) (lc K (low Q m.1)) = 0 :=
                con_monomial_lc_of_not_le (by
                  rw [Finsupp.single_le_iff, low_inl, hv]; omega)
              rw [h2]
              exact zero_mem _
            · have h2 : con (X (Sum.inl v)) (lc K (low Q m.1)) =
                  lc K (low Q (m.1 - Finsupp.single v 1)) := by
                have h3 := con_monomial_lc_add (K := K) (low Q (m.1 - Finsupp.single v 1))
                  (Finsupp.single (Sum.inl v) 1)
                rwa [← low_single, ← low_add, tsub_add_cancel_of_le (single_le hv),
                  low_single] at h3
              rw [h2]
              exact hB1 _ (hm v hv)
          · have h2 : con (X (Sum.inr x)) (lc K (low Q m.1)) = 0 :=
              con_monomial_lc_of_not_le (by rw [Finsupp.single_le_iff, low_inr]; omega)
            rw [h2]
            exact zero_mem _
      | zero => rw [map_zero]; exact zero_mem _
      | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
      | smul c _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ c h1
    exact h1 hl
  refine (finrank_le_of_le_span B hle).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun i _ => Finset.card_image_le))))

/-- **Cubics with a common space of quadrics.** -/
theorem full_qspace (hdeg : ∀ i, ∀ q ∈ Q i, q.degree = 2) (hne : ∀ i, (Q i).Nonempty)
    (hsub : ∀ i, Q i ⊆ Q i₀) (hT : T ⊆ cubics (Q i₀))
    (hC : ∀ i, ∀ q ∈ Q i, ∀ v, q v ≠ 0 → v ∈ C i)
    (hv : ∀ v, ∃ y, Finsupp.single v 1 + Finsupp.single y 1 ∈ Q i₀) :
    ∃ a ≤ (Q i₀).card + ∑ i, (C i).card,
      ∃ W : Submodule K (Fun (Fin (k + ∑ i, (Q i).card)) K),
        Full W a (Fintype.card ι + T.card) := by
  classical
  have h : Full (qspace K Q T) (finrank K (Der 1 (qspace K Q T))) (Fintype.card ι + T.card) :=
    ⟨qspace_le hdeg fun m hm => (mem_cubics.1 (hT hm)).1, qspace_finrank hne, rfl,
      fun l hl h0 => qspace_radical hdeg hv hl h0⟩
  have ht : 0 < Fintype.card ι + T.card := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
    omega
  have h1 := level_of_full h ht
  have h2 : Fintype.card (Var Q) = k + ∑ i, (Q i).card := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    simp only [Fintype.card_coe]
  rw [h2] at h1
  exact ⟨_, qspace_der hsub hT hC, (exists_full h1).2⟩

end ZanelloLevelInterval
