import Mathlib.Algebra.CharP.Lemmas
import Conjectures.HollebenSkeletonQuestions.Algebra
import Conjectures.HollebenSkeletonQuestions.Graphs
import Conjectures.HollebenSkeletonQuestions.Topology
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization

/-!
# Three questions of Holleben on skeleta of simplicial complexes

The final statements for Questions 8.1, 8.3 and 8.4 of
[Holleben](https://arxiv.org/abs/2404.12471). The definitions are in
`Conjectures.HollebenSkeletonQuestions.Defs`. All vertex sets are finite.
-/

namespace HollebenSkeletonQuestions

open Finset

section Graphs

variable {V : Type*} [Fintype V] [DecidableEq V] (K : Type*) [Field K]

/-- **Theorem 1.** Let `Δ` be the independence complex of a graph `G` and `k ≥ 2`. Then
`sdefect(J_k, 2) ≥ f_k`, with equality if and only if every induced subgraph with independence
number `k` is split at the core. Equality always holds if `G` is bipartite. -/
theorem theorem_one (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    fNumber (independenceComplex G) k ≤ sdefect (skeletonIdeal K (independenceComplex G) k) 2 ∧
    (sdefect (skeletonIdeal K (independenceComplex G) k) 2 = fNumber (independenceComplex G) k ↔
      ∀ T : Finset V, (G.induce (T : Set V)).indepNum = k →
        SplitAtCore (G.induce (T : Set V))) ∧
    (G.IsBipartite →
      sdefect (skeletonIdeal K (independenceComplex G) k) 2 = fNumber (independenceComplex G) k) :=
  ⟨fNumber_le_sdefect K G hk, sdefect_eq_fNumber_iff K G hk,
    fun hG => sdefect_eq_fNumber_of_isBipartite K G hG hk⟩

omit [DecidableEq V] in
/-- The dimension of the independence complex of a graph is `α(G) - 1`. -/
theorem dim_independenceComplex (G : SimpleGraph V) :
    dim (independenceComplex G) = G.indepNum - 1 := by
  have hle : ∀ d ∈ {d | ∃ s ∈ independenceComplex G, #s = d + 1}, d ≤ G.indepNum - 1 := by
    rintro d ⟨s, hs, hc⟩
    have := hs.2.card_le_indepNum
    omega
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  rcases Nat.eq_zero_or_pos G.indepNum with h0 | hpos
  · have h : dim (independenceComplex G) ≤ G.indepNum - 1 := by
      rcases Set.eq_empty_or_nonempty {d | ∃ s ∈ independenceComplex G, #s = d + 1} with h | h
      · rw [dim, h, csSup_empty]; exact Nat.zero_le _
      · exact csSup_le h hle
    omega
  · have hmem : G.indepNum - 1 ∈ {d | ∃ s ∈ independenceComplex G, #s = d + 1} :=
      ⟨s, ⟨card_pos.mp (hs.2 ▸ hpos), hs.1⟩, by rw [hs.2]; omega⟩
    exact le_antisymm (csSup_le ⟨_, hmem⟩ hle) (le_csSup ⟨_, hle⟩ hmem)

/-- For a bipartite graph `μ_2(Δ, t) = f_2 t^3 + ⋯ + f_d t^(d+1)`. -/
theorem symbolicDefectPolynomial_of_isBipartite (G : SimpleGraph V) (hG : G.IsBipartite) :
    symbolicDefectPolynomial K (independenceComplex G) 2 =
      ∑ k ∈ Icc 2 (dim (independenceComplex G)),
        Polynomial.monomial (k + 1) (fNumber (independenceComplex G) k) :=
  sum_congr rfl fun k hk => by
    rw [sdefect_eq_fNumber_of_isBipartite K G hG (mem_Icc.mp hk).1]

/-- **Question 8.1.** For the independence complex of a forest the coefficients of `μ_2` are the
numbers of independent sets. -/
theorem question_8_1 (G : SimpleGraph V) (hG : G.IsAcyclic) :
    symbolicDefectPolynomial K (independenceComplex G) 2 =
      ∑ k ∈ Icc 2 (dim (independenceComplex G)),
        Polynomial.monomial (k + 1) (fNumber (independenceComplex G) k) :=
  symbolicDefectPolynomial_of_isBipartite K G hG.isBipartite

end Graphs

section Sphere

variable (K : Type*) [Field K]

/-- **Theorem 2.** For the join of the boundaries of two tetrahedra and all sufficiently large `m`,
`sdefect(J_2, m) > sdefect(J_3, m) < sdefect(J_4, m)`. -/
theorem theorem_two : ∃ M : ℕ, ∀ m, M ≤ m →
    sdefect (skeletonIdeal K twoTetrahedra 2) m > sdefect (skeletonIdeal K twoTetrahedra 3) m ∧
      sdefect (skeletonIdeal K twoTetrahedra 3) m <
        sdefect (skeletonIdeal K twoTetrahedra 4) m :=
  sdefect_comparison K

/-- The join of the boundaries of two tetrahedra is a triangulation of the sphere `S^5`. -/
theorem twoTetrahedra_sphere : Nonempty (realization twoTetrahedra ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) :=
  ⟨realizationHomeomorph⟩

theorem coeff_symbolicDefectPolynomial {V : Type*} (Δ : PreAbstractSimplicialComplex V)
    (m : ℕ) {k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ dim Δ) :
    (symbolicDefectPolynomial K Δ m).coeff (k + 1) = sdefect (skeletonIdeal K Δ k) m := by
  rw [symbolicDefectPolynomial, Polynomial.finsetSum_coeff, sum_eq_single k]
  · simp
  · intro l _ hne
    simp [Polynomial.coeff_monomial, hne]
  · intro h
    exact absurd (mem_Icc.mpr ⟨h2, hk⟩) h

/-- The coefficients of `μ_m` for the join of the boundaries of two tetrahedra are not
asymptotically quasi-unimodal. -/
theorem not_asymptoticallyQuasiUnimodal_twoTetrahedra :
    ¬ AsymptoticallyQuasiUnimodal K twoTetrahedra := by
  rintro ⟨p, hp, M, hM⟩
  obtain ⟨M', hM'⟩ := theorem_two K
  have hle : M + M' ≤ p * (M + M') := Nat.le_mul_of_pos_left _ hp
  obtain ⟨j, hmono, hanti⟩ := hM (p * (M + M')) (by omega) (dvd_mul_right _ _)
  obtain ⟨h1, h2⟩ := hM' (p * (M + M')) (by omega)
  have hd := dim_twoTetrahedra
  rw [← coeff_symbolicDefectPolynomial K twoTetrahedra _ (by norm_num) (by omega),
    ← coeff_symbolicDefectPolynomial K twoTetrahedra _ (by norm_num) (by omega)] at h1 h2
  rcases le_total j 4 with hj | hj
  · exact absurd (hanti (Set.mem_Ici.mpr hj) (Set.mem_Ici.mpr (by omega : j ≤ 5)) (by norm_num))
      (not_le.mpr h2)
  · exact absurd (hmono (Set.mem_Iic.mpr (by omega : 3 ≤ j)) (Set.mem_Iic.mpr hj) (by norm_num))
      (not_le.mpr h1)

/-- **Question 8.3** has a negative answer over every field. -/
theorem question_8_3 : ¬ ∀ (V : Type) [Fintype V] (Δ : PreAbstractSimplicialComplex V),
    AsymptoticallyQuasiUnimodal K Δ :=
  fun h => not_asymptoticallyQuasiUnimodal_twoTetrahedra K (h Vtx twoTetrahedra)

end Sphere

section Forests

variable {V : Type*} [Fintype V] [DecidableEq V] (K : Type*) [Field K]
  {Δ : PreAbstractSimplicialComplex V} {N : ℕ}

omit [DecidableEq V] in
theorem strongLefschetz_of_maps (h : ∀ i j,
    (2 * i + j ≤ N →
      Function.Injective (mulPow (squarefreeIdeal K Δ) (sumX_isHomogeneous V K) i j)) ∧
    (N + 1 ≤ 2 * i + j →
      Function.Surjective (mulPow (squarefreeIdeal K Δ) (sumX_isHomogeneous V K) i j))) :
    StrongLefschetzProperty (squarefreeIdeal K Δ) :=
  ⟨sumX V K, sumX_isHomogeneous V K, fun i j => by
    rcases Nat.lt_or_ge N (2 * i + j) with hij | hij
    · exact .inr ((h i j).2 hij)
    · exact .inl ((h i j).1 hij)⟩

/-- **Theorem 3.** Let `K` have characteristic zero and let `Δ` be a quasi-forest whose facets all
have `N` elements. Multiplication by `L ^ j` from degree `i` to degree `i + j` of `A(Δ)` is
injective for `2 i + j ≤ N` and surjective for `2 i + j ≥ N + 1`. In particular `A(Δ)` has the
strong Lefschetz property. -/
theorem theorem_three [CharZero K] (hΔ : IsQuasiForest Δ) (hN : ∀ F, IsFacet Δ F → #F = N) :
    (∀ i j, (2 * i + j ≤ N →
        Function.Injective (mulPow (squarefreeIdeal K Δ) (sumX_isHomogeneous V K) i j)) ∧
      (N + 1 ≤ 2 * i + j →
        Function.Surjective (mulPow (squarefreeIdeal K Δ) (sumX_isHomogeneous V K) i j))) ∧
    StrongLefschetzProperty (squarefreeIdeal K Δ) :=
  have h := quasiForest_mulPow (K := K) N
    (fun _ h0 _ => Nat.cast_ne_zero.mpr h0.ne') hΔ hN
  ⟨h, strongLefschetz_of_maps K h⟩

/-- The remark after Theorem 3: the same statement holds in characteristic `p > N`. -/
theorem theorem_three_of_charP (p : ℕ) [CharP K p] (hp : N < p) (hΔ : IsQuasiForest Δ)
    (hN : ∀ F, IsFacet Δ F → #F = N) :
    (∀ i j, (2 * i + j ≤ N →
        Function.Injective (mulPow (squarefreeIdeal K Δ) (sumX_isHomogeneous V K) i j)) ∧
      (N + 1 ≤ 2 * i + j →
        Function.Surjective (mulPow (squarefreeIdeal K Δ) (sumX_isHomogeneous V K) i j))) ∧
    StrongLefschetzProperty (squarefreeIdeal K Δ) :=
  have h := quasiForest_mulPow (K := K) N
    (fun a h0 ha h => by
      have := Nat.le_of_dvd h0 ((CharP.cast_eq_zero_iff K p a).mp h)
      omega) hΔ hN
  ⟨h, strongLefschetz_of_maps K h⟩

/-- **Question 8.4.** In characteristic zero the squarefree algebra of a pure simplicial forest has
the strong Lefschetz property. -/
theorem question_8_4 [CharZero K] (hΔ : IsSimplicialForest Δ)
    (hN : ∀ F, IsFacet Δ F → #F = N) : StrongLefschetzProperty (squarefreeIdeal K Δ) :=
  (theorem_three K hΔ.isQuasiForest hN).2

end Forests

/-! ### Associated primes, a bound that does not depend on the field, and simplices -/

open Finset

/-- The associated primes of a radical ideal in a Noetherian ring are its minimal primes. -/
theorem associatedPrimes_eq_minimalPrimes {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} (hI : I.IsRadical) : associatedPrimes R (R ⧸ I) = I.minimalPrimes := by
  apply Set.Subset.antisymm
  · intro P hP
    obtain ⟨hp, x, hx⟩ := isAssociatedPrime_iff.mp hP
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hmem : ∀ r, r ∈ P ↔ r * y ∈ I := fun r => by
      rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Ideal.Quotient.eq_zero_iff_mem,
        map_mul]
      rfl
    have hy : y ∉ I := fun h => hp.ne_top ((Ideal.eq_top_iff_one P).mpr ((hmem 1).mpr (by simpa)))
    rw [← hI.radical, ← Ideal.sInf_minimalPrimes, Submodule.mem_sInf] at hy
    push Not at hy
    obtain ⟨Q, hQ, hyQ⟩ := hy
    have hPQ : P ≤ Q := fun r hr =>
      (hQ.1.1.mem_or_mem (hQ.1.2 ((hmem r).mp hr))).resolve_right hyQ
    have hIP : I ≤ P := fun r hr => (hmem r).mpr (I.mul_mem_right y hr)
    rwa [le_antisymm hPQ (hQ.2 ⟨hp, hIP⟩ hPQ)]
  · have h := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R (R ⧸ I)
    rwa [Ideal.annihilator_quotient] at h

/-- An ideal generated by squarefree monomials is radical. -/
theorem facetIdeal_isRadical {V : Type*} [Fintype V] (K : Type*) [Field K]
    (F : Set (Finset V)) : (facetIdeal K F).IsRadical := by
  classical
  have h : facetIdeal K F = ⨅ P ∈ (facetIdeal K F).minimalPrimes, P := by
    have h1 := symbolicPower_eq_iInf (K := K) F 1
    simp only [pow_one] at h1
    rw [← h1]
    have h2 := hasExponents_pow (K := K) F 1
    rw [pow_one] at h2
    ext f
    rw [h2 f, hasExponents_symbolicPower F 1 f]
    refine forall₂_congr fun u _ => ⟨?_, fun hu => ?_⟩
    · rintro ⟨s, hs, hle⟩ C hC
      obtain ⟨v, hv, hvC⟩ := hC _ (hs 0)
      have h3 := hle v
      rw [Fin.sum_univ_one, ind_apply, ite_eq_left hv] at h3
      exact h3.trans (single_le_sum (f := fun v => u v) (fun _ _ => Nat.zero_le _) hvC)
    · by_contra hne
      have hC : IsCover F (univ \ u.support) := fun s hs => by
        by_contra hv
        push Not at hv
        refine hne ⟨fun _ => s, fun _ => hs, fun v => ?_⟩
        rw [Fin.sum_univ_one, ind_apply]
        split_ifs with hvs
        · have := hv v hvs
          simp only [mem_sdiff, mem_univ, true_and, not_not, Finsupp.mem_support_iff] at this
          omega
        · exact Nat.zero_le _
      have h3 := hu _ hC
      have h4 : weight u (univ \ u.support) = 0 :=
        sum_eq_zero fun v hv => by simpa using hv
      omega
  intro f hf
  rw [h]
  simp only [Ideal.mem_iInf]
  intro P hP
  obtain ⟨n, hn⟩ := hf
  exact hP.1.1.mem_of_pow_mem n (hP.1.2 hn)

/-- For a radical ideal in a Noetherian ring, `symbolicPower` is the intersection over all
associated primes `P` of the ideals `I ^ m R_P ∩ R`. This is the definition in the paper. The ideals
in this file are radical by `facetIdeal_isRadical`. -/
theorem symbolicPower_eq_iInf_associatedPrimes {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} (hI : I.IsRadical) (m : ℕ) : symbolicPower I m =
      ⨅ P : associatedPrimes R (R ⧸ I), haveI : P.1.IsPrime := P.2.1
        ((I ^ m).map (algebraMap R (Localization.AtPrime P.1))).comap
          (algebraMap R (Localization.AtPrime P.1)) := by
  have h := associatedPrimes_eq_minimalPrimes hI
  exact le_antisymm (le_iInf fun P => iInf_le_of_le ⟨P.1, h ▸ P.2⟩ le_rfl)
    (le_iInf fun P => iInf_le_of_le ⟨P.1, h.symm ▸ P.2⟩ le_rfl)

/-- In Theorem 2 one bound for `m` works for all fields. -/
theorem theorem_two_uniform : ∃ M : ℕ, ∀ (K : Type*) [Field K], ∀ m, M ≤ m →
    sdefect (skeletonIdeal K twoTetrahedra 2) m > sdefect (skeletonIdeal K twoTetrahedra 3) m ∧
      sdefect (skeletonIdeal K twoTetrahedra 3) m <
        sdefect (skeletonIdeal K twoTetrahedra 4) m := by
  obtain ⟨M, hM⟩ := theorem_two ℚ
  refine ⟨M, fun K _ m hm => ?_⟩
  simpa only [sdefect_twoTetrahedra] using hM m hm

/-- For the full simplex with `n` vertices the second symbolic defect of `J_k` is the binomial
coefficient `n` over `k + 1`. -/
theorem sdefect_simplex (K : Type*) [Field K] (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    sdefect (skeletonIdeal K (independenceComplex (⊥ : SimpleGraph (Fin n))) k) 2 =
      n.choose (k + 1) := by
  have hb : (⊥ : SimpleGraph (Fin n)).IsBipartite := ⟨⟨fun _ => 0, fun h => h.elim⟩⟩
  rw [(theorem_one K _ hk).2.2 hb, fNumber]
  have h : {s : Finset (Fin n) | s ∈ independenceComplex (⊥ : SimpleGraph (Fin n)) ∧
      #s = k + 1} = (powersetCard (k + 1) (univ : Finset (Fin n)) : Set (Finset (Fin n))) := by
    ext s
    rw [mem_coe, mem_powersetCard_univ]
    exact ⟨fun h => h.2, fun h => ⟨⟨card_pos.mp (h ▸ k.succ_pos), fun _ _ _ _ _ h => h.elim⟩, h⟩⟩
  rw [h, Set.ncard_coe_finset, card_powersetCard, card_univ, Fintype.card_fin]

end HollebenSkeletonQuestions
