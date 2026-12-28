import Mathlib.LinearAlgebra.Basis.Basic
import Conjectures.HollebenSkeletonQuestions.Lefschetz

/-!
# The squarefree algebra of a quasi-forest

The squarefree algebra has the squarefree monomials of the faces as a basis. The Lefschetz maps are
read off from the raising operator.
-/

namespace HollebenSkeletonQuestions

open MvPolynomial Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]
  {Δ : PreAbstractSimplicialComplex V}

omit [Fintype V] in
/-- The monomials in the defining ideal: those that are not squarefree or not on a face. -/
theorem hasExponents_squarefreeIdeal (Δ : PreAbstractSimplicialComplex V) :
    HasExponents (squarefreeIdeal K Δ) {u | (∃ v, 2 ≤ u v) ∨ ¬ IsFace Δ u.support} := by
  have h : squarefreeIdeal K Δ = Ideal.span ((fun u => monomial u (1 : K)) ''
      (ind '' {s | ¬ IsFace Δ s} ∪ Set.range fun v => Finsupp.single v 2)) := by
    rw [squarefreeIdeal, stanleyReisnerIdeal, facetIdeal, ← Ideal.span_union, Set.image_union,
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

/-- The coefficients of the squarefree monomials. -/
noncomputable def sqCoeff (V K : Type*) [Field K] :
    MvPolynomial V K →ₗ[K] (Finset V → K) := LinearMap.pi fun s => lcoeff K (ind s)

omit [Fintype V] [DecidableEq V] in
theorem sqCoeff_apply (p : MvPolynomial V K) (s : Finset V) :
    sqCoeff V K p s = p.coeff (ind s) := rfl

omit [Fintype V] in
theorem eq_ind_support {u : V →₀ ℕ} (h : ¬ ∃ v, 2 ≤ u v) : u = ind u.support := by
  push Not at h
  ext v
  rw [ind_apply]
  split_ifs with hv
  · have := h v; have := Finsupp.mem_support_iff.mp hv; omega
  · exact Finsupp.notMem_support_iff.mp hv

omit [Fintype V] in
theorem mem_squarefreeIdeal_iff (p : MvPolynomial V K) :
    p ∈ squarefreeIdeal K Δ ↔ ∀ s, IsFace Δ s → sqCoeff V K p s = 0 := by
  rw [hasExponents_squarefreeIdeal Δ p]
  constructor
  · intro h s hs
    by_contra hne
    rcases h _ (mem_support_iff.mpr hne) with ⟨v, hv⟩ | h'
    · rw [ind_apply] at hv; split_ifs at hv <;> omega
    · exact h' (by rwa [ind_support])
  · intro h u hu
    by_contra hne
    simp only [Set.mem_ofPred_eq, not_or, not_not] at hne
    have h1 := h _ hne.2
    rw [sqCoeff_apply, ← eq_ind_support hne.1] at h1
    exact mem_support_iff.mp hu h1

theorem sqCoeff_sumX_mul (p : MvPolynomial V K) :
    sqCoeff V K (sumX V K * p) = raise V K (sqCoeff V K p) := by
  funext s
  rw [sqCoeff_apply, sumX, sum_mul, coeff_sum, raise_apply]
  simp_rw [coeff_X_mul', ind_support]
  rw [sum_ite_mem, univ_inter]
  refine sum_congr rfl fun v hv => ?_
  rw [sqCoeff_apply]
  congr 1
  ext w
  rw [Finsupp.tsub_apply, ind_apply, ind_apply, Finsupp.single_apply]
  by_cases h : v = w
  · subst h; simp [hv]
  · simp [h, Ne.symm h]

theorem sqCoeff_sumX_pow_mul (j : ℕ) (p : MvPolynomial V K) :
    sqCoeff V K (sumX V K ^ j * p) = (raise V K ^ j) (sqCoeff V K p) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_assoc, sqCoeff_sumX_mul, ih, raise_pow_succ]

omit [Fintype V] [DecidableEq V] in
theorem degree_ind (s : Finset V) : (ind s).degree = #s := by
  simp [ind, map_sum]

omit [Fintype V] [DecidableEq V] in
theorem inDegree_sqCoeff {p : MvPolynomial V K} {i : ℕ} (hp : p.IsHomogeneous i) :
    InDegree (sqCoeff V K p) i := fun s hs => by
  rw [← degree_ind]
  by_contra h
  exact hs (hp.coeff_eq_zero h)

/-- The polynomial with given squarefree coefficients. -/
noncomputable def lift (f : Finset V → K) : MvPolynomial V K := ∑ s, monomial (ind s) (f s)

theorem sqCoeff_lift (f : Finset V → K) : sqCoeff V K (lift f) = f := by
  funext s
  rw [sqCoeff_apply, lift, coeff_sum]
  simp_rw [coeff_monomial]
  rw [sum_eq_single s]
  · simp
  · intro t _ hne
    exact ite_eq_right fun h => hne (by rw [← ind_support t, h, ind_support])
  · simp

omit [DecidableEq V] in
theorem lift_isHomogeneous {f : Finset V → K} {i : ℕ} (hf : InDegree f i) :
    (lift f).IsHomogeneous i := by
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  by_cases h : f s = 0
  · rw [h, monomial_zero]; exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_monomial _ ((degree_ind s).trans (hf s h))

theorem mulPow_injective {i j : ℕ}
    (h : ∀ f : Finset V → K, InDegree f i →
      (∀ s, IsFace Δ s → (raise V K ^ j) f s = 0) → ∀ s, IsFace Δ s → f s = 0) :
    Function.Injective (mulPow (squarefreeIdeal K Δ) (sumX_isHomogeneous V K) i j) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨_, p, hp, rfl⟩ h0
  have h1 : Ideal.Quotient.mk (squarefreeIdeal K Δ) (sumX V K ^ j * p) = 0 := by
    have := congrArg Subtype.val h0
    simpa [mulPow] using this
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_squarefreeIdeal_iff] at h1
  simp_rw [sqCoeff_sumX_pow_mul] at h1
  have h2 := h _ (inDegree_sqCoeff hp) h1
  exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_squarefreeIdeal_iff p).mpr h2))

theorem mulPow_surjective {i j : ℕ}
    (h : ∀ g : Finset V → K, InDegree g (i + j) →
      ∃ f, InDegree f i ∧ ∀ s, IsFace Δ s → (raise V K ^ j) f s = g s) :
    Function.Surjective (mulPow (squarefreeIdeal K Δ) (sumX_isHomogeneous V K) i j) := by
  rintro ⟨_, p, hp, rfl⟩
  obtain ⟨f, hf, hf'⟩ := h _ (inDegree_sqCoeff hp)
  refine ⟨⟨_, lift f, lift_isHomogeneous hf, rfl⟩, Subtype.ext ?_⟩
  have h1 : Ideal.Quotient.mk (squarefreeIdeal K Δ) (sumX V K ^ j * lift f) =
      Ideal.Quotient.mk (squarefreeIdeal K Δ) p := by
    rw [Ideal.Quotient.eq, mem_squarefreeIdeal_iff]
    intro s hs
    rw [map_sub, Pi.sub_apply, sqCoeff_sumX_pow_mul, sqCoeff_lift, hf' s hs, sub_self]
  simpa [mulPow] using h1

/-- The squarefree algebra has the basis `x_σ`, where `σ` runs over the faces and `∅`. -/
theorem exists_basis_squarefreeAlgebra (K : Type*) [Field K] (Δ : PreAbstractSimplicialComplex V) :
    ∃ b : Module.Basis {s // IsFace Δ s} K (SquarefreeAlgebra K Δ),
      ∀ s, b s = Ideal.Quotient.mk (squarefreeIdeal K Δ) (xσ K s.1) := by
  classical
  let e : {s // IsFace Δ s} → SquarefreeAlgebra K Δ := fun s =>
    Ideal.Quotient.mk (squarefreeIdeal K Δ) (xσ K s.1)
  have hsmul : ∀ (c : K) (p : MvPolynomial V K),
      Ideal.Quotient.mk (squarefreeIdeal K Δ) (c • p) =
        c • Ideal.Quotient.mk (squarefreeIdeal K Δ) p := fun _ _ => rfl
  have hli : LinearIndependent K e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    have h1 : Ideal.Quotient.mk (squarefreeIdeal K Δ) (∑ t, g t • xσ K t.1) = 0 := by
      rw [map_sum, ← hg]; rfl
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_squarefreeIdeal_iff] at h1
    have h2 := h1 s.1 s.2
    rw [map_sum, Finset.sum_apply, sum_eq_single s] at h2
    · simpa [sqCoeff_apply, xσ_eq] using h2
    · intro t _ hne
      have : ind t.1 ≠ ind s.1 := fun h =>
        hne (Subtype.ext (by rw [← ind_support t.1, h, ind_support]))
      simp [sqCoeff_apply, xσ_eq, coeff_monomial, this]
    · simp
  have hsp : ⊤ ≤ Submodule.span K (Set.range e) := by
    rintro x -
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : Ideal.Quotient.mk (squarefreeIdeal K Δ) p =
        Ideal.Quotient.mk (squarefreeIdeal K Δ) (∑ t : {s // IsFace Δ s},
          sqCoeff V K p t.1 • xσ K t.1) := by
      rw [Ideal.Quotient.eq, mem_squarefreeIdeal_iff]
      intro s hs
      rw [map_sub, Pi.sub_apply, map_sum, Finset.sum_apply, sum_eq_single ⟨s, hs⟩]
      · simp [sqCoeff_apply, xσ_eq]
      · intro t _ hne
        have : ind t.1 ≠ ind s := fun h =>
          hne (Subtype.ext (by rw [← ind_support t.1, h, ind_support]))
        simp [sqCoeff_apply, xσ_eq, coeff_monomial, this]
      · simp
    rw [h1, map_sum]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ (sqCoeff V K p t.1)
      (Submodule.subset_span (Set.mem_range_self t) : e t ∈ _)
  exact ⟨Module.Basis.mk hli hsp, fun s => Module.Basis.mk_apply hli hsp s⟩

/-! ### Facets and forests -/

omit [DecidableEq V] in
theorem isFace_iff_exists_facet (s : Finset V) : IsFace Δ s ↔ ∃ F, IsFacet Δ F ∧ s ⊆ F := by
  constructor
  · intro h
    obtain ⟨F, hsF, hF⟩ := exists_maximal_ge_of_wellFoundedGT (IsFace Δ) s h
    exact ⟨F, hF, hsF⟩
  · rintro ⟨F, hF, h⟩; exact hF.prop.mono h

/-- Simplicial forests are quasi-forests. -/
theorem IsSimplicialForest.isQuasiForest (h : IsSimplicialForest Δ) : IsQuasiForest Δ := by
  classical
  have key : ∀ (n : ℕ) (S : Finset (Finset V)), #S = n → (∀ F ∈ S, IsFacet Δ F) →
      ∃ l : List (Finset V), l.Nodup ∧ (∀ F, F ∈ l ↔ F ∈ S) ∧ LeafOrder l := by
    intro n
    induction n with
    | zero =>
      intro S hS _
      rw [card_eq_zero] at hS
      subst hS
      exact ⟨[], List.nodup_nil, by simp, fun l₁ F l₂ h => by simp at h⟩
    | succ n ih =>
      intro S hS hF
      obtain ⟨F, hleaf⟩ := h (S : Set (Finset V)) (by exact_mod_cast card_pos.mp (by omega))
        fun F hF' => hF F hF'
      have hFS : F ∈ S := hleaf.1
      obtain ⟨l, hnd, hl, hlo⟩ := ih (S.erase F) (by rw [card_erase_of_mem hFS, hS]; rfl)
        fun F' h' => hF F' (mem_of_mem_erase h')
      have hmem : ∀ F', F' ∈ l ++ [F] ↔ F' ∈ S := fun F' => by
        rw [List.mem_append, hl, mem_erase, List.mem_singleton]
        constructor
        · rintro (h | rfl)
          · exact h.2
          · exact hFS
        · intro h'
          by_cases he : F' = F
          · exact .inr he
          · exact .inl ⟨he, h'⟩
      refine ⟨l ++ [F], ?_, hmem, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton F, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb
        rw [hb]
        exact (mem_erase.mp ((hl a).mp ha)).1
      · intro l₁ F' l₂ he
        rcases List.eq_nil_or_concat l₂ with rfl | ⟨l₃, G, rfl⟩
        · obtain ⟨rfl, h2⟩ := List.append_inj' he rfl
          obtain rfl : F = F' := by simpa using h2
          have : {F' | F' ∈ l ++ [F]} = (S : Set (Finset V)) := Set.ext hmem
          rw [this]
          exact hleaf
        · have he' : l ++ [F] = (l₁ ++ F' :: l₃) ++ [G] := by rw [he]; simp
          exact hlo l₁ F' l₃ (List.append_inj' he' rfl).1
  obtain ⟨l, h1, h2, h3⟩ := key _ (univ.filter (IsFacet Δ)) rfl fun F hF => by simpa using hF
  exact ⟨l, h1, fun F => by rw [h2]; simp, h3⟩

theorem quasiForest_mulPow (N : ℕ) (hK : InvertibleUpTo K N) (hΔ : IsQuasiForest Δ)
    (hN : ∀ F, IsFacet Δ F → #F = N) (i j : ℕ) :
    (2 * i + j ≤ N →
      Function.Injective (mulPow (squarefreeIdeal K Δ) (sumX_isHomogeneous V K) i j)) ∧
    (N + 1 ≤ 2 * i + j →
      Function.Surjective (mulPow (squarefreeIdeal K Δ) (sumX_isHomogeneous V K) i j)) := by
  obtain ⟨l, hnd, hl, hlo⟩ := hΔ
  have hface : ∀ s, IsFace Δ s ↔ ∃ F ∈ l, s ⊆ F := fun s => by
    rw [isFace_iff_exists_facet]; simp only [hl]
  have hne : l ≠ [] := by
    rintro rfl
    obtain ⟨F, hF, -⟩ := (hface ∅).mp (.inl rfl)
    simp at hF
  have key := quasiForest_maps (K := K) N hK l hne hnd (fun F hF => hN F ((hl F).mp hF)) hlo i j
  simp_rw [← hface] at key
  exact ⟨fun h => mulPow_injective (key.1 h), fun h => mulPow_surjective (key.2 h)⟩

end HollebenSkeletonQuestions
