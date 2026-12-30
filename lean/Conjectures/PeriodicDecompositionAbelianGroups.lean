import Conjectures.PeriodicDecompositionAbelianGroups.Examples

/-!
# Sums of periodic functions on locally compact abelian groups

For an abelian topological group `A` let `BC(A)` be the space of bounded continuous functions
`A → ℝ`, and let `Δ_a f (x) = f (x + a) - f x`. The space has the `n`-decomposition property
(`DecompositionProperty n A`) if for all `a₁, …, aₙ` each `f` in `BC(A)` with `Δ_{a₁} ⋯ Δ_{aₙ} f = 0`
is a sum `f₁ + ⋯ + fₙ` of functions in `BC(A)` with `Δ_{aⱼ} fⱼ = 0`. B. Farkas and Sz. Révész asked
(arXiv:1312.3798, Problem 5.4) whether all locally compact abelian groups have this property.

* `plane_no_decomposition`, `space_no_decomposition` (Theorem 1): `ℝ²` and `ℝ^d`, `d ≥ 2`, do not have
  the property for two translations.
* `theorem2`: the groups with the property for two translations.
* `theorem8`: the groups with the property for three translations. They have it for every number.
* `corollary3`: connected groups have the property if and only if they are compact or isomorphic to `ℝ`.
* `Examples.lean`: the examples and remarks of the written proof.

The theorems have no hypotheses besides the topological assumptions on the group. The parts of the
structure theory of locally compact abelian groups that are needed are proved in the submodules
`Monothetic`, `Lattice`, `Characters`, `Structure`, `CircleCase` and `PadicCase`. The separation of points by
characters of compact groups is taken from `Conjectures.MotzkinImported`.
-/

namespace PeriodicDecompositionAbelianGroups

/-- The answer to Problem 5.4 of Farkas and Révész is no: some locally compact abelian group does not
have the decomposition property. -/
theorem problem_5_4 : ¬ ∀ (A : Type) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [LocallyCompactSpace A] [T2Space A] (n : ℕ), DecompositionProperty n A :=
  fun h => plane_not_decompositionProperty (h (ℝ × ℝ) 2)

open Filter Topology Set

universe u

section

variable {A : Type u} [AddCommGroup A] [TopologicalSpace A]

/-- The property for two translations, written out. -/
theorem decompositionProperty_two_iff : DecompositionProperty 2 A ↔
    ∀ (a b : A) (f : A → ℝ), BC f → fwdDiff a (fwdDiff b f) = 0 →
      ∃ g₁ g₂ : A → ℝ, BC g₁ ∧ BC g₂ ∧ Per a g₁ ∧ Per b g₂ ∧ f = g₁ + g₂ := by
  constructor
  · intro h a b f hf hd
    obtain ⟨g, hg, hga, g', hg', hgb, h2⟩ := h.dec (l := [a, b]) rfl hf hd
    exact ⟨g, g', hg, hg', hga, hgb, by
      have h3 : f - g - g' = 0 := h2
      rwa [sub_sub, sub_eq_zero] at h3⟩
  · intro h
    refine decompositionProperty_of_dec fun l hl f hf hd => ?_
    match l, hl with
    | [a, b], _ =>
      obtain ⟨g, g', hg, hg', hga, hgb, rfl⟩ := h a b f hf hd
      exact ⟨g, hg, hga, g', hg', hgb, show g + g' - g - g' = 0 by abel⟩

variable [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A]

/-- The group `ℤ d + C` of case (Z) of Lemma 6 is topologically the direct sum of the discrete group
`ℤ d` and the compact group `C`. -/
theorem Isolated.exists_sum_equiv {d : A} (hd : Isolated d) {C : AddSubgroup A}
    (hC : IsCompact (C : Set A)) :
    ∃ e : ℤ × C ≃ₜ+ (AddSubgroup.zmultiples d ⊔ C : AddSubgroup A),
      ∀ (n : ℤ) (z : C), (e (n, z) : A) = n • d + z := by
  set H : AddSubgroup A := AddSubgroup.zmultiples d ⊔ C with hH
  have hcl : IsClosed (H : Set A) := hd.isClosed_sup hC
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have : LocallyCompactSpace H := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let F : ℤ × C →+ H :=
    { toFun := fun x => ⟨x.1 • d + x.2, add_mem
        (AddSubgroup.mem_sup_left (zsmul_mem (AddSubgroup.mem_zmultiples d) _))
        (AddSubgroup.mem_sup_right x.2.2)⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by
        ext; simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, add_smul]; abel }
  have hF : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_of_discreteTopology (f := fun n : ℤ => n • d)).comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)
  have hinj : Function.Injective F := by
    refine (injective_iff_map_eq_zero F).2 fun x hx => ?_
    have h1 : x.1 • d + (x.2 : A) = 0 := congrArg Subtype.val hx
    have h2 : x.1 = 0 := hd.eq_zero_of_mem hC (by
      rw [eq_neg_of_add_eq_zero_left h1]; exact neg_mem x.2.2)
    refine Prod.ext h2 (Subtype.ext ?_)
    simpa [h2] using h1
  have hsurj : Function.Surjective F := by
    rintro ⟨x, hx⟩
    obtain ⟨_, ⟨n, rfl⟩, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hx
    exact ⟨(n, ⟨z, hz⟩), rfl⟩
  have ho : IsOpenMap F := F.isOpenMap_of_sigmaCompact hsurj hF
  let e₀ := AddEquiv.ofBijective F ⟨hinj, hsurj⟩
  exact ⟨{ e₀ with
    continuous_toFun := hF
    continuous_invFun := (e₀.toEquiv.toHomeomorphOfContinuousOpen hF ho).symm.continuous },
    fun n z => rfl⟩

/-- **Lemma 6**, with all parts of the written statement: the closed subgroup `H` is not open, the
elements `a` and `b` generate a dense subgroup of `H`, and `H` is a copy of the real line with
`a = 1` and `b = √2`, or the topological direct sum of an infinite discrete group `ℤ d` and an
infinite compact group `C`, the closure of `ℤ c`, with `a = d` and `b = d + c`. -/
theorem lemma6_full (ha : ¬ CondA A) (hb : ¬ CondB A) (hc : ¬ CondC A) :
    ∃ (H : AddSubgroup A) (a b : A), IsClosed (H : Set A) ∧ ¬ IsOpen (H : Set A) ∧
      (AddSubgroup.closure {a, b}).topologicalClosure = H ∧
      ((∃ e : ℝ ≃ₜ+ H, (e 1 : A) = a ∧ (e √2 : A) = b) ∨
        ∃ (c : A) (C : AddSubgroup A), (AddSubgroup.zmultiples c).topologicalClosure = C ∧
          IsCompact (C : Set A) ∧ (C : Set A).Infinite ∧ b = a + c ∧
          ∃ e : ℤ × C ≃ₜ+ H, ∀ (n : ℤ) (z : C), (e (n, z) : A) = n • a + z) := by
  rcases lemma6 ha hb hc with ⟨φ, hφ, ho⟩ | ⟨d, c, hd, hcc, hci, ho⟩
  · refine ⟨φ.range, φ 1, φ √2, hφ.isClosed_range, ho, ?_, Or.inl ⟨
      { AddMonoidHom.ofInjective hφ.injective with
        continuous_toFun := hφ.continuous.subtype_mk _
        continuous_invFun := ?_ }, rfl, rfl⟩⟩
    · have hd : Dense (AddSubgroup.closure {√2, 1} : Set ℝ) :=
        dense_addSubgroupClosure_pair_iff.2 (by simpa using irrational_sqrt_two)
      apply SetLike.coe_injective
      rw [AddSubgroup.topologicalClosure_coe, AddMonoidHom.coe_range, ← image_univ, ← hd.closure_eq,
        ← hφ.closure_image_eq, ← AddSubgroup.coe_map, AddMonoidHom.map_closure, image_pair, pair_comm]
    · refine hφ.isEmbedding.continuous_iff.2 ?_
      have : φ ∘ (AddMonoidHom.ofInjective hφ.injective).symm = Subtype.val := by
        funext x
        exact congrArg Subtype.val ((AddMonoidHom.ofInjective hφ.injective).apply_symm_apply x)
      show Continuous (φ ∘ (AddMonoidHom.ofInjective hφ.injective).symm)
      rw [this]; exact continuous_subtype_val
  · have hcl := hd.isClosed_sup hcc
    have hcC := AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples c)
    refine ⟨_, d, d + c, hcl, ho, le_antisymm ?_ ?_, Or.inr ⟨c, _, rfl, hcc, ?_, rfl,
      hd.exists_sum_equiv hcc⟩⟩
    · refine AddSubgroup.topologicalClosure_minimal _ ((AddSubgroup.closure_le _).2 ?_) hcl
      have h1 := AddSubgroup.mem_sup_left (T := (AddSubgroup.zmultiples c).topologicalClosure)
        (AddSubgroup.mem_zmultiples d)
      rintro x (rfl | rfl)
      · exact h1
      · exact add_mem h1 (AddSubgroup.mem_sup_right hcC)
    · have h1 : d ∈ AddSubgroup.closure {d, d + c} := AddSubgroup.subset_closure (by simp)
      have h2 : d + c ∈ AddSubgroup.closure {d, d + c} := AddSubgroup.subset_closure (by simp)
      have h3 : c ∈ AddSubgroup.closure {d, d + c} := by simpa using sub_mem h2 h1
      refine sup_le ((AddSubgroup.zmultiples_le_of_mem h1).trans
        (AddSubgroup.le_topologicalClosure _)) ?_
      exact AddSubgroup.topologicalClosure_mono (AddSubgroup.zmultiples_le_of_mem h3)
    · have h1 : (AddSubgroup.zmultiples c : Set A).Infinite := by
        rw [← infinite_coe_iff]; exact infinite_zmultiples.2 hci
      exact h1.mono (AddSubgroup.le_topologicalClosure _)

omit [T2Space A] in
/-- **Proposition 11** with the properties (P1) and (P2) as in the written proof. -/
theorem proposition11_written
    (h1 : ∀ a : A, ¬ IsCompact (closure (AddSubgroup.zmultiples a : Set A)) →
      DiscreteTopology (AddSubgroup.zmultiples a) ∧ CompactSpace (A ⧸ AddSubgroup.zmultiples a))
    (h2 : ∀ a b : A, ¬ IsCompact (closure (AddSubgroup.zmultiples a : Set A)) →
      ¬ IsCompact (closure (AddSubgroup.zmultiples b : Set A)) →
      (¬ ∃ p q : ℤ, p ≠ 0 ∧ q ≠ 0 ∧ p • a = q • b) →
      IsOpen (closure (AddSubgroup.closure {a, b} : Set A))) (n : ℕ) :
    DecompositionProperty n A := by
  refine proposition11 (fun a ha => ⟨(compactElt_or_isolated a).resolve_left ha, ?_⟩)
    (fun a b ha hb => or_iff_not_imp_left.2 (h2 a b ha hb)) n
  have := (h1 a ha).2
  obtain ⟨C, hC, hsub⟩ := exists_compact_lift (AddSubgroup.zmultiples a)
    (isCompact_univ (X := A ⧸ AddSubgroup.zmultiples a))
  refine ⟨C, hC, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hsub (mem_univ (QuotientAddGroup.mk x))
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hxy)
  exact ⟨n, by rw [hn]; simpa using hy⟩

end

end PeriodicDecompositionAbelianGroups
