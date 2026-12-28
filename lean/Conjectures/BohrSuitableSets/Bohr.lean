import Conjectures.BohrSuitableSets.Commuting
import Conjectures.BohrSuitableSets.PeterWeyl
import Mathlib.GroupTheory.Commutator.Finite
import Mathlib.Topology.Separation.Regular

/-!
# The Bohr topology of a discrete group of continuous functions

`Cp K F` is the group of continuous functions from `K` to a discrete group `F` with the topology
of pointwise convergence. If `K` is compact, Hausdorff and zero-dimensional and `F` is finite and
perfect, then this topology is the Bohr topology of the discrete group (`theorem_2`).
-/

universe u v w

open Set Filter Topology

namespace BohrSuitableSets

/-- The Bohr topology of a topological group `H`: the weakest topology for which all continuous
homomorphisms from `H` to compact Hausdorff groups are continuous. -/
@[instance_reducible]
def bohrTopology (H : Type u) [Group H] [TopologicalSpace H] : TopologicalSpace H :=
  ⨅ (C : Type v) (_ : Group C) (_ : TopologicalSpace C) (_ : IsTopologicalGroup C)
    (_ : CompactSpace C) (_ : T2Space C) (f : H →* C) (_ : Continuous f),
    TopologicalSpace.induced f inferInstance

theorem continuous_bohrTopology {H : Type u} [Group H] [t : TopologicalSpace H] {C : Type v}
    [Group C] [TopologicalSpace C] [h1 : IsTopologicalGroup C] [h2 : CompactSpace C]
    [h3 : T2Space C] (f : H →* C) (hf : Continuous f) :
    @Continuous H C (bohrTopology.{u, v} H) _ f :=
  continuous_iff_le_induced.2 <| iInf_le_of_le C <| iInf_le_of_le _ <| iInf_le_of_le _ <|
    iInf_le_of_le h1 <| iInf_le_of_le h2 <| iInf_le_of_le h3 <| iInf_le_of_le f <|
    iInf_le_of_le hf le_rfl

/-- The group `C_p(K, F)` of continuous functions, as a subgroup of `F ^ K`. The topology is the
topology of pointwise convergence. -/
def Cp (K : Type u) (F : Type v) [TopologicalSpace K] [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] : Subgroup (K → F) where
  carrier := {f | Continuous f}
  one_mem' := continuous_const
  mul_mem' := fun hf hg => Continuous.mul hf hg
  inv_mem' := fun hf => Continuous.inv hf

section

variable {K : Type u} {F : Type v} [TopologicalSpace K] [Group F] [TopologicalSpace F]
  [DiscreteTopology F]

theorem Cp.continuous (u : Cp K F) : Continuous (u : K → F) := u.2

open Classical in
/-- Apply `w` to the values of `u` on the open and closed set `U`, and replace the other values
by `1`. -/
noncomputable def cut {U : Set K} (hU : IsClopen U) (u : Cp K F) : (F → F) →* Cp K F where
  toFun w := ⟨fun x => if x ∈ U then w (u.1 x) else 1, by
    refine continuous_if (fun a ha => ?_) (continuous_of_discreteTopology.comp u.2).continuousOn
      continuousOn_const
    rw [ofPred_mem_eq, hU.frontier_eq] at ha
    exact ha.elim⟩
  map_one' := by ext x; simp
  map_mul' a b := by
    ext x
    by_cases hx : x ∈ U <;> simp [hx]

theorem cut_of_mem {U : Set K} (hU : IsClopen U) (u : Cp K F) (w : F → F) {x : K} (hx : x ∈ U) :
    (cut hU u w).1 x = w (u.1 x) := ite_eq_left hx

theorem cut_of_notMem {U : Set K} (hU : IsClopen U) (u : Cp K F) (w : F → F) {x : K}
    (hx : x ∉ U) : (cut hU u w).1 x = 1 := ite_eq_right hx

/-- The subgroup `H_U` of functions with value `1` outside `U`. -/
def supportedIn (F : Type v) [Group F] [TopologicalSpace F] [DiscreteTopology F] (U : Set K) :
    Subgroup (Cp K F) where
  carrier := {u | ∀ x ∉ U, u.1 x = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun ha hb x hx => by simp [ha x hx, hb x hx]
  inv_mem' := fun ha x hx => by simp [ha x hx]

theorem commute_of_disjoint {U V : Set K} (h : Disjoint U V) {u v : Cp K F}
    (hu : u ∈ supportedIn F U) (hv : v ∈ supportedIn F V) : Commute u v := by
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ U
  · simp [hv x (h.notMem_of_mem_left hx)]
  · simp [hu x hx]

variable {M : Type w} [Group M]

/-- If a homomorphism is nontrivial on `H_U`, then the image of `H_U` is not commutative. -/
theorem exists_not_commute [Finite F] [hF : Group.IsPerfect F] (ρ : Cp K F →* M) {U : Set K}
    (hU : IsClopen U) {u : Cp K F} (hu : u ∈ supportedIn F U) (h1 : ρ u ≠ 1) :
    ∃ a ∈ supportedIn F U, ∃ b ∈ supportedIn F U, ¬ Commute (ρ a) (ρ b) := by
  by_contra! hc
  refine h1 ?_
  have hmem w : cut hU u w ∈ supportedIn F U := fun x hx => cut_of_notMem hU u w hx
  have htop : (⁅(⊤ : Subgroup (F → F)), ⊤⁆ : Subgroup (F → F)) = ⊤ := by
    have := Subgroup.commutator_pi_pi_of_finite (fun _ : F => (⊤ : Subgroup F)) fun _ => ⊤
    rw [Subgroup.pi_top] at this
    rw [this]
    have h2 : (⁅(⊤ : Subgroup F), ⊤⁆ : Subgroup F) = ⊤ := hF.commutator_eq_top
    simp only [h2, Subgroup.pi_top]
  have hker : (⊤ : Subgroup (F → F)) ≤ (ρ.comp (cut hU u)).ker := by
    rw [← htop, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (hc _ (hmem a) _ (hmem b)).eq
  have : cut hU u id = u := by
    refine Subtype.ext (funext fun x => ?_)
    by_cases hx : x ∈ U
    · exact cut_of_mem hU u id hx
    · rw [cut_of_notMem hU u id hx, hu x hx]
  rw [← this]
  exact hker (Subgroup.mem_top id)

/-- A point is active for `ρ` if `ρ` is nontrivial on `H_U` for all open and closed `U ∋ x`. -/
def IsActive (ρ : Cp K F →* M) (x : K) : Prop :=
  ∀ U : Set K, IsClopen U → x ∈ U → ∃ u ∈ supportedIn F U, ρ u ≠ 1

/-- Finitely many active points give a family of commuting pairs. -/
theorem exists_isPairFamily [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K] [Finite F]
    [Group.IsPerfect F] (ρ : Cp K F →* M) (t : Finset K) (ht : ∀ x ∈ t, IsActive ρ x) :
    ∃ a b : t → M, IsPairFamily a b := by
  obtain ⟨U, hU, hd⟩ := t.finite_toSet.t2_separation
  have hex (x : t) : ∃ V : Set K, IsClopen V ∧ (x : K) ∈ V ∧ V ⊆ U x :=
    exists_isClopen_mem_of_isOpen (hU x).2 (hU x).1
  choose V hV hxV hVU using hex
  have hab (x : t) : ∃ a ∈ supportedIn F (V x), ∃ b ∈ supportedIn F (V x),
      ¬ Commute (ρ a) (ρ b) := by
    obtain ⟨u, hu, hu1⟩ := ht x x.2 (V x) (hV x) (hxV x)
    exact exists_not_commute ρ (hV x) hu hu1
  choose a ha b hb hab using hab
  have hdis (i j : t) (hij : i ≠ j) : Disjoint (V i) (V j) :=
    (hd i.2 j.2 fun h => hij (Subtype.ext h)).mono (hVU i) (hVU j)
  exact ⟨fun x => ρ (a x), fun x => ρ (b x),
    fun i j hij => (commute_of_disjoint (hdis i j hij) (ha i) (ha j)).map ρ,
    fun i j hij => (commute_of_disjoint (hdis i j hij) (ha i) (hb j)).map ρ,
    fun i j hij => (commute_of_disjoint (hdis i j hij) (hb i) (hb j)).map ρ, hab⟩

/-- If `u` is `1` at all active points, then `ρ u = 1`. -/
theorem map_eq_one_of_active [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K]
    (ρ : Cp K F →* M) (u : Cp K F) (hu : ∀ x, IsActive ρ x → u.1 x = 1) : ρ u = 1 := by
  have hcl : IsClosed {x | u.1 x ≠ 1} := (isClosed_discrete {y : F | y ≠ 1}).preimage u.2
  obtain ⟨U, -, hsub, hU⟩ : ∃ U : Set K, IsClopen U ∧ {x | u.1 x ≠ 1} ⊆ U ∧
      ∀ v ∈ supportedIn F U, ρ v = 1 := by
    refine hcl.isCompact.induction_on (p := fun s => ∃ U : Set K, IsClopen U ∧ s ⊆ U ∧
      ∀ v ∈ supportedIn F U, ρ v = 1) ?_ ?_ ?_ ?_
    · refine ⟨∅, isClopen_empty, Subset.rfl, fun v hv => ?_⟩
      rw [show v = 1 from Subtype.ext (funext fun x => hv x (notMem_empty x)), map_one]
    · rintro s t hst ⟨U, h1, h2, h3⟩
      exact ⟨U, h1, hst.trans h2, h3⟩
    · rintro s t ⟨U, h1, h2, h3⟩ ⟨V, h1', h2', h3'⟩
      refine ⟨U ∪ V, h1.union h1', union_subset_union h2 h2', fun v hv => ?_⟩
      have hv' : v = cut h1 v id * cut h1.compl v id := by
        refine Subtype.ext (funext fun x => ?_)
        change v.1 x = (cut h1 v id).1 x * (cut h1.compl v id).1 x
        by_cases hx : x ∈ U
        · rw [cut_of_mem h1 v id hx, cut_of_notMem h1.compl v id (by simpa using hx), mul_one, id]
        · rw [cut_of_notMem h1 v id hx, cut_of_mem h1.compl v id (by simpa using hx), one_mul, id]
      rw [hv', map_mul, h3 _ fun x hx => cut_of_notMem h1 v id hx, h3' _ fun x hx => ?_, mul_one]
      by_cases hxU : x ∈ U
      · exact cut_of_notMem h1.compl v id (by simpa using hxU)
      · rw [cut_of_mem h1.compl v id (by simpa using hxU), id, hv x (by simp [hx, hxU])]
    · intro x hx
      have : ¬ IsActive ρ x := fun h => hx (hu x h)
      unfold IsActive at this
      push Not at this
      obtain ⟨U, h1, h2, h3⟩ := this
      exact ⟨U, mem_nhdsWithin_of_mem_nhds (h1.isOpen.mem_nhds h2), U, h1, Subset.rfl, h3⟩
  exact hU u fun x hx => by_contra fun h => hx (hsub h)

/-- If all families of commuting pairs in `M` have at most `B` members, then every homomorphism
`ρ : C(K, F) → M` depends only on the values at `B` points. -/
theorem exists_finset_of_bound [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K]
    [Finite F] [Group.IsPerfect F] (ρ : Cp K F →* M) {B : ℕ}
    (hB : ∀ (t : Finset K) (a b : t → M), IsPairFamily a b → t.card ≤ B) :
    ∃ Z : Finset K, Z.card ≤ B ∧ ∀ u : Cp K F, (∀ x ∈ Z, u.1 x = 1) → ρ u = 1 := by
  have hb (t : Finset K) (ht : ∀ x ∈ t, IsActive ρ x) : t.card ≤ B := by
    obtain ⟨a, b, h⟩ := exists_isPairFamily ρ t ht
    exact hB t a b h
  have hfin : {x | IsActive ρ x}.Finite := by
    by_contra h
    obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq h (B + 1)
    have := hb t ht
    omega
  exact ⟨hfin.toFinset, hb _ (by simp),
    fun u hu => map_eq_one_of_active ρ u fun x hx => hu x (by simpa using hx)⟩

/-- Statement (4) of the paper, with the bound from Lemma 2: a homomorphism `ρ : C(K, F) → U(n)`
depends only on the values at fewer than `n` points. -/
theorem exists_finset_unitary [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K]
    [Finite F] [Group.IsPerfect F] {n : ℕ} (hn : 1 ≤ n)
    (ρ : Cp K F →* Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ Z : Finset K, Z.card < n ∧ ∀ u : Cp K F, (∀ x ∈ Z, u.1 x = 1) → ρ u = 1 := by
  obtain ⟨Z, hZ, h⟩ := exists_finset_of_bound ρ (B := n - 1) fun t a b hab => by
    have := hab.card_lt_unitary hn
    rw [Fintype.card_coe] at this
    omega
  exact ⟨Z, by omega, h⟩

/-- Every homomorphism from `C(K, F)` to a compact Hausdorff group is continuous for the topology
of pointwise convergence. -/
theorem continuous_of_compact [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K]
    [Finite F] [Group.IsPerfect F] [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M]
    [T2Space M] (ρ : Cp K F →* M) : Continuous ρ := by
  borelize M
  refine continuous_of_continuousAt_one ρ ?_
  rw [ContinuousAt, map_one]
  intro V hV
  obtain ⟨W, hW, π, hπ⟩ := exists_finiteDimensional_ker_subset hV
  obtain ⟨Z, -, hZ⟩ := exists_finset_of_bound (π.toHomUnits.comp ρ)
    (B := Module.finrank ℝ (W →ₗ[ℝ] W)) fun t a b hab => by
    have := (hab.map (Units.coeHom _) Units.val_injective).card_le_finrank (K := ℝ)
      (A := W →ₗ[ℝ] W)
    rwa [Fintype.card_coe] at this
  have hn : {u : Cp K F | ∀ x ∈ Z, u.1 x = 1} ∈ 𝓝 1 := by
    have : {u : Cp K F | ∀ x ∈ Z, u.1 x = 1} = ⋂ x ∈ Z, {u : Cp K F | u.1 x = 1} := by
      ext; simp
    rw [this]
    refine (Z.finite_toSet.isOpen_biInter fun x _ => ?_).mem_nhds (by simp)
    have hx : Continuous fun u : Cp K F => u.1 x :=
      (continuous_apply x).comp continuous_subtype_val
    exact (isOpen_discrete {(1 : F)}).preimage hx
  refine mem_map.2 (mem_of_superset hn fun u hu => hπ _ ?_)
  exact congrArg Units.val (hZ u hu)

/-- **Theorem 2.** Let `K` be a zero-dimensional compact space and `F` a finite perfect group.
The Bohr topology of the discrete group `C(K, F)` is the topology of pointwise convergence. -/
theorem theorem_2 (K : Type u) (F : Type v) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TotallyDisconnectedSpace K] [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    [Group.IsPerfect F] :
    @bohrTopology.{max u v, max v w} (Cp K F) _ ⊥ = instTopologicalSpaceSubtype := by
  refine le_antisymm ?_ ?_
  · refine continuous_iff_le_induced.1 (?_ : @Continuous _ _ (_) _ _)
    refine @continuous_pi _ _ _ (_) _ _ fun x => ?_
    let f : Cp K F →* ULift.{w} F :=
      MulEquiv.ulift.symm.toMonoidHom.comp ((Pi.evalMonoidHom _ x).comp (Cp K F).subtype)
    have h1 : @Continuous _ _ (@bohrTopology.{max u v, max v w} (Cp K F) _ ⊥) _ f :=
      @continuous_bohrTopology _ _ ⊥ _ _ _ _ _ _ f continuous_bot
    exact @Continuous.comp _ _ _ (_) _ _ _ _ continuous_uliftDown h1
  · unfold bohrTopology
    simp only [le_iInf_iff]
    intro C _ _ _ _ _ f _
    exact continuous_iff_le_induced.1 (continuous_of_compact f)

end

end BohrSuitableSets
