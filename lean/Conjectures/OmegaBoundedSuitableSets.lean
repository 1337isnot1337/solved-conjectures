import Conjectures.OmegaBoundedSuitableSets.Extension
import Mathlib.Analysis.Real.Cardinality

/-!
# An `ω`-bounded group of cardinality `𝔠` without a suitable set

A subset `S` of a topological group is suitable if it is discrete, `S ∪ {0}` is closed and `S`
generates a dense subgroup. A space is `ω`-bounded if every countable subset has compact closure.

* `exists_group`: there is an `ω`-bounded Hausdorff Boolean topological group `G` of cardinality `𝔠`
  such that no power `G^ι` with a nonempty exponent has a suitable set, and `G` has a closed
  subgroup `N`, neither compact nor first countable, such that `N` and `G/N` have suitable sets.
* `problem_2_3`, `problem_2_4`: positive answers to Problems 2.3 and 2.4 in Tkachenko's survey
  *Generating dense subgroups of topological groups* (1997).
* `problem_3_1`: a negative answer to Problem 3.1 for the class of groups with a suitable set.
* `question_5_10`: a negative answer to Question 5.10 of Lin, Ravsky and Shi on paratopological
  groups.

Everything is proved in ZFC, including the existence of the coherent sequence of finite-to-one
functions on which the construction is based. Groups are written additively.
-/

universe u

open Cardinal Set EGHShelahGraphAvoidance Topology

namespace OmegaBoundedSuitableSets

variable {e : Omega1 → Omega1 → ℕ}

/-- The subgroup `G_α` of `G` is compact. -/
theorem isCompact_level (α : Omega1) : IsCompact {s : groupG e | Level e α s.1} := by
  refine IsInducing.subtypeVal.isCompact_iff.2 ?_
  have h : Subtype.val '' {s : groupG e | Level e α s.1} = {s | Level e α s} := by
    ext s
    exact ⟨by rintro ⟨s, hs, rfl⟩; exact hs, fun hs => ⟨⟨s, α, hs⟩, hs, rfl⟩⟩
  have h' : {s : spanB e → ZMod 2 | Level e α s} = (⋂ b, ⋂ c, {s | s (b + c) = s b + s c}) ∩
      ⋂ b : spanB e, ⋂ _ : ∀ i, i.1 < α → b.1 i = 0, {s | s b = 0} := by
    ext s
    simp only [Level, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [h'] at h
  refine h ▸ (IsClosed.inter ?_ ?_).isCompact
  · refine isClosed_iInter fun b => isClosed_iInter fun c => isClosed_eq (continuous_apply _) ?_
    have h1 : Continuous fun x : ZMod 2 × ZMod 2 => x.1 + x.2 := continuous_of_discreteTopology
    have h2 : Continuous fun s : spanB e → ZMod 2 => (s b, s c) :=
      (continuous_apply b).prodMk (continuous_apply c)
    exact h1.comp h2
  · exact isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) continuous_const

/-- `G` is `ω`-bounded. -/
theorem omegaBounded_groupG : OmegaBounded (groupG e) := by
  intro C hC
  choose l hl using fun s : groupG e => s.2
  obtain ⟨α, hα⟩ := exists_upper _ (hC.image l)
  exact (isCompact_level α).closure_of_subset fun s hs => (hl s).mono (hα _ ⟨s, hs, rfl⟩).le

/-- `G` has cardinality `𝔠`. -/
theorem mk_groupG (he : IsCoherent e) : #(groupG e) = 𝔠 := by
  apply le_antisymm
  · have h1 (α : Omega1) : #{s : groupG e | Level e α s.1} ≤ 𝔠 := by
      obtain ⟨D, hD, h⟩ := exists_countable_restrict he α
      have h2 : Function.Injective
          fun (s : {s : groupG e | Level e α s.1}) (d : D) => s.1.1 d.1 := by
        intro s s' hs
        refine Subtype.ext (Subtype.ext (funext fun b => ?_))
        obtain ⟨d, hd, hbd⟩ := h b
        rw [s.2.congr hbd, s'.2.congr hbd]
        exact congrFun hs ⟨d, hd⟩
      refine (mk_le_of_injective h2).trans ?_
      have h3 : #D ≤ ℵ₀ := le_aleph0_iff_set_countable.2 hD
      rw [← power_def, ← two_power_aleph0, show #(ZMod 2) = 2 from mk_fin 2]
      exact power_le_power_left two_ne_zero h3
    have h2 : (⋃ α, {s : groupG e | Level e α s.1}) = Set.univ :=
      eq_univ_of_forall fun s => mem_iUnion.2 s.2
    rw [← mk_univ, ← h2]
    refine (mk_iUnion_le _).trans ?_
    rw [mk_omega1]
    exact (mul_le_mul' aleph_one_le_continuum (ciSup_le' h1)).trans
      (mul_eq_self aleph0_le_continuum).le
  · let a : Omega1 := Classical.arbitrary _
    have h (x : ℕ → ZMod 2) : ∃ s : groupG e, ∀ n, s.1 (ptB e (a, n)) = x n := by
      classical
      obtain ⟨c, hc⟩ := exists_gt a
      obtain ⟨s, hs⟩ := toSigma_surjective (e := e) ⟨fun i => if i.1 = a then x i.2 else 0,
        c, fun i hi => ite_eq_right fun h => (h ▸ hi).not_gt hc⟩
      exact ⟨s, fun n => (congrFun (congrArg Subtype.val hs) (a, n)).trans (ite_eq_left rfl)⟩
    choose s hs using h
    have h1 : Function.Injective s := fun x y h => funext fun n => by
      rw [← hs x n, ← hs y n, h]
    refine le_trans (le_of_eq ?_) (mk_le_of_injective h1)
    rw [← power_def, ← two_power_aleph0, show #(ZMod 2) = 2 from mk_fin 2, mk_nat]

/-- No power of `G` with a nonempty exponent has a suitable set. -/
theorem not_isSuitable_power (he : IsCoherent e) {ι : Type u} [Nonempty ι]
    (R : Set (ι → groupG e)) : ¬ IsSuitable R := by
  intro hR
  obtain ⟨k⟩ := ‹Nonempty ι›
  have hc (b : spanB e) : Continuous fun r : ι → groupG e => (r k).1 b :=
    (continuous_eval b).comp (continuous_apply k)
  refine no_convergent he ((fun r => r k) '' R) (fun b => ?_) fun b hb => ?_
  · have h := hR.finite_diff (.pi fun _ => omegaBounded_groupG)
      ((isOpen_discrete {(0 : ZMod 2)}).preimage (hc b)) (groupG_map_zero (0 : groupG e))
    refine (h.image fun r => r k).subset ?_
    rintro _ ⟨⟨r, hr, rfl⟩, h1⟩
    exact ⟨r, ⟨hr, fun h0 => zero_ne_one (h0.symm.trans h1)⟩, rfl⟩
  · obtain ⟨i, hi⟩ : ∃ i, b.1 i ≠ 0 := by
      by_contra! h
      exact hb (Subtype.ext (funext h))
    obtain ⟨r, hr1, hr⟩ := hR.2.2.inter_open_nonempty _
      ((isOpen_discrete {(1 : ZMod 2)}).preimage (hc b)) ⟨fun _ => ev i, eq_one_of_ne_zero hi⟩
    by_contra! h
    have h0 : (r k).1 b = 0 := by
      clear hr1
      induction hr using AddSubgroup.closure_induction with
      | mem r hr => exact (zmod_two_cases _).resolve_right (h _ ⟨r, hr, rfl⟩)
      | zero => rfl
      | add r r' _ _ h1 h2 =>
        change (r k).1 b + (r' k).1 b = 0
        rw [h1, h2, add_zero]
      | neg r _ h1 =>
        change -(r k).1 b = 0
        rw [h1, neg_zero]
    exact zero_ne_one (h0.symm.trans hr1)

/-- **Main theorem.** There is an `ω`-bounded Hausdorff Boolean topological group `G` of cardinality
`𝔠` such that no power `G^ι` with `ι ≠ ∅` has a suitable set, and `G` has a closed subgroup `N`,
neither compact nor first countable, such that `N` and `G/N` have suitable sets. -/
theorem exists_group :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : TopologicalSpace G) (_ : IsTopologicalAddGroup G)
      (_ : T2Space G),
      (∀ g : G, g + g = 0) ∧ OmegaBounded G ∧ #G = 𝔠 ∧
      (∀ (ι : Type u) [Nonempty ι], ¬ ∃ S : Set (ι → G), IsSuitable S) ∧
      ∃ N : AddSubgroup G, IsClosed (N : Set G) ∧ (∃ S : Set N, IsSuitable S) ∧
        (∃ S : Set (G ⧸ N), IsSuitable S) ∧ ¬ CompactSpace N ∧ ¬ FirstCountableTopology N := by
  obtain ⟨e, he⟩ := exists_coherent
  exact ⟨groupG e, inferInstance, inferInstance, inferInstance, inferInstance,
    fun g => Subtype.ext (funext fun b => add_self_eq_zero _), omegaBounded_groupG, mk_groupG he,
    fun ι _ ⟨S, hS⟩ => not_isSuitable_power he S hS, vanishing e, isClosed_vanishing,
    exists_isSuitable_vanishing he, exists_isSuitable_quotient, not_compactSpace_vanishing he,
    not_firstCountable_vanishing he⟩

/-- A suitable set in `G` gives one in the first power of `G`. -/
theorem exists_isSuitable_power_unit {G : Type} [AddGroup G] [TopologicalSpace G]
    (h : ∃ S : Set G, IsSuitable S) : ∃ S : Set (Unit → G), IsSuitable S := by
  obtain ⟨S, hS⟩ := h
  let φ : G ≃ₜ+ (Unit → G) :=
    { toFun := fun g _ => g
      invFun := fun f => f ()
      map_add' := fun _ _ => rfl
      continuous_toFun := continuous_pi fun _ => continuous_id
      continuous_invFun := continuous_apply () }
  exact ⟨_, hS.image φ⟩

/-- Problem 2.3 has a positive answer: there is a topological group of cardinality `𝔠` no power of
which, with a nonempty exponent, has a suitable set. -/
theorem problem_2_3 :
    ∃ (H : Type) (_ : AddGroup H) (_ : TopologicalSpace H) (_ : IsTopologicalAddGroup H)
      (_ : T2Space H),
      #H = 𝔠 ∧ ∀ (ι : Type u) [Nonempty ι], ¬ ∃ S : Set (ι → H), IsSuitable S := by
  obtain ⟨G, i1, i2, i3, i4, -, -, h1, h2, -⟩ := exists_group.{u}
  exact ⟨G, inferInstance, i2, i3, i4, h1, h2⟩

/-- Problem 2.4 has a positive answer: there is an `ω`-bounded topological group of cardinality `𝔠`
without a suitable set. -/
theorem problem_2_4 :
    ∃ (G : Type) (_ : AddGroup G) (_ : TopologicalSpace G) (_ : IsTopologicalAddGroup G)
      (_ : T2Space G), OmegaBounded G ∧ #G = 𝔠 ∧ ¬ ∃ S : Set G, IsSuitable S := by
  obtain ⟨G, i1, i2, i3, i4, -, h1, h2, h3, -⟩ := exists_group.{0}
  exact ⟨G, inferInstance, i2, i3, i4, h1, h2, fun h => h3 Unit (exists_isSuitable_power_unit h)⟩

/-- Problem 3.1, for the class of topological groups with a suitable set, has a negative answer: if
a closed normal subgroup `N` and the quotient `G/N` have suitable sets, `G` need not have one. -/
theorem problem_3_1 :
    ¬ ∀ (G : Type) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
      (N : AddSubgroup G) [N.Normal], IsClosed (N : Set G) → (∃ S : Set N, IsSuitable S) →
        (∃ S : Set (G ⧸ N), IsSuitable S) → ∃ S : Set G, IsSuitable S := by
  intro h
  obtain ⟨G, i1, i2, i3, i4, -, -, -, h3, N, h4, h5, h6, -⟩ := exists_group.{0}
  exact h3 Unit (exists_isSuitable_power_unit (h G N h4 h5 h6))

/-- The question of Lin, Ravsky and Shi whether the same holds for paratopological groups (groups
with a continuous addition) also has a negative answer. -/
theorem question_5_10 :
    ¬ ∀ (G : Type) [AddGroup G] [TopologicalSpace G] [ContinuousAdd G] [T2Space G]
      (N : AddSubgroup G) [N.Normal], IsClosed (N : Set G) → (∃ S : Set N, IsSuitable S) →
        (∃ S : Set (G ⧸ N), IsSuitable S) → ∃ S : Set G, IsSuitable S :=
  fun h => problem_3_1 fun G _ _ _ _ N _ => h G N

/-- The group `N` of Theorem 2 is not metrizable. -/
theorem not_metrizable_vanishing {e : Omega1 → Omega1 → ℕ} (he : IsCoherent e) :
    ¬ TopologicalSpace.MetrizableSpace (vanishing e) := fun h =>
  have := h
  not_firstCountable_vanishing he inferInstance

/-- The group `G` of Theorem 1 is not compact: its closed subgroup `N` is not compact. -/
theorem not_compactSpace_groupG {e : Omega1 → Omega1 → ℕ} (he : IsCoherent e) :
    ¬ CompactSpace (groupG e) := fun _ =>
  not_compactSpace_vanishing he
    (isCompact_iff_compactSpace.1 (isClosed_vanishing (e := e)).isCompact)

end OmegaBoundedSuitableSets
