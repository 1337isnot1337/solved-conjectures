import Conjectures.PeriodicDecompositionAbelianGroups.Lattice
import Conjectures.MotzkinImported.HaarCharacter
import Conjectures.MotzkinImported.CharacterSaturation
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Characters

Characters are continuous homomorphisms to `UnitAddCircle = ℝ / ℤ`. The characters of a compact
abelian group separate points, and characters of a compact subgroup of a locally compact abelian
group extend to the whole group.
-/

open Filter Topology Set Pointwise

namespace PeriodicDecompositionAbelianGroups

universe u v

local notation "𝕋" => UnitAddCircle

instance (C : Type u) [TopologicalSpace C] [T2Space C] : T2Space (Multiplicative C) :=
  inferInstanceAs (T2Space C)

section Convert

variable {C : Type u} [AddCommGroup C] [TopologicalSpace C]

/-- The additive form of a character with values in the unit circle. -/
noncomputable def ofCircle (χ : Multiplicative C →ₜ* Circle) : C →ₜ+ 𝕋 where
  toFun x := (AddCircle.homeomorphCircle one_ne_zero).symm (χ (Multiplicative.ofAdd x))
  map_zero' := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero,
      ofAdd_zero, map_one]
  map_add' x y := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add,
      ← AddCircle.homeomorphCircle_apply one_ne_zero, ← AddCircle.homeomorphCircle_apply one_ne_zero,
      Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, ofAdd_add, map_mul]
  continuous_toFun := (Homeomorph.continuous _).comp (χ.continuous_toFun.comp continuous_ofAdd)

lemma toCircle_ofCircle (χ : Multiplicative C →ₜ* Circle) (x : C) :
    AddCircle.toCircle (ofCircle χ x) = χ (Multiplicative.ofAdd x) := by
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact Homeomorph.apply_symm_apply _ _

/-- The multiplicative form of an additive character. -/
noncomputable def toCirc (γ : C →ₜ+ 𝕋) : Multiplicative C →ₜ* Circle where
  toFun x := AddCircle.toCircle (γ x.toAdd)
  map_one' := by simp
  map_mul' x y := by simp [AddCircle.toCircle_add]
  continuous_toFun := AddCircle.continuous_toCircle.comp (γ.continuous_toFun.comp continuous_toAdd)

end Convert

section Compact

variable {C : Type u} [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C]
  [CompactSpace C] [T2Space C]

/-- The characters of a compact abelian group separate points. -/
theorem exists_char_ne_zero {x : C} (hx : x ≠ 0) : ∃ γ : C →ₜ+ 𝕋, γ x ≠ 0 := by
  obtain ⟨χ, hχ⟩ := exists_continuous_character_ne_one (K := Multiplicative C)
    (x := Multiplicative.ofAdd x) (by simpa using hx)
  refine ⟨ofCircle χ, fun h => hχ ?_⟩
  rw [← toCircle_ofCircle, h, AddCircle.toCircle_zero]

lemma eq_of_chars {x y : C} (h : ∀ γ : C →ₜ+ 𝕋, γ x = γ y) : x = y := by
  by_contra hne
  obtain ⟨γ, hγ⟩ := exists_char_ne_zero (sub_ne_zero.2 hne)
  exact hγ (by rw [map_sub, h, sub_self])

/-- A character of a compact group `J` extends to every compact abelian group into which `J` is
embedded. -/
theorem extend_char_compact {J : Type v} [AddCommGroup J] [TopologicalSpace J]
    [IsTopologicalAddGroup J] [CompactSpace J] [T2Space J] {j : J →+ C} (hj : Continuous j)
    (hinj : Function.Injective j) (γ : J →ₜ+ 𝕋) : ∃ Γ : C →ₜ+ 𝕋, ∀ x, Γ (j x) = γ x := by
  classical
  let K := Multiplicative J
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let jm : K →ₜ* Multiplicative C :=
    { toMonoidHom := AddMonoidHom.toMultiplicative j
      continuous_toFun := continuous_ofAdd.comp (hj.comp continuous_toAdd) }
  let S : Subgroup (PontryaginDual K) := (PontryaginDual.map jm).toMonoidHom.range
  let K₀ : TopologicalSpace.PositiveCompacts K := ⊤
  have htop : S = ⊤ := by
    refine PontryaginDual.subgroup_eq_top_of_separatesPoints
      (MeasureTheory.Measure.haarMeasure K₀) S fun x y hxy => ?_
    have hne : (jm x : Multiplicative C) / jm y ≠ 1 := fun h =>
      hxy (hinj ((div_eq_one (G := Multiplicative C)).1 h))
    obtain ⟨χ, hχ⟩ := exists_continuous_character_ne_one hne
    refine ⟨_, ⟨χ, rfl⟩, fun h => hχ ?_⟩
    rw [map_div]; exact div_eq_one.2 h
  have hmem : (toCirc γ : PontryaginDual K) ∈ S := by rw [htop]; trivial
  obtain ⟨χ, hχ⟩ := hmem
  refine ⟨ofCircle χ, fun x => ?_⟩
  refine AddCircle.injective_toCircle one_ne_zero ?_
  exact (toCircle_ofCircle (C := C) χ (j x)).trans (DFunLike.congr_fun hχ (Multiplicative.ofAdd x))

end Compact

variable {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

/-- A homomorphism that is continuous on an open subgroup is continuous. -/
lemma continuous_of_open {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    {U : AddSubgroup A} (hU : IsOpen (U : Set A)) {f : A →+ B}
    (hf : Continuous fun x : U => f x) : Continuous f := by
  refine continuous_of_continuousAt_zero f ?_
  exact (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (0 : U))).1 hf.continuousAt

variable [LocallyCompactSpace A]

/-- Every compact set is contained in an open compactly generated subgroup. -/
lemma exists_open_cg {K : Set A} (hK : IsCompact K) :
    ∃ U : AddSubgroup A, IsOpen (U : Set A) ∧ K ⊆ U ∧
      ∃ K' : Set U, IsCompact K' ∧ AddSubgroup.closure K' = ⊤ := by
  obtain ⟨W, hWc, hW⟩ := exists_compact_mem_nhds (0 : A)
  let U := AddSubgroup.closure (K ∪ W)
  have hU : IsOpen (U : Set A) := AddSubgroup.isOpen_of_mem_nhds U
    (mem_of_superset hW fun x hx => AddSubgroup.subset_closure (Or.inr hx))
  refine ⟨U, hU, fun x hx => AddSubgroup.subset_closure (Or.inl hx), Subtype.val ⁻¹' (K ∪ W), ?_,
    AddSubgroup.closure_closure_coe_preimage⟩
  exact (U.isClosed_of_isOpen hU).isClosedEmbedding_subtypeVal.isCompact_preimage (hK.union hWc)

variable [T2Space A]

/-- Characters of a compact group `J` embedded in a locally compact abelian group extend. -/
theorem extend_char {J : Type v} [AddCommGroup J] [TopologicalSpace J]
    [IsTopologicalAddGroup J] [CompactSpace J] [T2Space J] {j : J →+ A} (hj : Continuous j)
    (hinj : Function.Injective j) (γ : J →ₜ+ 𝕋) : ∃ Γ : A →ₜ+ 𝕋, ∀ x, Γ (j x) = γ x := by
  obtain ⟨U, hU, hjU, K, hK, hgen⟩ := exists_open_cg (isCompact_range hj)
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  obtain ⟨S, C, hE, hC, hEC⟩ := exists_lattice hK hgen
  let N := (latHom S).range
  have : IsClosed (N : Set U) := hE.isClosed
  let Q := U ⧸ N
  have : CompactSpace Q := by
    refine ⟨?_⟩
    have : (univ : Set Q) = QuotientAddGroup.mk '' C := by
      refine (eq_univ_of_forall fun q => ?_).symm
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨c, hc⟩ := hEC x
      exact ⟨_, hc, QuotientAddGroup.eq.2 ⟨c, by abel⟩⟩
    rw [this]; exact hC.image QuotientAddGroup.continuous_mk
  let j' : J →+ U := j.codRestrict U fun x => hjU ⟨x, rfl⟩
  have hj' : Continuous j' := hj.subtype_mk _
  let i : J →+ Q := (QuotientAddGroup.mk' N).comp j'
  have hi : Continuous i := QuotientAddGroup.continuous_mk.comp hj'
  have hiinj : Function.Injective i := by
    refine (injective_iff_map_eq_zero i).2 fun x hx => ?_
    obtain ⟨c, hc⟩ := (QuotientAddGroup.eq_zero_iff (N := N) _).1 hx
    have hfin := hE.finite_preimage (isCompact_range hj')
    have hc0 : c = 0 := by
      by_contra hne
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ => k • c)
        (smul_left_injective ℤ hne) (fun k => ?_) hfin
      exact ⟨k • x, by rw [map_zsmul, map_zsmul, hc]⟩
    have h1 : j' x = 0 := by rw [← hc, hc0, map_zero]
    exact hinj (by rw [map_zero]; exact congrArg Subtype.val h1)
  obtain ⟨Γ, hΓ⟩ := extend_char_compact hi hiinj γ
  let g : U →+ 𝕋 := (Γ : Q →+ 𝕋).comp (QuotientAddGroup.mk' N)
  obtain ⟨G, hG⟩ := (Module.Baer.of_divisible 𝕋).extension_property_addMonoidHom U.subtype
    Subtype.val_injective g
  have hG' : ∀ x : U, G x = g x := fun x => DFunLike.congr_fun hG x
  refine ⟨⟨G, continuous_of_open hU ?_⟩, fun x => ?_⟩
  · simp only [hG']
    exact Γ.continuous_toFun.comp QuotientAddGroup.continuous_mk
  · exact (hG' (j' x)).trans (hΓ x)

/-- Extension of a character of `J` to a character of `A` that vanishes at an isolated element. -/
theorem extend_char_isolated {J : Type v} [AddCommGroup J] [TopologicalSpace J]
    [IsTopologicalAddGroup J] [CompactSpace J] [T2Space J] {d : A} (hd : Isolated d) {j : J →+ A}
    (hj : Continuous j) (hjd : ∀ x, j x ∈ AddSubgroup.zmultiples d → x = 0) (γ : J →ₜ+ 𝕋) :
    ∃ Γ : A →ₜ+ 𝕋, Γ d = 0 ∧ ∀ x, Γ (j x) = γ x := by
  let N := AddSubgroup.zmultiples d
  have : IsClosed (N : Set A) := hd.isoHom.isClosed
  let i : J →+ A ⧸ N := (QuotientAddGroup.mk' N).comp j
  have hiinj : Function.Injective i :=
    (injective_iff_map_eq_zero i).2 fun x hx => hjd x ((QuotientAddGroup.eq_zero_iff (N := N) _).1 hx)
  obtain ⟨Γ, hΓ⟩ := extend_char (QuotientAddGroup.continuous_mk.comp hj : Continuous i) hiinj γ
  refine ⟨Γ.comp ⟨QuotientAddGroup.mk' N, QuotientAddGroup.continuous_mk⟩, ?_, hΓ⟩
  show Γ (QuotientAddGroup.mk d) = 0
  rw [(QuotientAddGroup.eq_zero_iff (N := N) d).2 (AddSubgroup.mem_zmultiples d), map_zero]

end PeriodicDecompositionAbelianGroups
