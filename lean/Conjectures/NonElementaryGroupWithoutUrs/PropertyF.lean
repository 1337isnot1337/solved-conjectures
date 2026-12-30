import Conjectures.AmenableNonElementaryGroup.Groups
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Property (F)

A t.d.l.c.s.c. group `A` has property (F) if every action of `A` on a nonempty compact space for which some
compact open subgroup has only finitely many orbits is trivial.  The file proves the first consequences: a
subgroup `D` such that `A` is a finite union of double cosets `U g D` is dense, and `A` has no proper closed
subgroup of finite index.
-/

namespace NonElementaryGroupWithoutUrs

open Topology Set AmenableNonElementaryGroup

universe u

/-- **Property (F).**  Compact spaces are Hausdorff, and actions are continuous.  It is no restriction that `Y`
lies in the universe of `A`, because `Y` is a finite union of orbits of `V`. -/
def PropF (A : Type u) [Group A] [TopologicalSpace A] : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y] [MulAction A Y]
    [ContinuousSMul A Y] (V : Subgroup A), IsOpen (V : Set A) → IsCompact (V : Set A) →
      Finite (MulAction.orbitRel.Quotient V Y) → ∀ (a : A) (y : Y), a • y = y

/-- Every closed subgroup of finite index is the whole group. -/
def NoClosedFin (A : Type*) [Group A] [TopologicalSpace A] : Prop :=
  ∀ M : Subgroup A, IsClosed (M : Set A) → M.FiniteIndex → M = ⊤

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- Two compact open subgroups are commensurable: if one has finitely many orbits, so has the other. -/
theorem finite_orbits_of_compactOpen {Y : Type*} [MulAction A Y] {V W : Subgroup A}
    (hV : IsCompact (V : Set A)) (hW : IsOpen (W : Set A))
    (h : Finite (MulAction.orbitRel.Quotient V Y)) : Finite (MulAction.orbitRel.Quotient W Y) := by
  -- `V` is covered by finitely many cosets `W g`
  obtain ⟨F, hF⟩ := hV.elim_finite_subcover (fun g : A => (fun x => x * g⁻¹) ⁻¹' (W : Set A))
    (fun g => hW.preimage (by fun_prop)) fun x _ => mem_iUnion.2 ⟨x, by simp [W.one_mem]⟩
  let f : F × MulAction.orbitRel.Quotient V Y → MulAction.orbitRel.Quotient W Y :=
    fun p => Quotient.mk'' (p.1.1 • p.2.out)
  refine Finite.of_surjective f fun q => ?_
  obtain ⟨y, rfl⟩ := Quotient.mk''_surjective q
  let x : Y := (Quotient.mk'' y : MulAction.orbitRel.Quotient V Y).out
  obtain ⟨v, hv⟩ : ∃ v : V, v • x = y := by
    have : MulAction.orbitRel V Y y x := Quotient.exact' (Quotient.out_eq' _).symm
    exact this
  obtain ⟨g, hg, hvg⟩ : ∃ g ∈ F, v.1 * g⁻¹ ∈ W := by simpa using hF v.2
  refine ⟨(⟨g, hg⟩, Quotient.mk'' y), Quotient.sound' ?_⟩
  refine ⟨⟨_, W.inv_mem hvg⟩, ?_⟩
  change (v.1 * g⁻¹)⁻¹ • y = g • x
  rw [← hv]
  change (v.1 * g⁻¹)⁻¹ • v.1 • x = g • x
  rw [← mul_smul]; simp

/-- An action of a compact group on a Hausdorff space is proper. -/
theorem properSMul_of_compact {T Y : Type*} [Group T] [TopologicalSpace T] [CompactSpace T]
    [TopologicalSpace Y] [T2Space Y] [MulAction T Y] [ContinuousSMul T Y] : ProperSMul T Y := by
  refine properSMul_iff_continuousSMul_ultrafilter_tendsto_t2.2 ⟨inferInstance, fun 𝒰 _ _ _ => ?_⟩
  exact ⟨_, (𝒰.map Prod.fst).le_nhds_lim⟩

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

omit [IsTopologicalGroup A] [IsTopologicalGroup H] in
/-- Property (F) for actions on orbit spaces.  Let `A` act on a compact space `Y`, let `T ≤ A` be compact and
let `H` map to the normaliser of `T`.  If a compact open subgroup `V` of `H` has finitely many orbits on
`Y / T`, then `H` acts trivially on `Y / T`. -/
theorem PropF.of_normalizes (hH : PropF H) {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [MulAction A Y] [ContinuousSMul A Y] {T : Subgroup A} (hT : IsCompact (T : Set A))
    (f : H →* A) (hf : Continuous f) (hn : ∀ h, ∀ t ∈ T, f h * t * (f h)⁻¹ ∈ T) {V : Subgroup H}
    (hV : IsOpen (V : Set H)) (hVc : IsCompact (V : Set H)) {s : Set Y} (hs : s.Finite)
    (hsY : ∀ y, ∃ x ∈ s, ∃ t ∈ T, ∃ v ∈ V, y = t • f v • x) (h : H) (y : Y) :
    ∃ t ∈ T, f h • y = t • y := by
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT
  have : ProperSMul T Y := properSMul_of_compact
  let Z := MulAction.orbitRel.Quotient T Y
  let π : Y → Z := Quotient.mk''
  have hπ : ∀ a b, π a = π b ↔ ∃ t ∈ T, a = t • b := fun a b => by
    rw [show π a = π b ↔ MulAction.orbitRel T Y a b from Quotient.eq'']
    constructor
    · rintro ⟨t, ht⟩; exact ⟨t, t.2, ht.symm⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
  have hq : IsOpenQuotientMap π := MulAction.isOpenQuotientMap_quotientMk
  let sm : H → Z → Z := fun h => Quotient.map' (fun y => f h • y) fun a b hab => by
    obtain ⟨t, rfl⟩ := hab
    refine ⟨⟨_, hn h t t.2⟩, ?_⟩
    change (f h * t.1 * (f h)⁻¹) • f h • b = f h • t.1 • b
    rw [← mul_smul, ← mul_smul]; simp
  have hsm : ∀ h y, sm h (π y) = π (f h • y) := fun _ _ => rfl
  let _ : MulAction H Z :=
    { smul := sm
      one_smul := fun z => by
        obtain ⟨y, rfl⟩ := hq.surjective z
        change sm 1 (π y) = π y
        rw [hsm, map_one, one_smul]
      mul_smul := fun a b z => by
        obtain ⟨y, rfl⟩ := hq.surjective z
        change sm (a * b) (π y) = sm a (sm b (π y))
        rw [hsm, hsm, hsm, map_mul, mul_smul] }
  have hsm' : ∀ (h : H) y, h • π y = π (f h • y) := fun _ _ => rfl
  have : ContinuousSMul H Z := by
    refine ⟨((IsOpenQuotientMap.id (X := H)).prodMap hq).isQuotientMap.continuous_iff.2 ?_⟩
    exact hq.continuous.comp ((hf.comp continuous_fst).smul continuous_snd)
  have : CompactSpace Z := Quotient.compactSpace
  have : T2Space Z := t2Space_quotient_mulAction_of_properSMul
  have : Nonempty Z := ⟨π y⟩
  have hfin : Finite (MulAction.orbitRel.Quotient V Z) := by
    have := hs.to_subtype
    refine Finite.of_surjective (fun x : s => (Quotient.mk'' (π x.1) : MulAction.orbitRel.Quotient V Z))
      fun q => ?_
    obtain ⟨z, rfl⟩ := Quotient.mk''_surjective q
    obtain ⟨y, rfl⟩ := hq.surjective z
    obtain ⟨x, hx, t, ht, v, hv, rfl⟩ := hsY y
    have h1 : MulAction.orbitRel V Z (π (t • f v • x)) (π x) :=
      ⟨⟨v, hv⟩, ((hπ _ _).2 ⟨t, ht, rfl⟩).symm⟩
    exact ⟨⟨x, hx⟩, (Quotient.sound' h1).symm⟩
  exact (hπ _ _).1 (hH Z V hV hVc hfin h (π y))

/-- If `A` has property (F) and is a finite union of double cosets `U g D`, then `D` is dense. -/
theorem PropF.dense (hA : PropF A) {U : Subgroup A} (hU : IsOpen (U : Set A))
    (hUc : IsCompact (U : Set A)) {D : Subgroup A} {s : Set A} (hs : s.Finite)
    (h : ∀ a, ∃ g ∈ s, ∃ u ∈ U, ∃ d ∈ D, a = u * g * d) : Dense (D : Set A) := by
  let C := D.topologicalClosure
  have : IsClosed (C : Set A) := D.isClosed_topologicalClosure
  have hcov : ∀ q : A ⧸ C, ∃ g ∈ s, ∃ u ∈ U, q = u • (g : A ⧸ C) := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨g, hg, u, hu, d, hd, rfl⟩ := h a
    refine ⟨g, hg, u, hu, ?_⟩
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
    have : (u * g * d)⁻¹ * (u * g) = d⁻¹ := by group
    rw [this]
    exact C.inv_mem (D.le_topologicalClosure hd)
  have : CompactSpace (A ⧸ C) := by
    refine ⟨?_⟩
    have : (univ : Set (A ⧸ C)) = ⋃ g ∈ s, (fun u : A => u • (g : A ⧸ C)) '' U := by
      refine (eq_univ_iff_forall.2 fun q => ?_).symm
      obtain ⟨g, hg, u, hu, rfl⟩ := hcov q
      exact mem_iUnion₂.2 ⟨g, hg, u, hu, rfl⟩
    rw [this]
    exact hs.isCompact_biUnion fun g _ => hUc.image (by fun_prop)
  have hfin : Finite (MulAction.orbitRel.Quotient U (A ⧸ C)) := by
    have := hs.to_subtype
    refine Finite.of_surjective
      (fun x : s => (Quotient.mk'' (x.1 : A ⧸ C) : MulAction.orbitRel.Quotient U (A ⧸ C))) fun q => ?_
    obtain ⟨z, rfl⟩ := Quotient.mk''_surjective q
    obtain ⟨g, hg, u, hu, rfl⟩ := hcov z
    have h1 : MulAction.orbitRel U (A ⧸ C) (u • (g : A ⧸ C)) (g : A ⧸ C) := ⟨⟨u, hu⟩, rfl⟩
    exact ⟨⟨g, hg⟩, (Quotient.sound' h1).symm⟩
  have h1 := hA (A ⧸ C) U hU hUc hfin
  intro a
  have h2 := h1 a ((1 : A) : A ⧸ C)
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq] at h2
  have h3 : a ∈ C := by simpa using h2
  exact h3

/-- A group with property (F) has no proper closed subgroup of finite index. -/
theorem PropF.noClosedFin {A : Type u} [Group A] [TopologicalSpace A] [TDLC A] (hA : PropF A) : NoClosedFin A := by
  intro M hM _
  obtain ⟨U, hU, hUc, -⟩ := exists_compactOpen (Filter.univ_mem : univ ∈ 𝓝 (1 : A))
  have h : Dense (M : Set A) := by
    refine hA.dense hU hUc (s := range fun q : A ⧸ M => q.out) (finite_range _) fun a => ?_
    refine ⟨_, ⟨(a : A ⧸ M), rfl⟩, 1, one_mem _, ((a : A ⧸ M).out)⁻¹ * a, ?_, by group⟩
    exact QuotientGroup.eq.1 (Quotient.out_eq' _)
  exact Subgroup.coe_eq_univ.1 (by rw [← hM.closure_eq, h.closure_eq])

omit [IsTopologicalGroup A] [IsTopologicalGroup H] in
/-- A group without proper closed subgroups of finite index acts trivially on finite Hausdorff spaces. -/
theorem NoClosedFin.smul_eq (hH : NoClosedFin H) {Y : Type*} [TopologicalSpace Y] [T2Space Y] [Finite Y]
    [MulAction A Y] [ContinuousSMul A Y] (f : H →* A) (hf : Continuous f) (h : H) (y : Y) :
    f h • y = y := by
  let _ : MulAction H Y := MulAction.compHom Y f
  have h1 : MulAction.stabilizer H y = ⊤ := by
    refine hH _ ?_ ⟨?_⟩
    · exact isClosed_singleton.preimage ((hf.smul continuous_const : Continuous fun h : H => f h • y))
    · have : Finite (H ⧸ MulAction.stabilizer H y) :=
        Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer H y)
      exact Subgroup.index_ne_zero_of_finite
  have h2 : h ∈ MulAction.stabilizer H y := by rw [h1]; trivial
  exact h2

end NonElementaryGroupWithoutUrs
