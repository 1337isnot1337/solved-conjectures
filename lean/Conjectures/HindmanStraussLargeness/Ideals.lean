import Conjectures.HindmanStraussDensityJ.PiecewiseSyndetic

/-!
# Minimal left ideals

Left ideals, minimal left ideals and the smallest ideal of an additive semigroup, first for an
arbitrary compact Hausdorff semigroup with continuous right translations and then for the
ultrafilters on a commutative semigroup. The definitions of quasi-central and strongly central sets
are stated here, together with the characterization of the closure of the smallest ideal by
piecewise syndetic members.
-/

open Filter
open scoped Topology

namespace HindmanStraussLargeness

section Algebra

variable {X : Type*} [AddSemigroup X]

/-- A nonempty set that is closed under addition of arbitrary elements on the left. -/
def IsLeftIdeal (L : Set X) : Prop := L.Nonempty ∧ ∀ u, ∀ x ∈ L, u + x ∈ L

/-- A left ideal that contains no smaller left ideal. -/
def IsMinimalLeftIdeal (L : Set X) : Prop := Minimal IsLeftIdeal L

variable (X) in
/-- The union of the minimal left ideals. -/
def smallestIdeal : Set X := ⋃₀ {L | IsMinimalLeftIdeal L}

theorem isLeftIdeal_range (x : X) : IsLeftIdeal (Set.range (· + x)) :=
  ⟨⟨x + x, x, rfl⟩, by rintro u _ ⟨y, rfl⟩; exact ⟨u + y, add_assoc _ _ _⟩⟩

theorem IsMinimalLeftIdeal.eq_range {L : Set X} (hL : IsMinimalLeftIdeal L) {x : X} (hx : x ∈ L) :
    L = Set.range (· + x) :=
  hL.eq_of_ge (isLeftIdeal_range x) (by rintro _ ⟨u, rfl⟩; exact hL.prop.2 u x hx)

/-- An element belongs to the smallest ideal exactly if it can be recovered from each of its left
translates. -/
theorem mem_smallestIdeal {x : X} : x ∈ smallestIdeal X ↔ ∀ w, ∃ u, u + (w + x) = x := by
  constructor
  · rintro ⟨L, hL, hx⟩ w
    have h : x ∈ Set.range (· + (w + x)) := by
      rw [← IsMinimalLeftIdeal.eq_range hL (hL.prop.2 w x hx)]; exact hx
    exact h
  · intro h
    refine ⟨Set.range (· + x), ⟨isLeftIdeal_range x, ?_⟩, ?_⟩
    · rintro J ⟨⟨y, hy⟩, hJ⟩ hJx _ ⟨v, rfl⟩
      obtain ⟨w, rfl⟩ := hJx hy
      obtain ⟨u, hu⟩ := h w
      refine hJ v x ?_
      rw [← hu]
      exact hJ u _ hy
    · obtain ⟨u, hu⟩ := h x
      exact ⟨u + x, by rw [← hu]; simp only [add_assoc, hu]⟩

theorem isMinimalLeftIdeal_range {x : X} (hx : x ∈ smallestIdeal X) :
    IsMinimalLeftIdeal (Set.range (· + x)) := by
  obtain ⟨L, hL, h⟩ := hx
  rw [← IsMinimalLeftIdeal.eq_range hL h]
  exact hL

/-- The smallest ideal is closed under addition on the left. -/
theorem smallestIdeal_add_left (s : X) {x : X} (hx : x ∈ smallestIdeal X) :
    s + x ∈ smallestIdeal X := by
  obtain ⟨L, hL, h⟩ := hx
  exact ⟨L, hL, hL.prop.2 s x h⟩

/-- The smallest ideal is closed under addition on the right. -/
theorem smallestIdeal_add_right {x : X} (hx : x ∈ smallestIdeal X) (s : X) :
    x + s ∈ smallestIdeal X := by
  refine mem_smallestIdeal.2 fun w => ?_
  obtain ⟨u, hu⟩ := mem_smallestIdeal.1 hx w
  exact ⟨u, by rw [← add_assoc w, ← add_assoc, hu]⟩

/-- An element `x` of a minimal left ideal satisfies `x + e = x` for each idempotent `e` in the
ideal. -/
theorem IsMinimalLeftIdeal.add_idempotent {L : Set X} (hL : IsMinimalLeftIdeal L) {x e : X}
    (hx : x ∈ L) (he : e ∈ L) (hee : e + e = e) : x + e = x := by
  rw [hL.eq_range he] at hx
  obtain ⟨u, rfl⟩ := hx
  simp only [add_assoc, hee]

end Algebra

section Compact

variable {X : Type*} [AddSemigroup X] [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem isClosed_range_add (hc : ∀ r : X, Continuous (· + r)) (r : X) :
    IsClosed (Set.range (· + r)) := (isCompact_range (hc r)).isClosed

theorem IsMinimalLeftIdeal.isClosed (hc : ∀ r : X, Continuous (· + r)) {L : Set X}
    (hL : IsMinimalLeftIdeal L) : IsClosed L := by
  obtain ⟨x, hx⟩ := hL.prop.1
  rw [hL.eq_range hx]
  exact isClosed_range_add hc x

/-- Every left ideal of a compact right topological semigroup contains a minimal left ideal. -/
theorem IsLeftIdeal.exists_minimal (hc : ∀ r : X, Continuous (· + r)) {J : Set X}
    (hJ : IsLeftIdeal J) : ∃ L ⊆ J, IsMinimalLeftIdeal L := by
  obtain ⟨x, hx⟩ := hJ.1
  obtain ⟨L, hLx, hL⟩ : ∃ L ⊆ Set.range (· + x),
      Minimal (· ∈ {L : Set X | IsClosed L ∧ IsLeftIdeal L}) L := by
    refine zorn_superset_nonempty _ (fun c hcS hch hcne => ?_) _
      ⟨isClosed_range_add hc x, isLeftIdeal_range x⟩
    have : Nonempty c := hcne.to_subtype
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun s hs => (hcS hs).1, ?_, fun u y hy s hs =>
      (hcS hs).2.2 u y (hy s hs)⟩, fun s hs => Set.sInter_subset_of_mem hs⟩
    rw [Set.sInter_eq_iInter]
    exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      (DirectedOn.directed_val (IsChain.directedOn hch.symm))
      (fun i => (hcS i.2).2.1) (fun i => (hcS i.2).1.isCompact) (fun i => (hcS i.2).1)
  refine ⟨L, hLx.trans ?_, hL.prop.2, fun M hM hML => ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact hJ.2 u x hx
  · obtain ⟨y, hy⟩ := hM.1
    have h1 : Set.range (· + y) ⊆ M := by rintro _ ⟨u, rfl⟩; exact hM.2 u y hy
    exact (hL.le_of_le ⟨isClosed_range_add hc y, isLeftIdeal_range y⟩ (h1.trans hML)).trans h1

theorem IsMinimalLeftIdeal.exists_idempotent (hc : ∀ r : X, Continuous (· + r)) {L : Set X}
    (hL : IsMinimalLeftIdeal L) : ∃ e ∈ L, e + e = e :=
  exists_idempotent_in_compact_add_subsemigroup hc L hL.prop.1 (hL.isClosed hc).isCompact
    fun x _ y hy => hL.prop.2 x y hy

omit [CompactSpace X] in
/-- **Formula (1).** The smallest ideal of a compact subsemigroup that meets the smallest ideal of
the whole semigroup is the intersection with that ideal. -/
theorem smallestIdeal_subsemigroup (hc : ∀ r : X, Continuous (· + r)) (Y : AddSubsemigroup X)
    (hY : IsCompact (Y : Set X)) (h : ((Y : Set X) ∩ smallestIdeal X).Nonempty) :
    ((↑) : Y → X) '' smallestIdeal Y = (Y : Set X) ∩ smallestIdeal X := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY
  have hcY : ∀ r : Y, Continuous (· + r) := fun r =>
    ((hc r).comp continuous_subtype_val).subtype_mk _
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨s.2, ?_⟩
    obtain ⟨t, ht, htK⟩ := h
    obtain ⟨u, hu⟩ := mem_smallestIdeal.1 hs ⟨t, ht⟩
    rw [← hu]
    exact smallestIdeal_add_left (X := X) _ (smallestIdeal_add_right htK _)
  · rintro s ⟨hsY, hsK⟩
    obtain ⟨L, hLs, hL⟩ := (isLeftIdeal_range (⟨s, hsY⟩ : Y)).exists_minimal hcY
    obtain ⟨e, he, hee⟩ := hL.exists_idempotent hcY
    obtain ⟨a, ha⟩ := hLs he
    have hM := isMinimalLeftIdeal_range hsK
    have h1 : (e : X) ∈ Set.range (· + s) := ⟨a, congrArg Subtype.val ha⟩
    have h2 : s ∈ Set.range (· + s) := by
      obtain ⟨u, hu⟩ := mem_smallestIdeal.1 hsK s
      exact ⟨u + s, by simp only [add_assoc, hu]⟩
    have h3 : s + e = s := hM.add_idempotent h2 h1 (congrArg Subtype.val hee)
    exact ⟨⟨s, hsY⟩ + e, smallestIdeal_add_left _ ⟨L, hL, he⟩, h3⟩

end Compact

/-! ### Ultrafilters -/

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

open HindmanStraussDensityJ (IsPiecewiseSyndetic mem_add)
open HLSConsecutiveTriples (IsMinimalIdempotent exists_minimalIdempotent)
open EssentialCrMatrixPreimages (Regular Essential)

section Ultrafilter

variable {S T : Type*} [AddCommSemigroup S] [AddCommSemigroup T]

/-- The set belongs to an idempotent ultrafilter in the closure of the smallest ideal. -/
def IsQuasiCentral (C : Set S) : Prop :=
  ∃ p ∈ closure (smallestIdeal (Ultrafilter S)), p + p = p ∧ C ∈ p

/-- Each minimal left ideal contains an idempotent ultrafilter that has the set as a member. -/
def IsStronglyCentral (C : Set S) : Prop :=
  ∀ L : Set (Ultrafilter S), IsMinimalLeftIdeal L → ∃ p ∈ L, p + p = p ∧ C ∈ p

/-- The definition of strongly central sets with all left ideals. -/
theorem isStronglyCentral_iff {C : Set S} : IsStronglyCentral C ↔
    ∀ L : Set (Ultrafilter S), IsLeftIdeal L → ∃ p ∈ L, p + p = p ∧ C ∈ p := by
  refine ⟨fun h L hL => ?_, fun h L hL => h L hL.prop⟩
  obtain ⟨M, hML, hM⟩ := hL.exists_minimal Ultrafilter.continuous_add_left
  obtain ⟨p, hp, h1⟩ := h M hM
  exact ⟨p, hML hp, h1⟩

omit [AddCommSemigroup S] in
/-- An ultrafilter lies in the closure of a set exactly if each member belongs to an element of the
set. -/
theorem mem_closure_iff_members {K : Set (Ultrafilter S)} {p : Ultrafilter S} :
    p ∈ closure K ↔ ∀ B ∈ p, ∃ u ∈ K, B ∈ u := by
  rw [ultrafilterBasis_is_basis.mem_closure_iff]
  constructor
  · intro h B hB
    obtain ⟨u, hu, huK⟩ := h _ ⟨B, rfl⟩ hB
    exact ⟨u, huK, hu⟩
  · rintro h _ ⟨B, rfl⟩ hB
    obtain ⟨u, huK, hu⟩ := h B hB
    exact ⟨u, hu, huK⟩

theorem mem_smallestIdeal_of_minimal {p : Ultrafilter S} (hp : IsMinimalIdempotent p) :
    p ∈ smallestIdeal (Ultrafilter S) := mem_smallestIdeal.2 hp.2

/-- A set is piecewise syndetic exactly if it belongs to an ultrafilter in the smallest ideal. -/
theorem isPiecewiseSyndetic_iff {C : Set S} :
    IsPiecewiseSyndetic C ↔ ∃ u ∈ smallestIdeal (Ultrafilter S), C ∈ u := by
  constructor
  · intro h
    obtain ⟨n, p, hp, h1⟩ := h.exists_minimal
    exact ⟨pure n + p, smallestIdeal_add_left _ (mem_smallestIdeal_of_minimal hp),
      mem_add.2 (show n ∈ {x | {y | x + y ∈ C} ∈ p} from h1)⟩
  · rintro ⟨u, ⟨L, hL, hu⟩, hC⟩
    obtain ⟨e, he, hee⟩ := IsMinimalLeftIdeal.exists_idempotent Ultrafilter.continuous_add_left hL
    rw [← hL.add_idempotent hu he hee] at hC
    obtain ⟨x, hx⟩ := u.nonempty_of_mem (mem_add.1 hC)
    exact (HindmanStraussDensityJ.piecewiseSyndetic_of_minimal
      ⟨hee, mem_smallestIdeal.1 ⟨L, hL, he⟩⟩ hx).of_shift

/-- The closure of the smallest ideal consists of the ultrafilters all of whose members are
piecewise syndetic. -/
theorem mem_closure_smallestIdeal {p : Ultrafilter S} :
    p ∈ closure (smallestIdeal (Ultrafilter S)) ↔ ∀ B ∈ p, IsPiecewiseSyndetic B := by
  simp only [mem_closure_iff_members, isPiecewiseSyndetic_iff]

theorem isQuasiCentral_iff {C : Set S} : IsQuasiCentral C ↔ Essential IsPiecewiseSyndetic C := by
  constructor
  · rintro ⟨p, h, hp, hC⟩
    exact ⟨p, hp, hC, mem_closure_smallestIdeal.1 h⟩
  · rintro ⟨p, hp, hC, h⟩
    exact ⟨p, mem_closure_smallestIdeal.2 h, hp, hC⟩

theorem regular_piecewiseSyndetic : Regular (IsPiecewiseSyndetic (M := S)) where
  empty h := by
    obtain ⟨u, -, hu⟩ := isPiecewiseSyndetic_iff.1 h
    exact u.empty_notMem hu
  split := by
    intro A B C hA h
    obtain ⟨u, hu, hAu⟩ := isPiecewiseSyndetic_iff.1 hA
    exact (Ultrafilter.union_mem_iff.1 (mem_of_superset hAu h)).imp
      (fun h => isPiecewiseSyndetic_iff.2 ⟨u, hu, h⟩) fun h => isPiecewiseSyndetic_iff.2 ⟨u, hu, h⟩
  shift := fun _ _ h => h.of_shift

/-- The closure of the smallest ideal is closed under addition. -/
theorem closure_smallestIdeal_add {p q : Ultrafilter S}
    (hq : q ∈ closure (smallestIdeal (Ultrafilter S))) :
    p + q ∈ closure (smallestIdeal (Ultrafilter S)) :=
  mem_closure_smallestIdeal.2 (regular_piecewiseSyndetic.add (mem_closure_smallestIdeal.1 hq))

/-- An additive map that sends one ultrafilter to the smallest ideal sends the whole smallest
ideal there. -/
theorem map_smallestIdeal (f : S →ₙ+ T) {v : Ultrafilter S}
    (hv : v.map f ∈ smallestIdeal (Ultrafilter T)) {q : Ultrafilter S}
    (hq : q ∈ smallestIdeal (Ultrafilter S)) : q.map f ∈ smallestIdeal (Ultrafilter T) := by
  obtain ⟨u, hu⟩ := mem_smallestIdeal.1 hq v
  rw [← hu, HLSConsecutiveTriples.map_add', HLSConsecutiveTriples.map_add']
  exact smallestIdeal_add_left _ (smallestIdeal_add_right hv _)

/-- If the images of `w` under several additive maps lie in the smallest ideals, then some
ultrafilter in the smallest ideal has the same images. -/
theorem exists_lift {ι : Type*} {T : ι → Type*} [∀ i, AddCommSemigroup (T i)]
    (f : ∀ i, S →ₙ+ T i) {w : Ultrafilter S}
    (hw : ∀ i, w.map (f i) ∈ smallestIdeal (Ultrafilter (T i))) :
    ∃ w' ∈ smallestIdeal (Ultrafilter S), ∀ i, w'.map (f i) = w.map (f i) := by
  obtain ⟨L, hLw, hL⟩ := (isLeftIdeal_range w).exists_minimal Ultrafilter.continuous_add_left
  obtain ⟨e, he, hee⟩ := IsMinimalLeftIdeal.exists_idempotent Ultrafilter.continuous_add_left hL
  obtain ⟨a, ha⟩ := hLw he
  refine ⟨w + e, smallestIdeal_add_left _ ⟨L, hL, he⟩, fun i => ?_⟩
  have hM := isMinimalLeftIdeal_range (hw i)
  have h1 : e.map (f i) ∈ Set.range (· + w.map (f i)) :=
    ⟨a.map (f i), by rw [← ha]; exact (HLSConsecutiveTriples.map_add' _ _ _).symm⟩
  have h2 : w.map (f i) ∈ Set.range (· + w.map (f i)) := by
    obtain ⟨u, hu⟩ := mem_smallestIdeal.1 (hw i) (w.map (f i))
    exact ⟨u + w.map (f i), by simp only [add_assoc, hu]⟩
  rw [HLSConsecutiveTriples.map_add']
  exact hM.add_idempotent h2 h1 (by rw [← HLSConsecutiveTriples.map_add', hee])

omit [AddCommSemigroup S] in
/-- A limit of points of a closed set along an ultrafilter belongs to the set. -/
theorem bind_mem_closed {A : Type*} {F : Set (Ultrafilter S)} (hF : IsClosed F) (q : Ultrafilter A)
    {u : A → Ultrafilter S} (h : ∀ a, u a ∈ F) : q.bind u ∈ F := by
  rw [← hF.closure_eq, mem_closure_iff_members]
  intro B hB
  obtain ⟨a, ha⟩ := q.nonempty_of_mem (show {a | B ∈ u a} ∈ q from hB)
  exact ⟨u a, h a, ha⟩

end Ultrafilter

end HindmanStraussLargeness
