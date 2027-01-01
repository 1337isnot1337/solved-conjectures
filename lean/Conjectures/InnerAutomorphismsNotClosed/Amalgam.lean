import Conjectures.FreeProPPerfectAutomorphisms.Basic
import Mathlib.GroupTheory.PushoutI
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected

/-!
# Amalgams and the group topology with a given open subgroup

* `Amalg f g` is the amalgam of two groups over a common subgroup, as an instance of Mathlib's pushout
  of groups.
* `OpenData` describes an injective homomorphism `j` from a topological group `U` to a group `G` such
  that conjugation by every element of `G` maps small neighbourhoods of 1 in the image to small
  neighbourhoods of 1.  Then `G` has a group topology for which `j` is an open embedding.  This is the
  part of the standard fact at the beginning of Section 6 of the written proof that is used.
-/

namespace InnerAutomorphismsNotClosed

open Filter Topology

section Amalgam

variable {A B C : Type} [Group A] [Group B] [Group C]

/-- The family of the two factors of an amalgam. -/
def Fam (A B : Type) : Bool → Type
  | true => A
  | false => B

instance (i : Bool) : Group (Fam A B i) := match i with
  | true => inferInstanceAs (Group A)
  | false => inferInstanceAs (Group B)

/-- The family of the two homomorphisms from the common subgroup. -/
def famHom (f : C →* A) (g : C →* B) : ∀ i, C →* Fam A B i
  | true => f
  | false => g

/-- The amalgam `A *_C B`. -/
def Amalg (f : C →* A) (g : C →* B) : Type := Monoid.PushoutI (famHom f g)

variable (f : C →* A) (g : C →* B)

instance : Group (Amalg f g) := inferInstanceAs (Group (Monoid.PushoutI (famHom f g)))

/-- The homomorphism from the first factor. -/
def Amalg.inl : A →* Amalg f g := Monoid.PushoutI.of (φ := famHom f g) true
/-- The homomorphism from the second factor. -/
def Amalg.inr : B →* Amalg f g := Monoid.PushoutI.of (φ := famHom f g) false

theorem famHom_injective {f : C →* A} {g : C →* B} (hf : Function.Injective f)
    (hg : Function.Injective g) : ∀ i, Function.Injective (famHom f g i)
  | true => hf
  | false => hg

theorem Amalg.inl_injective {f : C →* A} {g : C →* B} (hf : Function.Injective f)
    (hg : Function.Injective g) : Function.Injective (Amalg.inl f g) :=
  Monoid.PushoutI.of_injective (famHom_injective hf hg) true
theorem Amalg.inr_injective {f : C →* A} {g : C →* B} (hf : Function.Injective f)
    (hg : Function.Injective g) : Function.Injective (Amalg.inr f g) :=
  Monoid.PushoutI.of_injective (famHom_injective hf hg) false

theorem Amalg.inl_eq_inr (c : C) : Amalg.inl f g (f c) = Amalg.inr f g (g c) :=
  (Monoid.PushoutI.of_apply_eq_base (famHom f g) true c).trans
    (Monoid.PushoutI.of_apply_eq_base (famHom f g) false c).symm

/-- The two factors generate the amalgam. -/
theorem Amalg.mem_of {H : Subgroup (Amalg f g)} (h1 : ∀ a, Amalg.inl f g a ∈ H)
    (h2 : ∀ b, Amalg.inr f g b ∈ H) (x : Amalg f g) : x ∈ H := by
  refine Monoid.PushoutI.induction_on (φ := famHom f g) (motive := fun x => x ∈ H) x ?_ ?_ ?_
  · rintro (_ | _) a
    · exact h2 a
    · exact h1 a
  · intro c
    rw [← Monoid.PushoutI.of_apply_eq_base (famHom f g) true c]
    exact h1 _
  · exact fun _ _ => mul_mem

/-- The universal property of the amalgam. -/
theorem Amalg.exists_lift {K : Type} [Group K] (u : A →* K) (v : B →* K)
    (h : ∀ c, u (f c) = v (g c)) :
    ∃ k : Amalg f g →* K, (∀ a, k (Amalg.inl f g a) = u a) ∧ ∀ b, k (Amalg.inr f g b) = v b := by
  let w : ∀ i, Fam A B i →* K := fun i => match i with
    | true => u
    | false => v
  have hw : ∀ i, (w i).comp (famHom f g i) = u.comp f := by
    rintro (_ | _)
    · exact MonoidHom.ext fun c => (h c).symm
    · rfl
  exact ⟨Monoid.PushoutI.lift w (u.comp f) hw, fun a => Monoid.PushoutI.lift_of w _ hw (i := true) a,
    fun b => Monoid.PushoutI.lift_of w _ hw (i := false) b⟩

end Amalgam

section Open

variable {U G : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [Group G]

/-- Conjugation by `x` preserves the filter of the neighbourhoods of 1 in the image of `U`. -/
def ConjCont (j : U →* G) (x : G) : Prop :=
  Tendsto (fun z => x * z * x⁻¹) (map j (𝓝 1)) (map j (𝓝 1))

omit [IsTopologicalGroup U] in
theorem conjCont_one (j : U →* G) : ConjCont j 1 := by
  have h : (fun z : G => 1 * z * 1⁻¹) = id := funext fun z => by simp
  rw [ConjCont, h]; exact tendsto_id

omit [IsTopologicalGroup U] in
theorem ConjCont.mul {j : U →* G} {x y : G} (hx : ConjCont j x) (hy : ConjCont j y) :
    ConjCont j (x * y) := (hx.comp hy).congr fun z => by
  simp [mul_assoc]

/-- An injective homomorphism `j` such that conjugation by all elements preserves the
neighbourhood filter. -/
structure OpenData (j : U →* G) : Prop where
  inj : Function.Injective j
  conj : ∀ x, ConjCont j x

/-- The topology on `G` for which `j` is an open embedding. -/
@[instance_reducible] def openBasis {j : U →* G} (h : OpenData j) : GroupFilterBasis G where
  sets := {S | ∃ W ∈ 𝓝 (1 : U), S = j '' W}
  nonempty := ⟨_, Set.univ, univ_mem, rfl⟩
  inter_sets := by
    rintro _ _ ⟨V, hV, rfl⟩ ⟨W, hW, rfl⟩
    exact ⟨_, ⟨_, inter_mem hV hW, rfl⟩, Set.image_inter_subset _ _ _⟩
  one' := by
    rintro _ ⟨W, hW, rfl⟩
    exact ⟨1, mem_of_mem_nhds hW, map_one j⟩
  mul' := by
    rintro _ ⟨W, hW, rfl⟩
    obtain ⟨V, hV, hVW⟩ := exists_nhds_one_split hW
    refine ⟨_, ⟨V, hV, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, hVW a ha b hb, map_mul j a b⟩
  inv' := by
    rintro _ ⟨W, hW, rfl⟩
    refine ⟨_, ⟨W⁻¹, inv_mem_nhds_one U hW, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, ha, map_inv j a⟩
  conj' := by
    rintro x _ ⟨W, hW, rfl⟩
    exact ⟨_, ⟨_, h.conj x (image_mem_map hW), rfl⟩, Set.image_subset_iff.2 fun u hu => hu⟩

variable {j : U →* G} (h : OpenData j)

theorem openBasis_nhds : @nhds G (openBasis h).topology 1 = map j (𝓝 1) := by
  rw [(openBasis h).nhds_one_eq]
  ext S
  rw [FilterBasis.mem_filter_iff]
  constructor
  · rintro ⟨_, ⟨W, hW, rfl⟩, hS⟩
    exact mem_of_superset (image_mem_map hW) hS
  · exact fun hS => ⟨_, ⟨_, hS, rfl⟩, Set.image_preimage_subset _ _⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- A homomorphism that maps the neighbourhood filter of 1 to that of 1 is an open embedding. -/
theorem isOpenEmbedding_of_nhds {j : U →* G} (hj : Function.Injective j) (h : 𝓝 (1 : G) = map j (𝓝 1)) :
    IsOpenEmbedding j := by
  have hc : Continuous j := continuous_of_continuousAt_one j (by
    rw [ContinuousAt, map_one, h]; exact tendsto_map)
  refine .of_continuous_injective_isOpenMap hc hj ?_
  exact IsOpenMap.of_nhds_le fun x => by
    have h1 : 𝓝 (j x) = map (fun g => j x * g) (𝓝 1) := by rw [map_mul_left_nhds_one]
    have h2 : 𝓝 x = map (fun g => x * g) (𝓝 1) := by rw [map_mul_left_nhds_one]
    rw [h1, h2, h, map_map, map_map]
    refine le_of_eq (congrArg (fun k => map k (𝓝 1)) (funext fun u => ?_))
    exact (map_mul j x u).symm

omit [IsTopologicalGroup U] in
theorem t2_of_isOpenEmbedding [T2Space U] {j : U →* G} (hj : IsOpenEmbedding j) : T2Space G := by
  refine IsTopologicalGroup.t2Space_of_one_sep fun x hx => ?_
  by_cases h : x ∈ Set.range j
  · obtain ⟨u, rfl⟩ := h
    have hu : (1 : U) ≠ u := fun h => hx (by rw [← h, map_one])
    refine ⟨j '' {u}ᶜ, ?_, ?_⟩
    · exact (hj.isOpenMap _ isOpen_compl_singleton).mem_nhds ⟨1, hu, map_one j⟩
    · rintro ⟨v, hv, h⟩
      exact hv (hj.injective h)
  · exact ⟨_, hj.isOpen_range.mem_nhds ⟨1, map_one j⟩, h⟩

omit [IsTopologicalGroup U] in
theorem locallyCompact_of_isOpenEmbedding [CompactSpace U] {j : U →* G} (hj : IsOpenEmbedding j) :
    LocallyCompactSpace G :=
  (isCompact_range hj.continuous).locallyCompactSpace_of_mem_nhds_of_group
    (hj.isOpen_range.mem_nhds ⟨1, map_one j⟩)

end Open

/-- Small open subgroups of a profinite group `U` give small open subgroups of the target of an open
continuous homomorphism. -/
theorem nonarchimedean_of_open {U G : Type} [Group U] [TopologicalSpace U] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [FreeProPPerfectAutomorphisms.Profin U] {j : U →* G}
    (hc : Continuous j) (ho : IsOpenMap j) : NonarchimedeanGroup G := by
  refine { is_nonarchimedean := fun W hW => ?_ }
  have h1 : j ⁻¹' W ∈ 𝓝 (1 : U) := hc.continuousAt.preimage_mem_nhds (by rwa [map_one])
  obtain ⟨N, hN⟩ := FreeProPPerfectAutomorphisms.exists_openNormal_le isOpen_interior
    (mem_interior_iff_mem_nhds.2 h1)
  refine ⟨⟨N.toSubgroup.map j, ho _ N.isOpen'⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (interior_subset (hN hu) : u ∈ j ⁻¹' W)


end InnerAutomorphismsNotClosed
