import Conjectures.StickySubgroups.Tree
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Basic.Countable.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The topologies on `G`, `S` and `H`, and Lemma 5
-/

namespace StickySubgroups

open Filter Topology Pointwise TopologicalSpace

/-! ### Groups of permutations with a commensurated subgroup

`Γ` is a group of permutations of a set `Ω` and `V` is a group of permutations.  The pointwise
stabilisers in `Γ ∩ V` of finite sets are the neighbourhoods of `1` of a group topology on `Γ`
if conjugation is continuous at `1` for them.  This is the statement of Bourbaki, General Topology,
III §1.2, in the case needed. -/

section perm

variable {Ω : Type} (Γ V : Subgroup (Equiv.Perm Ω))

/-- The pointwise stabiliser of `F` in `Γ ∩ V`. -/
def stab (F : Finset Ω) : Subgroup Γ where
  carrier := {s | (s : Equiv.Perm Ω) ∈ V ∧ ∀ x ∈ F, (s : Equiv.Perm Ω) x = x}
  one_mem' := ⟨one_mem V, fun _ _ => rfl⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, fun x hx => by
    change (_ : Equiv.Perm Ω) ((_ : Equiv.Perm Ω) x) = x
    rw [hb.2 x hx, ha.2 x hx]⟩
  inv_mem' := fun ha => ⟨inv_mem ha.1, fun x hx => by
    rw [Subgroup.coe_inv, Equiv.Perm.inv_eq_iff_eq, ha.2 x hx]⟩

theorem mem_stab {F : Finset Ω} {s : Γ} :
    s ∈ stab Γ V F ↔ (s : Equiv.Perm Ω) ∈ V ∧ ∀ x ∈ F, (s : Equiv.Perm Ω) x = x := Iff.rfl

theorem stab_anti {F F' : Finset Ω} (h : F ⊆ F') : stab Γ V F' ≤ stab Γ V F :=
  fun _ hs => ⟨hs.1, fun x hx => hs.2 x (h hx)⟩

/-- Conjugation by elements of `Γ` is continuous at `1`. -/
def Adm : Prop := ∀ g : Γ, ∀ F : Finset Ω, ∃ F' : Finset Ω, ∀ s ∈ stab Γ V F',
  g * s * g⁻¹ ∈ stab Γ V F

variable {Γ V}

open Classical in
/-- The filter basis of the stabilisers. -/
@[reducible] def basis (h : Adm Γ V) : GroupFilterBasis Γ where
  sets := Set.range fun F => (stab Γ V F : Set Γ)
  nonempty := ⟨_, ∅, rfl⟩
  inter_sets := by
    rintro _ _ ⟨F, rfl⟩ ⟨F', rfl⟩
    exact ⟨_, ⟨F ∪ F', rfl⟩, Set.subset_inter (stab_anti Γ V Finset.subset_union_left)
      (stab_anti Γ V Finset.subset_union_right)⟩
  one' := by
    rintro _ ⟨F, rfl⟩
    exact one_mem (stab Γ V F)
  mul' := by
    rintro _ ⟨F, rfl⟩
    refine ⟨_, ⟨F, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (stab Γ V F).mul_mem ha hb
  inv' := by
    rintro _ ⟨F, rfl⟩
    exact ⟨_, ⟨F, rfl⟩, fun a ha => (stab Γ V F).inv_mem ha⟩
  conj' := by
    rintro g _ ⟨F, rfl⟩
    obtain ⟨F', hF'⟩ := h g F
    exact ⟨_, ⟨F', rfl⟩, fun s hs => hF' s hs⟩

/-- The group topology on `Γ`. -/
@[reducible] def topo (h : Adm Γ V) : TopologicalSpace Γ := (basis h).topology

theorem topo_group (h : Adm Γ V) : @IsTopologicalGroup Γ (topo h) _ :=
  (basis h).isTopologicalGroup

variable (h : Adm Γ V)

theorem nhds_one : @HasBasis Γ (Finset Ω) (@nhds Γ (topo h) 1) (fun _ => True)
    fun F => (stab Γ V F : Set Γ) := by
  let := topo h
  refine ((basis h).nhds_one_hasBasis).to_hasBasis ?_ ?_
  · rintro _ ⟨F, rfl⟩
    exact ⟨F, trivial, subset_rfl⟩
  · rintro F -
    exact ⟨_, ⟨F, rfl⟩, subset_rfl⟩

theorem isOpen_stab (F : Finset Ω) : @IsOpen Γ (topo h) (stab Γ V F : Set Γ) := by
  let := topo h
  have := topo_group h
  exact Subgroup.isOpen_of_mem_nhds _ ((nhds_one h).mem_of_mem trivial)

theorem nhds_eq (g : Γ) : @HasBasis Γ (Finset Ω) (@nhds Γ (topo h) g) (fun _ => True)
    fun F => g • (stab Γ V F : Set Γ) := by
  let := topo h
  have := topo_group h
  have e : map (g * ·) (𝓝 (1 : Γ)) = 𝓝 g := by rw [map_mul_left_nhds, mul_one]
  rw [← e]
  exact (nhds_one h).map _

/-- The orbit maps are locally constant. -/
theorem isLocallyConstant_apply (x : Ω) :
    @IsLocallyConstant Γ Ω (topo h) fun s => (s : Equiv.Perm Ω) x := by
  let := topo h
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
  refine mem_of_superset ((nhds_eq h g).mem_of_mem (i := {x}) trivial) ?_
  rintro _ ⟨s, hs, rfl⟩
  change (g : Equiv.Perm Ω) ((s : Equiv.Perm Ω) x) = (g : Equiv.Perm Ω) x
  rw [hs.2 x (Finset.mem_singleton_self x)]

theorem t1 : @T1Space Γ (topo h) := by
  let := topo h
  have := topo_group h
  refine ⟨fun g => isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun a ha => ?_)⟩
  have hne : (a : Equiv.Perm Ω) ≠ (g : Equiv.Perm Ω) := fun e => ha (Subtype.ext e)
  obtain ⟨x, hx⟩ : ∃ x, (a : Equiv.Perm Ω) x ≠ (g : Equiv.Perm Ω) x := by
    by_contra c; push Not at c; exact hne (Equiv.ext c)
  refine mem_of_superset ((isLocallyConstant_apply h x).eventually_eq a) fun b hb e => hx ?_
  rw [← hb, e]

theorem totallyDisconnected : @TotallyDisconnectedSpace Γ (topo h) := by
  let := topo h
  have := topo_group h
  suffices TotallySeparatedSpace Γ by infer_instance
  refine totallySeparatedSpace_iff_exists_isClopen.2 fun a b hab => ?_
  obtain ⟨x, hx⟩ : ∃ x, (a : Equiv.Perm Ω) x ≠ (b : Equiv.Perm Ω) x := by
    by_contra c; push Not at c; exact hab (Subtype.ext (Equiv.ext c))
  refine ⟨_, (isLocallyConstant_apply h x).isClopen_fiber ((a : Equiv.Perm Ω) x), rfl, ?_⟩
  exact fun e => hx e.symm

/-- A map into `Γ ∩ V` is continuous if the images of the points are locally constant. -/
theorem continuous_of_locallyConstant {K : Type*} [TopologicalSpace K] (f : K → Γ)
    (hV : ∀ k, (f k : Equiv.Perm Ω) ∈ V)
    (hf : ∀ x, IsLocallyConstant fun k => (f k : Equiv.Perm Ω) x) :
    @Continuous K Γ _ (topo h) f := by
  let := topo h
  refine continuous_iff_continuousAt.2 fun k0 => ?_
  refine (nhds_eq h (f k0)).tendsto_right_iff.2 fun F _ => ?_
  have : ∀ᶠ k in 𝓝 k0, ∀ x ∈ F, (f k : Equiv.Perm Ω) x = (f k0 : Equiv.Perm Ω) x :=
    (eventually_all_finset F).2 fun x _ => (hf x).eventually_eq k0
  refine this.mono fun k hk => ?_
  refine ⟨(f k0)⁻¹ * f k, ⟨?_, fun x hx => ?_⟩, by simp⟩
  · exact mul_mem (inv_mem (hV k0)) (hV k)
  · change (f k0 : Equiv.Perm Ω)⁻¹ ((f k : Equiv.Perm Ω) x) = x
    rw [Equiv.Perm.inv_eq_iff_eq, hk x hx]

/-- The topology of `Γ ∩ V` is the topology of pointwise convergence. -/
theorem isInducing_pointwise [TopologicalSpace Ω] [DiscreteTopology Ω] :
    @IsInducing (stab Γ V ∅) (Ω → Ω) (@instTopologicalSpaceSubtype Γ _ (topo h)) _
      fun s x => ((s : Γ) : Equiv.Perm Ω) x := by
  let := topo h
  have := topo_group h
  refine isInducing_iff_nhds.2 fun s => le_antisymm ?_ ?_
  · refine (map_le_iff_le_comap).1 (tendsto_pi_nhds.2 fun x => ?_)
    exact ((isLocallyConstant_apply h x).continuous.comp continuous_subtype_val).tendsto s
  · rw [nhds_subtype]
    refine fun U hU => ?_
    obtain ⟨W, hW, hWU⟩ := mem_comap.1 hU
    obtain ⟨F, -, hF⟩ := (nhds_eq h (s : Γ)).mem_iff.1 hW
    refine mem_comap.2 ⟨{f | ∀ x ∈ F, f x = ((s : Γ) : Equiv.Perm Ω) x}, ?_, fun t ht => ?_⟩
    · refine (eventually_all_finset F).2 fun x _ => ?_
      exact (continuous_apply x).continuousAt.preimage_mem_nhds
        ((isOpen_discrete {((s : Γ) : Equiv.Perm Ω) x}).mem_nhds rfl)
    · refine hWU (hF ⟨(s : Γ)⁻¹ * (t : Γ), ⟨?_, fun x hx => ?_⟩, by simp⟩)
      · exact mul_mem (inv_mem s.2.1) t.2.1
      · change ((s : Γ) : Equiv.Perm Ω)⁻¹ (((t : Γ) : Equiv.Perm Ω) x) = x
        rw [Equiv.Perm.inv_eq_iff_eq]; exact ht x hx

theorem locallyCompact (hc : @IsCompact Γ (topo h) (stab Γ V ∅ : Set Γ)) :
    @LocallyCompactSpace Γ (topo h) := by
  let := topo h
  have := topo_group h
  exact hc.locallyCompactSpace_of_mem_nhds_of_group ((nhds_one h).mem_of_mem trivial)

/-- Cosets of the stabiliser of `F` in `Γ ∩ V`: there are countably many. -/
theorem countable_inner [Countable Ω] (F : Finset Ω) {X : Type*} (f : stab Γ V ∅ → X)
    (hf : ∀ a b : stab Γ V ∅, ((a : Γ)⁻¹ * (b : Γ)) ∈ stab Γ V F → f a = f b) :
    (Set.range f).Countable := by
  let r : stab Γ V ∅ → (F → Ω) := fun a x => ((a : Γ) : Equiv.Perm Ω) x.1
  have key : ∀ a b, r a = r b → f a = f b := by
    intro a b hab
    refine hf a b ⟨mul_mem (inv_mem a.2.1) b.2.1, fun x hx => ?_⟩
    change ((a : Γ) : Equiv.Perm Ω)⁻¹ (((b : Γ) : Equiv.Perm Ω) x) = x
    rw [Equiv.Perm.inv_eq_iff_eq]; exact (congrFun hab ⟨x, hx⟩).symm
  have : Countable (Set.range r) := inferInstance
  refine (Set.countable_range fun q : Set.range r => f q.2.choose).mono ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨r a, a, rfl⟩, key _ _ (Exists.choose_spec (⟨a, rfl⟩ : ∃ b, r b = r a))⟩

/-- If `Γ` is generated by `Γ ∩ V` and finitely many elements, the index of `Γ ∩ V` is
countable. -/
theorem countable_quotient [Countable Ω] (h : Adm Γ V) (T : Set Γ) (hT : T.Finite)
    (hgen : Subgroup.closure ((stab Γ V ∅ : Set Γ) ∪ T) = ⊤) : Countable (Γ ⧸ stab Γ V ∅) := by
  set U := stab Γ V ∅ with hU
  have orbit : ∀ q : Γ ⧸ U, (Set.range fun u : U => (u : Γ) • q).Countable := by
    intro q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      obtain ⟨F, hF⟩ := h g⁻¹ ∅
      refine countable_inner (Γ := Γ) (V := V) F (fun u : U => (u : Γ) • (g : Γ ⧸ U))
        fun a b hab => ?_
      change (((a : Γ) * g : Γ) : Γ ⧸ U) = (((b : Γ) * g : Γ) : Γ ⧸ U)
      rw [QuotientGroup.eq]
      have := hF _ hab
      rw [inv_inv] at this
      simpa [mul_assoc, hU] using this
  set T' : Set Γ := T ∪ T⁻¹ with hT'
  have hT'f : T'.Finite := hT.union hT.inv
  let step : Set (Γ ⧸ U) → Set (Γ ⧸ U) := fun S =>
    S ∪ (⋃ t ∈ T', (fun q => t • q) '' S) ∪ ⋃ q ∈ S, Set.range fun u : U => (u : Γ) • q
  let Sn : ℕ → Set (Γ ⧸ U) := fun n => step^[n] {((1 : Γ) : Γ ⧸ U)}
  have hs : ∀ n, Sn (n + 1) = step (Sn n) := fun n => Function.iterate_succ_apply' _ _ _
  have cnt : ∀ n, (Sn n).Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_singleton _
    | succ n ih =>
      rw [hs]
      exact (ih.union (hT'f.countable.biUnion fun _ _ => ih.image _)).union
        (ih.biUnion fun q _ => orbit q)
  set S := ⋃ n, Sn n with hS
  have inv : ∀ g : Γ, g ∈ (U : Set Γ) ∪ T' → ∀ q ∈ S, g • q ∈ S := by
    intro g hg q hq
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hq
    refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
    rw [hs]
    rcases hg with hg | hg
    · exact .inr (Set.mem_biUnion hn ⟨⟨g, hg⟩, rfl⟩)
    · exact .inl (.inr (Set.mem_biUnion hg ⟨q, hn, rfl⟩))
  have all : ∀ g : Γ, ∀ q ∈ S, g • q ∈ S := by
    intro g
    have hg : g ∈ Submonoid.closure ((U : Set Γ) ∪ T') := by
      have e : ((U : Set Γ) ∪ T)⁻¹ ∪ ((U : Set Γ) ∪ T) = (U : Set Γ) ∪ T' := by
        rw [Set.union_inv, inv_coe_set, hT']
        ext x; simp only [Set.mem_union]; tauto
      have : g ∈ Subgroup.closure ((U : Set Γ) ∪ T) := by rw [hgen]; trivial
      rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid, Set.union_comm, e] at this
      exact this
    induction hg using Submonoid.closure_induction with
    | mem x hx => exact inv x hx
    | one => intro q hq; rwa [one_smul]
    | mul a b _ _ ha hb => intro q hq; rw [mul_smul]; exact ha _ (hb _ hq)
  refine Set.countable_univ_iff.1 ((Set.countable_iUnion cnt).mono fun q _ => ?_)
  induction q using QuotientGroup.induction_on with
  | _ g =>
    have := all g ((1 : Γ) : Γ ⧸ U) (Set.mem_iUnion.2 ⟨0, rfl⟩)
    change ((g * 1 : Γ) : Γ ⧸ U) ∈ S at this
    rwa [mul_one] at this

theorem secondCountable [Countable Ω] (h : Adm Γ V) (T : Set Γ) (hT : T.Finite)
    (hgen : Subgroup.closure ((stab Γ V ∅ : Set Γ) ∪ T) = ⊤) :
    @SecondCountableTopology Γ (topo h) := by
  let := topo h
  have := topo_group h
  have := countable_quotient h T hT hgen
  set U := stab Γ V ∅ with hU
  have cnt : ∀ F, Countable (Γ ⧸ stab Γ V F) := by
    intro F
    have sec : ∀ q : Γ ⧸ U, (Set.range fun u : U =>
        ((q.out * (u : Γ) : Γ) : Γ ⧸ stab Γ V F)).Countable := by
      intro q
      refine countable_inner (Γ := Γ) (V := V) F
        (fun u : U => ((q.out * (u : Γ) : Γ) : Γ ⧸ stab Γ V F)) fun a b hab => ?_
      rw [QuotientGroup.eq]
      simpa [mul_assoc] using hab
    refine Set.countable_univ_iff.1 ((Set.countable_iUnion sec).mono fun q _ => ?_)
    induction q using QuotientGroup.induction_on with
    | _ g =>
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U g
      refine Set.mem_iUnion.2 ⟨(g : Γ ⧸ U), u⁻¹, ?_⟩
      simp only [hu, Subgroup.coe_inv, mul_inv_cancel_right]
  let B : Set (Set Γ) := ⋃ F : Finset Ω,
    Set.range fun q : Γ ⧸ stab Γ V F => (QuotientGroup.mk : Γ → Γ ⧸ stab Γ V F) ⁻¹' {q}
  have coset : ∀ (F : Finset Ω) (g : Γ),
      (QuotientGroup.mk : Γ → Γ ⧸ stab Γ V F) ⁻¹' {(g : Γ ⧸ stab Γ V F)} =
        g • (stab Γ V F : Set Γ) := by
    intro F g
    ext a
    rw [Set.mem_preimage, Set.mem_singleton_iff, eq_comm, QuotientGroup.eq,
      Set.mem_smul_set_iff_inv_smul_mem]
    rfl
  have hB : IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun u hu => ?_)
      fun a u ha hu => ?_
    · obtain ⟨F, q, rfl⟩ := Set.mem_iUnion.1 hu
      induction q using QuotientGroup.induction_on with
      | _ g => simp only [coset]; exact (isOpen_stab h F).smul g
    · obtain ⟨F, -, hF⟩ := (nhds_eq h a).mem_iff.1 (hu.mem_nhds ha)
      refine ⟨_, Set.mem_iUnion.2 ⟨F, (a : Γ ⧸ stab Γ V F), rfl⟩, rfl, ?_⟩
      simp only [coset]
      exact hF
  refine hB.secondCountableTopology ?_
  have := cnt
  exact Set.countable_iUnion fun F => Set.countable_range _

theorem map_nhds_subtype {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsOpen s) (x : s) :
    map Subtype.val (𝓝 x) = 𝓝 (x : X) := hs.isOpenEmbedding_subtypeVal.map_nhds_eq x

/-- There is only one group topology on `Γ` for which `Γ ∩ V` is open with its topology. -/
theorem topo_unique (t : TopologicalSpace Γ) (ht : @IsTopologicalGroup Γ t _)
    (hopen : @IsOpen Γ t (stab Γ V ∅ : Set Γ))
    (hW : @instTopologicalSpaceSubtype Γ (· ∈ (stab Γ V ∅ : Set Γ)) t =
      @instTopologicalSpaceSubtype Γ (· ∈ (stab Γ V ∅ : Set Γ)) (topo h)) : t = topo h := by
  refine IsTopologicalGroup.ext ht (topo_group h) ?_
  have a := @map_nhds_subtype Γ t _ hopen ⟨1, one_mem (stab Γ V ∅)⟩
  have b := @map_nhds_subtype Γ (topo h) _ (isOpen_stab h ∅) ⟨1, one_mem (stab Γ V ∅)⟩
  rw [hW] at a
  exact a.symm.trans b

end perm

/-! ### Lemma 5 -/

namespace Data

variable {p : ℕ} [Fact p.Prime] (D : Data p)

/-- **Lemma 5.** There is a finite set `F` of words such that `g s g⁻¹ ∈ W` and
`c_{g s g⁻¹} = c_s` for all `s ∈ W` that fix `F` pointwise. -/
theorem lemma5 {g : Equiv.Perm D.Word} (hg : g ∈ D.G) :
    ∃ F : Finset D.Word, ∀ s ∈ D.W, (∀ x ∈ F, s x = x) →
      g * s * g⁻¹ ∈ D.W ∧ ∀ x, D.cg (g * s * g⁻¹) x = D.cg s x := by
  classical
  have L := D.lab_of_mem hg
  set m := D.lm g with hm
  set n := D.ln g with hn
  have hR := D.Rset_finite L
  let E : Set (D.Word × D.Letter) := {q | ¬D.Good g m n q.1 q.2}
  set R := D.Rset g m n with hRdef
  let Dset : Set D.Word := {[], g⁻¹ []} ∪ {x | m x ∉ D.P ∨ n x ≠ 0} ∪
    (Prod.fst '' E ∪ (fun q => q.1 ++ [q.2]) '' E) ∪
    ((fun q => g⁻¹ q.1) '' R ∪ (fun q => g⁻¹ (q.1 ++ [q.2])) '' R)
  have hD : Dset.Finite := by
    refine ((((Set.finite_singleton _).insert _).union L.sup).union
      ((L.exc.image _).union (L.exc.image _))).union ((hR.image _).union (hR.image _))
  set Dm : Finset D.Word := hD.toFinset with hDm
  let e1 : D.Word → D.Word := fun x => x ++ [.inl ((m x)⁻¹ • D.o)]
  let e2 : D.Word × (D.Word × D.Letter) → D.Word := fun t => t.1 ++ [D.lt (m t.1)⁻¹ t.2.2]
  let Rm : Finset (D.Word × D.Letter) := hR.toFinset
  refine ⟨Dm ∪ Dm.image e1 ∪ (Dm ×ˢ Rm).image e2, fun s hs hfix => ?_⟩
  have S := D.isW_of_mem hs
  set ms := D.lm s with hms
  have fixD : ∀ x ∈ Dset, s x = x := fun x hx =>
    hfix x (Finset.mem_union_left _ (Finset.mem_union_left _ (hD.mem_toFinset.2 hx)))
  -- `s` preserves `Dset` and its complement
  have inD : ∀ x, s x ∈ Dset → x ∈ Dset := fun x hx => by
    have := s.injective (fixD _ hx)
    rwa [this] at hx
  have bad : ∀ q : D.Word × D.Letter, ¬D.Good g m n q.1 q.2 → q.1 ++ [q.2] ∈ Dset :=
    fun q hq => .inl (.inr (.inr ⟨q, hq, rfl⟩))
  -- `c_g (s x) = c_g x`
  have hc : ∀ x, D.c (m (s x)) = D.c (m x) := by
    intro x
    induction x using List.reverseRecOn with
    | nil => rw [S.root]
    | append_singleton x i ih =>
      by_cases hx : x ++ [i] ∈ Dset
      · rw [fixD _ hx]
      have g1 : D.Good g m n x i := by
        by_contra c; exact hx (bad (x, i) c)
      have g2 : D.Good g m n (s x) (D.lt (ms x) i) := by
        by_contra c
        have := bad (s x, _) c
        rw [← S.eq] at this
        exact hx (inD _ this)
      have h2 := g2.1
      rw [← S.eq] at h2
      rw [h2, ih, g1.1]
  have mP : ∀ x, x ∉ Dset → m x ∈ D.P ∧ n x = 0 := by
    intro x hx
    by_contra c
    rw [not_and_or] at c
    exact hx (.inl (.inl (.inr c)))
  -- the labels of `g s g⁻¹`
  let m' : D.Word → D.A := fun y => m (s (g⁻¹ y)) * ms (g⁻¹ y) * (m (g⁻¹ y))⁻¹
  have hP : ∀ y, m' y ∈ D.P ∧ n (s (g⁻¹ y)) = n (g⁻¹ y) := by
    intro y
    set x := g⁻¹ y with hx
    by_cases hxD : x ∈ Dset
    · refine ⟨?_, by rw [fixD _ hxD]⟩
      have h1 : e1 x ∈ Dm ∪ Dm.image e1 ∪ (Dm ×ˢ Rm).image e2 :=
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (hD.mem_toFinset.2 hxD)))
      have h2 := hfix _ h1
      simp only [e1] at h2
      rw [S.eq, fixD _ hxD] at h2
      have h3 := List.append_cancel_left h2
      simp only [List.cons.injEq, and_true] at h3
      change (Sum.inl _ : D.Letter) = .inl _ at h3
      have h4 : ms x • (m x)⁻¹ • D.o = (m x)⁻¹ • D.o := Sum.inl_injective h3
      simp only [m', ← hx, fixD _ hxD]
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, h4, smul_inv_smul]
    · have h1 := mP x hxD
      have h2 := mP (s x) (fun c => hxD (inD _ c))
      exact ⟨mul_mem (mul_mem h2.1 (S.mem _)) (inv_mem h1.1), by rw [h1.2, h2.2]⟩
  have hc' : ∀ y, D.c (m' y) = D.cg s [] := by
    intro y
    simp only [m', D.c_mul, D.c_inv, hc]
    have : D.c (ms (g⁻¹ y)) = D.cg s [] := D.cg_const hs _
    rw [this]; ring
  have key : D.IsW (g * s * g⁻¹) m' := by
    refine ⟨?_, fun y => (hP y).1, fun y => by rw [hc', hc'], fun y k => ?_⟩
    · have : s (g⁻¹ []) = g⁻¹ [] := fixD _ (.inl (.inl (.inl (by simp))))
      simp only [Equiv.Perm.mul_apply, this]
      simp
    set x := g⁻¹ y with hx
    have gx : g x = y := by simp [hx]
    by_cases hk : (y, k) ∈ R
    · have h1 : x ∈ Dset := .inr (.inl ⟨(y, k), hk, rfl⟩)
      have h2 : g⁻¹ (y ++ [k]) ∈ Dset := .inr (.inr ⟨(y, k), hk, rfl⟩)
      have f1 : (g * s * g⁻¹) y = y := by
        simp only [Equiv.Perm.mul_apply, ← hx, fixD _ h1, gx]
      have f2 : (g * s * g⁻¹) (y ++ [k]) = y ++ [k] := by
        simp only [Equiv.Perm.mul_apply, fixD _ h2]
        simp
      rw [f1, f2]
      have : D.lt (m' y) k = k := by
        have h3 : e2 (x, (y, k)) ∈ Dm ∪ Dm.image e1 ∪ (Dm ×ˢ Rm).image e2 :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.2
            ⟨hD.mem_toFinset.2 h1, hR.mem_toFinset.2 hk⟩))
        have h4 := hfix _ h3
        simp only [e2] at h4
        rw [S.eq, fixD _ h1] at h4
        have h5 := List.append_cancel_left h4
        simp only [List.cons.injEq, and_true] at h5
        simp only [m', ← hx, fixD _ h1, map_mul, Equiv.Perm.mul_apply, h5, lt_lt_inv]
      rw [this]
    · obtain ⟨x', i, good, ex, ei⟩ : ∃ x' i, D.Good g m n x' i ∧ g x' = y ∧
          g (x' ++ [i]) = y ++ [k] := not_not.1 hk
      have : x' = x := g.injective (ex.trans gx.symm)
      subst this
      have g2 : D.Good g m n (s x) (D.lt (ms x) i) := by
        by_contra c
        have h1 := bad (s x, _) c
        rw [← S.eq] at h1
        have h2 := inD _ h1
        rw [fixD _ h2] at h1
        have h3 := fixD _ h2
        rw [S.eq] at h3
        have h4 := D.concat_injective (a₁ := (s x, D.lt (ms x) i)) (a₂ := (x, i)) h3
        obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h4
        exact c (by simp only at h5 h6 ⊢; rw [h6, h5]; exact good)
      obtain ⟨-, k1, l1, e1'⟩ := good
      obtain ⟨-, k2, l2, e2'⟩ := g2
      have hk1 : k1 = k := by
        have := D.concat_injective (a₁ := (g x, k1)) (a₂ := (y, k)) (e1'.symm.trans ei)
        exact (Prod.ext_iff.1 this).2
      subst hk1
      have f1 : (g * s * g⁻¹) y = g (s x) := by simp only [Equiv.Perm.mul_apply, ← hx]
      have f2 : (g * s * g⁻¹) (y ++ [k1]) = g (s (x ++ [i])) := by
        simp only [Equiv.Perm.mul_apply, ← ei]
        simp
      rw [f1, f2, S.eq, e2']
      congr 2
      have hn' := (hP y).2
      rw [← hx] at hn'
      cases i with
      | inl b =>
        change k1 = _ at l1
        change k2 = _ at l2
        rw [l1, l2, lt_inl]
        congr 1
        simp only [m', ← hx, mul_smul, inv_smul_smul]
        rfl
      | inr j =>
        obtain ⟨a, ha, rfl⟩ := l1
        obtain ⟨b, hb, rfl⟩ := l2
        rw [lt_inr]
        congr 1
        change (b : ℤ) = j + _ at hb
        omega
  have W : g * s * g⁻¹ ∈ D.W := ⟨_, key⟩
  refine ⟨W, fun x => ?_⟩
  rw [D.cg_eq (key.lab D), hc', D.cg_const hs x]

/-! ### The topologies -/

theorem lemma5_stab {g : Equiv.Perm D.Word} (hg : g ∈ D.G) (F : Finset D.Word) :
    ∃ F' : Finset D.Word, ∀ s ∈ D.W, (∀ x ∈ F', s x = x) →
      g * s * g⁻¹ ∈ D.W ∧ (∀ x ∈ F, (g * s * g⁻¹) x = x) ∧
        ∀ x, D.cg (g * s * g⁻¹) x = D.cg s x := by
  classical
  obtain ⟨F0, h⟩ := D.lemma5 hg
  refine ⟨F0 ∪ F.image (g⁻¹ : Equiv.Perm D.Word), fun s hs hfix => ?_⟩
  obtain ⟨h1, h2⟩ := h s hs fun x hx => hfix x (Finset.mem_union_left _ hx)
  refine ⟨h1, fun x hx => ?_, h2⟩
  have := hfix _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  simp only [Equiv.Perm.mul_apply, this]
  simp

theorem conj_W0 {g : Equiv.Perm D.Word} (hg : g ∈ D.G) (F : Finset D.Word) :
    ∃ F' : Finset D.Word, ∀ s ∈ D.W0, (∀ x ∈ F', s x = x) →
      g * s * g⁻¹ ∈ D.W0 ∧ ∀ x ∈ F, (g * s * g⁻¹) x = x := by
  obtain ⟨F', h⟩ := D.lemma5_stab hg F
  refine ⟨F', fun s hs hfix => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h s hs.1 hfix
  exact ⟨(D.mem_W0 h1).2 (by rw [h3]; exact hs.2.2 _), h2⟩

theorem admG : Adm D.G D.W := fun g F => by
  obtain ⟨F', h⟩ := D.lemma5_stab g.2 F
  exact ⟨F', fun s hs => ⟨(h _ hs.1 hs.2).1, (h _ hs.1 hs.2).2.1⟩⟩

theorem admH : Adm D.H D.W0 := fun g F => by
  obtain ⟨F', h⟩ := D.conj_W0 (D.H_le_G g.2) F
  exact ⟨F', fun s hs => h _ hs.1 hs.2⟩

theorem admS : Adm D.S D.W0 := fun g F => by
  obtain ⟨F', h⟩ := D.conj_W0 (D.S_le_G g.2) F
  exact ⟨F', fun s hs => h _ hs.1 hs.2⟩

/-- The topology of `G`. -/
noncomputable instance topG : TopologicalSpace D.G := topo D.admG
/-- The topology of `H`, for which `W₀` is open. -/
noncomputable instance topH : TopologicalSpace D.H := topo D.admH
/-- The topology of `S`, for which `W₀` is open. -/
noncomputable instance topS : TopologicalSpace D.S := topo D.admS

instance : IsTopologicalGroup D.G := topo_group D.admG
instance : IsTopologicalGroup D.H := topo_group D.admH
instance : IsTopologicalGroup D.S := topo_group D.admS
instance : T1Space D.G := t1 D.admG
instance : T1Space D.H := t1 D.admH
instance : T1Space D.S := t1 D.admS
instance : TotallyDisconnectedSpace D.G := totallyDisconnected D.admG
instance : TotallyDisconnectedSpace D.H := totallyDisconnected D.admH
instance : TotallyDisconnectedSpace D.S := totallyDisconnected D.admS

/-! ### Compactness of `W` and `W₀` -/

theorem isLocallyConstant_lt (i : D.Letter) : IsLocallyConstant fun a : D.A => D.lt a i := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  cases i with
  | inr j => exact Eventually.of_forall fun _ => rfl
  | inl b =>
    have : ∀ᶠ a' in 𝓝 a, a⁻¹ * a' ∈ MulAction.stabilizer D.A b := by
      have h : Tendsto (fun a' => a⁻¹ * a') (𝓝 a) (𝓝 1) := by
        have := (continuous_const_mul a⁻¹).tendsto a
        rwa [inv_mul_cancel] at this
      exact h ((D.stab_open b).mem_nhds (one_mem _))
    refine this.mono fun a' ha => ?_
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at ha
    exact congrArg Sum.inl ha

theorem isLocallyConstant_walk (x : D.Word) : ∀ {K : Type} [TopologicalSpace K]
    (m : K → D.Word → D.A), (∀ v, Continuous fun k => m k v) →
    IsLocallyConstant fun k => D.walk (m k) x := by
  induction x with
  | nil => intro K _ m _; exact IsLocallyConstant.const []
  | cons i w ih =>
    intro K _ m hm
    exact ((D.isLocallyConstant_lt i).comp_continuous (hm [])).comp₂
      (ih (fun k v => m k (i :: v)) fun v => hm _) (· :: ·)

/-- The labels of the elements of `W`. -/
def labelsW : Set (D.Word → D.A) :=
  {m | (∀ x, m x ∈ D.P) ∧ ∀ x, D.κ (m x) = D.κ (m [])}

/-- The labels of the elements of `W₀`. -/
def labelsW0 : Set (D.Word → D.A) := {m | ∀ x, m x ∈ D.P0}

theorem isCompact_P0 : IsCompact (D.P0 : Set D.A) :=
  D.P_compact.inter_right (isClosed_singleton.preimage D.κ_cont)

theorem isCompact_labelsW : IsCompact D.labelsW := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : D.Word => (D.P : Set D.A)) :=
    isCompact_univ_pi fun _ => D.P_compact
  have h2 : IsClosed {m : D.Word → D.A | ∀ x, D.κ (m x) = D.κ (m [])} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_eq (D.κ_cont.comp (continuous_apply x)) (D.κ_cont.comp (continuous_apply []))
  have e : D.labelsW = (Set.pi Set.univ fun _ : D.Word => (D.P : Set D.A)) ∩
      {m | ∀ x, D.κ (m x) = D.κ (m [])} := by
    ext m; simp [labelsW]
  rw [e]; exact h1.inter_right h2

theorem isCompact_labelsW0 : IsCompact D.labelsW0 := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : D.Word => (D.P0 : Set D.A)) :=
    isCompact_univ_pi fun _ => D.isCompact_P0
  have e : D.labelsW0 = Set.pi Set.univ fun _ : D.Word => (D.P0 : Set D.A) := by
    ext m; simp [labelsW0]
  rw [e]; exact h1

theorem isW_of_labels {m : D.Word → D.A} (hm : m ∈ D.labelsW) : D.IsW (D.wp m) m :=
  D.isW_wp hm.1 fun x => by rw [c, c, hm.2 x]

theorem isCompact_stab_of {Γ V : Subgroup (Equiv.Perm D.Word)} (h : Adm Γ V)
    (K : Set (D.Word → D.A)) (hK : IsCompact K) (hΓ : ∀ m ∈ K, D.wp m ∈ Γ)
    (hV : ∀ m ∈ K, D.wp m ∈ V) (hsurj : ∀ s ∈ Γ, s ∈ V → ∃ m ∈ K, D.wp m = s) :
    @IsCompact Γ (topo h) (stab Γ V ∅ : Set Γ) := by
  let := topo h
  let f : K → Γ := fun m => ⟨D.wp m.1, hΓ _ m.2⟩
  have hf : Continuous f := by
    refine continuous_of_locallyConstant h f (fun m => hV _ m.2) fun x => ?_
    exact D.isLocallyConstant_walk x (fun k : K => k.1)
      fun v => (continuous_apply v).comp continuous_subtype_val
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have e : (stab Γ V ∅ : Set Γ) = Set.range f := by
    ext s
    constructor
    · intro hs
      obtain ⟨m, hm, e⟩ := hsurj _ s.2 hs.1
      exact ⟨⟨m, hm⟩, Subtype.ext e⟩
    · rintro ⟨m, rfl⟩
      exact ⟨hV _ m.2, by simp⟩
  rw [e]
  exact isCompact_range hf

theorem isCompact_WG : IsCompact (stab D.G D.W ∅ : Set D.G) := by
  refine D.isCompact_stab_of D.admG _ D.isCompact_labelsW
    (fun m hm => D.W_le_G ⟨_, D.isW_of_labels hm⟩) (fun m hm => ⟨_, D.isW_of_labels hm⟩)
    fun s _ hs => ?_
  have h := D.isW_of_mem hs
  refine ⟨D.lm s, ⟨h.mem, fun x => ?_⟩, (h.eq_wp D).symm⟩
  exact Multiplicative.toAdd.injective (h.const x)

theorem exists_labelsW0 {s : Equiv.Perm D.Word} (hs : s ∈ D.W0) :
    ∃ m ∈ D.labelsW0, D.wp m = s := by
  have h := D.isW_of_mem hs.1
  refine ⟨D.lm s, fun x => ⟨h.mem x, D.c_eq_zero.1 ?_⟩, (h.eq_wp D).symm⟩
  exact hs.2.2 x

theorem isCompact_W0H : IsCompact (stab D.H D.W0 ∅ : Set D.H) :=
  D.isCompact_stab_of D.admH _ D.isCompact_labelsW0 (fun _ hm => D.W0_le_H (D.wp_mem_W0 hm))
    (fun _ hm => D.wp_mem_W0 hm) fun _ _ hs => D.exists_labelsW0 hs

theorem isCompact_W0S : IsCompact (stab D.S D.W0 ∅ : Set D.S) :=
  D.isCompact_stab_of D.admS _ D.isCompact_labelsW0
    (fun _ hm => D.H_le_S (D.W0_le_H (D.wp_mem_W0 hm)))
    (fun _ hm => D.wp_mem_W0 hm) fun _ _ hs => D.exists_labelsW0 hs

instance : LocallyCompactSpace D.G := locallyCompact D.admG D.isCompact_WG
instance : LocallyCompactSpace D.H := locallyCompact D.admH D.isCompact_W0H
instance : LocallyCompactSpace D.S := locallyCompact D.admS D.isCompact_W0S

/-! ### `H` carries the subspace topology of `G`, and `S` a finer one -/

theorem continuous_inclusion_of {Γ Γ' V V' : Subgroup (Equiv.Perm D.Word)} (h : Adm Γ V)
    (h' : Adm Γ' V') (hΓ : Γ ≤ Γ') (hV : V ≤ V') :
    @Continuous Γ Γ' (topo h) (topo h') (Subgroup.inclusion hΓ) := by
  let := topo h
  let := topo h'
  have := topo_group h
  have := topo_group h'
  refine continuous_of_continuousAt_one (Subgroup.inclusion hΓ) ?_
  rw [ContinuousAt, map_one]
  refine (nhds_one h').tendsto_right_iff.2 fun F _ => ?_
  exact mem_of_superset ((nhds_one h).mem_of_mem (i := F) trivial)
    fun s hs => ⟨hV hs.1, hs.2⟩

/-- The inclusion of `S` into `G` is continuous. -/
theorem continuous_S_G : Continuous (Subgroup.inclusion D.S_le_G) :=
  D.continuous_inclusion_of D.admS D.admG D.S_le_G (D.W0_le_W)

/-- `H` has the subspace topology of `G`. -/
theorem isInducing_H_G : IsInducing (Subgroup.inclusion D.H_le_G) := by
  have c : Continuous (Subgroup.inclusion D.H_le_G) :=
    D.continuous_inclusion_of D.admH D.admG D.H_le_G D.W0_le_W
  refine ⟨IsTopologicalGroup.ext (topo_group D.admH)
    (isTopologicalGroup_induced (Subgroup.inclusion D.H_le_G)) ?_⟩
  rw [nhds_induced, map_one]
  refine le_antisymm (map_le_iff_le_comap.1 (by have := c.tendsto 1; rwa [map_one] at this)) ?_
  refine (nhds_one D.admH).ge_iff.2 fun F _ => ?_
  exact mem_comap.2 ⟨_, (nhds_one D.admG).mem_of_mem (i := F) trivial, fun s hs =>
    ⟨⟨hs.1, s.2⟩, hs.2⟩⟩

end Data

end StickySubgroups
