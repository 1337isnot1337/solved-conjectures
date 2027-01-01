import Conjectures.InnerAutomorphismsNotClosed.GroupG
import Mathlib.GroupTheory.Finiteness
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# The topology of `G`

The group `G` has a group topology for which the two copies of `Y₀` are embedded as open subgroups.
With this topology `G` is a totally disconnected locally compact Hausdorff group that is compactly
generated and second countable.
-/

namespace InnerAutomorphismsNotClosed

open Filter Topology Pointwise
open FreeProPPerfectAutomorphisms FreeProPCommensuratorRank

section General

/-- A homeomorphic action on `U` that is the conjugation by `x`. -/
theorem conjCont_of {U G : Type} [Group U] [TopologicalSpace U] [Group G] {j : U →* G} {x : G}
    (c : U → U) (hc : Tendsto c (𝓝 1) (𝓝 1)) (h : ∀ u, x * j u * x⁻¹ = j (c u)) : ConjCont j x := by
  refine tendsto_map'_iff.2 ?_
  exact (tendsto_map.comp hc).congr fun u => (h u).symm

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A compactly generated group is `σ`-compact. -/
theorem sigmaCompact_of_closure {K : Set G} (hK : IsCompact K) (h : Subgroup.closure K = ⊤) :
    SigmaCompactSpace G := by
  let L : Set G := K ∪ K⁻¹
  have hL : IsCompact L := hK.union hK.inv
  let f : ℕ → Set G := fun n => Nat.rec {1} (fun _ S => L * S) n
  have hf : ∀ n, IsCompact (f n) := fun n => by
    induction n with
    | zero => exact isCompact_singleton
    | succ n ih => exact hL.mul ih
  refine ⟨⟨f, hf, Set.eq_univ_of_forall fun x => ?_⟩⟩
  have hx : x ∈ Subgroup.closure K := h ▸ Subgroup.mem_top x
  rw [Set.mem_iUnion]
  induction hx using Subgroup.closure_induction_left with
  | one => exact ⟨0, rfl⟩
  | mul_left a ha b _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, a, Or.inl ha, b, hn, rfl⟩
  | inv_mul_cancel a ha b _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, a⁻¹, Or.inr (Set.inv_mem_inv.2 ha), b, hn, rfl⟩

/-- A `σ`-compact group with a second countable open subgroup is second countable. -/
theorem secondCountable_of_isOpenEmbedding [SigmaCompactSpace G] {U : Type} [Group U]
    [TopologicalSpace U] [SecondCountableTopology U] {j : U →* G} (hj : IsOpenEmbedding j) :
    SecondCountableTopology G := by
  have h1 : ∀ x : G, IsOpenEmbedding fun u : U => x * j u := fun x =>
    (Homeomorph.mulLeft x).isOpenEmbedding.comp hj
  obtain ⟨s, hs, h2⟩ := countable_cover_nhds_of_sigmaCompact
    (f := fun x : G => Set.range fun u => x * j u)
    fun x => (h1 x).isOpen_range.mem_nhds ⟨1, by simp⟩
  have := hs.to_subtype
  have : ∀ x : s, SecondCountableTopology (Set.range fun u => (x : G) * j u) := fun x =>
    (h1 x).isEmbedding.toHomeomorph.symm.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover
    (fun x : s => (h1 x).isOpen_range) (by rw [Set.iUnion_subtype]; exact h2)

end General

variable {p : ℕ} [hp : Fact p.Prime]

theorem proP_Y0 : ProP p (Y0 p) :=
  (proP_liftP (isClosed_Y0 p) ((Y0_le p).trans (clJ_mono (NJ_le p)))).1

instance : Profin (Y0 p) := proP_Y0.toProfin

/-- The elements of `N⟨h⟩` that are close to 1 are in `N`, for `N = Y` and `N = Y₀`. -/
theorem eventually_mem {N : Subgroup (EE p)} [N.Normal] (hN : N ≤ YY p) :
    ∀ᶠ e in 𝓝 (1 : EE p), e ∈ N ⊔ Subgroup.zpowers (je p (hJ p)) → e ∈ N := by
  let A : JIdx p := JIdx.cong 1 le_rfl
  have h1 : {e : EE p | prE A e = 1} ∈ 𝓝 1 :=
    ((isOpen_discrete ({1} : Set (JQuot p A))).preimage (prE A).continuous_toFun).mem_nhds
      (map_one (prE A))
  filter_upwards [h1] with e he h
  obtain ⟨i, hi⟩ := mem_sup_zpowers.1 h
  obtain ⟨n, hn, h2⟩ := exists_mem_of_mem_clJ (hN hi) A
  rw [(prE_je_eq_one A n).2 (NJ_le p hn), map_mul, he, one_mul, ← map_zpow, ← map_inv,
    eq_comm, prE_je_eq_one] at h2
  have h3 : al p (hJ p ^ i) ∈ cong p 1 := by
    have := inv_mem h2
    rwa [inv_inv] at this
  rw [map_zpow, al_hJ, ← map_zpow] at h3
  have h4 : je p (hJ p) ^ i = 1 := by
    rw [← map_zpow, hJ, ← map_zpow, eq_one_of_jH_mem h3, map_one, map_one]
  rwa [h4, inv_one, mul_one] at hi

namespace Choice

variable (d : Choice p)

/-- The elements of `A` that are close to 1 are in `C`. -/
theorem eventually_mem_C : ∀ᶠ e in 𝓝 (1 : EE p), e ∈ AA p → e ∈ d.C := by
  obtain ⟨W, hW, h⟩ := d.C_open
  have h1 : (1 : EE p) ∈ W := by
    have : (1 : EE p) ∈ (d.C : Set (EE p)) := one_mem d.C
    rw [h] at this; exact this.2
  filter_upwards [hW.mem_nhds h1] with e he hA
  have : e ∈ (d.C : Set (EE p)) := by rw [h]; exact ⟨hA, he⟩
  exact this

theorem C_le : d.C ≤ AA p := fun e he => by
  obtain ⟨W, -, h⟩ := d.C_open
  have : e ∈ (d.C : Set (EE p)) := he
  rw [h] at this; exact this.1

/-- The continuity of `σ` at 1. -/
theorem eventually_σ {V : Set (EE p)} (hV : V ∈ 𝓝 (1 : EE p)) :
    ∀ᶠ e in 𝓝 (1 : EE p), ∀ h : e ∈ d.C, (d.σ ⟨e, h⟩ : EE p) ∈ V := by
  have h1 : Tendsto (fun c : d.C => (d.σ c : EE p)) (𝓝 1) (𝓝 1) := by
    have h2 := (continuous_subtype_val.comp d.σ.continuous_toFun).tendsto (1 : d.C)
    rwa [show (Subtype.val ∘ d.σ.toFun) 1 = (1 : EE p) from congrArg Subtype.val (map_one d.σ)] at h2
  have h3 := h1 hV
  rw [mem_map, nhds_subtype_eq_comap, mem_comap] at h3
  obtain ⟨T, hT, h4⟩ := h3
  exact mem_of_superset hT fun e he h => h4 (show ((⟨e, h⟩ : d.C) : EE p) ∈ T from he)

/-- The embedding of `Y₀` in the `i`-th copy of `M`. -/
noncomputable def j0 (i : Bool) : Y0 p →* d.GG := (d.ee i).comp y0M

theorem j0_injective (i : Bool) : Function.Injective (d.j0 i) :=
  (d.ee_injective i).comp (Subgroup.inclusion_injective _)

/-- The two embeddings of `Y₀` in `G` define the same neighbourhoods of 1. -/
theorem map_j0_le (i : Bool) : map (d.j0 i) (𝓝 1) ≤ map (d.j0 (!i)) (𝓝 1) := by
  intro S hS
  rw [mem_map, nhds_subtype_eq_comap, mem_comap] at hS
  obtain ⟨V, hV, hVS⟩ := hS
  rw [mem_map, nhds_subtype_eq_comap, mem_comap]
  refine ⟨_, d.eventually_mem_C.and (d.eventually_σ (inter_mem hV (eventually_mem (Y0_le p)))), ?_⟩
  rintro y ⟨h1, h2⟩
  have hC := h1 (A0_le (Subgroup.mem_sup_left y.2))
  obtain ⟨h3, h4⟩ := h2 hC
  have h5 : (d.σ ⟨y, hC⟩ : EE p) ∈ A0 p := by
    have := mul_mem (d.σ_mem ⟨y, hC⟩) (Subgroup.mem_sup_left y.2)
    rwa [inv_mul_cancel_right] at this
  have h6 := h4 h5
  have h7 := d.ee_cM i ⟨⟨y, hC⟩, Subgroup.mem_subgroupOf.2 (Y0_le_M1 y.2)⟩
  have h8 : d.j0 i y = d.j0 (!i) ⟨_, h6⟩ := h7
  rw [Set.mem_preimage, h8]
  exact hVS h3

theorem map_j0 (i : Bool) : map (d.j0 i) (𝓝 1) = map (d.j0 true) (𝓝 1) := by
  cases i
  · exact le_antisymm (d.map_j0_le false) (d.map_j0_le true)
  · rfl

theorem conjCont_ee (i : Bool) (e : M1 p) : ConjCont (d.j0 i) (d.ee i e) := by
  refine conjCont_of (fun u => ⟨e * u * (e : EE p)⁻¹, (inferInstance : (Y0 p).Normal).conj_mem _ u.2 _⟩)
    ?_ fun u => ?_
  · have h : Continuous fun u : Y0 p => (⟨e * u * (e : EE p)⁻¹,
        (inferInstance : (Y0 p).Normal).conj_mem _ u.2 _⟩ : Y0 p) :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    have h1 := h.tendsto 1
    rwa [show (⟨e * (1 : Y0 p) * (e : EE p)⁻¹, _⟩ : Y0 p) = 1 from Subtype.ext (by simp)] at h1
  · rw [← map_inv]
    change d.ee i e * d.ee i _ * d.ee i e⁻¹ = d.ee i _
    rw [← map_mul, ← map_mul]; rfl

/-- The elements of `Y₀` are in `Y^♯`. -/
theorem mem_Ysh_of_mem_Y0 {y : EE p} (h : y ∈ Y0 p) : (⟨y, Y0_le p h⟩ : YY p) ∈ Ysh p :=
  mem_M1_iff.1 (Y0_le_M1 h)

theorem Q_mem_Y0 (q : d.Q) {y : YY p} (h : (y : EE p) ∈ Y0 p) : (q.1 y : EE p) ∈ Y0 p := by
  rw [← theta_eq_one, theta_Q, theta_eq_one]; exact h

theorem conjCont_qq (i : Bool) (q : d.Q) : ConjCont (d.j0 i) (d.qq i q) := by
  refine conjCont_of (fun u => ⟨_, d.Q_mem_Y0 q (y := ⟨u, Y0_le p u.2⟩) u.2⟩) ?_ fun u => ?_
  · have h : Continuous fun u : Y0 p => (⟨_, d.Q_mem_Y0 q (y := ⟨u, Y0_le p u.2⟩) u.2⟩ : Y0 p) :=
      (continuous_subtype_val.comp
        (q.1.continuous_toFun.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
    have h1 := h.tendsto 1
    rwa [show (⟨_, d.Q_mem_Y0 q (y := ⟨(1 : Y0 p), Y0_le p (1 : Y0 p).2⟩) (1 : Y0 p).2⟩ : Y0 p) = 1 from
      Subtype.ext (congrArg (fun y : YY p => (y : EE p)) (map_one q.1))] at h1
  · exact d.qq_conj i q ⟨_, mem_Ysh_of_mem_Y0 u.2⟩

/-- The standard fact of Section 6 applies to `Y₀^{(1)} ≤ G`. -/
theorem openData : OpenData (d.j0 true) where
  inj := d.j0_injective true
  conj x := by
    let H : Subgroup d.GG :=
      { carrier := {x | ConjCont (d.j0 true) x ∧ ConjCont (d.j0 true) x⁻¹}
        one_mem' := ⟨conjCont_one _, by rw [inv_one]; exact conjCont_one _⟩
        mul_mem' := fun h1 h2 => ⟨h1.1.mul h2.1, by rw [mul_inv_rev]; exact h2.2.mul h1.2⟩
        inv_mem' := fun h => ⟨h.2, by rw [inv_inv]; exact h.1⟩ }
    have he : ∀ i e, ConjCont (d.j0 true) (d.ee i e) := fun i e => by
      have h := d.conjCont_ee i e
      rwa [ConjCont, d.map_j0 i] at h
    have hq : ∀ i q, ConjCont (d.j0 true) (d.qq i q) := fun i q => by
      have h := d.conjCont_qq i q
      rwa [ConjCont, d.map_j0 i] at h
    exact (d.GG_mem (H := H) (fun i e => ⟨he i e, by rw [← map_inv]; exact he i _⟩)
      (fun i q => ⟨hq i q, by rw [← map_inv]; exact hq i _⟩) x).1

/-- The topology of `G`. -/
noncomputable instance : TopologicalSpace d.GG := (openBasis d.openData).topology
instance : IsTopologicalGroup d.GG := (openBasis d.openData).isTopologicalGroup

theorem isOpenEmbedding_j0 (i : Bool) : IsOpenEmbedding (d.j0 i) :=
  isOpenEmbedding_of_nhds (d.j0_injective i) ((openBasis_nhds d.openData).trans (d.map_j0 i).symm)

instance : T2Space d.GG := t2_of_isOpenEmbedding (d.isOpenEmbedding_j0 true)
instance : LocallyCompactSpace d.GG := locallyCompact_of_isOpenEmbedding (d.isOpenEmbedding_j0 true)

/-! ### Generators -/

/-- The homomorphism from `J` to the `i`-th copy of `M`. -/
noncomputable def aJ (i : Bool) : JJ p →* d.GG :=
  (d.ee i).comp ((je p).codRestrict (M1 p) fun g => je_mem_M1 g)

theorem ee_eq (i : Bool) (e : M1 p) : ∃ g y, d.ee i e = d.aJ i g * d.j0 i y := by
  obtain ⟨_, ⟨g, rfl⟩, z, hz, h2⟩ := Subgroup.mem_sup_of_normal_right.1 e.2
  refine ⟨g, ⟨z, hz⟩, ?_⟩
  refine Eq.trans ?_ (map_mul (d.ee i) _ _)
  exact congrArg (d.ee i) (Subtype.ext h2.symm)

theorem fg_Q : d.Q.FG := by
  have h : ∀ f : TT →* (YY p ≃ₜ* YY p), f.range.FG := fun f => by
    rw [← Group.fg_iff_subgroup_fg]
    infer_instance
  exact (((h _).sup (h _)).sup (h _)).sup (h _)

/-- `G` is compactly generated. -/
theorem exists_compact : ∃ K : Set d.GG, IsCompact K ∧ Subgroup.closure K = ⊤ := by
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.1 (inferInstance : Group.FG (JJ p))
  obtain ⟨T, hT, hTf⟩ := Group.fg_iff.1 (Group.fg_iff_subgroup_fg _ |>.2 d.fg_Q)
  let K : Set d.GG := ⋃ i : Bool, (Set.range (d.j0 i) ∪ d.aJ i '' S) ∪ d.qq i '' T
  refine ⟨K, isCompact_iUnion fun i => ((isCompact_range (d.isOpenEmbedding_j0 i).continuous).union
    (hSf.image _).isCompact).union (hTf.image _).isCompact, (Subgroup.eq_top_iff' _).2 fun x => ?_⟩
  have h1 : ∀ i, (Set.range (d.j0 i) ∪ d.aJ i '' S) ∪ d.qq i '' T ⊆ Subgroup.closure K := fun i =>
    (Set.subset_iUnion (fun i => (Set.range (d.j0 i) ∪ d.aJ i '' S) ∪ d.qq i '' T) i).trans
      Subgroup.subset_closure
  refine d.GG_mem (fun i e => ?_) (fun i q => ?_) x
  · obtain ⟨g, y, h3⟩ := d.ee_eq i e
    rw [h3]
    refine mul_mem ?_ (h1 i (Or.inl (Or.inl ⟨_, rfl⟩)))
    have h4 : (⊤ : Subgroup (JJ p)) ≤ (Subgroup.closure K).comap (d.aJ i) := by
      rw [← hS, Subgroup.closure_le]
      exact fun s hs => h1 i (Or.inl (Or.inr ⟨s, hs, rfl⟩))
    exact h4 (Subgroup.mem_top g)
  · have h4 : (⊤ : Subgroup d.Q) ≤ (Subgroup.closure K).comap (d.qq i) := by
      rw [← hT, Subgroup.closure_le]
      exact fun s hs => h1 i (Or.inr ⟨s, hs, rfl⟩)
    exact h4 (Subgroup.mem_top q)

instance : SigmaCompactSpace d.GG := by
  obtain ⟨K, hK, h⟩ := d.exists_compact
  exact sigmaCompact_of_closure hK h

instance : SecondCountableTopology d.GG := secondCountable_of_isOpenEmbedding (d.isOpenEmbedding_j0 true)

end Choice

end InnerAutomorphismsNotClosed
