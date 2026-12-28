import Conjectures.BohrSuitableSets.Space

/-!
# Suitable sets in `C_p(K, F)` for the space `K` on `ω₁`

`lemma_1` is Lemma 1 of the paper, `mk_Cp` computes the cardinality of `C_p(K, F)`, and
`not_exists_isSuitable` shows that this group has no suitable set.
-/

universe v

open Set Filter Topology Cardinal
open EGHShelahGraphAvoidance (Omega1 mk_omega1 exists_upper countable_Iio countable_Iic)

namespace BohrSuitableSets

namespace LadderSpace

/-- The ordinal below which a point is placed. -/
def rank : Pt → Omega1 := Sum.elim id Subtype.val

section

variable {F : Type v} [Group F] [TopologicalSpace F] [DiscreteTopology F]

/-- The set `L_s` of the limit points at which the value differs from the value at `∞`. -/
def limSupp (s : LadderSpace → F) : Set Limits := {δ | s (lim δ) ≠ s infty}

/-- The points outside all `B δ`, `δ ∈ L_s`, at which the value differs from the one at `∞`. -/
def excSet (s : LadderSpace → F) : Set Pt :=
  {p | s (pt p) ≠ s infty ∧ ∀ δ ∈ limSupp s, pt p ∉ base (.inr δ)}

theorem eventually_eq (s : Cp LadderSpace F) (x : LadderSpace) : ∀ᶠ y in 𝓝 x, s.1 y = s.1 x := by
  have h : Tendsto s.1 (𝓝 x) (𝓝 (s.1 x)) := s.2.continuousAt
  rwa [nhds_discrete F, tendsto_pure] at h

theorem finite_ladder_ne (s : Cp LadderSpace F) (δ : Limits) :
    {ξ | ξ ∈ ladder δ ∧ s.1 (iso ξ) ≠ s.1 (lim δ)}.Finite := by
  have h1 := eventually_eq s (lim δ)
  have h2 := (tendsto_iso δ).eventually h1
  rw [eventually_inf_principal, eventually_cofinite] at h2
  exact h2.subset fun ξ hξ h => hξ.2 (h hξ.1)

/-- Statement (2) of the paper. -/
theorem finite_limSupp_excSet (s : Cp LadderSpace F) :
    (limSupp s.1).Finite ∧ (excSet s.1).Finite := by
  have h1 := eventually_eq s infty
  rw [nhds_eq] at h1
  obtain ⟨J, hJ, hs⟩ := (hasBasis_iInf_principal_finite _).mem_iff.1 h1
  have key (p : Pt) (hp : s.1 (pt p) ≠ s.1 infty) : ∃ q ∈ J, pt p ∈ base q := by
    by_contra! hc
    exact hp (hs (mem_iInter₂.2 fun q hq =>
      iff_of_false (hc q hq) (infty_notMem_base q)))
  have hL : (limSupp s.1).Finite := by
    refine (hJ.preimage Sum.inr_injective.injOn).subset fun δ hδ => ?_
    obtain ⟨q, hq, hp⟩ := key (.inr δ) hδ
    rcases q with η | δ'
    · exact (lim_notMem_base_inl hp).elim
    · rw [mem_preimage, lim_mem_base_inr.1 hp]; exact hq
  refine ⟨hL, ?_⟩
  have h2 := (hJ.preimage (Sum.inr_injective (α := Omega1) (β := Limits)).injOn).biUnion
    fun δ _ => (finite_ladder_ne s δ).image (Sum.inl : Omega1 → Pt)
  refine (hJ.union h2).subset fun p hp => ?_
  obtain ⟨q, hq, hpq⟩ := key p hp.1
  rcases q with η | δ
  · refine .inl ?_
    rw [pt_injective (mem_singleton_iff.1 hpq)]; exact hq
  · refine .inr (mem_iUnion₂.2 ⟨δ, hq, ?_⟩)
    have hδ : s.1 (lim δ) = s.1 infty := by_contra fun h => hp.2 δ h hpq
    rcases p with ξ | δ'
    · exact ⟨ξ, ⟨iso_mem_base_inr.1 hpq, fun h => hp.1 (h.trans hδ)⟩, rfl⟩
    · rw [lim_mem_base_inr.1 hpq] at hp
      exact (hp.1 hδ).elim

omit [Group F] in
/-- The converse of `finite_ladder_ne` and `finite_limSupp_excSet`. -/
theorem continuous_of_finite (s : LadderSpace → F) {D : Set Limits} (hD : D.Finite)
    (h1 : {p | s (pt p) ≠ s infty ∧ ∀ δ ∈ D, pt p ∉ base (.inr δ)}.Finite)
    (h2 : ∀ δ, {ξ | ξ ∈ ladder δ ∧ s (iso ξ) ≠ s (lim δ)}.Finite) : Continuous s := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [ContinuousAt, nhds_discrete F, tendsto_pure]
  rcases eq_infty_or x with rfl | ⟨ξ | δ, rfl⟩
  · have hc : IsClosed (pt '' {p | s (pt p) ≠ s infty ∧ ∀ δ ∈ D, pt p ∉ base (.inr δ)} ∪
        ⋃ δ ∈ D, base (.inr δ)) :=
      (h1.image pt).isClosed.union (hD.isClosed_biUnion fun δ _ => (isClopen_base _).isClosed)
    have hn : infty ∉ (pt '' {p | s (pt p) ≠ s infty ∧ ∀ δ ∈ D, pt p ∉ base (.inr δ)} ∪
        ⋃ δ ∈ D, base (.inr δ)) := by
      rintro (⟨p, -, hp⟩ | h)
      · exact pt_ne_infty p hp
      · obtain ⟨δ, -, h⟩ := mem_iUnion₂.1 h
        exact infty_notMem_base _ h
    filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy
    rcases eq_infty_or y with rfl | ⟨p, rfl⟩
    · rfl
    by_contra hne
    refine hy (.inl ⟨p, ⟨hne, fun δ hδ h => hy (.inr (mem_iUnion₂.2 ⟨δ, hδ, h⟩))⟩, rfl⟩)
  · filter_upwards [(isClopen_base (.inl ξ)).isOpen.mem_nhds rfl] with y hy
    rw [mem_singleton_iff.1 hy]; rfl
  · have hn : lim δ ∉ iso '' {ξ | ξ ∈ ladder δ ∧ s (iso ξ) ≠ s (lim δ)} := by
      rintro ⟨ξ, -, h⟩
      exact Sum.inl_ne_inr (pt_injective h)
    filter_upwards [(isClopen_base (.inr δ)).isOpen.mem_nhds (.inl rfl),
      ((h2 δ).image iso).isClosed.isOpen_compl.mem_nhds hn] with y hy hy'
    rcases hy with rfl | ⟨ξ, hξ, rfl⟩
    · rfl
    · by_contra hne
      exact hy' ⟨ξ, ⟨hξ, hne⟩, rfl⟩

/-! ## Functions which are constant above an ordinal -/

/-- The functions with value `s ∞` at all points above `β`. -/
def level (F : Type v) [Group F] [TopologicalSpace F] [DiscreteTopology F] (β : Omega1) :
    Set (Cp LadderSpace F) :=
  {s | ∀ p, β < rank p → s.1 (pt p) = s.1 infty}

theorem rank_le_of_mem_base {p : Pt} {δ : Limits} (h : pt p ∈ base (.inr δ)) : rank p ≤ δ.1 := by
  rcases p with ξ | δ'
  · exact (ladder_lt (iso_mem_base_inr.1 h)).le
  · exact (congrArg Subtype.val (lim_mem_base_inr.1 h)).le

/-- The ordinals of all points where `s` differs from `s ∞` are bounded by those of finitely many
such points. -/
theorem exists_finite_dominating (s : Cp LadderSpace F) : ∃ T : Set Pt, T.Finite ∧
    (∀ p ∈ T, s.1 (pt p) ≠ s.1 infty) ∧
      ∀ p, s.1 (pt p) ≠ s.1 infty → ∃ q ∈ T, rank p ≤ rank q := by
  obtain ⟨hL, hE⟩ := finite_limSupp_excSet s
  refine ⟨excSet s.1 ∪ Sum.inr '' limSupp s.1, hE.union (hL.image _), ?_, fun p hp => ?_⟩
  · rintro p (h | ⟨δ, h, rfl⟩)
    · exact h.1
    · exact h
  · by_cases h : ∀ δ ∈ limSupp s.1, pt p ∉ base (.inr δ)
    · exact ⟨p, .inl ⟨hp, h⟩, le_rfl⟩
    · push Not at h
      obtain ⟨δ, h1, h2⟩ := h
      exact ⟨.inr δ, .inr ⟨δ, h1, rfl⟩, rank_le_of_mem_base h2⟩

theorem exists_mem_level (s : Cp LadderSpace F) : ∃ β, s ∈ level F β := by
  obtain ⟨T, hT, -, h⟩ := exists_finite_dominating s
  obtain ⟨β, hβ⟩ := exists_upper (rank '' T) (hT.image _).countable
  refine ⟨β, fun p hp => by_contra fun hne => ?_⟩
  obtain ⟨q, hq, hpq⟩ := h p hne
  exact (hpq.trans_lt (hβ _ ⟨q, hq, rfl⟩)).not_gt hp

/-- If `s` is constant from the limit ordinal `γ` on, then it is constant above some `β < γ`. -/
theorem exists_mem_level_lt (s : Cp LadderSpace F) {γ : Omega1} (hγ : γ ∈ Limits)
    (hs : ∀ p, γ ≤ rank p → s.1 (pt p) = s.1 infty) : ∃ β < γ, s ∈ level F β := by
  obtain ⟨T, hT, hT', h⟩ := exists_finite_dominating s
  obtain ⟨β₀, hβ₀⟩ := exists_lt_of_mem_limits hγ
  obtain ⟨β, hβ, hmax⟩ := ((hT.image rank).insert β₀).exists_maximal (insert_nonempty _ _)
  refine ⟨β, ?_, fun p hp => by_contra fun hne => ?_⟩
  · rcases hβ with rfl | ⟨q, hq, rfl⟩
    · exact hβ₀
    · exact not_le.1 fun hle => hT' q hq (hs q hle)
  · obtain ⟨q, hq, hpq⟩ := h p hne
    have h1 : β < rank q := hp.trans_le hpq
    exact h1.not_ge (hmax (.inr ⟨q, hq, rfl⟩) h1.le)

theorem level_mono {β γ : Omega1} (h : β ≤ γ) : level F β ⊆ level F γ :=
  fun _ hs p hp => hs p (h.trans_lt hp)

/-! ## Counting -/

open Classical in
/-- The function given by finitely many data: the value `c` at `∞`, values on finitely many sets
`B δ`, and finitely many exceptional values. -/
noncomputable def decode (c : F) (P : Set (Limits × F)) (E : Set (Pt × F)) :
    LadderSpace → F
  | none => c
  | some p => if h : ∃ f, (p, f) ∈ E then h.choose else
      if h : ∃ q ∈ P, pt p ∈ base (.inr q.1) then h.choose.2 else c

omit [Group F] [TopologicalSpace F] [DiscreteTopology F] in
open Classical in
theorem decode_pt (c : F) (P : Set (Limits × F)) (E : Set (Pt × F)) (p : Pt) :
    decode c P E (pt p) = if h : ∃ f, (p, f) ∈ E then h.choose else
      if h : ∃ q ∈ P, pt p ∈ base (.inr q.1) then h.choose.2 else c := rfl

theorem exists_code (s : Cp LadderSpace F) {β : Omega1} (hs : s ∈ level F β) :
    ∃ P : Set (Limits × F), ∃ E : Set (Pt × F), P.Finite ∧ E.Finite ∧
      (∀ q ∈ P, q.1.1 ≤ β) ∧ (∀ q ∈ E, rank q.1 ≤ β) ∧ s.1 = decode (s.1 infty) P E := by
  obtain ⟨hL, hE⟩ := finite_limSupp_excSet s
  let X : Set Pt := excSet s.1 ∪ ⋃ δ ∈ limSupp s.1,
    Sum.inl '' {ξ | ξ ∈ ladder δ ∧ s.1 (iso ξ) ≠ s.1 (lim δ)}
  have hX : X.Finite := hE.union (hL.biUnion fun δ _ => (finite_ladder_ne s δ).image _)
  have hLβ (δ) (hδ : δ ∈ limSupp s.1) : δ.1 ≤ β := not_lt.1 fun h => hδ (hs (.inr δ) h)
  refine ⟨(fun δ => (δ, s.1 (lim δ))) '' limSupp s.1, (fun p => (p, s.1 (pt p))) '' X,
    hL.image _, hX.image _, ?_, ?_, funext fun x => ?_⟩
  · rintro _ ⟨δ, hδ, rfl⟩
    exact hLβ δ hδ
  · rintro _ ⟨p, hp | hp, rfl⟩
    · exact not_lt.1 fun h => hp.1 (hs p h)
    · obtain ⟨δ, hδ, ξ, hξ, rfl⟩ := mem_iUnion₂.1 hp
      exact (ladder_lt hξ.1).le.trans (hLβ δ hδ)
  · rcases eq_infty_or x with rfl | ⟨p, rfl⟩
    · rfl
    rw [decode_pt]
    split_ifs with h1 h2
    · obtain ⟨p', -, h⟩ := h1.choose_spec
      rw [Prod.mk.injEq] at h
      rw [← h.2, h.1]
    · obtain ⟨⟨δ, hδ, h3⟩, h4⟩ := h2.choose_spec
      rw [← h3] at h4 ⊢
      by_contra hne
      rcases p with ξ | δ'
      · exact h1 ⟨_, .inl ξ, .inr (mem_iUnion₂.2 ⟨δ, hδ, ξ, ⟨iso_mem_base_inr.1 h4, hne⟩, rfl⟩),
          rfl⟩
      · exact hne (congrArg (fun d => s.1 (lim d)) (lim_mem_base_inr.1 h4))
    · by_contra hne
      exact h1 ⟨_, p, .inl ⟨hne, fun δ hδ h => h2 ⟨_, ⟨δ, hδ, rfl⟩, h⟩⟩, rfl⟩

theorem countable_level [Finite F] (β : Omega1) : (level F β).Countable := by
  have h1 : {q : Limits × F | q.1.1 ≤ β}.Countable := by
    have h : {δ : Limits | δ.1 ≤ β}.Countable :=
      (countable_Iic β).preimage_of_injOn Subtype.val_injective.injOn
    refine (h.prod (to_countable (Set.univ : Set F))).mono ?_
    exact fun q hq => ⟨hq, mem_univ q.2⟩
  have h2 : {q : Pt × F | rank q.1 ≤ β}.Countable := by
    have h : {p : Pt | rank p ≤ β}.Countable := by
      refine (((countable_Iic β).image Sum.inl).union
        (((countable_Iic β).preimage_of_injOn Subtype.val_injective.injOn).image Sum.inr)).mono ?_
      rintro (ξ | δ) h
      · exact .inl ⟨ξ, h, rfl⟩
      · exact .inr ⟨δ, h, rfl⟩
    refine (h.prod (to_countable (Set.univ : Set F))).mono ?_
    exact fun q hq => ⟨hq, mem_univ q.2⟩
  have h3 := (to_countable (Set.univ : Set F)).prod
    ((countable_ofPred_finite_subset h1).prod (countable_ofPred_finite_subset h2))
  refine countable_of_injective_of_countable_image Subtype.val_injective.injOn
    ((h3.image fun d => decode d.1 d.2.1 d.2.2).mono ?_)
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨P, E, hP, hE, hP', hE', h⟩ := exists_code s hs
  exact ⟨(s.1 infty, P, E), ⟨trivial, ⟨hP, hP'⟩, hE, hE'⟩, h.symm⟩

/-- The function with value `f` on an open and closed set and `1` elsewhere. -/
theorem exists_indicator {U : Set LadderSpace} (hU : IsClopen U) (f : F) :
    ∃ s : Cp LadderSpace F, (∀ x ∈ U, s.1 x = f) ∧ ∀ x ∉ U, s.1 x = 1 :=
  ⟨cut hU 1 fun _ => f, fun _ hx => cut_of_mem hU 1 _ hx, fun _ hx => cut_of_notMem hU 1 _ hx⟩

/-- The group `C(K, F)` has cardinality `ℵ₁`. -/
theorem mk_Cp [Finite F] [Nontrivial F] : #(Cp LadderSpace F) = ℵ₁ := by
  refine le_antisymm ?_ ?_
  · have h : (⋃ β : Omega1, level F β) = Set.univ :=
      eq_univ_of_forall fun s => mem_iUnion.2 (exists_mem_level s)
    rw [← Cardinal.mk_univ, ← h]
    have h1 := mk_iUnion_le_lift (level F)
    have h2 : (⨆ β, lift.{0} #(level F β)) ≤ ℵ₀ :=
      ciSup_le' fun β => by
        rw [lift_uzero]; exact (countable_level β).le_aleph0
    rw [lift_uzero, mk_omega1, lift_aleph, Ordinal.lift_one] at h1
    exact h1.trans ((mul_le_mul_right h2 _).trans_eq (mul_aleph0_eq (aleph0_le_aleph 1)))
  · obtain ⟨f, hf⟩ := exists_ne (1 : F)
    choose u hu hu' using fun ξ : Omega1 => exists_indicator (isClopen_base (.inl ξ)) f
    have hinj : Function.Injective u := fun ξ η h => by
      by_contra hne
      refine hf ?_
      rw [← hu ξ (iso ξ) rfl, h]
      exact hu' η _ fun h' => hne (iso_mem_base_inl.1 h')
    have := lift_mk_le_lift_mk_of_injective hinj
    rw [mk_omega1] at this
    simpa using this

/-! ## Lemma 1 -/

theorem exists_finset_nhds {V : Set (Cp LadderSpace F)} {g : Cp LadderSpace F} (hV : V ∈ 𝓝 g) :
    ∃ Z : Set LadderSpace, Z.Finite ∧ ∀ u : Cp LadderSpace F, (∀ x ∈ Z, u.1 x = g.1 x) → u ∈ V := by
  rw [nhds_subtype_eq_comap, mem_comap] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  rw [nhds_pi, Filter.mem_pi] at hW
  obtain ⟨Z, hZ, t, ht, hsub⟩ := hW
  refine ⟨Z, hZ, fun u hu => hWV (hsub fun x hx => ?_)⟩
  rw [hu x hx]
  exact mem_of_mem_nhds (ht x)

open Classical in
/-- The function which agrees with `s` below `γ` and has the value `s ∞` at the other points. -/
theorem exists_truncation (s : Cp LadderSpace F) {γ : Omega1}
    (hγ : ∀ δ ∈ limSupp s.1, δ.1 ≠ γ) : ∃ g : Cp LadderSpace F, g.1 infty = s.1 infty ∧
      (∀ p, rank p < γ → g.1 (pt p) = s.1 (pt p)) ∧
      ∀ p, γ ≤ rank p → g.1 (pt p) = s.1 infty := by
  let g : LadderSpace → F := fun x => match x with
    | none => s.1 infty
    | some p => if rank p < γ then s.1 (pt p) else s.1 infty
  have h0 : g infty = s.1 infty := rfl
  have h1 p (hp : rank p < γ) : g (pt p) = s.1 (pt p) := ite_eq_left hp
  have h2 p (hp : γ ≤ rank p) : g (pt p) = s.1 infty := ite_eq_right hp.not_gt
  obtain ⟨hL, hE⟩ := finite_limSupp_excSet s
  refine ⟨⟨g, continuous_of_finite g hL (hE.subset fun p hp => ?_) fun δ => ?_⟩, h0, h1, h2⟩
  · rw [mem_ofPred_eq, h0] at hp
    have : rank p < γ := not_le.1 fun h => hp.1 (h2 p h)
    rw [h1 p this] at hp
    exact hp
  · rcases lt_trichotomy δ.1 γ with h | h | h
    · refine (finite_ladder_ne s δ).subset fun ξ hξ => ⟨hξ.1, ?_⟩
      have := hξ.2
      rwa [iso, lim, h1 (.inl ξ) ((ladder_lt hξ.1).trans h), h1 (.inr δ) h] at this
    · have hδ : s.1 (lim δ) = s.1 infty := by_contra fun h' => hγ δ h' h
      refine (finite_ladder_ne s δ).subset fun ξ hξ => ⟨hξ.1, ?_⟩
      have := hξ.2
      rwa [iso, lim, h1 (.inl ξ) ((ladder_lt hξ.1).trans_eq h), h2 (.inr δ) h.ge, ← hδ] at this
    · refine (ladder_inter_finite h).subset fun ξ hξ => ⟨hξ.1, mem_Iic.2 (not_lt.1 fun h' => hξ.2 ?_)⟩
      exact (h2 (.inl ξ) (le_of_lt h')).trans (h2 (.inr δ) h.le).symm

/-- **Lemma 1.** Let `T` be an uncountable set in `C_p(K, F)`. There is an element `g` of the
group such that every neighborhood of `g` contains uncountably many elements of `T`. -/
theorem lemma_1 [Finite F] {T : Set (Cp LadderSpace F)} (hT : ¬ T.Countable) :
    ∃ g : Cp LadderSpace F, ∀ V ∈ 𝓝 g, ¬ (V ∩ T).Countable := by
  by_contra! hcon
  have hex (g : Cp LadderSpace F) : ∃ Z : Set LadderSpace, Z.Finite ∧
      {t | t ∈ T ∧ ∀ x ∈ Z, t.1 x = g.1 x}.Countable := by
    obtain ⟨V, hV, hc⟩ := hcon g
    obtain ⟨Z, hZ, h⟩ := exists_finset_nhds hV
    exact ⟨Z, hZ, hc.mono fun t ht => mem_inter (h t ht.2) ht.1⟩
  choose Z hZ hZT using hex
  choose b hb using exists_mem_level (F := F)
  have hh (β : Omega1) : ∃ ζ, ∀ g ∈ level F β, (∀ p, pt p ∈ Z g → rank p < ζ) ∧
      ∀ t ∈ T, (∀ x ∈ Z g, t.1 x = g.1 x) → b t < ζ := by
    obtain ⟨ζ, hζ⟩ := exists_upper (⋃ g ∈ level F β, rank '' (pt ⁻¹' Z g) ∪
      b '' {t | t ∈ T ∧ ∀ x ∈ Z g, t.1 x = g.1 x}) ((countable_level β).biUnion fun g _ =>
        (((hZ g).preimage pt_injective.injOn).image _).countable.union ((hZT g).image _))
    exact ⟨ζ, fun g hg => ⟨fun p hp => hζ _ (mem_iUnion₂.2 ⟨g, hg, .inl ⟨p, hp, rfl⟩⟩),
      fun t ht h => hζ _ (mem_iUnion₂.2 ⟨g, hg, .inr ⟨t, ⟨ht, h⟩, rfl⟩⟩)⟩⟩
  choose h hhZ hhT using hh
  obtain ⟨Γ, hΓ, hΓh, σ, hσ⟩ := exists_closure_points h
  obtain ⟨s, hsT, hsσ⟩ : ∃ s ∈ T, s ∉ level F σ := by
    by_contra! hc
    exact hT ((countable_level σ).mono hc)
  obtain ⟨γ, hγΓ, hγ⟩ := hΓ.exists_notMem_finite ((finite_limSupp_excSet s).1.image Subtype.val)
  obtain ⟨hγL, hγh⟩ := hΓh γ hγΓ
  obtain ⟨g, h0, h1, h2⟩ := exists_truncation s fun δ hδ h => hγ ⟨δ, hδ, h⟩
  obtain ⟨β, hβγ, hgβ⟩ := exists_mem_level_lt g hγL fun p hp => (h2 p hp).trans h0.symm
  have hsg : ∀ x ∈ Z g, s.1 x = g.1 x := by
    intro x hx
    rcases eq_infty_or x with rfl | ⟨p, rfl⟩
    · exact h0.symm
    · exact (h1 p ((hhZ β g hgβ p hx).trans (hγh β hβγ))).symm
  have h3 : b s < σ := (hhT β g hgβ s hsT hsg).trans ((hγh β hβγ).trans (hσ γ hγΓ))
  exact hsσ (level_mono h3.le (hb s))

/-! ## Theorem 1 -/

/-- Statement (3) of the paper: at each point only countably many elements of a suitable set have
a value different from `1`. -/
theorem IsSuitable.countable_ne [Finite F] {S : Set (Cp LadderSpace F)} (hS : IsSuitable S)
    (x : LadderSpace) : {s | s ∈ S ∧ s.1 x ≠ 1}.Countable := by
  by_contra hc
  obtain ⟨g, hg⟩ := lemma_1 hc
  have hx : Continuous fun u : Cp LadderSpace F => u.1 x :=
    (continuous_apply x).comp continuous_subtype_val
  have hgx : g.1 x ≠ 1 := fun h => by
    refine hg _ (((isOpen_discrete {(1 : F)}).preimage hx).mem_nhds h) ?_
    convert countable_empty (α := Cp LadderSpace F)
    exact eq_empty_of_forall_notMem fun u hu => hu.2.2 hu.1
  have hgS : g ∈ S := by
    have : g ∈ S ∪ {1} := by
      by_contra h
      refine hg _ (hS.2.1.isOpen_compl.mem_nhds h) ?_
      convert countable_empty (α := Cp LadderSpace F)
      exact eq_empty_of_forall_notMem fun u hu => hu.1 (.inl hu.2.1)
    refine this.resolve_right fun h => hgx ?_
    rw [mem_singleton_iff.1 h]; rfl
  obtain ⟨U, hU, hUS⟩ := (discreteTopology_subtype_iff'.1 hS.1) g hgS
  have hgU : g ∈ U := (hUS.symm.subset rfl).1
  exact hg U (hU.mem_nhds hgU) ((countable_singleton g).mono fun u hu =>
    hUS.subset ⟨hu.1, hu.2.1⟩)

/-- The group `C_p(K, F)` has no suitable set. -/
theorem not_exists_isSuitable [Finite F] [Nontrivial F] :
    ¬ ∃ S : Set (Cp LadderSpace F), IsSuitable S := by
  rintro ⟨S, hS⟩
  have hbd (x : LadderSpace) : ∃ ζ, ∀ s ∈ S, s.1 x ≠ 1 → ∀ δ ∈ limSupp s.1, δ.1 < ζ := by
    obtain ⟨ζ, hζ⟩ := exists_upper (⋃ s ∈ {s | s ∈ S ∧ s.1 x ≠ 1}, Subtype.val '' limSupp s.1)
      ((IsSuitable.countable_ne hS x).biUnion fun s _ =>
        ((finite_limSupp_excSet s).1.image _).countable)
    exact ⟨ζ, fun s hs hx δ hδ => hζ _ (mem_iUnion₂.2 ⟨s, ⟨hs, hx⟩, δ, hδ, rfl⟩)⟩
  obtain ⟨α, hα⟩ := hbd infty
  choose h hh using fun ξ => hbd (iso ξ)
  obtain ⟨δ₀, hδL, hαδ, hδh⟩ := exists_closure_point h α
  let δ : Limits := ⟨δ₀, hδL⟩
  have hc (x : LadderSpace) : Continuous fun u : Cp LadderSpace F => u.1 x :=
    (continuous_apply x).comp continuous_subtype_val
  obtain ⟨s, hsS, hs⟩ : ∃ s ∈ S, s.1 (lim δ) ≠ s.1 infty := by
    by_contra! hcon
    let E : Subgroup (Cp LadderSpace F) :=
      { carrier := {u | u.1 (lim δ) = u.1 infty}
        one_mem' := rfl
        mul_mem' := fun ha hb => congrArg₂ (· * ·) ha hb
        inv_mem' := fun ha => congrArg (·⁻¹) ha }
    have hE : IsClosed (E : Set (Cp LadderSpace F)) := isClosed_eq (hc _) (hc _)
    have h1 : closure (Subgroup.closure S : Set (Cp LadderSpace F)) ⊆ E :=
      closure_minimal ((Subgroup.closure_le E).2 hcon) hE
    obtain ⟨f, hf⟩ := exists_ne (1 : F)
    obtain ⟨u, hu, hu'⟩ := exists_indicator (isClopen_base (.inr δ)) f
    have h2 : u.1 (lim δ) = u.1 infty := h1 (hS.2.2 u)
    rw [hu _ (.inl rfl), hu' _ (infty_notMem_base _)] at h2
    exact hf h2
  have h1 : s.1 infty = 1 := by_contra fun hne => (hα s hsS hne δ hs).not_gt hαδ
  obtain ⟨ξ, hξ, hξ'⟩ := (ladder_infinite δ).exists_notMem_finite (finite_ladder_ne s δ)
  have h2 : s.1 (iso ξ) = s.1 (lim δ) := by_contra fun h' => hξ' ⟨hξ, h'⟩
  have h3 : s.1 (iso ξ) ≠ 1 := by rw [h2, ← h1]; exact hs
  exact (hh ξ s hsS h3 δ hs).not_gt (hδh ξ (ladder_lt hξ))

end

end LadderSpace

end BohrSuitableSets
