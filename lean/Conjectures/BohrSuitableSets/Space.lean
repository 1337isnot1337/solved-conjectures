import Conjectures.BohrSuitableSets.Bohr
import Conjectures.BohrSuitableSets.Countable
import Conjectures.EGHShelahGraphAvoidance
import Mathlib.Topology.Connected.Separation

/-!
# The compact space on `ω₁`

The space `LadderSpace` has an isolated point `iso ξ` for every `ξ < ω₁`, a point `lim δ` for
every nonzero limit ordinal `δ < ω₁` and a point `∞`. The isolated points of a set `A δ ⊆ δ` which
is cofinal in `δ` and of order type `ω` converge to `lim δ`, and `∞` is the point at infinity of
this locally compact space. In the paper `lim δ` is the ordinal `δ` itself and the isolated points
are the other ordinals.

This file proves that the space is compact and totally separated, so Hausdorff and
zero-dimensional, and that it has cardinality `ℵ₁` (`mk_eq`). Lemma 1 of the paper and
`not_exists_isSuitable` are proved in `BohrSuitableSets.Functions`. There the countable elementary
submodels and Fodor's lemma are replaced by ordinals which are closed under a function `ω₁ → ω₁`
(`exists_closure_point`, `exists_closure_points`).
-/

universe v

open Set Filter Topology Cardinal
open EGHShelahGraphAvoidance (Omega1 mk_omega1 exists_upper countable_Iio countable_Iic)

namespace BohrSuitableSets

/-! ## Limit ordinals below `ω₁` -/

/-- The nonzero limit ordinals below `ω₁`. -/
def Limits : Set Omega1 := {α | Order.IsSuccLimit α}

theorem exists_lt_of_mem_limits {α : Omega1} (h : α ∈ Limits) : ∃ β, β < α := by
  obtain ⟨β, -, h⟩ := by simpa [IsMin] using h.1
  exact ⟨β, h⟩

theorem exists_between_of_mem_limits {α β : Omega1} (h : α ∈ Limits) (hβ : β < α) :
    ∃ γ, β < γ ∧ γ < α := by
  by_contra! hc
  exact h.2 β ⟨hβ, fun γ h1 h2 => (hc γ h1).not_gt h2⟩

/-- Above every `x` there is a limit point that is closed under the function `h`. -/
theorem exists_closure_point (h : Omega1 → Omega1) (x : Omega1) :
    ∃ α ∈ Limits, x < α ∧ ∀ β < α, h β < α := by
  have hstep (y : Omega1) : ∃ z, y < z ∧ ∀ β ≤ y, h β < z := by
    obtain ⟨z, hz⟩ := exists_upper (insert y (h '' Iic y))
      (((countable_Iic y).image h).insert y)
    exact ⟨z, hz y (mem_insert _ _), fun β hβ => hz _ (mem_insert_of_mem _ ⟨β, hβ, rfl⟩)⟩
  choose H hH hH' using hstep
  let s : ℕ → Omega1 := fun n => H^[n] x
  have hs n : s (n + 1) = H (s n) := Function.iterate_succ_apply' H n x
  have hne : {b | ∀ n, s n < b}.Nonempty := by
    obtain ⟨b, hb⟩ := exists_upper (range s) (countable_range s)
    exact ⟨b, fun n => hb _ ⟨n, rfl⟩⟩
  obtain ⟨α, hα, hmin⟩ := (wellFounded_lt (α := Omega1)).has_min _ hne
  have hex {β : Omega1} (hβ : β < α) : ∃ n, β ≤ s n := by
    by_contra! hc
    exact hmin β hc hβ
  refine ⟨α, ⟨fun hm => (hα 0).not_ge (hm (hα 0).le), fun β hβ => ?_⟩, hα 0, fun β hβ => ?_⟩
  · obtain ⟨n, hn⟩ := hex hβ.1
    exact hβ.2 (hn.trans_lt ((hH _).trans_eq (hs n).symm)) (hα (n + 1))
  · obtain ⟨n, hn⟩ := hex hβ
    exact (hH' _ β hn).trans ((hs n).symm.trans_lt (hα (n + 1)))

/-- There is an infinite, bounded set of limit points that are closed under `h`. -/
theorem exists_closure_points (h : Omega1 → Omega1) :
    ∃ Γ : Set Omega1, Γ.Infinite ∧ (∀ γ ∈ Γ, γ ∈ Limits ∧ ∀ β < γ, h β < γ) ∧
      ∃ σ, ∀ γ ∈ Γ, γ < σ := by
  choose f hf hf' hfh using exists_closure_point h
  obtain ⟨x⟩ : Nonempty Omega1 := inferInstance
  have hs : StrictMono fun n => f^[n + 1] x := strictMono_nat_of_lt_succ fun n => by
    rw [Function.iterate_succ_apply' f (n + 1)]
    exact hf' _
  refine ⟨range fun n => f^[n + 1] x, infinite_range_of_injective hs.injective, ?_,
    exists_upper _ (countable_range _)⟩
  rintro _ ⟨n, rfl⟩
  simp only [Function.iterate_succ_apply']
  exact ⟨hf _, hfh _⟩

/-- Every nonzero limit ordinal `δ < ω₁` has an infinite subset with only finitely many elements
below each `β < δ`. -/
theorem exists_ladder (δ : Limits) : ∃ A : Set Omega1, A ⊆ Iio δ.1 ∧ A.Infinite ∧
    ∀ β < δ.1, (A ∩ Iic β).Finite := by
  obtain ⟨β₀, hβ₀⟩ := exists_lt_of_mem_limits δ.2
  obtain ⟨e, he⟩ := (countable_Iio δ.1).exists_eq_range ⟨β₀, hβ₀⟩
  have hlt n : e n < δ.1 := by
    have : e n ∈ Iio δ.1 := he ▸ mem_range_self n
    exact this
  let b : ℕ → Omega1 := fun n => partialSups e n
  have hb n : b n < δ.1 := by
    obtain ⟨j, -, hj⟩ := exists_partialSups_eq e n
    exact hj.trans_lt (hlt j)
  have hfin (β : Omega1) (hβ : β < δ.1) : (range b ∩ Iic β).Finite := by
    obtain ⟨γ, h1, h2⟩ := exists_between_of_mem_limits δ.2 hβ
    obtain ⟨n, rfl⟩ : γ ∈ range e := he ▸ h2
    refine ((finite_Iio n).image b).subset ?_
    rintro _ ⟨⟨m, rfl⟩, hm⟩
    refine ⟨m, mem_Iio.2 (not_le.1 fun hnm => ?_), rfl⟩
    exact (h1.trans_le (le_partialSups_of_le e hnm)).not_ge hm
  refine ⟨range b, range_subset_iff.2 hb, fun hf => ?_, hfin⟩
  obtain ⟨m, ⟨n, rfl⟩, hm⟩ := hf.exists_le_maximal (mem_range_self 0) |>.imp fun _ h => h.2
  obtain ⟨γ, h1, h2⟩ := exists_between_of_mem_limits δ.2 (hb n)
  obtain ⟨k, rfl⟩ : γ ∈ range e := he ▸ h2
  have h3 : b n < b k := h1.trans_le (le_partialSups e k)
  exact h3.not_ge (hm (mem_range_self k) h3.le)

/-- The set `A δ`. -/
noncomputable def ladder (δ : Limits) : Set Omega1 := (exists_ladder δ).choose

theorem ladder_lt {δ : Limits} {ξ : Omega1} (h : ξ ∈ ladder δ) : ξ < δ.1 :=
  (exists_ladder δ).choose_spec.1 h

theorem ladder_infinite (δ : Limits) : (ladder δ).Infinite :=
  (exists_ladder δ).choose_spec.2.1

theorem ladder_inter_finite {δ : Limits} {β : Omega1} (h : β < δ.1) :
    (ladder δ ∩ Iic β).Finite :=
  (exists_ladder δ).choose_spec.2.2 β h

theorem ladder_inter_ladder {δ δ' : Limits} (h : δ ≠ δ') : (ladder δ ∩ ladder δ').Finite := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (ladder_inter_finite (δ := δ') h).subset fun ξ hξ => ⟨hξ.2, (ladder_lt hξ.1).le⟩
  · exact (ladder_inter_finite (δ := δ) h).subset fun ξ hξ => ⟨hξ.1, (ladder_lt hξ.2).le⟩

/-! ## The space -/

/-- The points other than `∞`. -/
abbrev Pt : Type := Omega1 ⊕ Limits

/-- The compact space `K` of Theorem 1. The point `none` is `∞`. -/
def LadderSpace : Type := Option Pt

namespace LadderSpace

/-- The points other than `∞`, as points of the space. -/
def pt (p : Pt) : LadderSpace := some p

/-- The point at infinity. -/
def infty : LadderSpace := none

/-- The isolated points. -/
def iso (ξ : Omega1) : LadderSpace := pt (.inl ξ)

/-- The limit points. -/
def lim (δ : Limits) : LadderSpace := pt (.inr δ)

theorem pt_injective : Function.Injective pt := fun _ _ h => Option.some.inj h

theorem pt_ne_infty (p : Pt) : pt p ≠ infty := Option.some_ne_none p

theorem eq_infty_or (x : LadderSpace) : x = infty ∨ ∃ p, x = pt p := by
  rcases x with _ | p
  · exact .inl rfl
  · exact .inr ⟨p, rfl⟩

/-- The basic sets: `{iso ξ}` and `B δ = {lim δ} ∪ A δ`. -/
def base : Pt → Set LadderSpace
  | .inl ξ => {iso ξ}
  | .inr δ => insert (lim δ) (iso '' ladder δ)

@[simp] theorem infty_notMem_base (p : Pt) : infty ∉ base p := by
  rcases p with ξ | δ
  · exact fun h => pt_ne_infty _ (mem_singleton_iff.1 h).symm
  · rintro (h | ⟨ξ, -, h⟩)
    · exact pt_ne_infty _ h.symm
    · exact pt_ne_infty _ h

@[simp] theorem iso_mem_base_inl {ξ η : Omega1} : iso ξ ∈ base (.inl η) ↔ ξ = η :=
  mem_singleton_iff.trans ⟨fun h => Sum.inl_injective (pt_injective h), fun h => h ▸ rfl⟩

@[simp] theorem lim_notMem_base_inl {δ : Limits} {η : Omega1} : lim δ ∉ base (.inl η) :=
  fun h => Sum.inr_ne_inl (pt_injective (mem_singleton_iff.1 h))

@[simp] theorem iso_mem_base_inr {ξ : Omega1} {δ : Limits} :
    iso ξ ∈ base (.inr δ) ↔ ξ ∈ ladder δ := by
  refine ⟨?_, fun h => .inr ⟨ξ, h, rfl⟩⟩
  rintro (h | ⟨η, hη, h⟩)
  · exact (Sum.inl_ne_inr (pt_injective h)).elim
  · exact Sum.inl_injective (pt_injective h) ▸ hη

@[simp] theorem lim_mem_base_inr {δ δ' : Limits} : lim δ ∈ base (.inr δ') ↔ δ = δ' := by
  refine ⟨?_, fun h => .inl (h ▸ rfl)⟩
  rintro (h | ⟨η, hη, h⟩)
  · exact Sum.inr_injective (pt_injective h)
  · exact (Sum.inl_ne_inr (pt_injective h)).elim

open Classical in
/-- The coarsest topology in which all sets `base p` are open and closed. -/
noncomputable instance : TopologicalSpace LadderSpace :=
  ⨅ p : Pt, TopologicalSpace.induced (fun x => decide (x ∈ base p)) ⊥

theorem nhds_eq (x : LadderSpace) : 𝓝 x = ⨅ p : Pt, 𝓟 {y | y ∈ base p ↔ x ∈ base p} := by
  classical
  refine nhds_iInf.trans (iInf_congr fun p => ?_)
  rw [nhds_induced, @nhds_discrete _ ⊥ ⟨rfl⟩, comap_pure]
  congr 1
  ext y
  simp

theorem le_nhds_iff {f : Filter LadderSpace} {x : LadderSpace} :
    f ≤ 𝓝 x ↔ ∀ p, ∀ᶠ y in f, (y ∈ base p ↔ x ∈ base p) := by
  simp only [nhds_eq, le_iInf_iff, le_principal_iff]
  rfl

theorem isClopen_base (p : Pt) : IsClopen (base p) := by
  have h (x : LadderSpace) : ∀ᶠ y in 𝓝 x, (y ∈ base p ↔ x ∈ base p) := le_nhds_iff.1 le_rfl p
  refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
  · filter_upwards [h x] with y hy using fun h' => hx (hy.1 h')
  · filter_upwards [h x] with y hy using hy.2 hx

theorem exists_separating {x y : LadderSpace} (h : x ≠ y) :
    ∃ p, (x ∈ base p ∧ y ∉ base p) ∨ (x ∉ base p ∧ y ∈ base p) := by
  rcases eq_infty_or x with rfl | ⟨ξ | δ, rfl⟩
  · rcases eq_infty_or y with rfl | ⟨ξ | δ, rfl⟩
    · exact (h rfl).elim
    · exact ⟨.inl ξ, .inr ⟨infty_notMem_base _, rfl⟩⟩
    · exact ⟨.inr δ, .inr ⟨infty_notMem_base _, .inl rfl⟩⟩
  · exact ⟨.inl ξ, .inl ⟨rfl, fun h' => h (mem_singleton_iff.1 h').symm⟩⟩
  · rcases eq_infty_or y with rfl | ⟨ξ | δ', rfl⟩
    · exact ⟨.inr δ, .inl ⟨.inl rfl, infty_notMem_base _⟩⟩
    · exact ⟨.inl ξ, .inr ⟨fun h' => h (mem_singleton_iff.1 h'), rfl⟩⟩
    · exact ⟨.inr δ, .inl ⟨.inl rfl, fun h' => h (congrArg lim (lim_mem_base_inr.1 h').symm)⟩⟩

instance : TotallySeparatedSpace LadderSpace := by
  refine ⟨fun x _ y _ h => ?_⟩
  obtain ⟨p, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := exists_separating h
  · exact ⟨base p, (base p)ᶜ, (isClopen_base p).isOpen, (isClopen_base p).compl.isOpen, hx, hy,
      by simp, disjoint_compl_right⟩
  · exact ⟨(base p)ᶜ, base p, (isClopen_base p).compl.isOpen, (isClopen_base p).isOpen, hx, hy,
      by simp, disjoint_compl_left⟩

/-- The points `iso ξ` with `ξ ∈ A δ` converge to `lim δ`. -/
theorem tendsto_iso (δ : Limits) : Tendsto iso (cofinite ⊓ 𝓟 (ladder δ)) (𝓝 (lim δ)) := by
  refine le_nhds_iff.2 fun p => ?_
  rw [eventually_map, eventually_inf_principal]
  rcases p with η | δ'
  · filter_upwards [(finite_singleton η).compl_mem_cofinite] with ξ hξ _
    simpa using hξ
  · by_cases h : δ = δ'
    · subst h
      exact Eventually.of_forall fun ξ hξ => by simpa using hξ
    · filter_upwards [(ladder_inter_ladder h).compl_mem_cofinite] with ξ hξ hξ'
      simpa [h] using fun h' => hξ ⟨hξ', h'⟩

instance : CompactSpace LadderSpace := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun f _ => ?_⟩
  by_cases h0 : ∃ x, f = pure x
  · obtain ⟨x, rfl⟩ := h0
    exact ⟨x, mem_univ _, pure_le_nhds x⟩
  have hfin (s : Set LadderSpace) (hs : s.Finite) : s ∉ f := fun h => by
    obtain ⟨x, -, hx⟩ := Ultrafilter.eq_pure_of_finite_mem hs h
    exact h0 ⟨x, hx⟩
  by_cases h1 : ∃ δ, base (.inr δ) ∈ f
  · obtain ⟨δ, hδ⟩ := h1
    refine ⟨lim δ, mem_univ _, le_nhds_iff.2 fun p => ?_⟩
    rcases p with η | δ'
    · filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 (hfin _ (finite_singleton (iso η)))]
        with y hy
      exact iff_of_false hy lim_notMem_base_inl
    · by_cases h : δ = δ'
      · subst h
        filter_upwards [hδ] with y hy
        exact iff_of_true hy (.inl rfl)
      · have h2 := (((ladder_inter_ladder h).image iso).insert (lim δ))
        filter_upwards [hδ, Ultrafilter.compl_mem_iff_notMem.2 (hfin _ h2)] with y hy hy'
        refine iff_of_false (fun hy2 => hy' ?_) (by simpa using h)
        rcases hy with rfl | ⟨ξ, hξ, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨ξ, ⟨hξ, iso_mem_base_inr.1 hy2⟩, rfl⟩
  · push Not at h1
    refine ⟨infty, mem_univ _, le_nhds_iff.2 fun p => ?_⟩
    have : base p ∉ f := by
      rcases p with η | δ
      · exact hfin _ (finite_singleton _)
      · exact h1 δ
    filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 this] with y hy
    exact iff_of_false hy (infty_notMem_base p)

theorem mk_eq : #LadderSpace = ℵ₁ := by
  have h : #(Option Pt) = ℵ₁ := by
    have h1 : #Limits ≤ ℵ₁ := (mk_set_le _).trans_eq mk_omega1
    rw [mk_option, mk_sum, lift_id, lift_id, mk_omega1, add_eq_left (aleph0_le_aleph 1) h1,
      add_one_eq (aleph0_le_aleph 1)]
  exact h

end LadderSpace

end BohrSuitableSets
