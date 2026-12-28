import Conjectures.OmegaBoundedSuitableSets.Group
import Conjectures.OmegaBoundedSuitableSets.Topology
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Separation.Hausdorff

/-!
# The subgroup `N` and the quotient `G/N`

`N` is the group of all elements of `G = groupG e` that vanish at the points of `ω₁ × ω`. Both `N`
and `G/N` have suitable sets:

* `isSuitable_dual`: in `N`, functionals `t α` with `t α (e β) = 1` if and only if `α = β`;
* `quotientEquiv`: `G/N` is topologically isomorphic to the group `sigmaG` of all functions
  `ω₁ × ω → 𝔽₂` with bounded support, and the points are a suitable set there
  (`isSuitable_points`).

Moreover `N` is neither first countable nor compact.
-/

open Set EGHShelahGraphAvoidance Topology

namespace OmegaBoundedSuitableSets

/-- Basic neighborhoods in a group of `𝔽₂`-valued functions. -/
theorem exists_finset_nhd {ι : Type*} {A : AddSubgroup (ι → ZMod 2)} {V : Set A} (hV : IsOpen V)
    {x : A} (hx : x ∈ V) : ∃ F : Finset ι, ∀ y : A, (∀ i ∈ F, y.1 i = x.1 i) → y ∈ V := by
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
  obtain ⟨F, u, hu, hF⟩ := isOpen_pi_iff.1 hW x.1 hx
  refine ⟨F, fun y hy => hF fun i hi => ?_⟩
  rw [hy i hi]
  exact (hu i hi).2

variable {e : Omega1 → Omega1 → ℕ}

theorem continuous_eval (b : spanB e) : Continuous fun s : groupG e => s.1 b :=
  (continuous_apply b).comp continuous_subtype_val

/-! ### The quotient -/

/-- The group `Σ` of all functions `ω₁ × ω → 𝔽₂` whose support is contained in some `α × ω`, with
the topology of pointwise convergence. -/
def sigmaG : AddSubgroup Fn where
  carrier := {σ | ∃ α, ∀ i, α ≤ i.1 → σ i = 0}
  zero_mem' := ⟨Classical.arbitrary _, fun _ _ => rfl⟩
  add_mem' := by
    rintro σ τ ⟨α, hα⟩ ⟨β, hβ⟩
    refine ⟨max α β, fun i hi => ?_⟩
    rw [Pi.add_apply, hα i ((le_max_left _ _).trans hi), hβ i ((le_max_right _ _).trans hi),
      add_zero]
  neg_mem' := by
    rintro σ ⟨α, hα⟩
    exact ⟨α, fun i hi => by rw [Pi.neg_apply, hα i hi, neg_zero]⟩

variable (e) in
/-- The homomorphism from `G` to `Σ` that maps `s` to its values at the points. -/
noncomputable def toSigma : groupG e →+ sigmaG where
  toFun s := ⟨fun i => s.1 (ptB e i), by
    obtain ⟨α, hα⟩ := s.2
    exact ⟨α, fun i hi => hα.2 _ fun j hj => pt_of_ne fun h => (h ▸ hi).not_gt hj⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable (e) in
/-- The subgroup `N` of all elements of `G` that vanish at all points of `ω₁ × ω`. -/
noncomputable def vanishing : AddSubgroup (groupG e) := (toSigma e).ker

theorem mem_vanishing {s : groupG e} : s ∈ vanishing e ↔ ∀ i, s.1 (ptB e i) = 0 :=
  ⟨fun h i => congrFun (congrArg Subtype.val h) i, fun h => Subtype.ext (funext h)⟩

theorem continuous_toSigma : Continuous (toSigma e) :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_eval (ptB e i)) _

theorem isClosed_vanishing : IsClosed (vanishing e : Set (groupG e)) :=
  isClosed_singleton.preimage continuous_toSigma

theorem toSigma_surjective : Function.Surjective (toSigma e) := by
  intro σ
  obtain ⟨J, -, hJ, h⟩ := exists_extension (e := e) finite_empty
  obtain ⟨s, -, hs⟩ := h σ.1 σ.2 fun i hi => absurd (hJ rfl ▸ hi) (notMem_empty i)
  exact ⟨s, Subtype.ext (funext hs)⟩

theorem isOpenMap_toSigma : IsOpenMap (toSigma e) := by
  intro V hV
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨s₀, hs₀, rfl⟩
  obtain ⟨F, hF⟩ := exists_finset_nhd hV hs₀
  obtain ⟨J, hJ, -, h⟩ := exists_extension (e := e) F.finite_toSet
  refine ⟨⋂ i ∈ J, {σ | σ.1 i = (toSigma e s₀).1 i}, fun σ hσ => ?_, ?_, by simp⟩
  · obtain ⟨s, hs, hs'⟩ := h (σ - toSigma e s₀).1 (σ - toSigma e s₀).2 fun i hi =>
      sub_eq_zero.2 (mem_iInter₂.1 hσ i hi)
    refine ⟨s + s₀, hF _ fun b hb => ?_, ?_⟩
    · change s.1 b + s₀.1 b = _
      rw [hs b hb, zero_add]
    · rw [map_add, show toSigma e s = σ - toSigma e s₀ from Subtype.ext (funext hs'),
        sub_add_cancel]
  · refine hJ.isOpen_biInter fun i _ => ?_
    have hc : Continuous fun σ : sigmaG => σ.1 i :=
      (continuous_apply i).comp continuous_subtype_val
    exact (isOpen_discrete {(toSigma e s₀).1 i}).preimage hc

variable (e) in
/-- `G/N` is topologically isomorphic to `Σ`. -/
noncomputable def quotientEquiv : (groupG e ⧸ vanishing e) ≃ₜ+ sigmaG where
  toAddEquiv := QuotientAddGroup.quotientKerEquivOfSurjective (toSigma e) toSigma_surjective
  continuous_toFun := continuous_quot_lift _ continuous_toSigma
  continuous_invFun := by
    let φ := QuotientAddGroup.quotientKerEquivOfSurjective (toSigma e) toSigma_surjective
    refine continuous_def.2 fun U hU => ?_
    convert isOpenMap_toSigma _ (hU.preimage QuotientAddGroup.continuous_mk) using 1
    have hφ (s : groupG e) : φ.symm (toSigma e s) = (s : groupG e ⧸ vanishing e) :=
      (AddEquiv.symm_apply_eq _).2 rfl
    ext σ
    obtain ⟨s, rfl⟩ := toSigma_surjective (e := e) σ
    change φ.symm (toSigma e s) ∈ U ↔ _
    constructor
    · intro hσ
      rw [hφ] at hσ
      exact ⟨s, hσ, rfl⟩
    · rintro ⟨s', hs', h⟩
      rw [← h, hφ]
      exact hs'

/-- The point `i` as an element of `Σ`. -/
noncomputable def ptS (i : Omega1 × ℕ) : sigmaG :=
  ⟨pt i, by
    obtain ⟨α, hα⟩ := exists_gt i.1
    exact ⟨α, fun j hj => pt_of_ne fun h => (h ▸ hj).not_gt hα⟩⟩

theorem isSuitable_points : IsSuitable (range ptS) := by
  classical
  refine isSuitable_of_finite_diff ?_ (fun V hV h0 => ?_) ?_
  · rintro ⟨i, hi⟩
    have h : pt i i = 0 := congrFun (congrArg Subtype.val hi) i
    exact one_ne_zero ((pt_self i).symm.trans h)
  · obtain ⟨F, hF⟩ := exists_finset_nhd hV h0
    refine (F.finite_toSet.image ptS).subset ?_
    rintro _ ⟨⟨i, rfl⟩, hi⟩
    refine ⟨i, ?_, rfl⟩
    by_contra hiF
    exact hi (hF _ fun j hj => pt_of_ne fun h => hiF (h ▸ hj))
  · rw [dense_iff_inter_open]
    rintro V hV ⟨σ, hσ⟩
    obtain ⟨F, hF⟩ := exists_finset_nhd hV hσ
    refine ⟨∑ i ∈ F with σ.1 i = 1, ptS i, hF _ fun j hj => ?_,
      sum_mem fun i _ => AddSubgroup.subset_closure ⟨i, rfl⟩⟩
    rw [AddSubgroup.val_finsetSum, Finset.sum_apply]
    have h (i : Omega1 × ℕ) : (ptS i).1 j = if i = j then 1 else 0 := by
      split_ifs with h
      · exact h ▸ pt_self i
      · exact pt_of_ne (Ne.symm h)
    simp only [h, Finset.sum_ite_eq', Finset.mem_filter]
    rcases zmod_two_cases (σ.1 j) with h1 | h1 <;> simp [h1, hj]

/-- `G/N` has a suitable set. -/
theorem exists_isSuitable_quotient : ∃ S : Set (groupG e ⧸ vanishing e), IsSuitable S :=
  ⟨_, isSuitable_points.image (quotientEquiv e).symm⟩

/-! ### The subgroup -/

/-- For every limit ordinal `α` there is an element of `G` that vanishes at the points and at the
graphs of `e β` with `β < α`, and is `1` at all other graphs. Its value at `b` is the constant
value of `b` along a final segment of the graph of `e α`. -/
theorem exists_limit_functional (he : IsCoherent e) (α : Limits) :
    ∃ s : groupG e, (∀ i, s.1 (ptB e i) = 0) ∧ (∀ β : Limits, β < α → s.1 (graphB e β) = 0) ∧
      ∀ β : Limits, α ≤ β → s.1 (graphB e β) = 1 := by
  let P : spanB e → ZMod 2 → Prop := fun b c =>
    ∃ γ < α.1, ∀ ξ, γ < ξ → ξ < α.1 → b.1 (ξ, e α ξ) = c
  have hu {b c d} (hc : P b c) (hd : P b d) : c = d := by
    obtain ⟨γ, hγ, hc⟩ := hc
    obtain ⟨δ, hδ, hd⟩ := hd
    obtain ⟨ξ, h1, h2⟩ := exists_between_of_mem_limits α.2 (max_lt hγ hδ)
    exact (hc ξ ((le_max_left _ _).trans_lt h1) h2).symm.trans
      (hd ξ ((le_max_right _ _).trans_lt h1) h2)
  have hadd {b b' c c'} (h : P b c) (h' : P b' c') : P (b + b') (c + c') := by
    obtain ⟨γ, hγ, hc⟩ := h
    obtain ⟨δ, hδ, hd⟩ := h'
    refine ⟨max γ δ, max_lt hγ hδ, fun ξ h1 h2 => ?_⟩
    change b.1 _ + b'.1 _ = _
    rw [hc ξ ((le_max_left _ _).trans_lt h1) h2, hd ξ ((le_max_right _ _).trans_lt h1) h2]
  obtain ⟨γ₀, hγ₀⟩ := exists_lt_of_mem_limits α.2
  have hpt i : P (ptB e i) 0 := by
    by_cases h : i.1 < α.1
    · exact ⟨i.1, h, fun ξ h1 _ => pt_of_ne fun h2 => h1.ne' (congrArg Prod.fst h2)⟩
    · exact ⟨γ₀, hγ₀, fun ξ _ h1 => pt_of_ne fun h2 => h (congrArg Prod.fst h2 ▸ h1)⟩
  have hlt (β : Limits) (h : β < α) : P (graphB e β) 0 :=
    ⟨β.1, h, fun ξ h1 _ => graphFn_of_le h1.le⟩
  have hge (β : Limits) (h : α ≤ β) : P (graphB e β) 1 := by
    have hf : {ξ | ξ < α.1 ∧ e α ξ ≠ e β ξ}.Finite := by
      rcases h.eq_or_lt with rfl | h
      · exact finite_empty.subset fun ξ hξ => hξ.2 rfl
      · exact he.finite_ne _ _ h
    have hb : ∃ γ < α.1, ∀ ξ ∈ {ξ | ξ < α.1 ∧ e α ξ ≠ e β ξ}, ξ ≤ γ := by
      rcases eq_empty_or_nonempty {ξ | ξ < α.1 ∧ e α ξ ≠ e β ξ} with h0 | h0
      · exact ⟨γ₀, hγ₀, fun ξ hξ => absurd (h0 ▸ hξ) (notMem_empty ξ)⟩
      · obtain ⟨γ, hγ, hm⟩ := exists_max_image _ id hf h0
        exact ⟨γ, hγ.1, hm⟩
    obtain ⟨γ, hγ, hb⟩ := hb
    refine ⟨γ, hγ, fun ξ h1 h2 => graphFn_eq_one_iff.2 ⟨h2.trans_le h, ?_⟩⟩
    by_contra hne
    exact (hb ξ ⟨h2, Ne.symm hne⟩).not_gt h1
  have hex (b : spanB e) : ∃ c, P b c := by
    induction b using spanB_induction with
    | h0 => exact ⟨0, γ₀, hγ₀, fun _ _ _ => rfl⟩
    | hp i => exact ⟨0, hpt i⟩
    | hg β =>
      rcases lt_or_ge β α with h | h
      · exact ⟨0, hlt β h⟩
      · exact ⟨1, hge β h⟩
    | ha b c hb hc =>
      obtain ⟨x, hx⟩ := hb
      obtain ⟨y, hy⟩ := hc
      exact ⟨x + y, hadd hx hy⟩
  choose s hs using hex
  exact ⟨⟨s, α.1, fun b c => hu (hs _) (hadd (hs b) (hs c)),
    fun b hb => hu (hs b) ⟨γ₀, hγ₀, fun ξ _ h => hb _ h⟩⟩, fun i => hu (hs _) (hpt i),
    fun β h => hu (hs _) (hlt β h), fun β h => hu (hs _) (hge β h)⟩

/-- There are elements `t α` of `N`, for the limit ordinals `α < ω₁`, such that `t α` is `1` at the
graph of `e α` and `0` at all other graphs. -/
theorem exists_dual (he : IsCoherent e) : ∃ t : Limits → vanishing e,
    (∀ α, (t α).1.1 (graphB e α) = 1) ∧ ∀ α β, α ≠ β → (t α).1.1 (graphB e β) = 0 := by
  choose s h0 hlt hge using exists_limit_functional he
  -- the next limit ordinal
  have hnext (α : Limits) : ∃ α' : Limits, α < α' ∧ ∀ β, α < β → α' ≤ β := by
    obtain ⟨γ, h1, h2⟩ := exists_limit_gt α.1
    obtain ⟨α', h3, h4⟩ := (wellFounded_lt (α := Limits)).has_min {β | α < β} ⟨⟨γ, h1⟩, h2⟩
    exact ⟨α', h3, fun β hβ => not_lt.1 (h4 β hβ)⟩
  choose n hn hn' using hnext
  refine ⟨fun α => ⟨s α + s (n α), mem_vanishing.2 fun i => ?_⟩, fun α => ?_, fun α β h => ?_⟩
  · change (s α).1 _ + (s (n α)).1 _ = 0
    rw [h0, h0, add_zero]
  · change (s α).1 _ + (s (n α)).1 _ = 1
    rw [hge α α le_rfl, hlt _ α (hn α), add_zero]
  · change (s α).1 _ + (s (n α)).1 _ = 0
    rcases h.lt_or_gt with h | h
    · rw [hge α β h.le, hge _ β (hn' α β h), add_self_eq_zero]
    · rw [hlt α β h, hlt _ β (h.trans (hn α)), add_zero]

section Dual

variable {t : Limits → vanishing e} (h1 : ∀ α, (t α).1.1 (graphB e α) = 1)
  (h0 : ∀ α β, α ≠ β → (t α).1.1 (graphB e β) = 0)

include h0

theorem finite_dual_eq_one (b : spanB e) : {α | (t α).1.1 b = 1}.Finite := by
  induction b using spanB_induction with
  | h0 =>
    refine finite_empty.subset fun α hα => ?_
    exact zero_ne_one ((groupG_map_zero (t α).1).symm.trans hα)
  | hp i =>
    refine finite_empty.subset fun α hα => ?_
    exact zero_ne_one ((mem_vanishing.1 (t α).2 i).symm.trans hα)
  | hg β =>
    refine (finite_singleton β).subset fun α hα => ?_
    by_contra h
    exact zero_ne_one ((h0 α β h).symm.trans hα)
  | ha b c hb hc =>
    refine (hb.union hc).subset fun α hα => ?_
    by_contra h
    have h2 := (zmod_two_cases ((t α).1.1 b)).resolve_right fun h' => h (.inl h')
    have h3 := (zmod_two_cases ((t α).1.1 c)).resolve_right fun h' => h (.inr h')
    have hα : (t α).1.1 (b + c) = 1 := hα
    rw [groupG_map_add, h2, h3, add_zero] at hα
    exact zero_ne_one hα

include h1

theorem sum_dual_graph (A : Finset Limits) (β : Limits) [Decidable (β ∈ A)] :
    (∑ α ∈ A, t α).1.1 (graphB e β) = if β ∈ A then 1 else 0 := by
  classical
  have h (α : Limits) : (t α).1.1 (graphB e β) = if α = β then 1 else 0 := by
    split_ifs with h
    · exact h ▸ h1 α
    · exact h0 α β h
  rw [AddSubgroup.val_finsetSum, AddSubgroup.val_finsetSum, Finset.sum_apply]
  simp only [h, Finset.sum_ite_eq']
  congr

open Classical in
/-- An element of `N` is the sum of the `t α` over all `α` at whose graph it is `1`. -/
theorem eventually_sum_dual (n : vanishing e) (b : spanB e) : ∃ A₀ : Finset Limits, ∀ A, A₀ ⊆ A →
    (∑ α ∈ A with n.1.1 (graphB e α) = 1, t α).1.1 b = n.1.1 b := by
  induction b using spanB_induction with
  | h0 => exact ⟨∅, fun A _ => (groupG_map_zero _).trans (groupG_map_zero n.1).symm⟩
  | hp i => exact ⟨∅, fun A _ => (mem_vanishing.1 (Subtype.prop _) i).trans
      (mem_vanishing.1 n.2 i).symm⟩
  | hg β =>
    refine ⟨{β}, fun A hA => ?_⟩
    have hβ : β ∈ A := hA (Finset.mem_singleton_self β)
    rw [sum_dual_graph h1 h0]
    rcases zmod_two_cases (n.1.1 (graphB e β)) with h | h <;> simp [h, hβ]
  | ha b c hb hc =>
    obtain ⟨A, hA⟩ := hb
    obtain ⟨A', hA'⟩ := hc
    refine ⟨A ∪ A', fun C hC => ?_⟩
    rw [groupG_map_add, groupG_map_add, hA C (Finset.union_subset_left hC),
      hA' C (Finset.union_subset_right hC)]

/-- The functionals `t α` form a suitable set in `N`. -/
theorem isSuitable_dual : IsSuitable (range t) := by
  classical
  refine isSuitable_of_finite_diff ?_ (fun V hV hV0 => ?_) ?_
  · rintro ⟨α, hα⟩
    have h : (t α).1.1 (graphB e α) = 0 := by rw [hα]; rfl
    exact one_ne_zero ((h1 α).symm.trans h)
  · obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    obtain ⟨F, hF⟩ := exists_finset_nhd hW hV0
    refine (F.finite_toSet.biUnion fun b _ => (finite_dual_eq_one h0 b).image t).subset ?_
    rintro _ ⟨⟨α, rfl⟩, hα⟩
    by_contra h
    refine hα (hF _ fun b hb => ?_)
    refine (zmod_two_cases _).resolve_right fun h2 => h ?_
    exact mem_biUnion (Finset.mem_coe.2 hb) ⟨α, h2, rfl⟩
  · rw [dense_iff_inter_open]
    rintro V hV ⟨n, hn⟩
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    obtain ⟨F, hF⟩ := exists_finset_nhd hW hn
    choose A hA using eventually_sum_dual h1 h0 n
    exact ⟨∑ α ∈ F.biUnion A with n.1.1 (graphB e α) = 1, t α,
      hF _ fun b hb => hA b _ (Finset.subset_biUnion_of_mem A hb),
      sum_mem fun α _ => AddSubgroup.subset_closure ⟨α, rfl⟩⟩

end Dual

/-- `N` has a suitable set. -/
theorem exists_isSuitable_vanishing (he : IsCoherent e) :
    ∃ S : Set (vanishing e), IsSuitable S := by
  obtain ⟨t, h1, h0⟩ := exists_dual he
  exact ⟨_, isSuitable_dual h1 h0⟩

/-! ### `N` is neither first countable nor compact -/

theorem not_countable_limits : ¬ Countable Limits := by
  intro h
  obtain ⟨b, hb⟩ := exists_upper Limits (countable_coe_iff.1 h)
  obtain ⟨α, hα, h1⟩ := exists_limit_gt b
  exact (hb α hα).not_gt h1

/-- `N` is not first countable. In particular it is not metrizable. -/
theorem not_firstCountable_vanishing (he : IsCoherent e) :
    ¬ FirstCountableTopology (vanishing e) := by
  intro _
  obtain ⟨t, h1, h0⟩ := exists_dual he
  have hinj : Function.Injective t := fun α β h => by
    by_contra hne
    exact zero_ne_one ((h0 α β hne).symm.trans (h ▸ h1 β))
  have hne α : t α ≠ 0 := fun h => by
    have h2 : (t α).1.1 (graphB e α) = 0 := by rw [h]; rfl
    exact one_ne_zero ((h1 α).symm.trans h2)
  obtain ⟨U, hU⟩ := (nhds (0 : vanishing e)).exists_antitone_basis
  refine not_countable_limits ?_
  have hc : (⋃ n, {α | t α ∉ interior (U n)}).Countable := by
    refine countable_iUnion fun n => Finite.countable ?_
    obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 (isOpen_interior (s := U n))
    have h0W : (0 : groupG e) ∈ W := by
      have h : (0 : vanishing e) ∈ interior (U n) :=
        mem_interior_iff_mem_nhds.2 (hU.toHasBasis.mem_of_mem trivial)
      rwa [← hWU] at h
    obtain ⟨F, hF⟩ := exists_finset_nhd hW h0W
    refine (F.finite_toSet.biUnion fun b _ => finite_dual_eq_one h0 b).subset fun α hα => ?_
    by_contra h
    refine hα (hWU ▸ hF _ fun b hb => ?_)
    refine (zmod_two_cases _).resolve_right fun h2 => h ?_
    exact mem_biUnion (Finset.mem_coe.2 hb) h2
  refine countable_univ_iff.1 (hc.mono fun α _ => ?_)
  obtain ⟨n, -, hn⟩ := hU.toHasBasis.mem_iff.1 (isOpen_compl_singleton.mem_nhds (hne α).symm)
  exact mem_iUnion.2 ⟨n, fun h => hn (interior_subset h) rfl⟩

/-- The limit ordinals split into two unbounded sets. -/
theorem exists_split_limits : ∃ X : Set Limits, (∀ x, ∃ α ∈ X, x < α.1) ∧
    ∀ x, ∃ α ∉ X, x < α.1 := by
  have : Infinite Limits := by
    by_contra h
    exact not_countable_limits (@Finite.to_countable _ (not_infinite_iff_finite.1 h))
  obtain ⟨φ⟩ : Nonempty (Limits ⊕ Limits ≃ Limits) := by
    rw [← Cardinal.eq, Cardinal.mk_sum]
    simp
  have key (f : Limits → Limits) (hf : Function.Injective f) (x : Omega1) :
      ∃ α, x < (f α).1 := by
    by_contra! hc
    have := (countable_Iic x).to_subtype
    refine not_countable_limits (Function.Injective.countable
      (f := fun α => (⟨(f α).1, hc α⟩ : Iic x)) fun α β h => hf ?_)
    exact Subtype.ext (congrArg (fun y : Iic x => y.1) h)
  refine ⟨range (φ ∘ Sum.inl), fun x => ?_, fun x => ?_⟩
  · obtain ⟨α, hα⟩ := key _ (φ.injective.comp Sum.inl_injective) x
    exact ⟨_, ⟨α, rfl⟩, hα⟩
  · obtain ⟨α, hα⟩ := key _ (φ.injective.comp Sum.inr_injective) x
    refine ⟨_, ?_, hα⟩
    rintro ⟨β, hβ⟩
    exact Sum.inl_ne_inr (φ.injective hβ)

/-- `N` is not compact. -/
theorem not_compactSpace_vanishing (he : IsCoherent e) : ¬ CompactSpace (vanishing e) := by
  classical
  intro _
  obtain ⟨t, h1, h0⟩ := exists_dual he
  obtain ⟨X, hX, hX'⟩ := exists_split_limits
  -- By compactness some `n ∈ N` is `1` exactly at the graphs with index in `X`.
  obtain ⟨n, hn⟩ : (⋂ α : Limits,
      {n : vanishing e | n.1.1 (graphB e α) = if α ∈ X then 1 else 0}).Nonempty := by
    have hne := (isCompact_univ (X := vanishing e)).inter_iInter_nonempty
      (fun α : Limits => {n : vanishing e | n.1.1 (graphB e α) = if α ∈ X then 1 else 0})
      (fun α => isClosed_eq ((continuous_eval _).comp continuous_subtype_val) continuous_const)
      fun A => ⟨∑ α ∈ A with α ∈ X, t α, mem_univ _, mem_iInter₂.2 fun β hβ => by
        change _ = _
        rw [sum_dual_graph h1 h0]
        simp [hβ]⟩
    rwa [univ_inter] at hne
  rw [mem_iInter] at hn
  obtain ⟨γ, hγ⟩ := n.1.2
  obtain ⟨α, hα, hγα⟩ := hX γ
  obtain ⟨β, hβ, hαβ⟩ := hX' α.1
  have hfin : {i | cut γ (graphFn e α + graphFn e β) i ≠ 0}.Finite := by
    refine (finite_graph_ne he hαβ.le).subset fun i hi => ?_
    rcases lt_or_ge i.1 γ with h | h
    · refine ⟨h.trans hγα, fun h3 => hi ?_⟩
      rw [cut_of_lt h, Pi.add_apply, h3, add_self_eq_zero]
    · exact absurd (cut_of_le h _) hi
  have h2 : n.1.1 ⟨_, mem_spanB_of_finite hfin⟩ = 0 :=
    map_eq_zero_of_finite hfin fun i _ => mem_vanishing.1 n.2 i
  have h3 : n.1.1 (graphB e α + graphB e β) = 0 :=
    (hγ.congr fun i hi => (cut_of_lt hi _).symm).trans h2
  have h4 : n.1.1 (graphB e α) = _ := hn α
  have h5 : n.1.1 (graphB e β) = _ := hn β
  rw [groupG_map_add, h4, h5, ite_eq_left hα, ite_eq_right hβ, add_zero] at h3
  exact one_ne_zero h3

end OmegaBoundedSuitableSets
