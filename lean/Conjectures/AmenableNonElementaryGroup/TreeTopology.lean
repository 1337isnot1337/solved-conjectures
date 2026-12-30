import Conjectures.AmenableNonElementaryGroup.TreeGroup

/-!
# The topology of the group `S`

The subgroup `K` of the families with labels in `U` carries the product topology of `U ^ V`, where `V`
is the set of vertices.  The file shows that it is a second countable profinite group, that it is
pro-`p` if `U` is, and that conjugation by the elements of `S` is continuous near 1 on `K`.
-/

namespace AmenableNonElementaryGroup

open Topology Filter

namespace Fam

variable {H : Type} [Group H] [TopologicalSpace H] {U : Subgroup H}

/-- The labels of an element of `K`. -/
def lb (k : K U) (v : Vtx U) : U := ⟨k.1.lab v, k.2 v⟩

/-- The element of `K` with given labels. -/
def ofLb (l : Vtx U → U) : K U := ⟨⟨fun v => l v, .of_forall fun v => (l v).2⟩, fun v => (l v).2⟩

instance : TopologicalSpace (K U) := .induced lb inferInstance

/-- `K` is homeomorphic to `U ^ V`. -/
def homeo (U : Subgroup H) : K U ≃ₜ (Vtx U → U) where
  toFun := lb
  invFun := ofLb
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

theorem continuous_lab (v : Vtx U) : Continuous fun k : K U => k.1.lab v :=
  continuous_subtype_val.comp ((continuous_apply v).comp (homeo U).continuous)

theorem continuous_to_K {X : Type*} [TopologicalSpace X] {f : X → K U}
    (h : ∀ v, Continuous fun x => (f x).1.lab v) : Continuous f :=
  continuous_induced_rng.2 (continuous_pi fun v => (h v).subtype_mk _)

variable [TDLCSC H]

/-- `σ_k(v)` is a locally constant function of `k ∈ K`. -/
theorem eventually_act (hU : IsOpen (U : Set H)) (k : K U) (v : Vtx U) :
    ∀ᶠ l : K U in 𝓝 k, l.1.act v = k.1.act v := by
  obtain ⟨m, hm⟩ := Vtx.trunc_eq_base (v := v)
  have h1 : ∀ᶠ l : K U in 𝓝 k, ∀ i ∈ Set.Ioc v.ht m, l.1.lab (v.trunc i) • v.seq i =
      k.1.lab (v.trunc i) • v.seq i := by
    refine (eventually_all_finite (Set.finite_Ioc _ _)).2 fun i _ => ?_
    have : DiscreteTopology (H ⧸ U) := QuotientGroup.discreteTopology hU
    have h2 : Continuous fun l : K U => l.1.lab (v.trunc i) • v.seq i := by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (v.seq i)
      rw [← hg]
      exact QuotientGroup.continuous_mk.comp ((continuous_lab _).mul_const g)
    exact h2.continuousAt.eventually_mem (isOpen_discrete {_} |>.mem_nhds rfl)
  filter_upwards [h1] with l hl
  refine Vtx.ext_above rfl fun i hi => ?_
  have hi : v.ht < i := hi
  rw [act_seq _ hi, act_seq _ hi]
  by_cases him : i ≤ m
  · exact hl i ⟨hi, him⟩
  · have h3 := K_act_base l.2 (i - 1)
    have h4 := K_act_base k.2 (i - 1)
    have h5 : v.trunc (i - 1) = Vtx.base U (i - 1) := hm _ (by omega)
    have h6 : v.seq i = (Vtx.base U (i - 1)).seq i := by rw [← h5, Vtx.trunc_seq (by omega)]
    have h7 : v.trunc i = (Vtx.base U (i - 1)).trunc i := by
      rw [← h5, Vtx.trunc_trunc (by omega)]
    rw [h6, h7, ← act_seq l.1 (by simp), ← act_seq k.1 (by simp), h3, h4]

theorem isTopologicalGroup_K (hU : IsOpen (U : Set H)) : IsTopologicalGroup (K U) where
  continuous_mul := by
    refine continuous_to_K fun v => continuous_iff_continuousAt.2 fun x => ?_
    have h1 : ContinuousAt (fun y : K U × K U => y.1.1.lab (x.2.1.act v) * y.2.1.lab v) x :=
      (((continuous_lab _).comp continuous_fst).mul
        ((continuous_lab _).comp continuous_snd)).continuousAt
    refine h1.congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_act hU x.2 v)] with y hy
    rw [← hy]; rfl
  continuous_inv := by
    refine continuous_to_K fun v => continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨w, hw⟩ := x.1.act_surjective v
    have h1 : ContinuousAt (fun y : K U => (y.1.lab w)⁻¹) x := (continuous_lab w).inv.continuousAt
    refine h1.congr ?_
    filter_upwards [eventually_act hU x w] with y hy
    rw [← hw, ← hy]
    exact (inv_lab_act y.1 w).symm

omit [TDLCSC H] in
theorem compactSpace_K (hUc : IsCompact (U : Set H)) : CompactSpace (K U) := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 hUc
  exact (homeo U).symm.compactSpace

theorem tdlcsc_K (hU : IsOpen (U : Set H)) (hUc : IsCompact (U : Set H)) : TDLCSC (K U) := by
  have := isTopologicalGroup_K hU
  have := compactSpace_K hUc
  have : TDLCSC U := TDLCSC.of_isOpen hU
  have : CompactSpace U := isCompact_iff_compactSpace.1 hUc
  have : Countable (H ⧸ U) := by
    have : DiscreteTopology (H ⧸ U) := QuotientGroup.discreteTopology hU
    exact countable_of_Lindelof_of_discrete
  have : T2Space (K U) := (homeo U).symm.t2Space
  have : TotallyDisconnectedSpace (K U) := (homeo U).symm.totallyDisconnectedSpace
  have : SecondCountableTopology (K U) := (homeo U).secondCountableTopology
  exact { }

omit [TDLCSC H] in
/-- The neighbourhoods of 1 in `K`. -/
theorem mem_nhds_one_iff {W : Set (K U)} : W ∈ 𝓝 1 ↔ ∃ J : Set (Vtx U), J.Finite ∧
    ∃ T : Vtx U → Set H, (∀ v, T v ∈ 𝓝 1) ∧ ∀ k : K U, (∀ v ∈ J, k.1.lab v ∈ T v) → k ∈ W := by
  constructor
  · intro hW
    rw [nhds_induced, mem_comap] at hW
    obtain ⟨W', hW', hWW⟩ := hW
    rw [nhds_pi, mem_pi] at hW'
    obtain ⟨J, hJ, T, hT, hTW⟩ := hW'
    choose T' hT' hTT using fun v => (mem_nhds_subtype (U : Set H) (1 : U) (T v)).1 (hT v)
    exact ⟨J, hJ, T', hT', fun k hk => hWW (hTW fun v hv => hTT v (hk v hv))⟩
  · rintro ⟨J, hJ, T, hT, h⟩
    have h1 : ∀ᶠ k : K U in 𝓝 1, ∀ v ∈ J, k.1.lab v ∈ T v :=
      (eventually_all_finite hJ).2 fun v _ =>
        (continuous_lab v).continuousAt.eventually_mem (hT v)
    filter_upwards [h1] with k hk using h k hk

/-- `K` is pro-`p` if `U` is. -/
theorem proP_K {p : ℕ} (hU : IsOpen (U : Set H)) (hUc : IsCompact (U : Set H)) (h : ProP p U) :
    ProP p (K U) := by
  have := compactSpace_K hUc
  have : TDLCSC U := TDLCSC.of_isOpen hU
  refine .of_pow_mem fun k W hW => ?_
  -- the powers of `k` with exponent `p ^ n` fix a given vertex for large `n`
  have hpow : ∀ (g : Fam U) (v : Vtx U), g.act v = v → ∀ n : ℕ,
      (g ^ n).act v = v ∧ (g ^ n).lab v = g.lab v ^ n := by
    intro g v hg n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ⟨by rw [pow_succ, mul_act, hg, ih.1], ?_⟩
      rw [pow_succ, mul_lab, hg, ih.2, pow_succ]
  have hstep : ∀ v : Vtx U, (∀ᶠ n : ℕ in atTop, (k.1 ^ p ^ n).act v = v) →
      ∀ T ∈ 𝓝 (1 : H), ∀ᶠ n : ℕ in atTop, (k.1 ^ p ^ n).lab v ∈ T := by
    intro v hv T hT
    obtain ⟨m, hm⟩ := hv.exists
    have h1 := h.eventually_pow_mem (⟨(k.1 ^ p ^ m).lab v, (pow_mem k.2 _) v⟩ : U)
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hT : ((↑) : U → H) ⁻¹' T ∈ 𝓝 1)
    filter_upwards [(tendsto_sub_atTop_nat m).eventually h1, eventually_ge_atTop m] with n hn hmn
    have h2 := (hpow _ v hm (p ^ (n - m))).2
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hmn] at h2
    rw [h2]
    exact hn
  have hfix : ∀ v : Vtx U, ∀ᶠ n : ℕ in atTop, (k.1 ^ p ^ n).act v = v := by
    intro v
    obtain ⟨m, hm⟩ := Vtx.trunc_eq_base (v := v)
    have key : ∀ i ≤ max m v.ht, v.ht ≤ i →
        ∀ᶠ n : ℕ in atTop, (k.1 ^ p ^ n).act (v.trunc i) = v.trunc i := by
      intro i hi
      induction i, hi using Int.leInductionDown with
      | base =>
        intro _
        rw [hm _ (le_max_left _ _)]
        exact .of_forall fun n => K_act_base (pow_mem k.2 _) _
      | pred i hi ih =>
        intro h1
        have ih := ih (by omega)
        obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (v.seq i)
        have h2 : {g : H | x⁻¹ * (g * x) ∈ U} ∈ 𝓝 (1 : H) :=
          (hU.preimage (by fun_prop : Continuous fun g : H => x⁻¹ * (g * x))).mem_nhds
            (by simp [U.one_mem])
        filter_upwards [ih, hstep _ ih _ h2] with n hn hn2
        refine Vtx.ext_above rfl fun l hl => ?_
        have hl : i - 1 < l := hl
        rw [act_seq _ (by exact hl), Vtx.trunc_seq hl, Vtx.trunc_trunc (by omega)]
        rcases eq_or_lt_of_le (show i ≤ l by omega) with rfl | h3
        · rw [← hx]
          exact (QuotientGroup.eq.2 hn2).symm
        · have := congrArg (fun z => z.seq l) hn
          rwa [act_seq _ (by exact h3), Vtx.trunc_seq h3, Vtx.trunc_trunc h3.le] at this
    have := key _ (le_max_right _ _) le_rfl
    rwa [v.trunc_self] at this
  obtain ⟨J, hJ, T, hT, hTW⟩ := mem_nhds_one_iff.1 hW
  obtain ⟨n, hn⟩ := ((eventually_all_finite hJ).2 fun v _ => hstep v (hfix v) (T v) (hT v)).exists
  exact ⟨n, hTW _ hn⟩

end Fam

end AmenableNonElementaryGroup
