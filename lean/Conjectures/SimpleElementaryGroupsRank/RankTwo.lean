import Conjectures.AmenableNonElementaryGroup
import Conjectures.SimpleElementaryGroupsRank.Semidirect
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Elementary groups of rank 2 and topologically characteristically simple groups

This file proves the facts (E3) and (E4) of Reid and Wesolek that the written proof cites, the lower bound 3
for the rank of the lamplighter group `(ℤ/2)^ℤ ⋊ ℤ`, and the second remark of the written proof: a compactly
generated topologically simple elementary group is discrete.
-/

namespace SimpleElementaryGroupsRank

open Set Topology Filter
open AmenableNonElementaryGroup hiding map_mul
open scoped Ordinal Pointwise

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

theorem ranked_of_xi_ne_zero (h : xi G ≠ 0) : Ranked G := by
  by_contra hc
  refine h ?_
  have : {α : Ordinal.{u} | RankLE α G} = ∅ := eq_empty_of_forall_notMem fun α hα => hc ⟨α, hα⟩
  rw [xi, this, Ordinal.sInf_empty]

theorem two_le_xi [TDLC G] [Nontrivial G] (h : Ranked G) : 2 ≤ xi G := by
  obtain ⟨O, hO, hOc, -⟩ := exists_cg_open (G := G) isCompact_empty
  have h1 : 1 ≤ xi (Res O) := (h.res (O := O)).rankLE_xi.one_le
  have h2 := h1.trans_lt (xi_res_lt h hO hOc)
  rw [← one_add_one_eq_two]
  exact Order.add_one_le_of_lt h2

theorem subsingleton_of_rankLE_one [TDLC G] (h : RankLE 1 G) : Subsingleton G := by
  by_contra hc
  rw [not_subsingleton_iff_nontrivial] at hc
  exact absurd ((two_le_xi ⟨1, h⟩).trans (xi_le_of h)) (by simp)

theorem rankLE_two (h : ∀ O : Subgroup G, IsOpen (O : Set G) → CG O → Res O = ⊥) : RankLE 2 G :=
  rankLE_iff.2 ⟨one_le_two, fun _ => ⟨1, one_lt_two, fun O hO hOc => by
    rw [h O hO hOc]
    exact RankLE.of_subsingleton le_rfl⟩⟩

theorem xi_eq_two_iff_res [TDLC G] [Nontrivial G] :
    xi G = 2 ↔ ∀ O : Subgroup G, IsOpen (O : Set G) → CG O → Res O = ⊥ := by
  constructor
  · intro h O hO hOc
    have hr : Ranked G := ranked_of_xi_ne_zero (by rw [h]; exact two_ne_zero)
    have h1 := xi_res_lt hr hO hOc
    rw [h, ← one_add_one_eq_two, Order.lt_add_one_iff] at h1
    have := TDLC.of_isOpen hO
    have := subsingleton_of_rankLE_one (hr.res.rankLE_xi.mono h1)
    exact Subgroup.eq_bot_of_subsingleton _
  · intro h
    exact le_antisymm (xi_le_of (rankLE_two h)) (two_le_xi ⟨2, rankLE_two h⟩)

/-- The canonical isomorphism from `G` to its largest subgroup. -/
def toTop (G : Type u) [Group G] : G →* (⊤ : Subgroup G) := Subgroup.topEquiv.symm.toMonoidHom

theorem continuous_toTop : Continuous (toTop G) := continuous_id.subtype_mk _

theorem cg_top (h : CG G) : CG (⊤ : Subgroup G) :=
  h.of_surjective (toTop G) continuous_toTop Subgroup.topEquiv.symm.surjective

theorem rankLE_res_of_top [TDLC G] {β : Ordinal.{u}} (h : RankLE β (Res (⊤ : Subgroup G))) :
    RankLE β (Res G) := by
  have : TDLC (⊤ : Subgroup G) := TDLC.of_isOpen isOpen_univ
  refine h.of_injective (((toTop G).comp (Res G).subtype).codRestrict _ fun x =>
    res_map continuous_toTop x.2) ((continuous_toTop.comp continuous_subtype_val).subtype_mk _)
    fun x y hxy => ?_
  exact Subtype.ext (congrArg (fun z : Res (⊤ : Subgroup G) => ((z : (⊤ : Subgroup G)) : G)) hxy)

/-- (E3): a nontrivial t.d.l.c.s.c. group has rank 2 if and only if in every compactly generated open
subgroup the compact open normal subgroups form a basis of identity neighbourhoods.  (In Lean the rank of a
group that is not elementary is 0.) -/
theorem fact_E3 [TDLCSC G] [Nontrivial G] :
    xi G = 2 ↔ ∀ O : Subgroup G, IsOpen (O : Set G) → CG O → ∀ W ∈ 𝓝 (1 : O),
      ∃ V : Subgroup O, V.Normal ∧ IsOpen (V : Set O) ∧ IsCompact (V : Set O) ∧ (V : Set O) ⊆ W := by
  rw [xi_eq_two_iff_res]
  refine forall_congr' fun O => forall_congr' fun hO => forall_congr' fun hOc => ?_
  have := TDLC.of_isOpen hO
  constructor
  · intro h W hW
    obtain ⟨U, hU, hUc, hUW⟩ := exists_compactOpen hW
    obtain ⟨M, hMn, hM, hMU⟩ := exists_normal_le_mul_res hOc hU hUc
    have h1 : (M : Set O) ⊆ U := fun m hm => by
      obtain ⟨u, hu, r, hr, rfl⟩ := hMU m hm
      rw [h, Subgroup.mem_bot] at hr
      rw [hr, mul_one]; exact hu
    exact ⟨M, hMn, hM, hUc.of_isClosed_subset (M.isClosed_of_isOpen hM) h1, h1.trans hUW⟩
  · intro h
    refine eq_bot_iff.2 fun x hx => ?_
    by_contra hx1
    obtain ⟨V, hVn, hV, -, hVW⟩ := h {x}ᶜ (isOpen_compl_singleton.mem_nhds fun h => hx1 h.symm)
    exact hVW (mem_res.1 hx V hVn hV) rfl

/-! ### The dichotomy for topologically characteristically simple groups -/

/-- A topological group is topologically characteristically simple if it has no closed subgroups that are
invariant under all automorphisms of the topological group, other than the trivial subgroup and the whole
group. -/
def TopCharSimple (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ N : Subgroup G, IsClosed (N : Set G) → (∀ e : G ≃ₜ* G, N.map e.toMulEquiv.toMonoidHom = N) →
    N = ⊥ ∨ N = ⊤

/-- Conjugation as an automorphism of a topological group. -/
def conjHomeo [IsTopologicalGroup G] (g : G) : G ≃ₜ* G :=
  { MulAut.conj g with
    continuous_toFun := by
      change Continuous fun x => g * x * g⁻¹
      fun_prop
    continuous_invFun := by
      change Continuous fun x => g⁻¹ * x * g
      fun_prop }

theorem topCharSimple_of_simple [IsTopologicalGroup G] (h : TopologicallySimple G) :
    TopCharSimple G := by
  refine fun N hN hc => h.2 N ⟨fun n hn g => ?_⟩ hN
  rw [← hc (conjHomeo g)]
  exact ⟨n, hn, rfl⟩

/-- `Res O` as a subgroup of `G`. -/
def resIn (O : Subgroup G) : Subgroup G := (Res O).map O.subtype

theorem mem_resIn {O : Subgroup G} {x : G} : x ∈ resIn O ↔ ∃ h : x ∈ O, ⟨x, h⟩ ∈ Res O := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, h'⟩
    exact ⟨_, h', rfl⟩

theorem resIn_mono {O P : Subgroup G} (h : O ≤ P) : resIn O ≤ resIn P := by
  intro x hx
  obtain ⟨h1, h2⟩ := mem_resIn.1 hx
  exact mem_resIn.2 ⟨h h1, res_map (ψ := Subgroup.inclusion h) (continuous_inclusion h) h2⟩

/-- If the groups `Res (O i)` have dense union and rank at most `α`, then every compactly generated open
subgroup has rank at most `α`. -/
theorem rankLE_of_dense [TDLCSC G] {O : ℕ → Subgroup G} (hO : ∀ i, IsOpen (O i : Set G))
    (hm : Monotone O) (hu : ∀ g, ∃ i, g ∈ O i) (hd : Dense (⋃ i, (resIn (O i) : Set G)))
    {α : Ordinal.{u}} (h : ∀ i, RankLE α (Res (O i))) {P : Subgroup G} (hP : CG P) : RankLE α P := by
  by_cases hG : Subsingleton G
  · exact .of_subsingleton (h 0).one_le
  rw [not_subsingleton_iff_nontrivial] at hG
  obtain ⟨V, hV, hVc, -⟩ := exists_compactOpen (Filter.univ_mem : univ ∈ 𝓝 (1 : G))
  obtain ⟨C, hC, hCP⟩ := hP.exists_subset
  have hKm : Monotone fun i => resIn (O i) := fun i j hij => resIn_mono (hm hij)
  -- `C ⊆ Res (O i) V` for some `i`
  obtain ⟨i₀, hi₀⟩ : ∃ i, C ⊆ (resIn (O i) : Set G) * (V : Set G) := by
    refine hC.elim_directed_cover (fun i => (resIn (O i) : Set G) * (V : Set G))
      (fun i => hV.mul_left) (fun x _ => ?_)
      (Monotone.directed_le fun i j hij => mul_subset_mul_right (hKm hij))
    have h1 : (fun y => y⁻¹ * x) ⁻¹' (V : Set G) ∈ 𝓝 x :=
      (hV.preimage (by fun_prop)).mem_nhds (by simp [V.one_mem])
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 (hd x) _ h1
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
    exact mem_iUnion.2 ⟨i, y, hi, y⁻¹ * x, hy, by simp⟩
  obtain ⟨i₁, hi₁⟩ := hVc.elim_directed_cover (fun i => (O i : Set G)) hO
    (fun x _ => mem_iUnion.2 (hu x)) hm.directed_le
  obtain ⟨i₂, y, hy, hy1⟩ : ∃ i, ∃ y ∈ resIn (O i), y ≠ 1 := by
    obtain ⟨a, ha⟩ := exists_ne (1 : G)
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 (hd a) _ (isOpen_compl_singleton.mem_nhds ha)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
    exact ⟨i, y, hi, hy⟩
  obtain ⟨j, hj₀, hj₁, hj₂⟩ : ∃ j, i₀ ≤ j ∧ i₁ ≤ j ∧ i₂ ≤ j :=
    ⟨max i₀ (max i₁ i₂), by omega, by omega, by omega⟩
  have := TDLCSC.of_isOpen (hO j)
  have hVj : V ≤ O j := hi₁.trans (hm hj₁)
  let V' : Subgroup (O j) := V.subgroupOf (O j)
  have hV' : IsOpen (V' : Set (O j)) := hV.preimage continuous_subtype_val
  have hV'c : IsCompact (V' : Set (O j)) := by
    refine IsInducing.subtypeVal.isCompact_preimage' hVc ?_
    rw [Subtype.range_coe]; exact hVj
  let M : Subgroup (O j) := Res (O j) ⊔ V'
  have hM : IsOpen (M : Set (O j)) := Subgroup.isOpen_mono le_sup_right hV'
  have := TDLCSC.of_isOpen hM
  let R : Subgroup M := (Res (O j)).subgroupOf M
  have hRn : R.Normal := Subgroup.normal_subgroupOf
  have : Nontrivial R := by
    obtain ⟨h1, h2⟩ := mem_resIn.1 (hKm hj₂ hy)
    refine ⟨⟨⟨⟨y, h1⟩, le_sup_left (a := Res (O j)) h2⟩, h2⟩, 1, fun h => hy1 ?_⟩
    exact congrArg (fun z : R => ((z : M) : O j).1) h
  have hMr : RankLE α M := by
    refine RankLE.of_cocompact hRn (res_closed.preimage continuous_subtype_val)
      (U := V'.subgroupOf M) (hV'.preimage continuous_subtype_val) ?_ (fun g => ?_) ?_
    · refine IsInducing.subtypeVal.isCompact_preimage' hV'c ?_
      rw [Subtype.range_coe]; exact le_sup_right (a := Res (O j))
    · obtain ⟨r, hr, v, hv, hrv⟩ := Subgroup.mem_sup_of_normal_left.1 g.2
      refine ⟨⟨r, le_sup_left (a := Res (O j)) hr⟩, hr, ?_⟩
      change r⁻¹ * g.1 ∈ V'
      rw [← hrv, inv_mul_cancel_left]; exact hv
    · refine (h j).of_injective ((M.subtype.comp R.subtype).codRestrict _ fun x => x.2) ?_ ?_
      · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      · intro x y hxy
        exact Subtype.ext (Subtype.ext (congrArg (fun z : Res (O j) => (z : O j)) hxy))
  have hPM : ∀ x ∈ P, ∃ h : x ∈ O j, (⟨x, h⟩ : O j) ∈ M := by
    have h1 : P ≤ M.map (O j).subtype := by
      rw [← hCP, Subgroup.closure_le]
      intro x hx
      obtain ⟨k, hk, v, hv, rfl⟩ := hi₀ hx
      obtain ⟨h1, h2⟩ := mem_resIn.1 (hKm hj₀ hk)
      exact ⟨⟨k, h1⟩ * ⟨v, hVj hv⟩, mul_mem (le_sup_left (a := Res (O j)) h2)
        (le_sup_right (a := Res (O j)) hv), rfl⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := h1 hx
    exact ⟨y.2, hy⟩
  have hPj : P ≤ O j := fun x hx => (hPM x hx).1
  refine hMr.of_injective ((Subgroup.inclusion hPj).codRestrict M fun x => (hPM x x.2).2)
    ((continuous_inclusion hPj).subtype_mk _) fun x y hxy => ?_
  exact Subtype.ext (congrArg (fun z : M => ((z : O j) : G)) hxy)

/-- (E4): a nontrivial topologically characteristically simple elementary group has rank 2 or `α + 1` for an
infinite countable limit ordinal `α`. -/
theorem fact_E4 [Nontrivial G] (hG : Elementary G) (hc : TopCharSimple G) :
    xi G = 2 ∨ ∃ α : Ordinal.{u}, Order.IsSuccLimit α ∧ ω ≤ α ∧ α < ω₁ ∧ xi G = α + 1 := by
  have := hG.tdlcsc
  have hr := hG.ranked
  obtain ⟨O, hO, hOc, hm, hu⟩ := exists_cg_sequence G
  have hx := xi_eq_iSup_add_one hr hO hOc hm hu
  set α := ⨆ i, xi (Res (O i)) with hα
  have hle : ∀ i, xi (Res (O i)) ≤ α := fun i => Ordinal.le_iSup (fun i => xi (Res (O i))) i
  have h1 : 1 ≤ α := ((hr.res (O := O 0)).rankLE_xi.one_le).trans (hle 0)
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with h0 | ⟨β, hβ⟩ | hl
  · rw [h0] at h1
    exact absurd h1 (by simp)
  · left
    -- the closure of the union of the groups `Res (O i)` is characteristic
    have hKm : Monotone fun i => resIn (O i) := fun i j hij => resIn_mono (hm hij)
    let R : Subgroup G := ⨆ i, resIn (O i)
    have hR : (R : Set G) = ⋃ i, (resIn (O i) : Set G) := Subgroup.coe_iSup_of_directed hKm.directed_le
    have hinv : ∀ e : G ≃ₜ* G, R ≤ R.comap e.toMulEquiv.toMonoidHom := by
      intro e
      refine iSup_le fun i => ?_
      rintro _ ⟨x, hx, rfl⟩
      let ψ : O i →* G := e.toMulEquiv.toMonoidHom.comp (O i).subtype
      have hψ : Continuous ψ := e.continuous_toFun.comp continuous_subtype_val
      obtain ⟨j, hj⟩ := CG.exists_le_of_directed hO hm.directed_le hu
        ((hOc i).of_surjective ψ.rangeRestrict (hψ.subtype_mk _) ψ.rangeRestrict_surjective)
      let ψ' : O i →* O j := ψ.codRestrict (O j) fun x => hj ⟨x, rfl⟩
      exact Subgroup.mem_iSup_of_mem j ⟨ψ' x, res_map (hψ.subtype_mk _) hx, rfl⟩
    have hcl : ∀ e : G ≃ₜ* G, R.topologicalClosure ≤
        R.topologicalClosure.comap e.toMulEquiv.toMonoidHom := fun e =>
      Subgroup.topologicalClosure_minimal _ ((hinv e).trans
        (Subgroup.comap_mono (Subgroup.le_topologicalClosure _)))
        ((Subgroup.isClosed_topologicalClosure _).preimage e.continuous_toFun)
    rcases hc R.topologicalClosure (Subgroup.isClosed_topologicalClosure _) (fun e => by
      refine le_antisymm (Subgroup.map_le_iff_le_comap.2 (hcl e)) fun x hx => ?_
      exact ⟨e.symm x, hcl e.symm hx, e.apply_symm_apply x⟩) with h | h
    · -- all `Res (O i)` are trivial
      have h2 : ∀ i, xi (Res (O i)) = 1 := fun i => by
        have : Subsingleton (Res (O i)) := by
          refine ⟨fun x y => ?_⟩
          have key : ∀ x : Res (O i), x.1.1 = 1 := fun x => by
            rw [← Subgroup.mem_bot, ← h]
            exact Subgroup.le_topologicalClosure _ (Subgroup.mem_iSup_of_mem i ⟨x.1, x.2, rfl⟩)
          exact Subtype.ext (Subtype.ext ((key x).trans (key y).symm))
        exact xi_of_subsingleton
      rw [hx, hα]
      simp only [h2, ciSup_const]
      exact one_add_one_eq_two
    · have hd : Dense (⋃ i, (resIn (O i) : Set G)) := by
        rw [← hR, dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, h, Subgroup.coe_top]
      have h3 : ∀ i, RankLE α (Res (O i)) := fun i => hr.res.rankLE_xi.mono (hle i)
      by_cases hβ1 : 1 ≤ β
      · -- then all `Res (O i)` have rank at most `β`
        refine absurd ((Ordinal.iSup_le fun i => ?_ : α ≤ β)) (not_le.2 ?_)
        · have h4 := rankLE_of_dense hO hm hu hd h3 (hOc i)
          have := TDLC.of_isOpen (hO i)
          refine xi_le_of ?_
          by_cases hn : Nontrivial (O i)
          · obtain ⟨γ, hγ, h5⟩ := (rankLE_iff.1 h4).2 hn
            rw [← hβ, Order.lt_succ_iff] at hγ
            exact (rankLE_res_of_top (h5 ⊤ isOpen_univ (cg_top (hOc i)))).mono hγ
          · rw [not_nontrivial_iff_subsingleton] at hn
            exact .of_subsingleton hβ1
        · exact (Order.lt_succ β).trans_eq hβ
      · rw [Order.one_le_iff_pos, not_lt, nonpos_iff_eq_zero] at hβ1
        rw [hx, ← hβ, hβ1]
        simpa using one_add_one_eq_two
  · refine .inr ⟨α, hl, Ordinal.omega0_le_of_isSuccLimit hl, ?_, hx⟩
    refine lt_of_le_of_lt ?_ (xi_lt_omega_one hr)
    rw [hx]
    exact le_self_add

/-- A nontrivial topologically characteristically simple elementary group of rank at least 3 has rank at least
`ω + 1`. -/
theorem omega_add_one_le [Nontrivial G] (hG : Elementary G) (hc : TopCharSimple G) (h : 3 ≤ xi G) :
    ω + 1 ≤ xi G := by
  rcases fact_E4 hG hc with h2 | ⟨α, -, hα, -, h2⟩
  · rw [h2] at h
    exact absurd h (not_le.2 (by rw [← two_add_one_eq_three]; exact lt_add_one 2))
  · rw [h2]
    gcongr

/-! ### Compactly generated simple groups -/

/-- Remark 2: a compactly generated topologically simple elementary group is discrete. -/
theorem discrete_of_cg (hG : Elementary G) (hs : TopologicallySimple G) (hc : CG G) :
    DiscreteTopology G := by
  have := hG.tdlcsc
  have := hs.1
  have hr := hG.ranked
  have hres : Res G = ⊥ := by
    refine (hs.2 _ res_normal res_closed).resolve_right fun h => ?_
    have h1 := xi_res_lt hr (O := ⊤) isOpen_univ (cg_top hc)
    have h2 : xi (Res G) ≤ xi (Res (⊤ : Subgroup G)) := xi_le_of (rankLE_res_of_top hr.res.rankLE_xi)
    refine absurd (xi_le_of ((hr.of_injective (Res G).subtype continuous_subtype_val
      Subtype.val_injective).rankLE_xi.of_injective ((MonoidHom.id G).codRestrict (Res G) fun x =>
        h ▸ Subgroup.mem_top x) (continuous_id.subtype_mk _) fun x y hxy => ?_))
      (not_le.2 (h2.trans_lt h1))
    exact congrArg (fun z : Res G => (z : G)) hxy
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  obtain ⟨U, hU, hUc, hUa⟩ := exists_compactOpen (isOpen_compl_singleton.mem_nhds ha.symm)
  obtain ⟨M, hMn, hM, hMU⟩ := exists_normal_le_mul_res hc hU hUc
  rcases hs.2 M hMn (M.isClosed_of_isOpen hM) with h | h
  · rw [h, Subgroup.coe_bot] at hM
    exact discreteTopology_of_isOpen_singleton_one hM
  · obtain ⟨u, hu, r, h1, h2⟩ := hMU a (h ▸ Subgroup.mem_top a)
    rw [hres, Subgroup.mem_bot] at h1
    rw [h1, mul_one] at h2
    exact absurd h2.symm (hUa hu)

/-- Remark 2: a topologically simple elementary group of rank greater than 2 is not compactly generated. -/
theorem not_cg_of_two_lt (hG : Elementary G) (hs : TopologicallySimple G) (h : 2 < xi G) : ¬ CG G := by
  intro hc
  have := discrete_of_cg hG hs hc
  exact absurd (xi_le_of (rankLE_two fun _ _ _ => res_eq_bot_of_discrete)) (not_le.2 h)

/-! ### The lamplighter group -/

/-- The compact group `(ℤ/2)^ℤ`. -/
abbrev LampB : Type := ℤ → Multiplicative (ZMod 2)

/-- The shift of the coordinates. -/
def lampShift : Multiplicative ℤ →* MulAut LampB where
  toFun n :=
    { toFun := fun b k => b (k - n.toAdd)
      invFun := fun b k => b (k + n.toAdd)
      left_inv := fun b => by ext; simp
      right_inv := fun b => by ext; simp
      map_mul' := fun _ _ => rfl }
  map_one' := by
    refine MulEquiv.ext fun b => funext fun k => ?_
    change b (k - 0) = b k
    rw [sub_zero]
  map_mul' m n := by
    refine MulEquiv.ext fun b => funext fun k => ?_
    change b (k - (m.toAdd + n.toAdd)) = b (k - m.toAdd - n.toAdd)
    rw [sub_sub]

/-- The group `(ℤ/2)^ℤ ⋊ ℤ`. -/
abbrev Lamp : Type := LampB ⋊[lampShift] Multiplicative ℤ

instance : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
instance : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩

theorem lamp_action : Continuous fun p : Multiplicative ℤ × LampB => lampShift p.1 p.2 :=
  continuous_prod_of_discrete_left.2 fun n => continuous_pi fun k =>
    (continuous_apply (k - n.toAdd) : Continuous fun b : LampB => b (k - n.toAdd))

instance : IsTopologicalGroup Lamp := isTopologicalGroup_semidirect lamp_action

theorem elementary_lamp : Elementary Lamp := by
  have : TDLCSC LampB := { }
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  exact elementary_semidirect_discrete (.profinite LampB) lamp_action

theorem cg_lamp : CG Lamp := by
  refine ⟨range SemidirectProduct.inl ∪ {SemidirectProduct.inr (Multiplicative.ofAdd 1)},
    (isCompact_range continuous_inl).union isCompact_singleton, eq_top_iff.2 fun x _ => ?_⟩
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  refine mul_mem (Subgroup.subset_closure (.inl ⟨_, rfl⟩)) ?_
  have h1 : x.right = Multiplicative.ofAdd (1 : ℤ) ^ x.right.toAdd := by
    rw [← ofAdd_zsmul]; simp
  rw [h1, map_zpow]
  exact zpow_mem (Subgroup.subset_closure (.inr rfl)) _

/-- The group `(ℤ/2)^ℤ ⋊ ℤ` has rank at least 3. -/
theorem three_le_xi_lamp : 3 ≤ xi Lamp := by
  classical
  have := elementary_lamp.tdlcsc
  have : Nontrivial Lamp :=
    ⟨SemidirectProduct.inr (Multiplicative.ofAdd 1), 1, fun h =>
      absurd (congrArg (fun x : Lamp => x.right.toAdd) h) one_ne_zero⟩
  have h2 := two_le_xi elementary_lamp.ranked
  rw [← two_add_one_eq_three]
  refine Order.add_one_le_of_lt (lt_of_le_of_ne h2 fun h => ?_)
  let W : Set Lamp := {x | x.left 0 = 1}
  have hW : IsOpen W := by
    have h1 : Continuous fun x : Lamp => x.left 0 := (continuous_apply 0).comp continuous_left
    exact (isOpen_discrete {(1 : Multiplicative (ZMod 2))}).preimage h1
  obtain ⟨V, hVn, hV, -, hVW⟩ := fact_E3.1 h.symm ⊤ isOpen_univ
    (cg_top cg_lamp) (Subtype.val ⁻¹' W)
    ((hW.preimage continuous_subtype_val).mem_nhds rfl)
  -- `V` contains the elements of the base group that vanish on a finite set
  have h3 : (fun b : LampB => toTop Lamp (SemidirectProduct.inl b)) ⁻¹' V ∈ 𝓝 (1 : LampB) :=
    (hV.preimage (continuous_toTop.comp continuous_inl)).mem_nhds V.one_mem
  rw [nhds_pi, Filter.mem_pi] at h3
  obtain ⟨I, hI, t, ht, hIV⟩ := h3
  obtain ⟨n, hn⟩ := hI.infinite_compl.nonempty
  let c : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have h4 : toTop Lamp (SemidirectProduct.inl (Pi.mulSingle n c)) ∈ V := hIV fun k hk => by
    have hkn : k ≠ n := by
      rintro rfl
      exact hn hk
    rw [Pi.mulSingle_eq_of_ne hkn]
    exact mem_of_mem_nhds (ht k)
  have h5 := hVn.conj_mem _ h4 (toTop Lamp (SemidirectProduct.inr (Multiplicative.ofAdd (-n))))
  have h6 : (lampShift (Multiplicative.ofAdd (-n)) (Pi.mulSingle n c)) 0 = 1 := by
    have h7 : (SemidirectProduct.inr (Multiplicative.ofAdd (-n)) * SemidirectProduct.inl
        (Pi.mulSingle n c) * (SemidirectProduct.inr (Multiplicative.ofAdd (-n)))⁻¹ : Lamp) ∈ W :=
      hVW h5
    rw [← map_inv, ← SemidirectProduct.inl_aut] at h7
    exact h7
  change (Pi.mulSingle n c : LampB) (0 - -n) = 1 at h6
  rw [zero_sub, neg_neg, Pi.mulSingle_eq_same] at h6
  exact absurd h6 (by decide)

end SimpleElementaryGroupsRank
