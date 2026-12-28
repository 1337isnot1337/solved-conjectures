import Conjectures.JustInfiniteDenseNormalSubgroup.Limit
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

/-!
# A hereditarily just infinite profinite group with a proper dense normal subgroup

Caprace and Monod ask in Problem 3.2 of their list (arXiv:1801.05187) whether a hereditarily just
infinite profinite group can have a proper dense normal subgroup.  The group `ℤ_p` with the subgroup
`ℤ` is a trivial example (`padicInt_example`).  The main theorem
`exists_hereditarilyJustInfinite_dense_normal` gives an example that is not virtually abelian.

The group is the inverse limit `Lim` of the finite soluble groups built in the submodules.
-/

namespace JustInfiniteDenseNormalSubgroup

/-! ### Definitions -/

/-- A topological group is just infinite if it is infinite and all its nontrivial closed normal
subgroups are open. -/
def JustInfinite (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  Infinite G ∧ ∀ M : Subgroup G, M.Normal → IsClosed (M : Set G) → M ≠ ⊥ → IsOpen (M : Set G)

/-- A topological group is hereditarily just infinite if all its open subgroups are just
infinite. -/
def HereditarilyJustInfinite (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ O : Subgroup G, IsOpen (O : Set G) → JustInfinite O

/-- A group is virtually abelian if it has an abelian subgroup of finite index. -/
def VirtuallyAbelian (G : Type*) [Group G] : Prop :=
  ∃ A : Subgroup G, A.FiniteIndex ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a

/-- A profinite group is prosoluble if its quotients by open normal subgroups are soluble. -/
def Prosoluble (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ N : Subgroup G, ∀ _ : N.Normal, IsOpen (N : Set G) → Group.IsSolvable (G ⧸ N)

/-! ### General facts -/

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A criterion that avoids subgroups of subgroups. -/
theorem hereditarilyJustInfinite_of [CompactSpace G] [Infinite G]
    (h : ∀ O M : Subgroup G, IsOpen (O : Set G) → IsClosed (M : Set G) → M ≠ ⊥ → M ≤ O →
      (∀ o ∈ O, ∀ m ∈ M, o * m * o⁻¹ ∈ M) → IsOpen (M : Set G)) :
    HereditarilyJustInfinite G := by
  intro O hO
  refine ⟨?_, fun M hM hMc hM1 => ?_⟩
  · by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Finite (G ⧸ O) := O.quotient_finite_of_isOpen hO
    exact not_finite_iff_infinite.mpr ‹Infinite G› (Finite.of_equiv _
      (Subgroup.groupEquivQuotientProdSubgroup (s := O)).symm)
  · have hOc : IsClosed (O : Set G) := O.isClosed_of_isOpen hO
    have h1 : IsOpen ((M.map O.subtype : Subgroup G) : Set G) := by
      refine h O _ hO ?_ ?_ ?_ ?_
      · rw [Subgroup.coe_map]
        exact hOc.isClosedMap_subtype_val _ hMc
      · rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ O.subtype_injective]
      · rintro _ ⟨x, -, rfl⟩
        exact x.2
      · rintro o ho _ ⟨x, hx, rfl⟩
        exact ⟨⟨o, ho⟩ * x * ⟨o, ho⟩⁻¹, hM.conj_mem x hx _, rfl⟩
    have h2 : (M : Set O) = Subtype.val ⁻¹' ((M.map O.subtype : Subgroup G) : Set G) := by
      rw [Subgroup.coe_map]
      exact (Set.preimage_image_eq _ Subtype.val_injective).symm
    rw [h2]
    exact h1.preimage continuous_subtype_val

omit [IsTopologicalGroup G] in
theorem HereditarilyJustInfinite.justInfinite (h : HereditarilyJustInfinite G) :
    JustInfinite G := by
  obtain ⟨h1, h2⟩ := h ⊤ isOpen_univ
  refine ⟨Infinite.of_injective _ (⊤ : Subgroup G).subtype_injective, fun M hM hMc hM1 => ?_⟩
  have h3 := h2 (M.subgroupOf ⊤) (hM.subgroupOf ⊤) (hMc.preimage continuous_subtype_val)
    fun h => hM1 (by rwa [Subgroup.subgroupOf_eq_bot, disjoint_top] at h)
  have h4 := (isOpen_univ (X := G)).isOpenMap_subtype_val _ h3
  convert h4 using 1
  ext x
  exact ⟨fun hx => ⟨⟨x, trivial⟩, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩

/-- Section 4, first paragraph: a compact just infinite group has, for every `g ≠ 1`, a finite
subset that contains `g` and has a dense normal closure. -/
theorem JustInfinite.exists_finite_dense [CompactSpace G] (h : JustInfinite G) {g : G}
    (hg : g ≠ 1) : ∃ E : Set G, E.Finite ∧ g ∈ E ∧
      Dense (Subgroup.normalClosure E : Set G) := by
  let M := (Subgroup.normalClosure {g}).topologicalClosure
  have hgM : g ∈ M := Subgroup.le_topologicalClosure _
    (Subgroup.subset_normalClosure (Set.mem_singleton g))
  have hMn : M.Normal := Subgroup.is_normal_topologicalClosure _
  have hMo : IsOpen (M : Set G) := h.2 M hMn (Subgroup.isClosed_topologicalClosure _)
    fun h0 => hg (by rwa [h0, Subgroup.mem_bot] at hgM)
  have : Finite (G ⧸ M) := M.quotient_finite_of_isOpen hMo
  let E : Set G := insert g (Set.range (Quotient.out : G ⧸ M → G))
  refine ⟨E, (Set.finite_range _).insert g, Set.mem_insert _ _, ?_⟩
  have hME : M ≤ (Subgroup.normalClosure E).topologicalClosure :=
    Subgroup.topologicalClosure_mono (Subgroup.normalClosure_mono (by simp [E]))
  intro x
  change x ∈ (Subgroup.normalClosure E).topologicalClosure
  have h1 : (x : G ⧸ M).out⁻¹ * x ∈ M :=
    QuotientGroup.eq.mp (Quotient.out_eq (x : G ⧸ M))
  have h2 : (x : G ⧸ M).out ∈ (Subgroup.normalClosure E).topologicalClosure :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Or.inr ⟨_, rfl⟩))
  simpa using mul_mem h2 (hME h1)

/-- The first remark of Section 5: a proper dense subgroup of a just infinite group contains no
nontrivial closed normal subgroup. -/
theorem JustInfinite.eq_bot_of_le_dense (h : JustInfinite G) {N : Subgroup G}
    (hN : Dense (N : Set G)) (hN1 : N ≠ ⊤) {M : Subgroup G} (hM : M.Normal)
    (hMc : IsClosed (M : Set G)) (hMN : M ≤ N) : M = ⊥ := by
  by_contra hM1
  have h1 : IsClosed (N : Set G) :=
    N.isClosed_of_isOpen (Subgroup.isOpen_mono hMN (h.2 M hM hMc hM1))
  exact hN1 (SetLike.coe_injective (h1.closure_eq.symm.trans hN.closure_eq))

end General

/-! ### The example -/

theorem not_virtuallyAbelian_Lim : ¬ VirtuallyAbelian Lim := by
  rintro ⟨A, hA, hcomm⟩
  have : IsMulCommutative A := ⟨⟨fun a b => Subtype.ext (hcomm a a.2 b b.2)⟩⟩
  have hcl := A.isMulCommutative_topologicalClosure
  have hle : A ≤ A.topologicalClosure := A.le_topologicalClosure
  have : A.topologicalClosure.FiniteIndex := Subgroup.finiteIndex_of_le hle
  obtain ⟨n, hn⟩ := exists_K_subset
    (A.topologicalClosure.isOpen_of_isClosed_of_finiteIndex A.isClosed_topologicalClosure)
    (one_mem A.topologicalClosure)
  obtain ⟨a, ha, b, hb, hab⟩ := K_noncomm n
  exact hab (congrArg Subtype.val
    (hcl.is_comm.comm (⟨a, hn ha⟩ : A.topologicalClosure) ⟨b, hn hb⟩))

instance : Infinite Lim := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  exact not_virtuallyAbelian_Lim ⟨⊥, inferInstance, by simp⟩

theorem hereditarilyJustInfinite_Lim : HereditarilyJustInfinite Lim :=
  hereditarilyJustInfinite_of fun O M hO hM hM1 _ hOM => by
    obtain ⟨n, hn⟩ := exists_K_le O M hO hM hM1 hOM
    exact Subgroup.isOpen_mono hn (isOpen_K n)

theorem prosoluble_Lim : Prosoluble Lim := by
  intro N hN hNo
  obtain ⟨n, hn⟩ := exists_K_subset hNo N.one_mem
  have := stage_solvable n
  have : Group.IsSolvable (Lim ⧸ (pr n).ker) :=
    Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective (pr n))
  refine Group.isSolvable_of_surjective
    (f := QuotientGroup.map (pr n).ker N (MonoidHom.id _) hn) ?_
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨g, rfl⟩

/-- **Main theorem.**  There is a hereditarily just infinite profinite group `G` that is not
virtually abelian and has a proper dense normal subgroup `N`.  The group `G` is prosoluble and
countably based, and `N` is the normal closure of a finite set. -/
theorem exists_hereditarilyJustInfinite_dense_normal :
    ∃ G : ProfiniteGrp.{0}, HereditarilyJustInfinite G ∧ ¬ VirtuallyAbelian G ∧
      Prosoluble G ∧ SecondCountableTopology G ∧
      ∃ N : Subgroup G, N.Normal ∧ Dense (N : Set G) ∧ N ≠ ⊤ ∧
        ∃ E : Set G, E.Finite ∧ N = Subgroup.normalClosure E := by
  refine ⟨ProfiniteGrp.of Lim, hereditarilyJustInfinite_Lim, not_virtuallyAbelian_Lim,
    prosoluble_Lim, inferInstanceAs (SecondCountableTopology Lim), ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : Lim)
  obtain ⟨E, hE, -, hd⟩ := hereditarilyJustInfinite_Lim.justInfinite.exists_finite_dense hg
  exact ⟨Subgroup.normalClosure E, Subgroup.normalClosure_normal, hd, normalClosure_ne_top E hE,
    E, hE, rfl⟩

/-- A stronger form of the main theorem.  In addition, every nontrivial element of `G` lies in a
proper dense normal subgroup that is the normal closure of a finite set, the normal closure of
every finite set is proper, and `G` is not finitely generated as a profinite group.  The written
proof gets the last property from a theorem of Nikolov and Segal; here it follows from Lemma 1. -/
theorem exists_hereditarilyJustInfinite_strong :
    ∃ G : ProfiniteGrp.{0}, HereditarilyJustInfinite G ∧ ¬ VirtuallyAbelian G ∧
      Prosoluble G ∧ SecondCountableTopology G ∧
      (∀ g : G, g ≠ 1 → ∃ E : Set G, E.Finite ∧ g ∈ E ∧
        Dense (Subgroup.normalClosure E : Set G) ∧ Subgroup.normalClosure E ≠ ⊤) ∧
      (∀ E : Set G, E.Finite → Subgroup.normalClosure E ≠ ⊤) ∧
      ∀ E : Set G, E.Finite → ¬ Dense (Subgroup.closure E : Set G) := by
  refine ⟨ProfiniteGrp.of Lim, hereditarilyJustInfinite_Lim, not_virtuallyAbelian_Lim,
    prosoluble_Lim, inferInstanceAs (SecondCountableTopology Lim), fun g hg => ?_,
    normalClosure_ne_top, fun E hE hd => ?_⟩
  · obtain ⟨E, hE, hgE, hd⟩ :=
      hereditarilyJustInfinite_Lim.justInfinite.exists_finite_dense (G := Lim) hg
    exact ⟨E, hE, hgE, hd, normalClosure_ne_top E hE⟩
  · refine topologicalClosure_closure_ne_top E hE (SetLike.coe_injective ?_)
    exact Dense.closure_eq hd

/-! ### The trivial example -/

/-- The trivial example from the introduction: `ℤ_p` is hereditarily just infinite, and the
integers form a proper dense normal subgroup. -/
theorem padicInt_example (p : ℕ) [Fact p.Prime] :
    HereditarilyJustInfinite (Multiplicative ℤ_[p]) ∧
      ∃ N : Subgroup (Multiplicative ℤ_[p]),
        (N : Set (Multiplicative ℤ_[p])) = Set.range (fun n : ℤ => .ofAdd (n : ℤ_[p])) ∧
        N.Normal ∧ Dense (N : Set (Multiplicative ℤ_[p])) ∧ N ≠ ⊤ := by
  have hZ : DenseRange ((↑) : ℤ → ℤ_[p]) := PadicInt.denseRange_intCast
  constructor
  · have : CompactSpace (Multiplicative ℤ_[p]) := inferInstanceAs (CompactSpace ℤ_[p])
    have : Infinite (Multiplicative ℤ_[p]) :=
      Infinite.of_injective (fun n : ℤ => Multiplicative.ofAdd (n : ℤ_[p]))
        fun a b h => Int.cast_injective (α := ℤ_[p]) h
    refine hereditarilyJustInfinite_of fun O M _ hMc hM1 _ _ => ?_
    obtain ⟨x, hx, hx1⟩ := (Subgroup.ne_bot_iff_exists_ne_one.mp hM1).elim
      fun a ha => (⟨a.1, a.2, fun h => ha (Subtype.ext h)⟩ : ∃ d ∈ M, d ≠ 1)
    have hmul : ∀ z : ℤ_[p], Multiplicative.ofAdd (z * x.toAdd) ∈ M := by
      have hc : IsClosed {z : ℤ_[p] | Multiplicative.ofAdd (z * x.toAdd) ∈ M} :=
        hMc.preimage (continuous_ofAdd.comp (continuous_id.mul continuous_const))
      intro z
      refine hZ.induction_on (p := fun z => Multiplicative.ofAdd (z * x.toAdd) ∈ M) z hc fun n => ?_
      rw [← zsmul_eq_mul, ofAdd_zsmul]
      exact zpow_mem hx n
    refine Subgroup.isOpen_of_mem_nhds M (g := 1) ?_
    have hx0 : 0 < ‖x.toAdd‖ := norm_pos_iff.mpr hx1
    have hball : {y : Multiplicative ℤ_[p] | ‖y.toAdd‖ < ‖x.toAdd‖} ∈ nhds 1 := by
      refine IsOpen.mem_nhds ?_ (by simpa using hx0)
      exact isOpen_lt (continuous_norm.comp continuous_toAdd) continuous_const
    refine Filter.mem_of_superset hball fun y hy => ?_
    have hx2 : (x.toAdd : ℚ_[p]) ≠ 0 := fun h => hx1 (Subtype.ext h)
    let z : ℤ_[p] := ⟨(y.toAdd : ℚ_[p]) / x.toAdd, by
      change ‖(y.toAdd : ℚ_[p]) / x.toAdd‖ ≤ 1
      rw [norm_div]
      exact div_le_one_of_le₀ (le_of_lt hy) (norm_nonneg _)⟩
    have hz : z * x.toAdd = y.toAdd := Subtype.ext (div_mul_cancel₀ _ hx2)
    have := hmul z
    rwa [hz] at this
  · let f : Multiplicative ℤ →* Multiplicative ℤ_[p] :=
      AddMonoidHom.toMultiplicative (Int.castAddHom ℤ_[p])
    refine ⟨f.range, rfl, inferInstance, hZ, fun htop => ?_⟩
    have hu : IsUnit (1 - (-(p : ℤ_[p]))) :=
      IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (by
        rw [PadicInt.mem_nonunits, norm_neg]
        exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd (p : ℤ)).mpr dvd_rfl)
    obtain ⟨u, hu⟩ := hu
    obtain ⟨n, hn⟩ : Multiplicative.ofAdd ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ∈ f.range := by
      rw [htop]
      exact Subgroup.mem_top _
    have h1 : ((n.toAdd : ℤ) : ℤ_[p]) = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := hn
    have h2 : ((1 + p : ℤ) : ℤ_[p]) * (n.toAdd : ℤ) = 1 := by
      rw [h1, show ((1 + p : ℤ) : ℤ_[p]) = u by rw [hu]; push_cast; ring, Units.mul_inv]
    have h3 : (1 + p : ℤ) * n.toAdd = 1 := by exact_mod_cast h2
    have h4 := Int.le_of_dvd one_pos (Dvd.intro _ h3)
    have h5 := (Fact.out : p.Prime).pos
    omega

/-- The main theorem together with the first remark of Section 5: the proper dense normal subgroup
`N` contains no nontrivial closed normal subgroup of `G`, and it is not closed. -/
theorem exists_hereditarilyJustInfinite_dense_normal_core :
    ∃ G : ProfiniteGrp.{0}, HereditarilyJustInfinite G ∧ ¬ VirtuallyAbelian G ∧
      ∃ N : Subgroup G, N.Normal ∧ Dense (N : Set G) ∧ N ≠ ⊤ ∧ ¬ IsClosed (N : Set G) ∧
        ∀ M : Subgroup G, M.Normal → IsClosed (M : Set G) → M ≤ N → M = ⊥ := by
  obtain ⟨G, hG, hV, -, -, N, hN, hd, hN1, -⟩ := exists_hereditarilyJustInfinite_dense_normal
  exact ⟨G, hG, hV, N, hN, hd, hN1,
    fun hc => hN1 (SetLike.coe_injective (hc.closure_eq.symm.trans hd.closure_eq)),
    fun M hM hMc hMN => hG.justInfinite.eq_bot_of_le_dense hd hN1 hM hMc hMN⟩

end JustInfiniteDenseNormalSubgroup
