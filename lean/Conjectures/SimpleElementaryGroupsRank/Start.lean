import Conjectures.AmenableNonElementaryGroup.Glue
import Conjectures.SimpleElementaryGroupsRank.Semidirect
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# A starting group

`Admissible H` is the notion of Section 1 of the written proof.  `lemma_1`: every elementary group is a
quotient of a closed subgroup of an admissible group.
-/

namespace SimpleElementaryGroupsRank

open Topology AmenableNonElementaryGroup Equiv

universe u

/-- A nontrivial elementary group is admissible if it is topologically perfect and acts faithfully and
transitively on some countable set with open point stabilisers. -/
structure Admissible (H : Type u) [Group H] [TopologicalSpace H] : Prop where
  elementary : Elementary H
  nontrivial : Nontrivial H
  perfect : TopPerfect H
  action : ∃ (Z : Type u) (_ : MulAction H Z), Countable Z ∧ FaithfulSMul H Z ∧
    MulAction.IsPretransitive H Z ∧ ∀ z : Z, IsOpen (MulAction.stabilizer H z : Set H)

section Quot

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The largest commutative Hausdorff quotient. -/
abbrev AbQ : Type _ := G ⧸ clComm G

instance : CommGroup (AbQ G) where
  mul_comm := by
    intro a b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have := commutator_mem_clComm y⁻¹ x⁻¹
    simpa [mul_assoc] using this

end Quot

theorem ranked_pi {G : Type u} [Group G] [TopologicalSpace G] [TDLC G] (h : Ranked G) :
    ∀ n : ℕ, Ranked (Fin n → G)
  | 0 => ⟨1, RankLE.of_subsingleton le_rfl⟩
  | n + 1 => by
    have : TDLC (Fin (n + 1) → G) := { }
    refine .of_ker (Pi.evalMonoidHom (fun _ => G) 0) (continuous_apply _) h ?_
    have : TDLC (Fin n → G) := { }
    refine (ranked_pi h n).of_injective ⟨⟨fun x i => x.1 i.succ, rfl⟩, fun _ _ => rfl⟩ ?_ ?_
    · exact continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val
    · intro x y hxy
      refine Subtype.ext (funext fun i => ?_)
      refine Fin.cases ?_ (fun i => congrFun hxy i) i
      exact (show x.1 0 = 1 from x.2).trans (show y.1 0 = 1 from y.2).symm

section Five

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The group `K` of all 5-tuples whose product lies in the closure of the commutator subgroup. -/
def five (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Subgroup (Fin 5 → G) :=
  MonoidHom.ker (⟨⟨fun g => ∏ i, (g i : AbQ G), by simp⟩,
    fun g h => by simp [Finset.prod_mul_distrib]⟩ : (Fin 5 → G) →* AbQ G)

theorem mem_five {g : Fin 5 → G} : g ∈ five G ↔ ∏ i, (g i : AbQ G) = 1 := Iff.rfl

theorem mem_five' {g : Fin 5 → G} : g ∈ five G ↔ g 0 * g 1 * g 2 * g 3 * g 4 ∈ clComm G := by
  rw [mem_five, Fin.prod_univ_five, ← QuotientGroup.eq_one_iff]
  rfl

theorem isClosed_five : IsClosed (five G : Set (Fin 5 → G)) := by
  have : (five G : Set (Fin 5 → G)) =
      (fun g => g 0 * g 1 * g 2 * g 3 * g 4) ⁻¹' (clComm G : Set G) := by
    ext g; exact mem_five'
  rw [this]
  exact isClosed_clComm.preimage (by fun_prop)

/-- `Alt(5)` permutes the coordinates of `K`. -/
def permFive (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    alternatingGroup (Fin 5) →* MulAut (five G) where
  toFun σ :=
    { toFun := fun k => ⟨fun i => k.1 (σ.1⁻¹ i), by
        rw [mem_five, Equiv.prod_comp (σ.1⁻¹) (fun i => (k.1 i : AbQ G))]
        exact k.2⟩
      invFun := fun k => ⟨fun i => k.1 (σ.1 i), by
        rw [mem_five, Equiv.prod_comp (σ.1) (fun i => (k.1 i : AbQ G))]
        exact k.2⟩
      left_inv := fun k => by ext i; simp
      right_inv := fun k => by ext i; simp
      map_mul' := fun _ _ => rfl }
  map_one' := by ext k i; simp
  map_mul' σ τ := by ext k i; simp [Equiv.Perm.mul_apply]

@[simp] theorem permFive_apply (σ : alternatingGroup (Fin 5)) (k : five G) (i : Fin 5) :
    (permFive G σ k).1 i = k.1 (σ.1⁻¹ i) := rfl

instance : TopologicalSpace (alternatingGroup (Fin 5)) := ⊥

instance : DiscreteTopology (alternatingGroup (Fin 5)) := ⟨rfl⟩

theorem continuous_permFive : Continuous fun p : alternatingGroup (Fin 5) × five G =>
    permFive G p.1 p.2 := by
  refine continuous_prod_of_discrete_left.2 fun σ => ?_
  have : Continuous fun k : five G => fun i => k.1 (σ.1⁻¹ i) :=
    continuous_pi fun i => Continuous.comp (g := fun f : Fin 5 → G => f (σ.1⁻¹ i))
      (continuous_apply _) continuous_subtype_val
  exact this.subtype_mk _

/-- The element with entry `a` at `i`, `a⁻¹` at `j`, and 1 elsewhere. -/
def pairAt (i j : Fin 5) (_ : i ≠ j) (a : G) : five G :=
  ⟨Pi.mulSingle i a * Pi.mulSingle j a⁻¹, by
    have key : ∀ (l : Fin 5) (b : G),
        ∏ m, ((Pi.mulSingle (M := fun _ => G) l b m : G) : AbQ G) = (b : AbQ G) := by
      intro l b
      rw [Finset.prod_eq_single l]
      · simp
      · intro m _ hm
        rw [Pi.mulSingle_eq_of_ne hm]; rfl
      · simp
    rw [mem_five]
    simp only [Pi.mul_apply, QuotientGroup.mk_mul, Finset.prod_mul_distrib, key]
    simp⟩

/-- `P = K ⋊ Alt(5)` is topologically perfect. -/
theorem topPerfect_five : TopPerfect (five G ⋊[permFive G] alternatingGroup (Fin 5)) := by
  have := isTopologicalGroup_semidirect (continuous_permFive (G := G))
  let P := five G ⋊[permFive G] alternatingGroup (Fin 5)
  let c : five G →* AbQ P := (QuotientGroup.mk' (clComm P)).comp SemidirectProduct.inl
  have hc : ∀ k, c k = 1 ↔ (SemidirectProduct.inl k : P) ∈ clComm P := fun k =>
    QuotientGroup.eq_one_iff _
  have hσ : ∀ (σ : alternatingGroup (Fin 5)) (k), c (permFive G σ k) = c k := by
    intro σ k
    change QuotientGroup.mk' (clComm P) (SemidirectProduct.inl (permFive G σ k)) = _
    rw [SemidirectProduct.inl_aut, map_mul, map_mul, mul_comm, ← mul_assoc, ← map_mul,
      map_inv, inv_mul_cancel, map_one, one_mul]
    rfl
  have hpair : ∀ (σ : alternatingGroup (Fin 5)) (i j i' j' : Fin 5) (h : i ≠ j) (h' : i' ≠ j')
      (a : G), σ.1 i = i' → σ.1 j = j' → permFive G σ (pairAt i j h a) = pairAt i' j' h' a := by
    rintro σ i j _ _ h h' a rfl rfl
    ext l
    simp only [permFive_apply, pairAt, Pi.mul_apply, Pi.mulSingle_apply, Equiv.Perm.inv_eq_iff_eq]
  have h12 : ∀ a, c (pairAt 1 2 (by decide) a) = 1 := by
    intro a
    have h1 : c (pairAt 0 2 (by decide) a) = c (pairAt 0 1 (by decide) a) := by
      rw [← hpair ⟨swap 1 2 * swap 3 4, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩ 0 1 0 2 (by decide) (by decide) a (by decide)
        (by decide), hσ]
    have h2 : pairAt 0 2 (by decide) a = pairAt 0 1 (by decide) a * pairAt 1 2 (by decide) a := by
      ext l
      fin_cases l <;> simp [pairAt]
    rw [h2, map_mul] at h1
    simpa using h1
  have h0 : ∀ (j : Fin 5) (hj : 0 ≠ j) a, c (pairAt 0 j hj a) = 1 := by
    intro j hj a
    obtain ⟨σ, h1, h2⟩ : ∃ σ : alternatingGroup (Fin 5), σ.1 1 = 0 ∧ σ.1 2 = j := by
      obtain ⟨σ, h, h'⟩ : ∃ σ : Perm (Fin 5), Perm.sign σ = 1 ∧ σ 1 = 0 ∧ σ 2 = j := by
        revert j
        decide +kernel
      exact ⟨⟨σ, Perm.mem_alternatingGroup.2 h⟩, h'⟩
    rw [← hpair σ 1 2 0 j (by decide) hj a h1 h2, hσ, h12]
  have hA : ∀ x ∈ clComm G, ∃ k : five G, k.1 = Pi.mulSingle 0 x ∧ c k = 1 := by
    let T : Subgroup G := (((clComm P).comap SemidirectProduct.inl).map (five G).subtype).comap
      (MonoidHom.mulSingle (fun _ : Fin 5 => G) 0)
    have hT : IsClosed (T : Set G) := by
      have h1 := isClosed_five.isClosedEmbedding_subtypeVal.isClosedMap _
        ((isClosed_clComm (G := P)).preimage continuous_inl)
      exact h1.preimage (continuous_mulSingle (A := fun _ : Fin 5 => G) 0)
    have h1 : clComm G ≤ T := by
      refine Subgroup.topologicalClosure_minimal _ ?_ hT
      rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      refine ⟨pairAt 0 1 (by decide) a * pairAt 0 2 (by decide) b *
        (pairAt 0 1 (by decide) a)⁻¹ * (pairAt 0 2 (by decide) b)⁻¹, ?_, ?_⟩
      · refine (hc _).1 ?_
        simp only [map_mul, map_inv, h0]
        simp
      · ext l
        fin_cases l <;> simp [pairAt, commutatorElement_def]
    intro x hx
    obtain ⟨k, hk, hkx⟩ := h1 hx
    exact ⟨k, hkx, (hc k).2 hk⟩
  have hK : ∀ k, c k = 1 := by
    intro k
    obtain ⟨m, hm, hm1⟩ := hA _ (mem_five'.1 k.2)
    have : k * pairAt 0 1 (by decide) (k.1 1) * pairAt 0 2 (by decide) (k.1 2) *
        pairAt 0 3 (by decide) (k.1 3) * pairAt 0 4 (by decide) (k.1 4) = m := by
      refine Subtype.ext ?_
      rw [hm]
      ext l
      fin_cases l <;> simp [pairAt]
    have := congrArg c this
    simpa only [map_mul, h0, mul_one, hm1] using this
  have : Group.IsPerfect (alternatingGroup (Fin 5)) :=
    ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  refine topPerfect_iff.2 (eq_top_iff.2 fun x _ => ?_)
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  exact Subgroup.mul_mem _ ((hc _).1 (hK _))
    (topPerfect_of_isPerfect.map_mem _ continuous_inr _)

end Five

section Finitary

variable {Z : Type*}

theorem perm_apply_inv (π : Perm Z) (z : Z) : π (π⁻¹ z) = z := π.apply_symm_apply z

theorem perm_inv_apply (π : Perm Z) (z : Z) : π⁻¹ (π z) = z := π.symm_apply_apply z

/-- The group generated by the subgroups `Alt(F)` for the 5-element subsets `F` of `Z`.  If `Z` has at least
5 points, this is the group of the finitary even permutations of `Z`. -/
noncomputable def finAlt (Z : Type*) : Subgroup (Perm Z) :=
  ⨆ ι : Fin 5 ↪ Z, (alternatingGroup (Fin 5)).map (Perm.viaEmbeddingHom ι)

theorem viaEmbedding_mem_finAlt (ι : Fin 5 ↪ Z) {σ : Perm (Fin 5)} (hσ : σ ∈ alternatingGroup (Fin 5)) :
    σ.viaEmbedding ι ∈ finAlt Z :=
  Subgroup.mem_iSup_of_mem ι ⟨σ, hσ, rfl⟩

theorem conj_viaEmbedding (π : Perm Z) (ι : Fin 5 ↪ Z) (σ : Perm (Fin 5)) :
    π * σ.viaEmbedding ι * π⁻¹ = σ.viaEmbedding (ι.trans π.toEmbedding) := by
  ext z
  by_cases h : ∃ i, ι i = π⁻¹ z
  · obtain ⟨i, hi⟩ := h
    have hz : z = ι.trans π.toEmbedding i := by
      change z = π (ι i)
      rw [hi, perm_apply_inv]
    conv_rhs => rw [hz, Perm.viaEmbedding_apply]
    rw [Perm.mul_apply, Perm.mul_apply, ← hi, Perm.viaEmbedding_apply]
    rfl
  · rw [Perm.mul_apply, Perm.mul_apply, Perm.viaEmbedding_apply_of_notMem _ _ _ h,
      Perm.viaEmbedding_apply_of_notMem, perm_apply_inv]
    rintro ⟨i, hi⟩
    exact h ⟨i, by rw [← hi]; exact (perm_inv_apply π _).symm⟩

instance : (finAlt Z).Normal := by
  refine ⟨fun d hd π => ?_⟩
  have : finAlt Z ≤ (finAlt Z).comap (MulAut.conj π).toMonoidHom := by
    refine iSup_le fun ι => ?_
    rintro _ ⟨σ, hσ, rfl⟩
    change π * σ.viaEmbedding ι * π⁻¹ ∈ finAlt Z
    rw [conj_viaEmbedding]
    exact viaEmbedding_mem_finAlt (ι.trans π.toEmbedding) hσ
  exact this hd

theorem finite_moved {d : Perm Z} (hd : d ∈ finAlt Z) : {z | d z ≠ z}.Finite := by
  let F : Subgroup (Perm Z) :=
    { carrier := {d | {z | d z ≠ z}.Finite}
      one_mem' := by simp
      mul_mem' := fun {a b} (ha : {z | a z ≠ z}.Finite) (hb : {z | b z ≠ z}.Finite) => (ha.union hb).subset fun z hz => by
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hz (by rw [Perm.mul_apply, h.2, h.1])
      inv_mem' := fun {a} (ha : {z | a z ≠ z}.Finite) => ha.subset fun z hz h => hz (by
        rw [Perm.inv_eq_iff_eq]; exact h.symm) }
  have : finAlt Z ≤ F := by
    refine iSup_le fun ι => ?_
    rintro _ ⟨σ, hσ, rfl⟩
    refine (Set.finite_range ι).subset fun z hz => ?_
    by_contra h
    exact hz (Perm.viaEmbedding_apply_of_notMem _ _ _ h)
  exact this hd

instance [Countable Z] : Countable (finAlt Z) := by
  have h1 : finAlt Z = Subgroup.closure
      (⋃ ι : Fin 5 ↪ Z, Perm.viaEmbeddingHom ι '' alternatingGroup (Fin 5)) := by
    rw [Subgroup.closure_iUnion]
    refine iSup_congr fun ι => ?_
    rw [← Subgroup.coe_map, Subgroup.closure_eq]
  have : Countable (Fin 5 ↪ Z) := DFunLike.coe_injective.countable
  rw [h1]
  exact countable_closure (Set.countable_iUnion fun ι => (Set.toFinite _).countable)

instance : Group.IsPerfect (finAlt Z) := by
  rw [Subgroup.isPerfect_iff]
  refine le_antisymm (Subgroup.commutator_le_left _ _) (iSup_le fun ι => ?_)
  have : Group.IsPerfect (alternatingGroup (Fin 5)) :=
    ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  have h2 : Group.IsPerfect ((alternatingGroup (Fin 5)).map (Perm.viaEmbeddingHom ι)) :=
    .map _
  rw [← Subgroup.isPerfect_iff.1 h2]
  exact Subgroup.commutator_mono (le_iSup (fun ι : Fin 5 ↪ Z =>
    (alternatingGroup (Fin 5)).map (Perm.viaEmbeddingHom ι)) ι) (le_iSup (fun ι : Fin 5 ↪ Z =>
    (alternatingGroup (Fin 5)).map (Perm.viaEmbeddingHom ι)) ι)

theorem exists_finAlt_apply [Infinite Z] (a b : Z) : ∃ d ∈ finAlt Z, d a = b := by
  classical
  by_cases h : a = b
  · exact ⟨1, one_mem _, h⟩
  have h2 : Function.Injective ![a, b] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  obtain ⟨s, hs, hs5⟩ := Infinite.exists_superset_card_eq {a, b} 5 (by
    rw [Finset.card_pair h]; norm_num)
  let e := (Fintype.equivFinOfCardEq (α := s) (by simpa using hs5)).symm
  let ι : Fin 5 ↪ Z := e.toEmbedding.trans (.subtype _)
  obtain ⟨i, hi⟩ : ∃ i, ι i = a := ⟨e.symm ⟨a, hs (by simp)⟩, by simp [ι]⟩
  obtain ⟨j, hj⟩ : ∃ i, ι i = b := ⟨e.symm ⟨b, hs (by simp)⟩, by simp [ι]⟩
  obtain ⟨σ, hσ, hij⟩ : ∃ σ ∈ alternatingGroup (Fin 5), σ i = j := by
    obtain ⟨σ, h, h'⟩ : ∃ σ : Perm (Fin 5), Perm.sign σ = 1 ∧ σ i = j := by
      clear hi hj
      revert i j
      decide +kernel
    exact ⟨σ, Perm.mem_alternatingGroup.2 h, h'⟩
  exact ⟨_, viaEmbedding_mem_finAlt ι hσ, by rw [← hi, Perm.viaEmbedding_apply, hij, hj]⟩

end Finitary

section Faithful

theorem countable_quotient {P : Type*} [Group P] [TopologicalSpace P] [TDLCSC P] {U : Subgroup P}
    (hU : IsOpen (U : Set P)) : Countable (P ⧸ U) := by
  have : DiscreteTopology (P ⧸ U) := QuotientGroup.discreteTopology hU
  exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance

/-- A topologically perfect elementary group is a closed subgroup of an admissible group. -/
theorem exists_admissible {P : Type u} [Group P] [TopologicalSpace P] (hP : Elementary P)
    (hp : TopPerfect P) : ∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H), Admissible H ∧
      ∃ i : P →* H, IsClosedEmbedding i := by
  classical
  have := hP.tdlcsc
  obtain ⟨B, hB⟩ := (𝓝 (1 : P)).exists_antitone_basis
  choose U hU _ hUB using fun k => exists_compactOpen (hB.1.mem_of_mem (i := k) trivial)
  let Z := (Σ k, P ⧸ U k) × ℕ
  have : ∀ k, Countable (P ⧸ U k) := fun k => countable_quotient (hU k)
  let ρ : P →* Perm Z :=
    { toFun := fun p => (MulAction.toPerm p).prodCongr (Equiv.refl ℕ)
      map_one' := Equiv.ext fun z => Prod.ext (one_smul P z.1) rfl
      map_mul' := fun p q => Equiv.ext fun z => Prod.ext (mul_smul p q z.1) rfl }
  have hρ : ∀ p (x : Σ k, P ⧸ U k) (n : ℕ), ρ p (x, n) = (p • x, n) := fun _ _ _ => rfl
  have hstab : ∀ z : Z, {p | ρ p z = z} ∈ 𝓝 (1 : P) := by
    rintro ⟨⟨k, a⟩, n⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    have h1 : (fun p => g⁻¹ * p * g) ⁻¹' (U k : Set P) ∈ 𝓝 (1 : P) :=
      ((hU k).preimage (by fun_prop)).mem_nhds (by simp [(U k).one_mem])
    filter_upwards [h1] with p hq
    have hq : g⁻¹ * p * g ∈ U k := hq
    have : p • (g : P ⧸ U k) = g := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq, ← mul_assoc]
      exact hq
    change ρ p (⟨k, g⟩, n) = _
    rw [hρ, Sigma.smul_mk, this]
  -- a nontrivial element of `P` moves infinitely many points
  have hinf : ∀ p, {z | ρ p z ≠ z}.Finite → p = 1 := by
    intro p hf
    by_contra hp1
    obtain ⟨k, -, hk⟩ := hB.1.mem_iff.1 (isOpen_compl_singleton.mem_nhds (Ne.symm hp1) :
      {p}ᶜ ∈ 𝓝 (1 : P))
    have h1 : p ∉ U k := fun h => hk (hUB k h) rfl
    refine (Set.infinite_range_of_injective (f := fun n : ℕ => ((⟨k, (1 : P)⟩, n) : Z))
      fun m n hmn => congrArg Prod.snd hmn) (hf.subset ?_)
    rintro _ ⟨n, rfl⟩ h
    have h2 := congrArg Prod.fst h
    rw [hρ, Sigma.smul_mk, Sigma.mk.injEq] at h2
    have h3 := eq_of_heq h2.2
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq] at h3
    exact h1 (by simpa using h3)
  have hinfZ : Infinite Z := by
    have : Nonempty (Σ k, P ⧸ U k) := ⟨⟨0, (1 : P)⟩⟩
    exact Prod.infinite_of_right
  let _ : TopologicalSpace (finAlt Z) := ⊥
  have : DiscreteTopology (finAlt Z) := ⟨rfl⟩
  have := tdlcsc_of_discrete (finAlt Z)
  let φ : P →* MulAut (finAlt Z) := MulAut.conjNormal.comp ρ
  have hφ1 : ∀ p d, (φ p d : Perm Z) = ρ p * d * (ρ p)⁻¹ := fun p d => MulAut.conjNormal_apply _ _
  have hφ : Continuous fun q : P × finAlt Z => φ q.1 q.2 := by
    refine continuous_action_of_discrete fun d => ?_
    have h1 : ∀ᶠ p in 𝓝 (1 : P), ∀ z ∈ {z | d.1 z ≠ z}, ρ p z = z :=
      (Filter.eventually_all_finite (finite_moved d.2)).2 fun z _ => hstab z
    filter_upwards [h1] with p hq
    refine Subtype.ext ?_
    rw [hφ1, mul_inv_eq_iff_eq_mul]
    ext z : 1
    rw [Perm.mul_apply, Perm.mul_apply]
    by_cases hz : d.1 z = z
    · rw [hz]
      by_contra h
      have h2 := hq (ρ p z) (Ne.symm h)
      have h3 := (ρ p).injective h2
      rw [h3] at h
      exact h hz.symm
    · rw [hq z hz, hq _ fun h => hz (d.1.injective h)]
  let H := finAlt Z ⋊[φ] P
  have hH : Elementary H := elementary_semidirect (.discrete _) hP hφ
  have := hH.tdlcsc
  let f : H →* Perm Z := SemidirectProduct.lift (finAlt Z).subtype ρ fun p => by
    ext d : 1
    exact hφ1 p d
  have hf : ∀ x : H, f x = x.left.1 * ρ x.right := fun x => rfl
  have hfi : Function.Injective f := by
    refine (injective_iff_map_eq_one f).2 fun x hx => ?_
    rw [hf] at hx
    have h1 : x.right = 1 := by
      refine hinf _ ?_
      rw [show ρ x.right = (x.left⁻¹ : finAlt Z).1 from (inv_eq_of_mul_eq_one_right hx).symm]
      exact finite_moved (x.left⁻¹).2
    refine SemidirectProduct.ext (Subtype.ext ?_) h1
    simpa [h1] using hx
  let _ : MulAction H Z := MulAction.compHom Z f
  have hsm : ∀ (x : H) (z : Z), x • z = f x z := fun _ _ => rfl
  have htrans : ∀ a b : Z, ∃ x : H, x • a = b := by
    intro a b
    obtain ⟨d, hd, hab⟩ := exists_finAlt_apply a b
    refine ⟨SemidirectProduct.inl ⟨d, hd⟩, ?_⟩
    rw [hsm, hf]
    simpa using hab
  refine ⟨H, _, _, ⟨hH, ?_, topPerfect_semidirect hφ topPerfect_of_isPerfect hp,
    Z, _, inferInstance, ⟨fun {x y} h => hfi (Equiv.ext h)⟩, ⟨htrans⟩, fun z => ?_⟩,
    SemidirectProduct.inr, ?_⟩
  · obtain ⟨a, b, hab⟩ := exists_pair_ne Z
    obtain ⟨x, hx⟩ := htrans a b
    refine ⟨x, 1, ?_⟩
    rintro rfl
    exact hab (by simpa using hx)
  · refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have h1 : (fun x : H => x.right) ⁻¹' {p | ρ p z = z} ∈ 𝓝 (1 : H) :=
      continuous_right.continuousAt.preimage_mem_nhds (hstab z)
    have h2 : (fun x : H => x.left) ⁻¹' {1} ∈ 𝓝 (1 : H) :=
      continuous_left.continuousAt.preimage_mem_nhds ((isOpen_discrete _).mem_nhds rfl)
    filter_upwards [h1, h2] with x hx hx'
    have hx : ρ x.right z = z := hx
    have hx' : x.left = 1 := hx'
    change f x z = z
    rw [hf, hx', OneMemClass.coe_one, one_mul, hx]
  · have h1 : IsClosed (SemidirectProduct.inr : P →* H).range.carrier := by
      have : (SemidirectProduct.inr : P →* H).range.carrier = (fun x => x.left) ⁻¹' {1} := by
        ext x
        exact ⟨by rintro ⟨p, rfl⟩; rfl, fun h => ⟨x.right, SemidirectProduct.ext h.symm rfl⟩⟩
      rw [this]
      exact (isClosed_discrete _).preimage continuous_left
    exact ⟨.of_leftInverse (f := fun x : H => x.right) (fun _ => rfl) continuous_right
      continuous_inr, h1⟩

/-- **Lemma 1.** Every elementary group is a quotient of a closed subgroup of an admissible group. -/
theorem lemma_1 {G : Type u} [Group G] [TopologicalSpace G] (hG : Elementary G) :
    ∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H) (K : Subgroup H) (q : K →* G),
      Admissible H ∧ IsClosed (K : Set H) ∧ IsOpenQuotientMap q := by
  have := hG.tdlcsc
  have : TDLCSC (Fin 5 → G) := { }
  have hc := isClosed_five (G := G)
  have : TDLCSC (five G) := .of_isClosed hc
  have hK : Elementary (five G) := .closedSubgroup _ _ (five G).subtype hc.isClosedEmbedding_subtypeVal
    (ranked_pi hG.ranked 5).elementary
  have : TDLCSC (alternatingGroup (Fin 5)) := { }
  obtain ⟨H, _, _, hH, i, hi⟩ := exists_admissible
    (elementary_semidirect_discrete hK continuous_permFive) (topPerfect_five (G := G))
  have := hH.elementary.tdlcsc
  -- the closed subgroup `K` of `H`
  let κ : five G →* H := i.comp SemidirectProduct.inl
  have hκ : IsClosedEmbedding κ := by
    have h1 : IsOpenEmbedding (SemidirectProduct.inl :
        five G →* five G ⋊[permFive G] alternatingGroup (Fin 5)) := isOpenEmbedding_inl
    have := isTopologicalGroup_semidirect (continuous_permFive (G := G))
    refine hi.comp ⟨h1.isEmbedding, ?_⟩
    have := Subgroup.isClosed_of_isOpen (SemidirectProduct.inl :
        five G →* five G ⋊[permFive G] alternatingGroup (Fin 5)).range h1.isOpen_range
    exact this
  let e : five G ≃* κ.range := MonoidHom.ofInjective hκ.injective
  have he : Continuous e.symm := by
    have h1 : Continuous fun x : κ.range => hκ.isEmbedding.toHomeomorph.symm x :=
      hκ.isEmbedding.toHomeomorph.symm.continuous
    refine h1.congr fun x => hκ.injective ?_
    have h2 : κ (e.symm x) = x := congrArg Subtype.val (e.apply_symm_apply x)
    rw [h2]
    exact congrArg Subtype.val (hκ.isEmbedding.toHomeomorph.apply_symm_apply x)
  have hcl : IsClosed (κ.range : Set H) := hκ.isClosed_range
  have : TDLCSC κ.range := .of_isClosed hcl
  let p : five G →* G := (Pi.evalMonoidHom (fun _ => G) 0).comp (five G).subtype
  have hp : Continuous p :=
    Continuous.comp (g := fun f : Fin 5 → G => f 0) (continuous_apply _) continuous_subtype_val
  have hps : Function.Surjective p := fun g => ⟨pairAt 0 1 (by decide) g, by simp [p, pairAt]⟩
  have hs : Function.Surjective (p.comp e.symm.toMonoidHom) := hps.comp e.symm.surjective
  exact ⟨H, _, _, κ.range, p.comp e.symm.toMonoidHom, hH, hcl, hs, hp.comp he,
    MonoidHom.isOpenMap_of_sigmaCompact _ hs (hp.comp he)⟩

end Faithful

end SimpleElementaryGroupsRank
