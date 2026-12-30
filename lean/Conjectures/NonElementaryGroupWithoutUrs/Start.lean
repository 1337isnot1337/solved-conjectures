import Conjectures.NonElementaryGroupWithoutUrs.LemmaTwo
import Conjectures.SimpleElementaryGroupsRank.Start

/-!
# The starting group

Let `P` be a topologically perfect t.d.l.c.s.c. group without proper closed subgroups of finite index, and let
`U ≤ K` be compact open subgroups of `P` as in condition (b) of Lemma 2.  The starting group is
`H = D ⋊ P`, where `P` acts on a countable set `Z` with a fixed point `o` and `D` is the group of the finitary
even permutations of `Z`.
-/

namespace NonElementaryGroupWithoutUrs

open Topology Set Filter Equiv AmenableNonElementaryGroup SimpleElementaryGroupsRank

universe u

/-- The hypotheses on the group `P` and its subgroups `U ≤ K` in Remark 4 of the written proof. -/
structure StartPair {P : Type u} [Group P] [TopologicalSpace P] (U K : Subgroup P) : Prop where
  topPerfect : TopPerfect P
  noClosedFin : NoClosedFin P
  isOpen_U : IsOpen (U : Set P)
  isCompact_U : IsCompact (U : Set P)
  isOpen_K : IsOpen (K : Set P)
  isCompact_K : IsCompact (K : Set P)
  le : U ≤ K
  normal : (U.subgroupOf K).Normal
  perfect : Group.IsPerfect (K ⧸ U.subgroupOf K)
  eq_of_mul : ∀ C : Subgroup P, IsClosed (C : Set P) → C ≤ K →
    (∀ k ∈ K, ∃ c ∈ C, ∃ u ∈ U, k = c * u) → C = K

section FinAlt

variable {Z : Type*} [Infinite Z]

/-- A finitary even permutation that moves a finite set `A` off a finite set `B`. -/
theorem exists_finAlt_disjoint {A : Set Z} (hA : A.Finite) {B : Set Z} (hB : B.Finite) :
    ∃ d ∈ finAlt Z, ∀ a ∈ A, d a ∉ B := by
  obtain ⟨n, hn⟩ : ∃ n, (A ∩ B).ncard = n := ⟨_, rfl⟩
  induction n generalizing A with
  | zero =>
    rw [ncard_eq_zero (hA.inter_of_left B)] at hn
    exact ⟨1, one_mem _, fun a ha hb => (hn ▸ ⟨ha, hb⟩ : a ∈ (∅ : Set Z))⟩
  | succ n ih =>
    obtain ⟨x, hxA, hxB⟩ : (A ∩ B).Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty] at h; simp [h] at hn
    have hinf : ((A ∪ B)ᶜ).Infinite := (hA.union hB).infinite_compl
    have := hinf.to_subtype
    let f : Fin 4 ↪ Z := (Fin.valEmbedding.trans (Infinite.natEmbedding ((A ∪ B)ᶜ : Set Z))).trans
      (Function.Embedding.subtype _)
    have hf : ∀ i, f i ∉ A ∪ B := fun i => (Infinite.natEmbedding ((A ∪ B)ᶜ : Set Z) i).2
    let ι : Fin 5 ↪ Z := ⟨Fin.cons x f, Fin.cons_injective_iff.2
      ⟨by rintro ⟨i, hi⟩; exact hf i (hi ▸ .inl hxA), f.injective⟩⟩
    let σ : Perm (Fin 5) := swap 0 1 * swap 1 2
    have hσ : σ ∈ alternatingGroup (Fin 5) := Perm.mem_alternatingGroup.2 (by decide)
    let d := σ.viaEmbedding ι
    have hdx : d x ∉ A ∪ B := by
      have h1 : d (ι 0) = ι (σ 0) := Perm.viaEmbedding_apply _ _ _
      have h2 : σ 0 = Fin.succ 0 := by decide
      rw [h2] at h1
      change d x = f 0 at h1
      rw [h1]; exact hf 0
    have hdA : ∀ a ∈ A, a ≠ x → d a = a := fun a ha hax => by
      refine Perm.viaEmbedding_apply_of_notMem _ _ _ ?_
      rintro ⟨i, hi⟩
      induction i using Fin.cases with
      | zero => exact hax hi.symm
      | succ i => exact hf i (.inl ((show f i = a from hi) ▸ ha))
    have hsub : (d '' A) ∩ B = (A ∩ B) \ {x} := by
      ext z
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hz⟩
        by_cases hax : a = x
        · subst hax; exact absurd (.inr hz) hdx
        · rw [hdA a ha hax] at hz ⊢; exact ⟨⟨ha, hz⟩, hax⟩
      · rintro ⟨⟨ha, hz⟩, hax⟩
        exact ⟨⟨z, ha, hdA z ha hax⟩, hz⟩
    obtain ⟨e, he, h⟩ := ih (hA.image d) (by
      have hx : x ∈ A ∩ B := ⟨hxA, hxB⟩
      rw [hsub, ncard_sdiff_singleton_of_mem hx, hn]; rfl)
    exact ⟨e * d, mul_mem he (viaEmbedding_mem_finAlt ι hσ), fun a ha => h _ ⟨a, ha, rfl⟩⟩

/-- The group of the finitary even permutations of an infinite set has no proper subgroup of finite
index. -/
theorem noFin_finAlt : NoFin (finAlt Z) := by
  classical
  refine noFin_of_displace fun a b => ?_
  let A : Set Z := {z | a.1 z ≠ z} ∪ {z | b.1 z ≠ z}
  have hA : A.Finite := (finite_moved a.2).union (finite_moved b.2)
  obtain ⟨d, -, hd⟩ := exists_seq_of_forall_finset_exists (fun _ : finAlt Z => True)
    (fun x y => ∀ a ∈ A, y.1 a ∉ x.1 '' A) fun s _ => by
      obtain ⟨d, hd, h⟩ := exists_finAlt_disjoint hA
        (B := ⋃ x ∈ s, x.1 '' A) (s.finite_toSet.biUnion fun x _ => hA.image _)
      exact ⟨⟨d, hd⟩, trivial, fun x hx a ha h' => h a ha (mem_iUnion₂.2 ⟨x, hx, h'⟩)⟩
  have hmem : ∀ (x y : finAlt Z), (∀ z, x.1 z ≠ z → z ∈ A) → ∀ z, (y * x * y⁻¹).1 z ≠ z →
      z ∈ y.1 '' A := by
    intro x y hx z hz
    refine ⟨y.1⁻¹ z, hx _ fun h => hz ?_, perm_apply_inv _ _⟩
    change y.1 (x.1 (y.1⁻¹ z)) = z
    rw [h, perm_apply_inv]
  refine ⟨d, fun r s hrs => Subtype.ext ?_⟩
  refine Perm.Disjoint.commute fun z => ?_
  by_contra h
  rw [not_or] at h
  have h1 := hmem a (d r) (fun z h => .inl h) z h.1
  have h2 := hmem b (d s) (fun z h => .inr h) z h.2
  rcases lt_or_gt_of_ne hrs with h' | h'
  · obtain ⟨x, hx, rfl⟩ := h2
    exact hd r s h' x hx h1
  · obtain ⟨x, hx, rfl⟩ := h1
    exact hd s r h' x hx h2

end FinAlt

/-- The preimage of a subgroup of finite index has finite index. -/
theorem finiteIndex_comap {G G' : Type*} [Group G] [Group G'] (f : G →* G') {M : Subgroup G'}
    (hM : M.FiniteIndex) : (M.comap f).FiniteIndex := by
  refine ⟨?_⟩
  rw [Subgroup.index_comap]
  exact (inferInstance : (M.subgroupOf f.range).FiniteIndex).index_ne_zero

/-- **The starting group.** The group `P` is a closed subgroup and a quotient of a group `H` that satisfies
condition (b) of Lemma 2. -/
theorem exists_start {P : Type u} [Group P] [TopologicalSpace P] [TDLCSC P] {U₀ K₀ : Subgroup P}
    (h : StartPair U₀ K₀) : ∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H) (_ : TDLCSC H)
      (D : Base H) (_ : D.CompactOpen) (K : Subgroup H) (i : P →* H) (q : H →* P),
      TopPerfect H ∧ CondB D K ∧ IsClosedEmbedding i ∧ Continuous q ∧ ∀ p, q (i p) = p := by
  classical
  obtain ⟨B, hB⟩ := (𝓝 (1 : P)).exists_antitone_basis
  choose U hU _ hUB using fun k => exists_compactOpen (hB.1.mem_of_mem (i := k) trivial)
  let Z₀ := (Σ k, P ⧸ U k) × ℕ
  let Z := Option Z₀
  have : ∀ k, Countable (P ⧸ U k) := fun k => countable_quotient (hU k)
  let ρ : P →* Perm Z :=
    { toFun := fun p => optionCongr ((MulAction.toPerm p).prodCongr (Equiv.refl ℕ))
      map_one' := Equiv.ext fun z => by
        cases z with
        | none => rfl
        | some z => exact congrArg some (Prod.ext (one_smul P z.1) rfl)
      map_mul' := fun p q => Equiv.ext fun z => by
        cases z with
        | none => rfl
        | some z => exact congrArg some (Prod.ext (mul_smul p q z.1) rfl) }
  have hρo : ∀ p, ρ p none = none := fun _ => rfl
  have hρ : ∀ p (x : Σ k, P ⧸ U k) (n : ℕ), ρ p (some (x, n)) = some (p • x, n) := fun _ _ _ => rfl
  have hstab : ∀ z : Z, {p | ρ p z = z} ∈ 𝓝 (1 : P) := by
    rintro (_ | ⟨⟨k, a⟩, n⟩)
    · exact Filter.mem_of_superset Filter.univ_mem fun p _ => hρo p
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    have h1 : (fun p => g⁻¹ * p * g) ⁻¹' (U k : Set P) ∈ 𝓝 (1 : P) :=
      ((hU k).preimage (by fun_prop)).mem_nhds (by simp [(U k).one_mem])
    filter_upwards [h1] with p hq
    have hq : g⁻¹ * p * g ∈ U k := hq
    have : p • (g : P ⧸ U k) = g := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq, ← mul_assoc]
      exact hq
    change ρ p (some (⟨k, g⟩, n)) = _
    rw [hρ, Sigma.smul_mk, this]
  -- a nontrivial element of `P` moves infinitely many points
  have hinf : ∀ p, {z | ρ p z ≠ z}.Finite → p = 1 := by
    intro p hf
    by_contra hp1
    obtain ⟨k, -, hk⟩ := hB.1.mem_iff.1 (isOpen_compl_singleton.mem_nhds (Ne.symm hp1) :
      {p}ᶜ ∈ 𝓝 (1 : P))
    have h1 : p ∉ U k := fun h => hk (hUB k h) rfl
    refine (Set.infinite_range_of_injective (f := fun n : ℕ => (some (⟨k, (1 : P)⟩, n) : Z))
      fun m n hmn => congrArg Prod.snd (Option.some_injective _ hmn)) (hf.subset ?_)
    rintro _ ⟨n, rfl⟩ h
    have h2 := congrArg Prod.fst (Option.some_injective _ h)
    rw [Sigma.ext_iff] at h2
    have h3 : p • ((1 : P) : P ⧸ U k) = (1 : P) := eq_of_heq h2.2
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq] at h3
    exact h1 (by simpa using h3)
  have hinfZ : Infinite Z := by
    have : Nonempty (Σ k, P ⧸ U k) := ⟨⟨0, (1 : P)⟩⟩
    have : Infinite Z₀ := Prod.infinite_of_right
    exact inferInstance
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
  have : TDLCSC H := tdlcsc_semidirect hφ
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
  -- the group `P` as an open subgroup of `H`
  let i : P →* H := SemidirectProduct.inr
  have hi : Function.Injective i := SemidirectProduct.inr_injective
  have hiO : IsOpenEmbedding i := by
    refine .of_continuous_injective_isOpenMap continuous_inr hi fun V hV => ?_
    have h1 : i '' V = (fun x : H => x.left) ⁻¹' {1} ∩ (fun x : H => x.right) ⁻¹' V := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨rfl, hp⟩
      · rintro ⟨h1, h2⟩; exact ⟨x.right, h2, SemidirectProduct.ext (Eq.symm h1) rfl⟩
    rw [h1]
    exact ((isOpen_discrete _).preimage continuous_left).inter (hV.preimage continuous_right)
  have hiC : IsClosed (i.range : Set H) := Subgroup.isClosed_of_isOpen _ hiO.isOpen_range
  have hfix : ∀ p, i p • (none : Z) = none := fun p => by
    rw [hsm, hf]
    change (1 : finAlt Z).1 (ρ p none) = none
    rfl
  let D : Base H :=
    { Z := Z
      act := inferInstance
      faithful := ⟨fun {x y} h => hfi (Equiv.ext h)⟩
      trans := ⟨htrans⟩
      nontriv := inferInstance
      o := (none : Z)
      U := U₀.map i
      fix := by rintro _ ⟨u, -, rfl⟩; exact hfix u }
  have hDU : D.U = U₀.map i := rfl
  have hsub : ∀ p, i p ∈ D.U ↔ p ∈ U₀ := fun p => by
    rw [hDU, Subgroup.mem_map]
    exact ⟨by rintro ⟨q, hq, h⟩; exact hi h ▸ hq, fun h => ⟨p, h, rfl⟩⟩
  refine ⟨H, _, _, this, D, ⟨hiO.isOpenMap _ h.isOpen_U, h.isCompact_U.image hiO.continuous⟩,
    K₀.map i, i, SemidirectProduct.rightHom,
    topPerfect_semidirect hφ topPerfect_of_isPerfect h.topPerfect, ?_, ⟨hiO.isEmbedding, hiC⟩,
    continuous_right, fun _ => rfl⟩
  have hnorm : (D.U.subgroupOf (K₀.map i)).Normal := by
    refine ⟨?_⟩
    rintro ⟨_, u, hu, rfl⟩ hu' ⟨_, k, hk, rfl⟩
    have hu' : i u ∈ D.U := hu'
    have h1 := h.normal.conj_mem ⟨u, hu⟩ ((hsub u).1 hu') ⟨k, hk⟩
    have h2 := (hsub (k * u * k⁻¹)).2 h1
    rwa [map_mul, map_mul, map_inv] at h2
  exact
    { noClosedFin := by
        intro M hM hMf
        have h1 := noFin_finAlt (Z := Z) _ (finiteIndex_comap SemidirectProduct.inl hMf)
        have h2 := h.noClosedFin _ (hM.preimage hiO.continuous) (finiteIndex_comap i hMf)
        refine eq_top_iff.2 fun x _ => ?_
        rw [← SemidirectProduct.inl_left_mul_inr_right x]
        have h3 : x.left ∈ M.comap SemidirectProduct.inl := by rw [h1]; trivial
        have h4 : x.right ∈ M.comap i := by rw [h2]; trivial
        exact mul_mem h3 h4
      isOpen := hiO.isOpenMap _ h.isOpen_K
      isCompact := h.isCompact_K.image hiO.continuous
      fix := by rintro _ ⟨k, -, rfl⟩; exact hfix k
      le := Subgroup.map_mono h.le
      normal := hnorm
      perfect := by
        have := h.normal
        have := h.perfect
        let g : K₀ ⧸ U₀.subgroupOf K₀ →* K₀.map i ⧸ D.U.subgroupOf (K₀.map i) :=
          QuotientGroup.map _ _ (i.subgroupMap K₀) fun u hu => (hsub u).2 hu
        refine Group.IsPerfect.ofSurjective (f := g) fun x => ?_
        obtain ⟨⟨_, k, hk, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective x
        exact ⟨((⟨k, hk⟩ : K₀) : K₀ ⧸ U₀.subgroupOf K₀), rfl⟩
      eq_of_mul := by
        intro C hC hCK hCU
        have h1 : C.comap i = K₀ := by
          refine h.eq_of_mul _ (hC.preimage hiO.continuous) (fun c hc => ?_) fun k hk => ?_
          · obtain ⟨k, hk, h1⟩ := hCK hc
            exact hi h1 ▸ hk
          · obtain ⟨c, hc, _, ⟨u, hu, rfl⟩, h1⟩ := hCU (i k) ⟨k, hk, rfl⟩
            obtain ⟨c, -, rfl⟩ := hCK hc
            exact ⟨c, hc, u, hu, hi (by rw [h1, map_mul])⟩
        refine le_antisymm hCK ?_
        rw [← h1]
        exact Subgroup.map_comap_le _ _ }

end NonElementaryGroupWithoutUrs
