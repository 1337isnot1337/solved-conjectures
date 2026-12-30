import Conjectures.ElementarySelfChiefFactor.Factor

/-!
# The local direct product is of stacking type

This is Remark 1 of the written proof, which cites Theorem 8.21 of Reid and Wesolek.  Here it is proved directly.
For a coordinate `j` and a level `l` let `CC j l` be the closed normal subgroup of all `p ∈ P` such that the labels
of `p j ∈ G` at the levels `≥ l` are 1.  This is the centraliser of the chief factor of `P` that belongs to `j`
and `l`.  The centraliser of every minimally covered chief block contains some `CC j l` and is contained in another
one, and the automorphisms of `P` move these subgroups below each other.
-/

namespace ElementarySelfChiefFactor

open Set Topology Filter SimpleElementaryGroupsRank
open AmenableNonElementaryGroup hiding map_mul

universe u

section Algebra

variable {H : Type u} [Group H] {Λ : Type} [LinearOrder Λ] {D : Base H}

/-- The homomorphism that keeps the labels at the levels `≥ l` and replaces all other labels by 1. -/
def atLeast (l : Λ) : NN Λ D →* NN Λ D where
  toFun g := ⟨fun i => if l ≤ i.lev then g i else 1, g.2.subset fun i hi h => hi (by
    split_ifs
    exacts [h, D.U.one_mem])⟩
  map_one' := by ext i; exact ite_self _
  map_mul' g h := by
    ext i
    rw [NN.mul_apply]
    change (if l ≤ i.lev then g (h • i) * h i else 1) = (if l ≤ i.lev then g _ else 1) *
      (if l ≤ i.lev then h i else 1)
    by_cases hi : l ≤ i.lev
    · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi]
      congr 2
      symm
      refine NN.smul_eq_iff.2 ⟨rfl, fun k hk => ?_⟩
      change (if l ≤ k then h (.mk' k i.s) else 1) • i.s k = _
      rw [ite_eq_left (hi.trans hk.le)]
      exact (Om.res_of_lt hk (h • i.s)).symm
    · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, one_mul]

theorem atLeast_apply (l : Λ) (g : NN Λ D) (i : Idx Λ D) :
    atLeast l g i = if l ≤ i.lev then g i else 1 := rfl

theorem mem_LL_bot {l : Λ} {g : NN Λ D} : g ∈ LL l ⊥ ↔ ∀ i : Idx Λ D, l ≤ i.lev → g i = 1 := by
  rw [mem_LL]
  exact ⟨fun h i hi => hi.eq_or_lt.elim (fun hi => h.2 i hi.symm) (h.1 i),
    fun h => ⟨fun i hi => h i hi.le, fun i hi => h i hi.ge⟩⟩

/-- An element with a nontrivial label at `i` moves a point at the level of `i`. -/
theorem exists_move {g : NN Λ D} {i : Idx Λ D} (hi : g i ≠ 1) :
    ∃ z : Om Λ D, Idx.mk' i.lev z = i ∧ (g • z) i.lev ≠ z i.lev := by
  by_contra hno
  push Not at hno
  refine hi (FaithfulSMul.eq_of_smul_eq_smul (α := D.Z) fun x => ?_)
  have h1 : Idx.mk' i.lev (i.s.upd i.lev x) = i := by
    conv_rhs => rw [← Idx.mk'_self i]
    exact Idx.mk'_eq.2 fun k hk => Om.upd_ne _ hk.ne' _
  have h2 := hno _ h1
  rwa [NN.smul_apply, h1, Om.upd_same, ← one_smul H x, ← mul_smul, mul_one] at h2

theorem shN_mem_LL {l : Λ} (q : Λ ≃o Λ) {g : NN Λ D} (hg : g ∈ LL l ⊥) : NN.shN q g ∈ LL (q l) ⊥ := by
  refine mem_LL_bot.2 fun i hi => ?_
  rw [NN.shN_apply]
  refine mem_LL_bot.1 hg _ ?_
  change l ≤ q⁻¹ i.lev
  rwa [← q.le_iff_le, RelIso.apply_inv_self]

end Algebra

section Topology

variable {H : Type u} [Group H] [TopologicalSpace H] [TDLCSC H] {Λ : Type} [LinearOrder Λ] {D : Base H}
  [D.CompactOpen] [Countable Λ]

theorem continuous_atLeast (l : Λ) : Continuous (atLeast l : NN Λ D →* NN Λ D) := by
  refine NN.continuous_of_wt _ ?_
  have h1 : ∀ w : NN.Wt Λ D, atLeast l (NN.kap Λ D w) ∈ NN.wU Λ D := fun w i => by
    rw [atLeast_apply]
    split_ifs
    exacts [NN.kap_mem _ _, D.U.one_mem]
  let f : NN.Wt Λ D → NN.Wt Λ D := fun w => ⟨_, h1 w⟩
  have h2 : ContinuousAt f 1 := NN.continuousAt_wt fun i => by
    change ContinuousAt (fun w => atLeast l (NN.kap Λ D w) i) 1
    simp only [atLeast_apply]
    split_ifs
    exacts [(NN.continuous_lab i).continuousAt, continuousAt_const]
  exact NN.isOpenEmbedding_kap.continuous.continuousAt.comp h2

/-- A closed normal subgroup that contains `H^[i]` for all `i` of level less than `l` contains `LL l ⊥`. -/
theorem LL_bot_le {l : Λ} {R : Subgroup (NN Λ D)} (hn : R.Normal) (hR : IsClosed (R : Set (NN Λ D)))
    (h : ∀ i : Idx Λ D, i.lev < l → ∀ a, NN.sg i a ∈ R) : LL l ⊥ ≤ R := by
  let T : Subgroup (NN Λ D) :=
    { carrier := {g | g * (atLeast l g)⁻¹ ∈ R}
      one_mem' := by simp [one_mem]
      mul_mem' := fun {a b} ha hb => by
        have := R.mul_mem (hn.conj_mem _ hb a) ha
        change a * b * (atLeast l (a * b))⁻¹ ∈ R
        rw [map_mul]
        convert this using 1
        group
      inv_mem' := fun {a} ha => by
        have := hn.conj_mem _ (R.inv_mem ha) a⁻¹
        change a⁻¹ * (atLeast l a⁻¹)⁻¹ ∈ R
        rw [map_inv]
        convert this using 1
        group }
  have hT : IsClosed (T : Set (NN Λ D)) := by
    have := continuous_atLeast (D := D) l
    exact hR.preimage (by fun_prop : Continuous fun g : NN Λ D => g * (atLeast l g)⁻¹)
  have h1 : (⨆ i : Idx Λ D, (NN.sg i).range : Subgroup (NN Λ D)) ≤ T := by
    refine iSup_le fun i => ?_
    rintro _ ⟨a, rfl⟩
    change NN.sg i a * (atLeast l (NN.sg i a))⁻¹ ∈ R
    rcases lt_or_ge i.lev l with hi | hi
    · have h2 : atLeast l (NN.sg i a) = 1 := NN.ext fun j => by
        rw [atLeast_apply]
        split_ifs with hj
        · exact NN.sg_ne (Idx.ne_of_lev (hi.trans_le hj).ne') a
        · rfl
      rw [h2, inv_one, mul_one]
      exact h i hi a
    · have h2 : atLeast l (NN.sg i a) = NN.sg i a := NN.ext fun j => by
        rw [atLeast_apply]
        split_ifs with hj
        · rfl
        · exact (NN.sg_ne (Idx.ne_of_lev ((not_le.1 hj).trans_le hi).ne) a).symm
      rw [h2, mul_inv_cancel]
      exact R.one_mem
  intro w hw
  have h2 : w ∈ (T : Set (NN Λ D)) := by
    rw [← hT.closure_eq]
    exact closure_mono h1 (NN.dense_iSup_sg w)
  have h3 : atLeast l w = 1 := NN.ext fun i => by
    rw [atLeast_apply]
    split_ifs with hi
    · exact mem_LL_bot.1 hw i hi
    · rfl
  change w * (atLeast l w)⁻¹ ∈ R at h2
  rwa [h3, inv_one, mul_one] at h2

variable [NoMinOrder Λ]

omit [NoMinOrder Λ] in
theorem LL_bot_le_of_not_le (hp : TopPerfect H) {l : Λ} {R : Subgroup (NN Λ D)} (hn : R.Normal)
    (hR : IsClosed (R : Set (NN Λ D))) (h : ¬ R ≤ LL l ⊥) : LL l ⊥ ≤ R := by
  obtain ⟨r, hr, hrl⟩ := IsConcreteLE.not_le_iff_exists.1 h
  rw [mem_LL_bot] at hrl
  push Not at hrl
  obtain ⟨i, hi, hri⟩ := hrl
  obtain ⟨z, -, hz⟩ := exists_move hri
  exact LL_bot_le hn hR fun k hk => sg_mem_of_le hp hn hR
    (sg_mem_of_moves hp hR hr hz (hk.trans_le hi) fun x hx a => hn.conj_mem x hx _) le_rfl

variable (ι : NN Λ D →* H) (hp : TopPerfect H) (hι : IsOpenEmbedding ι) (hn : ι.range.Normal)
  (hR : ∀ R : Subgroup H, R.Normal → IsClosed (R : Set H) → R ≠ ⊥ → ι.range ≤ R)
include hp hι hn hR

omit hι in
/-- The centraliser of `G` in `H` is trivial. -/
theorem eq_one_of_commute_range [Nonempty Λ] (hi : Function.Injective ι) {x : H}
    (hx : ∀ y, x * ι y = ι y * x) : x = 1 := by
  by_contra hx1
  have := nontrivial_of_base D
  obtain ⟨a, ha⟩ := exists_ne (1 : H)
  let C : Subgroup H := Subgroup.centralizer (ι.range : Set H)
  have hxC : x ∈ C := Subgroup.mem_centralizer_iff.2 (by rintro _ ⟨y, rfl⟩; exact (hx y).symm)
  have h1 := hR C inferInstance (Set.isClosed_centralizer _) fun h => hx1 (by rwa [h, Subgroup.mem_bot] at hxC)
  let i : Idx Λ D := .mk' (Classical.arbitrary Λ) 0
  have h2 : NN.sg i a ∈ Subgroup.center (NN Λ D) := Subgroup.mem_center_iff.2 fun y => hi (by
    rw [map_mul, map_mul]
    exact Subgroup.mem_centralizer_iff.1 (h1 ⟨NN.sg i a, rfl⟩) _ ⟨y, rfl⟩)
  rw [center_eq_bot hp, Subgroup.mem_bot] at h2
  exact ha (NN.sg_injective i (h2.trans (map_one _).symm))

/-- The centraliser of `K/L` in `G` is `L`. -/
theorem centralizer_le [Nonempty Λ] (l : Λ) [hL : (LL l ⊥ : Subgroup (NN Λ D)).Normal] :
    factorCentralizer (KK ι l) (LL l ⊥) ≤ LL l ⊥ := by
  intro g hg
  have := nontrivial_of_base D
  have hGn : ∃ y : NN Λ D, ι y ≠ 1 := by
    obtain ⟨a, ha⟩ := exists_ne (1 : H)
    let i : Idx Λ D := .mk' l 0
    exact ⟨NN.sg i a, fun h => ha (NN.sg_injective i ((hι.injective (h.trans (map_one ι).symm)).trans
      (map_one _).symm))⟩
  have hlab : ∀ (i : Idx Λ D), i.lev = l → ∀ y : NN Λ D, (g * NN.sg i (ι y) * g⁻¹) i = ι y := fun i hi y => by
    have hT : NN.sg i (ι y) ∈ LL l ⊤ := sg_mem_LL hi trivial
    have h1 := (mem_LL.1 (hg _ (sg_mem_LL (X := ι.range) hi ⟨y, rfl⟩))).2 i hi
    rw [Subgroup.mem_bot, LL_mul _ (inv_mem hT) hi.ge, LL_inv hT hi.ge, NN.sg_same, mul_inv_eq_one] at h1
    exact h1
  -- `g` fixes the indices of level `l`
  have hfix : ∀ i : Idx Λ D, i.lev = l → g • i = i := by
    intro i hi
    obtain ⟨y, hy⟩ := hGn
    by_contra hgi
    refine hy ?_
    have hT : NN.sg i (ι y) ∈ LL l ⊤ := sg_mem_LL hi trivial
    have h1 := hlab i hi y
    have h2 := LL_conj hT g (i := g⁻¹ • i) (by rw [NN.smul_lev]; exact hi.ge)
    rw [smul_inv_smul, NN.sg_ne (fun h => hgi (inv_smul_eq_iff.1 h).symm), mul_one, mul_inv_cancel] at h2
    exact h1.symm.trans h2
  refine mem_LL.2 ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_contra hgi
    obtain ⟨z, -, hz⟩ := exists_move hgi
    have h1 := hfix (.mk' l z) rfl
    rw [NN.smul_mk'] at h1
    exact hz (Idx.mk'_eq.1 h1 _ hi)
  · refine eq_one_of_commute_range ι hp hn hR hι.injective fun y => ?_
    have h1 := LL_conj (sg_mem_LL hi (Subgroup.mem_top (ι y))) g hi.ge
    rw [hfix i hi, hlab i hi, NN.sg_same] at h1
    exact (eq_mul_inv_iff_mul_eq.1 h1).symm

/-- A closed normal subgroup of `G` that is not contained in `L` contains `K`. -/
theorem KK_le [Nonempty Λ] {l : Λ} {R : Subgroup (NN Λ D)} (hRn : R.Normal) (hRc : IsClosed (R : Set (NN Λ D)))
    (h : ¬ R ≤ LL l ⊥) : KK ι l ≤ R := by
  have h4 := lemma_4 ι hp hι hn hR l
  have := h4.normal_L
  have hKn := h4.normal_K
  rcases h4.eq_or_eq (R ⊓ KK ι l) inferInstance (hRc.inter h4.isClosed_K)
    (le_inf (LL_bot_le_of_not_le hp hRn hRc h) h4.lt.le) inf_le_right with h1 | h1
  · refine absurd (fun r hr => centralizer_le ι hp hι hn hR l fun k hk => ?_) h
    rw [← h1]
    refine Subgroup.mem_inf.2 ⟨?_, mul_mem (hKn.conj_mem k hk r) (inv_mem hk)⟩
    have := R.mul_mem hr (hRn.conj_mem _ (R.inv_mem hr) k)
    simpa only [mul_assoc] using this
  · exact inf_eq_right.1 h1

/-! ### The local direct product -/

variable {J : Type u} {U : Subgroup (NN Λ D)}

omit hp hι hn hR [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ] [NoMinOrder Λ] in
/-- The elements of `P` whose entry at `j` has labels 1 at the levels `≥ l`. -/
noncomputable def CC (U : Subgroup (NN Λ D)) (j : J) (l : Λ) : Subgroup (RP J U) where
  carrier := {p | p j ∈ LL l ⊥}
  one_mem' := (LL l ⊥ : Subgroup (NN Λ D)).one_mem
  mul_mem' ha hb := (LL l ⊥ : Subgroup (NN Λ D)).mul_mem ha hb
  inv_mem' ha := (LL l ⊥ : Subgroup (NN Λ D)).inv_mem ha

omit hp hι hn hR [NoMinOrder Λ] in
theorem isClosed_CC (j : J) (l : Λ) : IsClosed (CC U j l : Set (RP J U)) :=
  (isClosed_LL (D := D) (l := l) (X := ⊥) isClosed_singleton).preimage
    (RestrictedProduct.continuous_eval (R := fun _ : J => NN Λ D) (A := fun _ => (U : Set (NN Λ D))) j)

omit hp hι hn hR [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ] [NoMinOrder Λ] in
theorem normal_CC (j : J) (l : Λ) : (CC U j l).Normal :=
  ⟨fun p hp x => (LL_normal inferInstance : (LL l ⊥ : Subgroup (NN Λ D)).Normal).conj_mem (p j) hp (x j)⟩

variable [DecidableEq J]

omit [Countable Λ] [NoMinOrder Λ] [TDLCSC H] [D.CompactOpen] [TopologicalSpace H] hp hι hn hR in
theorem mem_centralizer_single {K L : Subgroup (NN Λ D)} [L.Normal] (j : J) [(L.map (RP.single U j)).Normal]
    {p : RP J U} :
    p ∈ factorCentralizer (K.map (RP.single U j)) (L.map (RP.single U j)) ↔ p j ∈ factorCentralizer K L := by
  have key : ∀ k, p * RP.single U j k * p⁻¹ * (RP.single U j k)⁻¹ =
      RP.single U j (p j * k * (p j)⁻¹ * k⁻¹) := fun k => by
    rw [conj_single]
    exact (congrArg _ (map_inv (RP.single U j) k).symm).trans (map_mul (RP.single U j) _ _).symm
  constructor
  · intro h k hk
    have h1 := h _ ⟨k, hk, rfl⟩
    rw [key] at h1
    exact (Subgroup.mem_map_iff_mem (single_injective j)).1 h1
  · rintro h _ ⟨k, hk, rfl⟩
    rw [key]
    exact ⟨_, h k hk, rfl⟩

/-- The centraliser in `P` of the chief factor that belongs to `j` and `l`. -/
theorem centralizer_single_le [Nonempty Λ] (j : J) (l : Λ) [(LL l ⊥ : Subgroup (NN Λ D)).Normal]
    [((LL l ⊥ : Subgroup (NN Λ D)).map (RP.single U j)).Normal] :
    factorCentralizer ((KK ι l).map (RP.single U j)) ((LL l ⊥).map (RP.single U j)) ≤ CC U j l :=
  fun _ hx => centralizer_le ι hp hι hn hR l ((mem_centralizer_single j).1 hx)

variable [Countable J] (hU : IsOpen (U : Set (NN Λ D))) (hUc : IsCompact (U : Set (NN Λ D)))
include hU hUc

/-- A closed normal subgroup of `P` that is not contained in `CC j l` contains the image of `K` in the coordinate
`j`. -/
theorem map_KK_le [Nonempty Λ] {j : J} {l : Λ} {R : Subgroup (RP J U)} (hRn : R.Normal)
    (hRc : IsClosed (R : Set (RP J U))) (h : ¬ R ≤ CC U j l) : (KK ι l).map (RP.single U j) ≤ R := by
  have hs := RP.isClosedEmbedding_single (I := J) hU hUc j
  have hLn : (LL l ⊥ : Subgroup (NN Λ D)).Normal := LL_normal inferInstance
  refine Subgroup.map_le_iff_le_comap.2 (KK_le ι hp hι hn hR (hRn.comap _) (hRc.preimage hs.continuous) fun h1 => h ?_)
  intro r hr
  refine centralizer_le ι hp hι hn hR l fun k _ => h1 ?_
  change RP.single U j (r j * k * (r j)⁻¹ * k⁻¹) ∈ R
  have h2 := R.mul_mem hr (hRn.conj_mem _ (R.inv_mem hr) (RP.single U j k))
  have h3 : RP.single U j (r j * k * (r j)⁻¹ * k⁻¹) = r * (RP.single U j k * r⁻¹ * (RP.single U j k)⁻¹) := by
    rw [map_mul, ← conj_single, map_inv]
    simp only [mul_assoc]
  rwa [h3]

omit hp hι hn hR [NoMinOrder Λ] in
/-- A proper closed subgroup of `P` does not contain all groups `L` in all coordinates. -/
theorem exists_not_le (hΛ : ∀ l : Λ, ∃ m, l < m) {C : Subgroup (RP J U)} (hC : IsClosed (C : Set (RP J U)))
    (hC1 : C ≠ ⊤) : ∃ (j : J) (l : Λ), ¬ (LL l ⊥ : Subgroup (NN Λ D)).map (RP.single U j) ≤ C := by
  by_contra hno
  push Not at hno
  refine hC1 (eq_top_of_single_mem hU hC fun j g => ?_)
  have hs := (RP.isClosedEmbedding_single (I := J) hU hUc j).continuous
  have h1 : (⨆ i : Idx Λ D, (NN.sg i).range : Subgroup (NN Λ D)) ≤ C.comap (RP.single U j) := by
    refine iSup_le fun i => ?_
    rintro _ ⟨a, rfl⟩
    obtain ⟨m, hm⟩ := hΛ i.lev
    exact hno j m ⟨_, sg_mem_LL_of_lt hm a, rfl⟩
  have h2 : g ∈ closure ((C.comap (RP.single U j) : Subgroup (NN Λ D)) : Set (NN Λ D)) :=
    closure_mono h1 (NN.dense_iSup_sg g)
  have h3 : IsClosed ((C.comap (RP.single U j) : Subgroup (NN Λ D)) : Set (NN Λ D)) := hC.preimage hs
  rwa [h3.closure_eq] at h2

omit hp hι hn hR hUc hU [Countable J] [NoMinOrder Λ] in
/-- The automorphisms of `P` map `CC i l` into `CC j m`, for all coordinates `i` and `j` and all levels `l` and `m`,
if `Λ` is homogeneous. -/
theorem exists_aut (hΛ : ∀ k l : Λ, ∃ q : Λ ≃o Λ, q k = l) (i j : J) (l m : Λ) :
    ∃ ψ : RP J U ≃ₜ* RP J U, (CC U i l).map ψ.toMulEquiv.toMonoidHom ≤ CC U j m := by
  obtain ⟨q, hq⟩ := hΛ l m
  let α (k₀ : J) (q : Λ ≃o Λ) (k : J) : NN Λ D →* NN Λ D := if k = k₀ then (NN.shN q).toMonoidHom else .id _
  have hαc : ∀ k₀ q k, Continuous (α k₀ q k) := fun k₀ q k => by
    by_cases h : k = k₀
    · rw [show α k₀ q k = _ from ite_eq_left h]; exact continuous_shN q
    · rw [show α k₀ q k = _ from ite_eq_right h]; exact continuous_id
  have hαU : ∀ k₀ q, ∀ᶠ k in cofinite, MapsTo (α k₀ q k) (U : Set (NN Λ D)) U := fun k₀ q => by
    filter_upwards [(finite_singleton k₀).compl_mem_cofinite] with k hk x hx
    rw [show α k₀ q k = _ from ite_eq_right hk]; exact hx
  have hsw : Tendsto (Equiv.swap i j) cofinite cofinite := (Equiv.swap i j).injective.tendsto_cofinite
  let f (k₀ : J) (q : Λ ≃o Λ) : RP J U →* RP J U :=
    RestrictedProduct.mapAlongMonoidHom _ _ (Equiv.swap i j) hsw (α k₀ q) (hαU k₀ q)
  have hfc : ∀ k₀ q, Continuous (f k₀ q) := fun k₀ q =>
    RestrictedProduct.mapAlong_continuous _ _ _ hsw _ (hαU k₀ q) (hαc k₀ q)
  have hinv : ∀ (a b : J) (q : Λ ≃o Λ), Equiv.swap i j a = b → ∀ p, f a q⁻¹ (f b q p) = p := by
    intro a b q hab p
    refine DFunLike.ext _ _ fun k => ?_
    change α a q⁻¹ k (α b q (Equiv.swap i j k) (p (Equiv.swap i j (Equiv.swap i j k)))) = p k
    rw [Equiv.swap_apply_self]
    by_cases hk : k = a
    · rw [show α a q⁻¹ k = _ from ite_eq_left hk, show α b q (Equiv.swap i j k) = _ from
        ite_eq_left (by rw [hk, hab])]
      change NN.shN q⁻¹ (NN.shN q (p k)) = p k
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
    · rw [show α a q⁻¹ k = _ from ite_eq_right hk, show α b q (Equiv.swap i j k) = _ from
        ite_eq_right fun h => hk ((Equiv.swap i j).injective (h.trans hab.symm))]
      rfl
  let ψ : RP J U ≃ₜ* RP J U :=
    { toFun := f j q
      invFun := f i q⁻¹
      left_inv := hinv i j q (Equiv.swap_apply_left i j)
      right_inv := fun p => by
        have := hinv j i q⁻¹ (Equiv.swap_apply_right i j) p
        rwa [inv_inv] at this
      map_mul' := map_mul (f j q)
      continuous_toFun := hfc j q
      continuous_invFun := hfc i q⁻¹ }
  refine ⟨ψ, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  change α j q j (p (Equiv.swap i j j)) ∈ LL m ⊥
  rw [show α j q j = _ from ite_eq_left rfl, Equiv.swap_apply_right, ← hq]
  exact shN_mem_LL q hp

/-- **Remark 1.** The group `P` is of stacking type. -/
theorem stackingType [Nonempty Λ] [Nonempty J] (hΛ : ∀ k l : Λ, ∃ q : Λ ≃o Λ, q k = l) (hU' : U = UU ι) :
    StackingType (RP J U) := by
  subst hU'
  have := nontrivial_of_base D
  have hP := RP.tdlcsc (I := J) hU hUc
  have hmax : ∀ l : Λ, ∃ m, l < m := fun l => by
    obtain ⟨k, hk⟩ := exists_lt l
    obtain ⟨q, hq⟩ := hΛ k l
    exact ⟨q l, by have := q.lt_iff_lt.2 hk; rwa [hq] at this⟩
  constructor
  · obtain ⟨j⟩ := ‹Nonempty J›
    obtain ⟨l⟩ := ‹Nonempty Λ›
    have h4 := lemma_4 ι hp hι hn hR l
    have hLn := h4.normal_L
    have hLn' := normal_map_single (U := UU ι) hLn j
    obtain ⟨h5, -⟩ := h4.map_single hU hUc j
    refine ⟨_, _, hLn', h5, ?_, _, h5.normal_K, h5.isClosed_K, fun h => ?_, fun R hRn hRc h => ?_⟩
    · -- the factor is not abelian
      by_contra hab
      refine h4.lt.not_ge fun k hk => centralizer_le ι hp hι hn hR l fun k' hk' => ?_
      have h6 : ∀ a b : Factor ((KK ι l).map (RP.single (UU ι) j)) ((LL l ⊥).map (RP.single (UU ι) j)),
          a * b = b * a := fun a b => by_contra fun h => hab ⟨a, b, h⟩
      have h7 := h6 (QuotientGroup.mk ⟨_, k, hk, rfl⟩) (QuotientGroup.mk ⟨_, k', hk', rfl⟩)
      have h8 := (QuotientGroup.eq (s := ((LL l ⊥).map (RP.single (UU ι) j)).subgroupOf
        ((KK ι l).map (RP.single (UU ι) j)))).1 h7.symm
      have h9 : RP.single (UU ι) j ((k' * k)⁻¹ * (k * k')) ∈ (LL l ⊥).map (RP.single (UU ι) j) := by
        rw [map_mul, map_inv, map_mul, map_mul]; exact h8
      have h10 := hLn.conj_mem _ ((Subgroup.mem_map_iff_mem (single_injective j)).1 h9) (k' * k)
      convert h10 using 1
      group
    · refine h4.lt.not_ge fun k hk => ?_
      have := centralizer_single_le ι hp hι hn hR j l (h ⟨k, hk, rfl⟩)
      change RP.single (UU ι) j k j ∈ LL l ⊥ at this
      rwa [RP.single_same] at this
    · refine map_KK_le ι hp hι hn hR hU hUc hRn hRc fun h' => h fun r hr => ?_
      refine (mem_centralizer_single j).2 fun k _ => ?_
      have h6 : r j ∈ LL l ⊥ := h' hr
      have := mul_mem h6 (hLn.conj_mem _ (inv_mem h6) k)
      simpa only [mul_assoc] using this
  · intro K₁ L₁ K₂ L₂ _ _ h₁ _ hm₁ h₂ _ hm₂
    obtain ⟨N₁, hN₁, hN₁c, hN₁C, hN₁l⟩ := hm₁
    obtain ⟨N₂, hN₂, hN₂c, hN₂C, hN₂l⟩ := hm₂
    set C₁ := factorCentralizer K₁ L₁ with hC₁
    set C₂ := factorCentralizer K₂ L₂ with hC₂
    have hC₁c : IsClosed (C₁ : Set (RP J (UU ι))) := isClosed_factorCentralizer h₁.isClosed_L
    have hC₁n : C₁.Normal := normal_factorCentralizer h₁.normal_K
    -- `C₁ ≤ CC i l`
    obtain ⟨i, l, hil⟩ := exists_not_le hU hUc hmax hC₁c fun h => hN₁C (h ▸ le_top)
    have h3 : C₁ ≤ CC (UU ι) i l := by
      by_contra h
      have hs := RP.isClosedEmbedding_single (I := J) hU hUc i
      refine hN₁C (((hN₁l _ (normal_map_single (LL_normal inferInstance) i)
        (hs.isClosedMap _ (isClosed_LL isClosed_singleton)) hil).trans ?_).trans
        (map_KK_le ι hp hι hn hR hU hUc hC₁n hC₁c h))
      exact Subgroup.map_mono (LL_mono bot_le)
    -- `CC j m ≤ C₂`
    obtain ⟨x, hx, j, i₀, hj⟩ : ∃ x ∈ N₂, ∃ j, ∃ i₀ : Idx Λ D, (x j) i₀ ≠ 1 := by
      by_contra hno
      push Not at hno
      refine hN₂C fun x hx => ?_
      rw [show x = 1 from DFunLike.ext _ _ fun j => NN.ext (hno x hx j)]
      exact one_mem _
    have h4 : CC (UU ι) j i₀.lev ≤ C₂ := by
      by_contra h
      exact hj (mem_LL_bot.1 (hN₂l _ (normal_CC j _) (isClosed_CC j _) h hx) i₀ le_rfl)
    obtain ⟨m, hm⟩ := exists_lt i₀.lev
    obtain ⟨ψ, hψ⟩ := exists_aut (U := UU ι) hΛ i j l m
    refine ⟨ψ, lt_of_le_of_lt ((Subgroup.map_mono h3).trans hψ) (lt_of_lt_of_le ?_ h4)⟩
    refine lt_of_le_of_ne (fun p hp => mem_LL_bot.2 fun k hk => mem_LL_bot.1 hp k (hm.le.trans hk)) fun h => ?_
    obtain ⟨a, ha⟩ := exists_ne (1 : H)
    let k : Idx Λ D := .mk' m 0
    have h5 : RP.single (UU ι) j (NN.sg k a) ∈ CC (UU ι) j i₀.lev := by
      change RP.single (UU ι) j (NN.sg k a) j ∈ LL _ ⊥
      rw [RP.single_same]
      exact sg_mem_LL_of_lt hm a
    rw [← h] at h5
    have h6 := mem_LL_bot.1 h5 k le_rfl
    rw [RP.single_same, NN.sg_same] at h6
    exact ha h6

end Topology

end ElementarySelfChiefFactor
