import Conjectures.ElementarySelfChiefFactor.RestrictedPower

/-!
# The chief factor of Section 3

`H` is a topologically perfect group, `G = NN Λ D` is its wreath power, and `ι : G → H` is an open embedding with
normal image such that every nontrivial closed normal subgroup of `H` contains the image of `G`.  This is the
situation of Lemma 2, where `H = G ⋊ Q`.  For a level `l`, `KK ι l` is the group of all elements with labels 1 above
`l` and with labels in `G` at the level `l`, and `LL l ⊥` is the group of all elements with labels 1 at the
levels `≥ l`.

* `exists_factorIso`: `KK ι l / LL l ⊥` is isomorphic to the local direct product `P` of the copies of `G`
  that belong to the indices of level `l`.
* `lemma_4`: `KK ι l / LL l ⊥` is a chief factor of `G`.
-/

namespace ElementarySelfChiefFactor

open Set Topology Filter SimpleElementaryGroupsRank
open AmenableNonElementaryGroup hiding map_mul

universe u

variable {H : Type u} [Group H] {Λ : Type} [LinearOrder Λ] {D : Base H} (ι : NN Λ D →* H)

/-- The set `J` of the indices of level `l`. -/
abbrev JJ (D : Base H) (l : Λ) : Type u := {i : Idx Λ D // i.lev = l}

/-- The group `K`: labels 1 above the level `l`, and labels in `G` at the level `l`. -/
noncomputable abbrev KK (l : Λ) : Subgroup (NN Λ D) := LL l ι.range

/-- The elements with labels 1 above `l` multiply entrywise at the level `l`. -/
theorem LL_mul {l : Λ} {X : Subgroup H} (g : NN Λ D) {w : NN Λ D} (hw : w ∈ LL l X) {i : Idx Λ D}
    (hi : l ≤ i.lev) : (g * w) i = g i * w i := by
  rw [NN.mul_apply, LL_smul hw hi]

theorem LL_inv {l : Λ} {X : Subgroup H} {w : NN Λ D} (hw : w ∈ LL l X) {i : Idx Λ D} (hi : l ≤ i.lev) :
    w⁻¹ i = (w i)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← LL_mul w (inv_mem hw) hi, mul_inv_cancel]
  rfl

/-- A subgroup that contains `LL l ⊥` contains with `x` every element that has the same labels as `x` at the level
`l` and above. -/
theorem mem_of_label {l : Λ} {R : Subgroup (NN Λ D)} (hR : LL l ⊥ ≤ R) {x y : NN Λ D} (hx : x ∈ LL l ⊤)
    (hy : y ∈ LL l ⊤) (hxR : x ∈ R) (h : ∀ i : Idx Λ D, i.lev = l → y i = x i) : y ∈ R := by
  have h1 : ∀ i : Idx Λ D, l ≤ i.lev → (x⁻¹ * y) i = 1 := fun i hi => by
    rw [LL_mul _ hy hi, LL_inv hx hi, inv_mul_eq_one]
    rcases hi.eq_or_lt with hi | hi
    · exact (h i hi.symm).symm
    · rw [(mem_LL.1 hx).1 i hi, (mem_LL.1 hy).1 i hi]
  have h2 : x⁻¹ * y ∈ R := hR (mem_LL.2 ⟨fun i hi => h1 i hi.le, fun i hi => h1 i hi.ge⟩)
  have := R.mul_mem hxR h2
  rwa [mul_inv_cancel_left] at this

variable [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ]

/-- The compact open subgroup of `G` that defines the local direct product. -/
noncomputable abbrev UU : Subgroup (NN Λ D) := D.U.comap ι

theorem isOpen_UU (hι : IsOpenEmbedding ι) : IsOpen (UU ι : Set (NN Λ D)) :=
  (Base.CompactOpen.isOpen (D := D)).preimage hι.continuous

theorem isCompact_UU (hι : IsOpenEmbedding ι) : IsCompact (UU ι : Set (NN Λ D)) := by
  have h1 : IsClosed (ι.range : Set H) := Subgroup.isClosed_of_isOpen _ (by
    rw [MonoidHom.coe_range]; exact hι.isOpen_range)
  rw [MonoidHom.coe_range] at h1
  exact (IsClosedEmbedding.mk hι.isEmbedding h1).isCompact_preimage (Base.CompactOpen.isCompact (D := D))

/-- The map from `K` onto the local direct product `P` is a continuous open surjection with kernel `L`. -/
theorem exists_labelMap (hι : IsOpenEmbedding ι) (l : Λ) :
    ∃ q : KK ι l →* RP (JJ D l) (UU ι), IsOpenQuotientMap q ∧ (LL l ⊥ : Subgroup (NN Λ D)).subgroupOf (KK ι l) = q.ker ∧
      ∀ (k : KK ι l) (j : JJ D l), ι (q k j) = (k : NN Λ D) j.1 := by
  have hU := isOpen_UU ι hι
  have hUc := isCompact_UU ι hι
  have := RP.tdlcsc (I := JJ D l) hU hUc
  have hrc : IsClosed (ι.range : Set H) := Subgroup.isClosed_of_isOpen _ (by
    rw [MonoidHom.coe_range]; exact hι.isOpen_range)
  have hKc : IsClosed (KK ι l : Set (NN Λ D)) := isClosed_LL hrc
  have := TDLCSC.of_isClosed hKc
  let e : NN Λ D ≃* ι.range := MonoidHom.ofInjective hι.injective
  have he : ∀ x : ι.range, ι (e.symm x) = x := fun x => congrArg Subtype.val (e.apply_symm_apply x)
  let q₀ : KK ι l → RP (JJ D l) (UU ι) := fun k =>
    ⟨fun j => e.symm ⟨(k : NN Λ D) j.1, (mem_LL.1 k.2).2 j.1 j.2⟩,
      ((k : NN Λ D).fin.preimage Subtype.val_injective.injOn).subset fun j hj hj' => hj (by
        change ι _ ∈ D.U
        rw [he]; exact hj')⟩
  have hq₀ : ∀ (k : KK ι l) (j : JJ D l), ι (q₀ k j) = (k : NN Λ D) j.1 := fun k j => he _
  let q : KK ι l →* RP (JJ D l) (UU ι) := MonoidHom.mk' q₀ fun a b => by
    refine DFunLike.ext _ _ fun j => hι.injective ?_
    change ι (q₀ (a * b) j) = ι (q₀ a j * q₀ b j)
    rw [map_mul, hq₀, hq₀, hq₀]
    exact LL_mul _ b.2 j.2.ge
  have hq : ∀ (k : KK ι l) (j : JJ D l), ι (q k j) = (k : NN Λ D) j.1 := hq₀
  have hqc : Continuous q := by
    refine continuous_of_continuousAt_one q ?_
    let S : Subgroup (KK ι l) := (NN.wU Λ D).subgroupOf (KK ι l)
    have hS : IsOpen (S : Set (KK ι l)) := (NN.isOpen_of_wU_le le_rfl).preimage continuous_subtype_val
    have h1 : Continuous fun s : S => q s := by
      let f : S → JJ D l → UU ι := fun s j => ⟨q s j, by
        change ι _ ∈ D.U
        rw [hq]; exact s.2 j.1⟩
      have hf : Continuous f := by
        refine continuous_pi fun j => Continuous.subtype_mk (hι.isInducing.continuous_iff.2 ?_) _
        refine ((continuous_label j.1).comp (continuous_subtype_val.comp continuous_subtype_val)).congr fun s => ?_
        exact (hq s j).symm
      exact (RP.isOpenEmbedding_incl hU).continuous.comp hf
    exact (hS.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (1 : S))).1 h1.continuousAt
  have hqs : Function.Surjective q := by
    intro p
    let a : Idx Λ D → H := fun i => if h : i.lev = l then ι (p ⟨i, h⟩) else 1
    have ha : ∀ j : JJ D l, a j.1 = ι (p j) := fun j => dite_eq_left j.2
    have hfin : {i | a i ∉ D.U}.Finite := by
      have h1 : {j | p j ∉ UU ι}.Finite := p.2
      refine (h1.image Subtype.val).subset fun i hi => ?_
      by_cases h : i.lev = l
      · exact ⟨⟨i, h⟩, fun h' => hi (by rw [ha ⟨i, h⟩]; exact h'), rfl⟩
      · exact absurd (by rw [show a i = 1 from dite_eq_right h]; exact one_mem _) hi
    refine ⟨⟨⟨a, hfin⟩, mem_LL.2 ⟨fun i hi => dite_eq_right hi.ne', fun i hi => ?_⟩⟩, ?_⟩
    · exact ⟨p ⟨i, hi⟩, (ha ⟨i, hi⟩).symm⟩
    · exact DFunLike.ext _ _ fun j => hι.injective ((hq _ j).trans (ha j))
  refine ⟨q, ⟨hqs, hqc, MonoidHom.isOpenMap_of_sigmaCompact q hqs hqc⟩, ?_, hq⟩
  ext k
  rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, mem_LL]
  constructor
  · refine fun h => DFunLike.ext _ _ fun j => hι.injective ?_
    rw [hq, h.2 j.1 j.2]
    exact (map_one ι).symm
  · refine fun h => ⟨(mem_LL.1 k.2).1, fun i hi => ?_⟩
    rw [Subgroup.mem_bot, ← hq k ⟨i, hi⟩, h]
    exact map_one ι

variable (hp : TopPerfect H) (hι : IsOpenEmbedding ι) (hn : ι.range.Normal)
  (hR : ∀ R : Subgroup H, R.Normal → IsClosed (R : Set H) → R ≠ ⊥ → ι.range ≤ R)
include hp hι hn hR

/-- **Lemma 4.** `K/L` is a chief factor of `G`. -/
theorem lemma_4 [NoMinOrder Λ] [Nonempty Λ] (l : Λ) : IsChiefFactor (KK ι l) (LL l ⊥ : Subgroup (NN Λ D)) := by
  classical
  have := nontrivial_of_base D
  have hrc : IsClosed (ι.range : Set H) := Subgroup.isClosed_of_isOpen _ (by
    rw [MonoidHom.coe_range]; exact hι.isOpen_range)
  have hKn : (KK ι l).Normal := LL_normal hn
  have hLn : (LL l ⊥ : Subgroup (NN Λ D)).Normal := LL_normal inferInstance
  have hLK : LL l ⊥ ≤ KK ι l := LL_mono bot_le
  obtain ⟨a, ha⟩ := exists_ne (1 : H)
  let i₀ : Idx Λ D := .mk' l 0
  have hg₀ : NN.sg i₀ a ≠ 1 := fun h => ha (NN.sg_injective i₀ (h.trans (map_one _).symm))
  refine ⟨hKn, hLn, isClosed_LL hrc, isClosed_LL isClosed_singleton, lt_of_le_of_ne hLK fun h => ?_,
    fun R hRn hRc hLR hRK => ?_⟩
  · have h0 : NN.sg i₀ (ι (NN.sg i₀ a)) ∈ KK ι l := by
      refine sg_mem_LL ?_ ?_
      · rfl
      · exact ⟨NN.sg i₀ a, rfl⟩
    have h1 : NN.sg i₀ (ι (NN.sg i₀ a)) ∈ LL l ⊥ := h.ge h0
    have h2 := (mem_LL.1 h1).2 i₀ rfl
    rw [NN.sg_same, Subgroup.mem_bot] at h2
    exact hg₀ (hι.injective (h2.trans (map_one ι).symm))
  · by_cases hRL : R = LL l ⊥
    · exact .inl hRL
    right
    -- an element of `R` with a nontrivial label at an index `j` of level `l`
    obtain ⟨r, hr, j, hj, hrj⟩ : ∃ r ∈ R, ∃ j : Idx Λ D, j.lev = l ∧ r j ≠ 1 := by
      by_contra hno
      push Not at hno
      exact hRL (le_antisymm (fun r hr => mem_LL.2 ⟨(mem_LL.1 (hRK hr)).1, hno r hr⟩) hLR)
    obtain ⟨g, hg⟩ := (mem_LL.1 (hRK hr)).2 j hj
    obtain ⟨h, hh⟩ : ∃ h, h * g ≠ g * h := by
      by_contra hno
      push Not at hno
      refine hrj ?_
      have h1 : g ∈ Subgroup.center (NN Λ D) := Subgroup.mem_center_iff.2 hno
      rw [center_eq_bot hp, Subgroup.mem_bot] at h1
      rw [← hg, h1, map_one]
    have hsg : ∀ b : H, NN.sg j b ∈ LL l ⊤ := fun b => sg_mem_LL hj trivial
    have hrT : r ∈ LL l ⊤ := LL_mono le_top (hRK hr)
    have hLT : (LL l ⊤ : Subgroup (NN Λ D)).Normal := LL_normal inferInstance
    -- the commutator with an element of `H^[j]` lies in `G^[j]` modulo `L`
    have hc : NN.sg j (ι (h * g * h⁻¹ * g⁻¹)) ∈ R := by
      refine mem_of_label hLR (x := NN.sg j (ι h) * r * (NN.sg j (ι h))⁻¹ * r⁻¹) (mul_mem (hLT.conj_mem _ hrT _)
        (inv_mem hrT)) (hsg _) (mul_mem (hRn.conj_mem _ hr _) (inv_mem hr)) fun i hi => ?_
      rw [LL_mul _ (inv_mem hrT) hi.ge, LL_mul _ (inv_mem (hsg _)) hi.ge, LL_mul _ hrT hi.ge, LL_inv hrT hi.ge,
        LL_inv (hsg _) hi.ge]
      by_cases hij : i = j
      · subst hij
        rw [NN.sg_same, NN.sg_same, ← hg]
        simp only [map_mul, map_inv]
      · rw [NN.sg_ne hij, NN.sg_ne hij, one_mul, inv_one, mul_one, mul_inv_cancel]
    have hsj : ∀ x : NN Λ D, NN.sg j (ι x) ∈ R := by
      intro x
      refine hR (R.comap (NN.sg j)) (hRn.comap _) (hRc.preimage (NN.isClosedEmbedding_sg j).continuous) (fun h1 => ?_)
        ⟨x, rfl⟩
      have h2 : ι (h * g * h⁻¹ * g⁻¹) ∈ R.comap (NN.sg j) := hc
      rw [h1, Subgroup.mem_bot, ← map_one ι] at h2
      have h3 := hι.injective h2
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h3
      exact hh h3
    have hs : ∀ (i : Idx Λ D), i.lev = l → ∀ x : NN Λ D, NN.sg i (ι x) ∈ R := fun i hi x => by
      obtain ⟨y, hy, hy'⟩ := NN.exists_smul_idx (hj.trans hi.symm)
      rw [← hy, ← NN.conj_sg hy']
      exact hRn.conj_mem _ (hsj x) y
    -- the image of `R` in `P` is closed and contains the coordinate subgroups
    obtain ⟨q, hq, hqk, hqi⟩ := exists_labelMap ι hι l
    have hker : ∀ x y : KK ι l, q x = q y → (y : NN Λ D) ∈ R → (x : NN Λ D) ∈ R := fun x y hxy hy => by
      have h1 : y⁻¹ * x ∈ q.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]
      rw [← hqk] at h1
      have h2 := R.mul_mem hy (hLR h1)
      change (y : NN Λ D) * ((y : NN Λ D)⁻¹ * x) ∈ R at h2
      rwa [mul_inv_cancel_left] at h2
    let S : Subgroup (RP (JJ D l) (UU ι)) := (R.subgroupOf (KK ι l)).map q
    have hSc : IsClosed (S : Set (RP (JJ D l) (UU ι))) := by
      rw [← hq.isQuotientMap.isClosed_preimage]
      convert hRc.preimage (continuous_subtype_val (p := (· ∈ KK ι l))) using 1
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        exact hker x y hxy.symm hy
      · exact fun hx => ⟨x, hx, rfl⟩
    have hST : S = ⊤ := eq_top_of_single_mem (isOpen_UU ι hι) hSc fun i x => by
      refine ⟨⟨NN.sg i.1 (ι x), sg_mem_LL i.2 ⟨x, rfl⟩⟩, hs i.1 i.2 x, DFunLike.ext _ _ fun m => hι.injective ?_⟩
      rw [hqi]
      by_cases hm : m = i
      · subst hm
        exact (NN.sg_same _ _).trans (congrArg ι (RP.single_same m x).symm)
      · refine (NN.sg_ne (fun h => hm (Subtype.ext h)) _).trans ((map_one ι).symm.trans (congrArg ι ?_))
        exact (RP.single_ne hm x).symm
    refine le_antisymm hRK fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ : q ⟨x, hx⟩ ∈ S := hST ▸ trivial
    exact hker ⟨x, hx⟩ y hxy.symm hy

end ElementarySelfChiefFactor
