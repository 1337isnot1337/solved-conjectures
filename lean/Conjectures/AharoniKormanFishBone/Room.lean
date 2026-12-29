import Conjectures.AharoniKormanFishBone.Partitions
import Conjectures.AharoniKormanFishBone.StableSets

/-!
# Ends of both types and countable posets

Lemma 15, (8.1), (8.2) and Proposition 17 of the written proof. Ends of both types are treated
together: `false` stands for a down-end and `true` for an up-end.
-/

set_option linter.unusedSectionVars false

universe u

namespace AharoniKormanFishBone

open Cardinal Set

variable {P : Type u} [PartialOrder P] {κ ν : Cardinal.{u}}

/-- A `κ`-end of the given type. -/
def BEnd (κ : Cardinal.{u}) : Bool → Set P → Prop
  | false, e => DEnd κ e
  | true, e => UEnd κ e

/-- `V⁻(e)`. -/
def low (V : Set P) : Bool → Set P → Set P
  | false, e => V ∩ Lo e
  | true, e => V ∩ Dn e

/-- `V^≥(e)`. -/
def high (V : Set P) : Bool → Set P → Set P
  | false, e => V ∩ Up e
  | true, e => V ∩ Hi e

/-- `R(e, t)`, taken in `V`. -/
def Rg (V : Set P) : Bool → Set P → P → Set P
  | false, e, t => {v ∈ V | v ∈ Up e ∧ v ≤ t}
  | true, e, t => {v ∈ V | v ∈ Dn e ∧ t ≤ v}

/-- Equivalence of ends. Ends of different types are not equivalent. -/
def Equi : Bool → Set P → Bool → Set P → Prop
  | false, e, false, f => Up e = Up f
  | true, e, true, f => Dn e = Dn f
  | _, _, _, _ => False

/-- The set of all terms of `e` that are not earlier than `t`. -/
def tl : Bool → Set P → P → Set P
  | false, e, t => e ∩ Iic t
  | true, e, t => e ∩ Ici t

variable {b b' : Bool} {V W e f T : Set P} {t s x q : P}

lemma BEnd.ne (h : BEnd κ b e) : e.Nonempty := by cases b <;> exact h.1

lemma BEnd.mono {μ : Cardinal.{u}} (h : BEnd κ b e) (hμ : μ ≤ κ) : BEnd μ b e := by
  cases b
  · exact DEnd.mono h hμ
  · exact ⟨h.1, h.2.1, fun t ht => hμ.trans (h.2.2 t ht)⟩

lemma BEnd.card_tl (h : BEnd κ b e) (ht : t ∈ e) : κ ≤ #(tl b e t) := by
  cases b <;> exact h.2.2 t ht

lemma BEnd.card_le (h : BEnd κ b e) : κ ≤ #e := by
  obtain ⟨t, ht⟩ := h.ne
  refine (h.card_tl ht).trans (mono_card ?_)
  cases b <;> exact inter_subset_left

lemma Rg_sub : Rg V b e t ⊆ V := by cases b <;> exact fun _ hv => hv.1

lemma tl_sub_Rg (he : e ⊆ V) : tl b e t ⊆ Rg V b e t := by
  cases b
  · exact fun x hx => ⟨he hx.1, subset_Up e hx.1, hx.2⟩
  · exact fun x hx => ⟨he hx.1, subset_Dn e hx.1, hx.2⟩

lemma mem_tl_self (ht : t ∈ e) : t ∈ tl b e t := by
  cases b <;> exact ⟨ht, le_refl t⟩

lemma tl_sub : tl b e t ⊆ e := by cases b <;> exact inter_subset_left

/-- `R(e, s) ⊆ R(e, t)` for later terms `s`. -/
lemma Rg_mono (hs : s ∈ tl b e t) : Rg V b e s ⊆ Rg V b e t := by
  cases b
  · exact fun x hx => ⟨hx.1, hx.2.1, le_trans hx.2.2 hs.2⟩
  · exact fun x hx => ⟨hx.1, hx.2.1, le_trans hs.2 hx.2.2⟩

/-- A common later term. -/
lemma BEnd.common (h : BEnd κ b e) (ht : t ∈ e) (hs : s ∈ e) :
    ∃ r ∈ e, r ∈ tl b e t ∧ r ∈ tl b e s := by
  cases b
  · rcases h.2.1 t ht s hs with h1 | h1
    · exact ⟨t, ht, ⟨ht, le_refl t⟩, ⟨ht, h1⟩⟩
    · exact ⟨s, hs, ⟨hs, h1⟩, ⟨hs, le_refl s⟩⟩
  · rcases h.2.1 t ht s hs with h1 | h1
    · exact ⟨s, hs, ⟨hs, h1⟩, ⟨hs, le_refl s⟩⟩
    · exact ⟨t, ht, ⟨ht, le_refl t⟩, ⟨ht, h1⟩⟩

/-- (8.1). -/
lemma Rg_subset_I (h : ∀ s ∈ tl b e t, s ∈ I q) (ht : t ∈ e) : Rg V b e t ⊆ I q := by
  cases b
  · rintro v ⟨-, ⟨s, hs, hsv⟩, hvt⟩
    refine ⟨fun h1 => (h t ⟨ht, le_refl t⟩).1 (h1.trans hvt), fun h1 => ?_⟩
    by_cases hst : s ≤ t
    · exact (h s ⟨hs, hst⟩).2 (hsv.trans h1)
    · exact hst (hsv.trans hvt)
  · rintro v ⟨-, ⟨s, hs, hsv⟩, hvt⟩
    refine ⟨fun h1 => ?_, fun h1 => (h t ⟨ht, le_refl t⟩).2 (hvt.trans h1)⟩
    by_cases hst : t ≤ s
    · exact (h s ⟨hs, hst⟩).1 (h1.trans hsv)
    · exact hst (hvt.trans hsv)

/-- (3.1) for ends of both types, in terms of the sets `R(e, t)`. -/
lemma trichotomy (hx : x ∈ V) :
    x ∈ low V b e ∨ x ∈ high V b e ∨ ∃ t ∈ e, (∀ s ∈ tl b e t, s ∈ I x) ∧ Rg V b e t ⊆ I x := by
  cases b
  · by_cases h1 : x ∈ Lo e
    · exact Or.inl ⟨hx, h1⟩
    by_cases h2 : x ∈ Up e
    · exact Or.inr (Or.inl ⟨hx, h2⟩)
    · obtain ⟨t, ht, h3⟩ := ParD.tail ⟨h2, h1⟩
      have h4 : ∀ s ∈ tl false e t, s ∈ I x := fun s hs => h3 s hs.1 hs.2
      exact Or.inr (Or.inr ⟨t, ht, h4, Rg_subset_I h4 ht⟩)
  · by_cases h1 : x ∈ Dn e
    · exact Or.inl ⟨hx, h1⟩
    by_cases h2 : x ∈ Hi e
    · exact Or.inr (Or.inl ⟨hx, h2⟩)
    · obtain ⟨t, ht, h3⟩ := ParU.tail ⟨h1, h2⟩
      have h4 : ∀ s ∈ tl true e t, s ∈ I x := fun s hs => h3 s hs.1 hs.2
      exact Or.inr (Or.inr ⟨t, ht, h4, Rg_subset_I h4 ht⟩)

lemma low_sub : low V b e ⊆ V := by cases b <;> exact inter_subset_left

lemma low_closed (hx : x ∈ low V b e) {y : P} (hy : y ∈ V) (h : y ≤ x) : y ∈ low V b e := by
  cases b
  · exact ⟨hy, Lo_closed hx.2 h⟩
  · exact ⟨hy, Dn_closed hx.2 h⟩

lemma low_lt_high {y : P} (hx : x ∈ low V b e) (hy : y ∈ high V b e) : x < y := by
  cases b
  · exact Lo_lt_Up hx.2 hy.2
  · obtain ⟨t, ht, h⟩ := hx.2
    exact h.trans_lt (hy.2 t ht)

lemma low_mono (he : e.Nonempty) (h : e ⊆ low V b' f) : low V b e ⊆ low V b' f := by
  intro x hx
  cases b
  · obtain ⟨t, ht⟩ := he
    exact low_closed (h ht) hx.1 (hx.2 t ht).le
  · obtain ⟨t, ht, hxt⟩ := hx.2
    exact low_closed (h ht) hx.1 hxt

/-! ### Equivalence -/

lemma Equi.type_eq (h : Equi b e b' f) : b = b' := by
  cases b <;> cases b' <;> first | rfl | exact h.elim

lemma Equi.refl (b : Bool) (e : Set P) : Equi b e b e := by cases b <;> rfl

lemma Equi.symm (h : Equi b e b' f) : Equi b' f b e := by
  cases b <;> cases b' <;> first | exact Eq.symm h | exact h.elim

lemma Equi.trans {b'' : Bool} {g : Set P} (h : Equi b e b' f) (h' : Equi b' f b'' g) :
    Equi b e b'' g := by
  cases b <;> cases b' <;> cases b'' <;>
    first | exact Eq.trans h h' | exact h.elim | exact h'.elim

lemma Equi.low_eq (h : Equi b e b f) : low V b e = low V b f := by
  cases b
  · exact congrArg (V ∩ ·) (Lo_eq_of_Up_eq h)
  · exact congrArg (V ∩ ·) h

/-- Terms of equivalent ends: `R(f, s) ⊆ R(e, t)` for all late `s`. -/
lemma Equi.exists_Rg (h : Equi b e b f) (ht : t ∈ e) : ∃ s ∈ f, Rg V b f s ⊆ Rg V b e t := by
  cases b
  · obtain ⟨s, hs, hst⟩ := (show Up e = Up f from h) ▸ subset_Up e ht
    exact ⟨s, hs, fun x hx => ⟨hx.1, (show Up e = Up f from h).symm ▸ hx.2.1, hx.2.2.trans hst⟩⟩
  · obtain ⟨s, hs, hst⟩ := (show Dn e = Dn f from h) ▸ subset_Dn e ht
    exact ⟨s, hs, fun x hx => ⟨hx.1, (show Dn e = Dn f from h).symm ▸ hx.2.1, hst.trans hx.2.2⟩⟩

lemma BEnd.colour (hκ : ℵ₀ ≤ κ) (h : BEnd κ b e) {n : ℕ} (c : P → Fin n) :
    ∃ i, BEnd κ b (e ∩ c ⁻¹' {i}) ∧ Equi b (e ∩ c ⁻¹' {i}) b e := by
  cases b
  · exact DEnd.colour hκ h c
  · exact UEnd.colour hκ h c

lemma BEnd.tail (hκ : ℵ₀ ≤ κ) (h : BEnd κ b e) (ht : t ∈ e) :
    BEnd κ b (tl b e t) ∧ Equi b (tl b e t) b e := by
  cases b
  · exact DEnd.tail hκ h ht
  · exact UEnd.tail hκ h ht

lemma exists_bEnd [ChainCover P] (hκ : ℵ₀ ≤ κ) {X : Set P} (hX : κ ≤ #X) :
    ∃ (b : Bool) (e : Set P), e ⊆ X ∧ BEnd κ b e := by
  obtain ⟨e, he, h | h⟩ := exists_end hκ hX
  · exact ⟨false, e, he, h⟩
  · exact ⟨true, e, he, h⟩

/-! ### Lemma 15 and extensions to unstable elements -/

/-- **Lemma 15(1).** -/
theorem lemma_15_1 [ChainCover P] (hν : ℵ₀ ≤ ν) {φ : P → P} (hTV : T ⊆ V)
    (hT : ∀ t ∈ T, #(I t ∩ T : Set P) < ν) (hφ : SpinePartition T φ) (heT : e ⊆ T)
    (he : BEnd ν b e) (ht : t ∈ e) : ν ≤ #(Ins T φ (Rg V b e t)) := by
  set X := Rg V b e t ∩ T
  have hX : ν ≤ #X := (he.card_tl ht).trans (mono_card fun x hx =>
    ⟨tl_sub_Rg (heT.trans hTV) hx, heT (tl_sub hx)⟩)
  have h1 := hφ.card_image hν (inter_subset_right : X ⊆ T) hX
  by_contra hlt
  have h2 : φ '' X ⊆ Ins T φ (Rg V b e t) ∪ φ '' (I t ∩ T) := by
    rintro _ ⟨x, ⟨hx, hxT⟩, rfl⟩
    by_cases h3 : cls T φ (φ x) ⊆ Rg V b e t
    · exact Or.inl ⟨hφ.idx_mem hxT, h3⟩
    · obtain ⟨a, ⟨haT, hax⟩, ha⟩ := not_subset.1 h3
      have hne : a ≠ x := fun h => ha (h ▸ hx)
      have haI := hφ.anti a haT x hxT hax hne
      refine Or.inr ⟨a, ⟨?_, haT⟩, hax⟩
      have hpar : ¬ ∃ s ∈ e, ∀ r ∈ tl b e s, r ∈ I a := by
        rintro ⟨s, hs, h4⟩
        exact absurd (hT a haT) (not_lt.2 ((he.card_tl hs).trans
          (mono_card fun r hr => ⟨h4 r hr, heT (tl_sub hr)⟩)))
      have htri := (trichotomy (e := e) (b := b) (hTV haT)).imp_right fun h =>
        h.resolve_right fun ⟨s, hs, h4, _⟩ => hpar ⟨s, hs, h4⟩
      cases b
      · rcases htri with h4 | h4
        · exact absurd (Lo_lt_Up h4.2 hx.2.1).le haI.1
        · refine ⟨fun h5 => haI.2 (hx.2.2.trans h5), fun h5 => ha ⟨h4.1, h4.2, h5⟩⟩
      · rcases htri with h4 | h4
        · refine ⟨fun h5 => ha ⟨h4.1, h4.2, h5⟩, fun h5 => haI.1 (h5.trans hx.2.2)⟩
        · obtain ⟨s, hs, hxs⟩ := hx.2.1
          exact absurd (hxs.trans_lt (h4.2 s hs)).le haI.2
  exact absurd (h1.trans (mono_card h2)) (not_le.2 (union_lt hν (not_le.1 hlt)
    (mk_image_le.trans_lt (hT t (heT ht)))))

/-- **Lemma 15(2).** -/
theorem lemma_15_2 [ChainCover P] (hν : ℵ₀ ≤ ν) {φ : P → P}
    (hT : ∀ t ∈ T, #(I t ∩ T : Set P) < ν) (hφ : SpinePartition T φ)
    (hq : ν ≤ #(I q ∩ T : Set P)) : ν ≤ #(Ins T φ (I q)) := by
  obtain ⟨b, e, he, he'⟩ := exists_bEnd hν hq
  obtain ⟨t, ht⟩ := he'.ne
  exact (lemma_15_1 hν (subset_univ T) hT hφ (fun x hx => (he hx).2) he' ht).trans
    (mono_card (Ins_mono (Rg_subset_I (fun s hs => (he (tl_sub hs)).1) ht)))

/-- Lemma 16 for one cardinal. -/
lemma lemma_16_one {φ : P → P} (hφ : SpinePartition T φ) (hν : ℵ₀ ≤ ν) {R : Set P}
    (hRT : Disjoint R T) (hR : #R ≤ ν) (H : P → Set P)
    (hH : ∀ q ∈ R, H q ⊆ Ins T φ (I q) ∧ ν ≤ #(H q)) (𝓗 : Set (Set P))
    (h𝓗 : #𝓗 ≤ ν) (h𝓗' : ∀ K ∈ 𝓗, K ⊆ Idx T φ ∧ ν ≤ #K) :
    ∃ φ', SpinePartition (T ∪ R) φ' ∧ EqOn φ' φ T ∧ (∀ q ∈ R, φ' q ∈ H q) ∧
      ∀ K ∈ 𝓗, ν ≤ #{c ∈ K | cls (T ∪ R) φ' c = cls T φ c} := by
  have h := lemma_16 (ι := Unit) hφ (fun _ => ν) (fun _ => hν) (fun _ => R) (fun _ => hRT)
    (fun _ => hR) H (fun _ => hH) (fun _ => 𝓗) (fun _ => h𝓗) (fun _ => h𝓗')
  rw [iUnion_const] at h
  obtain ⟨φ', h1, h2, h3, h4⟩ := h
  exact ⟨φ', h1, h2, h3 (), h4 ()⟩

/-- A class that has not changed is still contained in the same sets. -/
lemma Ins_of_cls_eq {T' X : Set P} {φ φ' : P → P} {c : P} (hc : c ∈ Ins T φ X)
    (h : cls T' φ' c = cls T φ c) : c ∈ Ins T' φ' X := by
  have h1 : c ∈ cls T' φ' c := by rw [h]; exact ⟨hc.1.1, hc.1.2⟩
  exact ⟨⟨h1.1, h1.2⟩, by rw [h]; exact hc.2⟩

/-- (8.2) in a stronger form: let every element of `T` be incomparable to fewer than `ν` elements of
`T`. A spine partition of `T` extends to at most `ν` attacked elements, and many classes in given
families do not change. -/
lemma extend_attacked [ChainCover P] {φ : P → P} (hφ : SpinePartition T φ) (hν : ℵ₀ ≤ ν)
    (hT : ∀ t ∈ T, #(I t ∩ T : Set P) < ν) {R : Set P} (hRT : Disjoint R T) (hR : #R ≤ ν)
    (hq : ∀ q ∈ R, ν ≤ #(I q ∩ T : Set P)) (𝓗 : Set (Set P))
    (h𝓗 : #𝓗 ≤ ν) (h𝓗' : ∀ K ∈ 𝓗, K ⊆ Idx T φ ∧ ν ≤ #K) :
    ∃ φ', SpinePartition (T ∪ R) φ' ∧ EqOn φ' φ T ∧ (∀ q ∈ R, φ' q ∈ Idx T φ) ∧
      ∀ K ∈ 𝓗, ν ≤ #{c ∈ K | cls (T ∪ R) φ' c = cls T φ c} := by
  obtain ⟨φ', h1, h2, h3, h4⟩ := lemma_16_one hφ hν hRT hR (fun q => Ins T φ (I q))
    (fun q hq' => ⟨le_rfl, lemma_15_2 hν hT hφ (hq q hq')⟩) 𝓗 h𝓗 h𝓗'
  exact ⟨φ', h1, h2, fun q hq => (h3 q hq).1, h4⟩

/-- (8.2). -/
theorem hasSpine_of_stable [ChainCover P] {Q : Set P} (hκ : ℵ₀ ≤ κ) (hQ : #Q ≤ κ)
    (hT : Stable κ Q T) (h : HasSpine T) : HasSpine Q := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', h1, -⟩ := extend_attacked hφ hκ (fun t ht => hT.lt ht) (R := Q \ T)
    disjoint_sdiff_left ((mono_card sdiff_subset).trans hQ) (fun q hq => hT.le hq.1 hq.2) ∅
    (by simp) (by simp)
  rw [union_sdiff_cancel hT.subset] at h1
  exact ⟨φ', h1⟩

/-! ### Countable posets -/

/-- Finite posets have spines. -/
lemma hasSpine_finset (F : Finset P) : HasSpine (F : Set P) := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    subst hn
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨id, ⟨by simp, by simp, by simp, by simp⟩⟩
    let M := F.filter fun x => ∀ y ∈ F, x ≤ y → y ≤ x
    obtain ⟨m₀, hm₀⟩ := F.exists_maximal hne
    have hm₀M : m₀ ∈ M := Finset.mem_filter.2 ⟨hm₀.1, fun y hy h => hm₀.2 hy h⟩
    have hMF : M ⊆ F := Finset.filter_subset _ _
    obtain ⟨φ, hφ⟩ := ih (F \ M).card (Finset.card_lt_card
      (Finset.sdiff_ssubset hMF ⟨m₀, hm₀M⟩)) (F \ M) rfl
    -- a maximal element above all indices
    obtain ⟨m, hm, hm'⟩ : ∃ m ∈ M, ∀ c ∈ Idx ((F \ M : Finset P) : Set P) φ, c ≤ m := by
      let C := (F \ M).filter fun c => φ c = c
      rcases C.eq_empty_or_nonempty with h0 | h0
      · refine ⟨m₀, hm₀M, fun c hc => ?_⟩
        have : c ∈ C := Finset.mem_filter.2 ⟨Finset.mem_coe.1 hc.1, hc.2⟩
        simp [h0] at this
      · obtain ⟨c, hc⟩ := C.exists_maximal h0
        have hcF : c ∈ F := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hc.1).1).1
        obtain ⟨m, hcm, hm⟩ := F.exists_le_maximal hcF
        refine ⟨m, Finset.mem_filter.2 ⟨hm.1, fun y hy h => hm.2 hy h⟩, fun d hd => ?_⟩
        have hd' : d ∈ C := Finset.mem_filter.2 ⟨Finset.mem_coe.1 hd.1, hd.2⟩
        rcases hφ.idx_chain hd ⟨Finset.mem_coe.2 (Finset.mem_filter.1 hc.1).1,
          (Finset.mem_filter.1 hc.1).2⟩ with h | h
        · exact h.trans hcm
        · exact (hc.2 hd' h).trans hcm
    have hM : SpinePartition (M : Set P) fun _ => m := ⟨fun x _ => hm, fun x _ => rfl,
      fun x _ y _ => Or.inl le_rfl, fun x hx y hy _ hxy => by
        have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
        have hy' := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
        exact ⟨fun h => hxy (h.antisymm (hx'.2 y hy'.1 h)),
          fun h => hxy ((hy'.2 x hx'.1 h).antisymm h)⟩⟩
    obtain ⟨h, h1, -⟩ := hφ.glue hM (by
      rw [Finset.disjoint_coe]; exact Finset.sdiff_disjoint) fun c hc d hd => by
        have h2 : m = d := hd.2
        exact Or.inl (h2 ▸ hm' c hc)
    refine ⟨h, ?_⟩
    rwa [← Finset.coe_union, Finset.sdiff_union_of_subset hMF] at h1

/-- Zaguia's theorem: a set in which every element is incomparable to finitely many others has a
spine. -/
theorem hasSpine_of_finite_I (hT : ∀ t ∈ T, (I t ∩ T).Finite) : HasSpine T := by
  classical
  let β : T → Type u := fun x => {y : P // y ∈ insert x.1 (I x.1 ∩ T)}
  have hfin : ∀ x, Finite (β x) := fun x => ((hT x.1 x.2).insert _)
  choose φ hφ using fun F : Finset T => hasSpine_finset (F.image Subtype.val)
  let g : Finset T → ∀ x, β x := fun F x =>
    if h : x ∈ F then ⟨φ F x.1, by
      have hx : x.1 ∈ ((F.image Subtype.val : Finset P) : Set P) :=
        Finset.mem_coe.2 (Finset.mem_image_of_mem _ h)
      rcases (hφ F).eq_or_mem_I hx with h1 | h1
      · exact Or.inl h1
      · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ((hφ F).maps _ hx))
        exact Or.inr ⟨h1, hy ▸ y.2⟩⟩ else ⟨x.1, Or.inl rfl⟩
  obtain ⟨χ, hχ⟩ := Finset.rado_selection g
  have hχT : ∀ x, (χ x).1 ∈ T := fun x => by
    rcases (χ x).2 with h | h
    · rw [h]; exact x.2
    · exact h.2
  have key : ∀ E : Finset T, ∃ F : Finset T, E ⊆ F ∧ ∀ x ∈ E, (χ x).1 = φ F x.1 := by
    intro E
    obtain ⟨F, h1, h2⟩ := hχ E
    refine ⟨F, h1, fun x hx => ?_⟩
    rw [h2 x hx]
    simp only [g, h1 hx, dite_true]
  have hcoe : ∀ {F : Finset T} {x : T}, x ∈ F →
      x.1 ∈ ((F.image Subtype.val : Finset P) : Set P) := fun h =>
    Finset.mem_coe.2 (Finset.mem_image_of_mem _ h)
  let ψ : P → P := fun x => if h : x ∈ T then (χ ⟨x, h⟩).1 else x
  have hψ : ∀ x (hx : x ∈ T), ψ x = (χ ⟨x, hx⟩).1 := fun x hx => dite_eq_left hx
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hψ x hx]; exact hχT _
  · intro x hx
    obtain ⟨F, h1, h2⟩ := key {⟨x, hx⟩, ⟨_, hχT ⟨x, hx⟩⟩}
    rw [hψ x hx, hψ _ (hχT _), h2 ⟨_, hχT ⟨x, hx⟩⟩ (by simp), h2 ⟨x, hx⟩ (by simp)]
    exact (hφ F).idem x (hcoe (h1 (by simp : (⟨x, hx⟩ : T) ∈ _)))
  · intro x hx y hy
    obtain ⟨F, h1, h2⟩ := key {⟨x, hx⟩, ⟨y, hy⟩}
    rw [hψ x hx, hψ y hy, h2 ⟨x, hx⟩ (by simp), h2 ⟨y, hy⟩ (by simp)]
    exact (hφ F).chain x (hcoe (h1 (by simp : (⟨x, hx⟩ : T) ∈ _))) y
      (hcoe (h1 (by simp : (⟨y, hy⟩ : T) ∈ _)))
  · intro x hx y hy
    obtain ⟨F, h1, h2⟩ := key {⟨x, hx⟩, ⟨y, hy⟩}
    rw [hψ x hx, hψ y hy, h2 ⟨x, hx⟩ (by simp), h2 ⟨y, hy⟩ (by simp)]
    exact (hφ F).anti x (hcoe (h1 (by simp : (⟨x, hx⟩ : T) ∈ _))) y
      (hcoe (h1 (by simp : (⟨y, hy⟩ : T) ∈ _)))

/-- **Proposition 17.** Countable sets have spines. -/
theorem proposition_17 [ChainCover P] {Q : Set P} (hQ : #Q ≤ ℵ₀) : HasSpine Q := by
  obtain ⟨T, hT⟩ := theorem_2 (κ := ℵ₀) le_rfl Q
  exact hasSpine_of_stable le_rfl hQ hT (hasSpine_of_finite_I fun t ht =>
    lt_aleph0_iff_set_finite.1 (hT.lt ht))

end AharoniKormanFishBone
