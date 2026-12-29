import Conjectures.AharoniKormanFishBone.Room

/-!
# Good ends and towers

Section 9 of the written proof: the cardinal `σ(e)`, room at an end, good ends, towers, and
Lemmas 18 and 19.
-/

set_option linter.unusedSectionVars false

universe u

namespace AharoniKormanFishBone

open Cardinal Set

variable {P : Type u} [PartialOrder P] {κ ν : Cardinal.{u}}
variable {b b' : Bool} {V W e f T : Set P} {t s x q : P}

/-- `σ(e)`, the smallest of the cardinals `|R(e, t)|`. -/
noncomputable def sig (V : Set P) (b : Bool) (e : Set P) : Cardinal.{u} :=
  ⨅ t : e, #(Rg V b e t)

lemma sig_le (ht : t ∈ e) : sig V b e ≤ #(Rg V b e t) := ciInf_le' _ (⟨t, ht⟩ : e)

lemma exists_sig_eq (h : e.Nonempty) : ∃ t ∈ e, sig V b e = #(Rg V b e t) := by
  have := h.to_subtype
  obtain ⟨⟨t, ht⟩, h1⟩ := ciInf_mem fun t : e => #(Rg V b e t)
  exact ⟨t, ht, h1.symm⟩

lemma le_sig {μ : Cardinal.{u}} (h : e.Nonempty) (h1 : ∀ t ∈ e, μ ≤ #(Rg V b e t)) :
    μ ≤ sig V b e := by
  obtain ⟨t, ht, h2⟩ := exists_sig_eq (V := V) (b := b) h
  rw [h2]; exact h1 t ht

lemma BEnd.le_sig (h : BEnd κ b e) (he : e ⊆ V) : κ ≤ sig V b e :=
  AharoniKormanFishBone.le_sig h.ne fun _ ht => (h.card_tl ht).trans (mono_card (tl_sub_Rg he))

/-- A spine partition `φ` of `T` has room at the end `e` of `V`. -/
def Room (V : Set P) (b : Bool) (e T : Set P) (φ : P → P) : Prop :=
  ∀ t ∈ e, sig V b e ≤ #(Ins T φ (Rg V b e t))

/-- Good ends of `V`. -/
def Good (V : Set P) (b : Bool) (e : Set P) : Prop :=
  BEnd ℵ₀ b e ∧ e ⊆ V ∧ match b with
    | false => #(low V false e) < sig V false e
    | true => ∀ t ∈ e, #{v ∈ V | v ∈ Dn e ∧ ¬ t ≤ v} < sig V true e

lemma Good.aleph0_le (h : Good V b e) : ℵ₀ ≤ sig V b e := h.1.le_sig h.2.1

lemma low_true_subset (V e : Set P) (t : P) :
    low V true e ⊆ Rg V true e t ∪ {v ∈ V | v ∈ Dn e ∧ ¬ t ≤ v} := fun v hv => by
  by_cases h : t ≤ v
  · exact Or.inl ⟨hv.1, hv.2, h⟩
  · exact Or.inr ⟨hv.1, hv.2, h⟩

lemma Good.card_low_le (h : Good V b e) : #(low V b e) ≤ sig V b e := by
  cases b
  · exact h.2.2.le
  · obtain ⟨t, ht, h1⟩ := exists_sig_eq (V := V) (b := true) h.1.ne
    exact (mono_card (low_true_subset V e t)).trans
      (union_le' h.aleph0_le h1.ge (h.2.2 t ht).le)

/-- `|V⁻(e)| = σ(e)` for a good up-end. -/
lemma Good.card_low_true (h : Good V true e) : #(low V true e) = sig V true e := by
  refine h.card_low_le.antisymm ?_
  obtain ⟨t, ht⟩ := h.1.ne
  exact (sig_le ht).trans (mono_card fun x hx => ⟨hx.1, hx.2.1⟩)

/-! ### Invariance -/

lemma Equi.sig_le' (h : Equi b e b f) (he : e.Nonempty) : sig V b f ≤ sig V b e :=
  le_sig he fun t ht => by
    obtain ⟨s, hs, h1⟩ := h.exists_Rg (V := V) ht
    exact (sig_le hs).trans (mono_card h1)

lemma Equi.sig_eq (h : Equi b e b f) (he : e.Nonempty) (hf : f.Nonempty) :
    sig V b e = sig V b f := (h.symm.sig_le' hf).antisymm (h.sig_le' he)

lemma Room.congr {φ : P → P} (hr : Room V b e T φ) (h : Equi b e b f) (he : e.Nonempty)
    (hf : f.Nonempty) : Room V b f T φ := fun t ht => by
  obtain ⟨s, hs, h1⟩ := h.symm.exists_Rg (V := V) ht
  rw [← h.sig_eq he hf]
  exact (hr s hs).trans (mono_card (Ins_mono h1))

/-- `W` is a down-closed subset of `V`. -/
def DownIn (W V : Set P) : Prop := W ⊆ V ∧ ∀ x ∈ W, ∀ y ∈ V, y ≤ x → y ∈ W

lemma downIn_low : DownIn (low V b e) V := ⟨low_sub, fun _ hx _ hy h => low_closed hx hy h⟩

lemma DownIn.Rg_eq (h : DownIn W V) (he : e ⊆ W) (ht : t ∈ e) : Rg W b e t = Rg V b e t := by
  cases b
  · exact Subset.antisymm (fun x hx => ⟨h.1 hx.1, hx.2⟩) fun x hx =>
      ⟨h.2 t (he ht) x hx.1 hx.2.2, hx.2⟩
  · refine Subset.antisymm (fun x hx => ⟨h.1 hx.1, hx.2⟩) fun x hx => ⟨?_, hx.2⟩
    obtain ⟨s, hs, hxs⟩ := hx.2.1
    exact h.2 s (he hs) x hx.1 hxs

lemma DownIn.sig_eq (h : DownIn W V) (he : e ⊆ W) : sig W b e = sig V b e :=
  iInf_congr fun t => by rw [h.Rg_eq he t.2]

lemma DownIn.low_eq (h : DownIn W V) (he : e ⊆ W) (hne : e.Nonempty) :
    low W b e = low V b e := by
  cases b
  · refine Subset.antisymm (fun x hx => ⟨h.1 hx.1, hx.2⟩) fun x hx => ⟨?_, hx.2⟩
    obtain ⟨t, ht⟩ := hne
    exact h.2 t (he ht) x hx.1 (hx.2 t ht).le
  · refine Subset.antisymm (fun x hx => ⟨h.1 hx.1, hx.2⟩) fun x hx => ⟨?_, hx.2⟩
    obtain ⟨t, ht, hxt⟩ := hx.2
    exact h.2 t (he ht) x hx.1 hxt

/-- Good ends of a down-closed subset are good ends of the poset. -/
lemma Good.of_downIn (h : DownIn W V) (hg : Good W b e) : Good V b e := by
  refine ⟨hg.1, hg.2.1.trans h.1, ?_⟩
  have h1 := hg.2.2
  cases b
  · simp only at h1 ⊢
    rwa [h.sig_eq hg.2.1, h.low_eq hg.2.1 hg.1.ne] at h1
  · intro t ht
    rw [← h.sig_eq hg.2.1]
    refine (mono_card ?_).trans_lt (h1 t ht)
    rintro x ⟨hx, ⟨s, hs, hxs⟩, h2⟩
    exact ⟨h.2 s (hg.2.1 hs) x hx hxs, ⟨s, hs, hxs⟩, h2⟩

lemma DownIn.room {φ : P → P} (h : DownIn W V) (he : e ⊆ W) (hr : Room W b e T φ) :
    Room V b e T φ := fun t ht => by
  rw [← h.sig_eq he, ← h.Rg_eq he ht]; exact hr t ht

/-- Room is preserved if many classes of each of the relevant families do not change. -/
lemma Room.extend {T' : Set P} {φ φ' : P → P}
    (h : ∀ t ∈ e, sig V b e ≤
      #{c ∈ Ins T φ (Rg V b e t) | cls T' φ' c = cls T φ c}) : Room V b e T' φ' :=
  fun t ht => (h t ht).trans (mono_card fun _ hc => Ins_of_cls_eq hc.1 hc.2)

/-! ### Towers -/

/-- `V` is a `ν`-tower with the up-end `h`. -/
structure Tower (ν : Cardinal.{u}) (V h : Set P) : Prop where
  end_ : UEnd ℵ₀ h
  sub : h ⊆ V
  dom : V ⊆ Dn h
  card : #V = ν
  small : ∀ t ∈ h, #{v ∈ V | ¬ t ≤ v} < ν

lemma Good.tower (h : Good V true e) : Tower (sig V true e) (low V true e) e where
  end_ := h.1
  sub := fun _ hx => ⟨h.2.1 hx, subset_Dn e hx⟩
  dom := fun _ hx => hx.2
  card := h.card_low_true
  small := fun t ht => by
    refine lt_of_le_of_lt (mono_card ?_) (h.2.2 t ht)
    exact fun _ hx => ⟨hx.1.1, hx.1.2, hx.2⟩

/-- (9.2). -/
lemma Good.room_low [ChainCover P] {φ : P → P} (h : Good V true e)
    (hφ : SpinePartition (low V true e) φ) : Room V true e (low V true e) φ := by
  intro t ht
  have h1 := hφ.card_image h.aleph0_le le_rfl h.card_low_true.ge
  by_contra hlt
  have h2 : φ '' (low V true e) ⊆ Ins (low V true e) φ (Rg V true e t) ∪
      φ '' {v ∈ V | v ∈ Dn e ∧ ¬ t ≤ v} := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h3 : cls (low V true e) φ (φ x) ⊆ Rg V true e t
    · exact Or.inl ⟨hφ.idx_mem hx, h3⟩
    · obtain ⟨a, ⟨ha, hax⟩, ha'⟩ := not_subset.1 h3
      exact Or.inr ⟨a, ⟨ha.1, ha.2, fun h4 => ha' ⟨ha.1, ha.2, h4⟩⟩, hax⟩
  exact absurd (h1.trans (mono_card h2)) (not_le.2 (union_lt h.aleph0_le (not_le.1 hlt)
    (mk_image_le.trans_lt (h.2.2 t ht))))

/-! ### Lemma 18 -/

/-- The lowest `ν`-end of a chain. -/
lemma exists_lowest (hν : ℵ₀ ≤ ν) {X : Set P} (hchain : ∀ x ∈ X, ∀ y ∈ X, x ≤ y ∨ y ≤ x)
    (hX : ν ≤ #X) (V : Set P) : ∃ (b : Bool) (e : Set P), e ⊆ X ∧ BEnd ν b e ∧
      (∀ b' f, f ⊆ X → BEnd ν b' f → low V b e ⊆ low V b' f) ∧
      (b = false → #(X ∩ Lo e : Set P) < ν) := by
  let J : Set P := {a ∈ X | #(X ∩ Iio a : Set P) < ν}
  have hne : ∀ B : Set P, ν ≤ #B → B.Nonempty := fun B hB => by
    rw [← nonempty_coe_sort, ← mk_ne_zero_iff]
    exact ((aleph0_pos.trans_le hν).trans_le hB).ne'
  have hJdn : ∀ a ∈ J, ∀ x ∈ X, x ≤ a → x ∈ J := fun a ha x hx h => by
    refine ⟨hx, lt_of_le_of_lt (mono_card ?_) ha.2⟩
    exact fun y hy => ⟨hy.1, lt_of_lt_of_le hy.2 h⟩
  have hlt : ∀ a ∈ J, ∀ x ∈ X, x ∉ J → a < x := fun a ha x hx hxJ =>
    lt_of_not_le (hchain a ha.1 x hx) fun h => hxJ (hJdn a ha x hx h)
  by_cases hJ : ν ≤ #J
  · refine ⟨true, J, fun x hx => hx.1, ⟨hne J hJ, fun x hx y hy => hchain x hx.1 y hy.1, ?_⟩, ?_,
      by simp⟩
    · intro t ht
      by_contra hlt'
      have h1 : J ⊆ (X ∩ Iio t) ∪ (J ∩ Ici t) := fun x hx => by
        by_cases h : t ≤ x
        · exact Or.inr ⟨hx, h⟩
        · exact Or.inl ⟨hx.1, lt_of_not_le (hchain x hx.1 t ht.1) h⟩
      exact absurd (hJ.trans (mono_card h1)) (not_le.2 (union_lt hν ht.2 (not_le.1 hlt')))
    · rintro b' f hf hf' v ⟨hv, a, ha, hva⟩
      cases b'
      · refine ⟨hv, fun t ht => hva.trans_lt (hlt a ha t (hf ht) fun h => ?_)⟩
        exact absurd ((DEnd.card_Iio hν hf' ht).trans
          (mono_card (inter_subset_inter_left _ hf))) (not_le.2 h.2)
      · refine ⟨hv, ?_⟩
        by_contra hcon
        have h1 : f ⊆ X ∩ Iio a := fun t ht => ⟨hf ht, lt_of_not_le (hchain t (hf ht) a ha.1)
          fun h => hcon ⟨t, ht, hva.trans h⟩⟩
        exact absurd (hf'.card_le.trans (mono_card h1)) (not_le.2 ha.2)
  · have hJ' := not_le.1 hJ
    have hE : DEnd ν (X \ J) := by
      refine ⟨?_, fun x hx y hy => hchain x hx.1 y hy.1, fun t ht => ?_⟩
      · by_contra h2
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h2
        exact hJ (hX.trans (mono_card h2))
      · by_contra h2
        have h3 : (X ∩ Iio t : Set P) ⊆ J ∪ ((X \ J) ∩ Iic t) := fun x hx => by
          by_cases h : x ∈ J
          · exact Or.inl h
          · exact Or.inr ⟨⟨hx.1, h⟩, le_of_lt hx.2⟩
        exact ht.2 ⟨ht.1, (mono_card h3).trans_lt (union_lt hν hJ' (not_le.1 h2))⟩
    refine ⟨false, X \ J, sdiff_subset, hE, ?_, fun _ => (mono_card fun x hx => ?_).trans_lt hJ'⟩
    · rintro b' f hf hf' v ⟨hv, hvl⟩
      cases b'
      · refine ⟨hv, fun t ht => hvl t ⟨hf ht, fun h => ?_⟩⟩
        exact absurd ((DEnd.card_Iio hν hf' ht).trans
          (mono_card (inter_subset_inter_left _ hf))) (not_le.2 h.2)
      · obtain ⟨t, ht, htJ⟩ : ∃ t ∈ f, t ∉ J := by
          by_contra hcon
          push Not at hcon
          exact absurd (hf'.card_le.trans (mono_card hcon)) hJ
        exact ⟨hv, t, ht, (hvl t ⟨hf ht, htJ⟩).le⟩
    · by_contra hxJ
      exact lt_irrefl x (hx.2 x ⟨hx.1, hxJ⟩)

/-- **Lemma 18.** `B` is a down-closed subset of `V` with `ν` elements, and `T` is `ν`-stable in
`B`. -/
theorem lemma_18 [hc : ChainCover P] (hν : ℵ₀ ≤ ν) {B : Set P} (hB : DownIn B V) (hBν : #B = ν)
    (hT : Stable ν B T) : ∃ (b : Bool) (e : Set P), e ⊆ T ∧ Good V b e ∧ sig V b e = ν ∧
      ∀ φ, SpinePartition T φ → Room V b e T φ := by
  obtain ⟨n, c, hc⟩ := hc.cover
  have hTB := hT.subset
  have hTV : T ⊆ V := hTB.trans hB.1
  have hTν : ν ≤ #T := by
    by_contra hlt
    have h1 : T = B := hTB.antisymm fun x hx => by
      by_contra hxT
      exact absurd ((hT.le hx hxT).trans (mono_card inter_subset_right)) hlt
    exact hlt (h1 ▸ hBν.ge)
  let X : Fin n → Set P := fun j => T ∩ c ⁻¹' {j}
  have hXc : ∀ j, ∀ x ∈ X j, ∀ y ∈ X j, x ≤ y ∨ y ≤ x := fun j x hx y hy =>
    hc x y (hx.2.trans hy.2.symm)
  choose! bb ee h1 h2 h3 h4 using fun j (hj : ν ≤ #(X j)) => exists_lowest hν (hXc j) hj V
  let Js : Set (Fin n) := {j | ν ≤ #(X j)}
  have hJs : Js.Nonempty := exists_colour_large hν c hTν
  let L : Fin n → Set P := fun j => T ∩ low V (bb j) (ee j)
  obtain ⟨i, hi, hmin, hup⟩ : ∃ i ∈ Js, (∀ j ∈ Js, L j ⊆ L i → L j = L i) ∧
      (bb i = false → ∀ j ∈ Js, L j = L i → bb j = false) := by
    obtain ⟨i₀, hi₀, hm⟩ := Js.toFinite.exists_minimalFor L Js hJs
    have hm' : ∀ j ∈ Js, L j ⊆ L i₀ → L j = L i₀ := fun j hj h => h.antisymm (hm hj h)
    by_cases h5 : ∃ j ∈ Js, L j = L i₀ ∧ bb j = true
    · obtain ⟨j, hj, h6, h7⟩ := h5
      exact ⟨j, hj, fun k hk h => (hm' k hk (h6 ▸ h)).trans h6.symm, fun h => by simp [h7] at h⟩
    · push Not at h5
      exact ⟨i₀, hi₀, hm', fun _ j hj h => by simpa using h5 j hj h⟩
  clear hJs
  obtain ⟨b, hb⟩ : ∃ b, b = bb i := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = ee i := ⟨_, rfl⟩
  have heT : e ⊆ T := he ▸ (h1 i hi).trans inter_subset_left
  have heE : BEnd ν b e := by rw [hb, he]; exact h2 i hi
  have hLi : L i = T ∩ low V b e := by rw [hb, he]
  -- step (b)
  have hstepb : ∀ (b' : Bool) (f : Set P), f ⊆ T ∩ low V b e → BEnd ν b' f →
      b = true ∧ b' = true ∧ Dn f = Dn e := by
    intro b' f hf hf'
    obtain ⟨j, hj, hj'⟩ := hf'.colour hν c
    have hjX : f ∩ c ⁻¹' {j} ⊆ X j := fun x hx => ⟨(hf hx.1).1, hx.2⟩
    have hjJ : j ∈ Js := hj.card_le.trans (mono_card hjX)
    have h5 : low V (bb j) (ee j) ⊆ low V b' f := hj'.low_eq (V := V) ▸ h3 j hjJ b' _ hjX hj
    have h6 : low V b' f ⊆ low V b e := low_mono hf'.ne fun x hx => (hf hx).2
    have h7 : L j = L i := hmin j hjJ (by
      rw [hLi]; exact inter_subset_inter_right _ (h5.trans h6))
    have h8 : T ∩ low V b e ⊆ low V (bb j) (ee j) := by
      rw [← hLi, ← h7]; exact inter_subset_right
    have h9 : f ⊆ low V b' f := fun x hx => h5 (h8 (hf hx))
    have hb' : b' = true := by
      cases b'
      · obtain ⟨x, hx⟩ := hf'.ne
        exact absurd ((h9 hx).2 x hx) (lt_irrefl x)
      · rfl
    have hbj : bb j = true := by
      by_contra hne
      have hne' : bb j = false := by simpa using hne
      have h10 : f ∩ c ⁻¹' {j} ⊆ X j ∩ Lo (ee j) := fun x hx => by
        have := h8 (hf hx.1)
        rw [hne'] at this
        exact ⟨hjX hx, this.2⟩
      exact absurd (hj.card_le.trans (mono_card h10)) (not_le.2 (h4 j hjJ hne'))
    have hb1 : b = true := by
      by_contra hne
      have h10 := hup (by rw [← hb]; simpa using hne) j hjJ h7
      rw [hbj] at h10
      exact absurd h10 (by simp)
    subst hb1 hb'
    refine ⟨rfl, rfl, (Dn_subset fun x hx => (hf hx).2.2).antisymm (Dn_subset fun x hx => ?_)⟩
    exact (h5 (h8 ⟨heT hx, hTV (heT hx), subset_Dn e hx⟩)).2
  -- step (c)
  have hlowB : low V b e ⊆ B := by
    obtain ⟨t, ht⟩ := heE.ne
    cases b
    · exact fun x hx => hB.2 t (hTB (heT ht)) x hx.1 (hx.2 t ht).le
    · rintro x ⟨hx, s, hs, hxs⟩
      exact hB.2 s (hTB (heT hs)) x hx hxs
  have hBlow : B ∩ low V b e = low V b e := inter_eq_right.2 hlowB
  have hlowT : low V b e ⊆ T := by
    intro v hv
    by_contra hvT
    have h5 : ∀ t ∈ T, t ∈ I v → t ∈ low V b e := by
      intro t ht htv
      rcases trichotomy (e := e) (b := b) (hTV ht) with h | h | ⟨s, hs, h, -⟩
      · exact h
      · exact absurd (low_lt_high hv h).le htv.1
      · exact absurd (hT.lt ht) (not_lt.2 ((heE.card_tl hs).trans
          (mono_card fun r hr => ⟨h r hr, heT (tl_sub hr)⟩)))
    obtain ⟨b', f, hf, hf'⟩ := exists_bEnd hν (hT.le (hlowB hv) hvT)
    obtain ⟨rfl, rfl, h6⟩ := hstepb b' f (fun x hx => ⟨(hf hx).2, h5 x (hf hx).2 (hf hx).1⟩) hf'
    obtain ⟨s, hs, hvs⟩ := h6.symm ▸ hv.2
    exact (hf hs).1.1 hvs
  have hsig : sig V b e = ν := by
    refine le_antisymm ?_ (heE.le_sig (heT.trans hTV))
    obtain ⟨t, ht⟩ := heE.ne
    refine (sig_le ht).trans (le_trans (mono_card fun x hx => ?_) hBν.le)
    cases b
    · exact hB.2 t (hTB (heT ht)) x hx.1 hx.2.2
    · obtain ⟨s, hs, hxs⟩ := hx.2.1
      exact hB.2 s (hTB (heT hs)) x hx.1 hxs
  refine ⟨b, e, heT, ⟨heE.mono hν, heT.trans hTV, ?_⟩, hsig, fun φ hφ t ht => ?_⟩
  · cases b
    · simp only
      rw [hsig]
      by_contra hlt
      obtain ⟨b', f, hf, hf'⟩ := exists_bEnd hν (not_lt.1 hlt)
      exact absurd (hstepb b' f (fun x hx => ⟨hlowT (hf hx), hf hx⟩) hf').1 (by simp)
    · intro t ht
      rw [hsig]
      by_contra hlt
      obtain ⟨b', f, hf, hf'⟩ := exists_bEnd hν (not_lt.1 hlt)
      obtain ⟨-, rfl, h6⟩ := hstepb b' f (fun x hx =>
        ⟨hlowT ⟨(hf hx).1, (hf hx).2.1⟩, (hf hx).1, (hf hx).2.1⟩) hf'
      obtain ⟨s, hs, hts⟩ := h6.symm ▸ subset_Dn e ht
      exact (hf hs).2.2 hts
  · rw [hsig]
    exact lemma_15_1 hν hTV (fun t ht => hT.lt ht) hφ heT heE ht

/-! ### Lemma 19 -/

/-- The set `Z` in Lemma 19: every element is incomparable to fewer than `κ` elements, and
`Z` is not a union of two nonempty sets `L`, `R` with every element of `L` smaller than every
element of `R`. This holds if the incomparability graph on `Z` is connected. -/
structure Light (κ : Cardinal.{u}) (Z : Set P) : Prop where
  light : ∀ x ∈ Z, #(I x ∩ Z : Set P) < κ
  conn : ∀ L R : Set P, L ∪ R = Z → L.Nonempty → R.Nonempty → ∃ l ∈ L, ∃ r ∈ R, ¬ l < r

lemma Light.dual {Z : Set P} (h : Light κ Z) : @Light Pᵒᵈ _ κ Z where
  light := fun x hx => (congrArg (fun A : Set P => #(A ∩ Z : Set P)) (I_dual (P := P) x)).trans_lt
    (h.light x hx)
  conn := fun L R hU hL hR => by
    obtain ⟨r, hr, l, hl, h1⟩ := h.conn R L ((union_comm (α := P) R L).trans hU) hR hL
    exact ⟨l, hl, r, hr, h1⟩

lemma Light.subset_Dn {Z z : Set P} (h : Light κ Z) (hz : UEnd κ z) (hzZ : z ⊆ Z) : Z ⊆ Dn z := by
  by_contra hcon
  obtain ⟨x, hx, hxz⟩ := not_subset.1 hcon
  have h1 : ∀ x ∈ Z, x ∉ Dn z → x ∈ Hi z := fun x hx hxz => by
    by_contra h2
    exact absurd (h.light x hx) (not_lt.2 (ParU.attack hz hzZ ⟨hxz, h2⟩))
  obtain ⟨t, ht⟩ := hz.1
  obtain ⟨l, hl, r, hr, hlr⟩ := h.conn (Z ∩ Dn z) (Z ∩ Hi z) (by
    ext y
    refine ⟨fun hy => hy.elim (fun h => h.1) fun h => h.1, fun hy => ?_⟩
    by_cases h2 : y ∈ Dn z
    · exact Or.inl ⟨hy, h2⟩
    · exact Or.inr ⟨hy, h1 y hy h2⟩) ⟨t, hzZ ht, AharoniKormanFishBone.subset_Dn z ht⟩
      ⟨x, hx, h1 x hx hxz⟩
  obtain ⟨s, hs, hls⟩ := hl.2
  exact hlr (hls.trans_lt (hr.2 s hs))

lemma Light.subset_Up {Z z : Set P} (h : Light κ Z) (hz : DEnd κ z) (hzZ : z ⊆ Z) : Z ⊆ Up z :=
  Light.subset_Dn (P := Pᵒᵈ) h.dual (uEnd_dual.2 hz) hzZ

lemma Light.tower [ChainCover P] (hκ : ℵ₀ ≤ κ) {Z z : Set P} (h : Light κ Z) (hZ : #Z = κ)
    (hz : UEnd κ z) (hzZ : z ⊆ Z) (hno : ∀ y ⊆ Z, ¬ DEnd κ y) : Tower κ Z z where
  end_ := BEnd.mono (b := true) hz hκ
  sub := hzZ
  dom := h.subset_Dn hz hzZ
  card := hZ
  small := fun t ht => by
    by_contra hlt
    obtain ⟨f, hf, hf' | hf'⟩ := exists_end hκ (not_lt.1 hlt)
    · exact hno f (fun x hx => (hf hx).1) hf'
    · obtain ⟨s, hs, hts⟩ := h.subset_Dn hf' (fun x hx => (hf hx).1) (hzZ ht)
      exact (hf hs).2 hts

lemma Light.tower_upper [ChainCover P] (hκ : ℵ₀ ≤ κ) {Z z : Set P} (h : Light κ Z)
    (hZ : #Z = κ) (hz : UEnd κ z) (hzZ : z ⊆ Z) {p : P}
    (hp : p ∈ Z) : ∃ h, Tower κ {v ∈ Z | ¬ v < p} h := by
  obtain ⟨t₀, ht₀, hpt⟩ := h.subset_Dn hz hzZ hp
  obtain ⟨h1, h2⟩ := hz.tail hκ ht₀
  have hsub : z ∩ Ici t₀ ⊆ {v ∈ Z | ¬ v < p} := fun x hx =>
    ⟨hzZ hx.1, not_lt_of_ge (hpt.trans hx.2)⟩
  refine ⟨z ∩ Ici t₀, BEnd.mono (b := true) h1 hκ, hsub, fun x hx => ?_, ?_, fun t ht => ?_⟩
  · rw [h2]; exact h.subset_Dn hz hzZ hx.1
  · refine le_antisymm ((mono_card fun x hx => hx.1).trans_eq hZ) ?_
    exact (BEnd.card_le (b := true) h1).trans (mono_card hsub)
  · by_contra hlt
    obtain ⟨f, hf, hf' | hf'⟩ := exists_end hκ (not_lt.1 hlt)
    · obtain ⟨s, hs, hsp⟩ := h.subset_Up hf' (fun x hx => (hf hx).1.1) hp
      obtain ⟨r, hr, hrs⟩ := hf'.exists_lt hκ hs
      exact (hf hr).1.2 (hrs.trans_le hsp)
    · obtain ⟨s, hs, hts⟩ := h.subset_Dn hf' (fun x hx => (hf hx).1.1) (hzZ ht.1)
      exact (hf hs).2 hts

/-- **Lemma 19.** -/
theorem lemma_19 [ChainCover P] (hκ : ℵ₀ ≤ κ) {Z : Set P} (h : Light κ Z) (hZ : #Z = κ) :
    (∃ h, Tower κ Z h) ∨ (∃ h : Set P, @Tower Pᵒᵈ _ κ Z h) ∨
      ∀ p ∈ Z, (∃ h, Tower κ {v ∈ Z | ¬ v < p} h) ∧
        ∃ h : Set P, @Tower Pᵒᵈ _ κ {v ∈ Z | ¬ p < v} h := by
  by_cases h1 : ∃ z ⊆ Z, UEnd κ z
  · obtain ⟨z, hzZ, hz⟩ := h1
    by_cases h2 : ∃ y ⊆ Z, DEnd κ y
    · obtain ⟨y, hyZ, hy⟩ := h2
      exact Or.inr (Or.inr fun p hp => ⟨h.tower_upper hκ hZ hz hzZ hp,
        Light.tower_upper (P := Pᵒᵈ) hκ h.dual hZ ((uEnd_dual (P := P)).2 hy) hyZ hp⟩)
    · push Not at h2
      exact Or.inl ⟨z, h.tower hκ hZ hz hzZ h2⟩
  · push Not at h1
    obtain ⟨y, hyZ, hy | hy⟩ := exists_end hκ hZ.ge
    · exact Or.inr (Or.inl ⟨y, Light.tower (P := Pᵒᵈ) hκ h.dual hZ ((uEnd_dual (P := P)).2 hy) hyZ
        fun f hf hf' => h1 f hf ((dEnd_dual (P := P)).1 hf')⟩)
    · exact absurd hy (h1 y hyZ)

end AharoniKormanFishBone
