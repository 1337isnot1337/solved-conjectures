import Conjectures.AharoniKormanFishBone.Cutting

/-!
# A connected counterexample of minimal width

Section 4 of the written proof up to Lemma 8: (4.1) to (4.3) and Lemmas 7 and 8.
-/

set_option linter.unusedSectionVars false

universe u

namespace AharoniKormanFishBone

open Cardinal Set

variable {P : Type u} [PartialOrder P] {κ : Cardinal.{u}}

/-- The hypotheses on the poset `U` in Section 4 of the written proof: `U` is nonempty and has no
nonempty admissible subset, every set of elements incomparable to a fixed element has stable
sets (this follows from the induction on the width), and (4.1) holds. -/
structure Bad (κ : Cardinal.{u}) (U : Set P) : Prop where
  ne : U.Nonempty
  no : ∀ K, K.Nonempty → ¬ Admissible κ U K
  thin : ∀ x ∈ U, ∀ Q ⊆ I x ∩ U, HasStable κ Q
  conn : ∀ L R : Set P, L ∪ R = U → L.Nonempty → R.Nonempty → ∃ l ∈ L, ∃ r ∈ R, ¬ l < r

lemma Bad.dual {U : Set P} (h : Bad κ U) : @Bad Pᵒᵈ _ κ U where
  ne := h.ne
  no := fun K hK hA => h.no K hK (admissible_dual.1 hA)
  thin := fun (x : P) hx (Q : Set P) hQ => (hasStable_dual (P := P)).2
    (h.thin x hx Q fun q hq => ⟨and_comm.1 (hQ hq).1, (hQ hq).2⟩)
  conn := fun L R hU hL hR => by
    obtain ⟨r, hr, l, hl, h1⟩ := h.conn R L ((union_comm (α := P) R L).trans hU) hR hL
    exact ⟨l, hl, r, hr, h1⟩

/-- Some term of the down-end `t` is below some term of the up-end `z`. Equivalently, `t` is in
`Dn z`, and `z` is in `Up t`. -/
def Link (t z : Set P) : Prop := ∃ x ∈ t, ∃ y ∈ z, x ≤ y

lemma link_iff_up {t z : Set P} : Link t z ↔ ∃ y ∈ z, y ∈ Up t :=
  ⟨fun ⟨x, hx, y, hy, h⟩ => ⟨y, hy, x, hx, h⟩, fun ⟨y, hy, x, hx, h⟩ => ⟨x, hx, y, hy, h⟩⟩

lemma link_iff_dn {t z : Set P} : Link t z ↔ ∃ x ∈ t, x ∈ Dn z :=
  ⟨fun ⟨x, hx, y, hy, h⟩ => ⟨x, hx, y, hy, h⟩, fun ⟨x, hx, y, hy, h⟩ => ⟨x, hx, y, hy, h⟩⟩

lemma UEnd.tail (hκ : ℵ₀ ≤ κ) {e : Set P} (h : UEnd κ e) {t : P} (ht : t ∈ e) :
    UEnd κ (e ∩ Ici t) ∧ Dn (e ∩ Ici t) = Dn e := by
  have := DEnd.tail (P := Pᵒᵈ) hκ (dEnd_dual.2 h) ht
  exact ⟨dEnd_dual.1 this.1, this.2⟩

lemma UEnd.colour (hκ : ℵ₀ ≤ κ) {e : Set P} (h : UEnd κ e) {n : ℕ} (c : P → Fin n) :
    ∃ i, UEnd κ (e ∩ c ⁻¹' {i}) ∧ Dn (e ∩ c ⁻¹' {i}) = Dn e := by
  obtain ⟨i, h1, h2⟩ := DEnd.colour (P := Pᵒᵈ) hκ (dEnd_dual.2 h) c
  exact ⟨i, dEnd_dual.1 h1, h2⟩

lemma ParU.tail {e : Set P} {x : P} (hx : ParU x e) : ∃ t ∈ e, ∀ s ∈ e, t ≤ s → s ∈ I x := by
  obtain ⟨t, ht, h⟩ := ParD.tail (P := Pᵒᵈ) (e := e) (x := x) hx
  refine ⟨t, ht, fun s hs hst => ?_⟩
  have := h s hs hst
  rwa [I_dual] at this

lemma ParU.of_tail (hκ : ℵ₀ ≤ κ) {e : Set P} (h : UEnd κ e) {x t : P} (ht : t ∈ e)
    (hx : ∀ s ∈ e, t ≤ s → s ∈ I x) : ParU x e :=
  ParD.of_tail (P := Pᵒᵈ) hκ (dEnd_dual.2 h) ht fun s hs hst => by
    rw [I_dual]; exact hx s hs hst

/-- The dual of `exists_uEnd_of_descending`. -/
theorem exists_dEnd_of_descending [ChainCover P] (hκ : ℵ₀ ≤ κ) {e : ℕ → Set P}
    (he : ∀ n, UEnd κ (e n)) (hU : ∀ n, Dn (e (n + 1)) ⊂ Dn (e n)) :
    ∃ G, DEnd κ G ∧ (∀ t ∈ G, ∃ n, t ∈ e n ∧ t ∉ Dn (e (n + 1))) ∧
      ∀ n, ∃ m ≥ n, (G ∩ e m).Nonempty := by
  obtain ⟨G, hG, h1, h2⟩ := exists_uEnd_of_descending (P := Pᵒᵈ) hκ (e := e)
    (fun n => dEnd_dual.2 (he n)) hU
  exact ⟨G, (uEnd_dual (P := P)).1 hG, h1, h2⟩

namespace Bad

variable {U : Set P}

/-- (4.2) for `Up t`. -/
lemma no_up (hκ : ℵ₀ ≤ κ) (h : Bad κ U) {t : Set P} (ht : DEnd κ t) (htU : t ⊆ U) :
    ¬ HasStable κ (U ∩ Up t) := fun ⟨_, hK⟩ =>
  h.no _ (admissible_of_Up hκ ht htU hK).1 (admissible_of_Up hκ ht htU hK).2

/-- (4.2) for `Up t ∩ Dn z`. -/
lemma no_band (hκ : ℵ₀ ≤ κ) (h : Bad κ U) {t z : Set P} (ht : DEnd κ t) (htU : t ⊆ U)
    (hz : UEnd κ z) (hzU : z ⊆ U) (hl : Link t z) :
    ¬ HasStable κ (U ∩ Up t ∩ (U ∩ Dn z)) := by
  rintro ⟨K, hK⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hl
  have h1 := (lemma_4 hκ (U := U) (B₁ := U ∩ Up t) (B₂ := U ∩ Dn z) inter_subset_left
    (fun x hx y hy hxy => ⟨hy, Up_closed hx.2 hxy⟩) (fun x hx y hy hxy => ⟨hy, Dn_closed hx.2 hxy⟩)
    (fun _ k hk => by
      obtain ⟨s, hs, hsk⟩ := hk.1.2
      exact (ht.card_Iio hκ hs).trans (mono_card fun x hx => ⟨⟨⟨htU hx.1, subset_Up t hx.1⟩,
        htU hx.1, Dn_closed hk.2.2 ((le_of_lt hx.2).trans hsk)⟩, lt_of_lt_of_le hx.2 hsk⟩))
    (fun _ k hk => by
      obtain ⟨s, hs, hsk⟩ := hk.2.2
      refine (DEnd.card_Iio (P := Pᵒᵈ) hκ (dEnd_dual.2 hz) hs).trans (mono_card fun x hx =>
        ⟨⟨⟨hzU hx.1, Up_closed hk.1.2 (hsk.trans (show s < x from hx.2).le)⟩,
        hzU hx.1, subset_Dn z hx.1⟩, lt_of_le_of_lt hsk (show s < x from hx.2)⟩)) hK).2
    ⟨x, ⟨htU hx, subset_Up t hx⟩, htU hx, y, hy, hxy⟩
  exact h.no K h1.1 h1.2

/-- (4.3): no element is incomparable to two linked ends. -/
lemma not_par (hκ : ℵ₀ ≤ κ) (h : Bad κ U) {t z : Set P} (ht : DEnd κ t) (htU : t ⊆ U)
    (hz : UEnd κ z) (hzU : z ⊆ U) (hl : Link t z) {x : P} (hx : x ∈ U) (h1 : ParD x t)
    (h2 : ParU x z) : False :=
  h.no_band hκ ht htU hz hzU hl (h.thin x hx _ fun _ hb =>
    ⟨⟨fun h3 => h2.1 (Dn_closed hb.2.2 h3), fun h3 => h1.1 (Up_closed hb.1.2 h3)⟩, hb.1.1⟩)

/-- Step (a) in the proof of Lemma 7. -/
lemma lemma_7_a (hκ : ℵ₀ ≤ κ) (h : Bad κ U) {g y : Set P} (hg : DEnd κ g) (hgU : g ⊆ U)
    {x : P} (hx : x ∈ U) (hxg : ∀ t ∈ g, t ∈ I x) {s : P} (hs : s ∈ g) (hy : UEnd κ y)
    (hyU : y ⊆ U) (hl : Link g y) : ¬ ∀ t ∈ y, t < s := by
  intro hlt
  have h1 : ParD x g := ParD.of_tail hκ hg hs fun t ht _ => hxg t ht
  refine h.not_par hκ hg hgU hy hyU hl hx h1 ⟨?_, fun h2 => ?_⟩
  · rintro ⟨t, ht, hxt⟩
    exact (hxg s hs).1 (hxt.trans (hlt t ht).le)
  · obtain ⟨t, ht, r, hr, htr⟩ := hl
    exact h1.1 ⟨t, ht, htr.trans (h2 r hr).le⟩

/-- **Lemma 7.** -/
theorem lemma_7 [hc : ChainCover P] (hκ : ℵ₀ ≤ κ) (h : Bad κ U) {e : Set P} (he : DEnd κ e)
    (heU : e ⊆ U) (hg : ∃ x ∈ U, ParD x e) :
    ∃ t ∈ e, ∀ y ⊆ U, UEnd κ y → Link e y → t ∈ Dn y := by
  obtain ⟨n, c, hc⟩ := hc.cover
  -- pass to a tail
  suffices key : ∀ e : Set P, DEnd κ e → e ⊆ U → (∃ x ∈ U, ∀ t ∈ e, t ∈ I x) →
      ∃ t ∈ e, ∀ y ⊆ U, UEnd κ y → Link e y → t ∈ Dn y by
    obtain ⟨x, hx, hxe⟩ := hg
    obtain ⟨t, ht, htx⟩ := hxe.tail
    obtain ⟨h1, h2⟩ := he.tail hκ ht
    obtain ⟨s, hs, hs'⟩ := key _ h1 (inter_subset_left.trans heU)
      ⟨x, hx, fun s hs => htx s hs.1 hs.2⟩
    refine ⟨s, hs.1, fun y hy hy' hl => hs' y hy hy' ?_⟩
    rw [link_iff_up, h2, ← link_iff_up]; exact hl
  clear he heU hg e
  rintro e he heU ⟨x, hx, hxe⟩
  by_contra hcon
  have : Nonempty (Fin n) := ⟨c x⟩
  have h1 : ∀ m ∈ e, ∃ (i : Fin n) (y : Set P), UEnd κ y ∧ y ⊆ U ∧ y ⊆ Up e ∧
      (∀ t ∈ y, t ∈ I m) ∧ ∀ t ∈ y, c t = i := by
    intro m hm
    by_contra h2
    refine hcon ⟨m, hm, fun y hy hy' hl => ?_⟩
    by_contra hmy
    have h3 := h.lemma_7_a hκ he heU hx hxe hm hy' hy hl
    push Not at h3
    obtain ⟨p, hp, hpm⟩ := h3
    obtain ⟨q, hq, hqe⟩ := link_iff_up.1 hl
    obtain ⟨r, hr, hpr, hqr⟩ : ∃ r ∈ y, p ≤ r ∧ q ≤ r := by
      rcases hy'.2.1 p hp q hq with h4 | h4
      · exact ⟨q, hq, h4, le_rfl⟩
      · exact ⟨p, hp, le_rfl, h4⟩
    obtain ⟨i, hi, -⟩ := (hy'.tail hκ hr).1.colour hκ c
    refine h2 ⟨i, _, hi, fun t ht => hy ht.1.1, fun t ht => Up_closed hqe (hqr.trans ht.1.2),
      fun t ht => ⟨fun h5 => hmy ⟨t, ht.1.1, h5⟩, fun h5 => ?_⟩, fun t ht => ht.2⟩
    refine hpm (lt_of_le_not_ge ((hpr.trans ht.1.2).trans h5) fun h6 => hmy ⟨p, hp, h6⟩)
  choose! i y hy hyU hye hyI hyc using h1
  obtain ⟨j, hj⟩ := he.colour_coinitial i (M := e) fun t ht => ⟨t, ht, le_rfl⟩
  obtain ⟨m₀, hm₀, -, hm₀j⟩ := hj _ he.1.some_mem
  -- some later up-end is below a given element
  have hlow : ∀ m ∈ e, i m = j → ∀ p ∈ y m, ∃ m' ∈ e, m' ≤ m₀ ∧ i m' = j ∧ ∀ q ∈ y m', q < p := by
    intro m hm hmj p hp
    obtain ⟨s, hs, hsp⟩ := hye m hm hp
    obtain ⟨r, hr, hrs, hrm⟩ : ∃ r ∈ e, r ≤ s ∧ r ≤ m₀ := by
      rcases he.2.1 s hs m₀ hm₀ with h4 | h4
      · exact ⟨s, hs, le_rfl, h4⟩
      · exact ⟨m₀, hm₀, h4, le_rfl⟩
    obtain ⟨m', hm', hm'r, hm'j⟩ := hj r hr
    refine ⟨m', hm', hm'r.trans hrm, hm'j, fun q hq => lt_of_not_le (hc q p ?_) fun h5 => ?_⟩
    · rw [hyc m' hm' q hq, hyc m hm p hp, hm'j, hmj]
    · exact (hyI m' hm' q hq).1 ((hm'r.trans (hrs.trans hsp)).trans h5)
  let G : Set P := {p | ∃ m ∈ e, m ≤ m₀ ∧ i m = j ∧ p ∈ y m}
  have hGsub : ∀ m ∈ e, m ≤ m₀ → i m = j → y m ⊆ G := fun m h1 h2 h3 p hp => ⟨m, h1, h2, h3, hp⟩
  have hG : DEnd κ G := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨p, hp⟩ := (hy m₀ hm₀).1
      exact ⟨p, hGsub m₀ hm₀ le_rfl hm₀j hp⟩
    · rintro p ⟨m, hm, -, hmj, hp⟩ q ⟨m', hm', -, hmj', hq⟩
      exact hc p q (by rw [hyc m hm p hp, hyc m' hm' q hq, hmj, hmj'])
    · rintro p ⟨m, hm, -, hmj, hp⟩
      obtain ⟨m', hm', hm'0, hm'j, h2⟩ := hlow m hm hmj p hp
      have h3 : κ ≤ #(y m') := DEnd.card_le (P := Pᵒᵈ) (dEnd_dual.2 (hy m' hm'))
      exact h3.trans (mono_card fun q hq => ⟨hGsub m' hm' hm'0 hm'j hq, (h2 q hq).le⟩)
  have hGU : G ⊆ U := fun p ⟨m, hm, _, _, hp⟩ => hyU m hm hp
  by_cases h2 : m₀ ∈ Up G
  · obtain ⟨t, ⟨m, hm, -, hmj, ht⟩, htm⟩ := h2
    obtain ⟨m', hm', -, -, h3⟩ := hlow m hm hmj t ht
    obtain ⟨p, hp⟩ := (hy m' hm').1
    exact h.lemma_7_a hκ he heU hx hxe hm₀ (hy m' hm') (hyU m' hm')
      (link_iff_up.2 ⟨p, hp, hye m' hm' hp⟩) fun q hq => (h3 q hq).trans_le htm
  · have h3 : ParD m₀ G := by
      refine ⟨h2, fun h4 => ?_⟩
      obtain ⟨p, hp⟩ := (hy m₀ hm₀).1
      exact (hyI m₀ hm₀ p hp).1 (h4 p (hGsub m₀ hm₀ le_rfl hm₀j hp)).le
    obtain ⟨p, hp, hpI⟩ := h3.tail
    obtain ⟨m, hm, -, hmj, hpm⟩ := id hp
    obtain ⟨m', hm', hm'0, hm'j, h4⟩ := hlow m hm hmj p hpm
    obtain ⟨q, hq⟩ := (hy m' hm').1
    exact h.lemma_7_a hκ (hG.tail hκ hp).1 (inter_subset_left.trans hGU) (heU hm₀)
      (fun t ht => hpI t ht.1 ht.2) ⟨hp, le_rfl⟩ (hy m' hm') (hyU m' hm')
      ⟨q, ⟨hGsub m' hm' hm'0 hm'j hq, (h4 q hq).le⟩, q, hq, le_rfl⟩ h4

/-- **Lemma 8.** The up-end `z` is taken inside `U ∩ Up t`. -/
theorem lemma_8 [ChainCover P] (hκ : ℵ₀ ≤ κ) (h : Bad κ U) {t : Set P} (ht : DEnd κ t)
    (htU : t ⊆ U) (hg : ∃ x ∈ U, ParD x t) :
    ∃ z ⊆ U ∩ Up t, UEnd κ z ∧ ∀ y ⊆ U ∩ Up t, UEnd κ y → y ⊆ Dn z → Dn y = Dn z := by
  obtain ⟨y0, hy0, hy0'⟩ : ∃ y ⊆ U ∩ Up t, UEnd κ y := by
    by_contra hcon
    push Not at hcon
    exact h.no_up hκ ht htU (lemma_5_2 hκ hcon)
  have hwf : WellFounded fun e f : {e : Set P // e ⊆ U ∩ Up t ∧ UEnd κ e} => Dn e.1 ⊂ Dn f.1 := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨y, hy⟩ => ?_⟩
    obtain ⟨G, hG, hG1, hG2⟩ := exists_dEnd_of_descending hκ
      (e := fun n => (y n).1) (fun n => (y n).2.2) hy
    have hGt : G ⊆ U ∩ Up t := fun s hs => by
      obtain ⟨n, hn, -⟩ := hG1 s hs
      exact (y n).2.1 hn
    have hguard : ∃ x ∈ U, ParD x G := by
      by_contra hcon
      obtain ⟨x, hx, hxt⟩ := hg
      obtain ⟨s, hs⟩ := hG.1
      have hUp : ∀ u ∈ U, u ∉ Up G → u ∈ Lo G := fun u hu h1 => by
        by_contra h2
        exact hcon ⟨u, hu, h1, h2⟩
      obtain ⟨l, hl, r, hr, hlr⟩ := h.conn (U ∩ Lo G) (U ∩ Up G) (by
        ext u
        refine ⟨fun hu => hu.elim (fun h => h.1) fun h => h.1, fun hu => ?_⟩
        by_cases h1 : u ∈ Up G
        · exact Or.inr ⟨hu, h1⟩
        · exact Or.inl ⟨hu, hUp u hu h1⟩)
        ⟨x, hx, hUp x hx fun h1 => hxt.1 (Up_subset (fun s hs => (hGt hs).2) h1)⟩
        ⟨s, (hGt hs).1, subset_Up G hs⟩
      exact hlr (Lo_lt_Up hl.2 hr.2)
    obtain ⟨s, hs, hs'⟩ := h.lemma_7 hκ hG (fun s hs => (hGt hs).1) hguard
    obtain ⟨n, -, hn⟩ := hG1 s hs
    obtain ⟨m, hm, q, hq, hqm⟩ := hG2 (n + 1)
    have h1 := hs' (y m).1 (fun s hs => ((y m).2.1 hs).1) (y m).2.2 ⟨q, hq, q, hqm, le_rfl⟩
    exact hn (antitone_nat_of_succ_le (f := fun n => Dn (y n).1) (fun n => (hy n).subset) hm h1)
  obtain ⟨z, -, hz⟩ := hwf.has_min univ ⟨⟨y0, hy0, hy0'⟩, mem_univ _⟩
  refine ⟨z.1, z.2.1, z.2.2, fun y hy hy' hyz => ?_⟩
  by_contra hne
  exact hz ⟨y, hy, hy'⟩ (mem_univ _) (ssubset_of_subset_of_ne (Dn_subset hyz) hne)

end Bad

end AharoniKormanFishBone
