import Conjectures.AharoniKormanFishBone.Cutting

/-!
# Down-ends in a band

Lemmas 9 to 13 of the written proof. The set `B = Up t ∩ Dn z` of Section 4 is described by the
structure `Band`, which records the properties of `B` and `z` that are used.
-/

set_option linter.unusedSectionVars false

universe u

namespace AharoniKormanFishBone

open Cardinal Set

variable {P : Type u} [PartialOrder P] {κ : Cardinal.{u}}

/-- The properties of the band `B` and the up-end `z` after Lemma 8: `z` is cofinal in `B`, all
`κ`-up-ends in `B` are equivalent to `z` (this gives (4.4)), there is a `κ`-down-end in `B`, and
the part of `B` above a `κ`-down-end never has a stable set (4.2). -/
structure Band (κ : Cardinal.{u}) (B z : Set P) : Prop where
  zB : z ⊆ B
  hz : UEnd κ z
  dom : B ⊆ Dn z
  up : ∀ y ⊆ B, UEnd κ y → B ⊆ Dn y
  ex : ∃ e ⊆ B, DEnd κ e
  no : ∀ e ⊆ B, DEnd κ e → ¬ HasStable κ (B ∩ Up e)

/-- `S` contains a `κ`-down-end equivalent to `l`. -/
def Reaches (κ : Cardinal.{u}) (S l : Set P) : Prop := ∃ f ⊆ S, DEnd κ f ∧ Up f = Up l

/-- The set `N_l` for the chosen term `s` of `l`: the ends equivalent to `l`, and the ends above
`l` that have a term smaller than `s`. -/
def Near (l : Set P) (s : P) (h : Set P) : Prop :=
  Up h = Up l ∨ (∃ t ∈ l, t ∈ Lo h) ∧ ∃ x ∈ h, x < s

/-- The down-ends in `B` between `a` and `c`. -/
def EndsIn (κ : Cardinal.{u}) (B : Set P) (a c : P) : Set (Set P) :=
  {f | DEnd κ f ∧ f ⊆ B ∧ ∀ x ∈ f, ¬ x < a ∧ x < c}

namespace Band

variable {B z : Set P}

/-- (4.4), first part. -/
lemma no_uEnd_lt (hb : Band κ B z) {t : P} (ht : t ∈ B) : ∀ y ⊆ B ∩ Iio t, ¬ UEnd κ y := by
  intro y hy hy'
  obtain ⟨s, hs, hts⟩ := hb.up y (fun x hx => (hy hx).1) hy' ht
  exact absurd (lt_of_le_of_lt hts (hy hs).2) (lt_irrefl t)

/-- (4.4), second part. -/
lemma no_uEnd_I (hb : Band κ B z) {u : P} (hu : u ∈ B) : ∀ y ⊆ I u ∩ B, ¬ UEnd κ y := by
  intro y hy hy'
  obtain ⟨s, hs, hts⟩ := hb.up y (fun x hx => (hy hx).2) hy' hu
  exact (hy hs).1.1 hts

lemma no_uEnd_Lo (hb : Band κ B z) {h : Set P} (hh : h.Nonempty) (hB : h ⊆ B) :
    ∀ y ⊆ B ∩ Lo h, ¬ UEnd κ y := by
  obtain ⟨s, hs⟩ := hh
  exact fun y hy => hb.no_uEnd_lt (hB hs) y fun x hx => ⟨(hy hx).1, (hy hx).2 s hs⟩

/-- **Lemma 9.** -/
theorem lemma_9 [ChainCover P] (hκ : ℵ₀ ≤ κ) (hb : Band κ B z) {t : P} (ht : t ∈ B) :
    ∃ e ⊆ B, DEnd κ e ∧ ∀ x ∈ e, ¬ x < t := by
  by_contra hcon
  push Not at hcon
  have hin : ∀ e ⊆ B, DEnd κ e → ∃ e' ⊆ B ∩ Iio t, DEnd κ e' ∧ Up e' = Up e := by
    intro e he he'
    obtain ⟨x, hx, hxt⟩ := hcon e he he'
    exact ⟨_, fun y hy => ⟨he hy.1, lt_of_le_of_lt hy.2 hxt⟩, he'.tail hκ hx⟩
  obtain ⟨e₁, he₁, he₁'⟩ := hb.ex
  obtain ⟨e₀, he₀, he₀', -⟩ := hin e₁ he₁ he₁'
  obtain ⟨e, ⟨heB, he⟩, hmin⟩ := exists_min_Up hκ (hb.no_uEnd_lt ht)
    (F := {e | e ⊆ B ∩ Iio t ∧ DEnd κ e}) (fun _ h => h) ⟨e₀, he₀, he₀'⟩
  refine hb.no e (heB.trans inter_subset_left) he ⟨_, stable_of le_rfl (fun u hu => ?_)
    fun u hu h => absurd hu h⟩
  by_contra hlt
  obtain ⟨f, hf, hf' | hf'⟩ := exists_end hκ (not_lt.1 hlt)
  · obtain ⟨f', h1, h2, h3⟩ := hin f (fun x hx => (hf hx).2.1) hf'
    have h4 := hmin f' ⟨h1, h2⟩ (h3 ▸ Up_subset fun x hx => (hf hx).2.2)
    obtain ⟨s, hs, hsu⟩ := (h3 ▸ h4) ▸ hu.2
    exact (hf hs).1.2 hsu
  · exact hb.no_uEnd_I hu.1 f (fun x hx => ⟨(hf hx).1, (hf hx).2.1⟩) hf'

/-- Step (b) in the proof of Lemma 10. -/
lemma lemma_10_b [hc : ChainCover P] (hκ : ℵ₀ ≤ κ) (hb : Band κ B z) {t : ℕ → P}
    (ht : ∀ n, t n ≤ t (n + 1)) {e : ℕ → Set P} (heB : ∀ n, e n ⊆ B) (he : ∀ n, DEnd κ (e n))
    (h1 : ∀ n, ∀ x ∈ e n, ¬ x < t n) (h2 : ∀ n, ∀ x ∈ e n, x < t (n + 1)) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ b ∈ B, ∃ k₀, ∀ k ≥ k₀, ∀ x ∈ e (g k), b < x := by
  obtain ⟨N, c, hc⟩ := hc.cover
  choose i h3 h4 using fun n => (he n).colour hκ c
  obtain ⟨g, j, hg, hgj⟩ := exists_subseq_colour i
  have hmono := monotone_nat_of_le_succ ht
  have hlt : ∀ {k l}, k < l → ∀ x ∈ e (g k) ∩ c ⁻¹' {i (g k)}, ∀ y ∈ e (g l) ∩ c ⁻¹' {i (g l)},
      x < y := by
    intro k l hkl x hx y hy
    refine lt_of_not_le (hc x y ?_) fun h => h1 _ y hy.1 ?_
    · rw [show c x = _ from hx.2, show c y = _ from hy.2, hgj, hgj]
    · exact h.trans_lt ((h2 _ x hx.1).trans_le (hmono (Nat.succ_le_of_lt (hg hkl))))
  have hY : UEnd κ (⋃ k, e (g k) ∩ c ⁻¹' {i (g k)}) := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := (h3 (g 0)).1
      exact ⟨x, mem_iUnion.2 ⟨0, hx⟩⟩
    · intro x hx y hy
      obtain ⟨k, hx⟩ := mem_iUnion.1 hx
      obtain ⟨l, hy⟩ := mem_iUnion.1 hy
      exact hc x y (by rw [show c x = _ from hx.2, show c y = _ from hy.2, hgj, hgj])
    · intro x hx
      obtain ⟨k, hx⟩ := mem_iUnion.1 hx
      exact (h3 (g (k + 1))).card_le.trans (mono_card fun y hy =>
        ⟨mem_iUnion.2 ⟨_, hy⟩, (hlt k.lt_succ_self x hx y hy).le⟩)
  refine ⟨g, hg, fun b hbB => ?_⟩
  obtain ⟨x, hx, hbx⟩ := hb.up _ (iUnion_subset fun k => inter_subset_left.trans (heB _)) hY hbB
  obtain ⟨k, hx⟩ := mem_iUnion.1 hx
  refine ⟨k + 1, fun l hl y hy => ?_⟩
  obtain ⟨y', hy', hy'y⟩ : y ∈ Up (e (g l) ∩ c ⁻¹' {i (g l)}) := by
    rw [h4]; exact subset_Up _ hy
  exact (hbx.trans_lt (hlt (Nat.lt_of_succ_le hl) x hx y' hy')).trans_le hy'y

/-- A common upper bound in `z` of an element of `B` and an element of `z`. -/
lemma exists_upper (hκ : ℵ₀ ≤ κ) (hb : Band κ B z) {b t : P} (hbB : b ∈ B) (ht : t ∈ z) :
    ∃ s ∈ z, b < s ∧ t < s := by
  obtain ⟨r, hr, hbr⟩ := hb.dom hbB
  obtain ⟨q, hq, h1, h2⟩ : ∃ q ∈ z, r ≤ q ∧ t ≤ q := by
    rcases hb.hz.2.1 r hr t ht with h | h
    · exact ⟨t, ht, h, le_rfl⟩
    · exact ⟨r, hr, le_rfl, h⟩
  obtain ⟨s, hs, hqs⟩ := DEnd.exists_lt (P := Pᵒᵈ) hκ (dEnd_dual.2 hb.hz) hq
  replace hqs : q < s := hqs
  exact ⟨s, hs, (hbr.trans h1).trans_lt hqs, h2.trans_lt hqs⟩

/-- The common construction for both parts of Lemma 10, for ends with a property `p`. -/
lemma lemma_10_aux [ChainCover P] (hκ : ℵ₀ ≤ κ) (hb : Band κ B z) (p : Set P → Prop)
    (hp : ∀ e, DEnd κ e → p e → ∀ s ∈ e, p (e ∩ Iic s))
    (hex : ∀ t ∈ z, ∃ e ⊆ B, DEnd κ e ∧ p e ∧ ∀ x ∈ e, ¬ x < t) :
    ∃ t : ℕ → P, (∀ n, t n ∈ z) ∧ StrictMono t ∧ ∀ b ∈ B, ∃ (n : ℕ) (e : Set P),
      DEnd κ e ∧ p e ∧ ∀ x ∈ e, b < x ∧ x < t n := by
  have hstep : ∀ t : z, ∃ (t' : z) (e : Set P), t.1 < t'.1 ∧ e ⊆ B ∧ DEnd κ e ∧ p e ∧
      (∀ x ∈ e, ¬ x < t.1) ∧ ∀ x ∈ e, x < t'.1 := by
    rintro ⟨t, ht⟩
    obtain ⟨e, heB, he, hpe, h1⟩ := hex t ht
    obtain ⟨s, hs⟩ := he.1
    obtain ⟨t', ht', h2, h3⟩ := hb.exists_upper hκ (heB hs) ht
    exact ⟨⟨t', ht'⟩, e ∩ Iic s, h3, inter_subset_left.trans heB, (he.tail hκ hs).1,
      hp e he hpe s hs, fun x hx => h1 x hx.1, fun x hx => lt_of_le_of_lt hx.2 h2⟩
  choose nxt e h1 h2 h3 h4 h5 h6 using hstep
  let T : ℕ → z := fun n => Nat.rec ⟨_, hb.hz.1.some_mem⟩ (fun _ t => nxt t) n
  obtain ⟨g, hg, h7⟩ := hb.lemma_10_b hκ (t := fun n => (T n).1) (e := fun n => e (T n))
    (fun n => (h1 (T n)).le) (fun n => h2 _) (fun n => h3 _) (fun n => h5 _) (fun n => h6 _)
  refine ⟨fun n => (T n).1, fun n => (T n).2, strictMono_nat_of_lt_succ fun n => h1 (T n),
    fun b hbB => ?_⟩
  obtain ⟨k, hk⟩ := h7 b hbB
  exact ⟨g k + 1, _, h3 _, h4 _, fun x hx => ⟨hk k le_rfl x hx, h6 _ x hx⟩⟩

/-- **Lemma 10(1).** -/
theorem lemma_10_1 [ChainCover P] (hκ : ℵ₀ ≤ κ) (hb : Band κ B z) :
    ∃ t : ℕ → P, (∀ n, t n ∈ z) ∧ StrictMono t ∧ ∀ b ∈ B, ∃ n, b < t n := by
  obtain ⟨t, h1, h2, h3⟩ := hb.lemma_10_aux hκ (fun _ => True) (fun _ _ _ _ _ => trivial)
    fun t ht => by
      obtain ⟨e, h1, h2, h3⟩ := hb.lemma_9 hκ (hb.zB ht)
      exact ⟨e, h1, h2, trivial, h3⟩
  refine ⟨t, h1, h2, fun b hbB => ?_⟩
  obtain ⟨n, e, he, -, h4⟩ := h3 b hbB
  obtain ⟨x, hx⟩ := he.1
  exact ⟨n, (h4 x hx).1.trans (h4 x hx).2⟩

/-- **Lemma 10(2)**, which is (4.5). -/
theorem lemma_10_2 [ChainCover P] (hκ : ℵ₀ ≤ κ) (hb : Band κ B z) {t : P} (ht : t ∈ z) :
    ∃ t' ∈ z, t ≤ t' ∧ ∀ e ⊆ B, DEnd κ e → (∀ x ∈ e, ¬ x < t') → ∀ x ∈ e, t < x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s, -, -, h3⟩ := hb.lemma_10_aux hκ (fun e => ∃ x ∈ e, ¬ t < x)
    (fun e he ⟨x, hx, htx⟩ s hs => by
      rcases he.2.1 x hx s hs with h | h
      · exact ⟨x, ⟨hx, h⟩, htx⟩
      · exact ⟨s, ⟨hs, le_rfl⟩, fun h1 => htx (h1.trans_le h)⟩)
    fun r hr => by
      obtain ⟨q, hq, h1, h2⟩ : ∃ q ∈ z, r ≤ q ∧ t ≤ q := by
        rcases hb.hz.2.1 r hr t ht with h | h
        · exact ⟨t, ht, h, le_rfl⟩
        · exact ⟨r, hr, le_rfl, h⟩
      obtain ⟨e, h3, h4, h5, h6⟩ := hcon q hq h2
      exact ⟨e, h3, h4, h6, fun x hx h => h5 x hx (h.trans_le h1)⟩
  obtain ⟨n, e, -, ⟨x, hx, htx⟩, h4⟩ := h3 t (hb.zB ht)
  exact htx (h4 x hx).1

/-- **Lemma 11.** -/
theorem lemma_11 [hc : ChainCover P] (hκ : ℵ₀ ≤ κ) (hb : Band κ B z) {l : Set P} (hlB : l ⊆ B)
    (hl : DEnd κ l) : ∃ s ∈ l, ∀ h ⊆ B, DEnd κ h → (∃ t ∈ l, t ∈ Lo h) → (∃ x ∈ h, x < s) →
      ∃ S, Stable κ (B ∩ Lo h) S ∧ Reaches κ S l := by
  obtain ⟨n, c, hc⟩ := hc.cover
  let X : Set (Set P) := {x | DEnd κ x ∧ x ⊆ Up l ∧ ∃ t ∈ l, ∀ s ∈ l, s ≤ t → ParD s x}
  have ha : ∀ x ∈ X, ∀ y ∈ X, ∀ j, (∀ q ∈ x, c q = j) → (∀ q ∈ y, c q = j) → Up x ⊆ Up y := by
    rintro x ⟨hx, hxl, -⟩ y ⟨hy, -, t, ht, hty⟩ j hxj hyj
    refine Up_subset fun q hq => ?_
    by_contra hqy
    obtain ⟨r, hr, hrq⟩ := hxl hq
    have h1 : ∀ p ∈ y, q < p := fun p hp =>
      lt_of_not_le (hc q p (by rw [hxj q hq, hyj p hp])) fun h => hqy ⟨p, hp, h⟩
    rcases hl.2.1 r hr t ht with h | h
    · exact (hty r hr h).2 fun p hp => hrq.trans_lt (h1 p hp)
    · exact (hty t ht le_rfl).2 fun p hp => (h.trans hrq).trans_lt (h1 p hp)
  have hstar : ∀ j : Fin n, ∃ t ∈ l, ∀ x ∈ X, (∀ q ∈ x, c q = j) → ∀ s ∈ l, s ≤ t → ParD s x := by
    intro j
    by_cases h : ∃ x ∈ X, ∀ q ∈ x, c q = j
    · obtain ⟨x, hx, hxj⟩ := h
      obtain ⟨t, ht, h1⟩ := hx.2.2
      exact ⟨t, ht, fun y hy hyj s hs hst =>
        (h1 s hs hst).congr ((ha x hx y hy j hxj hyj).antisymm (ha y hy x hx j hyj hxj))⟩
    · obtain ⟨t, ht⟩ := hl.1
      exact ⟨t, ht, fun x hx hxj => absurd ⟨x, hx, hxj⟩ h⟩
  choose g hg hg' using hstar
  obtain ⟨s, hs, hsg⟩ := hl.exists_lower g hg
  have hsX : ∀ x ∈ X, ParD s x := by
    intro x hx
    obtain ⟨j, h1, h2⟩ := hx.1.colour hκ c
    refine ParD.congr h2 (hg' j _ ⟨h1, inter_subset_left.trans hx.2.1, ?_⟩ (fun q hq => hq.2)
      s hs (hsg j))
    obtain ⟨t, ht, h3⟩ := hx.2.2
    exact ⟨t, ht, fun r hr hrt => (h3 r hr hrt).congr h2.symm⟩
  refine ⟨s, hs, fun h hhB hh ⟨t₀, ht₀, ht₀h⟩ ⟨y, hy, hys⟩ => ?_⟩
  have hno := hb.no_uEnd_Lo hh.1 hhB
  obtain ⟨S, hS⟩ := lemma_5_2 hκ (Q := B ∩ Lo h ∩ Up l) fun y hy =>
    hno y (hy.trans inter_subset_left)
  obtain ⟨S₀, hS₀⟩ := lemma_5_2 hκ (Q := B ∩ Lo h ∩ Lo l) fun y hy =>
    hno y (hy.trans inter_subset_left)
  have hreach : Reaches κ S l := by
    by_contra hnr
    -- arbitrarily low terms are missing
    have hE : ∀ t ∈ l, ∃ r ∈ l, r ≤ t ∧ r ≤ t₀ ∧ r ∉ S := by
      intro t ht
      obtain ⟨q, hq, h1, h2⟩ : ∃ q ∈ l, q ≤ t ∧ q ≤ t₀ := by
        rcases hl.2.1 t ht t₀ ht₀ with h | h
        · exact ⟨t, ht, le_rfl, h⟩
        · exact ⟨t₀, ht₀, h, le_rfl⟩
      by_contra hcon
      push Not at hcon
      exact hnr ⟨_, fun r hr => hcon r hr.1 (hr.2.trans h1) (hr.2.trans h2), hl.tail hκ hq⟩
    have hdich : ∀ x ⊆ S, DEnd κ x → (∃ t ∈ l, t ∈ Lo x) ∨ x ∈ X := by
      intro x hxS hx
      have hxl : x ⊆ Up l := fun q hq => (hS.subset (hxS hq)).2
      obtain ⟨t, ht, htx⟩ : ∃ t ∈ l, t ∉ Up x := by
        by_contra hcon
        push Not at hcon
        exact hnr ⟨x, hxS, hx, (Up_subset hxl).antisymm (Up_subset hcon)⟩
      by_cases h1 : ∃ t ∈ l, t ∈ Lo x
      · exact Or.inl h1
      · exact Or.inr ⟨hx, hxl, t, ht, fun r hr hrt =>
          ⟨fun h2 => htx (Up_closed h2 hrt), fun h2 => h1 ⟨r, hr, h2⟩⟩⟩
    obtain ⟨x, hxS, hxX⟩ : ∃ x ⊆ S, x ∈ X := by
      by_contra hcon
      have hall : ∀ x ⊆ S, DEnd κ x → ∃ t ∈ l, t ∈ Lo x := fun x hxS hx =>
        (hdich x hxS hx).resolve_right fun h => hcon ⟨x, hxS, h⟩
      let M : Set P := {r ∈ l | r ≤ t₀ ∧ r ∉ S}
      have hMx : ∀ r ∈ M, ∃ (x : Set P) (j : Fin n), DEnd κ x ∧ x ⊆ S ∧ (∀ q ∈ x, q ∈ I r) ∧
          ∀ q ∈ x, c q = j := by
        rintro r ⟨hr, hrt, hrS⟩
        have h1 := hS.le (x := r) ⟨⟨hlB hr, Lo_closed ht₀h hrt⟩, subset_Up l hr⟩ hrS
        obtain ⟨x, hx, hx' | hx'⟩ := exists_end hκ h1
        · obtain ⟨j, h2, -⟩ := hx'.colour hκ c
          exact ⟨_, j, h2, fun q hq => (hx hq.1).2, fun q hq => (hx hq.1).1, fun q hq => hq.2⟩
        · exact absurd hx' (hno x fun q hq => (hS.subset (hx hq).2).1)
      have : Nonempty (Fin n) := ⟨c t₀⟩
      choose! x j h1 h2 h3 h4 using hMx
      obtain ⟨i, hi⟩ := hl.colour_coinitial j (M := M) fun t ht => by
        obtain ⟨r, hr, h5, h6, h7⟩ := hE t ht
        exact ⟨r, ⟨hr, h6, h7⟩, h5⟩
      let G : Set P := {q | ∃ r ∈ M, j r = i ∧ q ∈ x r}
      have hGS : G ⊆ S := fun q ⟨r, hr, _, hq⟩ => h2 r hr hq
      have hG : DEnd κ G := by
        refine ⟨?_, ?_, ?_⟩
        · obtain ⟨r, hr, -, hri⟩ := hi t₀ ht₀
          obtain ⟨q, hq⟩ := (h1 r hr).1
          exact ⟨q, r, hr, hri, hq⟩
        · rintro p ⟨r, hr, hri, hp⟩ q ⟨r', hr', hri', hq⟩
          exact hc p q (by rw [h4 r hr p hp, h4 r' hr' q hq, hri, hri'])
        · rintro p ⟨r, hr, hri, hp⟩
          obtain ⟨t, ht, htx⟩ := hall _ (h2 r hr) (h1 r hr)
          obtain ⟨r', hr', hr't, hri'⟩ := hi t ht
          refine (h1 r' hr').card_le.trans (mono_card fun q hq => ⟨⟨r', hr', hri', hq⟩, ?_⟩)
          by_contra hqp
          have h5 : p ≤ q :=
            (hc p q (by rw [h4 r hr p hp, h4 r' hr' q hq, hri, hri'])).resolve_right hqp
          exact (h3 r' hr' q hq).1 ((hr't.trans (htx p hp).le).trans h5)
      obtain ⟨t, ht, htG⟩ := hall G hGS hG
      obtain ⟨r, hr, hrt, hri⟩ := hi t ht
      obtain ⟨q, hq⟩ := (h1 r hr).1
      exact (h3 r hr q hq).1 (hrt.trans (htG q ⟨r, hr, hri, hq⟩).le)
    obtain ⟨q, hq⟩ := hxX.1.1
    exact (hsX x hxX).1 ⟨q, hq, (((hS.subset (hxS hq)).1.2 y hy).trans hys).le⟩
  obtain ⟨f, hfS, hf, hfl⟩ := hreach
  exact ⟨S ∪ S₀, glue_stable hS hS₀ hf hfS hfl, f, hfS.trans subset_union_left, hf, hfl⟩

/-- **Lemma 12**, for a choice `s` of the term in Lemma 11. -/
theorem lemma_12 {l : Set P} {s : P}
    (hs : ∀ h ⊆ B, DEnd κ h → (∃ t ∈ l, t ∈ Lo h) → (∃ x ∈ h, x < s) →
      ∃ S, Stable κ (B ∩ Lo h) S ∧ Reaches κ S l)
    {g T f : Set P} (hT : Stable κ (B ∩ Lo g) T) (hf : DEnd κ f) (hfT : f ⊆ T)
    (hfl : Near l s f) : ∃ S, Stable κ (B ∩ Lo g) S ∧ Reaches κ S l := by
  rcases hfl with h1 | ⟨h1, h2⟩
  · exact ⟨T, hT, f, hfT, hf, h1⟩
  · obtain ⟨S, hS, f', hf'S, hf', hf'l⟩ :=
      hs f (fun x hx => (hT.subset (hfT hx)).1) hf h1 h2
    have h3 : B ∩ Lo g ∩ Lo f = B ∩ Lo f := by
      ext v
      refine ⟨fun hv => ⟨hv.1.1, hv.2⟩, fun hv => ⟨⟨hv.1, fun t ht => ?_⟩, hv.2⟩⟩
      obtain ⟨x, hx⟩ := hf.1
      exact (hv.2 x hx).trans ((hT.subset (hfT hx)).2 t ht)
    exact ⟨_, lemma_6_3_glue hT hf hfT (h3.symm ▸ hS), f', hf'S.trans subset_union_right,
      hf', hf'l⟩

lemma Near.congr {l h h' : Set P} {s : P} (hh : h' ⊆ h) (hU : Up h' = Up h)
    (hn : Near l s h') : Near l s h := by
  rcases hn with h1 | ⟨h1, x, hx, hxs⟩
  · exact Or.inl (hU ▸ h1)
  · exact Or.inr ⟨Lo_eq_of_Up_eq hU ▸ h1, x, hh hx, hxs⟩

/-- **Lemma 13.** `st` is a choice of terms, one for each end. -/
theorem lemma_13 [hc : ChainCover P] (hκ : ℵ₀ ≤ κ) (hb : Band κ B z) {st : Set P → P}
    (hst : ∀ l ⊆ B, DEnd κ l → st l ∈ l) (a : P) {d : P} (hd : d ∈ B) :
    ∃ F : Set (Set P), F.Finite ∧ F ⊆ EndsIn κ B a d ∧
      ∀ h ∈ EndsIn κ B a d, ∃ l ∈ F, Near l (st l) h := by
  obtain ⟨n, c, hc⟩ := hc.cover
  let Cov : Set (Set P) → Prop := fun G => ∃ F : Set (Set P), F.Finite ∧ F ⊆ EndsIn κ B a d ∧
      ∀ h ∈ G, ∃ l ∈ F, Near l (st l) h
  suffices key : ∀ j : Fin n, Cov {e ∈ EndsIn κ B a d | ∀ x ∈ e, c x = j} by
    choose F h1 h2 h3 using key
    refine ⟨⋃ j, F j, finite_iUnion h1, iUnion_subset h2, fun h hh => ?_⟩
    obtain ⟨j, h4, h5⟩ := hh.1.colour hκ c
    obtain ⟨l, hl, hn⟩ := h3 j (h ∩ c ⁻¹' {j}) ⟨⟨h4, inter_subset_left.trans hh.2.1,
      fun x hx => hh.2.2 x hx.1⟩, fun x hx => hx.2⟩
    exact ⟨l, mem_iUnion.2 ⟨j, hl⟩, Near.congr inter_subset_left h5 hn⟩
  intro j
  set E : Set (Set P) := {e ∈ EndsIn κ B a d | ∀ x ∈ e, c x = j} with hE
  have hcmp : ∀ e ∈ E, ∀ f ∈ E, ¬ Up f ⊆ Up e → ∃ t ∈ f, t ∈ Lo e := by
    intro e he f hf h
    obtain ⟨t, ht, hte⟩ : ∃ t ∈ f, t ∉ Up e := by
      by_contra hcon
      push Not at hcon
      exact h (Up_subset hcon)
    exact ⟨t, ht, fun x hx => lt_of_not_le (hc t x (by rw [hf.2 t ht, he.2 x hx])) fun h' =>
      hte ⟨x, hx, h'⟩⟩
  have hstep : ∀ G ⊆ E, (∀ f ∈ G, Cov {g ∈ E | Up g ⊆ Up f}) → Cov G := by
    intro G hGE hG
    by_cases h1 : ∃ f ∈ G, ∀ g ∈ G, Up g ⊆ Up f
    · obtain ⟨f, hf, h1⟩ := h1
      obtain ⟨F, h2, h3, h4⟩ := hG f hf
      exact ⟨F, h2, h3, fun h hh => h4 h ⟨hGE hh, h1 h hh⟩⟩
    push Not at h1
    rcases G.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
    · exact ⟨∅, finite_empty, empty_subset _, by simp⟩
    have h2 : ∀ f ∈ G, ∃ g ∈ G, ∃ t ∈ g, t ∈ Lo f := fun f hf => by
      obtain ⟨g, hg, h⟩ := h1 f hf
      exact ⟨g, hg, hcmp f (hGE hf) g (hGE hg) h⟩
    have hUE : ⋃₀ G ∈ E := by
      refine ⟨⟨⟨?_, ?_, ?_⟩, sUnion_subset fun f hf => (hGE hf).1.2.1, ?_⟩, ?_⟩
      · obtain ⟨x, hx⟩ := (hGE hf₀).1.1.1
        exact ⟨x, f₀, hf₀, hx⟩
      · rintro x ⟨f, hf, hx⟩ y ⟨g, hg, hy⟩
        exact hc x y (by rw [(hGE hf).2 x hx, (hGE hg).2 y hy])
      · rintro x ⟨f, hf, hx⟩
        obtain ⟨g, hg, t, ht, htf⟩ := h2 f hf
        exact ((hGE hg).1.1.2.2 t ht).trans (mono_card fun y hy =>
          ⟨⟨g, hg, hy.1⟩, le_trans hy.2 (htf x hx).le⟩)
      · rintro x ⟨f, hf, hx⟩; exact (hGE hf).1.2.2 x hx
      · rintro x ⟨f, hf, hx⟩; exact (hGE hf).2 x hx
    obtain ⟨f, hf, hsf⟩ := hst _ hUE.1.2.1 hUE.1.1
    obtain ⟨f₁, hf₁, t, ht, htf⟩ := h2 f hf
    obtain ⟨F, h3, h4, h5⟩ := hG f₁ hf₁
    refine ⟨insert (⋃₀ G) F, h3.insert _, insert_subset hUE.1 h4, fun h hh => ?_⟩
    by_cases h6 : Up h ⊆ Up f₁
    · obtain ⟨l, hl, hn⟩ := h5 h ⟨hGE hh, h6⟩
      exact ⟨l, Or.inr hl, hn⟩
    · obtain ⟨s, hs, hsf₁⟩ := hcmp f₁ (hGE hf₁) h (hGE hh) h6
      obtain ⟨g, hg, r, hr, hrh⟩ := h2 h hh
      exact ⟨_, Or.inl rfl, Or.inr ⟨⟨r, ⟨g, hg, hr⟩, hrh⟩, s, hs,
        (hsf₁ t ht).trans (htf _ hsf)⟩⟩
  have hall : ∀ e : {e : Set P // e ⊆ B ∩ Iio d ∧ DEnd κ e}, e.1 ∈ E →
      Cov {g ∈ E | Up g ⊆ Up e.1} := by
    intro e
    induction e using (wellFounded_Up hκ (hb.no_uEnd_lt hd)).induction with
    | _ e ih =>
      intro he
      obtain ⟨F, h1, h2, h3⟩ := hstep {g ∈ E | Up g ⊂ Up e.1} (fun g hg => hg.1) fun f hf =>
        ih ⟨f, fun x hx => ⟨hf.1.1.2.1 hx, (hf.1.1.2.2 x hx).2⟩, hf.1.1.1⟩ hf.2 hf.1
      refine ⟨insert e.1 F, h1.insert _, insert_subset he.1 h2, fun g hg => ?_⟩
      by_cases h4 : Up g = Up e.1
      · exact ⟨_, Or.inl rfl, Or.inl h4⟩
      · obtain ⟨l, hl, hn⟩ := h3 g ⟨hg.1, ssubset_of_subset_of_ne hg.2 h4⟩
        exact ⟨l, Or.inr hl, hn⟩
  exact hstep E le_rfl fun f hf =>
    hall ⟨f, fun x hx => ⟨hf.1.2.1 hx, (hf.1.2.2 x hx).2⟩, hf.1.1⟩ hf

end Band

end AharoniKormanFishBone
