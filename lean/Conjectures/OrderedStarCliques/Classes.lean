import Conjectures.OrderedStarCliques.Array

/-!
# The classes of a typical array
-/

namespace OrderedStarCliques

open Finset

variable {κ : Type*} [DecidableEq κ] [Fintype κ] {q h : ℕ} {C : ℕ → ℕ → Finset κ}

/-- The conclusion about a typical array: classes with representatives `Q`, one internal palette
`P`, and full pairs between classes. -/
def Classified (q : ℕ) (C : ℕ → ℕ → Finset κ) : Prop :=
  ∃ (Q : Finset ℕ) (P : Finset κ) (m : ℕ → ℕ), Q.Nonempty ∧ Q.card + P.card = q ∧
    (∀ x, m x ∈ Q) ∧ (∀ u ∈ Q, m u = u) ∧ ∀ x y, x ≠ y → C x y = if m x = m y then P else univ

/-- Distinct colors avoiding one prescribed color each. -/
theorem exists_avoiding_injOn {α : Type*} [DecidableEq α] (I : Finset α) (Γ : Finset κ) (f : α → κ)
    (hf : Set.InjOn f I) (hI : 2 ≤ I.card) (hΓ : I.card ≤ Γ.card) :
    ∃ g : α → κ, Set.InjOn g I ∧ ∀ i ∈ I, g i ∈ Γ ∧ g i ≠ f i := by
  classical
  by_contra hno
  obtain ⟨i₀, hi₀⟩ : I.Nonempty := card_pos.1 (by omega)
  have hpos : (0 : ℕ) < Fintype.card κ := Fintype.card_pos_iff.2 ⟨f i₀⟩
  have hall : ∀ T : Finset {i // i ∈ I}, T.card ≤ (T.biUnion fun i => Γ.erase (f i)).card := by
    intro T
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    by_cases h1 : ∃ b ∈ T, b ≠ a
    · obtain ⟨b, hb, hba⟩ := h1
      have hfab : f b ≠ f a := fun h => hba (Subtype.ext (hf b.2 a.2 h))
      have : Γ ⊆ T.biUnion fun i => Γ.erase (f i) := by
        intro c hc
        rw [mem_biUnion]
        by_cases hca : c = f a
        · exact ⟨b, hb, mem_erase.2 ⟨by rw [hca]; exact hfab.symm, hc⟩⟩
        · exact ⟨a, ha, mem_erase.2 ⟨hca, hc⟩⟩
      have h2 : T.card ≤ I.card := by simpa using card_le_univ T
      exact h2.trans (hΓ.trans (card_le_card this))
    · push Not at h1
      have : T = {a} := eq_singleton_iff_unique_mem.2 ⟨ha, h1⟩
      rw [this, singleton_biUnion, card_singleton]
      have := pred_card_le_card_erase (s := Γ) (a := f a)
      omega
  obtain ⟨g, hg, hg'⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' _).1 hall
  refine hno ⟨fun i => if hi : i ∈ I then g ⟨i, hi⟩ else f i₀, ?_, ?_⟩
  · intro a ha b hb hab
    have ha' : a ∈ I := ha
    have hb' : b ∈ I := hb
    simp only [ha', hb', dite_eq_left] at hab
    exact congrArg Subtype.val (hg hab)
  · intro i hi
    simp only [hi, dite_eq_left]
    have := mem_erase.1 (hg' ⟨i, hi⟩)
    exact ⟨this.2, this.1⟩

/-- A full clique of the largest possible size for good lists. -/
structure Core (h : ℕ) (C : ℕ → ℕ → Finset κ) (Q : Finset ℕ) : Prop where
  two : 2 ≤ h
  max : ∀ l, Good C l → l.length ≤ h
  card : Q.card = h
  full : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → C x y = univ

theorem good_of_full : ∀ {l : List ℕ}, l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, x ≠ y → C x y = univ) → Good C l
  | [], _, _ => trivial
  | x :: l, hl, hf => by
    rw [List.nodup_cons] at hl
    refine ⟨hl.1, fun hne => ?_, good_of_full hl.2 fun a ha b hb =>
      hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    have : sumd C x l = 0 := by
      refine List.sum_eq_zero fun d hd => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd
      exact dfc_eq_zero.2 (hf x (by simp) b (by simp [hb]) (by rintro rfl; exact hl.1 hb))
    have := List.length_pos_iff.2 hne
    omega

theorem flex_of_full {Q : Finset ℕ} (hκ : Fintype.card κ = q) (hQ : Q.Nonempty)
    (hf : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → C x y = univ) : Flex q C Q := by
  intro B hB
  have := card_pos.2 hQ
  obtain ⟨Γ, h1, h2⟩ := exists_subset_card_eq (s := Bᶜ) (n := Q.card - 1) (by
    rw [card_compl, hκ]; omega)
  exact ⟨Γ, (subset_compl_iff_disjoint_right.1 h1), realize_full hf (by omega)⟩

namespace Core

variable {Q : Finset ℕ} (hQ : Core h C Q)
include hQ

theorem isMax {u : ℕ} (hu : u ∈ Q) : IsMax C h (u :: (Q.erase u).toList) := by
  have h1 := hQ.card
  have h2 := hQ.two
  refine ⟨good_of_full ?_ ?_, ?_, hQ.max⟩
  · simp [nodup_toList]
  · intro x hx y hy hxy
    have : ∀ z ∈ u :: (Q.erase u).toList, z ∈ Q := by
      intro z hz
      simp only [List.mem_cons, mem_toList, mem_erase] at hz
      rcases hz with rfl | hz
      exacts [hu, hz.2]
    exact hQ.full x (this x hx) y (this y hy) hxy
  · simp only [List.length_cons, length_toList, card_erase_of_mem hu]; omega

variable (hC : Typical q C)
include hC

theorem le_q : h ≤ q := by
  obtain ⟨u, hu⟩ : Q.Nonempty := card_pos.1 (by have := hQ.card; have := hQ.two; omega)
  have h1 := hQ.isMax hu
  have := hC.good_length h1.1
  rw [h1.2.1] at this; exact this

/-- Vertices far from `u` have the same deficits as `u`. -/
theorem twin {u : ℕ} (hu : u ∈ Q) {x z : ℕ} (hxu : x ≠ u) (hd : 2 ≤ dfc C x u) (hzx : z ≠ x)
    (hzu : z ≠ u) : dfc C x z = dfc C u z :=
  hC.twin (hQ.isMax hu) hxu hd hzx hzu

theorem far {u : ℕ} (hu : u ∈ Q) {x : ℕ} (hxu : x ≠ u) (hd : 2 ≤ dfc C x u) : dfc C x u = h :=
  (hC.last_full (hQ.isMax hu) hQ.two).1 x hxu hd

theorem inner {u : ℕ} (hu : u ∈ Q) {x y : ℕ} (hxu : x ≠ u) (hyu : y ≠ u) (hd : 2 ≤ dfc C x u)
    (hd' : 2 ≤ dfc C y u) (hxy : x ≠ y) : dfc C x y = h := by
  rw [(hC.far_const (hQ.isMax hu) hxu hyu hd hd' hxy).1, hQ.far hC hu hxu hd]

theorem sum_eq {x : ℕ} (hx : x ∉ Q) : ∑ u ∈ Q, dfc C x u = h := by
  obtain ⟨u, hu⟩ : Q.Nonempty := card_pos.1 (by have := hQ.card; have := hQ.two; omega)
  have h1 := hQ.isMax hu
  have h2 := hC.max_sum h1 (x := x) (by
    simp only [List.mem_cons, mem_toList, mem_erase, not_or, not_and]
    exact ⟨by rintro rfl; exact hx hu, fun _ => hx⟩)
  rw [sumd_eq h1.1.nodup] at h2
  rw [← h2]
  refine sum_congr ?_ fun _ _ => rfl
  rw [List.toFinset_cons, toList_toFinset, insert_erase hu]

/-- Every vertex is far from some member of the core, or lies in it. -/
theorem exhaust {x : ℕ} (hx : x ∉ Q) : ∃ u ∈ Q, 2 ≤ dfc C x u := by
  by_contra! hno
  have h2 := hQ.two
  have hle := hQ.le_q hC
  have hQne : Q.Nonempty := card_pos.1 (by have := hQ.card; omega)
  have h1 : ∀ u ∈ Q, dfc C x u = 1 := by
    have h3 : ∑ u ∈ Q, dfc C x u = ∑ _u ∈ Q, 1 := by rw [hQ.sum_eq hC hx]; simp [hQ.card]
    exact (sum_eq_sum_iff_of_le fun u hu => by have := hno u hu; omega).1 h3
  have h3 : ∀ u, ∃ c, u ∈ Q → (C x u)ᶜ = {c} := by
    obtain ⟨u₀, hu₀⟩ := hQne
    obtain ⟨c₀, _⟩ := card_eq_one.1 (h1 u₀ hu₀)
    intro u
    by_cases hu : u ∈ Q
    · obtain ⟨c, hc⟩ := card_eq_one.1 (h1 u hu); exact ⟨c, fun _ => hc⟩
    · exact ⟨c₀, fun h => absurd h hu⟩
  choose f hf using h3
  have hflex := flex_of_full hC.card hQne hQ.full
  have hfinj : Set.InjOn f Q := by
    intro a ha b hb hab
    by_contra hne
    have := hC.disj (by rw [hQ.card]; omega) hflex hx ha hb hne
    rw [hf a ha, hf b hb, hab] at this
    simp at this
  have hmem : ∀ u ∈ Q, ∀ c, c ≠ f u → c ∈ C x u := fun u hu c hc => by
    by_contra hno'
    have : c ∈ (C x u)ᶜ := by simpa using hno'
    rw [hf u hu, mem_singleton] at this; exact hc this
  rcases hle.eq_or_lt with hhq | hhq
  · obtain ⟨g, hg, hg'⟩ := exists_avoiding_injOn Q (univ : Finset κ) f hfinj (by rw [hQ.card]; exact h2)
      (by rw [hQ.card, card_univ, hC.card]; exact hle)
    have hd : Disjoint Q {x} := by simpa using hx
    refine hC.free _ _ ((Realize.single x).union Q g hg hd (by simp) ?_) ?_
    · intro r hr v hv hvr
      rcases mem_union.1 hv with h | h
      · rw [hQ.full r hr v h hvr.symm]; exact mem_univ _
      · rw [mem_singleton.1 h, hC.symm]; exact hmem r hr _ (hg' r hr).2
    · rw [card_union_of_disjoint hd, hQ.card, hhq]; simp
  · obtain ⟨u₀, hu₀⟩ := hQne
    obtain ⟨t, u, v, htT, huT, hvT, huv, htu, htv, htu₀, huu₀, hvu₀, ht, hu, hv, he, he'⟩ :=
      hC.exists_triple (hQ.isMax hu₀) h2 (insert x Q) (C x)
    simp only [mem_insert, not_or] at htT huT hvT
    set R := Q.erase u₀ with hR
    have hRQ : ∀ r ∈ R, r ∈ Q ∧ r ≠ u₀ := fun r hr => ⟨mem_of_mem_erase hr, ne_of_mem_erase hr⟩
    have hRc : R.card + 1 = h := by rw [hR, card_erase_of_mem hu₀, hQ.card]; omega
    have hrw : ∀ r ∈ R, ∀ w, w ≠ u₀ → w ∉ Q → 2 ≤ dfc C w u₀ → C r w = univ := by
      intro r hr w hw hwQ hd
      have := hQ.twin hC hu₀ hw hd (z := r) (by rintro rfl; exact hwQ (hRQ _ hr).1) (hRQ r hr).2
      rw [hC.symm, ← dfc_eq_zero, this, dfc_eq_zero]
      exact hQ.full _ hu₀ _ (hRQ r hr).1 (hRQ r hr).2.symm
    have hxu₀ : x ≠ u₀ := by rintro rfl; exact hx hu₀
    have hxu : dfc C x u = 1 := by
      rw [hC.dcomm, hQ.twin hC hu₀ huu₀ hu (Ne.symm huT.1) hxu₀, hC.dcomm]; exact h1 _ hu₀
    obtain ⟨cu, hcu⟩ := card_eq_one.1 hxu
    -- the full clique with `u₀` replaced by `u`
    have hQ' : ∀ a ∈ insert u R, ∀ b ∈ insert u R, a ≠ b → C a b = univ := by
      intro a ha b hb hab
      rcases mem_insert.1 ha with ha | ha <;> rcases mem_insert.1 hb with hb | hb
      · exact absurd (ha.trans hb.symm) hab
      · rw [ha, hC.symm]; exact hrw b hb u huu₀ huT.2 hu
      · rw [hb]; exact hrw a ha u huu₀ huT.2 hu
      · exact hQ.full a (hRQ a ha).1 b (hRQ b hb).1 hab
    have huR : u ∉ R := fun h => huT.2 (hRQ u h).1
    have hvR : v ∉ R := fun h => hvT.2 (hRQ v h).1
    have hxR : x ∉ R := fun h => hx (hRQ x h).1
    have hcuf : ∀ r ∈ R, f r ≠ cu := by
      intro r hr hfr
      have := hC.disj (by rw [card_insert_of_notMem huR]; omega)
        (flex_of_full hC.card ⟨u, by simp⟩ hQ') (x := x) (u := u) (v := r)
        (by simp [hxR, Ne.symm huT.1]) (by simp) (by simp [hr]) (by rintro rfl; exact huR hr)
      rw [hcu, hf r (hRQ r hr).1, hfr] at this
      simp at this
    let f' : ℕ → κ := fun r => if r = x then cu else f r
    have hf'inj : Set.InjOn f' (insert x R : Finset ℕ) := by
      intro a ha b hb hab
      have ha' : a ∈ insert x R := ha
      have hb' : b ∈ insert x R := hb
      rw [mem_insert] at ha' hb'
      simp only [f'] at hab
      split_ifs at hab with h3 h4 h4
      · rw [h3, h4]
      · exact absurd hab.symm (hcuf b (hb'.resolve_left h4))
      · exact absurd hab (hcuf a (ha'.resolve_left h3))
      · exact hfinj (hRQ a (ha'.resolve_left h3)).1 (hRQ b (hb'.resolve_left h4)).1 hab
    have hW : (R ∪ insert x {u, v}).card = h + 2 := by
      rw [card_union_of_disjoint, card_insert_of_notMem, card_pair huv]
      · omega
      · simp [Ne.symm huT.1, Ne.symm hvT.1]
      · simp [hxR, huR, hvR]
    have hduv : dfc C u v = h := hQ.inner hC hu₀ huu₀ hvu₀ hu hv huv
    have hflexW : Flex q C (R ∪ insert x {u, v}) := by
      intro B hB
      rw [hW] at hB
      obtain ⟨c₀, hc₀⟩ := exists_color (B := (C u v)ᶜ ∪ B) (by
        have := card_union_le (C u v)ᶜ B
        have h3 : (C u v)ᶜ.card = dfc C u v := rfl
        rw [hC.card]; omega)
      simp only [mem_union, mem_compl, not_or, not_not] at hc₀
      obtain ⟨g, hg, hg'⟩ := exists_avoiding_injOn (insert x R) ((insert c₀ B)ᶜ) f' hf'inj
        (by rw [card_insert_of_notMem hxR]; omega)
        (by rw [card_insert_of_notMem hxR, card_compl, card_insert_of_notMem hc₀.2, hC.card]; omega)
      have hgx := hg' x (mem_insert_self _ _)
      have hgr : ∀ r ∈ R, g r ∉ insert c₀ B ∧ g r ≠ f r := fun r hr => by
        have := hg' r (mem_insert_of_mem hr)
        simp only [f', show r ≠ x by rintro rfl; exact hxR hr, ite_false] at this
        exact ⟨by simpa using this.1, this.2⟩
      simp only [f', ite_true, mem_compl, mem_insert, not_or] at hgx
      have r1 : Realize C {u, v} {c₀} := by
        simpa using Realize.cons (C := C) (x := u) (c := c₀) (S := {v}) (Γ := ∅)
          (by simpa using huv) (by simp) (by simpa using hc₀.1) (.single v)
      have hxcu : ∀ w ∈ ({u, v} : Finset ℕ), g x ∈ C x w := by
        have : g x ∈ C x u := by
          by_contra hno'
          have h4 : g x ∈ (C x u)ᶜ := by simpa using hno'
          rw [hcu, mem_singleton] at h4; exact hgx.2 h4
        intro w hw
        rcases mem_insert.1 hw with rfl | hw
        · exact this
        · rw [mem_singleton.1 hw, ← he]; exact this
      have r2 : Realize C (insert x {u, v}) (insert (g x) {c₀}) :=
        .cons (by simp [Ne.symm huT.1, Ne.symm hvT.1]) (by simpa using hgx.1.1) hxcu r1
      have r3 := r2.union R g (hg.mono (by simp)) (by simp [hxR, huR, hvR]) (by
        intro r hr h3
        rcases mem_insert.1 h3 with h3 | h3
        · exact hxR (hg (by simp) (by simp [hr]) h3.symm ▸ hr)
        · exact (hgr r hr).1 (by rw [mem_singleton.1 h3]; simp)) (by
        intro r hr w hw hwr
        rcases mem_union.1 hw with hw | hw
        · rw [hQ.full r (hRQ r hr).1 w (hRQ w hw).1 hwr.symm]; exact mem_univ _
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · rw [hC.symm]; exact hmem r (hRQ r hr).1 _ (hgr r hr).2
          · rw [hrw r hr _ huu₀ huT.2 hu]; exact mem_univ _
          · rw [hrw r hr _ hvu₀ hvT.2 hv]; exact mem_univ _)
      refine ⟨_, ?_, r3⟩
      rw [disjoint_left]
      intro c hc hcB
      simp only [mem_union, mem_image, mem_insert, mem_singleton] at hc
      rcases hc with ⟨r, hr, rfl⟩ | rfl | rfl
      · exact (hgr r hr).1 (mem_insert_of_mem hcB)
      · exact hgx.1.2 hcB
      · exact hc₀.2 hcB
    refine hC.no_flex (by omega) hflexW (t := t) (u := u) (v := v) ?_ (by simp) (by simp) huv he' ?_
    · simp only [mem_union, mem_insert, mem_singleton, not_or]
      exact ⟨fun h => htT.2 (hRQ t h).1, htT.1, htu, htv⟩
    · have := hQ.inner hC hu₀ htu₀ huu₀ ht hu htu; omega

/-- Membership in the class of a core vertex. -/
theorem exists_class : ∃ m : ℕ → ℕ, (∀ x, m x ∈ Q) ∧ (∀ x, x ≠ m x → 2 ≤ dfc C x (m x)) := by
  have : ∀ x, ∃ u ∈ Q, x ≠ u → 2 ≤ dfc C x u := by
    intro x
    by_cases hx : x ∈ Q
    · exact ⟨x, hx, fun h => absurd rfl h⟩
    · obtain ⟨u, hu, h⟩ := hQ.exhaust hC hx; exact ⟨u, hu, fun _ => h⟩
  choose m h1 h2 using this
  exact ⟨m, h1, h2⟩

variable {m : ℕ → ℕ} (hm : ∀ x, m x ∈ Q) (hm' : ∀ x, x ≠ m x → 2 ≤ dfc C x (m x))
include hm hm'

theorem same {x y : ℕ} (hxy : x ≠ y) (he : m x = m y) : dfc C x y = h := by
  by_cases hx : x = m x
  · have hy : y ≠ m y := by rw [← he, ← hx]; exact hxy.symm
    rw [hC.dcomm]
    have := hQ.far hC (hm y) hy (hm' y hy)
    rw [← he, ← hx] at this; exact this
  · by_cases hy : y = m y
    · have := hQ.far hC (hm x) hx (hm' x hx)
      rw [he, ← hy] at this; exact this
    · exact hQ.inner hC (hm x) hx (he ▸ hy) (hm' x hx) (he ▸ hm' y hy) hxy

theorem diff {x y : ℕ} (he : m x ≠ m y) : C x y = univ := by
  have key : ∀ x u, u ∈ Q → u ≠ m x → u ≠ x → dfc C x u = 0 := by
    intro x u hu hux hne
    by_cases hx : x = m x
    · rw [hx, dfc_eq_zero]; exact hQ.full _ (hm x) _ hu hux.symm
    · rw [hQ.twin hC (hm x) hx (hm' x hx) hne hux, dfc_eq_zero]
      exact hQ.full _ (hm x) _ hu hux.symm
  have h2 := hQ.two
  have hyx : m y ≠ x := by
    intro h
    by_cases hx : x = m x
    · exact he (hx ▸ h ▸ rfl)
    · have := key x (m y) (hm y) he.symm
      have h3 := hm' x hx
      have h4 := hQ.full _ (hm y) _ (hm x) he.symm
      rw [h, ← dfc_eq_zero] at h4; omega
  have hxy : m x ≠ y := by
    intro h
    by_cases hy : y = m y
    · exact he (h.trans hy)
    · have h3 := hm' y hy
      have h4 := hQ.full _ (hm x) _ (hm y) he
      rw [h, ← dfc_eq_zero] at h4; omega
  rw [← dfc_eq_zero]
  by_cases hy : y = m y
  · rw [hy]; exact key x _ (hm y) he.symm hyx
  · by_cases hxy' : x = y
    · exact absurd (congrArg m hxy') he
    · rw [hC.dcomm, hQ.twin hC (hm y) hy (hm' y hy) hxy' hyx.symm, hC.dcomm]
      exact key x _ (hm y) he.symm hyx

/-- Doubling two classes forces equal palettes. -/
theorem flex_two {u₀ v₀ a a' b b' : ℕ} (hu₀ : u₀ ∈ Q) (hv₀ : v₀ ∈ Q) (huv : u₀ ≠ v₀)
    (ha : m a = u₀) (ha' : m a' = u₀) (hb : m b = v₀) (hb' : m b' = v₀) (haa : a ≠ a')
    (hbb : b ≠ b') (hmQ : ∀ u ∈ Q, m u = u) (hne : C a a' ≠ C b b') :
    ∃ W, W.card = h + 2 ∧ Flex q C W ∧ a ∈ W ∧ a' ∈ W ∧
      ∀ w ∈ W, m w = u₀ → w = a ∨ w = a' := by
  have h2 := hQ.two
  set R := (Q.erase u₀).erase v₀ with hR
  have hRm : ∀ r ∈ R, r ∈ Q ∧ m r ≠ u₀ ∧ m r ≠ v₀ := by
    intro r hr
    simp only [hR, mem_erase] at hr
    exact ⟨hr.2.2, by rw [hmQ r hr.2.2]; exact hr.2.1, by rw [hmQ r hr.2.2]; exact hr.1⟩
  have hRc : R.card + 2 = h := by
    rw [hR, card_erase_of_mem (mem_erase.2 ⟨huv.symm, hv₀⟩), card_erase_of_mem hu₀, hQ.card]; omega
  have hmne : ∀ {x y : ℕ}, m x ≠ m y → x ≠ y := fun h h' => h (h' ▸ rfl)
  set Q' := insert a' (insert b' R) with hQ'
  have hb'R : b' ∉ R := fun h => (hRm _ h).2.2 hb'
  have ha'Q : a' ∉ insert b' R := by
    rw [mem_insert, not_or]
    exact ⟨hmne (by rw [ha', hb']; exact huv), fun h => (hRm _ h).2.1 ha'⟩
  have hQ'c : Q'.card = h := by
    rw [hQ', card_insert_of_notMem ha'Q, card_insert_of_notMem hb'R]; omega
  have hQ'm : ∀ x ∈ Q', ∀ y ∈ Q', x ≠ y → m x ≠ m y := by
    intro x hx y hy hxy
    simp only [hQ', mem_insert] at hx hy
    rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
    · exact absurd rfl hxy
    · rw [ha', hb']; exact huv
    · rw [ha']; exact (hRm _ hy).2.1.symm
    · rw [ha', hb']; exact huv.symm
    · exact absurd rfl hxy
    · rw [hb']; exact (hRm _ hy).2.2.symm
    · rw [ha']; exact (hRm _ hx).2.1
    · rw [hb']; exact (hRm _ hx).2.2
    · rw [hmQ _ (hRm _ hx).1, hmQ _ (hRm _ hy).1]; exact hxy
  have hbQ' : b ∉ Q' := by
    simp only [hQ', mem_insert, not_or]
    exact ⟨hmne (by rw [hb, ha']; exact huv.symm), hbb, fun h => (hRm _ h).2.2 hb⟩
  have haQ' : a ∉ insert b Q' := by
    simp only [hQ', mem_insert, not_or]
    exact ⟨hmne (by rw [ha, hb]; exact huv), haa, hmne (by rw [ha, hb']; exact huv),
      fun h => (hRm _ h).2.1 ha⟩
  refine ⟨insert a (insert b Q'), ?_, ?_, by simp, by simp [hQ'], ?_⟩
  · rw [card_insert_of_notMem haQ', card_insert_of_notMem hbQ', hQ'c]
  · intro B hB
    rw [card_insert_of_notMem haQ', card_insert_of_notMem hbQ', hQ'c] at hB
    have hda : (C a a').card + h = q := by
      have := dfc_add_card (C := C) a a'
      rw [hQ.same hC hm hm' haa (by rw [ha, ha']), hC.card] at this; omega
    have hdb : (C b b').card + h = q := by
      have := dfc_add_card (C := C) b b'
      rw [hQ.same hC hm hm' hbb (by rw [hb, hb']), hC.card] at this; omega
    obtain ⟨c₁, hc₁, hc₁B, c₂, hc₂, hc₂B, hcc⟩ : ∃ c₁ ∈ C a a', c₁ ∉ B ∧ ∃ c₂ ∈ C b b', c₂ ∉ B ∧
        c₁ ≠ c₂ := by
      obtain ⟨c, hc, hcB⟩ : ∃ c ∈ C a a', c ∉ B := exists_mem_notMem_of_card_lt_card (by omega)
      by_contra! hno
      have h3 : C b b' ⊆ insert c B := by
        intro d hd
        by_cases hdB : d ∈ B
        · exact mem_insert_of_mem hdB
        · rw [hno c hc hcB d hd hdB]; exact mem_insert_self _ _
      obtain ⟨e, he, heB⟩ : ∃ c ∈ C b b', c ∉ B := exists_mem_notMem_of_card_lt_card (by omega)
      have hec : c = e := hno c hc hcB e he heB
      have h4 : C a a' ⊆ insert c B := by
        intro d hd
        by_cases hdB : d ∈ B
        · exact mem_insert_of_mem hdB
        · rw [hno d hd hdB e he heB, hec]; exact mem_insert_self _ _
      have h5 : (insert c B).card = B.card + 1 := card_insert_of_notMem hcB
      exact hne ((eq_of_subset_of_card_le h4 (by omega)).trans
        (eq_of_subset_of_card_le h3 (by omega)).symm)
    obtain ⟨Γ, hΓ, hΓc⟩ := exists_subset_card_eq (s := (insert c₁ (insert c₂ B))ᶜ) (n := h - 1) (by
      have := card_insert_le c₁ (insert c₂ B)
      have := card_insert_le c₂ B
      rw [card_compl, hC.card]; omega)
    have hΓ' : ∀ c ∈ Γ, c ≠ c₁ ∧ c ≠ c₂ ∧ c ∉ B := fun c hc => by
      have := hΓ hc
      simpa only [mem_compl, mem_insert, not_or] using this
    have r1 : Realize C Q' Γ := realize_full (fun x hx y hy hxy =>
      hQ.diff hC hm hm' (hQ'm x hx y hy hxy)) (by omega)
    have r2 : Realize C (insert b Q') (insert c₂ Γ) := by
      refine .cons hbQ' (fun h => (hΓ' _ h).2.1 rfl) (fun w hw => ?_) r1
      by_cases hwb : w = b'
      · rw [hwb]; exact hc₂
      · rw [hQ.diff hC hm hm']
        · exact mem_univ _
        · rw [hb, ← hb']
          exact hQ'm _ (by simp [hQ']) _ hw (Ne.symm hwb)
    refine ⟨_, ?_, .cons haQ' (c := c₁) ?_ (fun w hw => ?_) r2⟩
    · simp only [disjoint_insert_left]
      refine ⟨hc₁B, hc₂B, disjoint_left.2 fun c hc => (hΓ' c hc).2.2⟩
    · rw [mem_insert, not_or]; exact ⟨hcc, fun h => (hΓ' _ h).1 rfl⟩
    · by_cases hwa : w = a'
      · rw [hwa]; exact hc₁
      · rw [hQ.diff hC hm hm']
        · exact mem_univ _
        · rcases mem_insert.1 hw with rfl | hw
          · rw [ha, hb]; exact huv
          · rw [ha, ← ha']
            exact hQ'm _ (by simp [hQ']) _ hw (Ne.symm hwa)
  · intro w hw hwm
    simp only [hQ', mem_insert] at hw
    rcases hw with rfl | rfl | rfl | rfl | hw
    · exact Or.inl rfl
    · exact absurd (hwm.symm.trans hb) huv
    · exact Or.inr rfl
    · exact absurd (hwm.symm.trans hb') huv
    · exact absurd hwm (hRm _ hw).2.1

theorem classified : Classified q C := by
  have h2 := hQ.two
  have hle := hQ.le_q hC
  have hQne : Q.Nonempty := card_pos.1 (by have := hQ.card; omega)
  have hmQ : ∀ u ∈ Q, m u = u := by
    intro u hu
    by_contra hne
    have h3 := hm' u (Ne.symm hne)
    have h4 := hQ.full u hu _ (hm u) (Ne.symm hne)
    rw [← dfc_eq_zero] at h4; omega
  rcases hle.eq_or_lt with hhq | hhq
  · refine ⟨Q, ∅, m, hQne, by simp [hQ.card, hhq], hm, hmQ, fun x y hxy => ?_⟩
    split_ifs with he
    · have h3 := hQ.same hC hm hm' hxy he
      have h4 := dfc_add_card (C := C) x y
      rw [hC.card] at h4
      exact card_eq_zero.1 (by omega)
    · exact hQ.diff hC hm hm' he
  -- special pairs determine the palettes of all other classes
  have key : ∀ u₀ ∈ Q, ∃ a a', a ≠ a' ∧ m a = u₀ ∧ m a' = u₀ ∧ ∀ v₀ ∈ Q, v₀ ≠ u₀ →
      ∀ b b', b ≠ b' → m b = v₀ → m b' = v₀ → C b b' = C a a' := by
    intro u₀ hu₀
    obtain ⟨t, a, a', htT, haT, haT', haa, hta, hta', htu, hau, hau', ht, ha, ha', -, he⟩ :=
      hC.exists_triple (hQ.isMax hu₀) h2 Q (fun _ => ())
    have hmem : ∀ x, x ≠ u₀ → 2 ≤ dfc C x u₀ → m x = u₀ := by
      intro x _ hd
      by_contra hne
      have h3 := hQ.diff hC hm hm' (x := x) (y := u₀) (by rw [hmQ u₀ hu₀]; exact hne)
      rw [← dfc_eq_zero] at h3; omega
    refine ⟨a, a', haa, hmem a hau ha, hmem a' hau' ha', fun v₀ hv₀ hvu b b' hbb hb hb' => ?_⟩
    by_contra hne
    obtain ⟨W, hW, hfl, haW, haW', hWm⟩ := hQ.flex_two hC hm hm' hu₀ hv₀ hvu.symm
      (hmem a hau ha) (hmem a' hau' ha') hb hb' haa hbb hmQ (Ne.symm hne)
    refine hC.no_flex (by omega) hfl (t := t) ?_ haW haW' haa he ?_
    · intro htW
      rcases hWm t htW (hmem t htu ht) with h | h
      · exact hta h
      · exact hta' h
    · have := hQ.inner hC hu₀ htu hau ht ha hta; omega
  obtain ⟨u₀, hu₀, v₀, hv₀, huv⟩ := one_lt_card.1 (by rw [hQ.card]; omega : 1 < Q.card)
  obtain ⟨a, a', haa, ha, ha', hA⟩ := key u₀ hu₀
  obtain ⟨b, b', hbb, hb, hb', hB⟩ := key v₀ hv₀
  have hPc : (C a a').card + h = q := by
    have := dfc_add_card (C := C) a a'
    rw [hQ.same hC hm hm' haa (by rw [ha, ha']), hC.card] at this; omega
  refine ⟨Q, C a a', m, hQne, by rw [hQ.card]; omega, hm, hmQ, fun x y hxy => ?_⟩
  split_ifs with he
  · by_cases hx : m x = u₀
    · rw [hB u₀ hu₀ huv x y hxy hx (he ▸ hx), hA v₀ hv₀ huv.symm b b' hbb hb hb']
    · exact hA (m x) (hm x) hx x y hxy rfl he.symm
  · exact hQ.diff hC hm hm' he

end Core

omit [DecidableEq κ] [Fintype κ] in
/-- Two colors serve some apex and the opposite edge of a triangle whose missing colors differ. -/
theorem six (α β γ c d : κ) (h : α ≠ γ) (hcd : c ≠ d) :
    (c ≠ α ∧ c ≠ β ∧ d ≠ γ) ∨ (d ≠ α ∧ d ≠ β ∧ c ≠ γ) ∨ (c ≠ α ∧ c ≠ γ ∧ d ≠ β) ∨
      (d ≠ α ∧ d ≠ γ ∧ c ≠ β) ∨ (c ≠ β ∧ c ≠ γ ∧ d ≠ α) ∨ (d ≠ β ∧ d ≠ γ ∧ c ≠ α) := by
  grind

namespace Typical

variable (hC : Typical q C)
include hC

/-- When a longest list has one vertex, all pairs miss one common color. -/
theorem classified_one (hq : 2 ≤ q) (hl : ∀ l, Good C l → l.length ≤ 1) : Classified q C := by
  have h1 : ∀ x y, x ≠ y → dfc C x y = 1 := by
    intro x y hxy
    have := hC.max_sum (h := 1) (l := [y]) ⟨⟨by simp, by simp, trivial⟩, rfl, hl⟩ (x := x)
      (by simpa using hxy)
    simpa [sumd] using this
  obtain ⟨c₀, -⟩ := card_eq_one.1 (h1 0 1 (by omega))
  have h2 : ∀ x y, ∃ c, x ≠ y → (C x y)ᶜ = {c} := by
    intro x y
    by_cases hxy : x = y
    · exact ⟨c₀, fun h => absurd hxy h⟩
    · obtain ⟨c, hc⟩ := card_eq_one.1 (h1 x y hxy); exact ⟨c, fun _ => hc⟩
  choose f hf using h2
  have hmem : ∀ x y, x ≠ y → ∀ c, c ∈ C x y ↔ c ≠ f x y := fun x y hxy c => by
    have : c ∈ (C x y)ᶜ ↔ c = f x y := by rw [hf x y hxy, mem_singleton]
    rw [mem_compl] at this; tauto
  have hfs : ∀ x y, x ≠ y → f x y = f y x := fun x y hxy => by
    have := hf x y hxy
    rw [hC.symm, hf y x hxy.symm] at this
    exact (singleton_injective this).symm
  -- an apex star and one more edge
  have hreal : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → ∀ c d, c ≠ d → c ≠ f x y → c ≠ f x z → d ≠ f y z →
      Realize C {x, y, z} {c, d} := by
    intro x y z hxy hxz hyz c d hcd h3 h4 h5
    have r1 : Realize C {y, z} {d} := by
      simpa using Realize.cons (C := C) (x := y) (c := d) (S := {z}) (Γ := ∅)
        (by simpa using hyz) (by simp) (by simpa using (hmem y z hyz d).2 h5) (.single z)
    refine .cons (by simp [hxy, hxz]) (by simpa using hcd) ?_ r1
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact (hmem x v hxy c).2 h3
    · rw [mem_singleton.1 hv]; exact (hmem x z hxz c).2 h4
  have hflex : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → f x y ≠ f y z → Flex q C {x, y, z} := by
    intro x y z hxy hxz hyz hne B hB
    have hc3 : ({x, y, z} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
    rw [hc3] at hB
    obtain ⟨c, d, hcd, hcB, hdB⟩ : ∃ c d, c ≠ d ∧ c ∉ B ∧ d ∉ B := by
      obtain ⟨c, hc, d, hd, hcd⟩ := one_lt_card.1 (show 1 < Bᶜ.card by
        rw [card_compl, hC.card]; omega)
      exact ⟨c, d, hcd, by simpa using hc, by simpa using hd⟩
    have hdis : Disjoint ({c, d} : Finset κ) B := by simp [hcB, hdB]
    have e1 := hfs x y hxy
    have e2 := hfs x z hxz
    have e3 := hfs y z hyz
    have p1 : ({y, x, z} : Finset ℕ) = {x, y, z} := by ext; simp; tauto
    have p2 : ({z, x, y} : Finset ℕ) = {x, y, z} := by ext; simp; tauto
    have pc : ({d, c} : Finset κ) = {c, d} := pair_comm _ _
    have r1 := hreal x y z hxy hxz hyz c d hcd
    have r2 := hreal x y z hxy hxz hyz d c hcd.symm
    have r3 := hreal y x z hxy.symm hyz hxz c d hcd
    have r4 := hreal y x z hxy.symm hyz hxz d c hcd.symm
    have r5 := hreal z x y hxz.symm hyz.symm hxy c d hcd
    have r6 := hreal z x y hxz.symm hyz.symm hxy d c hcd.symm
    rw [pc] at r2 r4 r6
    rw [p1] at r3 r4
    rw [p2] at r5 r6
    refine ⟨{c, d}, hdis, ?_⟩
    rw [← e1] at r3 r4
    rw [← e2, ← e3] at r5 r6
    rcases six (f x y) (f x z) (f y z) c d hne hcd with h | h | h | h | h | h
    exacts [r1 h.1 h.2.1 h.2.2, r2 h.1 h.2.1 h.2.2, r3 h.1 h.2.1 h.2.2, r4 h.1 h.2.1 h.2.2,
      r5 h.1 h.2.1 h.2.2, r6 h.1 h.2.1 h.2.2]
  have htri : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → f x y = f y z := by
    intro x y z hxy hxz hyz
    by_contra hne
    have hc3 : ({x, y, z} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
    have hfl := hflex x y z hxy hxz hyz hne
    have hinf : (({x, y, z} : Finset ℕ) : Set ℕ)ᶜ.Infinite := (finite_toSet _).infinite_compl
    obtain ⟨t, ht, t', ht', htt, he⟩ := hinf.exists_ne_map_eq_of_mapsTo (t := Set.univ)
      (f := fun t => (f t x, f t y)) (fun _ _ => Set.mem_univ _) Set.finite_univ
    simp only [coe_insert, coe_singleton, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at ht ht'
    simp only [Prod.mk.injEq] at he
    have hdis := hC.disj (by omega) hfl (x := t) (u := x) (v := y) (by simp [ht]) (by simp)
      (by simp) hxy
    rw [hf t x ht.1, hf t y ht.2.1, disjoint_singleton] at hdis
    -- the triangle `w t t'` is monochromatic for `w = x, y`
    have mono : ∀ w w', w ≠ w' → t ≠ w → t' ≠ w → t ≠ w' → t' ≠ w' → f t w = f t' w →
        f t w' = f t' w' → f t w = f t t' := by
      intro w w' hww h3 h4 h5 h6 h7 h8
      by_contra hne'
      have hfl' := hflex w t t' h3.symm h4.symm htt (by rw [hfs w t h3.symm]; exact hne')
      have hc3' : ({w, t, t'} : Finset ℕ).card = 3 := by
        rw [card_insert_of_notMem (by simp [h3.symm, h4.symm]), card_pair htt]
      have := hC.disj (by have := hC.free.card_ne hfl; omega) hfl' (x := w') (u := t) (v := t')
        (by simp [hww.symm, h5.symm, h6.symm]) (by simp) (by simp) htt
      rw [hf w' t h5.symm, hf w' t' h6.symm, disjoint_singleton, hfs w' t h5.symm,
        hfs w' t' h6.symm] at this
      exact this h8
    exact hdis ((mono x y hxy ht.1 ht'.1 ht.2.1 ht'.2.1 he.1 he.2).trans
      (mono y x hxy.symm ht.2.1 ht'.2.1 ht.1 ht'.1 he.2 he.1).symm)
  have hconst : ∀ x y, x ≠ y → f x y = f 0 1 := by
    have hz : ∀ y, y ≠ 0 → f 0 y = f 0 1 := by
      intro y hy
      by_cases hy1 : y = 1
      · rw [hy1]
      · rw [hfs 0 1 (by omega), ← htri 1 0 y (by omega) (Ne.symm hy1) (Ne.symm hy)]
    intro x y hxy
    by_cases hx : x = 0
    · rw [hx]; exact hz y (by rintro rfl; exact hxy hx)
    · by_cases hy : y = 0
      · rw [hy, hfs x 0 hx]; exact hz x hx
      · rw [← htri 0 x y (Ne.symm hx) (Ne.symm hy) hxy]; exact hz x hx
  refine ⟨{0}, univ.erase (f 0 1), fun _ => 0, by simp, ?_, by simp, by simp, fun x y hxy => ?_⟩
  · rw [card_erase_of_mem (mem_univ _), card_univ, hC.card]; simp; omega
  · ext c
    rw [hmem x y hxy, hconst x y hxy]; simp

/-- **Structure of typical arrays.** -/
theorem classified (hq : 2 ≤ q) : Classified q C := by
  obtain ⟨h, l, h1, hhq, hl⟩ := hC.exists_isMax
  rcases h1.eq_or_lt with rfl | hh
  · exact hC.classified_one hq hl.2.2
  · have hfull := hC.list_full hh l [] (by simpa using hl)
    have hQ : Core h C l.toFinset := ⟨hh, hl.2.2, by rw [card_toFinset hl.1, hl.2.1],
      fun x hx y hy hxy => hfull x (by simpa using hx) y (by simpa using hy) hxy.symm⟩
    obtain ⟨m, hm, hm'⟩ := hQ.exists_class hC
    exact hQ.classified hC hm hm'

end Typical
end OrderedStarCliques
