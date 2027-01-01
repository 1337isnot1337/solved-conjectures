import Conjectures.ErdosPurdySphericalTriangles.Inputs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting entries on bad curves

The finite counts of Section 8.3. They use only the intersection and fibre bounds of the curves.
-/

namespace ErdosPurdySphericalTriangles

open Finset

theorem AtMost.card_le {α : Type*} {K : ℕ} {S : Set α} (h : AtMost K S) (T : Finset α)
    (hT : ∀ x ∈ T, x ∈ S) : T.card ≤ K := by
  obtain ⟨U, hU, hS⟩ := h
  exact (card_le_card fun x hx => hS (hT x hx)).trans hU

open Classical in
/-- Sets that pairwise meet in at most `K` points have at most `|Y| + K |𝒞|²` memberships among
the points of `Y`. -/
theorem membership_bound {α : Type*} {K : ℕ} (Y : Finset α) (𝒞 : Finset (Set α))
    (h : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → AtMost K (C ∩ C')) :
    ∑ y ∈ Y, (𝒞.filter fun C => y ∈ C).card ≤ Y.card + K * 𝒞.card ^ 2 := by
  have h1 : ∀ y ∈ Y, (𝒞.filter fun C => y ∈ C).card ≤
      1 + (𝒞.offDiag.filter fun p => y ∈ p.1 ∧ y ∈ p.2).card := by
    intro y _
    have e : (𝒞.offDiag.filter fun p => y ∈ p.1 ∧ y ∈ p.2) =
        (𝒞.filter fun C => y ∈ C).offDiag := by
      ext ⟨a, b⟩; simp only [mem_filter, mem_offDiag]; tauto
    rw [e, offDiag_card]
    set c := (𝒞.filter fun C => y ∈ C).card
    rcases c with _ | _ | c
    · simp
    · simp
    · have : (c + 1 + 1) * (c + 1 + 1) - (c + 1 + 1) = (c + 2) * (c + 1) := by
        rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
      rw [this]; nlinarith
  calc ∑ y ∈ Y, (𝒞.filter fun C => y ∈ C).card
      ≤ ∑ y ∈ Y, (1 + (𝒞.offDiag.filter fun p => y ∈ p.1 ∧ y ∈ p.2).card) := sum_le_sum h1
    _ = Y.card + ∑ p ∈ 𝒞.offDiag, (Y.filter fun y => y ∈ p.1 ∧ y ∈ p.2).card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
        congr 1
        simp only [card_filter]
        exact sum_comm
    _ ≤ Y.card + ∑ _p ∈ 𝒞.offDiag, K := by
        refine Nat.add_le_add_left (sum_le_sum ?_) _
        rintro ⟨C, C'⟩ hp
        obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp hp
        exact (h C h1 C' h2 h3).card_le _ fun y hy => (mem_filter.mp hy).2
    _ ≤ Y.card + K * 𝒞.card ^ 2 := by
        rw [sum_const, smul_eq_mul, offDiag_card, mul_comm]
        gcongr
        rw [pow_two]; exact Nat.sub_le _ _

open Classical in
/-- Entries `(a, b, y)` whose site `y` lies on a component of `(a, b)` that has few partners
`b` for `a`. Here `near a` contains the possible partners and `Y a` the possible shared sites. -/
theorem small_fibre_bound {K m : ℕ} (P : Finset Site) (near Y : Site → Finset Site)
    (Q : Set Site → Site → Site → Prop) (hm : ∀ a ∈ P, (near a).card ≤ m)
    (few : ∀ a ∈ P, ∀ b ∈ near a, AtMost K {C | Q C a b})
    (inter : ∀ C C' a b a' b', Q C a b → Q C' a' b' → C ≠ C' → AtMost K (C ∩ C'))
    (fibre : ∀ C a, AtMost K {b | Q C a b}) (E : Finset (Site × Site × Site))
    (hE : ∀ a b y, (a, b, y) ∈ E → a ∈ P ∧ b ∈ near a ∧ y ∈ Y a ∧ ∃ C, Q C a b ∧ y ∈ C) :
    E.card ≤ K * ∑ a ∈ P, (Y a).card + P.card * (K * (K * (K * m) ^ 2)) := by
  have hper : ∀ a ∈ P, (E.filter fun t => t.1 = a).card ≤
      K * ((Y a).card + K * (K * m) ^ 2) := by
    intro a ha
    have hf : ∀ b ∈ near a, ∃ T : Finset (Set Site), T.card ≤ K ∧ ∀ C, Q C a b → C ∈ T := by
      intro b hb; obtain ⟨T, h1, h2⟩ := few a ha b hb; exact ⟨T, h1, fun C hC => h2 hC⟩
    choose! T hT1 hT2 using hf
    set 𝒞 := ((near a).biUnion T).filter fun C => ∃ b, Q C a b with h𝒞
    have hc : 𝒞.card ≤ K * m := by
      refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
      refine (sum_le_sum hT1).trans ?_
      rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (hm a ha)
    have hi := membership_bound (K := K) (Y a) 𝒞 (by
      intro C hC C' hC' hne
      obtain ⟨b, hb⟩ := (mem_filter.mp hC).2
      obtain ⟨b', hb'⟩ := (mem_filter.mp hC').2
      exact inter C C' a b a b' hb hb' hne)
    have hpair : (E.filter fun t => t.1 = a).card ≤
        K * ((Y a).sigma fun y => 𝒞.filter fun C => y ∈ C).card := by
      have hex : ∀ t ∈ E.filter (fun t => t.1 = a), ∃ C, Q C a t.2.1 ∧ t.2.2 ∈ C := by
        rintro ⟨a', b, y⟩ ht
        obtain ⟨ht1, h⟩ := mem_filter.mp ht
        change a' = a at h
        subst h
        exact (hE _ _ _ ht1).2.2.2
      choose! c hc1 hc2 using hex
      refine card_le_mul_card_image_of_maps_to (f := fun t => ⟨t.2.2, c t⟩) ?_ K ?_
      · rintro ⟨a', b, y⟩ ht
        have e1 := hc1 _ ht
        have e2 := hc2 _ ht
        obtain ⟨ht', h⟩ := mem_filter.mp ht
        change a' = a at h
        subst h
        obtain ⟨-, hb, hy, -⟩ := hE _ _ _ ht'
        exact mem_sigma.mpr ⟨hy, mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_biUnion.mpr ⟨b, hb, hT2 b hb _ e1⟩, b, e1⟩, e2⟩⟩
      · rintro ⟨y, C⟩ -
        rw [← card_image_of_injOn (f := fun t : Site × Site × Site => t.2.1)]
        · refine (fibre C a).card_le _ ?_
          intro b hb
          obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
          obtain ⟨ht, he⟩ := mem_filter.mp ht
          have e1 := hc1 _ ht
          have : c t = C := by
            have := congrArg (fun p : (_ : Site) × Set Site => p.2) he
            exact this
          rw [this] at e1
          exact e1
        · rintro ⟨a1, b1, y1⟩ h1 ⟨a2, b2, y2⟩ h2 hb
          obtain ⟨h1, e1⟩ := mem_filter.mp h1
          obtain ⟨h2, e2⟩ := mem_filter.mp h2
          have f1 := (mem_filter.mp h1).2
          have f2 := (mem_filter.mp h2).2
          have g1 := congrArg (fun p : (_ : Site) × Set Site => p.1) (e1.trans e2.symm)
          dsimp only at f1 f2 g1 hb
          rw [f1, f2, g1, hb]
    rw [card_sigma] at hpair
    refine hpair.trans (Nat.mul_le_mul_left _ (hi.trans ?_))
    gcongr
  calc E.card = ∑ a ∈ P, (E.filter fun t => t.1 = a).card :=
        card_eq_sum_card_fiberwise fun t ht => by
          obtain ⟨a, b, y⟩ := t; exact (hE a b y ht).1
    _ ≤ ∑ a ∈ P, K * ((Y a).card + K * (K * m) ^ 2) := sum_le_sum hper
    _ = _ := by
        rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul]; ring

/-- A surviving pair of sites `(x, y)`. No component of type `circle` with more than `q` sites of
`P` contains `y` and has `x` as an exceptional first site. -/
def Survives (K : ℕ) (Hts : Finset ℝ) (o : Site) (R : Set Site → Site → Site → Prop)
    (P : Finset Site) (q : ℝ) (x y : Site) : Prop :=
  ∀ C, CircleType K Hts o R C → y ∈ C → {b | R C x b}.Infinite →
    ∀ T ⊆ P, (∀ p ∈ T, p ∈ C) → (T.card : ℝ) ≤ q

open Classical in
/-- The count of bad entries in one direction. The entries are triples `(a, b, y)` such that `a`
and `b` have a common class and an allowed dot product, and `y` is bad for `(a, b)` and completes
both `a` and `b` to triangles of `S`. -/
theorem bad_entries {K m : ℕ} {k l s q : ℝ} (hq : 0 ≤ q) {o : Site}
    {F Hts : Finset ℝ} {R : Set Site → Site → Site → Prop} (hR : BadCurves K k l s o F Hts R)
    (P : Finset Site) (hP : ∀ p ∈ P, OnSphere p) (ho : o ∉ P) (cls : Site → ℕ)
    (hm : ∀ a ∈ P, (P.filter fun b => cls a = cls b).card ≤ m)
    (S : Finset (Site × Site × Site))
    (hS : ∀ x y z, (x, y, z) ∈ S → x ∈ P ∧ y ∈ P ∧ z ∈ P ∧ Strict k l s x y z)
    (hsurv : ∀ x y z, (x, y, z) ∈ S → Survives K Hts o R P q x y)
    (E : Finset (Site × Site × Site))
    (hE : ∀ a b y, (a, b, y) ∈ E → cls a = cls b ∧ dot a b ∉ F ∧ Bad k l s a b y ∧
      (∃ z, (a, y, z) ∈ S) ∧ ∃ z, (b, y, z) ∈ S) :
    (E.card : ℝ) ≤ K * (P.card * m) + 2 * (K * S.card + P.card * (K * (K * (K * m) ^ 2)))
      + K * (P.card * m) * q := by
  have hmemP : ∀ a b y, (a, b, y) ∈ E → a ∈ P ∧ b ∈ P ∧ y ∈ P := by
    intro a b y h
    obtain ⟨-, -, -, ⟨z, hz⟩, w, hw⟩ := hE a b y h
    exact ⟨(hS _ _ _ hz).1, (hS _ _ _ hw).1, (hS _ _ _ hz).2.1⟩
  set N := (P ×ˢ P).filter fun p => cls p.1 = cls p.2 ∧ dot p.1 p.2 ∉ F with hN
  have hNc : N.card ≤ P.card * m := by
    have : N.card ≤ ∑ a ∈ P, (P.filter fun b => cls a = cls b).card := by
      rw [← card_sigma]
      refine card_le_card_of_injOn (fun p => ⟨p.1, p.2⟩) ?_ ?_
      · rintro ⟨a, b⟩ h
        obtain ⟨h, h1, -⟩ := mem_filter.mp h
        obtain ⟨ha, hb⟩ := mem_product.mp h
        exact mem_sigma.mpr ⟨ha, mem_filter.mpr ⟨hb, h1⟩⟩
      · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
        simpa using h
    refine this.trans ((sum_le_sum hm).trans ?_)
    rw [sum_const, smul_eq_mul]
  have hEN : ∀ a b y, (a, b, y) ∈ E → (a, b) ∈ N := by
    intro a b y h
    obtain ⟨h1, h2, -⟩ := hmemP a b y h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, (hE a b y h).1, (hE a b y h).2.1⟩
  -- shared sites of the triangles of `S` with a given first site
  let Y : Site → Finset Site := fun a => P.filter fun y => ∃ z, (a, y, z) ∈ S
  have hY : ∑ a ∈ P, (Y a).card ≤ S.card := by
    rw [← card_sigma]
    refine card_le_card_of_surjOn (fun t => ⟨t.1, t.2.1⟩) ?_
    rintro ⟨a, y⟩ h
    obtain ⟨z, hz⟩ := (mem_filter.mp (mem_sigma.mp h).2).2
    exact ⟨(a, y, z), hz, rfl⟩
  have hfewS : ∀ a b, (a, b) ∈ N → AtMost K {C | R C a b} := by
    intro a b h
    obtain ⟨h, -, h2⟩ := mem_filter.mp h
    obtain ⟨ha, hb⟩ := mem_product.mp h
    exact hR.few a b (hP a ha) (hP b hb) h2
  set E0 := E.filter fun t => ∀ C, R C t.1 t.2.1 → t.2.2 ∉ C with hE0
  set E1 := E.filter fun t => ∃ C, (R C t.1 t.2.1 ∧ {b | R C t.1 b}.Finite) ∧ t.2.2 ∈ C with hE1
  set E2 := E.filter fun t => ∃ C, (R C t.1 t.2.1 ∧ {a | R C a t.2.1}.Finite) ∧ t.2.2 ∈ C with hE2
  set E3 := E.filter fun t => ∃ C, R C t.1 t.2.1 ∧ {b | R C t.1 b}.Infinite ∧
    {a | R C a t.2.1}.Infinite ∧ t.2.2 ∈ C with hE3
  have hcov : E ⊆ E0 ∪ E1 ∪ E2 ∪ E3 := by
    intro t ht
    by_cases h0 : ∀ C, R C t.1 t.2.1 → t.2.2 ∉ C
    · simp only [mem_union]; exact Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨ht, h0⟩)))
    push Not at h0
    obtain ⟨C, h1, h2⟩ := h0
    by_cases f1 : {b | R C t.1 b}.Finite
    · simp only [mem_union]
      exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨ht, C, ⟨h1, f1⟩, h2⟩)))
    by_cases f2 : {a | R C a t.2.1}.Finite
    · simp only [mem_union]
      exact Or.inl (Or.inr (mem_filter.mpr ⟨ht, C, ⟨h1, f2⟩, h2⟩))
    · simp only [mem_union]
      exact Or.inr (mem_filter.mpr ⟨ht, C, h1, f1, f2, h2⟩)
  have b0 : E0.card ≤ K * (P.card * m) := by
    refine (card_le_mul_card_image_of_maps_to (t := N) (f := fun t => (t.1, t.2.1)) ?_ K ?_).trans
      (Nat.mul_le_mul_left _ hNc)
    · rintro ⟨a, b, y⟩ ht; exact hEN a b y (mem_filter.mp ht).1
    · rintro ⟨a, b⟩ hab
      obtain ⟨h, -, h2⟩ := mem_filter.mp hab
      obtain ⟨ha, hb⟩ := mem_product.mp h
      rw [← card_image_of_injOn (f := fun t : Site × Site × Site => t.2.2)]
      · refine (hR.cover a b (hP a ha) (hP b hb) h2).card_le _ ?_
        intro y hy
        obtain ⟨⟨a', b', y'⟩, ht, hyy⟩ := mem_image.mp hy
        obtain ⟨ht1, he⟩ := mem_filter.mp ht
        obtain ⟨ht2, hC⟩ := mem_filter.mp ht1
        have e1 := congrArg Prod.fst he
        have e2 := congrArg Prod.snd he
        dsimp only at e1 e2 hyy hC
        subst e1; subst e2; subst hyy
        refine ⟨fun h => ho (h ▸ (hmemP _ _ _ ht2).2.2), (hE _ _ _ ht2).2.2.1, hC⟩
      · rintro ⟨a1, b1, y1⟩ h1 ⟨a2, b2, y2⟩ h2 hy
        have e := (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        dsimp only at e1 e2 hy
        rw [e1, e2, hy]
  have b1 : E1.card ≤ K * S.card + P.card * (K * (K * (K * m) ^ 2)) := by
    refine (small_fibre_bound (K := K) (m := m) P
      (fun a => P.filter fun b => cls a = cls b ∧ dot a b ∉ F) Y
      (fun C a b => R C a b ∧ {b | R C a b}.Finite) ?_ ?_ ?_ ?_ E1 ?_).trans ?_
    · intro a ha
      refine (card_le_card ?_).trans (hm a ha)
      intro b hb
      obtain ⟨h1, h2, -⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨h1, h2⟩
    · intro a ha b hb
      obtain ⟨h1, h2⟩ := mem_filter.mp hb
      obtain ⟨T, hT, h⟩ := hfewS a b (mem_filter.mpr ⟨mem_product.mpr ⟨ha, h1⟩, h2⟩)
      exact ⟨T, hT, fun C hC => h hC.1⟩
    · intro C C' a b a' b' h h' hne; exact hR.inter C C' a b a' b' h.1 h'.1 hne
    · intro C a
      by_cases hf : {b | R C a b}.Finite
      · obtain ⟨T, hT, h⟩ := hR.fibre C a hf
        exact ⟨T, hT, fun b hb => h hb.1⟩
      · exact ⟨∅, by simp, fun b hb => (hf hb.2).elim⟩
    · intro a b y h
      obtain ⟨h, hC⟩ := mem_filter.mp h
      obtain ⟨h1, h2, h3⟩ := hmemP a b y h
      obtain ⟨g1, g2, -, g3, -⟩ := hE a b y h
      exact ⟨h1, mem_filter.mpr ⟨h2, g1, g2⟩, mem_filter.mpr ⟨h3, g3⟩, hC⟩
    · gcongr
  have b2 : E2.card ≤ K * S.card + P.card * (K * (K * (K * m) ^ 2)) := by
    have hsw : E2.card = (E2.image fun t => (t.2.1, t.1, t.2.2)).card := by
      rw [card_image_of_injective]
      rintro ⟨a, b, y⟩ ⟨a', b', y'⟩ h
      simp only [Prod.mk.injEq] at h ⊢
      tauto
    rw [hsw]
    refine (small_fibre_bound (K := K) (m := m) P
      (fun a => P.filter fun b => cls a = cls b ∧ dot b a ∉ F) Y
      (fun C a b => R C b a ∧ {b | R C b a}.Finite) ?_ ?_ ?_ ?_ _ ?_).trans ?_
    · intro a ha
      refine (card_le_card ?_).trans (hm a ha)
      intro b hb
      obtain ⟨h1, h2, -⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨h1, h2⟩
    · intro a ha b hb
      obtain ⟨h1, h2, h3⟩ := mem_filter.mp hb
      obtain ⟨T, hT, h⟩ := hfewS b a (mem_filter.mpr ⟨mem_product.mpr ⟨h1, ha⟩, h2.symm, h3⟩)
      exact ⟨T, hT, fun C hC => h hC.1⟩
    · intro C C' a b a' b' h h' hne; exact hR.inter C C' b a b' a' h.1 h'.1 hne
    · intro C a
      by_cases hf : {b | R C b a}.Finite
      · obtain ⟨T, hT, h⟩ := hR.fibre' C a hf
        exact ⟨T, hT, fun b hb => h hb.1⟩
      · exact ⟨∅, by simp, fun b hb => (hf hb.2).elim⟩
    · intro b a y h
      obtain ⟨⟨a', b', y'⟩, ht, he⟩ := mem_image.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨ht1, hC⟩ := mem_filter.mp ht
      obtain ⟨h1, h2, h3⟩ := hmemP _ _ _ ht1
      obtain ⟨g1, g2, -, -, g3⟩ := hE _ _ _ ht1
      exact ⟨h2, mem_filter.mpr ⟨h1, g1.symm, g2⟩, mem_filter.mpr ⟨h3, g3⟩, hC⟩
    · gcongr
  have b3 : (E3.card : ℝ) ≤ K * (P.card * m) * q := by
    have hex : ∀ t ∈ E3, ∃ C, R C t.1 t.2.1 ∧ {b | R C t.1 b}.Infinite ∧
      {a | R C a t.2.1}.Infinite ∧ t.2.2 ∈ C := fun t ht => (mem_filter.mp ht).2
    choose! c hc1 hc2 hc3 hc4 using hex
    have hf : ∀ p ∈ N, ∃ T : Finset (Set Site), T.card ≤ K ∧ ∀ C, R C p.1 p.2 → C ∈ T := by
      rintro ⟨a, b⟩ hb; obtain ⟨T, h1, h2⟩ := hfewS a b hb; exact ⟨T, h1, fun C hC => h2 hC⟩
    choose! T hT1 hT2 using hf
    let W := N.sigma T
    have hW : W.card ≤ K * (P.card * m) := by
      rw [card_sigma]
      refine (sum_le_sum hT1).trans ?_
      rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ hNc
    have hmaps : ∀ t ∈ E3, (⟨(t.1, t.2.1), c t⟩ : (_ : Site × Site) × Set Site) ∈ W := by
      rintro ⟨a, b, y⟩ ht
      have h1 := hEN a b y (mem_filter.mp ht).1
      exact mem_sigma.mpr ⟨h1, hT2 _ h1 _ (hc1 _ ht)⟩
    have hcount := card_eq_sum_card_fiberwise (f := fun t : Site × Site × Site =>
      (⟨(t.1, t.2.1), c t⟩ : (_ : Site × Site) × Set Site)) hmaps
    rw [hcount]
    push_cast
    have hfib : ∀ w ∈ W, ((E3.filter fun t =>
        (⟨(t.1, t.2.1), c t⟩ : (_ : Site × Site) × Set Site) = w).card : ℝ) ≤ q := by
      rintro ⟨⟨a, b⟩, C⟩ -
      set G := E3.filter fun t =>
        (⟨(t.1, t.2.1), c t⟩ : (_ : Site × Site) × Set Site) = ⟨(a, b), C⟩ with hG
      have hmem : ∀ t ∈ G, t ∈ E3 ∧ t.1 = a ∧ t.2.1 = b ∧ c t = C := by
        intro t ht
        obtain ⟨h1, h2⟩ := mem_filter.mp ht
        have e1 := congrArg (fun p : (_ : Site × Site) × Set Site => p.1.1) h2
        have e2 := congrArg (fun p : (_ : Site × Site) × Set Site => p.1.2) h2
        have e3 := congrArg (fun p : (_ : Site × Site) × Set Site => p.2) h2
        exact ⟨h1, e1, e2, e3⟩
      rcases G.eq_empty_or_nonempty with h0 | ⟨⟨a', b', y⟩, ht⟩
      · rw [h0]; simpa using hq
      obtain ⟨h1, e1, e2, e3⟩ := hmem _ ht
      have i1 := hc1 _ h1; have i2 := hc2 _ h1; have i3 := hc3 _ h1; have i4 := hc4 _ h1
      dsimp only at e1 e2 i1 i2 i3 i4
      rw [e3] at i1 i2 i3 i4
      subst e1; subst e2
      have hE' := (mem_filter.mp h1).1
      obtain ⟨-, hF, -, ⟨z, hz⟩, -⟩ := hE _ _ _ hE'
      have := hsurv _ _ _ hz C (hR.circle C _ _ i1 hF i2 i3) i4 i2
        (G.image fun t => t.2.2) (by
          intro w hw
          obtain ⟨⟨a2, b2, y2⟩, h2, rfl⟩ := mem_image.mp hw
          exact (hmemP _ _ _ (mem_filter.mp (hmem _ h2).1).1).2.2) (by
          intro w hw
          obtain ⟨t, h2, rfl⟩ := mem_image.mp hw
          have := hc4 _ (hmem _ h2).1
          rwa [(hmem _ h2).2.2.2] at this)
      rwa [card_image_of_injOn] at this
      rintro ⟨a1, b1, y1⟩ h1 ⟨a2, b2, y2⟩ h2 hy
      have f1 := hmem _ h1
      have f2 := hmem _ h2
      dsimp only at f1 f2 hy
      rw [f1.2.1, f1.2.2.1, f2.2.1, f2.2.2.1, hy]
    refine (sum_le_sum hfib).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have : (W.card : ℝ) ≤ K * (P.card * m) := by exact_mod_cast hW
    gcongr
  have hsum : (E.card : ℝ) ≤ E0.card + E1.card + E2.card + E3.card := by
    have := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
    exact_mod_cast this
  have b0' : (E0.card : ℝ) ≤ K * (P.card * m) := by exact_mod_cast b0
  have b1' : (E1.card : ℝ) ≤ K * S.card + P.card * (K * (K * (K * m) ^ 2)) := by exact_mod_cast b1
  have b2' : (E2.card : ℝ) ≤ K * S.card + P.card * (K * (K * (K * m) ^ 2)) := by exact_mod_cast b2
  linarith

end ErdosPurdySphericalTriangles
