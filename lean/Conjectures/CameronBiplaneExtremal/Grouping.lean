import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Random labels and merging of pieces

The written proof twice merges small pieces into large blocks according to random labels, and then
makes every piece that takes part in an unwanted event a block of its own. This file has the
counting versions of the expectation arguments (`exists_label`), the common part of Lemmas 6
and 7 (`merged_count`, `merged_inter`), and the construction of the blocks of type 3 from the
traces with Lemma 7 (`grouping`).
-/

namespace CameronBiplaneExtremal

open Finset

section Labels

variable {T L : Type*} [DecidableEq T] [Fintype L] [DecidableEq L]

/-- If a set `S` of labellings is closed under changing the label of `a`, then at most one in
`|L|` of its members gives `a` and `b` the same label. -/
lemma card_eq_label_mul_le {a b : T} (hab : a ≠ b) (S : Finset (T → L))
    (hS : ∀ f ∈ S, ∀ l, Function.update f a l ∈ S) :
    (S.filter fun f => f a = f b).card * Fintype.card L ≤ S.card := by
  rw [← Finset.card_univ (α := L), ← card_product]
  refine card_le_card_of_injOn (fun p => Function.update p.1 a p.2) ?_ ?_
  · intro p hp
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter] at hp
    exact hS _ hp.1.1 _
  · rintro ⟨f, l⟩ hf ⟨g, l'⟩ hg h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter] at hf hg
    simp only at h
    have hl : l = l' := by simpa using congrFun h a
    have hne : ∀ t, t ≠ a → f t = g t := fun t ht => by simpa [ht] using congrFun h t
    have : f = g := by
      funext t
      by_cases ht : t = a
      · rw [ht, hf.1.2, hg.1.2, hne b hab.symm]
      · exact hne t ht
    rw [hl, this]

variable [Fintype T]

lemma card_two_eq_label_mul_le {a b c d : T} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hcd : c ≠ d) :
    (univ.filter fun f : T → L => f a = f b ∧ f c = f d).card * Fintype.card L ^ 2
      ≤ Fintype.card (T → L) := by
  have h1 := card_eq_label_mul_le (L := L) hcd univ (by simp)
  have h2 := card_eq_label_mul_le (L := L) hab (univ.filter fun f : T → L => f c = f d) (by
    intro f hf l
    simpa [hac.symm, had.symm] using hf)
  rw [filter_filter] at h2
  rw [← card_univ (α := T → L)]
  calc _ = (univ.filter fun f : T → L => f c = f d ∧ f a = f b).card * Fintype.card L
          * Fintype.card L := by
        rw [sq, mul_assoc]; congr 2; ext f; simp [and_comm]
    _ ≤ _ := (Nat.mul_le_mul_right _ h2).trans h1

/-- The averaging argument for the labels: `E₁` is a set of pairs that should get different labels,
and `E₂` a set of quadruples `(a, b, c, d)` for which `a, b` and `c, d` should not both agree. -/
lemma exists_label [Nonempty L] (E₁ : Finset (T × T)) (E₂ : Finset (T × T × T × T))
    (h₁ : ∀ e ∈ E₁, e.1 ≠ e.2)
    (h₂ : ∀ e ∈ E₂, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2.1 ∧ e.1 ≠ e.2.2.2 ∧ e.2.2.1 ≠ e.2.2.2) :
    ∃ f : T → L, Fintype.card L ^ 2 * ((E₁.filter fun e => f e.1 = f e.2).card
        + (E₂.filter fun e => f e.1 = f e.2.1 ∧ f e.2.2.1 = f e.2.2.2).card)
      ≤ Fintype.card L * E₁.card + E₂.card := by
  set J := Fintype.card L
  have hs : ∑ f : T → L, J ^ 2 * ((E₁.filter fun e => f e.1 = f e.2).card
        + (E₂.filter fun e => f e.1 = f e.2.1 ∧ f e.2.2.1 = f e.2.2.2).card)
      ≤ ∑ _f : T → L, (J * E₁.card + E₂.card) := by
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul]
    have e1 : ∑ f : T → L, (E₁.filter fun e => f e.1 = f e.2).card
        = ∑ e ∈ E₁, (univ.filter fun f : T → L => f e.1 = f e.2).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (f : T → L) (e : T × T) => f e.1 = f e.2)
    have e2 : ∑ f : T → L, (E₂.filter fun e => f e.1 = f e.2.1 ∧ f e.2.2.1 = f e.2.2.2).card
        = ∑ e ∈ E₂, (univ.filter fun f : T → L => f e.1 = f e.2.1 ∧ f e.2.2.1 = f e.2.2.2).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun (f : T → L) (e : T × T × T × T) => f e.1 = f e.2.1 ∧ f e.2.2.1 = f e.2.2.2)
    rw [e1, e2, mul_add, mul_add]
    refine Nat.add_le_add ?_ ?_
    · have : J * ∑ e ∈ E₁, (univ.filter fun f : T → L => f e.1 = f e.2).card
          ≤ E₁.card * Fintype.card (T → L) := by
        rw [mul_sum, ← smul_eq_mul (a := E₁.card)]
        refine sum_le_card_nsmul _ _ _ fun e he => ?_
        rw [mul_comm]
        exact card_eq_label_mul_le (h₁ e he) univ (by simp)
      calc _ = J * (J * ∑ e ∈ E₁, (univ.filter fun f : T → L => f e.1 = f e.2).card) := by ring
        _ ≤ J * (E₁.card * Fintype.card (T → L)) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    · rw [mul_sum, mul_comm (Fintype.card _), ← smul_eq_mul (a := E₂.card)]
      refine sum_le_card_nsmul _ _ _ fun e he => ?_
      rw [mul_comm]
      obtain ⟨h1, h2, h3, h4⟩ := h₂ e he
      exact card_two_eq_label_mul_le h1 h2 h3 h4
  obtain ⟨f, _, hf⟩ := exists_le_of_sum_le (univ_nonempty) hs
  exact ⟨f, hf⟩

end Labels

section Merge

variable {α T I Q : Type*} [Fintype T] [DecidableEq I] [DecidableEq α]

/-- The union of all pieces with key `i`. -/
def merged (piece : T → Finset α) (key : T → I) (i : I) : Finset α :=
  (univ.filter fun t => key t = i).biUnion piece

variable {piece : T → Finset α} {key : T → I} {c : α → Q} {ct : T → Q}

lemma mem_merged {i : I} {x : α} : x ∈ merged piece key i ↔ ∃ t, key t = i ∧ x ∈ piece t := by
  simp [merged]

/-- If different pieces with the same key lie in different classes, then a pair of points in one
class lies in as many merged blocks as pieces. -/
lemma merged_count (hp : ∀ t, ∀ x ∈ piece t, c x = ct t)
    (hk : ∀ t t', key t = key t' → ct t = ct t' → t = t') {x y : α} (hxy : c x = c y) :
    ((univ.image key).filter fun i => x ∈ merged piece key i ∧ y ∈ merged piece key i).card
      = (univ.filter fun t => x ∈ piece t ∧ y ∈ piece t).card := by
  symm
  refine card_bij (fun t _ => key t) ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    simp only [mem_filter, mem_image, mem_univ, true_and]
    exact ⟨⟨t, rfl⟩, mem_merged.2 ⟨t, rfl, ht.1⟩, mem_merged.2 ⟨t, rfl, ht.2⟩⟩
  · intro t ht t' ht' h
    simp only [mem_filter, mem_univ, true_and] at ht ht'
    exact hk t t' h ((hp t x ht.1).symm.trans (hp t' x ht'.1))
  · intro i hi
    simp only [mem_filter, mem_merged] at hi
    obtain ⟨_, ⟨t, ht, hx⟩, t', ht', hy⟩ := hi
    have : t = t' := hk t t' (ht.trans ht'.symm) (by rw [← hp t x hx, ← hp t' y hy, hxy])
    subst this
    exact ⟨t, by simp [hx, hy], ht⟩

/-- If two different merged blocks never meet in two different classes, then the intersection of two
merged blocks lies in the intersection of two different pieces. -/
lemma merged_inter (hp : ∀ t, ∀ x ∈ piece t, c x = ct t)
    (hk : ∀ t t', key t = key t' → ct t = ct t' → t = t') {i j : I} (hij : i ≠ j)
    (hc : ∀ t₁ t₂ t₁' t₂', key t₁ = i → key t₂ = i → key t₁' = j → key t₂' = j →
      (piece t₁ ∩ piece t₁').Nonempty → (piece t₂ ∩ piece t₂').Nonempty → ct t₁ = ct t₂) :
    merged piece key i ∩ merged piece key j = ∅ ∨
      ∃ t t', t ≠ t' ∧ merged piece key i ∩ merged piece key j ⊆ piece t ∩ piece t' := by
  rcases (merged piece key i ∩ merged piece key j).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  · right
    obtain ⟨⟨t, ht, hxt⟩, t', ht', hxt'⟩ := by
      simpa only [mem_inter, mem_merged] using hx
    refine ⟨t, t', fun h => hij (by rw [← ht, ← ht', h]), fun y hy => ?_⟩
    obtain ⟨⟨u, hu, hyu⟩, u', hu', hyu'⟩ := by
      simpa only [mem_inter, mem_merged] using hy
    have h1 := hc t u t' u' ht hu ht' hu' ⟨x, mem_inter.2 ⟨hxt, hxt'⟩⟩ ⟨y, mem_inter.2 ⟨hyu, hyu'⟩⟩
    have e1 : t = u := hk _ _ (ht.trans hu.symm) h1
    have e2 : t' = u' := hk _ _ (ht'.trans hu'.symm) (by
      rw [← hp t' x hxt', hp t x hxt, h1, ← hp u y hyu, hp u' y hyu'])
    subst e1 e2
    exact mem_inter.2 ⟨hyu, hyu'⟩

end Merge

section Grouping

variable {α Q R T I : Type*} [DecidableEq α] [DecidableEq Q] [Fintype T]

/-- **The blocks of type 3 and Lemma 7.** `X` is the point set, `c` the class map for the
`q`-classes and `ρ` the one for the `r`-classes. The traces `tr t` lie in `r`-classes, two of them
share at most two points, every pair in an `r`-class lies in exactly `lam` of them and every point
in at most `D`. The blocks `Y i`, `i ∈ s`, are those of types 1 and 2. The conclusion gives a family
`Z` of blocks of type 3 with the two assertions of Lemma 7 and a bound for their number, in which
`J` is the number of labels. -/
theorem grouping {X : Finset α} {c : α → Q} {ρ : α → R} (hρ : ∀ x y, ρ x = ρ y → c x = c y)
    {tr : T → Finset α} {lam D g u y J : ℕ} (hJ : 0 < J)
    (trX : ∀ t, tr t ⊆ X) (trρ : ∀ t, ∀ x ∈ tr t, ∀ x' ∈ tr t, ρ x = ρ x')
    (trne : ∀ t, (tr t).Nonempty) (tr2 : ∀ t t', t ≠ t' → (tr t ∩ tr t').card ≤ 2)
    (trlam : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ρ x = ρ x' →
      (univ.filter fun t => x ∈ tr t ∧ x' ∈ tr t).card = lam)
    (trD : ∀ x ∈ X, (univ.filter fun t => x ∈ tr t).card ≤ D)
    {s : Finset I} {Y : I → Finset α} (Yy : ∀ i ∈ s, (Y i ∩ X).card ≤ y)
    (Yρ : ∀ i ∈ s, ∀ x ∈ Y i, ∀ x' ∈ Y i, ρ x = ρ x' → x = x')
    (hg : ∀ q, (X.filter fun x => c x = q).card ≤ g) (hu : (X.image c).card ≤ u) :
    ∃ (s₃ : Finset (Fin J ⊕ T)) (Z : Fin J ⊕ T → Finset α), (∀ i, Z i ⊆ X) ∧
      (∀ i ∈ s₃, ∀ j ∈ s₃, i ≠ j → (Z i ∩ Z j).card ≤ 2 ∧
        ∀ x ∈ Z i ∩ Z j, ∀ x' ∈ Z i ∩ Z j, ρ x = ρ x') ∧
      (∀ i ∈ s₃, ∀ j ∈ s, (Z i ∩ Y j).card ≤ 2) ∧
      (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ρ x = ρ x' →
        (s₃.filter fun i => x ∈ Z i ∧ x' ∈ Z i).card = lam) ∧
      J ^ 2 * s₃.card ≤ J ^ 3 + J * (u * (g * D) ^ 2) + (s.card * (y * D) ^ 3
        + (X.card * D ^ 2) ^ 2) := by
  classical
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  let ct : T → Q := fun t => c (trne t).choose
  have hct : ∀ t, ∀ x ∈ tr t, c x = ct t := fun t x hx =>
    hρ _ _ (trρ t x hx _ (trne t).choose_spec)
  let E₁ : Finset (T × T) := univ.filter fun e => e.1 ≠ e.2 ∧ ct e.1 = ct e.2
  let F₂ : Finset (T × T × T × T) := univ.filter fun e => e.2.1 = e.2.2.1 ∧
    (ct e.1 ≠ ct e.2.1 ∧ ct e.1 ≠ ct e.2.2.2 ∧ ct e.2.1 ≠ ct e.2.2.2) ∧
    ∃ i ∈ s, (tr e.1 ∩ Y i).Nonempty ∧ (tr e.2.1 ∩ Y i).Nonempty ∧ (tr e.2.2.2 ∩ Y i).Nonempty
  let F₄ : Finset (T × T × T × T) := univ.filter fun e => e.1 ≠ e.2.2.1 ∧ ct e.1 ≠ ct e.2.1 ∧
    (tr e.1 ∩ tr e.2.2.1).Nonempty ∧ (tr e.2.1 ∩ tr e.2.2.2).Nonempty
  have meet : ∀ t t', (tr t ∩ tr t').Nonempty → ct t = ct t' := by
    rintro t t' ⟨x, hx⟩
    rw [mem_inter] at hx
    rw [← hct t x hx.1, hct t' x hx.2]
  obtain ⟨f, hf⟩ := exists_label (L := Fin J) E₁ (F₂ ∪ F₄)
    (fun e he => (mem_filter.1 he).2.1) (by
      rintro ⟨a, b, b', d⟩ he
      rcases mem_union.1 he with he | he
      · obtain ⟨_, h1, ⟨h2, h3, h4⟩, _⟩ := mem_filter.1 he
        simp only at h1 h2 h3 h4 ⊢
        subst h1
        exact ⟨fun h => h2 (by rw [h]), fun h => h2 (by rw [h]), fun h => h3 (by rw [h]),
          fun h => h4 (by rw [h])⟩
      · obtain ⟨_, h1, h2, h3, h4⟩ := mem_filter.1 he
        simp only at h1 h2 h3 h4 ⊢
        have m1 := meet _ _ h3
        have m2 := meet _ _ h4
        exact ⟨fun h => h2 (by rw [h]), h1, fun h => h2 (by rw [h, m2]),
          fun h => h2 (by rw [m1, m2, h])⟩)
  rw [Fintype.card_fin] at hf
  set B₁ := E₁.filter fun e => f e.1 = f e.2
  set B₂ := (F₂ ∪ F₄).filter fun e => f e.1 = f e.2.1 ∧ f e.2.2.1 = f e.2.2.2
  let bad : Finset T := B₁.image Prod.fst ∪ B₂.image Prod.fst
  have hbad : bad.card ≤ B₁.card + B₂.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  let key : T → Fin J ⊕ T := fun t => if t ∈ bad then Sum.inr t else Sum.inl (f t)
  have key_inr : ∀ t t', key t = Sum.inr t' → t = t' := by
    intro t t' h
    simp only [key] at h
    split_ifs at h with hb
    exact Sum.inr.inj h
  have key_inl : ∀ t j, key t = Sum.inl j → t ∉ bad ∧ f t = j := by
    intro t t' h
    simp only [key] at h
    split_ifs at h with hb
    exact ⟨hb, Sum.inl.inj h⟩
  have hk : ∀ t t', key t = key t' → ct t = ct t' → t = t' := by
    intro t t' h hc
    rcases hj : key t' with j | t''
    · obtain ⟨h1, h2⟩ := key_inl t j (h.trans hj)
      obtain ⟨h3, h4⟩ := key_inl t' j hj
      by_contra hne
      refine h1 (mem_union_left _ (mem_image.2 ⟨(t, t'), ?_, rfl⟩))
      simp [B₁, E₁, hne, hc, h2, h4]
    · rw [key_inr t t'' (h.trans hj), key_inr t' t'' hj]
  have hconf : ∀ i j, i ≠ j → ∀ t₁ t₂ t₁' t₂', key t₁ = i → key t₂ = i → key t₁' = j →
      key t₂' = j → (tr t₁ ∩ tr t₁').Nonempty → (tr t₂ ∩ tr t₂').Nonempty → ct t₁ = ct t₂ := by
    intro i j hij t₁ t₂ t₁' t₂' h1 h2 h1' h2' hm1 hm2
    rcases i with i | i
    · rcases j with j | j
      · obtain ⟨b1, f1⟩ := key_inl _ _ h1
        obtain ⟨b2, f2⟩ := key_inl _ _ h2
        obtain ⟨b1', f1'⟩ := key_inl _ _ h1'
        obtain ⟨b2', f2'⟩ := key_inl _ _ h2'
        by_contra hne
        refine b1 (mem_union_right _ (mem_image.2 ⟨(t₁, t₂, t₁', t₂'), ?_, rfl⟩))
        refine mem_filter.2 ⟨mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_, hne, hm1, hm2⟩),
          f1.trans f2.symm, f1'.trans f2'.symm⟩
        rintro h
        simp only at h
        subst h
        exact hij (h1.symm.trans h1')
      · have e := (key_inr _ _ h1').trans (key_inr _ _ h2').symm
        rw [meet _ _ hm1, meet _ _ hm2, e]
    · rw [key_inr _ _ h1, key_inr _ _ h2]
  refine ⟨univ.image key, merged tr key, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨t, _, ht⟩ := mem_merged.1 hx
    exact trX t ht
  · intro i _ j _ hij
    rcases merged_inter hct hk hij (hconf i j hij) with h | ⟨t, t', hne, h⟩
    · rw [h]; simp
    · exact ⟨(card_le_card h).trans (tr2 t t' hne), fun x hx x' hx' =>
        trρ t x (mem_inter.1 (h hx)).1 x' (mem_inter.1 (h hx')).1⟩
  · intro i _ j hj
    by_contra! h3
    obtain ⟨x₁, h1, x₂, h2, x₃, h3, h12, h13, h23⟩ := two_lt_card.1 h3
    obtain ⟨m1, y1⟩ := mem_inter.1 h1
    obtain ⟨m2, y2⟩ := mem_inter.1 h2
    obtain ⟨m3, y3⟩ := mem_inter.1 h3
    obtain ⟨t₁, k1, p1⟩ := mem_merged.1 m1
    obtain ⟨t₂, k2, p2⟩ := mem_merged.1 m2
    obtain ⟨t₃, k3, p3⟩ := mem_merged.1 m3
    have hne : ∀ t t' x x', key t = i → key t' = i → x ∈ tr t → x' ∈ tr t' → x ∈ Y j → x' ∈ Y j →
        x ≠ x' → ct t ≠ ct t' := by
      intro t t' x x' k k' p p' y y' hxx h
      have := hk t t' (k.trans k'.symm) h
      subst this
      exact hxx (Yρ j hj x y x' y' (trρ t x p x' p'))
    have n12 := hne _ _ _ _ k1 k2 p1 p2 y1 y2 h12
    have n13 := hne _ _ _ _ k1 k3 p1 p3 y1 y3 h13
    have n23 := hne _ _ _ _ k2 k3 p2 p3 y2 y3 h23
    rcases i with i | i
    · obtain ⟨b1, f1⟩ := key_inl _ _ k1
      obtain ⟨b2, f2⟩ := key_inl _ _ k2
      obtain ⟨b3, f3⟩ := key_inl _ _ k3
      refine b1 (mem_union_right _ (mem_image.2 ⟨(t₁, t₂, t₂, t₃), ?_, rfl⟩))
      exact mem_filter.2 ⟨mem_union_left _ (mem_filter.2 ⟨mem_univ _, rfl, ⟨n12, n13, n23⟩, j, hj,
        ⟨x₁, mem_inter.2 ⟨p1, y1⟩⟩, ⟨x₂, mem_inter.2 ⟨p2, y2⟩⟩, ⟨x₃, mem_inter.2 ⟨p3, y3⟩⟩⟩),
        f1.trans f2.symm, f2.trans f3.symm⟩
    · exact n12 (by rw [key_inr _ _ k1, key_inr _ _ k2])
  · intro x hx x' hx' hne hr
    rw [merged_count hct hk (hρ _ _ hr)]
    exact trlam x hx x' hx' hne hr
  · -- the number of blocks
    have hkey : (univ.image key).card ≤ J + bad.card := by
      have : univ.image key ⊆ (univ : Finset (Fin J)).disjSum bad := by
        intro i hi
        obtain ⟨t, _, rfl⟩ := mem_image.1 hi
        by_cases hb : t ∈ bad
        · simp [key, hb]
        · simp [key, hb]
      refine (card_le_card this).trans ?_
      rw [card_disjSum]; simp
    have hmeet : ∀ (A : Finset α) (m : ℕ), (A ∩ X).card ≤ m →
        (univ.filter fun t => (tr t ∩ A).Nonempty).card ≤ m * D := by
      intro A m hm
      have : (univ.filter fun t => (tr t ∩ A).Nonempty)
          ⊆ (A ∩ X).biUnion fun x => univ.filter fun t => x ∈ tr t := by
        intro t ht
        obtain ⟨x, hx⟩ := (mem_filter.1 ht).2
        rw [mem_inter] at hx
        exact mem_biUnion.2 ⟨x, mem_inter.2 ⟨hx.2, trX t hx.1⟩, by simp [hx.1]⟩
      refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ D fun x hx => ?_).trans
        (Nat.mul_le_mul_right _ hm))
      exact trD x (mem_inter.1 hx).2
    have hE₁ : E₁.card ≤ u * (g * D) ^ 2 := by
      have hsub : E₁ ⊆ (X.image c).biUnion fun q =>
          (univ.filter fun t => ct t = q) ×ˢ (univ.filter fun t => ct t = q) := by
        rintro ⟨a, b⟩ he
        obtain ⟨_, _, h⟩ := mem_filter.1 he
        have hx := (trne a).choose_spec
        exact mem_biUnion.2 ⟨ct a, mem_image_of_mem c (trX a hx), by simpa using h.symm⟩
      refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ ((g * D) ^ 2)
        fun q _ => ?_).trans (Nat.mul_le_mul_right _ hu))
      have h1 : (univ.filter fun t => ct t = q).card ≤ g * D := by
        refine (card_le_card ?_).trans (hmeet (X.filter fun x => c x = q) g
          ((card_le_card inter_subset_left).trans (hg q)))
        intro t ht
        have h2 := (trne t).choose_spec
        exact mem_filter.2 ⟨mem_univ _, _, mem_inter.2 ⟨h2, mem_filter.2 ⟨trX t h2,
          (mem_filter.1 ht).2⟩⟩⟩
      rw [card_product, sq]
      exact Nat.mul_le_mul h1 h1
    have hF₂ : F₂.card ≤ s.card * (y * D) ^ 3 := by
      let M : I → Finset T := fun i => univ.filter fun t => (tr t ∩ Y i).Nonempty
      have hsub : F₂ ⊆ s.biUnion fun i =>
          (M i ×ˢ M i ×ˢ M i).image fun e => (e.1, e.2.1, e.2.1, e.2.2) := by
        rintro ⟨a, b, b', d⟩ he
        obtain ⟨_, h1, _, i, hi, h2, h3, h4⟩ := mem_filter.1 he
        simp only at h1 h2 h3 h4
        subst h1
        refine mem_biUnion.2 ⟨i, hi, mem_image.2 ⟨(a, b, d), ?_, rfl⟩⟩
        simp only [mem_product, M, mem_filter, mem_univ, true_and]
        exact ⟨h2, h3, h4⟩
      refine (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun i hi => ?_)
      refine card_image_le.trans ?_
      have h1 : (M i).card ≤ y * D := hmeet (Y i) y (Yy i hi)
      rw [card_product, card_product]
      calc _ ≤ (y * D) * ((y * D) * (y * D)) := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1)
        _ = _ := by ring
    have hF₄ : F₄.card ≤ (X.card * D ^ 2) ^ 2 := by
      let M : Finset (T × T) := univ.filter fun e => (tr e.1 ∩ tr e.2).Nonempty
      have hM : M.card ≤ X.card * D ^ 2 := by
        have hsub : M ⊆ X.biUnion fun x =>
            (univ.filter fun t => x ∈ tr t) ×ˢ (univ.filter fun t => x ∈ tr t) := by
          rintro ⟨a, b⟩ he
          obtain ⟨x, hx⟩ := (mem_filter.1 he).2
          rw [mem_inter] at hx
          exact mem_biUnion.2 ⟨x, trX a hx.1, by simpa using hx⟩
        refine (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun x hx => ?_)
        rw [card_product, sq]
        exact Nat.mul_le_mul (trD x hx) (trD x hx)
      rw [sq (X.card * D ^ 2)]
      refine (card_le_card_of_injOn (t := M ×ˢ M)
        (fun e => ((e.1, e.2.2.1), (e.2.1, e.2.2.2))) ?_ ?_).trans
          (by rw [card_product]; exact Nat.mul_le_mul hM hM)
      · rintro ⟨a, b, a', b'⟩ he
        obtain ⟨_, _, _, h1, h2⟩ := mem_filter.1 he
        simp only [coe_product, Set.mem_prod, mem_coe, M, mem_filter, mem_univ, true_and]
        exact ⟨h1, h2⟩
      · rintro ⟨a, b, a', b'⟩ _ ⟨a₁, b₁, a₁', b₁'⟩ _ h
        simp only [Prod.mk.injEq] at h ⊢
        tauto
    calc J ^ 2 * (univ.image key).card ≤ J ^ 2 * (J + (B₁.card + B₂.card)) :=
          Nat.mul_le_mul_left _ (hkey.trans (Nat.add_le_add_left hbad _))
      _ = J ^ 3 + J ^ 2 * (B₁.card + B₂.card) := by ring
      _ ≤ J ^ 3 + (J * E₁.card + (F₂ ∪ F₄).card) := Nat.add_le_add_left hf _
      _ ≤ J ^ 3 + (J * (u * (g * D) ^ 2) + (s.card * (y * D) ^ 3 + (X.card * D ^ 2) ^ 2)) := by
          gcongr
          exact (card_union_le _ _).trans (Nat.add_le_add hF₂ hF₄)
      _ = _ := by ring

end Grouping

end CameronBiplaneExtremal
