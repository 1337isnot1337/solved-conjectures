import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniform perfect matchings: the cost of exposing an edge

The two-edge switching bound, sequential exposure of partners, and the coupon function used in
`RECTANGLES.md`.
-/

namespace LatinSquareSymbolCoverage

open Finset

variable {α : Type*} [DecidableEq α]

/-! ## Averages -/

/-- The average of `f` over a finite set. -/
noncomputable def avg {β : Type*} (S : Finset β) (f : β → ℝ) : ℝ := (∑ s ∈ S, f s) / S.card

lemma avg_mono {β : Type*} {S : Finset β} {f g : β → ℝ} (h : ∀ s ∈ S, f s ≤ g s) :
    avg S f ≤ avg S g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

lemma avg_const {β : Type*} {S : Finset β} (hS : S.Nonempty) (c : ℝ) : avg S (fun _ => c) = c := by
  have : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [avg, sum_const, nsmul_eq_mul]
  field_simp

lemma avg_add {β : Type*} (S : Finset β) (f g : β → ℝ) :
    avg S (fun s => f s + g s) = avg S f + avg S g := by
  rw [avg, avg, avg, sum_add_distrib, add_div]

lemma avg_mul_left {β : Type*} (S : Finset β) (c : ℝ) (f : β → ℝ) :
    avg S (fun s => c * f s) = c * avg S f := by
  rw [avg, avg, ← mul_sum, mul_div_assoc]

lemma avg_mul_right {β : Type*} (S : Finset β) (c : ℝ) (f : β → ℝ) :
    avg S (fun s => f s * c) = avg S f * c := by
  rw [avg, avg, ← sum_mul, div_mul_eq_mul_div]

/-! ## Perfect matchings between two finite sets -/

/-- The perfect matchings between `L` and `R` using pairs allowed by `adj`. -/
noncomputable def pm (L R : Finset α) (adj : α → α → Prop) : Finset (Finset (α × α)) := by
  classical
  exact (L ×ˢ R).powerset.filter fun M => (∀ x ∈ L, ∃! y, (x, y) ∈ M) ∧
    (∀ y ∈ R, ∃! x, (x, y) ∈ M) ∧ ∀ p ∈ M, adj p.1 p.2

variable {L R : Finset α} {adj : α → α → Prop} {M : Finset (α × α)}

omit [DecidableEq α] in
lemma mem_pm : M ∈ pm L R adj ↔ M ⊆ L ×ˢ R ∧ (∀ x ∈ L, ∃! y, (x, y) ∈ M) ∧
    (∀ y ∈ R, ∃! x, (x, y) ∈ M) ∧ ∀ p ∈ M, adj p.1 p.2 := by
  classical
  simp [pm]

omit [DecidableEq α] in
lemma pm_fst (h : M ∈ pm L R adj) {x y : α} (hxy : (x, y) ∈ M) : x ∈ L ∧ y ∈ R :=
  mem_product.1 ((mem_pm.1 h).1 hxy)

omit [DecidableEq α] in
lemma pm_right (h : M ∈ pm L R adj) {x y y' : α} (h1 : (x, y) ∈ M) (h2 : (x, y') ∈ M) :
    y = y' :=
  ((mem_pm.1 h).2.1 x (pm_fst h h1).1).unique h1 h2

omit [DecidableEq α] in
lemma pm_left (h : M ∈ pm L R adj) {x x' y : α} (h1 : (x, y) ∈ M) (h2 : (x', y) ∈ M) :
    x = x' :=
  ((mem_pm.1 h).2.2.1 y (pm_fst h h1).2).unique h1 h2

/-- A matching assigns exactly one right vertex to each left vertex. -/
lemma sum_pm_partner {x : α} (hx : x ∈ L) (f : Finset (α × α) → ℝ) :
    ∑ M ∈ pm L R adj, f M = ∑ y ∈ R, ∑ M ∈ (pm L R adj).filter fun M => (x, y) ∈ M, f M := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun M hM => ?_
  obtain ⟨y, hy, huniq⟩ := (mem_pm.1 hM).2.1 x hx
  rw [sum_eq_single y]
  · rw [ite_eq_left hy]
  · intro y' _ hne
    exact ite_eq_right fun h => hne (huniq y' h)
  · exact fun h => absurd (pm_fst hM hy).2 h

/-- Removing a matched pair gives a matching of the smaller graph. -/
lemma sum_pm_erase {x y : α} (hx : x ∈ L) (hy : y ∈ R) (hxy : adj x y)
    (f : Finset (α × α) → ℝ) :
    ∑ M ∈ (pm L R adj).filter (fun M => (x, y) ∈ M), f (M.erase (x, y))
      = ∑ M ∈ pm (L.erase x) (R.erase y) adj, f M := by
  have hsmall : ∀ N ∈ pm (L.erase x) (R.erase y) adj, ∀ y', (x, y') ∉ N := fun N hN y' h =>
    (mem_erase.1 (pm_fst hN h).1).1 rfl
  have hsmall' : ∀ N ∈ pm (L.erase x) (R.erase y) adj, ∀ x', (x', y) ∉ N := fun N hN x' h =>
    (mem_erase.1 (pm_fst hN h).2).1 rfl
  refine sum_bij' (fun M _ => M.erase (x, y)) (fun N _ => insert (x, y) N) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro M hM
    obtain ⟨hM, hmem⟩ := mem_filter.1 hM
    obtain ⟨hsub, h1, h2, h3⟩ := mem_pm.1 hM
    refine mem_pm.2 ⟨fun p hp => ?_, fun x' hx' => ?_, fun y' hy' => ?_,
      fun p hp => h3 p (mem_of_mem_erase hp)⟩
    · obtain ⟨hne, hp⟩ := mem_erase.1 hp
      obtain ⟨hp1, hp2⟩ := mem_product.1 (hsub hp)
      refine mem_product.2 ⟨mem_erase.2 ⟨fun e => hne ?_, hp1⟩,
        mem_erase.2 ⟨fun e => hne ?_, hp2⟩⟩
      · have : p.2 = y := pm_right hM (e ▸ hp : (x, p.2) ∈ M) hmem
        exact Prod.ext e this
      · have : p.1 = x := pm_left hM (e ▸ hp : (p.1, y) ∈ M) hmem
        exact Prod.ext this e
    · obtain ⟨hne, hx'⟩ := mem_erase.1 hx'
      obtain ⟨y', hy', huniq⟩ := h1 x' hx'
      exact ⟨y', mem_erase.2 ⟨fun e => hne (congrArg Prod.fst e), hy'⟩,
        fun z hz => huniq z (mem_of_mem_erase hz)⟩
    · obtain ⟨hne, hy'⟩ := mem_erase.1 hy'
      obtain ⟨x', hx', huniq⟩ := h2 y' hy'
      exact ⟨x', mem_erase.2 ⟨fun e => hne (congrArg Prod.snd e), hx'⟩,
        fun z hz => huniq z (mem_of_mem_erase hz)⟩
  · intro N hN
    refine mem_filter.2 ⟨?_, mem_insert_self _ _⟩
    obtain ⟨hsub, h1, h2, h3⟩ := mem_pm.1 hN
    refine mem_pm.2 ⟨insert_subset_iff.2 ⟨mem_product.2 ⟨hx, hy⟩, fun p hp => ?_⟩,
      fun x' hx' => ?_, fun y' hy' => ?_, fun p hp => ?_⟩
    · obtain ⟨hp1, hp2⟩ := mem_product.1 (hsub hp)
      exact mem_product.2 ⟨mem_of_mem_erase hp1, mem_of_mem_erase hp2⟩
    · by_cases e : x' = x
      · subst e
        refine ⟨y, mem_insert_self _ _, fun z hz => ?_⟩
        rcases mem_insert.1 hz with h | h
        · exact congrArg Prod.snd h
        · exact absurd h (hsmall N hN z)
      · obtain ⟨z, hz, huniq⟩ := h1 x' (mem_erase.2 ⟨e, hx'⟩)
        refine ⟨z, mem_insert_of_mem hz, fun w hw => ?_⟩
        rcases mem_insert.1 hw with h | h
        · exact absurd (congrArg Prod.fst h) e
        · exact huniq w h
    · by_cases e : y' = y
      · subst e
        refine ⟨x, mem_insert_self _ _, fun z hz => ?_⟩
        rcases mem_insert.1 hz with h | h
        · exact congrArg Prod.fst h
        · exact absurd h (hsmall' N hN z)
      · obtain ⟨z, hz, huniq⟩ := h2 y' (mem_erase.2 ⟨e, hy'⟩)
        refine ⟨z, mem_insert_of_mem hz, fun w hw => ?_⟩
        rcases mem_insert.1 hw with h | h
        · exact absurd (congrArg Prod.snd h) e
        · exact huniq w h
    · rcases mem_insert.1 hp with h | h
      · exact h ▸ hxy
      · exact h3 p h
  · intro M hM
    exact insert_erase (mem_filter.1 hM).2
  · intro N hN
    exact erase_insert (hsmall N hN y)

/-! ## The switching bound -/

/-- Every vertex of `L` and of `R` misses at most `c` vertices of the other side, and the two
sides have the same size. -/
structure Dense (L R : Finset α) (adj : α → α → Prop) (c : ℕ) : Prop where
  card : L.card = R.card
  left : ∀ x ∈ L, ∀ S : Finset α, S ⊆ R → (∀ y ∈ S, ¬adj x y) → S.card ≤ c
  right : ∀ y ∈ R, ∀ S : Finset α, S ⊆ L → (∀ x ∈ S, ¬adj x y) → S.card ≤ c

lemma Dense.erase {c : ℕ} (h : Dense L R adj c) {x y : α} (hx : x ∈ L) (hy : y ∈ R) :
    Dense (L.erase x) (R.erase y) adj c where
  card := by rw [card_erase_of_mem hx, card_erase_of_mem hy, h.card]
  left x' hx' S hS := h.left x' (mem_of_mem_erase hx') S (hS.trans (erase_subset _ _))
  right y' hy' S hS := h.right y' (mem_of_mem_erase hy') S (hS.trans (erase_subset _ _))

/-- Hall's theorem: a dense graph has a perfect matching. -/
lemma Dense.pm_nonempty {c : ℕ} (h : Dense L R adj c) (hc : 2 * c ≤ L.card) :
    (pm L R adj).Nonempty := by
  classical
  let t : L → Finset α := fun x => R.filter fun y => adj x.1 y
  have ht : ∀ x : L, L.card - c ≤ (t x).card := by
    intro x
    have h1 := h.left x.1 x.2 (R.filter fun y => ¬adj x.1 y) (filter_subset _ _)
      (fun y hy => (mem_filter.1 hy).2)
    have h2 := card_filter_add_card_filter_not (s := R) (fun y => adj x.1 y)
    have h3 := h.card
    simp only [t]
    omega
  have hall : ∀ S : Finset L, S.card ≤ (S.biUnion t).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
    · simp
    have h1 : L.card - c ≤ (S.biUnion t).card :=
      (ht x0).trans (card_le_card (subset_biUnion_of_mem t hx0))
    by_cases hS : S.card ≤ L.card - c
    · exact hS.trans h1
    have h2 : S.biUnion t = R := by
      refine Subset.antisymm (biUnion_subset.2 fun x _ => filter_subset _ _) fun y hy => ?_
      by_contra hcon
      have h3 := h.right y hy (S.map (Function.Embedding.subtype _))
        (fun x hx => by
          obtain ⟨x', -, rfl⟩ := mem_map.1 hx
          exact x'.2)
        (fun x hx hadj => by
          obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
          exact hcon (mem_biUnion.2 ⟨x', hx', mem_filter.2 ⟨hy, hadj⟩⟩))
      rw [card_map] at h3
      omega
    rw [h2, ← h.card]
    exact (card_le_univ S).trans_eq (Fintype.card_coe L)
  obtain ⟨f, hinj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hfR : ∀ x : L, f x ∈ R ∧ adj x.1 (f x) := fun x => mem_filter.1 (hf x)
  have himg : (univ.image f) = R := by
    refine eq_of_subset_of_card_le (image_subset_iff.2 fun x _ => (hfR x).1) ?_
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, h.card]
  refine ⟨univ.image fun x : L => (x.1, f x), mem_pm.2 ⟨?_, ?_, ?_, ?_⟩⟩
  · exact image_subset_iff.2 fun x _ => mem_product.2 ⟨x.2, (hfR x).1⟩
  · intro x hx
    refine ⟨f ⟨x, hx⟩, mem_image.2 ⟨⟨x, hx⟩, mem_univ _, rfl⟩, fun y hy => ?_⟩
    obtain ⟨x', -, e⟩ := mem_image.1 hy
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [← e2]
    exact congrArg f (Subtype.ext e1)
  · intro y hy
    rw [← himg] at hy
    obtain ⟨x, -, rfl⟩ := mem_image.1 hy
    refine ⟨x.1, mem_image.2 ⟨x, mem_univ _, rfl⟩, fun x' hx' => ?_⟩
    obtain ⟨x'', -, e⟩ := mem_image.1 hx'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [← e1]
    exact congrArg Subtype.val (hinj e2)
  · intro p hp
    obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    exact (hfR x).2

/-- The two-edge switching bound: a given pair lies in at most a `1/(N - 2c)` fraction of the
perfect matchings. -/
lemma card_pm_through {c : ℕ} (h : Dense L R adj c) (x y : α) (hc : 2 * c < L.card) :
    ((pm L R adj).filter fun M => (x, y) ∈ M).card * (L.card - 2 * c) ≤ (pm L R adj).card := by
  classical
  set P := pm L R adj with hP
  set A := P.filter fun M => (x, y) ∈ M with hA
  rcases A.eq_empty_or_nonempty with h0 | ⟨M0, hM0⟩
  · simp [h0]
  obtain ⟨hM0, hxy0⟩ := mem_filter.1 hM0
  obtain ⟨hx, hy⟩ := pm_fst hM0 hxy0
  have hadj : adj x y := (mem_pm.1 hM0).2.2.2 _ hxy0
  -- the pairs that can be switched with `(x, y)`
  let good : Finset (α × α) → Finset (α × α) := fun M =>
    M.filter fun q => q.1 ≠ x ∧ adj x q.2 ∧ adj q.1 y
  have hgood : ∀ M ∈ A, L.card - 2 * c - 1 ≤ (good M).card := by
    intro M hM
    obtain ⟨hM, hxy⟩ := mem_filter.1 hM
    -- bad pairs: `q.1 = x`, or `x q.2` missing, or `q.1 y` missing
    have hcard : M.card = L.card := by
      refine card_bij (fun q _ => q.1) (fun q hq => (pm_fst hM hq).1)
        (fun q hq q' hq' e => Prod.ext e (pm_right hM hq (e ▸ hq' : (q.1, q'.2) ∈ M)))
        (fun a ha => ?_)
      obtain ⟨b, hb, -⟩ := (mem_pm.1 hM).2.1 a ha
      exact ⟨(a, b), hb, rfl⟩
    have h1 : (M.filter fun q => ¬adj x q.2).card ≤ c := by
      have h2 : ((M.filter fun q => ¬adj x q.2).image Prod.snd).card
          = (M.filter fun q => ¬adj x q.2).card := by
        refine card_image_of_injOn fun q hq q' hq' e => ?_
        have hq := (mem_filter.1 hq).1
        have hq' := (mem_filter.1 hq').1
        exact Prod.ext (pm_left hM hq (e ▸ hq' : (q'.1, q.2) ∈ M)) e
      rw [← h2]
      refine h.left x hx _ (fun b hb => ?_) (fun b hb => ?_)
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 hb
        exact (pm_fst hM (mem_filter.1 hq).1).2
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 hb
        exact (mem_filter.1 hq).2
    have h3 : (M.filter fun q => ¬adj q.1 y).card ≤ c := by
      have h2 : ((M.filter fun q => ¬adj q.1 y).image Prod.fst).card
          = (M.filter fun q => ¬adj q.1 y).card := by
        refine card_image_of_injOn fun q hq q' hq' e => ?_
        have hq := (mem_filter.1 hq).1
        have hq' := (mem_filter.1 hq').1
        exact Prod.ext e (pm_right hM hq (e ▸ hq' : (q.1, q'.2) ∈ M))
      rw [← h2]
      refine h.right y hy _ (fun a ha => ?_) (fun a ha => ?_)
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 ha
        exact (pm_fst hM (mem_filter.1 hq).1).1
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 ha
        exact (mem_filter.1 hq).2
    have hsub : M ⊆ good M ∪ ({(x, y)} ∪ ((M.filter fun q => ¬adj x q.2)
        ∪ M.filter fun q => ¬adj q.1 y)) := by
      intro q hq
      by_cases e1 : q.1 = x
      · have : q.2 = y := pm_right hM (e1 ▸ hq : (x, q.2) ∈ M) hxy
        exact mem_union_right _ (mem_union_left _ (mem_singleton.2 (Prod.ext e1 this)))
      by_cases e2 : adj x q.2
      · by_cases e3 : adj q.1 y
        · exact mem_union_left _ (mem_filter.2 ⟨hq, e1, e2, e3⟩)
        · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hq, e3⟩)))
      · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hq, e2⟩)))
    have h4 := (card_le_card hsub).trans (card_union_le _ _)
    have h5 := card_union_le ({(x, y)} : Finset (α × α)) ((M.filter fun q => ¬adj x q.2)
        ∪ M.filter fun q => ¬adj q.1 y)
    have h6 := card_union_le (M.filter fun q => ¬adj x q.2) (M.filter fun q => ¬adj q.1 y)
    rw [card_singleton] at h5
    omega
  -- switching is injective into the matchings avoiding `(x, y)`
  let sw : Finset (α × α) × (α × α) → Finset (α × α) := fun z =>
    insert (x, z.2.2) (insert (z.2.1, y) ((z.1.erase (x, y)).erase z.2))
  have key : ∀ M ∈ A, ∀ q ∈ good M, sw (M, q) ∈ P ∧ (x, y) ∉ sw (M, q) ∧
      (x, q.2) ∈ sw (M, q) ∧ (q.1, y) ∈ sw (M, q) ∧ q.2 ≠ y ∧
      M = insert (x, y) (insert q (((sw (M, q)).erase (x, q.2)).erase (q.1, y))) := by
    intro M hMA q hq
    obtain ⟨hM, hxy⟩ := mem_filter.1 hMA
    clear hMA
    obtain ⟨hqM, hne, a1, a2⟩ := mem_filter.1 hq
    obtain ⟨u, w⟩ := q
    simp only at hne a1 a2
    have hwy : w ≠ y := fun e => hne (pm_left hM (e ▸ hqM : (u, y) ∈ M) hxy)
    have hu : u ∈ L := (pm_fst hM hqM).1
    have hw : w ∈ R := (pm_fst hM hqM).2
    have mem_sw : ∀ a b, (a, b) ∈ sw (M, (u, w)) ↔ (a = x ∧ b = w) ∨ (a = u ∧ b = y) ∨
        ((a, b) ∈ M ∧ a ≠ x ∧ a ≠ u) := by
      intro a b
      simp only [sw, mem_insert, mem_erase, Prod.mk.injEq, ne_eq]
      constructor
      · rintro (h | h | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        refine Or.inr (Or.inr ⟨h3, fun e => h2 ⟨e, ?_⟩, fun e => h1 ⟨e, ?_⟩⟩)
        · exact pm_right hM (e ▸ h3 : (x, b) ∈ M) hxy
        · exact pm_right hM (e ▸ h3 : (u, b) ∈ M) hqM
      · rintro (h | h | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        exact Or.inr (Or.inr ⟨fun e => h3 e.1, fun e => h2 e.1, h1⟩)
    obtain ⟨-, m1, m2, m3⟩ := mem_pm.1 hM
    refine ⟨mem_pm.2 ⟨?_, ?_, ?_, ?_⟩, ?_, (mem_sw _ _).2 (Or.inl ⟨rfl, rfl⟩),
      (mem_sw _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), hwy, ?_⟩
    · rintro ⟨a, b⟩ hab
      rcases (mem_sw a b).1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, -, -⟩
      · exact mem_product.2 ⟨hx, hw⟩
      · exact mem_product.2 ⟨hu, hy⟩
      · exact (mem_pm.1 hM).1 h1
    · intro a ha
      by_cases e1 : a = x
      · subst e1
        refine ⟨w, (mem_sw _ _).2 (Or.inl ⟨rfl, rfl⟩), fun b hb => ?_⟩
        rcases (mem_sw _ _).1 hb with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
        · exact h
        · exact absurd h.symm hne
        · exact absurd rfl h
      by_cases e2 : a = u
      · subst e2
        refine ⟨y, (mem_sw _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun b hb => ?_⟩
        rcases (mem_sw _ _).1 hb with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
        · exact absurd h e1
        · exact h
        · exact absurd rfl h
      obtain ⟨b, hb, huniq⟩ := m1 a ha
      refine ⟨b, (mem_sw _ _).2 (Or.inr (Or.inr ⟨hb, e1, e2⟩)), fun b' hb' => ?_⟩
      rcases (mem_sw _ _).1 hb' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -, -⟩
      · exact absurd h e1
      · exact absurd h e2
      · exact huniq b' h
    · intro b hb
      by_cases e1 : b = w
      · subst e1
        refine ⟨x, (mem_sw _ _).2 (Or.inl ⟨rfl, rfl⟩), fun a ha => ?_⟩
        rcases (mem_sw _ _).1 ha with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -, h'⟩
        · exact h
        · exact absurd h hwy
        · exact absurd (pm_left hM h hqM) h'
      by_cases e2 : b = y
      · subst e2
        refine ⟨u, (mem_sw _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun a ha => ?_⟩
        rcases (mem_sw _ _).1 ha with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, h', -⟩
        · exact absurd h e1
        · exact h
        · exact absurd (pm_left hM h hxy) h'
      obtain ⟨a, ha, huniq⟩ := m2 b hb
      have hax : a ≠ x := fun e => e2 (pm_right hM (e ▸ ha : (x, b) ∈ M) hxy)
      have hau : a ≠ u := fun e => e1 (pm_right hM (e ▸ ha : (u, b) ∈ M) hqM)
      refine ⟨a, (mem_sw _ _).2 (Or.inr (Or.inr ⟨ha, hax, hau⟩)), fun a' ha' => ?_⟩
      rcases (mem_sw _ _).1 ha' with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -, -⟩
      · exact absurd h e1
      · exact absurd h e2
      · exact huniq a' h
    · rintro ⟨a, b⟩ hab
      rcases (mem_sw a b).1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, -, -⟩
      · exact a1
      · exact a2
      · exact m3 _ h1
    · intro h
      rcases (mem_sw _ _).1 h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
      · exact hwy h.symm
      · exact hne h.symm
      · exact h rfl
    · have h1 : (x, w) ∉ insert (u, y) ((M.erase (x, y)).erase (u, w)) := by
        rw [mem_insert]
        rintro (h | h)
        · exact hne (Prod.mk.inj h).1.symm
        · exact hwy (pm_right hM (mem_of_mem_erase (mem_of_mem_erase h)) hxy)
      have h2 : (u, y) ∉ (M.erase (x, y)).erase (u, w) := fun h =>
        hne (pm_left hM (mem_of_mem_erase (mem_of_mem_erase h)) hxy)
      simp only [sw]
      rw [erase_insert h1, erase_insert h2,
        insert_erase (mem_erase.2 ⟨fun e => hne (Prod.mk.inj e).1, hqM⟩), insert_erase hxy]
  -- double counting
  let S := A.sigma good
  have h1 : A.card * (L.card - 2 * c - 1) ≤ S.card := by
    rw [card_sigma, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hgood
  have h2 : S.card ≤ (P.filter fun M => (x, y) ∉ M).card := by
    refine card_le_card_of_injOn (fun z => sw (z.1, z.2)) ?_ ?_
    · rintro ⟨M, q⟩ hz
      obtain ⟨hM, hq⟩ := mem_sigma.1 hz
      exact mem_filter.2 ⟨(key M hM q hq).1, (key M hM q hq).2.1⟩
    · rintro ⟨M, q⟩ hz ⟨M', q'⟩ hz' e
      obtain ⟨hM, hq⟩ := mem_sigma.1 hz
      obtain ⟨hM', hq'⟩ := mem_sigma.1 hz'
      obtain ⟨p1, -, a1, a2, -, inv⟩ := key M hM q hq
      obtain ⟨-, -, a1', a2', -, inv'⟩ := key M' hM' q' hq'
      replace e : sw (M, q) = sw (M', q') := e
      rw [← e] at a1' a2' inv'
      have e1 : q.2 = q'.2 := pm_right p1 a1 a1'
      have e2 : q.1 = q'.1 := pm_left p1 a2 a2'
      obtain rfl : q = q' := Prod.ext e2 e1
      obtain rfl : M = M' := inv.trans inv'.symm
      rfl
  have h3 := card_filter_add_card_filter_not (s := P) (fun M => (x, y) ∈ M)
  have h4 : A.card * (L.card - 2 * c) = A.card * (L.card - 2 * c - 1) + A.card := by
    rw [← Nat.mul_add_one]
    congr 1
    omega
  rw [h4]
  have h5 : (P.filter fun M => (x, y) ∈ M).card = A.card := rfl
  omega

/-! ## The coupon function -/

/-- `phi t D e j` bounds `E exp(-t U)`, where `U` counts the coupons still unseen among `j`
distinguished ones after `e` draws from `D`. -/
noncomputable def phi (t : ℝ) : ℕ → ℕ → ℕ → ℝ
  | _, 0, j => Real.exp (-t * j)
  | D, e + 1, j => (j : ℝ) / D * phi t D e (j - 1) + (1 - (j : ℝ) / D) * phi t D e j

lemma phi_zero (t : ℝ) (D j : ℕ) : phi t D 0 j = Real.exp (-t * j) := rfl

lemma phi_succ (t : ℝ) (D e j : ℕ) :
    phi t D (e + 1) j = (j : ℝ) / D * phi t D e (j - 1) + (1 - (j : ℝ) / D) * phi t D e j := rfl

lemma coeff_nonneg {D j : ℕ} (h : j ≤ D) : 0 ≤ 1 - (j : ℝ) / D :=
  sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _))

lemma phi_nonneg (t : ℝ) (D e : ℕ) : ∀ j ≤ D, 0 ≤ phi t D e j := by
  induction e with
  | zero => exact fun j _ => (Real.exp_pos _).le
  | succ e ih =>
    intro j hj
    rw [phi_succ]
    exact add_nonneg (mul_nonneg (by positivity) (ih _ (by omega)))
      (mul_nonneg (coeff_nonneg hj) (ih _ hj))

lemma phi_antitone {t : ℝ} (ht : 0 ≤ t) (D e : ℕ) :
    ∀ j, j + 1 ≤ D → phi t D e (j + 1) ≤ phi t D e j := by
  induction e with
  | zero =>
    intro j _
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith
  | succ e ih =>
    intro j hj
    rw [phi_succ, phi_succ, Nat.add_sub_cancel]
    have hD : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have h1 : phi t D e (j + 1) ≤ phi t D e j := ih j hj
    have h2 : phi t D e j ≤ phi t D e (j - 1) := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · exact le_rfl
      have := ih (j - 1) (by omega)
      rwa [Nat.sub_add_cancel h] at this
    have h3 := mul_le_mul_of_nonneg_left h1 (coeff_nonneg hj)
    have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ j / D by positivity)
    have e1 : ((j + 1 : ℕ) : ℝ) / D * phi t D e j + (1 - ((j + 1 : ℕ) : ℝ) / D) * phi t D e j
        = (j : ℝ) / D * phi t D e j + (1 - (j : ℝ) / D) * phi t D e j := by ring
    linarith

/-- With fewer coupons it is easier to see the distinguished ones. -/
lemma phi_le_pred {t : ℝ} (ht : 0 ≤ t) (D e : ℕ) :
    ∀ j, j + 1 ≤ D → phi t D e j ≤ phi t (D - 1) e j := by
  induction e with
  | zero => exact fun j _ => le_rfl
  | succ e ih =>
    intro j hj
    rw [phi_succ, phi_succ]
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · simpa using ih 0 hj
    have hD1 : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < D - 1 by omega)
    have hle : ((D - 1 : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.sub_le D 1
    have hc : (j : ℝ) / D ≤ j / ((D - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD1 hle
    have hanti : phi t (D - 1) e j ≤ phi t (D - 1) e (j - 1) := by
      have := phi_antitone ht (D - 1) e (j - 1) (by omega)
      rwa [Nat.sub_add_cancel h0] at this
    have h1 := mul_le_mul_of_nonneg_left (ih (j - 1) (by omega))
      (show (0 : ℝ) ≤ j / D by positivity)
    have h2 := mul_le_mul_of_nonneg_left (ih j hj) (coeff_nonneg (show j ≤ D by omega))
    have h3 := mul_le_mul_of_nonneg_right hc (sub_nonneg.2 hanti)
    linarith

/-- Peeling off one distinguished coupon. -/
lemma phi_peel (t : ℝ) (D : ℕ) (hD : 2 ≤ D) (e : ℕ) : ∀ j, j + 1 ≤ D →
    phi t D e (j + 1)
      = phi t D e j - (1 - Real.exp (-t)) * (1 - 1 / (D : ℝ)) ^ e * phi t (D - 1) e j := by
  induction e with
  | zero =>
    intro j _
    rw [phi_zero, phi_zero, phi_zero, pow_zero, mul_one]
    have : -t * ((j + 1 : ℕ) : ℝ) = -t * j + -t := by push_cast; ring
    rw [this, Real.exp_add]
    ring
  | succ e ih =>
    intro j hj
    have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
    have hD1 : ((D - 1 : ℕ) : ℝ) = D - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hD1' : (D : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ D := by exact_mod_cast hD
      exact (by linarith : (0 : ℝ) < D - 1).ne'
    set c : ℝ := 1 - Real.exp (-t) with hc
    set q : ℝ := 1 - 1 / (D : ℝ) with hq
    have key : (j : ℝ) / D * phi t D e (j - 1)
        = j / D * (phi t D e j + c * q ^ e * phi t (D - 1) e (j - 1)) := by
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · simp
      have := ih (j - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at this
      congr 1
      linarith
    rw [phi_succ, Nat.add_sub_cancel, ih j hj, phi_succ, phi_succ, key, hD1, pow_succ]
    have e1 : q * ((j : ℝ) / (D - 1)) = j / D := by rw [hq]; field_simp
    have e2 : q * (1 - (j : ℝ) / (D - 1)) = 1 - ((j : ℝ) + 1) / D := by
      rw [hq]; field_simp; ring
    have e3 : c * (q ^ e * q) * ((j : ℝ) / (D - 1) * phi t (D - 1) e (j - 1)
          + (1 - (j : ℝ) / (D - 1)) * phi t (D - 1) e j)
        = c * q ^ e * (j / D * phi t (D - 1) e (j - 1)
          + (1 - ((j : ℝ) + 1) / D) * phi t (D - 1) e j) := by
      rw [← e1, ← e2]; ring
    rw [e3]
    push_cast
    ring

/-- The exponential bound for the number of unseen coupons. -/
lemma phi_le_exp {t : ℝ} (ht : 0 ≤ t) (D e m : ℕ) (hD : 2 ≤ D) (hm : m + 1 ≤ D) :
    phi t D e m ≤ Real.exp (-((1 - Real.exp (-t)) * (1 - 1 / (D : ℝ)) ^ e * m)) := by
  set c : ℝ := (1 - Real.exp (-t)) * (1 - 1 / (D : ℝ)) ^ e with hc
  have key : ∀ j, j ≤ m → phi t D e j ≤ Real.exp (-(c * j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have : ∀ e, phi t D e 0 = 1 := by
        intro e
        induction e with
        | zero => simp [phi_zero]
        | succ e ih => simp [phi_succ, ih]
      simp [this]
    | succ j ih =>
      intro hj
      rw [phi_peel t D hD e j (by omega), ← hc]
      have hc0 : 0 ≤ c := by
        refine mul_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))) (pow_nonneg ?_ _)
        have : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
        exact sub_nonneg.2 (div_le_one_of_le₀ this (by positivity))
      have h1 := phi_le_pred ht D e j (by omega)
      have h2 : phi t D e j - c * phi t (D - 1) e j ≤ phi t D e j * (1 - c) := by
        have := mul_le_mul_of_nonneg_left h1 hc0
        linarith
      have h3 : 1 - c ≤ Real.exp (-c) := by
        have := Real.add_one_le_exp (-c); linarith
      have h4 := phi_nonneg t D e j (by omega)
      refine h2.trans ((mul_le_mul_of_nonneg_left h3 h4).trans ?_)
      refine (mul_le_mul_of_nonneg_right (ih (by omega)) (Real.exp_nonneg _)).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      push_cast; ring
  exact key m le_rfl

/-! ## Exposing partners one at a time -/

/-- The probability that `x` is matched to `y` is at most `1/D`. -/
lemma card_pm_le_div {c D : ℕ} (h : Dense L R adj c) (hD : 0 < D) (hL : D + 2 * c ≤ L.card)
    (x y : α) :
    (((pm L R adj).filter fun M => (x, y) ∈ M).card : ℝ) ≤ (pm L R adj).card / D := by
  have h1 := card_pm_through h x y (by omega)
  have h2 : ((pm L R adj).filter fun M => (x, y) ∈ M).card * D ≤ (pm L R adj).card :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) h1
  rw [le_div_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast h2

/-- The partners of the vertices of `S` under `M`. -/
def partners (M : Finset (α × α)) (S : Finset α) : Finset α :=
  (M.filter fun p => p.1 ∈ S).image Prod.snd

lemma mem_partners {M : Finset (α × α)} {S : Finset α} {y : α} :
    y ∈ partners M S ↔ ∃ x ∈ S, (x, y) ∈ M := by
  simp only [partners, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, rfl⟩
    exact ⟨a, h2, h1⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨(x, y), ⟨h, hx⟩, rfl⟩

/-- After matching `x` to `y`, the partners of `insert x S` are `y` and the partners of `S` in the
remaining matching. -/
lemma partners_insert {M : Finset (α × α)} (hM : M ∈ pm L R adj) {x y : α} (hxy : (x, y) ∈ M)
    {S : Finset α} (hx : x ∉ S) :
    partners M (insert x S) = insert y (partners (M.erase (x, y)) S) := by
  ext z
  simp only [mem_partners, mem_insert]
  constructor
  · rintro ⟨a, ha, h⟩
    rcases ha with rfl | ha
    · exact Or.inl (pm_right hM h hxy)
    · exact Or.inr ⟨a, ha, mem_erase.2 ⟨fun e => hx ((Prod.mk.inj e).1 ▸ ha), h⟩⟩
  · rintro (rfl | ⟨a, ha, h⟩)
    · exact ⟨x, Or.inl rfl, hxy⟩
    · exact ⟨a, Or.inr ha, mem_of_mem_erase h⟩

/-- **Exposure.** Revealing the partners of `S` removes targets no faster than coupon drawing. -/
lemma sum_phi_partners {t : ℝ} (ht : 0 ≤ t) {c D : ℕ} (hD : 0 < D) (S : Finset α) :
    ∀ (L R J : Finset α) (adj : α → α → Prop) (e : ℕ), Dense L R adj c → S ⊆ L →
      D + 2 * c + S.card ≤ L.card → J.card ≤ D →
      ∑ M ∈ pm L R adj, phi t D e (J \ partners M S).card
        ≤ (pm L R adj).card * phi t D (e + S.card) J.card := by
  induction S using Finset.induction_on with
  | empty =>
    intro L R J adj e _ _ _ _
    simp [partners]
  | insert x S hx ih =>
    intro L R J adj e h hS hcard hJ
    rw [insert_subset_iff] at hS
    rw [card_insert_of_notMem hx] at hcard ⊢
    set P := pm L R adj with hP
    set r := S.card with hr
    have hstep : ∀ y ∈ R, ∑ M ∈ P.filter (fun M => (x, y) ∈ M),
          phi t D e (J \ partners M (insert x S)).card
        ≤ (P.filter fun M => (x, y) ∈ M).card * phi t D (e + r) (J.erase y).card := by
      intro y hy
      rcases (P.filter fun M => (x, y) ∈ M).eq_empty_or_nonempty with h0 | ⟨M0, hM0⟩
      · simp [h0]
      obtain ⟨hM0, hxy0⟩ := mem_filter.1 hM0
      have hadj : adj x y := (mem_pm.1 hM0).2.2.2 _ hxy0
      have h1 : ∑ M ∈ P.filter (fun M => (x, y) ∈ M),
            phi t D e (J \ partners M (insert x S)).card
          = ∑ M ∈ P.filter (fun M => (x, y) ∈ M),
            phi t D e ((J.erase y) \ partners (M.erase (x, y)) S).card := by
        refine sum_congr rfl fun M hM => ?_
        obtain ⟨hM, hxy⟩ := mem_filter.1 hM
        rw [partners_insert hM hxy hx, sdiff_insert, erase_sdiff_comm]
      rw [h1, hP, sum_pm_erase hS.1 hy hadj
        (fun N => phi t D e ((J.erase y) \ partners N S).card)]
      have hcount : (P.filter fun M => (x, y) ∈ M).card
          = (pm (L.erase x) (R.erase y) adj).card := by
        have h2 := sum_pm_erase (L := L) (R := R) hS.1 hy hadj (fun _ => (1 : ℝ))
        rw [sum_const, sum_const, nsmul_one, nsmul_one] at h2
        exact_mod_cast h2
      rw [← hP, hcount]
      refine ih _ _ _ _ _ (h.erase hS.1 hy) (fun z hz => mem_erase.2 ⟨?_, hS.2 hz⟩) ?_
        ((card_erase_le).trans hJ)
      · rintro rfl
        exact hx hz
      · rw [card_erase_of_mem hS.1]; omega
    rw [sum_pm_partner hS.1]
    refine (sum_le_sum hstep).trans ?_
    set j := J.card with hj
    have hsame : ∀ y ∈ R, ((P.filter fun M => (x, y) ∈ M).card : ℝ)
          * phi t D (e + r) (J.erase y).card
        = ((P.filter fun M => (x, y) ∈ M).card : ℝ) * phi t D (e + r) j
          + (if y ∈ J then ((P.filter fun M => (x, y) ∈ M).card : ℝ) else 0)
            * (phi t D (e + r) (j - 1) - phi t D (e + r) j) := by
      intro y _
      by_cases hyJ : y ∈ J
      · rw [ite_eq_left hyJ, card_erase_of_mem hyJ, ← hj]; ring
      · rw [ite_eq_right hyJ, erase_eq_of_notMem hyJ, ← hj]; ring
    rw [sum_congr rfl hsame, sum_add_distrib, ← sum_mul, ← sum_mul]
    have htot : ∑ y ∈ R, ((P.filter fun M => (x, y) ∈ M).card : ℝ) = P.card := by
      have h2 := sum_pm_partner (R := R) (adj := adj) hS.1 (fun _ => (1 : ℝ))
      simp only [sum_const, nsmul_eq_mul, mul_one] at h2
      exact h2.symm
    have hJsum : ∑ y ∈ R, (if y ∈ J then ((P.filter fun M => (x, y) ∈ M).card : ℝ) else 0)
        ≤ (P.card : ℝ) * ((j : ℝ) / D) := by
      rw [← sum_filter]
      refine (sum_le_card_nsmul _ _ ((P.card : ℝ) / D) fun y _ =>
        card_pm_le_div h hD (by omega) x y).trans ?_
      rw [nsmul_eq_mul]
      have h3 : (R.filter fun y => y ∈ J).card ≤ j :=
        card_le_card fun y hy => (mem_filter.1 hy).2
      refine (mul_le_mul_of_nonneg_right (show ((R.filter fun y => y ∈ J).card : ℝ) ≤ j by
        exact_mod_cast h3) (by positivity)).trans_eq ?_
      ring
    have hmono : 0 ≤ phi t D (e + r) (j - 1) - phi t D (e + r) j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · simp [h0]
      have := phi_antitone ht D (e + r) (j - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at this
      linarith
    rw [htot, show e + (r + 1) = e + r + 1 by ring, phi_succ]
    have := mul_le_mul_of_nonneg_right hJsum hmono
    linarith

/-- **Missing a set.** All of `S` avoids `W` with probability at least `(1 - w/D)^{|S|}`. -/
lemma le_card_pm_avoid {c D w : ℕ} (hw : w ≤ D) (hD : 0 < D) (S : Finset α) :
    ∀ (L R W : Finset α) (adj : α → α → Prop), Dense L R adj c → S ⊆ L →
      D + 2 * c + S.card ≤ L.card → W.card ≤ w →
      ((pm L R adj).card : ℝ) * (1 - (w : ℝ) / D) ^ S.card
        ≤ ((pm L R adj).filter fun M => Disjoint (partners M S) W).card := by
  induction S using Finset.induction_on with
  | empty =>
    intro L R W adj _ _ _ _
    simp [partners]
  | insert x S hx ih =>
    intro L R W adj h hS hcard hW
    rw [insert_subset_iff] at hS
    rw [card_insert_of_notMem hx] at hcard ⊢
    set P := pm L R adj with hP
    set r := S.card with hr
    set q : ℝ := 1 - (w : ℝ) / D with hq
    have hq0 : 0 ≤ q := coeff_nonneg hw
    have hstep : ∀ y ∈ R, (if y ∉ W then ((P.filter fun M => (x, y) ∈ M).card : ℝ) else 0) * q ^ r
        ≤ (((P.filter fun M => Disjoint (partners M (insert x S)) W).filter
          fun M => (x, y) ∈ M).card : ℝ) := by
      intro y hy
      by_cases hyW : y ∈ W
      · simp [hyW]
      rw [ite_eq_left hyW]
      rcases (P.filter fun M => (x, y) ∈ M).eq_empty_or_nonempty with h0 | ⟨M0, hM0⟩
      · simp [h0]
      obtain ⟨hM0, hxy0⟩ := mem_filter.1 hM0
      have hadj : adj x y := (mem_pm.1 hM0).2.2.2 _ hxy0
      have hcount : (P.filter fun M => (x, y) ∈ M).card
          = (pm (L.erase x) (R.erase y) adj).card := by
        have h2 := sum_pm_erase (L := L) (R := R) hS.1 hy hadj (fun _ => (1 : ℝ))
        rw [sum_const, sum_const, nsmul_one, nsmul_one] at h2
        exact_mod_cast h2
      have hcount2 : (((P.filter fun M => Disjoint (partners M (insert x S)) W).filter
            fun M => (x, y) ∈ M).card : ℝ)
          = ((pm (L.erase x) (R.erase y) adj).filter
            fun N => Disjoint (partners N S) W).card := by
        have h2 := sum_pm_erase (L := L) (R := R) hS.1 hy hadj
          (fun N => if Disjoint (partners N S) W then (1 : ℝ) else 0)
        rw [sum_boole, sum_boole, ← hP] at h2
        rw [← h2, filter_comm]
        congr 1
        refine congrArg card (filter_congr fun M hM => ?_)
        obtain ⟨hM, hxy⟩ := mem_filter.1 hM
        rw [partners_insert hM hxy hx]
        simp only [disjoint_insert_left, hyW, not_false_eq_true, true_and]
      rw [hcount, hcount2]
      refine ih _ _ _ _ (h.erase hS.1 hy) (fun z hz => mem_erase.2 ⟨?_, hS.2 hz⟩) ?_ hW
      · rintro rfl
        exact hx hz
      · rw [card_erase_of_mem hS.1]; omega
    have h1 := sum_le_sum hstep
    rw [← sum_mul] at h1
    have h2 : ∑ y ∈ R, (((P.filter fun M => Disjoint (partners M (insert x S)) W).filter
          fun M => (x, y) ∈ M).card : ℝ)
        = (P.filter fun M => Disjoint (partners M (insert x S)) W).card := by
      have h3 := sum_pm_partner (R := R) (adj := adj) hS.1
        (fun M => if Disjoint (partners M (insert x S)) W then (1 : ℝ) else 0)
      rw [sum_boole] at h3
      rw [h3]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_boole, filter_comm]
    rw [h2] at h1
    refine le_trans ?_ h1
    rw [pow_succ', ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
    have htot : ∑ y ∈ R, ((P.filter fun M => (x, y) ∈ M).card : ℝ) = P.card := by
      have h3 := sum_pm_partner (R := R) (adj := adj) hS.1 (fun _ => (1 : ℝ))
      simp only [sum_const, nsmul_eq_mul, mul_one] at h3
      exact h3.symm
    have hbad : ∑ y ∈ R, (if y ∈ W then ((P.filter fun M => (x, y) ∈ M).card : ℝ) else 0)
        ≤ (P.card : ℝ) * ((w : ℝ) / D) := by
      rw [← sum_filter]
      refine (sum_le_card_nsmul _ _ ((P.card : ℝ) / D) fun y _ =>
        card_pm_le_div h hD (by omega) x y).trans ?_
      rw [nsmul_eq_mul]
      have h3 : (R.filter fun y => y ∈ W).card ≤ w :=
        (card_le_card fun y hy => (mem_filter.1 hy).2).trans hW
      refine (mul_le_mul_of_nonneg_right (show ((R.filter fun y => y ∈ W).card : ℝ) ≤ w by
        exact_mod_cast h3) (by positivity)).trans_eq ?_
      ring
    have hsplit : ∑ y ∈ R, (if y ∉ W then ((P.filter fun M => (x, y) ∈ M).card : ℝ) else 0)
        + ∑ y ∈ R, (if y ∈ W then ((P.filter fun M => (x, y) ∈ M).card : ℝ) else 0)
        = P.card := by
      rw [← sum_add_distrib, ← htot]
      refine sum_congr rfl fun y _ => ?_
      by_cases hyW : y ∈ W <;> simp [hyW]
    rw [hq]
    linarith

/-! ## Swapping the sides -/

lemma sum_pm_swap (L R : Finset α) (adj : α → α → Prop) (f : Finset (α × α) → ℝ) :
    ∑ M ∈ pm L R adj, f (M.image Prod.swap) = ∑ M ∈ pm R L (fun y x => adj x y), f M := by
  have mem : ∀ (M : Finset (α × α)) (a b : α), (a, b) ∈ M.image Prod.swap ↔ (b, a) ∈ M := by
    intro M a b
    simp [mem_image]
  have inv : ∀ M : Finset (α × α), (M.image Prod.swap).image Prod.swap = M := by
    intro M
    rw [image_image, Prod.swap_swap_eq, image_id]
  have maps : ∀ (L R : Finset α) (adj : α → α → Prop) (M : Finset (α × α)), M ∈ pm L R adj →
      M.image Prod.swap ∈ pm R L (fun y x => adj x y) := by
    intro L R adj M hM
    obtain ⟨h0, h1, h2, h3⟩ := mem_pm.1 hM
    refine mem_pm.2 ⟨fun p hp => ?_, fun x hx => ?_, fun y hy => ?_, fun p hp => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      obtain ⟨a, b⟩ := mem_product.1 (h0 hq)
      exact mem_product.2 ⟨b, a⟩
    · simpa only [mem] using h2 x hx
    · simpa only [mem] using h1 y hy
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      exact h3 q hq
  exact sum_bij' (fun M _ => M.image Prod.swap) (fun M _ => M.image Prod.swap)
    (fun M hM => maps _ _ _ M hM) (fun M hM => maps _ _ _ M hM) (fun M _ => inv M)
    (fun M _ => inv M) (fun _ _ => rfl)

omit [DecidableEq α] in
lemma Dense.swap {c : ℕ} (h : Dense L R adj c) : Dense R L (fun y x => adj x y) c where
  card := h.card.symm
  left := h.right
  right := h.left

end LatinSquareSymbolCoverage
