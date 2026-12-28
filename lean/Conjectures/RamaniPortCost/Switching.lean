import Conjectures.RamaniPortCost.Sparse

/-!
# Correcting the degrees of a bipartite relation

A relation between two finite types whose degrees are close to prescribed targets can be changed
at few places per vertex so that all degrees are exact.  The changes are chosen greedily, with a
bound on the number of times each middle vertex is used.
-/

namespace RamaniPortCost

open Finset

/-- A greedy choice from the sets `A k`, avoiding conflicts and using each value at most `cap`
times. -/
theorem exists_spread {K Z : Type*} [Fintype K] [Fintype Z] [Nonempty Z] [DecidableEq K]
    [DecidableEq Z] (A : K → Finset Z) (conf : K → K → Prop) [DecidableRel conf]
    (symm : ∀ k j, conf k j → conf j k) {c cap : ℕ}
    (hc : ∀ k, (univ.filter fun j => conf k j).card ≤ c)
    (hA : ∀ k, Fintype.card K < cap * ((A k).card - c)) :
    ∃ f : K → Z, (∀ k, f k ∈ A k) ∧ (∀ k j, k ≠ j → conf k j → f k ≠ f j) ∧
      ∀ z, (univ.filter fun k => f k = z).card ≤ cap := by
  suffices h : ∀ S : Finset K, ∃ f : K → Z, (∀ k ∈ S, f k ∈ A k) ∧
      (∀ k ∈ S, ∀ j ∈ S, k ≠ j → conf k j → f k ≠ f j) ∧
      ∀ z, (S.filter fun k => f k = z).card ≤ cap by
    obtain ⟨f, h1, h2, h3⟩ := h univ
    exact ⟨f, fun k => h1 k (mem_univ k), fun k j => h2 k (mem_univ k) j (mem_univ j), h3⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary Z, by simp, by simp, by simp⟩
  | insert k S hk ih =>
    obtain ⟨f, h1, h2, h3⟩ := ih
    set sat := univ.filter fun z => cap ≤ (S.filter fun j => f j = z).card with hsat
    have hsatc : sat.card * cap ≤ Fintype.card K := by
      have e1 : sat.card * cap ≤ ∑ z ∈ sat, (S.filter fun j => f j = z).card := by
        rw [← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun z hz => (mem_filter.1 hz).2
      have e2 : ∑ z ∈ sat, (S.filter fun j => f j = z).card ≤ S.card := by
        rw [card_eq_sum_card_fiberwise (f := f) (s := S) (t := univ) (by simp)]
        exact sum_le_sum_of_subset (subset_univ _)
      exact e1.trans (e2.trans (card_le_univ _))
    have hlt : sat.card < (A k).card - c := by
      by_contra h
      have := Nat.mul_le_mul_left cap (not_lt.1 h)
      have := hA k
      rw [mul_comm] at hsatc
      omega
    obtain ⟨z, hz, hz'⟩ : ∃ z ∈ A k, z ∉ ((univ.filter fun j => conf k j).image f) ∪ sat := by
      by_contra h
      push Not at h
      have e1 := card_le_card (show A k ⊆ _ from h)
      have e2 := card_union_le ((univ.filter fun j => conf k j).image f) sat
      have e3 : ((univ.filter fun j => conf k j).image f).card ≤ c := card_image_le.trans (hc k)
      omega
    simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, not_or, not_exists, not_and,
      hsat, not_le] at hz'
    have hne : ∀ j ∈ S, Function.update f k z j = f j := fun j hj =>
      Function.update_of_ne (fun h : j = k => hk (h ▸ hj)) _ _
    refine ⟨Function.update f k z, fun j hj => ?_, fun j hj i hi hji hconf => ?_, fun y => ?_⟩
    · rcases mem_insert.1 hj with rfl | hj
      · rwa [Function.update_self]
      · rw [hne j hj]; exact h1 j hj
    · rcases mem_insert.1 hj with hj' | hj' <;> rcases mem_insert.1 hi with hi' | hi'
      · exact absurd (hj'.trans hi'.symm) hji
      · subst hj'
        rw [Function.update_self, hne i hi']
        exact fun h => hz'.1 i hconf h.symm
      · subst hi'
        rw [Function.update_self, hne j hj']
        exact hz'.1 j (symm _ _ hconf)
      · rw [hne j hj', hne i hi']
        exact h2 j hj' i hi' hji hconf
    · rw [filter_insert, Function.update_self]
      have : (S.filter fun j => Function.update f k z j = y) = S.filter fun j => f j = y :=
        filter_congr fun j hj => by rw [hne j hj]
      rw [this]
      split_ifs with h
      · subst h
        exact (card_insert_le _ _).trans hz'.2
      · exact h3 y

theorem card_sigma_fiber {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℕ) (i : ι) :
    (univ.filter fun k : Σ i, Fin (g i) => k.1 = i).card = g i := by
  have : (univ.filter fun k : Σ i, Fin (g i) => k.1 = i) =
      (univ : Finset (Fin (g i))).map ⟨Sigma.mk i, sigma_mk_injective⟩ := by
    ext ⟨j, x⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl; exact ⟨x, rfl⟩
    · rintro ⟨y, hy⟩; exact (congrArg Sigma.fst hy).symm
  rw [this, card_map, card_univ, Fintype.card_fin]

section Relation

variable {X Y : Type*} [Fintype X] [Fintype Y]

open Classical in
/-- Degree on the left side. -/
noncomputable def degL (E : X → Y → Prop) (x : X) : ℕ := (univ.filter fun y => E x y).card

open Classical in
/-- Degree on the right side. -/
noncomputable def degR (E : X → Y → Prop) (y : Y) : ℕ := (univ.filter fun x => E x y).card

open Classical in
/-- Number of changed incidences at a vertex of the left side. -/
noncomputable def chL (E E' : X → Y → Prop) (x : X) : ℕ :=
  (univ.filter fun y => ¬(E x y ↔ E' x y)).card

open Classical in
/-- Number of changed incidences at a vertex of the right side. -/
noncomputable def chR (E E' : X → Y → Prop) (y : Y) : ℕ :=
  (univ.filter fun x => ¬(E x y ↔ E' x y)).card

omit [Fintype X] in
theorem degL_eq (E : X → Y → Prop) (x : X) [DecidablePred (E x)] :
    degL E x = (univ.filter fun y => E x y).card := by
  unfold degL; congr!

omit [Fintype Y] in
theorem degR_eq (E : X → Y → Prop) (y : Y) [DecidablePred fun x => E x y] :
    degR E y = (univ.filter fun x => E x y).card := by
  unfold degR; congr!

theorem sum_degL_eq (E : X → Y → Prop) : ∑ x, degL E x = ∑ y, degR E y := by
  classical
  simp only [degL, degR, card_filter]
  exact sum_comm

/-- First phase: correct the degrees on the left. -/
theorem fix_left [Nonempty Y] (E : X → Y → Prop) (δ : X → ℕ) {r A cap : ℕ}
    (h1 : ∀ x, degL E x ≤ δ x + r) (h2 : ∀ x, δ x ≤ degL E x + r) (hA : ∀ x, A ≤ degL E x)
    (hA' : ∀ x, A ≤ degL (fun x y => ¬E x y) x) (hcap : Fintype.card X * r < cap * (A - r)) :
    ∃ E' : X → Y → Prop, (∀ x, degL E' x = δ x) ∧ (∀ x, chL E E' x ≤ r) ∧
      ∀ y, chR E E' y ≤ cap := by
  classical
  let s : X → ℕ := fun x => (degL E x - δ x) + (δ x - degL E x)
  have hs : ∀ x, s x ≤ r := fun x => by have := h1 x; have := h2 x; simp only [s]; omega
  let av : (Σ x, Fin (s x)) → Finset Y := fun k =>
    if δ k.1 < degL E k.1 then univ.filter fun y => E k.1 y else univ.filter fun y => ¬E k.1 y
  have hav : ∀ k, A ≤ (av k).card := by
    intro k
    simp only [av]
    split_ifs
    · exact hA k.1
    · exact (hA' k.1).trans_eq (degL_eq _ _)
  have hK : Fintype.card (Σ x, Fin (s x)) ≤ Fintype.card X * r := by
    rw [Fintype.card_sigma]
    refine (sum_le_sum fun x _ => (Fintype.card_fin _).trans_le (hs x)).trans ?_
    simp
  obtain ⟨f, f1, f2, f3⟩ := exists_spread av (fun k j => j.1 = k.1) (fun _ _ h => h.symm) (c := r)
    (cap := cap) (fun k => (card_sigma_fiber s k.1).trans_le (hs _))
    (fun k => hK.trans_lt (hcap.trans_le
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hav k) _))))
  let C : X → Finset Y := fun x => (univ : Finset (Fin (s x))).image fun i => f ⟨x, i⟩
  have hC : ∀ x, (C x).card = s x := by
    intro x
    rw [card_image_of_injective _ fun i j h => ?_, card_univ, Fintype.card_fin]
    by_contra hne
    exact f2 ⟨x, i⟩ ⟨x, j⟩ (fun e => hne (sigma_mk_injective (β := fun x => Fin (s x)) e)) rfl h
  have hCA : ∀ x y, y ∈ C x → if δ x < degL E x then E x y else ¬E x y := by
    intro x y hy
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    have := f1 ⟨x, i⟩
    simp only [av] at this
    split_ifs at this ⊢ with h
    · exact (mem_filter.1 this).2
    · exact (mem_filter.1 this).2
  obtain ⟨E', hE'⟩ : ∃ E' : X → Y → Prop, ∀ x y, E' x y ↔
      if δ x < degL E x then E x y ∧ y ∉ C x else E x y ∨ y ∈ C x := ⟨_, fun _ _ => Iff.rfl⟩
  have hch : ∀ x y, ¬(E x y ↔ E' x y) → y ∈ C x := by
    intro x y h
    by_contra hy
    apply h
    rw [hE']
    split_ifs <;> simp [hy]
  refine ⟨E', fun x => ?_, fun x => ?_, fun y => ?_⟩
  · have hx := hC x
    have hxA := hCA x
    by_cases h : δ x < degL E x
    · have : (univ.filter fun y => E' x y) = (univ.filter fun y => E x y) \ C x := by
        ext y; simp [hE', h]
      simp only [ite_eq_left h] at hxA
      rw [degL, this, card_sdiff_of_subset (fun y hy => mem_filter.2 ⟨mem_univ _, hxA y hy⟩), hx]
      change degL E x - s x = _
      simp only [s]; omega
    · have : (univ.filter fun y => E' x y) = (univ.filter fun y => E x y) ∪ C x := by
        ext y; simp [hE', h]
      simp only [ite_eq_right h] at hxA
      rw [degL, this, card_union_of_disjoint, hx]
      · change degL E x + s x = _
        simp only [s]; omega
      · rw [Finset.disjoint_left]
        exact fun y hy hy' => hxA y hy' (mem_filter.1 hy).2
  · refine le_trans (card_le_card fun y hy => ?_) ((hC x).trans_le (hs x))
    exact hch x y (mem_filter.1 hy).2
  · have hsub : (univ.filter fun x => ¬(E x y ↔ E' x y)) ⊆
        (univ.filter fun k => f k = y).image Sigma.fst := by
      intro x hx
      obtain ⟨i, -, hi⟩ := mem_image.1 (hch x y (mem_filter.1 hx).2)
      exact mem_image.2 ⟨⟨x, i⟩, mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans (f3 y))

/-- Second phase: correct the degrees on the right by switches preserving those on the left. -/
theorem fix_right [Nonempty X] (E : X → Y → Prop) (δ : Y → ℕ) {r A cap : ℕ}
    (hsum : ∑ y, degR E y = ∑ y, δ y)
    (h1 : ∀ y, degR E y ≤ δ y + r) (h2 : ∀ y, δ y ≤ degR E y + r)
    (hA : ∀ u v, u ≠ v → A ≤ degR (fun x (_ : Unit) => E x u ∧ ¬E x v) ())
    (hcap : Fintype.card Y * r < cap * (A - 2 * r)) :
    ∃ E' : X → Y → Prop, (∀ x, degL E' x = degL E x) ∧ (∀ y, degR E' y = δ y) ∧
      (∀ x, chL E E' x ≤ 2 * cap) ∧ ∀ y, chR E E' y ≤ r := by
  classical
  let s : Y → ℕ := fun y => degR E y - δ y
  let d : Y → ℕ := fun y => δ y - degR E y
  have hs : ∀ y, s y ≤ r := fun y => by have := h1 y; simp only [s]; omega
  have hd : ∀ y, d y ≤ r := fun y => by have := h2 y; simp only [d]; omega
  have hsd : ∑ y, s y = ∑ y, d y := by
    have : ∑ y, (degR E y + d y) = ∑ y, (δ y + s y) :=
      sum_congr rfl fun y _ => by simp only [s, d]; omega
    rw [sum_add_distrib, sum_add_distrib, hsum] at this
    omega
  let e : (Σ y, Fin (s y)) ≃ (Σ y, Fin (d y)) := Fintype.equivOfCardEq (by simpa using hsd)
  let u : (Σ y, Fin (s y)) → Y := fun k => k.1
  let v : (Σ y, Fin (s y)) → Y := fun k => (e k).1
  have hu : ∀ y, (univ.filter fun k => u k = y).card = s y := card_sigma_fiber s
  have hv : ∀ y, (univ.filter fun k => v k = y).card = d y := by
    intro y
    rw [← card_sigma_fiber d y, ← card_map e.toEmbedding]
    congr 1
    ext k
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · exact fun hk => ⟨e.symm k, by simpa [v] using hk, by simp⟩
  have hsu : ∀ k, 0 < s (u k) := fun k => (Nat.zero_le _).trans_lt k.2.2
  have hdv : ∀ k, 0 < d (v k) := fun k => (Nat.zero_le _).trans_lt (e k).2.2
  have huv : ∀ k j, u k ≠ v j := by
    intro k j h
    have h1 := hsu k
    have h2 := hdv j
    rw [h] at h1
    simp only [s, d] at h1 h2
    omega
  let av : (Σ y, Fin (s y)) → Finset X := fun k => univ.filter fun x => E x (u k) ∧ ¬E x (v k)
  have hav : ∀ k, A ≤ (av k).card := fun k => 
    (hA _ _ (huv k k)).trans_eq (degR_eq _ _)
  have hK : Fintype.card (Σ y, Fin (s y)) ≤ Fintype.card Y * r := by
    rw [Fintype.card_sigma]
    refine (sum_le_sum fun x _ => (Fintype.card_fin _).trans_le (hs x)).trans ?_
    simp
  obtain ⟨f, f1, f2, f3⟩ := exists_spread av (fun k j => u j = u k ∨ v j = v k)
    (fun _ _ h => h.imp Eq.symm Eq.symm) (c := 2 * r) (cap := cap) (fun k => by
      rw [filter_or]
      refine (card_union_le _ _).trans ?_
      have := hu (u k); have := hv (v k); have := hs (u k); have := hd (v k)
      omega)
    (fun k => hK.trans_lt (hcap.trans_le
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hav k) _))))
  have f1u : ∀ k, E (f k) (u k) := fun k => (mem_filter.1 (f1 k)).2.1
  have f1v : ∀ k, ¬E (f k) (v k) := fun k => (mem_filter.1 (f1 k)).2.2
  obtain ⟨E', hE'⟩ : ∃ E' : X → Y → Prop, ∀ x y, E' x y ↔
      (E x y ∧ ¬∃ k, f k = x ∧ u k = y) ∨ ∃ k, f k = x ∧ v k = y := ⟨_, fun _ _ => Iff.rfl⟩
  have injx : ∀ x, Set.InjOn u (univ.filter fun k => f k = x : Finset _) := by
    intro x k hk j hj h
    by_contra hne
    exact f2 k j hne (.inl h.symm) ((mem_filter.1 hk).2.trans (mem_filter.1 hj).2.symm)
  have injx' : ∀ x, Set.InjOn v (univ.filter fun k => f k = x : Finset _) := by
    intro x k hk j hj h
    by_contra hne
    exact f2 k j hne (.inr h.symm) ((mem_filter.1 hk).2.trans (mem_filter.1 hj).2.symm)
  have injy : ∀ y, Set.InjOn f (univ.filter fun k => u k = y : Finset _) := by
    intro y k hk j hj h
    by_contra hne
    exact f2 k j hne (.inl ((mem_filter.1 hj).2.trans (mem_filter.1 hk).2.symm)) h
  have injy' : ∀ y, Set.InjOn f (univ.filter fun k => v k = y : Finset _) := by
    intro y k hk j hj h
    by_contra hne
    exact f2 k j hne (.inr ((mem_filter.1 hj).2.trans (mem_filter.1 hk).2.symm)) h
  refine ⟨E', fun x => ?_, fun y => ?_, fun x => ?_, fun y => ?_⟩
  · have : (univ.filter fun y => E' x y) = ((univ.filter fun y => E x y) \
        (univ.filter fun k => f k = x).image u) ∪ (univ.filter fun k => f k = x).image v := by
      ext y; simp [hE']
    rw [degL, this, card_union_of_disjoint, card_sdiff_of_subset, card_image_of_injOn (injx x),
      card_image_of_injOn (injx' x)]
    · have h : (univ.filter fun k => f k = x).card ≤ (univ.filter fun y => E x y).card := by
        rw [← card_image_of_injOn (injx x)]
        refine card_le_card fun y hy => ?_
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hk).2 ▸ f1u k⟩
      exact Nat.sub_add_cancel h
    · intro y hy
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hk).2 ▸ f1u k⟩
    · rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hy'
      exact f1v k ((mem_filter.1 hk).2 ▸ (mem_filter.1 (mem_sdiff.1 hy).1).2)
  · have : (univ.filter fun x => E' x y) = ((univ.filter fun x => E x y) \
        (univ.filter fun k => u k = y).image f) ∪ (univ.filter fun k => v k = y).image f := by
      ext x; simp only [hE', mem_filter, mem_univ, true_and, mem_union, mem_sdiff, mem_image]
      simp only [and_comm]
    rw [degR, this, card_union_of_disjoint, card_sdiff_of_subset, card_image_of_injOn (injy y),
      card_image_of_injOn (injy' y), hu, hv]
    · change degR E y - s y + d y = δ y
      simp only [s, d]; omega
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hk).2 ▸ f1u k⟩
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hx'
      exact f1v k ((mem_filter.1 hk).2 ▸ (mem_filter.1 (mem_sdiff.1 hx).1).2)
  · have : (univ.filter fun y => ¬(E x y ↔ E' x y)) ⊆
        (univ.filter fun k => f k = x).image u ∪ (univ.filter fun k => f k = x).image v := by
      intro y hy
      by_contra hno
      simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, not_or] at hno
      refine (mem_filter.1 hy).2 ?_
      simp only [hE', hno.1, hno.2, not_false_iff, and_true, or_false]
    refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
    have := f3 x
    have := card_image_le (s := univ.filter fun k => f k = x) (f := u)
    have := card_image_le (s := univ.filter fun k => f k = x) (f := v)
    omega
  · have : (univ.filter fun x => ¬(E x y ↔ E' x y)) ⊆
        (univ.filter fun k => u k = y).image f ∪ (univ.filter fun k => v k = y).image f := by
      intro x hx
      by_contra hno
      simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, not_or] at hno
      refine (mem_filter.1 hx).2 ?_
      have h1 : ¬∃ k, f k = x ∧ u k = y := fun ⟨k, h, h'⟩ => hno.1 ⟨k, h', h⟩
      have h2 : ¬∃ k, f k = x ∧ v k = y := fun ⟨k, h, h'⟩ => hno.2 ⟨k, h', h⟩
      simp only [hE', h1, h2, not_false_iff, and_true, or_false]
    refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
    refine (Nat.add_le_add (card_image_le.trans_eq (hu y)) (card_image_le.trans_eq (hv y))).trans ?_
    have := h1 y; have := h2 y
    simp only [s, d]
    omega

end Relation

end RamaniPortCost
