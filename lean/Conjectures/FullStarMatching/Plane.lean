import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Affine planes and directions

An affine plane of order `r` on a finite set of points, its description by directions, and the
recovery of a plane from lines given locally at the points, with or without one missing point.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- `L` is the set of lines of an affine plane of order `r`: there are `r ^ 2` points, every line
has `r` points, two points lie on one common line, and through a point off a line there is exactly
one line disjoint from it. -/
structure IsAffinePlane {P : Type*} [Fintype P] (r : ℕ) (L : Finset (Finset P)) : Prop where
  points : Fintype.card P = r ^ 2
  size : ∀ ℓ ∈ L, ℓ.card = r
  join : ∀ p p', p ≠ p' → ∃! ℓ, ℓ ∈ L ∧ p ∈ ℓ ∧ p' ∈ ℓ
  parallel : ∀ ℓ ∈ L, ∀ p, p ∉ ℓ → ∃! ℓ', ℓ' ∈ L ∧ p ∈ ℓ' ∧ Disjoint ℓ ℓ'

variable {P : Type*} [Fintype P] {r : ℕ} {L : Finset (Finset P)}

theorem card_lines_through (hr : 2 ≤ r) (hP : Fintype.card P = r ^ 2) (hs : ∀ ℓ ∈ L, ℓ.card = r)
    (hj : ∀ p p', p ≠ p' → ∃! ℓ, ℓ ∈ L ∧ p ∈ ℓ ∧ p' ∈ ℓ) (p : P) :
    (L.filter (p ∈ ·)).card = r + 1 := by
  have h1 : univ.erase p = (L.filter (p ∈ ·)).biUnion fun ℓ => ℓ.erase p := by
    ext x
    simp only [mem_erase, mem_univ, and_true, mem_biUnion, mem_filter]
    constructor
    · intro hx
      obtain ⟨ℓ, ⟨h1, h2, h3⟩, -⟩ := hj p x (Ne.symm hx)
      exact ⟨ℓ, ⟨h1, h2⟩, hx, h3⟩
    · rintro ⟨ℓ, -, hx, -⟩; exact hx
  have h2 := congrArg card h1
  rw [card_erase_of_mem (mem_univ _), card_univ, hP, card_biUnion] at h2
  · rw [sum_congr rfl fun ℓ hℓ => by
      rw [card_erase_of_mem (mem_filter.1 hℓ).2, hs ℓ (mem_filter.1 hℓ).1], sum_const,
      Nat.nsmul_eq_mul] at h2
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
    have h3 : (t + 2) ^ 2 - 1 = (t + 3) * (t + 1) := by
      rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]; ring
    rw [h3, show t + 2 - 1 = t + 1 by omega] at h2
    exact (Nat.eq_of_mul_eq_mul_right (by omega) h2).symm
  · intro ℓ hℓ ℓ' hℓ' hne
    rw [mem_coe, mem_filter] at hℓ hℓ'
    rw [Function.onFun, disjoint_left]
    intro x hx hx'
    rw [mem_erase] at hx hx'
    exact hne ((hj p x (Ne.symm hx.1)).unique ⟨hℓ.1, hℓ.2, hx.2⟩ ⟨hℓ'.1, hℓ'.2, hx'.2⟩)

/-- Unique parallels follow from the other conditions. -/
theorem IsAffinePlane.of_join (hr : 2 ≤ r) (hP : Fintype.card P = r ^ 2)
    (hs : ∀ ℓ ∈ L, ℓ.card = r) (hj : ∀ p p', p ≠ p' → ∃! ℓ, ℓ ∈ L ∧ p ∈ ℓ ∧ p' ∈ ℓ) :
    IsAffinePlane r L := by
  refine ⟨hP, hs, hj, fun ℓ hℓ p hp => ?_⟩
  have hne : ∀ x ∈ ℓ, p ≠ x := fun x hx h => hp (h ▸ hx)
  have h1 : ((L.filter (p ∈ ·)).filter fun ℓ' => ¬ Disjoint ℓ ℓ').card = r := by
    rw [← hs ℓ hℓ]
    symm
    refine card_bij (fun x hx => (hj p x (hne x hx)).choose) ?_ ?_ ?_
    · intro x hx
      obtain ⟨⟨k1, k2, k3⟩, -⟩ := (hj p x (hne x hx)).choose_spec
      exact mem_filter.2 ⟨mem_filter.2 ⟨k1, k2⟩, not_disjoint_iff.2 ⟨x, hx, k3⟩⟩
    · intro x hx y hy hxy
      by_contra hne'
      obtain ⟨⟨k1, k2, k3⟩, -⟩ := (hj p x (hne x hx)).choose_spec
      obtain ⟨⟨l1, l2, l3⟩, -⟩ := (hj p y (hne y hy)).choose_spec
      simp only at hxy
      rw [← hxy] at l3
      have := (hj x y hne').unique ⟨k1, k3, l3⟩ ⟨hℓ, hx, hy⟩
      rw [this] at k2; exact hp k2
    · intro ℓ' hℓ'
      obtain ⟨h1, h2⟩ := mem_filter.1 hℓ'
      obtain ⟨h1, h3⟩ := mem_filter.1 h1
      obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 h2
      exact ⟨x, hx, (hj p x (hne x hx)).unique (hj p x (hne x hx)).choose_spec.1 ⟨h1, h3, hx'⟩⟩
  have h2 := card_filter_add_card_filter_not (s := L.filter (p ∈ ·)) (fun ℓ' => Disjoint ℓ ℓ')
  rw [h1, card_lines_through hr hP hs hj] at h2
  obtain ⟨ℓ', hℓ'⟩ := card_eq_one.1 (show ((L.filter (p ∈ ·)).filter fun ℓ' => Disjoint ℓ ℓ').card = 1
    by omega)
  have h3 : ∀ x, (x ∈ L ∧ p ∈ x ∧ Disjoint ℓ x) ↔ x = ℓ' := by
    intro x
    have : x ∈ (L.filter (p ∈ ·)).filter (fun ℓ' => Disjoint ℓ ℓ') ↔ x = ℓ' := by
      rw [hℓ', mem_singleton]
    rw [← this, mem_filter, mem_filter, and_assoc]
  exact ⟨ℓ', (h3 ℓ').2 rfl, fun x hx => (h3 x).1 hx⟩

/-- A plane from a family of lines, possibly with repetitions. -/
theorem IsAffinePlane.of_family (hr : 2 ≤ r) (hP : Fintype.card P = r ^ 2) {K : Type*} [Fintype K]
    (F : K → Finset P) (hs : ∀ k, (F k).card = r)
    (hj : ∀ p p', p ≠ p' → ∃ k, p ∈ F k ∧ p' ∈ F k)
    (hu : ∀ k k' p p', p ≠ p' → p ∈ F k → p' ∈ F k → p ∈ F k' → p' ∈ F k' → F k = F k') :
    IsAffinePlane r (univ.image F) := by
  refine .of_join hr hP (fun ℓ hℓ => ?_) fun p p' hne => ?_
  · obtain ⟨k, -, rfl⟩ := mem_image.1 hℓ; exact hs k
  · obtain ⟨k, h1, h2⟩ := hj p p' hne
    refine ⟨F k, ⟨mem_image_of_mem _ (mem_univ _), h1, h2⟩, ?_⟩
    rintro ℓ ⟨h3, h4, h5⟩
    obtain ⟨k', -, rfl⟩ := mem_image.1 h3
    exact hu k' k p p' hne h4 h5 h1 h2

/-! ### Lines given at the points -/

section Lines

variable {A : Type*} [Fintype A] {q : ℕ}

/-- If `c` and `d` have the same letter at `a`, then `a` and `d` have the same letter at `c`. -/
def IsLines (b : A → A → Fin q) : Prop :=
  ∀ a c d, a ≠ c → a ≠ d → c ≠ d → b a c = b a d → b c a = b c d

/-- The number of points with letter `j` at `a`. -/
noncomputable def ldeg (b : A → A → Fin q) (a : A) (j : Fin q) : ℕ :=
  (univ.filter fun c => a ≠ c ∧ b a c = j).card

/-- The line with letter `j` at `a`. -/
noncomputable def Ln (b : A → A → Fin q) (a : A) (j : Fin q) : Finset A :=
  insert a (univ.filter fun c => a ≠ c ∧ b a c = j)

theorem mem_Ln {b : A → A → Fin q} {a c : A} {j : Fin q} :
    c ∈ Ln b a j ↔ c = a ∨ a ≠ c ∧ b a c = j := by simp [Ln]

theorem card_Ln (b : A → A → Fin q) (a : A) (j : Fin q) : (Ln b a j).card = ldeg b a j + 1 := by
  rw [Ln, card_insert_of_notMem (by simp), ldeg]

theorem IsLines.Ln_eq {b : A → A → Fin q} (hb : IsLines b) {a c : A} (h : a ≠ c) :
    Ln b a (b a c) = Ln b c (b c a) := by
  ext d
  rw [mem_Ln, mem_Ln]
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact Or.inr ⟨h.symm, rfl⟩
    · by_cases hd : d = c
      · exact Or.inl hd
      · exact Or.inr ⟨Ne.symm hd, (hb a c d h h1 (Ne.symm hd) h2.symm).symm⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact Or.inr ⟨h, rfl⟩
    · by_cases hd : d = a
      · exact Or.inl hd
      · exact Or.inr ⟨Ne.symm hd, (hb c a d h.symm h1 (Ne.symm hd) h2.symm).symm⟩

theorem IsLines.ldeg_eq {b : A → A → Fin q} (hb : IsLines b) {a c : A} (h : a ≠ c) :
    ldeg b a (b a c) = ldeg b c (b c a) := by
  have := congrArg card (hb.Ln_eq h)
  rw [card_Ln, card_Ln] at this; omega

/-- Lines of size `r` on `r ^ 2` points form a plane. -/
theorem IsLines.plane {b : A → A → Fin q} (hb : IsLines b) (hr : 2 ≤ r)
    (hA : Fintype.card A = r ^ 2) (hd : ∀ a j, ldeg b a j = r - 1) :
    ∃ L : Finset (Finset A), IsAffinePlane r L := by
  refine ⟨_, IsAffinePlane.of_family hr hA (fun k : A × Fin q => Ln b k.1 k.2) (fun k => ?_)
    (fun p p' h => ⟨(p, b p p'), mem_Ln.2 (Or.inl rfl), mem_Ln.2 (Or.inr ⟨h, rfl⟩)⟩) ?_⟩
  · rw [card_Ln, hd]; omega
  · have key : ∀ (k : A × Fin q) (p p' : A), p ≠ p' → p ∈ Ln b k.1 k.2 → p' ∈ Ln b k.1 k.2 →
        Ln b k.1 k.2 = Ln b p (b p p') := by
      rintro ⟨a, j⟩ p p' h h1 h2
      simp only [mem_Ln] at h1 h2 ⊢
      rcases h1 with rfl | ⟨h1, rfl⟩
      · rcases h2 with rfl | ⟨h2, rfl⟩
        · exact absurd rfl h
        · rfl
      · rcases h2 with rfl | ⟨h2, h3⟩
        · exact hb.Ln_eq h1
        · rw [hb.Ln_eq h1, hb a p p' h1 h2 h h3.symm]
    intro k k' p p' h h1 h2 h3 h4
    rw [key k p p' h h1 h2, key k' p p' h h3 h4]

/-- Lines on `r ^ 2 - 1` points, one of them short at every point, form a plane with one point
removed. -/
theorem IsLines.plane_option {b : A → A → Fin q} (hb : IsLines b) (hr : 2 ≤ r)
    (hA : Fintype.card A + 1 = r ^ 2) (σ : A → Fin q)
    (hd : ∀ a j, ldeg b a j + (if j = σ a then 1 else 0) = r - 1) :
    ∃ L : Finset (Finset (Option A)), IsAffinePlane r L := by
  have hσ : ∀ a c, a ≠ c → (b a c = σ a ↔ b c a = σ c) := by
    intro a c h
    have h1 := hd a (b a c)
    have h2 := hd c (b c a)
    rw [hb.ldeg_eq h] at h1
    by_cases h3 : b a c = σ a <;> by_cases h4 : b c a = σ c <;> simp [h3, h4] at h1 h2 ⊢ <;> omega
  let F : A × Fin q → Finset (Option A) := fun k =>
    univ.filter fun x => x.elim (k.2 = σ k.1) fun c => c ∈ Ln b k.1 k.2
  have hF0 : ∀ a j, none ∈ F (a, j) ↔ j = σ a := fun a j => by simp [F]
  have hF1 : ∀ a j c, some c ∈ F (a, j) ↔ c ∈ Ln b a j := fun a j c => by simp [F]
  have hsw : ∀ a c, a ≠ c → F (a, b a c) = F (c, b c a) := by
    intro a c h
    ext x
    rcases x with _ | d
    · rw [hF0, hF0]; exact hσ a c h
    · rw [hF1, hF1, hb.Ln_eq h]
  refine ⟨_, IsAffinePlane.of_family hr (by rw [Fintype.card_option]; exact hA) F
    (fun k => ?_) ?_ ?_⟩
  · rw [card_filter, Fintype.sum_option]
    have h1 : (∑ c, if c ∈ Ln b k.1 k.2 then 1 else 0) = ldeg b k.1 k.2 + 1 := by
      rw [← card_Ln]; simp
    have h2 := hd k.1 k.2
    have h3 : ((if (none : Option A).elim (k.2 = σ k.1) (fun c => c ∈ Ln b k.1 k.2) then 1 else 0) +
        ∑ c : A, if (some c).elim (k.2 = σ k.1) (fun c => c ∈ Ln b k.1 k.2) then 1 else 0) =
        (if k.2 = σ k.1 then 1 else 0) + ∑ c, if c ∈ Ln b k.1 k.2 then 1 else 0 := by
      congr!
    refine Eq.trans (by congr!) (h3.trans ?_)
    rw [h1]; omega
  · rintro (_ | p) (_ | p') h
    · exact absurd rfl h
    · exact ⟨(p', σ p'), (hF0 _ _).2 rfl, (hF1 _ _ _).2 (mem_Ln.2 (Or.inl rfl))⟩
    · exact ⟨(p, σ p), (hF1 _ _ _).2 (mem_Ln.2 (Or.inl rfl)), (hF0 _ _).2 rfl⟩
    · exact ⟨(p, b p p'), (hF1 _ _ _).2 (mem_Ln.2 (Or.inl rfl)),
        (hF1 _ _ _).2 (mem_Ln.2 (Or.inr ⟨fun e => h (by rw [e]), rfl⟩))⟩
  · have key1 : ∀ (k : A × Fin q) (p : A), some p ∈ F k → ∃ j, F k = F (p, j) := by
      rintro ⟨a, j⟩ p h1
      rcases mem_Ln.1 ((hF1 _ _ _).1 h1) with rfl | ⟨h2, rfl⟩
      · exact ⟨j, rfl⟩
      · exact ⟨_, hsw a p h2⟩
    have key2 : ∀ (k : A × Fin q) (p : A), some p ∈ F k → none ∈ F k → F k = F (p, σ p) := by
      intro k p h1 h2
      obtain ⟨j, hj⟩ := key1 k p h1
      rw [hj, hF0] at h2; rw [hj, h2]
    have key3 : ∀ (k : A × Fin q) (p p' : A), p ≠ p' → some p ∈ F k → some p' ∈ F k →
        F k = F (p, b p p') := by
      intro k p p' h h1 h2
      obtain ⟨j, hj⟩ := key1 k p h1
      rw [hj, hF1, mem_Ln] at h2
      rcases h2 with rfl | ⟨-, h2⟩
      · exact absurd rfl h
      · rw [hj, h2]
    rintro k k' (_ | p) (_ | p') h h1 h2 h3 h4
    · exact absurd rfl h
    · rw [key2 k p' h2 h1, key2 k' p' h4 h3]
    · rw [key2 k p h1 h2, key2 k' p h3 h4]
    · have h' : p ≠ p' := fun e => h (by rw [e])
      rw [key3 k p p' h' h1 h2, key3 k' p p' h' h3 h4]

end Lines

/-! ### Directions of a plane -/

/-- A symmetric choice of a direction for every pair of points, with `r` points on every line. -/
structure IsDirections (r : ℕ) (b : P → P → Fin (r + 1)) : Prop where
  symm : ∀ a c, b a c = b c a
  lines : IsLines b
  size : ∀ a j, ldeg b a j = r - 1

/-- The directions of an affine plane. -/
theorem IsAffinePlane.exists_directions (hr : 2 ≤ r) (h : IsAffinePlane r L) :
    ∃ b : P → P → Fin (r + 1), IsDirections r b := by
  have hP0 : 0 < Fintype.card P := by rw [h.points]; positivity
  obtain ⟨p₀⟩ := Fintype.card_pos_iff.1 hP0
  have hpar : ∀ ℓ ∈ L, ∀ p, ∃! ℓ', ℓ' ∈ L ∧ p ∈ ℓ' ∧ (ℓ' = ℓ ∨ Disjoint ℓ ℓ') := by
    intro ℓ hℓ p
    by_cases hp : p ∈ ℓ
    · refine ⟨ℓ, ⟨hℓ, hp, Or.inl rfl⟩, ?_⟩
      rintro ℓ' ⟨-, h2, h3 | h3⟩
      · exact h3
      · exact absurd h2 (disjoint_left.1 h3 hp)
    · obtain ⟨ℓ', ⟨h1, h2, h3⟩, h4⟩ := h.parallel ℓ hℓ p hp
      refine ⟨ℓ', ⟨h1, h2, Or.inr h3⟩, ?_⟩
      rintro ℓ'' ⟨k1, k2, k3 | k3⟩
      · exact absurd (k3 ▸ k2) hp
      · exact h4 ℓ'' ⟨k1, k2, k3⟩
  have hsymm : ∀ ℓ ℓ' : Finset P, (ℓ' = ℓ ∨ Disjoint ℓ ℓ') → (ℓ = ℓ' ∨ Disjoint ℓ' ℓ) := by
    rintro ℓ ℓ' (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  let T := {ℓ // ℓ ∈ L.filter (p₀ ∈ ·)}
  have hT : Fintype.card T = r + 1 := by
    rw [Fintype.card_coe]; exact card_lines_through hr h.points h.size h.join p₀
  let e : T ≃ Fin (r + 1) := Fintype.equivFinOfCardEq hT
  have hr0 : 0 < r := by omega
  choose! J hJ hJu using h.join
  choose! Q hQ hQu using hpar
  have hQT : ∀ ℓ ∈ L, Q ℓ p₀ ∈ L.filter (p₀ ∈ ·) := fun ℓ hℓ =>
    mem_filter.2 ⟨(hQ ℓ hℓ p₀).1, (hQ ℓ hℓ p₀).2.1⟩
  let b : P → P → Fin (r + 1) := fun a c =>
    if hac : a ≠ c then e ⟨Q (J a c) p₀, hQT _ (hJ a c hac).1⟩ else ⟨0, by omega⟩
  have hb : ∀ a c (hac : a ≠ c), b a c = e ⟨Q (J a c) p₀, hQT _ (hJ a c hac).1⟩ :=
    fun a c hac => dite_eq_left hac
  have hJs : ∀ a c, a ≠ c → J a c = J c a := fun a c hac =>
    (hJu a c hac (J c a) ⟨(hJ c a hac.symm).1, (hJ c a hac.symm).2.2, (hJ c a hac.symm).2.1⟩).symm
  -- the point set of a direction at a point
  have key : ∀ a (t : T), ∀ c, a ≠ c → (b a c = e t ↔ c ∈ Q t.1 a) := by
    intro a t c hac
    have ht := mem_filter.1 t.2
    obtain ⟨q1, q2, q3⟩ := hQ t.1 ht.1 a
    rw [hb a c hac, e.apply_eq_iff_eq, Subtype.ext_iff]
    simp only
    constructor
    · intro h1
      have h2 := (hQ (J a c) (hJ a c hac).1 p₀).2.2
      rw [h1] at h2
      have h3 := hQu t.1 ht.1 a (J a c) ⟨(hJ a c hac).1, (hJ a c hac).2.1, hsymm _ _ h2⟩
      rw [← h3]; exact (hJ a c hac).2.2
    · intro h1
      have h2 := hJu a c hac (Q t.1 a) ⟨q1, q2, h1⟩
      rw [h2] at q3
      exact (hQu (J a c) (hJ a c hac).1 p₀ t.1 ⟨ht.1, ht.2, hsymm _ _ q3⟩).symm
  refine ⟨b, ⟨fun a c => ?_, fun a c d h1 h2 h3 h4 => ?_, fun a j => ?_⟩⟩
  · by_cases hac : a = c
    · rw [hac]
    · rw [hb a c hac, hb c a (Ne.symm hac)]
      congr 2; rw [hJs a c hac]
  · have k1 := (key a (e.symm (b a c)) c h1).1 (by simp)
    have k2 := (key a (e.symm (b a c)) d h2).1 (by simp [h4])
    have ht := mem_filter.1 (e.symm (b a c)).2
    obtain ⟨q1, q2, -⟩ := hQ _ ht.1 a
    have k3 : J c a = J c d := by
      rw [← hJu c a h1.symm _ ⟨q1, k1, q2⟩, ← hJu c d h3 _ ⟨q1, k1, k2⟩]
    rw [hb c a h1.symm, hb c d h3]
    congr 2; rw [k3]
  · obtain ⟨t, rfl⟩ := e.surjective j
    have ht := mem_filter.1 t.2
    obtain ⟨q1, q2, -⟩ := hQ t.1 ht.1 a
    have : (univ.filter fun c => a ≠ c ∧ b a c = e t) = (Q t.1 a).erase a := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.symm, (key a t c h1).1 h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1.symm, (key a t c h1.symm).2 h2⟩
    rw [ldeg, this, card_erase_of_mem q2, h.size _ q1]

end FullStarMatching
