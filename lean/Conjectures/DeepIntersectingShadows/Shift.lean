import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith

/-!
# Left shifts of increasing `t`-intersecting families

Families are finite sets of finite sets. `Adm t E T` says that `T` is an increasing family of
subsets of `E` in which any two members, equal or not, share at least `t` points.
-/

open Finset

namespace DeepIntersectingShadows

variable {α : Type*} [DecidableEq α]

/-- Exchange the points `p` and `q` in a set. -/
def sw (p q : α) (X : Finset α) : Finset α := X.map (Equiv.swap p q).toEmbedding

lemma mem_sw {p q x : α} {X : Finset α} : x ∈ sw p q X ↔ Equiv.swap p q x ∈ X := by
  rw [sw, mem_map_equiv, Equiv.symm_swap]

@[simp] lemma card_sw (p q : α) (X : Finset α) : #(sw p q X) = #X := card_map _

@[simp] lemma sw_sw (p q : α) (X : Finset α) : sw p q (sw p q X) = X := by
  ext x; simp [mem_sw]

lemma left_mem_sw {p q : α} {X : Finset α} : p ∈ sw p q X ↔ q ∈ X := by
  rw [mem_sw, Equiv.swap_apply_left]

lemma right_mem_sw {p q : α} {X : Finset α} : q ∈ sw p q X ↔ p ∈ X := by
  rw [mem_sw, Equiv.swap_apply_right]

lemma mem_sw_of_ne {p q x : α} {X : Finset α} (h1 : x ≠ p) (h2 : x ≠ q) :
    x ∈ sw p q X ↔ x ∈ X := by rw [mem_sw, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma sw_mono {p q : α} {X Y : Finset α} (h : X ⊆ Y) : sw p q X ⊆ sw p q Y := map_subset_map.2 h

lemma sw_inter (p q : α) (X Y : Finset α) : sw p q (X ∩ Y) = sw p q X ∩ sw p q Y := map_inter _ _

lemma sw_eq_self {p q : α} {X : Finset α} (h : p ∈ X ↔ q ∈ X) : sw p q X = X := by
  ext x
  by_cases h1 : x = p
  · subst h1; rw [left_mem_sw, h]
  by_cases h2 : x = q
  · subst h2; rw [right_mem_sw, h]
  exact mem_sw_of_ne h1 h2

lemma sw_eq_insert {p q : α} {X : Finset α} (hq : q ∈ X) (hp : p ∉ X) :
    sw p q X = insert p (X.erase q) := by
  have hne : p ≠ q := fun h => hp (h ▸ hq)
  ext x
  by_cases h1 : x = p
  · subst h1; simp [left_mem_sw, hq]
  by_cases h2 : x = q
  · subst h2; simp [right_mem_sw, hp, h1]
  simp [mem_sw_of_ne h1 h2, h1, h2]

lemma sw_subset {p q : α} {X E : Finset α} (hp : p ∈ E) (hq : q ∈ E) (h : X ⊆ E) :
    sw p q X ⊆ E := by
  intro x hx
  by_cases h1 : x = p
  · exact h1 ▸ hp
  by_cases h2 : x = q
  · exact h2 ▸ hq
  exact h ((mem_sw_of_ne h1 h2).1 hx)

lemma sw_injective (p q : α) : Function.Injective (sw p q) := fun X Y h => by
  rw [← sw_sw p q X, h, sw_sw]

/-- The move of one member under the shift that puts `p` in place of `q`. -/
def mv (T : Finset (Finset α)) (p q : α) (X : Finset α) : Finset α :=
  if p ∉ X ∧ sw p q X ∉ T then sw p q X else X

/-- The shift that puts `p` in place of `q`. -/
def shift (p q : α) (T : Finset (Finset α)) : Finset (Finset α) := T.image (mv T p q)

lemma mv_injOn (T : Finset (Finset α)) (p q : α) : Set.InjOn (mv T p q) T := by
  intro X hX Y hY h
  rw [mv, mv] at h
  split_ifs at h with h1 h2 h2
  · exact sw_injective p q h
  · exact absurd (h ▸ hY) h1.2
  · exact absurd (h ▸ hX) h2.2
  · exact h

lemma mem_shift {p q : α} {T : Finset (Finset α)} {X : Finset α} :
    X ∈ shift p q T ↔ if p ∈ X then X ∈ T ∨ sw p q X ∈ T else X ∈ T ∧ sw p q X ∈ T := by
  rw [shift, mem_image]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rw [mv]
    split_ifs with h1 h2 h2
    · right; rwa [sw_sw]
    · rw [left_mem_sw] at h2
      exact absurd (by rwa [sw_eq_self (by simp [h1.1, h2])]) h1.2
    · exact Or.inl hY
    · refine ⟨hY, ?_⟩
      by_contra hc
      exact h1 ⟨h2, hc⟩
  · split_ifs with h
    · rintro h'
      by_cases hX : X ∈ T
      · exact ⟨X, hX, by rw [mv, ite_eq_right (by simp [h])]⟩
      · have h2 := h'.resolve_left hX
        refine ⟨_, h2, ?_⟩
        have hq : p ∉ sw p q X := fun hh => by
          rw [left_mem_sw] at hh
          exact hX (by rwa [sw_eq_self (by simp [h, hh])] at h2)
        rw [mv, sw_sw, ite_eq_left ⟨hq, hX⟩]
    · rintro ⟨h1, h2⟩
      exact ⟨X, h1, by rw [mv, ite_eq_right (by simp [h2])]⟩

lemma sum_shift {M : Type*} [AddCommMonoid M] (p q : α) (T : Finset (Finset α))
    (f : Finset α → M) : ∑ X ∈ shift p q T, f X = ∑ X ∈ T, f (mv T p q X) :=
  sum_image (mv_injOn T p q)

lemma card_mv (T : Finset (Finset α)) (p q : α) (X : Finset α) : #(mv T p q X) = #X := by
  rw [mv]; split_ifs <;> simp

/-- An increasing family of subsets of `E` whose members share at least `t` points in pairs. -/
structure Adm (t : ℕ) (E : Finset α) (T : Finset (Finset α)) : Prop where
  sub : ∀ X ∈ T, X ⊆ E
  up : ∀ X ∈ T, ∀ Y, X ⊆ Y → Y ⊆ E → Y ∈ T
  int : ∀ X ∈ T, ∀ Y ∈ T, t ≤ #(X ∩ Y)

lemma card_inter_sw_le {p q : α} {A B : Finset α} (hA : p ∈ A) (hB : p ∈ B) :
    #(A ∩ sw p q B) ≤ #(A ∩ B) := by
  by_cases hq : q ∈ B
  · rw [sw_eq_self (by simp [hB, hq])]
  have : A ∩ sw p q B ⊆ insert q ((A ∩ B).erase p) := by
    intro x hx
    rw [mem_inter] at hx
    by_cases h1 : x = p
    · subst h1; exact absurd (left_mem_sw.1 hx.2) hq
    by_cases h2 : x = q
    · simp [h2]
    rw [mem_sw_of_ne h1 h2] at hx
    simp [h1, hx.1, hx.2]
  have h1 := card_le_card this
  have h2 := card_insert_le q ((A ∩ B).erase p)
  have hp : p ∈ A ∩ B := mem_inter.2 ⟨hA, hB⟩
  rw [card_erase_of_mem hp] at h2
  have := card_pos.2 ⟨p, hp⟩
  omega

lemma Adm.shift {t : ℕ} {E : Finset α} {T : Finset (Finset α)} (h : Adm t E T) {p q : α}
    (hp : p ∈ E) (hq : q ∈ E) : Adm t E (shift p q T) := by
  have key : ∀ {A B : Finset α}, p ∈ A → p ∈ B → A ∈ T → sw p q B ∈ T → t ≤ #(A ∩ B) :=
    fun ha hb h1 h2 => (h.int _ h1 _ h2).trans (card_inter_sw_le ha hb)
  have key2 : ∀ {A B : Finset α}, sw p q A ∈ T → sw p q B ∈ T → t ≤ #(A ∩ B) := by
    intro A B h1 h2
    have := h.int _ h1 _ h2
    rwa [← sw_inter, card_sw] at this
  refine ⟨fun X hX => ?_, fun X hX Y hXY hY => ?_, fun A hA B hB => ?_⟩
  · rw [mem_shift] at hX
    have h2 : sw p q X ∈ T → X ⊆ E := fun hh => by
      have := sw_subset hp hq (h.sub _ hh); rwa [sw_sw] at this
    split_ifs at hX
    · exact hX.elim (h.sub _) h2
    · exact h.sub _ hX.1
  · rw [mem_shift] at hX ⊢
    have h1 : X ∈ T → Y ∈ T := fun hh => h.up _ hh _ hXY hY
    have h2 : sw p q X ∈ T → sw p q Y ∈ T := fun hh =>
      h.up _ hh _ (sw_mono hXY) (sw_subset hp hq hY)
    split_ifs at hX with hpX
    · rw [ite_eq_left (hXY hpX)]
      exact hX.imp h1 h2
    · split_ifs
      · exact Or.inl (h1 hX.1)
      · exact ⟨h1 hX.1, h2 hX.2⟩
  · rw [mem_shift] at hA hB
    split_ifs at hA hB with h1 h2 h2
    · rcases hA with hA | hA <;> rcases hB with hB | hB
      · exact h.int _ hA _ hB
      · exact key h1 h2 hA hB
      · rw [inter_comm]; exact key h2 h1 hB hA
      · exact key2 hA hB
    · rcases hA with hA | hA
      · exact h.int _ hA _ hB.1
      · exact key2 hA hB.2
    · rcases hB with hB | hB
      · exact h.int _ hA.1 _ hB
      · exact key2 hA.2 hB
    · exact h.int _ hA.1 _ hB.1

/-- A family on the natural numbers is shifted if replacing a point by a smaller one stays inside
the family. -/
def Shifted (T : Finset (Finset ℕ)) : Prop :=
  ∀ X ∈ T, ∀ p q, p < q → q ∈ X → p ∉ X → sw p q X ∈ T

/-- The sum of all labels in all members. -/
def pot (T : Finset (Finset ℕ)) : ℕ := ∑ X ∈ T, ∑ x ∈ X, x

lemma sum_sw_lt {p q : ℕ} (hpq : p < q) {X : Finset ℕ} (hq : q ∈ X) (hp : p ∉ X) :
    ∑ x ∈ sw p q X, x < ∑ x ∈ X, x := by
  rw [sw_eq_insert hq hp, sum_insert (by simp [hp]), ← add_sum_erase X (fun x => x) hq]
  exact Nat.add_lt_add_right hpq _

lemma pot_shift_lt {T : Finset (Finset ℕ)} {p q : ℕ} (hpq : p < q) {X : Finset ℕ} (hX : X ∈ T)
    (hq : q ∈ X) (hp : p ∉ X) (hs : sw p q X ∉ T) : pot (shift p q T) < pot T := by
  rw [pot, sum_shift]
  refine sum_lt_sum (fun Y _ => ?_) ⟨X, hX, ?_⟩
  · rw [mv]
    split_ifs with h
    · by_cases hqY : q ∈ Y
      · exact (sum_sw_lt hpq hqY h.1).le
      · rw [sw_eq_self (by simp [h.1, hqY])]
    · exact le_rfl
  · rw [mv, ite_eq_left ⟨hp, hs⟩]
    exact sum_sw_lt hpq hq hp

/-- Shifting an admissible family on `range m` until nothing moves. Sums of functions of the size
do not change, and sums of a function that grows under every left move do not decrease. -/
theorem exists_shifted {t m : ℕ} (φ : Finset ℕ → ℤ)
    (hφ : ∀ X ⊆ range m, ∀ p q, p < q → q ∈ X → p ∉ X → φ X ≤ φ (sw p q X)) :
    ∀ T, Adm t (range m) T → ∃ T', Adm t (range m) T' ∧ Shifted T' ∧
      (∀ f : ℕ → ℤ, ∑ X ∈ T', f #X = ∑ X ∈ T, f #X) ∧ ∑ X ∈ T, φ X ≤ ∑ X ∈ T', φ X := by
  intro T
  induction h : pot T using Nat.strong_induction_on generalizing T with
  | _ N ih =>
  intro hT
  by_cases hs : Shifted T
  · exact ⟨T, hT, hs, fun _ => rfl, le_rfl⟩
  rw [Shifted] at hs
  push Not at hs
  obtain ⟨X, hX, p, q, hpq, hq, hp, hn⟩ := hs
  have hqm : q ∈ range m := hT.sub _ hX hq
  have hpm : p ∈ range m := by rw [mem_range] at hqm ⊢; omega
  obtain ⟨T', h1, h2, h3, h4⟩ := ih _ (h ▸ pot_shift_lt hpq hX hq hp hn) _ rfl (hT.shift hpm hqm)
  refine ⟨T', h1, h2, fun f => ?_, le_trans ?_ h4⟩
  · rw [h3, sum_shift]
    exact sum_congr rfl fun Y _ => by rw [card_mv]
  · rw [sum_shift]
    refine sum_le_sum fun Y hY => ?_
    rw [mv]
    split_ifs with h
    · by_cases hqY : q ∈ Y
      · exact hφ Y (hT.sub _ hY) p q hpq hqY h.1
      · rw [sw_eq_self (by simp [h.1, hqY])]
    · exact le_rfl

end DeepIntersectingShadows
