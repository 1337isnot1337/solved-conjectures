import Mathlib
import Definitions.Def_Prove2MeAlexanderssonParkingExcedance

/-
Ported from 1337isnot1337/solved-conjectures, commit 523f5e19c44cc03b583527c1ba16bd55fa7207d7,
files lean/Conjectures/AlexanderssonParkingExcedance{Words,Count,Enumeration,Roots,}.lean
(curated by OpenAI Codex and Cinna Davis; the word model and Laguerre certificate reuse Cinna
Davis's research checkpoints, commits 37b703a3 and 9d0ac239). Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: the five modules merged into one file without the module system
(`module`, `public import`, `@[expose] public section` removed), adjustments for the
platform's Lean v4.33.1 / Mathlib 0df444a, and a bridge from the platform's
`excedancePolynomial` to the original `polynomial` at the end.
-/

-- ===== from AlexanderssonParkingExcedanceWords.lean =====


/-! Parking preference words and partial objects for the marked-excedance count. -/


namespace AlexanderssonParkingExcedance

open Finset Polynomial

/-- Preference words. Position and preference are indexed from zero. -/
abbrev Word (n : ℕ) := Fin n → Fin n

/-- The prefix-count condition equivalent to the usual sorted parking condition. -/
def IsParking {n : ℕ} (w : Word n) : Prop :=
  ∀ j : Fin n, j.val + 1 ≤ (univ.filter (fun i => w i ≤ j)).card

instance {n : ℕ} : DecidablePred (@IsParking n) := by
  intro w
  unfold IsParking
  infer_instance

/-- A strict excedance is a preference greater than its position. -/
def excedancePositions {n : ℕ} (w : Word n) : Finset (Fin n) :=
  univ.filter (fun i => i < w i)

/-- The original polynomial, summed over actual parking preference words. -/
noncomputable def polynomial (n : ℕ) : ℝ[X] := by
  classical
  exact ∑ w ∈ (univ : Finset (Word n)).filter IsParking,
    X ^ (excedancePositions w).card

private theorem sum_powerset_card_pow {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (s : Finset ι) (q : R) : (∑ t ∈ s.powerset, q ^ t.card) = (1 + q) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha, card_insert_of_notMem ha, pow_succ]
    have hnew :
        (∑ t ∈ s.powerset, q ^ (insert a t).card) = (∑ t ∈ s.powerset, q ^ t.card) * q := by
      rw [sum_mul]
      refine sum_congr rfl fun t ht => ?_
      have ht' : a ∉ t := fun h => ha (mem_powerset.mp ht h)
      rw [card_insert_of_notMem ht', pow_succ]
    rw [hnew, ih, mul_add, mul_one]

/-- Expanding in powers of X−1 amounts to choosing a subset of the
strict excedance positions in each word. -/
theorem polynomial_eq_marked (n : ℕ) :
    polynomial n =
      ∑ w ∈ (univ : Finset (Word n)).filter IsParking,
        ∑ s ∈ (excedancePositions w).powerset, (X - 1) ^ s.card := by
  classical
  unfold polynomial
  apply sum_congr rfl
  intro w _
  rw [sum_powerset_card_pow]
  simp

private theorem card_first_slots {n : ℕ} (j : ℕ) (hj : j ≤ n) :
    (univ.filter (fun i : Fin n => i.val < j)).card = j := by
  let e : Fin j ↪ Fin n := ⟨Fin.castLE hj, Fin.castLE_injective hj⟩
  have he : (univ : Finset (Fin j)).map e = univ.filter (fun i : Fin n => i.val < j) := by
    ext i
    simp only [mem_map, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨k, rfl⟩
      exact k.isLt
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  rw [← he, card_map, card_univ, Fintype.card_fin]

/-- On a sorted preference word, the rank bound and the prefix-count
condition agree. The indices are zero-based in both formulations. -/
theorem isParking_sorted_iff {n : ℕ} {b : Word n} (hm : Monotone b) :
    IsParking b ↔ ∀ j : Fin n, b j ≤ j := by
  constructor
  · intro hp j
    by_contra! hj
    have hsub : (univ.filter (fun i => b i ≤ j)) ⊆
        (univ.filter (fun i : Fin n => i.val < j.val)) := by
      intro i hi
      have hi' := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra! hij
      exact (not_le_of_gt hj) ((hm (show j ≤ i from hij)).trans hi')
    have hc := card_le_card hsub
    rw [card_first_slots j.val j.isLt.le] at hc
    exact (not_le_of_gt (Nat.lt_succ_self j.val)) ((hp j).trans hc)
  · intro hp j
    have hsub : (univ.filter (fun i : Fin n => i.val < j.val + 1)) ⊆
        (univ.filter (fun i => b i ≤ j)) := by
      intro i hi
      have hi' := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _, (hm (show i ≤ j from Nat.le_of_lt_succ hi')).trans (hp j)⟩
    have hc := card_le_card hsub
    rw [card_first_slots (j.val + 1) j.isLt] at hc
    exact hc

/-- Permuting positions preserves the number of preferences in each
initial segment, so the prefix characterization applies after sorting. -/
theorem isParking_perm {n : ℕ} (w : Word n) (σ : Equiv.Perm (Fin n)) :
    IsParking (w ∘ σ) ↔ IsParking w := by
  have hc (j : Fin n) :
      (univ.filter (fun i => (w ∘ σ) i ≤ j)).card =
        (univ.filter (fun i => w i ≤ j)).card := by
    apply card_bij (fun i _ => σ i)
    · intro i hi
      simpa using hi
    · intro i _ k _ h
      exact σ.injective h
    · intro k hk
      refine ⟨σ.symm k, ?_, by simp⟩
      simpa using hk
  constructor <;> intro h j
  · rw [← hc j]
    exact h j
  · rw [hc j]
    exact h j

theorem isParking_iff_sorted_permutation {n : ℕ} (w : Word n)
    (σ : Equiv.Perm (Fin n)) (hσ : Monotone (w ∘ σ)) :
    IsParking w ↔ ∀ j : Fin n, w (σ j) ≤ j :=
  (isParking_perm w σ).symm.trans (isParking_sorted_iff hσ)

/-- Marks use one-based preference values, with zero for a free position.
The unmarked entries retain their relative order. -/
structure Partial (n : ℕ) where
  marked : Fin n → ℕ
  unmarked : List ℕ

namespace Partial

variable {n : ℕ} (p : Partial n)

def markedPositions : Finset (Fin n) := univ.filter (fun i => p.marked i ≠ 0)

def marks : ℕ := p.markedPositions.card
def total : ℕ := p.marks + p.unmarked.length

def prefixCount (j : ℕ) : ℕ :=
  (univ.filter (fun i => 0 < p.marked i ∧ p.marked i ≤ j)).card +
    (p.unmarked.filter (· ≤ j)).length

/-- Data after processing the first j preference values. -/
def Valid (j : ℕ) : Prop :=
  (∀ i : Fin n, p.marked i ≤ j ∧ (p.marked i = 0 ∨ i.val + 1 < p.marked i)) ∧
  (∀ a ∈ p.unmarked, 0 < a ∧ a ≤ j) ∧
  p.total ≤ n ∧ ∀ d ≤ j, d ≤ p.prefixCount d

/-- Free positions eligible for marks of value j+1. -/
def eligible (j : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => i.val < j ∧ p.marked i = 0)


theorem card_eligible (j : ℕ) (hj : j ≤ n) (hp : p.Valid j) :
    (p.eligible j).card = j - p.marks := by
  have he : p.eligible j =
      (univ.filter (fun i : Fin n => i.val < j)) \ p.markedPositions := by
    ext i
    simp [eligible, markedPositions]
  have hsub : p.markedPositions ⊆ univ.filter (fun i : Fin n => i.val < j) := by
    intro i hi
    simp only [markedPositions, mem_filter, mem_univ, true_and] at hi ⊢
    rcases hp.1 i with ⟨hv, h0 | hlt⟩
    · contradiction
    · omega
  rw [he, card_sdiff_of_subset hsub, card_first_slots j hj, marks]

/-- Exactly binomial many choices for the next marked positions. -/
theorem card_next_mark_sets (j s : ℕ) (hj : j ≤ n) (hp : p.Valid j) :
    ((p.eligible j).powersetCard s).card = (j - p.marks).choose s := by
  rw [card_powersetCard, p.card_eligible j hj hp]

/-- Drop all copies of the most recently processed preference. -/
def strip (j : ℕ) : Partial n :=
  ⟨fun i => if p.marked i = j + 1 then 0 else p.marked i,
    p.unmarked.filter (· ≠ j + 1)⟩

end Partial

/-- Insert copies of a single new value at the true positions of a mask.
An exhausted original list is used only outside the required length invariant. -/
def merge (v : ℕ) : List Bool → List ℕ → List ℕ
  | [], _ => []
  | true :: mask, old => v :: merge v mask old
  | false :: mask, [] => merge v mask []
  | false :: mask, a :: old => a :: merge v mask old

theorem merge_inverse (v : ℕ) (xs : List ℕ) :
    merge v (xs.map (fun x => decide (x = v))) (xs.filter (fun x => !decide (x = v))) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = v
    · subst a
      simp [merge, ih]
    · simp [merge, h, ih]

/-- Within the mask-length invariant, both the mask and the old list can be
read back from the new list. -/
theorem merge_projections (v : ℕ) (mask : List Bool) (old : List ℕ)
    (hsize : mask.count false = old.length) (hvals : ∀ a ∈ old, a ≠ v) :
    (merge v mask old).map (fun x => decide (x = v)) = mask ∧
      (merge v mask old).filter (fun x => !decide (x = v)) = old := by
  induction mask generalizing old with
  | nil =>
    have he : old = [] := List.length_eq_zero_iff.mp (by simpa using hsize.symm)
    simp [merge, he]
  | cons b mask ih =>
    cases b with
    | true =>
      have hsize' : mask.count false = old.length := by simpa using hsize
      rcases ih old hsize' hvals with ⟨hm, hf⟩
      simp [merge, hm, hf]
    | false =>
      cases old with
      | nil => simp at hsize
      | cons a old =>
        have hne := hvals a (by simp)
        have hsize' : mask.count false = old.length := by simpa using hsize
        have hvals' : ∀ x ∈ old, x ≠ v := fun x hx => hvals x (by simp [hx])
        rcases ih old hsize' hvals' with ⟨hm, hf⟩
        simp [merge, hne, hm, hf]

end AlexanderssonParkingExcedance

-- ===== from AlexanderssonParkingExcedanceCount.lean =====

/-! The marked-excedance count, grouped by processed unmarked and marked occurrences. -/

namespace AlexanderssonParkingExcedance

open Finset Polynomial

theorem length_filter_ofFn {α : Type*} {m : ℕ} (f : Fin m → α) (P : α → Prop)
    [DecidablePred P] :
    ((List.ofFn f).filter fun x => decide (P x)).length =
      (univ.filter (fun i => P (f i))).card := by
  change (Multiset.filter P (↑(List.ofFn f) : Multiset α)).card = _
  rw [← Fin.univ_val_map]
  rw [Multiset.filter_map, Multiset.card_map]
  rfl

private theorem partial_ext {n : ℕ} {p q : Partial n} (hm : p.marked = q.marked)
    (hu : p.unmarked = q.unmarked) : p = q := by
  cases p
  cases q
  exact congrArg₂ Partial.mk hm hu

private theorem list_ofFn_cast {i : ℕ} (l : List ℕ) (h : l.length = i) :
    List.ofFn (fun lidx => l.get (Fin.cast h.symm lidx)) = l := by
  subst i
  exact List.ofFn_get l

/-- A state records the number of unmarked and marked occurrences separately. -/
abbrev State (n j i k : ℕ) :=
  {p : Partial n // p.Valid j ∧ p.unmarked.length = i ∧ p.marks = k}

noncomputable instance {n j i k : ℕ} : Fintype (State n j i k) := by
  classical
  let f (p : State n j i k) : (Fin n → Fin (j + 1)) × (Fin i → Fin (j + 1)) :=
    (fun l => ⟨p.val.marked l, Nat.lt_succ_of_le (p.property.1.1 l).1⟩,
      fun l => ⟨p.val.unmarked.get (Fin.cast p.property.2.1.symm l),
        Nat.lt_succ_of_le (p.property.1.2.1 _ (List.get_mem ..)).2⟩)
  apply Fintype.ofInjective f
  intro p q h
  apply Subtype.ext
  have hm : p.val.marked = q.val.marked :=
    funext fun l => congrArg (fun x => (x.1 l).val) h
  have hu : p.val.unmarked = q.val.unmarked := by
    have hp : List.ofFn (fun l => ((f p).2 l).val) = p.val.unmarked :=
      list_ofFn_cast _ p.property.2.1
    have hq : List.ofFn (fun l => ((f q).2 l).val) = q.val.unmarked :=
      list_ofFn_cast _ q.property.2.1
    rw [← hp, ← hq, h]
  exact partial_ext hm hu

namespace Partial

variable {n : ℕ}

def empty : Partial n := ⟨fun _ => 0, []⟩

theorem empty_valid : (empty : Partial n).Valid 0 := by
  simp [empty, Valid, total, marks, markedPositions]

theorem eq_empty_of_valid_zero {p : Partial n} (hp : p.Valid 0) : p = empty := by
  have hm : p.marked = fun _ => 0 := funext fun l => Nat.eq_zero_of_le_zero (hp.1 l).1
  have hu : p.unmarked = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    have := hp.2.1 a ha
    omega
  cases p
  simp_all [empty]

/-- Assign the new preference to the selected free positions and insert the remaining copies. -/
def extend (p : Partial n) (j : ℕ) (S : Finset (Fin n)) (mask : List Bool) : Partial n :=
  ⟨fun l => if l ∈ S then j + 1 else p.marked l, merge (j + 1) mask p.unmarked⟩

theorem extend_marks {p : Partial n} {j : ℕ} {S : Finset (Fin n)} (mask : List Bool)
    (hS : S ⊆ p.eligible j) : (p.extend j S mask).marks = p.marks + S.card := by
  have hd : Disjoint p.markedPositions S := by
    refine disjoint_left.mpr fun l hl hls => ?_
    exact (mem_filter.mp hl).2 (mem_filter.mp (hS hls)).2.2
  have he : (p.extend j S mask).markedPositions = p.markedPositions ∪ S := by
    ext l
    simp only [markedPositions, mem_union, mem_filter, mem_univ, true_and]
    by_cases hl : l ∈ S
    · simp [extend, hl]
    · simp [extend, hl]
  rw [marks, he, card_union_of_disjoint hd]
  rfl

private theorem extend_filter_marked {p : Partial n} {j d : ℕ} (hd : d ≤ j)
    {S : Finset (Fin n)} (hS : S ⊆ p.eligible j) (mask : List Bool) :
    univ.filter (fun l => 0 < (p.extend j S mask).marked l ∧
      (p.extend j S mask).marked l ≤ d) =
      univ.filter (fun l => 0 < p.marked l ∧ p.marked l ≤ d) := by
  ext l
  simp only [mem_filter, mem_univ, true_and]
  by_cases hl : l ∈ S
  · have hzero := (mem_filter.mp (hS hl)).2.2
    simp [extend, hl, hzero, show ¬j + 1 ≤ d by omega]
  · simp [extend, hl]

private theorem filter_old {j d : ℕ} (hd : d ≤ j) (l : List ℕ) :
    l.filter (fun a => decide (a ≤ d)) =
      (l.filter (fun a => !decide (a = j + 1))).filter (fun a => decide (a ≤ d)) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro a _
  by_cases ha : a = j + 1
  · simp [ha, show ¬j + 1 ≤ d by omega]
  · simp [ha]

theorem extend_valid {p : Partial n} {j : ℕ} (hp : p.Valid j)
    {S : Finset (Fin n)} (hS : S ⊆ p.eligible j) {mask : List Bool}
    (hm : mask.count false = p.unmarked.length)
    (hlo : j + 1 ≤ p.marks + S.card + mask.length)
    (hhi : p.marks + S.card + mask.length ≤ n) : (p.extend j S mask).Valid (j + 1) := by
  have hproj := merge_projections (j + 1) mask p.unmarked hm fun a ha =>
    (Nat.ne_of_lt (Nat.lt_succ_of_le (hp.2.1 a ha).2))
  have hul : (p.extend j S mask).unmarked.length = mask.length := by
    simpa [extend] using congrArg List.length hproj.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l
    by_cases hl : l ∈ S
    · have h := (mem_filter.mp (hS hl)).2.1
      simp only [extend, hl, ite_true]
      exact ⟨le_rfl, Or.inr (by omega)⟩
    · simpa [extend, hl] using ⟨(hp.1 l).1.trans (Nat.le_succ j), (hp.1 l).2⟩
  · intro a ha
    by_cases hav : a = j + 1
    · simp [hav]
    · have hm' : a ∈ p.unmarked := by
        rw [← hproj.2]
        exact List.mem_filter.mpr ⟨ha, by simp [hav]⟩
      exact ⟨(hp.2.1 a hm').1, (hp.2.1 a hm').2.trans (Nat.le_succ j)⟩
  · simpa only [total, extend_marks _ hS, hul] using hhi
  · intro d hd
    by_cases hdj : d ≤ j
    · unfold prefixCount
      rw [extend_filter_marked hdj hS, filter_old hdj, show (p.extend j S mask).unmarked =
        merge (j + 1) mask p.unmarked from rfl, hproj.2]
      exact hp.2.2.2 d hdj
    · have hde : d = j + 1 := by omega
      subst d
      have hfm : univ.filter (fun l => 0 < (p.extend j S mask).marked l ∧
          (p.extend j S mask).marked l ≤ j + 1) = (p.extend j S mask).markedPositions := by
        ext l
        simp only [markedPositions, mem_filter, mem_univ, true_and]
        by_cases hl : l ∈ S
        · simp [extend, hl]
        · simp [extend, hl, (hp.1 l).1.trans (Nat.le_succ j), Nat.pos_iff_ne_zero]
      have hfu : (p.extend j S mask).unmarked.filter (fun a => decide (a ≤ j + 1)) =
          (p.extend j S mask).unmarked := by
        apply List.filter_eq_self.mpr
        intro a ha
        by_cases hv : a = j + 1
        · simp [hv]
        · have hm' : a ∈ p.unmarked := by
            rw [← hproj.2]
            exact List.mem_filter.mpr ⟨ha, by simp [hv]⟩
          exact decide_eq_true ((hp.2.1 a hm').2.trans (Nat.le_succ j))
      rw [prefixCount, hfm, hfu, hul, ← marks, extend_marks _ hS]
      exact hlo

theorem strip_extend {p : Partial n} {j : ℕ} (hp : p.Valid j) {S : Finset (Fin n)}
    (hS : S ⊆ p.eligible j) {mask : List Bool} (hm : mask.count false = p.unmarked.length) :
    (p.extend j S mask).strip j = p := by
  have hproj := merge_projections (j + 1) mask p.unmarked hm fun a ha =>
    Nat.ne_of_lt (Nat.lt_succ_of_le (hp.2.1 a ha).2)
  have hmark : (p.extend j S mask |>.strip j).marked = p.marked := by
    funext l
    by_cases hl : l ∈ S
    · have hzero := (mem_filter.mp (hS hl)).2.2
      simp [extend, strip, hl, hzero]
    · have hne : p.marked l ≠ j + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le (hp.1 l).1)
      simp [extend, strip, hl, hne]
  have hunmark : (p.extend j S mask |>.strip j).unmarked = p.unmarked := by
    simpa only [extend, strip, decide_not] using hproj.2
  exact partial_ext hmark hunmark


/-- Positions assigned the last processed preference. -/
def newMarks (p : Partial n) (j : ℕ) : Finset (Fin n) :=
  univ.filter (fun l => p.marked l = j + 1)

theorem newMarks_subset_eligible {p : Partial n} {j : ℕ} (hp : p.Valid (j + 1)) :
    p.newMarks j ⊆ (p.strip j).eligible j := by
  intro l hl
  have hv := (mem_filter.mp hl).2
  have hl' := (hp.1 l).2
  rw [hv] at hl'
  have hlt : l.val < j := by omega
  exact mem_filter.mpr ⟨mem_univ _, hlt, by simp [strip, hv]⟩

theorem strip_marks_add_newMarks (p : Partial n) (j : ℕ) :
    (p.strip j).marks + (p.newMarks j).card = p.marks := by
  have hd : Disjoint (p.strip j).markedPositions (p.newMarks j) := by
    apply disjoint_left.mpr
    intro l hl hs
    have hv := (mem_filter.mp hs).2
    exact (mem_filter.mp hl).2 (by simp [strip, hv])
  have he : (p.strip j).markedPositions ∪ p.newMarks j = p.markedPositions := by
    ext l
    by_cases hv : p.marked l = j + 1 <;>
      simp [strip, newMarks, markedPositions, mem_filter, hv]
  rw [marks, ← card_union_of_disjoint hd, he, marks]

theorem strip_length_le (p : Partial n) (j : ℕ) :
    (p.strip j).unmarked.length ≤ p.unmarked.length :=
  List.length_filter_le _ _

theorem strip_valid {p : Partial n} {j : ℕ} (hp : p.Valid (j + 1)) :
    (p.strip j).Valid j := by
  have hmarks := p.strip_marks_add_newMarks j
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l
    rcases hp.1 l with ⟨hle, hz⟩
    by_cases he : p.marked l = j + 1
    · simp [strip, he]
    · simpa [strip, he] using ⟨show p.marked l ≤ j by omega, hz⟩
  · intro a ha
    rcases List.mem_filter.mp ha with ⟨ha', he⟩
    have h := hp.2.1 a ha'
    have hne : a ≠ j + 1 := of_decide_eq_true he
    exact ⟨h.1, by omega⟩
  · have ht := hp.2.2.1
    have hu := p.strip_length_le j
    unfold total at *
    omega
  · intro d hd
    have he : (p.strip j).prefixCount d = p.prefixCount d := by
      unfold prefixCount
      congr 2
      · ext l
        by_cases he : p.marked l = j + 1
        · simp [strip, mem_filter, he, show ¬j + 1 ≤ d by omega]
        · simp [strip, mem_filter, he]
      · have hs : (p.strip j).unmarked = p.unmarked.filter (fun a => !decide (a = j + 1)) := by
          simp only [strip, ne_eq, decide_not]
        rw [hs]
        exact (filter_old hd _).symm
    rw [he]
    exact hp.2.2.2 d (hd.trans (Nat.le_succ _))

theorem extend_strip (p : Partial n) (j : ℕ) :
    (p.strip j).extend j (p.newMarks j) (p.unmarked.map (fun a => decide (a = j + 1))) = p := by
  apply partial_ext
  · funext l
    by_cases he : p.marked l = j + 1 <;>
      simp [extend, strip, newMarks, mem_filter, he]
  · simpa only [extend, strip, decide_not] using merge_inverse (j + 1) p.unmarked

theorem newMarks_extend {p : Partial n} {j : ℕ} (hp : p.Valid j) (S : Finset (Fin n))
    (mask : List Bool) : (p.extend j S mask).newMarks j = S := by
  ext l
  have hne : p.marked l ≠ j + 1 := by have := (hp.1 l).1; omega
  by_cases hl : l ∈ S <;> simp [newMarks, extend, mem_filter, hl, hne]

end Partial

private def maskOf {m : ℕ} (T : Finset (Fin m)) : List Bool :=
  List.ofFn (fun t => decide (t ∈ T))

private theorem maskOf_count_false {m : ℕ} (T : Finset (Fin m)) :
    (maskOf T).count false = m - T.card := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun i => i ∈ T)
  simp only [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fin] at h
  have hfilter : (maskOf T).count false = (univ.filter fun i => i ∉ T).card := by
    rw [List.count_eq_length_filter]
    unfold maskOf
    rw [show (fun x : Bool => x == false) = (fun x => decide (x = false)) by
      funext x; cases x <;> rfl]
    simpa only [decide_eq_false_iff_not] using
      (length_filter_ofFn (fun i : Fin m => decide (i ∈ T)) (fun b => b = false))
  omega

private def recoverMask {m : ℕ} (mask : List Bool) (h : mask.length = m) : Finset (Fin m) :=
  univ.filter (fun l => mask.get (Fin.cast h.symm l) = true)

private theorem maskOf_recoverMask {m : ℕ} (mask : List Bool) (h : mask.length = m) :
    maskOf (recoverMask mask h) = mask := by
  subst m
  unfold maskOf recoverMask
  simp [mem_filter]

private theorem recoverMask_maskOf {m : ℕ} (T : Finset (Fin m)) :
    recoverMask (maskOf T) (List.length_ofFn) = T := by
  ext l
  simp [recoverMask, maskOf, mem_filter]
  rfl

private theorem recoverMask_card {m : ℕ} {mask : List Bool} (h : mask.length = m) :
    (recoverMask mask h).card = m - mask.count false := by
  have he := maskOf_count_false (recoverMask mask h)
  rw [maskOf_recoverMask] at he
  have hc : (recoverMask mask h).card ≤ m := card_finset_fin_le _
  omega


/-- The previous state, the selected new marks, and the new unmarked slots. -/
private abbrev Step (n j i' k' : ℕ) :=
  Σ i : Fin (i' + 1), Σ k : Fin (k' + 1), Σ p : State n j i k,
    ↥(p.val.eligible j |>.powersetCard (k' - k.val)) ×
      ↥((univ : Finset (Fin i')).powersetCard (i' - i.val))

private def extendState {n j i' k' : ℕ} (hlo : j + 1 ≤ i' + k') (hhi : i' + k' ≤ n)
    (a : Step n j i' k') : State n (j + 1) i' k' := by
  rcases a with ⟨i, k, p, S, T⟩
  have hS := mem_powersetCard.mp S.property
  have hT := (mem_powersetCard.mp T.property).2
  have hi : i.val ≤ i' := Nat.le_of_lt_succ i.isLt
  have hk : k.val ≤ k' := Nat.le_of_lt_succ k.isLt
  have hm : (maskOf T.val).count false = p.val.unmarked.length := by
    rw [maskOf_count_false, hT, p.property.2.1]
    omega
  have hml : (maskOf T.val).length = i' := List.length_ofFn
  have hmarks := Partial.extend_marks (maskOf T.val) hS.1
  rw [hS.2, p.property.2.2] at hmarks
  refine ⟨p.val.extend j S.val (maskOf T.val), p.val.extend_valid p.property.1 hS.1 hm ?_ ?_,
    ?_, by omega⟩
  · rw [p.property.2.2, hS.2, hml]
    omega
  · rw [p.property.2.2, hS.2, hml]
    omega
  · have h := (merge_projections (j + 1) (maskOf T.val) p.val.unmarked hm fun a ha =>
      Nat.ne_of_lt (Nat.lt_succ_of_le (p.property.1.2.1 a ha).2)).1
    simpa [Partial.extend, hml] using congrArg List.length h

private theorem extendState_injective {n j i' k' : ℕ} (hlo : j + 1 ≤ i' + k')
    (hhi : i' + k' ≤ n) : Function.Injective (extendState (n := n) hlo hhi) := by
  rintro ⟨i, k, p, S, T⟩ ⟨l, m, q, U, V⟩ he
  have he' := congrArg Subtype.val he
  change p.val.extend j S.val (maskOf T.val) = q.val.extend j U.val (maskOf V.val) at he'
  have hmask {i k : ℕ} (p : State n j i k) (hi : i ≤ i')
      (T : ↥((univ : Finset (Fin i')).powersetCard (i' - i))) :
      (maskOf T.val).count false = p.val.unmarked.length := by
    rw [maskOf_count_false, (mem_powersetCard.mp T.property).2, p.property.2.1]
    omega
  have hTp := hmask p (Nat.le_of_lt_succ i.isLt) T
  have hVq := hmask q (Nat.le_of_lt_succ l.isLt) V
  have hS := (mem_powersetCard.mp S.property).1
  have hU := (mem_powersetCard.mp U.property).1
  have hpq := congrArg (fun p : Partial n => p.strip j) he'
  rw [Partial.strip_extend p.property.1 hS hTp, Partial.strip_extend q.property.1 hU hVq] at hpq
  have hil : i = l := Fin.ext (p.property.2.1.symm.trans (congrArg Partial.unmarked hpq ▸ q.property.2.1))
  have hkm : k = m := Fin.ext (p.property.2.2.symm.trans (congrArg Partial.marks hpq ▸ q.property.2.2))
  subst l
  subst m
  have hpq' : p = q := Subtype.ext hpq
  subst q
  have hSU := congrArg (fun p : Partial n => p.newMarks j) he'
  rw [Partial.newMarks_extend p.property.1, Partial.newMarks_extend p.property.1] at hSU
  have hSU' : S = U := Subtype.ext hSU
  subst U
  have hTV := congrArg (fun p : Partial n => p.unmarked.map (fun a => decide (a = j + 1))) he'
  change (merge (j + 1) (maskOf T.val) p.val.unmarked).map _ =
    (merge (j + 1) (maskOf V.val) p.val.unmarked).map _ at hTV
  have hva (a : ℕ) (ha : a ∈ p.val.unmarked) : a ≠ j + 1 :=
    Nat.ne_of_lt (Nat.lt_succ_of_le (p.property.1.2.1 a ha).2)
  rw [(merge_projections _ _ _ hTp hva).1, (merge_projections _ _ _ hVq hva).1] at hTV
  have hTV' : T = V := by
    apply Subtype.ext
    rw [← recoverMask_maskOf T.val, ← recoverMask_maskOf V.val]
    congr
  subst V
  rfl

private theorem extendState_surjective {n j i' k' : ℕ} (hlo : j + 1 ≤ i' + k')
    (hhi : i' + k' ≤ n) : Function.Surjective (extendState (n := n) hlo hhi) := by
  intro q
  have hu := q.val.strip_length_le j
  rw [q.property.2.1] at hu
  have hm := q.val.strip_marks_add_newMarks j
  rw [q.property.2.2] at hm
  let i : Fin (i' + 1) := ⟨(q.val.strip j).unmarked.length, by omega⟩
  let k : Fin (k' + 1) := ⟨(q.val.strip j).marks, by omega⟩
  let p : State n j i k := ⟨q.val.strip j, q.val.strip_valid q.property.1, rfl, rfl⟩
  let mask := q.val.unmarked.map (fun a => decide (a = j + 1))
  have hml : mask.length = i' := by simpa only [mask, List.length_map] using q.property.2.1
  have hmf : mask.count false = i.val := by
    rw [List.count_eq_length_filter, List.filter_map, List.length_map]
    apply congrArg List.length
    apply List.filter_congr
    intro a _
    by_cases h : a = j + 1 <;> simp [h]
  let T := recoverMask mask hml
  have hT : T ∈ (univ : Finset (Fin i')).powersetCard (i' - i.val) :=
    mem_powersetCard.mpr ⟨subset_univ _, by rw [recoverMask_card, hmf]⟩
  have hS : q.val.newMarks j ∈ (p.val.eligible j).powersetCard (k' - k.val) :=
    mem_powersetCard.mpr ⟨q.val.newMarks_subset_eligible q.property.1, by dsimp [k]; omega⟩
  refine ⟨⟨i, k, p, ⟨_, hS⟩, ⟨T, hT⟩⟩, Subtype.ext ?_⟩
  change (q.val.strip j).extend j (q.val.newMarks j) (maskOf T) = q.val
  rw [maskOf_recoverMask]
  exact q.val.extend_strip j

theorem state_card_succ {n j i' k' : ℕ} (hj : j ≤ n) (hlo : j + 1 ≤ i' + k')
    (hhi : i' + k' ≤ n) :
    Fintype.card (State n (j + 1) i' k') =
      ∑ i : Fin (i' + 1), ∑ k : Fin (k' + 1),
        Fintype.card (State n j i k) * (j - k.val).choose (k' - k.val) * i'.choose (i' - i.val) := by
  classical
  rw [← Fintype.card_congr (Equiv.ofBijective (extendState hlo hhi)
    ⟨extendState_injective hlo hhi, extendState_surjective hlo hhi⟩)]
  unfold Step
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe]
  congr 1
  funext i
  congr 1
  funext k
  simp only [card_powersetCard, card_univ, Fintype.card_fin]
  have he (p : State n j i k) : (p.val.eligible j).card = j - k.val := by
    rw [p.val.card_eligible j hj p.property.1, p.property.2.2]
  simp [he, mul_assoc]

theorem state_card_zero (n i k : ℕ) :
    Fintype.card (State n 0 i k) = if i = 0 ∧ k = 0 then 1 else 0 := by
  classical
  by_cases h : i = 0 ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := h
    let p : State n 0 0 0 := ⟨Partial.empty, Partial.empty_valid, rfl, by
      simp [Partial.empty, Partial.marks, Partial.markedPositions]⟩
    have : Unique (State n 0 0 0) := ⟨⟨p⟩, fun q => Subtype.ext
      (Partial.eq_empty_of_valid_zero q.property.1)⟩
    simp
  · have : IsEmpty (State n 0 i k) := ⟨fun p => h (by
      have hp := Partial.eq_empty_of_valid_zero p.property.1
      have hi := p.property.2.1
      have hk := p.property.2.2
      rw [hp] at hi hk
      simp [Partial.empty, Partial.marks, Partial.markedPositions] at hi hk
      exact ⟨hi.symm, hk.symm⟩)⟩
    simp [h]

theorem state_card_invalid {n j i k : ℕ} (h : ¬ (j ≤ i + k ∧ i + k ≤ n)) :
    Fintype.card (State n j i k) = 0 := by
  have : IsEmpty (State n j i k) := ⟨fun p => h (by
    have ht : p.val.total = i + k := by
      rw [Partial.total, p.property.2.1, p.property.2.2, Nat.add_comm]
    have hle : p.val.prefixCount j ≤ p.val.total := by
      unfold Partial.prefixCount Partial.total Partial.marks Partial.markedPositions
      apply Nat.add_le_add _ (List.length_filter_le _ _)
      apply card_le_card
      intro l hl
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2.1.ne'⟩
    exact ⟨((p.property.1.2.2.2 j le_rfl).trans hle).trans_eq ht,
      ht.symm.trans_le p.property.1.2.2.1⟩)⟩
  exact Fintype.card_eq_zero

end AlexanderssonParkingExcedance

-- ===== from AlexanderssonParkingExcedanceEnumeration.lean =====

/-! Complete states correspond bijectively to parking words with a subset of marked excedances. -/

namespace AlexanderssonParkingExcedance

open Finset Polynomial

private def unmarkedIndex {n : ℕ} (S : Finset (Fin n)) : Fin (n - S.card) ≃ ↥(Sᶜ) :=
  (Sᶜ.orderIsoOfFin (by rw [card_compl, Fintype.card_fin])).toEquiv

private abbrev ParkingWords (n : ℕ) :=
  ↥((univ : Finset (Word n)).filter IsParking)

private abbrev MarkedWords (n k : ℕ) :=
  Σ w : ParkingWords n, ↥((excedancePositions w.val).powersetCard k)

private def readMarked {n : ℕ} (w : Word n) (S : Finset (Fin n)) : Partial n :=
  ⟨fun l => if l ∈ S then (w l).val + 1 else 0,
    List.ofFn fun i => (w (unmarkedIndex S i).val).val + 1⟩

private theorem readMarked_positions {n : ℕ} (w : Word n) (S : Finset (Fin n)) :
    (readMarked w S).markedPositions = S := by
  ext l
  simp only [Partial.markedPositions, mem_filter, mem_univ, true_and]
  by_cases hl : l ∈ S <;> simp [readMarked, hl]

private theorem readMarked_prefixCount {n : ℕ} (w : Word n) (S : Finset (Fin n)) (d : ℕ) :
    (readMarked w S).prefixCount d = (univ.filter fun l => (w l).val + 1 ≤ d).card := by
  have hu : (univ.filter (fun i : Fin (n - S.card) =>
      (w (unmarkedIndex S i).val).val + 1 ≤ d)).card =
      ((univ.filter fun l => (w l).val + 1 ≤ d).filter fun l => l ∉ S).card := by
    apply card_bij (fun i _ => (unmarkedIndex S i).val)
    · intro i hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩,
        mem_compl.mp (unmarkedIndex S i).property⟩
    · intro i _ j _ h
      exact (unmarkedIndex S).injective (Subtype.ext h)
    · intro l hl
      let l' : ↥(Sᶜ) := ⟨l, mem_compl.mpr (mem_filter.mp hl).2⟩
      refine ⟨(unmarkedIndex S).symm l', mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [l']⟩
      simpa [l'] using (mem_filter.mp (mem_filter.mp hl).1).2
  have hm : (univ.filter (fun l => 0 < (readMarked w S).marked l ∧
      (readMarked w S).marked l ≤ d)) =
      (univ.filter fun l => (w l).val + 1 ≤ d).filter fun l => l ∈ S := by
    ext l
    simp only [mem_filter, mem_univ, true_and]
    by_cases hl : l ∈ S <;> simp [readMarked, hl]
  unfold Partial.prefixCount
  rw [hm, show (readMarked w S).unmarked =
    List.ofFn (fun i => (w (unmarkedIndex S i).val).val + 1) from rfl,
    length_filter_ofFn _ (· ≤ d), hu]
  exact card_filter_add_card_filter_not ..

private theorem readMarked_valid {n : ℕ} {w : Word n} (hw : IsParking w)
    {S : Finset (Fin n)} (hS : S ⊆ excedancePositions w) : (readMarked w S).Valid n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l
    by_cases hl : l ∈ S
    · have he := (mem_filter.mp (hS hl)).2
      exact ⟨by simp [readMarked, hl],
        Or.inr (by simp only [readMarked, hl, ite_true]; exact Nat.add_lt_add_right he 1)⟩
    · simp [readMarked, hl]
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨Nat.succ_pos _, (w (unmarkedIndex S i).val).isLt⟩
  · have hs : S.card ≤ n := card_finset_fin_le S
    simp only [Partial.total, Partial.marks, readMarked_positions]
    change S.card + (List.ofFn fun i => (w (unmarkedIndex S i).val).val + 1).length ≤ n
    rw [List.length_ofFn]
    omega
  · intro d hd
    rw [readMarked_prefixCount]
    by_cases h : d = 0
    · simp [h]
    · let j : Fin n := ⟨d - 1, by omega⟩
      have hj : j.val + 1 = d := by dsimp [j]; omega
      rw [← hj]
      simpa using hw j

private def readState {n k : ℕ} (a : MarkedWords n k) : State n n (n - k) k := by
  rcases a with ⟨w, S⟩
  have hS := mem_powersetCard.mp S.property
  refine ⟨readMarked w.val S.val, readMarked_valid (mem_filter.mp w.property).2 hS.1,
    ?_, ?_⟩
  · change (List.ofFn (fun i => (w.val (unmarkedIndex S.val i).val).val + 1)).length = n - k
    rw [List.length_ofFn, hS.2]
  · rw [Partial.marks, readMarked_positions, hS.2]

private theorem readState_injective (n k : ℕ) : Function.Injective (readState (n := n) (k := k)) := by
  rintro ⟨⟨w, hw⟩, S⟩ ⟨⟨v, hv⟩, T⟩ he
  have hp := congrArg Subtype.val he
  change readMarked w S.val = readMarked v T.val at hp
  have hST : S.val = T.val := by
    rw [← readMarked_positions w S.val, ← readMarked_positions v T.val, hp]
  have hwv : w = v := by
    funext l
    apply Fin.ext
    by_cases hl : l ∈ S.val
    · have hl' : l ∈ T.val := hST ▸ hl
      have he' := congrArg (fun p : Partial n => p.marked l) hp
      simp only [readMarked, hl, hl', ite_true] at he'
      omega
    · rw [← hST] at hp
      have hu := List.ofFn_injective (congrArg Partial.unmarked hp)
      let i := (unmarkedIndex S.val).symm ⟨l, mem_compl.mpr hl⟩
      have h := congrFun hu i
      simp only [i, Equiv.apply_symm_apply] at h
      omega
  subst v
  have hS : S = T := Subtype.ext hST
  subst T
  rfl

private theorem readState_surjective (n k : ℕ) :
    Function.Surjective (readState (n := n) (k := k)) := by
  intro p
  let S := p.val.markedPositions
  have hmark (l : Fin n) : l ∈ S ↔ p.val.marked l ≠ 0 := by
    simp [S, Partial.markedPositions]
  have hSc : S.card = k := p.property.2.2
  have hlen : p.val.unmarked.length = n - S.card := p.property.2.1.trans (by rw [hSc])
  let u := unmarkedIndex S
  let b (l : Fin n) (hl : l ∉ S) :=
    p.val.unmarked.get (Fin.cast hlen.symm (u.symm ⟨l, mem_compl.mpr hl⟩))
  have hb (l : Fin n) (hl : l ∉ S) : 0 < b l hl ∧ b l hl ≤ n :=
    p.property.1.2.1 _ (List.get_mem ..)
  let w (l : Fin n) : Fin n :=
    if hl : l ∈ S then ⟨p.val.marked l - 1, by
      have := (p.property.1.1 l).1
      have := (hmark l).mp hl
      omega⟩ else ⟨b l hl - 1, by have := hb l hl; omega⟩
  have hwS (l : Fin n) (hl : l ∈ S) : (w l).val + 1 = p.val.marked l := by
    simp only [w, dif_pos hl]
    have := (hmark l).mp hl
    omega
  have hwU (l : Fin n) (hl : l ∉ S) : (w l).val + 1 = b l hl := by
    simp only [w, dif_neg hl]
    have := (hb l hl).1
    omega
  have he : readMarked w S = p.val := by
    cases hp : p.val with
    | mk marked unmarked =>
      have hm : (readMarked w S).marked = p.val.marked := by
        funext l
        by_cases hl : l ∈ S
        · simpa [readMarked, hl] using hwS l hl
        · have hz : p.val.marked l = 0 := not_not.mp (mt (hmark l).mpr hl)
          simp [readMarked, hl, hz]
      have hu : (readMarked w S).unmarked = p.val.unmarked := by
        change List.ofFn (fun i => (w (u i).val).val + 1) = p.val.unmarked
        calc
          _ = List.ofFn (fun i => p.val.unmarked.get (Fin.cast hlen.symm i)) := by
            congr 1
            funext i
            rw [hwU _ (mem_compl.mp (u i).property)]
            simp [b]
          _ = p.val.unmarked := by
            have hof (xs : List ℕ) (m : ℕ) (h : xs.length = m) :
                List.ofFn (fun i => xs.get (Fin.cast h.symm i)) = xs := by
              subst m
              exact List.ofFn_get _
            exact hof _ _ hlen
      rw [hp] at hm hu
      exact congrArg₂ Partial.mk hm hu
  have hpark : IsParking w := by
    intro j
    have hp := p.property.1.2.2.2 (j.val + 1) j.isLt
    rw [← he, readMarked_prefixCount] at hp
    simpa using hp
  have hSsub : S ⊆ excedancePositions w := by
    intro l hl
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    have hl' := (p.property.1.1 l).2.resolve_left ((hmark l).mp hl)
    change l.val < (w l).val
    rw [← hwS l hl] at hl'
    omega
  refine ⟨⟨⟨w, mem_filter.mpr ⟨mem_univ _, hpark⟩⟩,
    ⟨S, mem_powersetCard.mpr ⟨hSsub, hSc⟩⟩⟩, Subtype.ext he⟩

/-- The final counting state counts actual parking words with exactly k marked excedances. -/
theorem final_state_card (n k : ℕ) :
    Fintype.card (State n n (n - k) k) = Fintype.card (MarkedWords n k) :=
  (Fintype.card_congr (Equiv.ofBijective readState
    ⟨readState_injective n k, readState_surjective n k⟩)).symm

theorem polynomial_eq_state_sum (n : ℕ) :
    polynomial n = ∑ k ∈ range (n + 1),
      (Fintype.card (State n n (n - k) k) : ℝ[X]) * (X - 1) ^ k := by
  classical
  rw [polynomial_eq_marked]
  simp_rw [sum_powerset_apply_card (fun k => (X - 1 : ℝ[X]) ^ k)]
  have he (w : Word n) :
      (∑ k ∈ range ((excedancePositions w).card + 1),
        (((excedancePositions w).card).choose k : ℕ) • (X - 1 : ℝ[X]) ^ k) =
      ∑ k ∈ range (n + 1),
        (((excedancePositions w).card).choose k : ℕ) • (X - 1 : ℝ[X]) ^ k := by
    refine sum_subset (range_mono (Nat.succ_le_succ (card_finset_fin_le _))) ?_
    intro k _ hk
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hk; omega), zero_nsmul]
  simp_rw [he, final_state_card]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  have hcard : Fintype.card (MarkedWords n k) =
      ∑ w ∈ (univ : Finset (Word n)).filter IsParking, (excedancePositions w).card.choose k := by
    simp only [MarkedWords, Fintype.card_sigma, Fintype.card_coe, card_powersetCard]
    exact sum_attach _ (fun w : Word n => (excedancePositions w).card.choose k)
  rw [hcard, Nat.cast_sum, sum_mul]
  simp only [nsmul_eq_mul]

end AlexanderssonParkingExcedance

-- ===== from AlexanderssonParkingExcedanceRoots.lean =====


/-! An exact Laguerre-inequality certificate for the displayed length-17 row. -/


namespace AlexanderssonParkingExcedance

open Polynomial

/-- The Laguerre expression for a real polynomial at a real point. -/
noncomputable def laguerre (p : ℝ[X]) (x : ℝ) : ℝ :=
  (p.derivative.eval x) ^ 2 - p.eval x * p.derivative.derivative.eval x

private theorem laguerre_mul (p q : ℝ[X]) (x : ℝ) :
    laguerre (p * q) x = q.eval x ^ 2 * laguerre p x + p.eval x ^ 2 * laguerre q x := by
  simp only [laguerre, derivative_mul, derivative_add, eval_add, eval_mul]
  ring

private theorem laguerre_prod (m : Multiset ℝ) (x : ℝ) :
    0 ≤ laguerre (m.map (fun r => X - C r)).prod x := by
  induction m using Multiset.induction_on with
  | empty => simp [laguerre]
  | cons r m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, laguerre_mul]
    have hr : laguerre (X - C r) x = 1 := by simp [laguerre]
    rw [hr]
    positivity

theorem laguerre_nonneg_of_splits (p : ℝ[X]) (hp : p.Splits) (x : ℝ) :
    0 ≤ laguerre p x := by
  rw [hp.eq_prod_roots, laguerre_mul]
  have hC : laguerre (C p.leadingCoeff) x = 0 := by simp [laguerre]
  rw [hC, mul_zero, zero_add]
  have h := laguerre_prod p.roots x
  positivity

/-- A negative Laguerre expression certifies an actual nonreal root. -/
theorem nonreal_root_of_laguerre_neg (p : ℝ[X]) (x : ℝ) (h : laguerre p x < 0) :
    ∃ z : ℂ, (p.map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0 := by
  by_contra! hall
  have hs : p.Splits := by
    apply (IsAlgClosed.splits (p.map Complex.ofRealHom)).of_splits_map_of_injective Complex.ofReal_injective
    intro z hz
    refine ⟨z.re, Complex.ext rfl ?_⟩
    simpa using (hall z (isRoot_of_mem_roots hz)).symm
  exact (not_lt_of_ge (laguerre_nonneg_of_splits p hs x)) h

/-- The displayed length-17 row, in ascending degree order. -/
def row17 : List ℤ :=
  [355687428096000, 14275291188684965, 220079797544966499, 1742926757301248149,
    7868015556095346463, 21067674348334416341, 33787202856242622669,
    32220523133498449897, 17905034013658213079, 5600870095867413683,
    933784805146283433, 76123471388456123, 2635027764733129, 30185810407651,
    69315686247, 9227447, 1]

/-- Horner interpretation of a coefficient list ordered by increasing degree. -/
noncomputable def polynomialOfList : List ℤ → ℝ[X]
  | [] => 0
  | a :: as => C (a : ℝ) + X * polynomialOfList as

private def evaluationJet (x : ℚ) : List ℤ → ℚ × ℚ × ℚ
  | [] => (0, 0, 0)
  | a :: as =>
    let (p, dp, ddp) := evaluationJet x as
    (a + x * p, p + x * dp, 2 * dp + x * ddp)

private theorem evaluationJet_eq (x : ℚ) (as : List ℤ) :
    let jet := evaluationJet x as
    let p := polynomialOfList as
    p.eval (x : ℝ) = (jet.1 : ℝ) ∧ p.derivative.eval (x : ℝ) = (jet.2.1 : ℝ) ∧
      p.derivative.derivative.eval (x : ℝ) = (jet.2.2 : ℝ) := by
  induction as with
  | nil => simp [evaluationJet, polynomialOfList]
  | cons a as ih =>
    simp only [evaluationJet, polynomialOfList, derivative_add, derivative_C, derivative_mul,
      derivative_X, zero_add, one_mul, eval_add, eval_mul, eval_C, eval_X] at *
    rcases ih with ⟨hp, hd, hdd⟩
    simp only [hp, hd, hdd, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast, Rat.cast_ofNat]
    simp only [true_and]; ring

theorem row17_laguerre_neg : laguerre (polynomialOfList row17) (-(1 : ℝ) / 5) < 0 := by
  let x : ℚ := -1 / 5
  have h := evaluationJet_eq x row17
  rw [show (-(1 : ℝ) / 5) = (x : ℝ) by norm_num [x]]
  unfold laguerre
  rw [h.1, h.2.1, h.2.2]
  have hn : (evaluationJet x row17).2.1 ^ 2 -
      (evaluationJet x row17).1 * (evaluationJet x row17).2.2 < 0 := by decide +kernel
  exact_mod_cast hn

theorem row17_nonreal_root :
    ∃ z : ℂ, ((polynomialOfList row17).map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0 :=
  nonreal_root_of_laguerre_neg _ _ row17_laguerre_neg

end AlexanderssonParkingExcedance

-- ===== from AlexanderssonParkingExcedance.lean =====

/-! The length-17 counting certificate and the disproof for the actual polynomial. -/

namespace AlexanderssonParkingExcedance

open Finset Polynomial

private abbrev CountTable (n : ℕ) := Vector (Vector ℕ (n + 1)) (n + 1)

private def fastChoose (n k : ℕ) : ℕ :=
  n.descFactorial k / k.factorial

private theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

private def initialTable (n : ℕ) : CountTable n :=
  Vector.ofFn fun i => Vector.ofFn fun k => if i.val = 0 ∧ k.val = 0 then 1 else 0

private def nextTable {n : ℕ} (j : ℕ) (previous : CountTable n) : CountTable n :=
  Vector.ofFn fun i => Vector.ofFn fun k =>
    if j + 1 ≤ i.val + k.val ∧ i.val + k.val ≤ n then
      (List.ofFn fun a : Fin (i.val + 1) =>
        (List.ofFn fun b : Fin (k.val + 1) =>
          previous[a.val][b.val] * fastChoose (j - b.val) (k.val - b.val) *
            fastChoose i.val (i.val - a.val)).sum).sum
    else 0

private def table (n : ℕ) : ℕ → CountTable n
  | 0 => initialTable n
  | j + 1 => nextTable j (table n j)

private theorem table_correct {n j : ℕ} (hj : j ≤ n) (i k : Fin (n + 1)) :
    (table n j)[i.val][k.val] = Fintype.card (State n j i k) := by
  induction j generalizing i k with
  | zero => simp [table, initialTable, state_card_zero]
  | succ j IH =>
    simp only [table, nextTable, Vector.getElem_ofFn]
    by_cases h : j + 1 ≤ i.val + k.val ∧ i.val + k.val ≤ n
    · rw [if_pos h, state_card_succ (by omega) h.1 h.2]
      simp only [List.sum_ofFn, fastChoose_eq]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      exact congrArg (fun x : ℕ => x * (j - b.val).choose (k.val - b.val) *
        i.val.choose (i.val - a.val)) (IH (by omega) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩)
    · rw [if_neg h, state_card_invalid h]

private def markedCounts (n : ℕ) : List ℕ :=
  let t := table n n
  List.ofFn fun k : Fin (n + 1) => t[n - k.val][k.val]


private noncomputable def shiftedOfList : List ℕ → ℝ[X]
  | [] => 0
  | a :: as => C (a : ℝ) + (X - 1) * shiftedOfList as

private theorem shiftedOfList_ofFn {m : ℕ} (f : Fin m → ℕ) :
    shiftedOfList (List.ofFn f) = ∑ k : Fin m, (f k : ℝ[X]) * (X - 1) ^ k.val := by
  induction m with
  | zero => simp [shiftedOfList]
  | succ m IH =>
    rw [List.ofFn_succ, shiftedOfList, IH, Fin.sum_univ_succ, mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, C_eq_natCast]
    congr 1
    exact sum_congr rfl fun k _ => by ring

private theorem polynomial_eq_shifted (n : ℕ) :
    polynomial n = shiftedOfList (markedCounts n) := by
  rw [polynomial_eq_state_sum, markedCounts, shiftedOfList_ofFn, Finset.sum_range]
  apply sum_congr rfl
  intro k _
  rw [table_correct le_rfl ⟨n - k.val, by omega⟩ k]

private def markedRow17 : List ℕ :=
  [121439531096594251776, 774615851124259110912, 2196128381162456954880,
    3645712005961823110656, 3929336298483713365248, 2881422158737118989824,
    1464895530794672857584, 516406019660877579540, 124236949983064930754,
    19726936852565343792, 1953757377380240082, 110123541282313880,
    3033755225971274, 31157198897604, 69454098072, 9227463, 1, 0]

/- Split the length-17 reduction into one-step checkpoints. The vectors below
are certificate data, not assumptions: each equality checks one application
of the same recurrence in Lean’s stock kernel, starting from initialTable. -/
private def certifiedTable1 : CountTable 17 :=
  #v[
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem table1_certified : table 17 1 = certifiedTable1 := by
  decide +kernel


private def certifiedTable2 : CountTable 17 :=
  #v[
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[31, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[63, 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[127, 127, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[511, 511, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1023, 1023, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[2047, 2047, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[4095, 4095, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[8191, 8191, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[16383, 16383, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[32767, 32767, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[65535, 65535, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[131071, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem table2_certified : table 17 2 = certifiedTable2 := by
  change nextTable 1 (table 17 1) = _
  rw [table1_certified]
  decide +kernel


private def certifiedTable3 : CountTable 17 :=
  #v[
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 11, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[16, 51, 35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[61, 187, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[206, 623, 417, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[659, 1983, 1324, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[2052, 6163, 4111, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[6297, 18899, 12602, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[19162, 57495, 38333, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[58015, 174055, 116040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[175088, 525275, 350187, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[527333, 1582011, 1054678, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1586118, 4758367, 3172249, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[4766571, 14299727, 9533156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[14316124, 42948387, 28632263, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[42981169, 128943523, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[129009074, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem table3_certified : table 17 3 = certifiedTable3 := by
  change nextTable 2 (table 17 2) = _
  rw [table2_certified]
  decide +kernel


private def certifiedTable4 : CountTable 17 :=
  #v[
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 32, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 132, 278, 162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[125, 832, 1607, 900, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[671, 4191, 7851, 4331, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[3130, 19101, 35354, 19383, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[13686, 82746, 152380, 83320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[57867, 348470, 640265, 349662, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[240049, 1442913, 2648297, 1445433, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[984272, 5911147, 10843412, 5916537, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[4005728, 24046116, 44098098, 24057710, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[16221001, 97351164, 178506299, 97376136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[65461059, 392820291, 720233239, 392874007, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[263537526, 1581340649, 2899259006, 1581455883, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1059146842, 6355127742, 11651355032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[4251395927, 25508900914, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[17049614501, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem table4_certified : table 17 4 = certifiedTable4 := by
  change nextTable 3 (table 17 3) = _
  rw [table3_certified]
  decide +kernel


private def certifiedTable5 : CountTable 17 :=
  #v[
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 87, 55, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 770, 1372, 734, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 1860, 7741, 12080, 6074, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1296, 14855, 55775, 82835, 40619, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[9031, 95491, 344892, 501865, 243433, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[54062, 554452, 1970360, 2841182, 1371212, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[301321, 3050878, 10762535, 15451870, 7438892, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1616764, 16273525, 57202301, 81944645, 39399105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[8483739, 85143805, 298727950, 427434735, 205366851, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[43897162, 439878570, 1541752478, 2204566920, 1058795850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[225031373, 2253043568, 7892276433, 11280997724, 5416733486, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1146201720, 11470336979, 40166523419, 57400240935, 27557852775, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[5811635615, 58141950551, 203559771632, 290860200101, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[29369504006, 293774322800, 1028405954420, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[148057433617, 1480821141554, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[745014409460, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem table5_certified : table 17 5 = certifiedTable5 := by
  change nextTable 4 (table 17 4) = _
  rw [table4_certified]
  decide +kernel


private def certifiedTable6 : CountTable 17 :=
  #v[
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 231, 144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 3943, 6478, 3305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 18261, 61713, 85427, 40115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 30635, 211760, 622255, 804174, 364340, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[16807, 296556, 1829211, 5085187, 6378698, 2842973, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[144495, 2322419, 13698490, 37172325, 45984065, 20332306, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1059261, 16418627, 94972679, 254796059, 313019492, 137836746, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[7196785, 109802958, 629280682, 1678520505, 2054534971, 902688975, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[46921366, 710496805, 4052482425, 10775808705, 13162927029, 5776025310, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[298469810, 4501811032, 25610259320, 67979411923, 82941000680, 36368506855, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1868754246, 28125254406, 159762167401, 423631340957, 516506250593, 226380576877, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[11575659486, 173997658317, 987494580092, 2616839442091, 3189175642212, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[71163988305, 1068880946746, 6062953314751, 16060464658711, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[435108673361, 6532262620665, 37039947469710, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[2649546650987, 39765736634117, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[16084672638103, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem table6_certified : table 17 6 = certifiedTable6 := by
  change nextTable 5 (table 17 5) = _
  rw [table5_certified]
  decide +kernel


private def certifiedTable7 : CountTable 17 :=
  #v[
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 608, 377, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 19000, 29911, 14854, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 150529, 454746, 585152, 262674, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 456240, 2488860, 6333889, 7472393, 3201759, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 581208, 6027621, 28457816, 67385869, 76402580, 32011307, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[262144, 6614510, 60729452, 270149537, 619028970, 688434439, 285177920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[2685817, 61132009, 534288127, 2313495651, 5216669452, 5743957964, 2364942228, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[23343742, 510010851, 4359714928, 18629181666, 41654797375, 45616154241, 18717490713, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[187424831, 4020600646, 33995842005, 144251504010, 321047241527, 350487995400, 143529591693, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1440654260, 30626998104, 257463128592, 1088193625055, 2415365609136, 2632012765287, 1076563996458, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[10784798725, 228170075907, 1911796892255, 8061832438861, 17865132455086, 19445693913016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[79355384954, 1674275098309, 14001154326204, 58958720989240, 130522210317277, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[577026458315, 12154324671216, 101519101892285, 427121155168652, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[4160462276464, 87545328018234, 730668943734900, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[29811680012977, 626894483607293, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[212617289895286, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem table7_certified : table 17 7 = certifiedTable7 := by
  change nextTable 6 (table 17 6) = _
  rw [table6_certified]
  decide +kernel


private def certifiedTable8 : CountTable 17 :=
  #v[
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 1595, 987, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 88735, 136458, 66723, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 1132862, 3203856, 3935598, 1714075, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 5522705, 26326039, 61107630, 67714207, 27866151, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 12252309, 98192336, 394460807, 838654933, 884387204, 353671843, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 12517974, 182106659, 1258827549, 4695750878, 9574802069, 9846616653, 3878588742, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[4782969, 163802696, 2096820398, 13615889450, 49047303373, 97909991712, 99348074764, 38807297646, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[56953279, 1745815717, 21197250190, 133691425375, 473123391544, 933733924909, 940348452633, 365554881645, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[573181296, 16799713513, 199065737992, 1237097847200, 4336140699975, 8502327363472, 8525015766081, 3304570461159, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[5315900536, 152653593648, 1786683166216, 11014456774422, 38395151660342, 74997529936503, 74998259682808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[47115409394, 1339100021336, 15567895035324, 95528668847579, 331911411848300, 646807014473612, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[406129563438, 11477873172170, 132917934281064, 813346738941513, 2820220906365313, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[3437128296260, 96819467098074, 1118552359024667, 6832698309554684, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[28720393381372, 807390399873166, 9313865934313229, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[237787894342899, 6676194861139804, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1955331314060869, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem table8_certified : table 17 8 = certifiedTable8 := by
  change nextTable 7 (table 17 7) = _
  rw [table7_certified]
  decide +kernel


private def certifiedTable9 : CountTable 17 :=
  #v[
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 4179, 2584, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 407448, 618378, 299665, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 8090244, 21964560, 26176729, 11169551, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 59603874, 261202706, 569984651, 604276786, 241413672, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 204842420, 1409837436, 5091104977, 10031389381, 10026044474, 3868512745, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 355498640, 3932265092, 22816448466, 75458874169, 141332861368, 136940764133, 51839612894, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 302210240, 5878286870, 55936319174, 300961614907, 953381505900, 1738735232316, 1656106397006, 620146515258, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[100000000, 4470687045, 76148476767, 679102671900, 3522950937393, 10911046959486, 19607606495015, 18492649491663, 6880463900919, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1357947691, 53994730411, 869761519301, 7520523392171, 38278655602233, 117077640984085, 208600053144805, 195584198054625, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[15542515022, 588968803162, 9241577375994, 78637012919403, 396039002124819, 1202483991893489, 2131473191970040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[163633472397, 6063868043814, 93868641563224, 791628776949207, 3962204306514066, 11977056432897756, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1644077253612, 60231042998487, 925365957386273, 7763017986925109, 38707805600373388, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[16047570432111, 584160762469593, 8934888158867895, 74714040590154182, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[153651730490970, 5572057569241860, 84991516579907340, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1451475176300817, 52512896217521724, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[13577522396593080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem table9_certified : table 17 9 = certifiedTable9 := by
  change nextTable 8 (table 17 8) = _
  rw [table8_certified]
  decide +kernel


private def certifiedTable10 : CountTable 17 :=
  #v[
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 10944, 6765, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 1853259, 2791594, 1345783, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 55955328, 147999835, 172878381, 72743630, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 599673296, 2486536375, 5198994090, 5339336791, 2086809654, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 2996515200, 18689614573, 62679069339, 116848822649, 112155944201, 42088249098, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 7854652512, 73599435504, 379484866614, 1150900994242, 2022184626303, 1870638349460, 685970132417, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 11139957910, 162647846320, 1285178203037, 6069714237659, 17490813595928, 29759765299358, 26957880463925, 9752582627223, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 8090579205, 202975643277, 2543991136257, 18620864793285, 84164447605353, 235930953263816, 394143658885809, 352639680807396, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[2357947691, 133522590880, 2921723643085, 34255073756240, 241454907213575, 1065941274602763, 2941470407642120, 4860920682307555, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[35979939623, 1802482771365, 37208936539732, 422350547638130, 2917854672943002, 12709818045800118, 34746268789619344, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[461768200267, 21984204909987, 441365786231572, 4924813464987199, 33637641291394653, 145354116753436034, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[5443501606115, 253020387383341, 5006071720558726, 55318581846906364, 375270341229247284, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[61172279077505, 2808049090440219, 55100135884233414, 605342126818733920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[667240578463633, 30413362790529945, 593822622395968520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[7134015648520541, 323796913216248217, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[75208245957710405, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem table10_certified : table 17 10 = certifiedTable10 := by
  change nextTable 9 (table 17 9) = _
  rw [table9_certified]
  decide +kernel


private def certifiedTable11 : CountTable 17 :=
  #v[
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 28655, 17711, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 8384203, 12574710, 6043766, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 379234183, 986081002, 1136448123, 473645976, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 5764679495, 23019510875, 46698942691, 46863757546, 18019319531, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 40266745549, 234823617254, 746857167420, 1336190662928, 1243476934680, 456590052267, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 149557609488, 1255303262017, 5951895185655, 16925337593316, 28313262557047, 25250944006389, 9024724162044, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 314604729696, 3848190399061, 26768764796901, 114948534885566, 308193588442022, 496523743177796, 431933909146362, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 376050477312, 7007732210685, 72293076338841, 460734312760119, 1879608032858879, 4877328492451184, 7686927945505599, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 238007859840, 7488741274270, 119581297467490, 1141839592539890, 6960142044335012, 27603519310817340, 70273851610626885, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[61917364224, 4335386769560, 118581849585012, 1768515758105481, 16246221183676858, 96648285392343366, 377053239605501107, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1049152023349, 64697936823037, 1665945296194984, 24024599409983463, 216121766585453117, 1267682435367279214, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[14927296539806, 872653897900957, 21823358401181136, 309085813195938274, 2747022679584747075, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[194859211448875, 11105446456920710, 273438288914850462, 3832687029307763479, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[2422690498891236, 136232808717587370, 3324509543262352600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[29215360238532401, 1630267930852919487, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[345132480971591802, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem table11_certified : table 17 11 = certifiedTable11 := by
  change nextTable 10 (table 17 10) = _
  rw [table10_certified]
  decide +kernel


private def certifiedTable12 : CountTable 17 :=
  #v[
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75023, 46368, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 37813284, 56570861, 27141780, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 2536554546, 6521177433, 7447555270, 3083698200, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 53739079265, 209022711841, 414952486694, 409417921636, 155513747013, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 511012167518, 2841722399770, 8693446053044, 15078082378283, 13701187632302, 4945574329262, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 2584073747276, 20080451460236, 89525688114156, 242427277743933, 390291460597856, 338075172087569, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 7561489112533, 82060151124652, 520649079953333, 2080796849634940, 5273993185596151, 8134232772719868, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 13223629073757, 204562079278782, 1843487700971442, 10607128015941569, 39990792850601253, 97604075594800753, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 13629324645790, 315769400529970, 4119946297196725, 34024134481021952, 185988980940380227, 678454072193467235, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 7634564234264, 294580967164462, 5839134761270624, 70470759577390128, 556369626887277236, 2955213638623879270, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1792160394037, 152144861141604, 5088795310069593, 94084930071924057, 1091514394385850242, 8405033811034839477, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[33395827252815, 2487311592321323, 78177033039374569, 1396140097748037539, 15849480193124530928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[521852117708454, 36766813225043149, 1120945470581663692, 19644650052493741913, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[7474826180093546, 512736354630058266, 15378024772642404910, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[101900711386374149, 6890833634608418306, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1346569184445943831, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem table12_certified : table 17 12 = certifiedTable12 := by
  change nextTable 11 (table 17 11) = _
  rw [table11_certified]
  decide +kernel


private def certifiedTable13 : CountTable 17 :=
  #v[
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 196416, 121393, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170235782, 254312599, 121890101, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 16818648753, 42910907835, 48704631127, 20075817499, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 490400880896, 1872149237633, 3658655376999, 3564975287856, 1341807346859, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 6230229880468, 33471597531850, 99470705898702, 168490189830649, 150295031510826, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 41746052863794, 306757034067079, 1305796615006157, 3404876199616564, 5318337913077533, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 163224654003124, 1626451915196669, 9634017117596846, 36425576239980388, 88304199291392698, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 391628142955392, 5332030212983130, 43528199340488096, 231647925387484815, 820744203740896285, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 584298937725440, 11151204930516940, 126272203784533312, 935897077458682926, 4701297830501857549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 528483744845056, 14904834181722969, 239910171126587819, 2490025580658891946, 17534500131231701497, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 265265556681216, 12322940880152211, 296938604509119475, 4418623357914129608, 43827127628788154821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[56693912375296, 5741017745938319, 230616071346355227, 5177339041560976472, 74007717336264290657, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1152480295105231, 102043102803962503, 3845785163734182866, 83319370633997067081, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[19624602786552766, 1640548595637277788, 59910039816771725962, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[306083579571609105, 24882781766106763014, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[4540889035928775996, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem table13_certified : table 17 13 = certifiedTable13 := by
  change nextTable 12 (table 17 12) = _
  rw [table12_certified]
  decide +kernel


private def certifiedTable14 : CountTable 17 :=
  #v[
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 514227, 317811, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 765609193, 1142765323, 547391912, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 110866445975, 281410505426, 318060374204, 130697666000, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 4408246885878, 16603891008546, 32077244052971, 30967204768635, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 73795382100034, 386479343348945, 1123657340430608, 1869016875894561, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 642591013276913, 4529275185749727, 18609697507431856, 47112855432371274, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 3266217570132013, 30555752505623201, 171721143025393497, 621595723033230269, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 10325705385609774, 128176154418838781, 970930766125281308, 4861236182282451124, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 20910475737325260, 348838444782787732, 3557425237636714567, 24257704441583436442, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 27145443689998425, 626500804158326889, 8703375641187793104, 80661589497260080716, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 21847932498467475, 737180075321856112, 14348206016570205231, 182729596068400145239, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 9926490843672975, 546731799845050950, 15742343324095875825, 283128549157103449423, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1946195068359375, 231857052793761500, 11018647283993714379, 295292939534084316489, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[42864668012537311, 4451938513473177151, 198219641233034740786, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[790123450499246841, 77346089740154188675, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[13331873979742068517, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem table14_certified : table 17 14 = certifiedTable14 := by
  change nextTable 13 (table 17 13) = _
  rw [table13_certified]
  decide +kernel


private def certifiedTable15 : CountTable 17 :=
  #v[
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1346267, 832040, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3441135583, 5133788935, 2458262545, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 727938726098, 1841252023302, 2075042792728, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39199457667811, 146207314484495, 280076605740554, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 855701117264417, 4396518537993084, 12570687431306483, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 9543979953388356, 65177094536992872, 260547477701005096, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 61826221172894609, 551351071456758164, 2974205554569219668, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 250503461020514864, 2901368109436026033, 20738818298163372680, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 661200256012138072, 9995997468410648910, 94093159506509775015, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 1155115917858887424, 23166672105645956591, 288380712359385271417, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 1325100589583446912, 36380450005652657741, 608195609082251644829, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 959799303292876800, 38186354264807911981, 884044805434588272969, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 398074655562214400, 25658921110273051979, 870215719623181623979, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[72057594037927936, 9980882160496253130, 554041225792473355860, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[1709501546902968817, 205891808820074832529, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[33916980134418714110, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem table15_certified : table 17 15 = certifiedTable15 := by
  change nextTable 14 (table 17 14) = _
  rw [table14_certified]
  decide +kernel


private def certifiedTable16 : CountTable 17 :=
  #v[
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3524576, 2178309, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15461234485, 23059820889, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4766771470026, 12028268079560, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 345844296454040, 1280699886350944, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9765921987586452, 49452943578070928, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 137974862031562283, 919571889246198937, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 1122312680467021884, 9644636512576670456, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 5712335249176711290, 62725118616271332188, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 19113034638737178270, 268152320781738683940, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 43146150018227237047, 780044499568064289097, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 66143048094960669773, 1569951781378864107984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 67890052872200120237, 2186905985910623095118, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 44669156534244328779, 2069883074271600824432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 17032865904498388170, 1270598044581316200645, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[2862423051509815793, 456291227828127847504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[72778339220927383295, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem table16_certified : table 17 16 = certifiedTable16 := by
  change nextTable 15 (table 17 15) = _
  rw [table15_certified]
  decide +kernel


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem markedCounts17_eq : markedCounts 17 = markedRow17 := by
  change (List.ofFn fun k : Fin 18 => (nextTable 16 (table 17 16))[17-k.val][k.val]) = _
  rw [table16_certified]
  decide +kernel

/-- The exact coefficient row belongs to the literal parking-word enumerator. -/
theorem polynomial17_eq_row : polynomial 17 = polynomialOfList row17 := by
  rw [polynomial_eq_shifted, markedCounts17_eq]
  norm_num [markedRow17, row17, shiftedOfList, polynomialOfList, map_ofNat]
  ring

/-- The actual excedance polynomial for length 17 has a nonreal root. -/
theorem parking_excedance_counterexample :
    ∃ z : ℂ, ((polynomial 17).map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0 := by
  rw [polynomial17_eq_row]
  exact row17_nonreal_root

end AlexanderssonParkingExcedance

open Polynomial in
/-- The platform's enumerator is the original real polynomial, mapped into `ℂ`. -/
theorem p2m_excedancePolynomial_eq (n : ℕ) :
    Prove2MeAlexanderssonParkingExcedance.excedancePolynomial n =
      (AlexanderssonParkingExcedance.polynomial n).map Complex.ofRealHom := by
  classical
  unfold Prove2MeAlexanderssonParkingExcedance.excedancePolynomial AlexanderssonParkingExcedance.polynomial
  rw [Polynomial.map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : AlexanderssonParkingExcedance.IsParking w
  · have h' : Prove2MeAlexanderssonParkingExcedance.Parking w := h
    rw [if_pos h', if_pos h, Polynomial.map_pow, Polynomial.map_X]
    rfl
  · have h' : ¬ Prove2MeAlexanderssonParkingExcedance.Parking w := h
    rw [if_neg h', if_neg h]

theorem solution :
    ∃ z : ℂ, (Prove2MeAlexanderssonParkingExcedance.excedancePolynomial 17).eval z = 0 ∧ z.im ≠ 0 := by
  obtain ⟨z, hz, him⟩ := AlexanderssonParkingExcedance.parking_excedance_counterexample
  exact ⟨z, by rw [p2m_excedancePolynomial_eq]; exact hz, him⟩
