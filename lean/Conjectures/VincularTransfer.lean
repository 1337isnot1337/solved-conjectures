-- NSXSHINOBI with Codex, solved-conjectures #1268 (MIT).
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/babson-steingrimsson-integrality/Transfer.lean
-- Lean 4.35 port. Finite tests use only kernel reduction.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Conjectures.VincularCertificate

open Finset BigOperators

namespace VincularIntegrality

/-- A placement selects positions in increasing order. -/
structure Placement (n k : Nat) where
  atPos : Fin k → Fin n
  ordered : StrictMono atPos
  deriving DecidableEq

noncomputable instance (n k : Nat) : Fintype (Placement n k) :=
  Fintype.ofInjective Placement.atPos (by
    intro p q h
    cases p
    cases q
    cases h
    rfl)

def orderType {n k : Nat} (word : Fin n → Nat) (p : Placement n k) :
    Fin k → Fin k → Bool :=
  fun i j => decide (word (p.atPos i) < word (p.atPos j))

def adjacencies {n k : Nat} (p : Placement n k) (i : Fin (k-1)) : Prop :=
  (p.atPos ⟨i + 1, by omega⟩).val = (p.atPos ⟨i, by omega⟩).val + 1

/-- A Boolean comparison matrix and a set of required consecutive positions. -/
structure OpenPattern (k : Nat) where
  order : Fin k → Fin k → Bool
  mask : Finset (Fin (k-1))

def occurs {n k : Nat} (word : Fin n → Nat) (pat : OpenPattern k)
    (p : Placement n k) : Prop :=
  orderType word p = pat.order ∧ ∀ i ∈ pat.mask, adjacencies p i

noncomputable def count {n k : Nat} (word : Fin n → Nat) (pat : OpenPattern k) : Nat := by
  classical
  exact (univ.filter (occurs word pat)).card

def identityPlacement (k : Nat) : Placement k k := ⟨id, strictMono_id⟩

theorem count_pos_iff {n k : Nat} (word : Fin n → Nat) (pat : OpenPattern k) :
    0 < count word pat ↔ ∃ p, occurs word pat p := by
  classical
  unfold count
  rw [card_pos, Finset.nonempty_def]
  simp

theorem restrict_match {n k : Nat} (word : Fin n → Nat) (pat : OpenPattern k)
    (p : Placement n k) (hp : occurs word pat p) :
    occurs (word ∘ p.atPos) pat (identityPlacement k) := by
  refine ⟨hp.1, ?_⟩
  intro i hi
  rfl

/-- Every contributing occurrence of a summand in a nonnegative expression
    has positive statistic on its selected subword. -/
theorem restrict_positive (F : ∀ n, (Fin n → Nat) → Nat)
    (terms : List (Σ k, OpenPattern k))
    (hex : ∀ n (word : Fin n → Nat), Function.Injective word →
      F n word = (terms.map (fun t => count word t.2)).sum)
    {n : Nat} {word : Fin n → Nat} (hw : Function.Injective word)
    {t : Σ k, OpenPattern k} (ht : t ∈ terms)
    {p : Placement n t.1} (hp : occurs word t.2 p) :
    0 < F t.1 (word ∘ p.atPos) := by
  rw [hex _ _ (hw.comp p.ordered.injective)]
  have hz : 0 < count (word ∘ p.atPos) t.2 :=
    (count_pos_iff ..).mpr ⟨_, restrict_match word t.2 p hp⟩
  have hmem := List.mem_map_of_mem (f := fun t => count (word ∘ p.atPos) t.2) ht
  have hle := List.le_sum_of_mem hmem
  omega

/-- Each gap has a first and last letter, which may be the same position. -/
structure Core (n : Nat) where
  starts : Fin 4 → Fin (n+1)
  space0 : (starts 0).val + 7 ≤ (starts 1).val
  space1 : (starts 1).val + 7 ≤ (starts 2).val
  space2 : (starts 2).val + 7 ≤ (starts 3).val
  last : (starts 3).val + 5 ≤ n
  deriving DecidableEq

noncomputable instance (n : Nat) : Fintype (Core n) :=
  Fintype.ofInjective Core.starts (by
    intro a b h
    cases a
    cases b
    cases h
    rfl)

def leftSide (s : Fin 8) (g : Fin 3) : Bool := s.val / 2 ^ (2 - g.val) % 2 == 0

def leftFiller {n : Nat} (c : Core n) (g : Fin 3) : Fin n :=
  ⟨(c.starts ⟨g.val, by omega⟩).val + 6, by
    have := c.space0
    have := c.space1
    have := c.space2
    have := c.last
    fin_cases g <;>
      first
      | change (c.starts 0).val + 6 < n; omega
      | change (c.starts 1).val + 6 < n; omega
      | change (c.starts 2).val + 6 < n; omega⟩

def rightFiller {n : Nat} (c : Core n) (g : Fin 3) : Fin n :=
  ⟨(c.starts ⟨g.val + 1, by omega⟩).val - 1, by
    have := c.space0
    have := c.space1
    have := c.space2
    have := c.last
    fin_cases g <;> omega⟩

def threshold {n : Nat} (c : Core n) (g : Fin 3) : Fin n :=
  ⟨(c.starts ⟨g.val, by omega⟩).val + 4, by
    have := c.space0
    have := c.space1
    have := c.space2
    have := c.last
    fin_cases g <;>
      first
      | change (c.starts 0).val + 4 < n; omega
      | change (c.starts 1).val + 4 < n; omega
      | change (c.starts 2).val + 4 < n; omega⟩

private theorem sum_restrict_rows (cols : List Nat) (w : Fin 64)
    (h : ∀ c ∈ cols, c < 64) :
    evaluate (fun c => (cols.count c : Int)) w =
      (cols.filter (fun c => accepts c w)).length := by
  have hr : (row w).Nodup := List.nodup_range.filter _
  induction cols with
  | nil => simp [evaluate]
  | cons c cs ih =>
    have hc := h c (by simp)
    have ht : ∀ a ∈ cs, a < 64 := fun a ha => h a (by simp [ha])
    have hi := ih ht
    have hm : c ∈ row w ↔ accepts c w = true := by
      simp [row, hc]
    have hcount : ((row w).count c : Int) = if accepts c w then 1 else 0 := by
      by_cases hcw : accepts c w = true
      · simp [hcw, List.count_eq_one_of_mem hr (hm.mpr hcw)]
      · have hn : c ∉ row w := fun hmem => hcw (hm.mp hmem)
        simp [hcw, List.count_eq_zero_of_not_mem hn]
    have aux (xs : List Nat) :
        ((xs.map (fun a => ((c :: cs).count a : Int))).sum) =
        ((xs.map (fun a => (cs.count a : Int))).sum) + (xs.count c : Int) := by
      induction xs with
      | nil => simp
      | cons a as ih =>
        by_cases hab : a = c
        · subst a
          simp only [List.map_cons, List.sum_cons, List.count_cons_self, Nat.cast_add, Nat.cast_one]
          omega
        · simp only [List.map_cons, List.sum_cons]
          rw [ih]
          simp [hab, Ne.symm hab, Int.add_assoc]
    unfold evaluate at *
    rw [aux, hi, hcount]
    cases hcw : accepts c (w : Nat) <;> simp [hcw, add_comm]

/-- The arithmetic certificate rules out a multiset of cylinder indicators. -/
theorem no_multiset_decomposition (cols : List Nat) (h : ∀ c ∈ cols, c < 64)
    (he : ∀ w : Fin 64, (cols.filter (fun c => accepts c w)).length = target w) : False := by
  apply no_integer_decomposition (fun c => (cols.count c : Int))
  · intro c
    omega
  · intro w
    rw [sum_restrict_rows cols w h, he w]

/-- Transfer the certificate once the restriction of each possible summand
    to the tester words is expressed by a finite list of cylinders. -/
theorem no_pattern_decomposition_of_tests
    (F : ∀ n, (Fin n → Nat) → Nat)
    (tester : Fin 64 → Fin 29 → Nat)
    (htinj : ∀ w, Function.Injective (tester w))
    (htgt : ∀ w, F 29 (tester w) = target w)
    (restrict : ∀ (t : Σ k, OpenPattern k), t.1 ≤ 26 →
      (∀ w p, occurs (tester w) t.2 p → 0 < F t.1 (tester w ∘ p.atPos)) →
      ∃ cols : List Nat, (∀ c ∈ cols, c < 64) ∧
        ∀ w, count (tester w) t.2 = (cols.filter (fun c => accepts c w)).length) :
    ¬ ∃ terms : List (Σ k, OpenPattern k), (∀ t ∈ terms, t.1 ≤ 26) ∧
      ∀ n (word : Fin n → Nat), Function.Injective word →
        F n word = (terms.map (fun t => count word t.2)).sum := by
  rintro ⟨terms, hmax, hterms⟩
  have hex (ts : List (Σ k, OpenPattern k)) (hs : ∀ t ∈ ts, t ∈ terms) :
      ∃ cols : List Nat, (∀ c ∈ cols, c < 64) ∧
        ∀ w, (ts.map (fun t => count (tester w) t.2)).sum =
          (cols.filter (fun c => accepts c w)).length := by
    induction ts with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons t ts ih =>
      obtain ⟨head, hhead, ehe⟩ := restrict t (hmax t (hs t (by simp)))
        (fun w p hp => restrict_positive F terms hterms (htinj w) (hs t (by simp)) hp)
      obtain ⟨tail, htail, eta⟩ := ih (fun t ht => hs t (by simp [ht]))
      refine ⟨head ++ tail, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hhead c hc
        · exact htail c hc
      · intro w
        simp [ehe w, eta w]
  obtain ⟨cols, hcols, hval⟩ := hex terms (fun _ h => h)
  apply no_multiset_decomposition cols hcols
  intro w
  rw [← hval, ← hterms 29 (tester w) (htinj w), htgt]

end VincularIntegrality
