import Mathlib
import Definitions.Def_Prove2MeCircularUpperHalfAllDegrees

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/{CircularIndex*,CircularInsertion*,CircularDeleted*,CircularThreeBlock*,
CircularTableColoring,TomdifCircularIndex*}.lean (the closure of CircularIndexAllDegrees), curated
by OpenAI Codex and Cinna Davis; the earlier constructions are credited to @aadrianvv and the seven
exceptional graphs to tomdif (PR #647). The question is from J. Mazák and F. Zrubák
(arXiv:2603.08822), Section 8. Used under the MIT License:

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

Changes for Prove2Me: the modules merged into one file in dependency order (imports removed, each
module wrapped in its own `section`); `set_option autoImplicit false`; private declarations repeated
across modules renamed with a module suffix; version backports (`ite_eq_left/right` -> `if_pos/if_neg`,
local lemmas `Sym2.mk_fst_out_snd_out` and `SimpleGraph.ncard_neighborSet`, spaces after `<`/`≤`
before identifiers, `decide` run as `decide +kernel`). Modules and namespaces not needed for this
theorem are left out (CircularDeletedWitnesses, CircularTableRowBlocks, `insertion_at_six`, and every
deleted-edge witness except Witness10, Witness21, Witness27, Witness28). The certificate check was
restructured for speed: instead of `decide` on `ValidAt` and `countedDegree` at each vertex, each
stored table graph CircularInsertionDegree21, 25, 26, 27, ..., 59 is checked by one Boolean function
`tableOK` evaluated once with `decide +kernel`; the stored tables are unchanged. The section with
`tableOK` and its soundness lemmas `table_hyps_of_ok`, `table_exact_of_ok`, and four proofs
restructured with unchanged statements (`basePair_length_injective` through a new inductive
`BaseLen`; explicit case splits before `omega` in `internal_avoids_holes`, `cross_hole` and the
three-block `near_base_disjoint`), are taken from the Prove2Me port of the three-residue theorem.
New: the bridge namespace `AllDegreesBridge` (the platform's colourability and circle index are the
repository's) and the final theorem `solution`, which applies `CircularIndex.Insertion.every_degree`.
The file imports `Mathlib` and the platform definitions only.
-/

set_option autoImplicit false

-- ===== from sc/lean/Conjectures/CircularIndexBase.lean =====
section
/-!
# The base matchings for the upper-half circulant family

These definitions are the two base edge classes in Section 2.3 of
`results/circular-index-upper-half-circulants/PROOF.md`.  All bounds below
hold for every `g ≥ 2`; there is no finite parameter cutoff.

This module proves the arithmetic properties of the base classes.  Circular
edge coloring, its optimality, and vertex connectivity are separate obligations.
-/

/-- Backport (added in this port) of a newer Mathlib lemma. -/
theorem Sym2.mk_fst_out_snd_out {α : Type*} (e : Sym2 α) : s(e.out.1, e.out.2) = e :=
  Quot.out_eq e

/-- Backport (added in this port) of a newer Mathlib lemma. -/
theorem SimpleGraph.ncard_neighborSet {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : (G.neighborSet v).ncard = G.degree v := by
  rw [← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

namespace CircularIndex

def order (g : Nat) : Nat := 6 * g + 1

def BaseVertex (g ε x : Nat) : Prop :=
  x = ε ∨ (2 * g + 2 ≤ x ∧ x ≤ 4 * g)

def baseLeft (g ε j : Nat) : Nat :=
  if j = 0 then ε else 2 * g + 1 + j

def baseRight (g ε j : Nat) : Nat :=
  if j = 0 then (if ε = 0 then 4 * g else 3 * g + 1)
  else 4 * g + ε - j

def baseLength (g ε j : Nat) : Nat :=
  if j = 0 then (if ε = 0 then 2 * g + 1 else 3 * g)
  else 2 * g + ε - 1 - 2 * j

def AllowedLength (g s : Nat) : Prop :=
  (1 ≤ s ∧ s ≤ 2 * g - 2) ∨ s = 2 * g + 1 ∨ s = 3 * g

theorem baseLeft_mem (g ε j : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1) (hj : j < g) :
    BaseVertex g ε (baseLeft g ε j) := by
  simp only [BaseVertex, baseLeft]
  repeat' split <;> omega

theorem baseRight_mem (g ε j : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1) (hj : j < g) :
    BaseVertex g ε (baseRight g ε j) := by
  by_cases hj0 : j = 0 <;> by_cases he : ε = 0 <;>
    simp_all [BaseVertex, baseRight] <;> omega

theorem baseVertex_lt_order (g ε x : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1)
    (hx : BaseVertex g ε x) : x < order g := by
  simp only [BaseVertex, order] at *
  omega

theorem baseLeft_injective (g ε j k : Nat) (_hg : 2 ≤ g) (hε : ε ≤ 1)
    (hj : j < g) (hk : k < g) (h : baseLeft g ε j = baseLeft g ε k) : j = k := by
  by_cases hj0 : j = 0 <;> by_cases hk0 : k = 0 <;>
    simp_all [baseLeft] <;> omega

theorem baseRight_injective (g ε j k : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1)
    (hj : j < g) (hk : k < g) (h : baseRight g ε j = baseRight g ε k) : j = k := by
  by_cases hj0 : j = 0 <;> by_cases hk0 : k = 0 <;> by_cases he : ε = 0 <;>
    simp_all [baseRight] <;> omega

theorem baseLeft_ne_baseRight (g ε j k : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1)
    (hj : j < g) (hk : k < g) : baseLeft g ε j ≠ baseRight g ε k := by
  by_cases hj0 : j = 0 <;> by_cases hk0 : k = 0 <;> by_cases he : ε = 0 <;>
    simp_all [baseLeft, baseRight] <;> omega

theorem base_endpoints_distinct (g ε j : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1)
    (hj : j < g) : baseLeft g ε j ≠ baseRight g ε j :=
  baseLeft_ne_baseRight g ε j j hg hε hj hj

def baseEndpoint (g ε j : Nat) (side : Bool) : Nat :=
  if side then baseRight g ε j else baseLeft g ε j

theorem baseEndpoint_injective (g ε : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1) :
    Function.Injective (fun a : Fin g × Bool => baseEndpoint g ε a.1 a.2) := by
  rintro ⟨⟨j, hj⟩, side⟩ ⟨⟨k, hk⟩, side'⟩ h
  cases side <;> cases side' <;> simp only [baseEndpoint, Bool.false_eq_true,
    ↓reduceIte] at h
  · have he := baseLeft_injective g ε j k hg hε hj hk h
    simp only [Prod.mk.injEq, Fin.mk.injEq, and_true]
    exact he
  · exact False.elim (baseLeft_ne_baseRight g ε j k hg hε hj hk h)
  · exact False.elim (baseLeft_ne_baseRight g ε k j hg hε hk hj h.symm)
  · have he := baseRight_injective g ε j k hg hε hj hk h
    simp only [Prod.mk.injEq, Fin.mk.injEq, and_true]
    exact he

theorem baseLength_bounds (g ε j : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1)
    (hj : j < g) : 1 ≤ baseLength g ε j ∧ baseLength g ε j ≤ 3 * g := by
  by_cases hj0 : j = 0 <;> by_cases he : ε = 0 <;>
    simp_all [baseLength] <;> omega

theorem baseLength_allowed (g ε j : Nat) (hg : 2 ≤ g) (hε : ε ≤ 1)
    (hj : j < g) : AllowedLength g (baseLength g ε j) := by
  by_cases hj0 : j = 0 <;> by_cases he : ε = 0 <;>
    simp_all [baseLength, AllowedLength] <;> omega

theorem baseLength_injective (g ε η j k : Nat) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (hj : j < g) (hk : k < g)
    (h : baseLength g ε j = baseLength g η k) : ε = η ∧ j = k := by
  by_cases hj0 : j = 0 <;> by_cases hk0 : k = 0 <;>
    by_cases he : ε = 0 <;> by_cases ht : η = 0 <;>
    simp_all [baseLength] <;> omega

theorem baseLength_surjective (g s : Nat) (hg : 2 ≤ g) (hs : AllowedLength g s) :
    ∃ ε ≤ 1, ∃ j < g, baseLength g ε j = s := by
  rcases hs with hs | hs | hs
  · by_cases h : s % 2 = 0
    · refine ⟨1, by omega, g - s / 2, by omega, ?_⟩
      have hj : g - s / 2 ≠ 0 := by omega
      simp only [baseLength, hj, ↓reduceIte]
      omega
    · refine ⟨0, by omega, g - (s + 1) / 2, by omega, ?_⟩
      have hj : g - (s + 1) / 2 ≠ 0 := by omega
      simp only [baseLength, hj, ↓reduceIte]
      omega
  · refine ⟨0, by omega, 0, by omega, ?_⟩
    simp [baseLength, hs]
  · refine ⟨1, by omega, 0, by omega, ?_⟩
    simp [baseLength, hs]

theorem base_oriented_difference (g ε j : Nat) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hj : j < g) :
    baseLeft g ε j + baseLength g ε j = baseRight g ε j ∨
      baseRight g ε j + baseLength g ε j = baseLeft g ε j + order g := by
  by_cases hj0 : j = 0 <;> by_cases he : ε = 0 <;>
    simp_all [baseLeft, baseRight, baseLength, order] <;> omega

/-! The four disjointness checks C1--C4 of the written proof. -/

theorem baseVertex_shift_two_g (g ε η x y : Nat) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (hx : BaseVertex g ε x) (hy : BaseVertex g η y) :
    x ≠ (y + 2 * g) % order g := by
  have hylt : y + 2 * g < order g := by
    simp only [BaseVertex, order] at *
    omega
  rw [Nat.mod_eq_of_lt hylt]
  simp only [BaseVertex] at *
  omega

theorem baseVertex_shift_two_g_succ (g x y : Nat) (hg : 2 ≤ g)
    (hx : BaseVertex g 1 x) (hy : BaseVertex g 0 y) :
    x ≠ (y + (2 * g + 1)) % order g := by
  have hyle : y + (2 * g + 1) ≤ order g := by
    simp only [BaseVertex, order] at *
    omega
  rcases Nat.lt_or_eq_of_le hyle with hylt | hyeq
  · rw [Nat.mod_eq_of_lt hylt]
    simp only [BaseVertex] at *
    omega
  · rw [hyeq, Nat.mod_self]
    simp only [BaseVertex] at hx
    omega

theorem inverse_three_identity (g : Nat) : 3 * (4 * g + 1) = 2 * order g + 1 := by
  simp only [order]
  omega

theorem inverse_three (g : Nat) (hg : 2 ≤ g) :
    (3 * (4 * g + 1)) % (2 * order g) = 1 := by
  rw [inverse_three_identity]
  have h : 1 < 2 * order g := by simp only [order]; omega
  simp only [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt h]

theorem order_odd (g : Nat) : order g % 2 = 1 := by
  simp only [order]
  omega

theorem order_not_dvd_three (g : Nat) : order g % 3 = 1 := by
  simp only [order]
  omega

end CircularIndex
end

-- ===== from sc/lean/Conjectures/CircularInsertionBasePairs.lean =====
section
/-! The two base matchings for the one- and two-block insertion families, for every g ≥ 7. -/

namespace CircularIndex.Insertion

/-- The endpoints are listed in increasing order. The third index numbers the
g edges in each of the matchings from Section 3 of the construction. -/
inductive BasePair (g : Nat) : Nat → Nat → Nat → Nat → Prop where
  | firstZero : BasePair g 0 0 0 (3*g+2)
  | firstOne : BasePair g 0 1 1 (3*g+1)
  | firstNest (i : Nat) (hi : 1 ≤ i) (hi' : i+2 ≤ g) :
      BasePair g 0 (i+1) (3*g+1-i) (3*g+2+i)
  | secondZero : BasePair g 1 0 2 (3*g)
  | oddOne (hg : g%2 = 1) : BasePair g 1 1 1 (4*g-1)
  | oddEvenNest (hg : g%2 = 1) (i : Nat) (hi : i ≤ (g-3)/2) :
      BasePair g 1 (2+i) (2*g+4+2*i) (4*g-2*i)
  | oddOddNest (hg : g%2 = 1) (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ (g-3)/2) :
      BasePair g 1 ((g-3)/2+2+i) (3*g-2*i) (3*g+2*i)
  | evenOne (hg : g%2 = 0) : BasePair g 1 1 1 (2*g+5)
  | evenTwo (hg : g%2 = 0) : BasePair g 1 2 (2*g+3) (4*g-1)
  | evenOddNest (hg : g%2 = 0) (i : Nat) (hi : 2 ≤ i) (hi' : i+1 ≤ g/2) :
      BasePair g 1 (i+1) (2*g+3+2*i) (4*g+1-2*i)
  | evenSpecialTwo (hg : g%4 = 2) : BasePair g 1 (g/2+1) (2*g+4) (4*g-2)
  | evenSpecialZero (hg : g%4 = 0) : BasePair g 1 (g/2+1) (2*g+6) (4*g)
  | evenFirstNest (hg : g%2 = 0) (i : Nat) (hi : 1 ≤ i) (hi' : i+1 ≤ g/4) :
      BasePair g 1 (g/2+1+i) (3*g-4*i) (3*g+4*i)
  | evenSecondNest (hg : g%2 = 0) (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ (g-2)/4) :
      BasePair g 1 (g/2+g/4+i) (3*g+6-4*i) (3*g+2+4*i)

theorem basePair_exists {g ε j : Nat} (hg : 7 ≤ g) (hε : ε < 2) (hj : j < g) :
    ∃ a b, BasePair g ε j a b := by
  rcases (show ε=0 ∨ ε=1 by omega) with rfl | rfl
  · match j with
    | 0 => exact ⟨_,_,.firstZero⟩
    | 1 => exact ⟨_,_,.firstOne⟩
    | k+2 => exact ⟨_,_,.firstNest (k+1) (by omega) (by omega)⟩
  · by_cases hz : j=0
    · subst j; exact ⟨_,_,.secondZero⟩
    by_cases hp : g%2=1
    · by_cases h1 : j=1
      · subst j; exact ⟨_,_,.oddOne hp⟩
      by_cases h : j≤(g-3)/2+2
      · have e : j=2+(j-2) := by omega
        rw [e]
        exact ⟨_,_,.oddEvenNest hp _ (by omega)⟩
      · have e : j=(g-3)/2+2+(j-((g-3)/2+2)) := by omega
        rw [e]
        exact ⟨_,_,.oddOddNest hp _ (by omega) (by omega)⟩
    · have he : g%2=0 := by omega
      by_cases h1 : j=1
      · subst j; exact ⟨_,_,.evenOne he⟩
      by_cases h2 : j=2
      · subst j; exact ⟨_,_,.evenTwo he⟩
      by_cases h : j ≤ g/2
      · have e : j=j-1+1 := by omega
        rw [e]
        exact ⟨_,_,.evenOddNest he _ (by omega) (by omega)⟩
      by_cases h' : j = g/2+1
      · subst j
        rcases (show g%4=0 ∨ g%4=2 by omega) with h4|h4
        · exact ⟨_,_,.evenSpecialZero h4⟩
        · exact ⟨_,_,.evenSpecialTwo h4⟩
      by_cases h'' : j ≤ g/2+g/4
      · have e : j=g/2+1+(j-(g/2+1)) := by omega
        rw [e]
        exact ⟨_,_,.evenFirstNest he _ (by omega) (by omega)⟩
      · have e : j=g/2+g/4+(j-(g/2+g/4)) := by omega
        rw [e]
        exact ⟨_,_,.evenSecondNest he _ (by omega) (by omega)⟩

/-- The supports of the base classes are contained in the stated two exceptions
and the common interval. The disjointness proofs use only this inclusion. -/
def Support (g ε v : Nat) : Prop := v = ε ∨ v = ε+1 ∨ (2*g+3 ≤ v ∧ v ≤ 4*g)

theorem basePair_bounds {g ε j a b : Nat} (hg : 7 ≤ g) (h : BasePair g ε j a b) :
    a < b ∧ b < 6*g+1 ∧ Support g ε a ∧ Support g ε b := by
  unfold Support
  cases h <;> omega

def cyclicLength (n a b : Nat) : Nat := min (b-a) (n-(b-a))

theorem basePair_length_range {g ε j a b : Nat} (hg : 7 ≤ g) (h : BasePair g ε j a b) :
    2 ≤ cyclicLength (6*g+1) a b ∧ cyclicLength (6*g+1) a b ≤ 3*g := by
  unfold cyclicLength
  cases h <;> omega

end CircularIndex.Insertion
end

-- ===== from sc/lean/Conjectures/CircularInsertionBaseUnique.lean =====
section
/-! The formulas determine each labelled base edge uniquely. -/

namespace CircularIndex.Insertion

set_option maxHeartbeats 4000000 in
theorem basePair_unique {g ε η i j a b c d : Nat} (hg : 7≤ g)
    (h : BasePair g ε i a b) (k : BasePair g η j c d) (he : ε=η) (hi : i=j) :
    a=c ∧ b=d := by
  cases h <;> cases k <;> omega

end CircularIndex.Insertion
end

-- ===== from sc/lean/Conjectures/CircularInsertionBaseDisjoint.lean =====
section
/-! Distinct positions of one base class have disjoint endpoints, and base
edges in both classes can be recovered uniquely from their cyclic lengths. -/

namespace CircularIndex.Insertion

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem basePair_matching {g ε i j a b c d : Nat} (hg : 7 ≤ g)
    (h : BasePair g ε i a b) (k : BasePair g ε j c d)
    (hv : a=c ∨ a=d ∨ b=c ∨ b=d) : i=j := by
  cases h <;> cases k <;> omega

/-- The cyclic length of each base pair, indexed like `BasePair`. -/
inductive BaseLen (g ℓ : ℕ) : ℕ → ℕ → Prop where
  | firstZero (h : ℓ = 3*g-1) : BaseLen g ℓ 0 0
  | firstOne (h : ℓ = 3*g) : BaseLen g ℓ 0 1
  | firstNest (i : ℕ) (hi : 1 ≤ i) (hi' : i+2 ≤ g) (h : ℓ = 2*i+1) : BaseLen g ℓ 0 (i+1)
  | secondZero (h : ℓ = 3*g-2) : BaseLen g ℓ 1 0
  | oddOne (hg : g%2 = 1) (h : ℓ = 2*g+3) : BaseLen g ℓ 1 1
  | oddEvenNest (hg : g%2 = 1) (i : ℕ) (hi : i ≤ (g-3)/2) (h : ℓ = 2*g-4-4*i) :
      BaseLen g ℓ 1 (2+i)
  | oddOddNest (hg : g%2 = 1) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ (g-3)/2) (h : ℓ = 4*i) :
      BaseLen g ℓ 1 ((g-3)/2+2+i)
  | evenOne (hg : g%2 = 0) (h : ℓ = 2*g+4) : BaseLen g ℓ 1 1
  | evenTwo (hg : g%2 = 0) (h : ℓ = 2*g-4) : BaseLen g ℓ 1 2
  | evenOddNest (hg : g%2 = 0) (i : ℕ) (hi : 2 ≤ i) (hi' : i+1 ≤ g/2) (h : ℓ = 2*g-2-4*i) :
      BaseLen g ℓ 1 (i+1)
  | evenSpecialTwo (hg : g%4 = 2) (h : ℓ = 2*g-6) : BaseLen g ℓ 1 (g/2+1)
  | evenSpecialZero (hg : g%4 = 0) (h : ℓ = 2*g-6) : BaseLen g ℓ 1 (g/2+1)
  | evenFirstNest (hg : g%2 = 0) (i : ℕ) (hi : 1 ≤ i) (hi' : i+1 ≤ g/4) (h : ℓ = 8*i) :
      BaseLen g ℓ 1 (g/2+1+i)
  | evenSecondNest (hg : g%2 = 0) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ (g-2)/4) (h : ℓ = 8*i-4) :
      BaseLen g ℓ 1 (g/2+g/4+i)

theorem baseLen_of_basePair {g ε i a b : ℕ} (hg : 7 ≤ g) (h : BasePair g ε i a b) :
    BaseLen g (cyclicLength (6*g+1) a b) ε i := by
  unfold cyclicLength
  cases h
  · exact .firstZero (by omega)
  · exact .firstOne (by omega)
  · exact .firstNest _ ‹_› ‹_› (by omega)
  · exact .secondZero (by omega)
  · exact .oddOne ‹_› (by omega)
  · exact .oddEvenNest ‹_› _ ‹_› (by omega)
  · exact .oddOddNest ‹_› _ ‹_› ‹_› (by omega)
  · exact .evenOne ‹_› (by omega)
  · exact .evenTwo ‹_› (by omega)
  · exact .evenOddNest ‹_› _ ‹_› ‹_› (by omega)
  · exact .evenSpecialTwo ‹_› (by omega)
  · exact .evenSpecialZero ‹_› (by omega)
  · exact .evenFirstNest ‹_› _ ‹_› ‹_› (by omega)
  · exact .evenSecondNest ‹_› _ ‹_› ‹_› (by omega)

theorem baseLen_injective {g ℓ ε η i j : ℕ} (hg : 7 ≤ g)
    (h : BaseLen g ℓ ε i) (k : BaseLen g ℓ η j) : ε=η ∧ i=j := by
  cases h <;> cases k <;> omega

theorem basePair_length_injective {g ε η i j a b c d : Nat} (hg : 7 ≤ g)
    (h : BasePair g ε i a b) (k : BasePair g η j c d)
    (he : cyclicLength (6*g+1) a b = cyclicLength (6*g+1) c d) : ε=η ∧ i=j :=
  baseLen_injective hg (baseLen_of_basePair hg h) (he ▸ baseLen_of_basePair hg k)



end CircularIndex.Insertion
end

-- ===== from sc/lean/Conjectures/CircularInsertionRotations.lean =====
section
/-! Rotation indices and circular distances in the base colouring. -/

namespace CircularIndex.Insertion

def vertexCount (g : Nat) := 6*g+1

def rotate (n v shift : Nat) := if v+shift< n then v+shift else v+shift-n

theorem rotate_lt {n v s : Nat} (hv : v< n) (hs : s< n) : rotate n v s< n := by
  unfold rotate
  split <;> omega

theorem rotate_left_inj {n a b s : Nat} (ha : a< n) (hb : b< n) (_hs : s< n)
    (h : rotate n a s = rotate n b s) : a=b := by
  unfold rotate at h
  split at h <;> split at h <;> omega

theorem rotate_right_inj {n a s t : Nat} (_ha : a< n) (hs : s< n) (ht : t< n)
    (h : rotate n a s = rotate n a t) : s=t := by
  unfold rotate at h
  split at h <;> split at h <;> omega

def distance (n x y : Nat) := cyclicLength n (min x y) (max x y)

theorem distance_swap (n x y : Nat) : distance n x y = distance n y x := by
  simp only [distance,Nat.min_comm,Nat.max_comm]

theorem rotated_distance {n a b s : Nat} (hab : a< b) (hb : b< n) (hs : s< n) :
    distance n (rotate n a s) (rotate n b s) = cyclicLength n a b := by
  unfold distance rotate cyclicLength
  split <;> split <;> omega

theorem rotate_pair_inj {g a b s t : Nat} (hab : a< b) (hb : b< vertexCount g)
    (hs : s< vertexCount g) (ht : t< vertexCount g)
    (h : (rotate (vertexCount g) a s = rotate (vertexCount g) a t ∧
          rotate (vertexCount g) b s = rotate (vertexCount g) b t) ∨
         (rotate (vertexCount g) a s = rotate (vertexCount g) b t ∧
          rotate (vertexCount g) b s = rotate (vertexCount g) a t)) : s=t := by
  rcases h with h | ⟨h₁,h₂⟩
  · exact rotate_right_inj (by omega) hs ht h.1
  · unfold vertexCount rotate at *
    split at h₁ <;> split at h₁ <;> split at h₂ <;> split at h₂ <;> omega

/-- Colours repeat in blocks of six. The classes are translates of the two
base matchings by the six shifts in Section 4. -/
def baseShift (g c : Nat) : Nat :=
  c/6 + (if c%6=0 ∨ c%6=3 then 0 else if c%6=1 then 2*g
         else if c%6=4 then 2*g+1 else 4*g+1)

theorem baseShift_lt {g c : Nat} (hc : c < 2*vertexCount g) :
    baseShift g c < vertexCount g := by
  unfold baseShift vertexCount at *
  split_ifs <;> omega

theorem baseShift_inj {g c d : Nat} (hc : c < 2*vertexCount g)
    (hd : d < 2*vertexCount g) (he : c%2=d%2) (hs : baseShift g c = baseShift g d) : c=d := by
  unfold baseShift vertexCount at *
  split_ifs at hs <;> omega

def NearBase (g c d : Nat) : Prop :=
  d=c+1 ∨ d=c+2 ∨ d+2*vertexCount g=c+1 ∨ d+2*vertexCount g=c+2

theorem rotate_eq_offset {n a b s t : Nat} (h : rotate n a s = rotate n b t) :
    a+s=b+t ∨ a+s+n=b+t ∨ a+s=b+t+n := by
  unfold rotate at h
  split at h <;> split at h <;> omega

set_option maxHeartbeats 3000000 in
theorem near_base_disjoint {g c d x y : Nat} (hg : 7 ≤ g) (hc : c<2*vertexCount g)
    (hn : NearBase g c d)
    (hx : Support g (c%2) x) (hy : Support g (d%2) y) :
    rotate (vertexCount g) x (baseShift g c) ≠ rotate (vertexCount g) y (baseShift g d) := by
  intro heq
  have h := rotate_eq_offset heq
  clear heq
  unfold NearBase vertexCount at hn
  unfold vertexCount at hc h
  unfold Support at hx hy
  rcases hn with h₁ | h₂ | h₁ | h₂
  · have hv : c%6=0 ∨ c%6=1 ∨ c%6=2 ∨ c%6=3 ∨ c%6=4 ∨ c%6=5 := by omega
    rcases hv with hv|hv|hv|hv|hv|hv
    · have hw : d%6=1 := by omega
      have hk : d/6=c/6 := by omega
      have hv₂ : c%2=0 := by omega
      have hw₂ : d%2=1 := by omega
      rw [hv₂] at hx
      rw [hw₂] at hy
      norm_num [baseShift,hv,hw,hk] at h
      omega
    · have hw : d%6=2 := by omega
      have hk : d/6=c/6 := by omega
      have hv₂ : c%2=1 := by omega
      have hw₂ : d%2=0 := by omega
      rw [hv₂] at hx
      rw [hw₂] at hy
      norm_num [baseShift,hv,hw,hk] at h
      omega
    · have hw : d%6=3 := by omega
      have hk : d/6=c/6 := by omega
      have hv₂ : c%2=0 := by omega
      have hw₂ : d%2=1 := by omega
      rw [hv₂] at hx
      rw [hw₂] at hy
      norm_num [baseShift,hv,hw,hk] at h
      omega
    · have hw : d%6=4 := by omega
      have hk : d/6=c/6 := by omega
      have hv₂ : c%2=1 := by omega
      have hw₂ : d%2=0 := by omega
      rw [hv₂] at hx
      rw [hw₂] at hy
      norm_num [baseShift,hv,hw,hk] at h
      omega
    · have hw : d%6=5 := by omega
      have hk : d/6=c/6 := by omega
      have hv₂ : c%2=0 := by omega
      have hw₂ : d%2=1 := by omega
      rw [hv₂] at hx
      rw [hw₂] at hy
      norm_num [baseShift,hv,hw,hk] at h
      omega
    · have hw : d%6=0 := by omega
      have hk : d/6=c/6+1 := by omega
      have hv₂ : c%2=1 := by omega
      have hw₂ : d%2=0 := by omega
      rw [hv₂] at hx
      rw [hw₂] at hy
      norm_num [baseShift,hv,hw,hk] at h
      omega
  · have hv : c%6=0 ∨ c%6=1 ∨ c%6=2 ∨ c%6=3 ∨ c%6=4 ∨ c%6=5 := by omega
    rcases hv with hv|hv|hv|hv|hv|hv
    · have hw : d%6=2 := by omega
      have hk : d/6=c/6 := by omega
      have hv₂ : c%2=0 := by omega
      have hw₂ : d%2=0 := by omega
      rw [hv₂] at hx
      rw [hw₂] at hy
      norm_num [baseShift,hv,hw,hk] at h
      omega
    · have hw : d%6=3 := by omega
      have hk : d/6=c/6 := by omega
      have hv₂ : c%2=1 := by omega
      have hw₂ : d%2=1 := by omega
      rw [hv₂] at hx
      rw [hw₂] at hy
      norm_num [baseShift,hv,hw,hk] at h
      omega
    · have hw : d%6=4 := by omega
      have hk : d/6=c/6 := by omega
      have hv₂ : c%2=0 := by omega
      have hw₂ : d%2=0 := by omega
      rw [hv₂] at hx
      rw [hw₂] at hy
      norm_num [baseShift,hv,hw,hk] at h
      omega
    · have hw : d%6=5 := by omega
      have hk : d/6=c/6 := by omega
      have hv₂ : c%2=1 := by omega
      have hw₂ : d%2=1 := by omega
      rw [hv₂] at hx
      rw [hw₂] at hy
      norm_num [baseShift,hv,hw,hk] at h
      omega
    · have hw : d%6=0 := by omega
      have hk : d/6=c/6+1 := by omega
      have hv₂ : c%2=0 := by omega
      have hw₂ : d%2=0 := by omega
      rw [hv₂] at hx
      rw [hw₂] at hy
      norm_num [baseShift,hv,hw,hk] at h
      omega
    · have hw : d%6=1 := by omega
      have hk : d/6=c/6+1 := by omega
      have hv₂ : c%2=1 := by omega
      have hw₂ : d%2=1 := by omega
      rw [hv₂] at hx
      rw [hw₂] at hy
      norm_num [baseShift,hv,hw,hk] at h
      omega
  · have hv : c%6=1 := by omega
    have hw : d%6=0 := by omega
    have hk : d/6=0 := by omega
    have hv₂ : c%2=1 := by omega
    have hw₂ : d%2=0 := by omega
    rw [hv₂] at hx
    rw [hw₂] at hy
    have hk₀ : c/6=2*g := by omega
    norm_num [baseShift,hv,hw,hk,hk₀] at h
    omega
  · rcases (show d=0 ∨ d=1 by omega) with hd₀|hd₀
    · have hv : c%6=0 := by omega
      have hw : d%6=0 := by omega
      have hk : d/6=0 := by omega
      have hv₂ : c%2=0 := by omega
      have hw₂ : d%2=0 := by omega
      rw [hv₂] at hx
      rw [hw₂] at hy
      have hk₀ : c/6=2*g := by omega
      norm_num [baseShift,hv,hw,hk,hk₀] at h
      omega
    · have hv : c%6=1 := by omega
      have hw : d%6=1 := by omega
      have hk : d/6=0 := by omega
      have hv₂ : c%2=1 := by omega
      have hw₂ : d%2=1 := by omega
      rw [hv₂] at hx
      rw [hw₂] at hy
      have hk₀ : c/6=2*g := by omega
      norm_num [baseShift,hv,hw,hk,hk₀] at h
      omega

end CircularIndex.Insertion
end

-- ===== from sc/lean/Conjectures/CircularInsertionPositions.lean =====
section
/-! Locations of the inserted matching classes in the cyclic colour order. -/

namespace CircularIndex.Insertion

def classCount (g blocks : Nat) := 2*vertexCount g+3*blocks

/-- The first three positions form the first inserted block. In the two-block
schedule, positions 9, 10 and 11 give the translate of the first block. -/
def added (blocks c : Nat) : Prop := c<3 ∨ (blocks=2 ∧ 9≤ c ∧ c<12)

instance (blocks c : Nat) : Decidable (added blocks c) := by unfold added; infer_instance

/-- The original class with the same allowed vertices as the scheduled class. -/
def reference (blocks c : Nat) :=
  if c<3 then c else if blocks=2 ∧ 12≤ c then c-6 else c-3

theorem reference_lt {g blocks c : Nat} (hg : 7≤ g) (hb : blocks=1 ∨ blocks=2)
    (hc : c< classCount g blocks) : reference blocks c < 2*vertexCount g := by
  unfold reference classCount vertexCount at *
  split_ifs <;> omega

theorem original_position_inj {blocks c d : Nat} (hc : ¬added blocks c)
    (hd : ¬added blocks d) (h : reference blocks c = reference blocks d) : c=d := by
  unfold added at hc hd
  unfold reference at h
  split_ifs at h <;> omega

def Near (p c d : Nat) : Prop := d=c+1 ∨ d=c+2 ∨ d+p=c+1 ∨ d+p=c+2

theorem near_reference {g blocks c d : Nat} (hg : 7≤ g) (hb : blocks=1 ∨ blocks=2)
    (hc : c< classCount g blocks) (hd : d< classCount g blocks)
    (hn : Near (classCount g blocks) c d) :
    NearBase g (reference blocks c) (reference blocks d) ∨
    NearBase g (reference blocks d) (reference blocks c) := by
  unfold Near NearBase reference classCount vertexCount at *
  split_ifs <;> omega

def parallelStart (g ε j : Nat) := if j=0 then ε else 2*g+1+2*j

theorem parallel_support {g ε j : Nat} (hg : 7≤ g) (hε : ε<2) (hj : j< g) :
    Support g ε (parallelStart g ε j) ∧ Support g ε (parallelStart g ε j+1) ∧
    parallelStart g ε j+1 < vertexCount g := by
  unfold Support parallelStart vertexCount
  split <;> omega

theorem parallel_matching {g ε i j : Nat} (hε : ε<2)
    (h : parallelStart g ε i=parallelStart g ε j ∨
         parallelStart g ε i=parallelStart g ε j+1 ∨
         parallelStart g ε i+1=parallelStart g ε j ∨
         parallelStart g ε i+1=parallelStart g ε j+1) : i=j := by
  unfold parallelStart at h
  split_ifs at h <;> omega

def firstBlockStart (g r j : Nat) :=
  if r=0 then (if j=0 then 0 else 2*g+1+2*j)
  else if r=1 then (if j=0 then 2*g+1 else 4*g+1+2*j)
  else (if j=0 then 4*g+1 else 1+2*j)

/-- Explicit starting point of each oriented unit edge in either block. -/
theorem added_start {g blocks c j : Nat} (hg : 7≤ g) (hj : j< g) (ha : added blocks c) :
    rotate (vertexCount g) (parallelStart g (reference blocks c%2) j)
        (baseShift g (reference blocks c)) =
      firstBlockStart g (if c<3 then c else c-9) j + (if c<3 then 0 else 1) := by
  unfold added at ha
  rcases ha with h|⟨rfl,hl,hu⟩
  · have h' : c=0 ∨ c=1 ∨ c=2 := by omega
    rcases h' with rfl|rfl|rfl <;>
      norm_num [reference,baseShift,parallelStart,firstBlockStart,rotate,vertexCount] <;>
      split_ifs <;> omega
  · have h' : c=9 ∨ c=10 ∨ c=11 := by omega
    rcases h' with rfl|rfl|rfl <;>
      norm_num [reference,baseShift,parallelStart,firstBlockStart,rotate,vertexCount] <;>
      split_ifs <;> omega

theorem firstBlock_inj {g r s i j u v : Nat} (hg : 7≤ g) (hr : r<3) (hs : s<3)
    (hi : i< g) (hj : j< g) (hu : u<2) (hv : v<2)
    (he : firstBlockStart g r i+u=firstBlockStart g s j+v) : r=s ∧ i=j ∧ u=v := by
  unfold firstBlockStart at he
  split_ifs at he <;> omega

theorem added_start_inj {g blocks c d i j : Nat} (hg : 7≤ g) (hi : i< g) (hj : j< g)
    (hc : added blocks c) (hd : added blocks d)
    (he : rotate (vertexCount g) (parallelStart g (reference blocks c%2) i) (baseShift g (reference blocks c)) =
          rotate (vertexCount g) (parallelStart g (reference blocks d%2) j) (baseShift g (reference blocks d))) :
    c=d ∧ i=j := by
  rw [added_start hg hi hc,added_start hg hj hd] at he
  obtain ⟨hr,hij,hu⟩ := firstBlock_inj hg (by unfold added at hc; split <;> omega)
    (by unfold added at hd; split <;> omega) hi hj (by split <;> omega) (by split <;> omega) he
  unfold added at hc hd
  split_ifs at hr hu <;> omega

end CircularIndex.Insertion
end

-- ===== from sc/lean/Conjectures/CircularInsertionEdges.lean =====
section
/-! Raw and rotated endpoints of the actual matching classes. -/

namespace CircularIndex.Insertion

noncomputable def chosenPair (g ε j : Nat) : Nat × Nat :=
  Classical.epsilon (fun z : Nat × Nat => BasePair g ε j z.1 z.2)

theorem chosenPair_spec {g ε j : Nat} (hg : 7≤ g) (hε : ε<2) (hj : j< g) :
    BasePair g ε j (chosenPair g ε j).1 (chosenPair g ε j).2 := by
  apply Classical.epsilon_spec (p := fun z : Nat × Nat => BasePair g ε j z.1 z.2)
  obtain ⟨a,b,h⟩ := basePair_exists hg hε hj
  exact ⟨(a,b),h⟩

def kind (blocks c : Nat) := reference blocks c%2

noncomputable def rawPair (g blocks c j : Nat) : Nat × Nat :=
  if added blocks c then
    let a := parallelStart g (kind blocks c) j
    (a,a+1)
  else chosenPair g (kind blocks c) j

theorem rawPair_spec {g blocks c j : Nat} (hg : 7≤ g) (hj : j< g) :
    let z := rawPair g blocks c j
    z.1< z.2 ∧ z.2< vertexCount g ∧ Support g (kind blocks c) z.1 ∧
      Support g (kind blocks c) z.2 := by
  dsimp only
  have he : kind blocks c < 2 := Nat.mod_lt _ (by decide +kernel)
  by_cases h : added blocks c
  · rw [rawPair,if_pos h]
    obtain ⟨ha,hb,hn⟩ := parallel_support hg he hj
    exact ⟨Nat.lt_succ_self _,hn,ha,hb⟩
  · rw [rawPair,if_neg h]
    exact basePair_bounds hg (chosenPair_spec hg he hj)

def SameEnds (a b c d : Nat) : Prop := (a=c ∧ b=d) ∨ (a=d ∧ b=c)

theorem same_distance {n a b c d : Nat} (h : SameEnds a b c d) :
    distance n a b = distance n c d := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact distance_swap ..

theorem unit_start {n a b s t : Nat} (hn : 2< n) (ha : a+1< n) (_hb : b+1< n)
    (hs : s< n) (_ht : t< n)
    (h : SameEnds (rotate n a s) (rotate n (a+1) s) (rotate n b t) (rotate n (b+1) t)) :
    rotate n a s = rotate n b t := by
  rcases h with h | ⟨h₁,h₂⟩
  · exact h.1
  · unfold rotate at h₁ h₂
    split_ifs at h₁ h₂ <;> omega

noncomputable def rotatedPair (g blocks c j : Nat) : Nat × Nat :=
  let z := rawPair g blocks c j
  let t := baseShift g (reference blocks c)
  (rotate (vertexCount g) z.1 t,rotate (vertexCount g) z.2 t)

theorem rotatedPair_bounds {g blocks c j : Nat} (hg : 7≤ g) (hb : blocks=1 ∨ blocks=2)
    (hc : c< classCount g blocks) (hj : j< g) :
    let z := rotatedPair g blocks c j
    z.1< vertexCount g ∧ z.2< vertexCount g ∧ z.1≠z.2 := by
  obtain ⟨hab,hr,_,_⟩ := rawPair_spec (blocks := blocks) (c := c) hg hj
  have hs := baseShift_lt (reference_lt hg hb hc)
  exact ⟨rotate_lt (hab.trans hr) hs,rotate_lt hr hs,
    fun h => hab.ne (rotate_left_inj (hab.trans hr) hr hs h)⟩

theorem rotatedPair_distance {g blocks c j : Nat} (hg : 7≤ g) (hb : blocks=1 ∨ blocks=2)
    (hc : c< classCount g blocks) (hj : j< g) :
    let z := rotatedPair g blocks c j
    let r := rawPair g blocks c j
    distance (vertexCount g) z.1 z.2 = cyclicLength (vertexCount g) r.1 r.2 := by
  obtain ⟨hab,hr,_,_⟩ := rawPair_spec (blocks := blocks) (c := c) hg hj
  exact rotated_distance hab hr (baseShift_lt (reference_lt hg hb hc))

theorem rawPair_unit {g blocks c j : Nat} (hg : 7≤ g) (hc : added blocks c) :
    let r := rawPair g blocks c j
    cyclicLength (vertexCount g) r.1 r.2 = 1 := by
  dsimp only
  rw [rawPair,if_pos hc]
  change min ((parallelStart g (kind blocks c) j + 1) - parallelStart g (kind blocks c) j)
    (6*g+1-((parallelStart g (kind blocks c) j+1)-parallelStart g (kind blocks c) j)) = 1
  omega

theorem rawPair_long {g blocks c j : Nat} (hg : 7≤ g) (hj : j< g) (hc : ¬added blocks c) :
    let r := rawPair g blocks c j
    2 ≤ cyclicLength (vertexCount g) r.1 r.2 := by
  dsimp only
  rw [rawPair,if_neg hc]
  exact (basePair_length_range hg (chosenPair_spec hg (Nat.mod_lt _ (by decide +kernel)) hj)).1

end CircularIndex.Insertion
end

-- ===== from sc/lean/Conjectures/CircularInsertionEdgeInjective.lean =====
section
/-! No two entries of either circular schedule describe the same unordered edge. -/

namespace CircularIndex.Insertion

private theorem original_edges_inj {g blocks c d i j : Nat} (hg : 7≤ g) (hb : blocks=1 ∨ blocks=2)
    (hc : c< classCount g blocks) (hd : d< classCount g blocks) (hi : i< g) (hj : j< g)
    (hac : ¬added blocks c) (had : ¬added blocks d)
    (hl : cyclicLength (vertexCount g) (rawPair g blocks c i).1 (rawPair g blocks c i).2 =
          cyclicLength (vertexCount g) (rawPair g blocks d j).1 (rawPair g blocks d j).2)
    (he : SameEnds (rotatedPair g blocks c i).1 (rotatedPair g blocks c i).2
                   (rotatedPair g blocks d j).1 (rotatedPair g blocks d j).2) :
    c=d ∧ i=j := by
  have h₁ := chosenPair_spec hg (show kind blocks c<2 from Nat.mod_lt _ (by decide +kernel)) hi
  have h₂ := chosenPair_spec hg (show kind blocks d<2 from Nat.mod_lt _ (by decide +kernel)) hj
  simp only [rawPair,if_neg hac,if_neg had] at hl
  obtain ⟨hk,hij⟩ := basePair_length_injective hg h₁ h₂ hl
  subst j
  simp only [rotatedPair,rawPair,if_neg hac,if_neg had,←hk] at he
  obtain ⟨hab,hr,_,_⟩ := basePair_bounds hg h₁
  have hrc := reference_lt hg hb hc
  have hrd := reference_lt hg hb hd
  have ht := rotate_pair_inj hab hr (baseShift_lt hrc) (baseShift_lt hrd) he
  exact ⟨original_position_inj hac had (baseShift_inj hrc hrd hk ht),rfl⟩

theorem rotatedPair_inj {g blocks c d i j : Nat} (hg : 7≤ g) (hb : blocks=1 ∨ blocks=2)
    (hc : c< classCount g blocks) (hd : d< classCount g blocks) (hi : i< g) (hj : j< g)
    (he : SameEnds (rotatedPair g blocks c i).1 (rotatedPair g blocks c i).2
                   (rotatedPair g blocks d j).1 (rotatedPair g blocks d j).2) :
    c=d ∧ i=j := by
  have hl := (rotatedPair_distance hg hb hc hi).symm.trans
    ((same_distance (n := vertexCount g) he).trans (rotatedPair_distance hg hb hd hj))
  by_cases hac : added blocks c <;> by_cases had : added blocks d
  · have hs₁ := baseShift_lt (reference_lt hg hb hc)
    have hs₂ := baseShift_lt (reference_lt hg hb hd)
    have hb₁ := (parallel_support hg (show kind blocks c<2 from Nat.mod_lt _ (by decide +kernel)) hi).2.2
    have hb₂ := (parallel_support hg (show kind blocks d<2 from Nat.mod_lt _ (by decide +kernel)) hj).2.2
    simp only [rotatedPair,rawPair,if_pos hac,if_pos had] at he
    exact added_start_inj hg hi hj hac had
      (unit_start (by unfold vertexCount; omega) hb₁ hb₂ hs₁ hs₂ he)
  · have hu := rawPair_unit (j := i) hg hac
    have hl' := rawPair_long hg hj had
    omega
  · have hu := rawPair_unit (j := j) hg had
    have hl' := rawPair_long hg hi hac
    omega
  · exact original_edges_inj hg hb hc hd hi hj hac had hl he

end CircularIndex.Insertion
end

-- ===== from sc/lean/Conjectures/CircularInsertionWindows.lean =====
section
/-! Meeting edges have different colours separated by at least three positions. -/

namespace CircularIndex.Insertion

def Meeting (z w : Nat × Nat) : Prop :=
  z.1=w.1 ∨ z.1=w.2 ∨ z.2=w.1 ∨ z.2=w.2

theorem same_class_matching {g blocks c i j : Nat} (hg : 7≤ g) (hb : blocks=1 ∨ blocks=2)
    (hc : c< classCount g blocks) (hi : i< g) (hj : j< g)
    (hm : Meeting (rotatedPair g blocks c i) (rotatedPair g blocks c j)) : i=j := by
  obtain ⟨h₁,h₂,_,_⟩ := rawPair_spec (blocks := blocks) (c := c) hg hi
  obtain ⟨h₃,h₄,_,_⟩ := rawPair_spec (blocks := blocks) (c := c) hg hj
  have ht := baseShift_lt (reference_lt hg hb hc)
  have hraw : Meeting (rawPair g blocks c i) (rawPair g blocks c j) := by
    rcases hm with h|h|h|h
    · exact Or.inl (rotate_left_inj (h₁.trans h₂) (h₃.trans h₄) ht h)
    · exact Or.inr (Or.inl (rotate_left_inj (h₁.trans h₂) h₄ ht h))
    · exact Or.inr (Or.inr (Or.inl (rotate_left_inj h₂ (h₃.trans h₄) ht h)))
    · exact Or.inr (Or.inr (Or.inr (rotate_left_inj h₂ h₄ ht h)))
  have hε : kind blocks c<2 := Nat.mod_lt _ (by decide +kernel)
  by_cases ha : added blocks c
  · exact parallel_matching hε (by simpa only [Meeting,rawPair,if_pos ha] using hraw)
  · exact basePair_matching hg (chosenPair_spec hg hε hi) (chosenPair_spec hg hε hj)
      (by simpa only [Meeting,rawPair,if_neg ha] using hraw)

theorem scheduled_window {g blocks c d i j : Nat} (hg : 7≤ g) (hb : blocks=1 ∨ blocks=2)
    (hc : c< classCount g blocks) (hd : d< classCount g blocks) (hi : i< g) (hj : j< g)
    (hn : Near (classCount g blocks) c d) :
    ¬ Meeting (rotatedPair g blocks c i) (rotatedPair g blocks d j) := by
  obtain ⟨_,_,h₁,h₂⟩ := rawPair_spec (blocks := blocks) (c := c) hg hi
  obtain ⟨_,_,h₃,h₄⟩ := rawPair_spec (blocks := blocks) (c := d) hg hj
  have sep {x y : Nat} (hx : Support g (kind blocks c) x) (hy : Support g (kind blocks d) y) :
      rotate (vertexCount g) x (baseShift g (reference blocks c)) ≠
      rotate (vertexCount g) y (baseShift g (reference blocks d)) := by
    rcases near_reference hg hb hc hd hn with h|h
    · exact near_base_disjoint hg (reference_lt hg hb hc) h hx hy
    · exact (near_base_disjoint hg (reference_lt hg hb hd) h hy hx).symm
  intro hm
  rcases hm with h|h|h|h
  · exact sep h₁ h₃ h
  · exact sep h₁ h₄ h
  · exact sep h₂ h₃ h
  · exact sep h₂ h₄ h

end CircularIndex.Insertion
end

-- ===== from sc/lean/Conjectures/CircularIndexCirculant.lean =====
section
/-!
# Literal circulants and their edge parameterization

The graph in this file has vertices `ZMod (6*g+1)` and exactly the connection
lengths `1,...,2*g-2,2*g+1,3*g`.  The arithmetic base-class model is linked to
these actual undirected edges, rather than used as a substitute for the graph.
-/

namespace CircularIndex

instance order_neZero (g : ℕ) : NeZero (order g) := ⟨by simp [order]⟩

def graph (g : ℕ) : SimpleGraph (ZMod (order g)) where
  Adj x y := x ≠ y ∧ ∃ s : ℕ, AllowedLength g s ∧
    (y = x + (s : ZMod (order g)) ∨ x = y + (s : ZMod (order g)))
  symm := ⟨by
    rintro x y ⟨hne, s, hs, hxy | hyx⟩
    · exact ⟨hne.symm, s, hs, Or.inr hxy⟩
    · exact ⟨hne.symm, s, hs, Or.inl hyx⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

theorem allowedLength_bounds (g s : ℕ) (hg : 2 ≤ g) (hs : AllowedLength g s) :
    1 ≤ s ∧ s ≤ 3 * g := by
  simp only [AllowedLength] at hs
  omega

theorem natCast_injective_below (n a b : ℕ) (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hv := congrArg ZMod.val h
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using hv

theorem length_cast_ne_zero (g s : ℕ) (hg : 2 ≤ g) (hs : AllowedLength g s) :
    (s : ZMod (order g)) ≠ 0 := by
  obtain ⟨hspos, hsle⟩ := allowedLength_bounds g s hg hs
  have hslt : s < order g := by simp only [order]; omega
  have hzero : 0 < order g := by simp only [order]; omega
  intro h
  have he := natCast_injective_below (order g) s 0 hslt hzero h
  omega

def lengthEdge (g s : ℕ) (x : ZMod (order g)) : Sym2 (ZMod (order g)) :=
  s(x, x + (s : ZMod (order g)))

theorem lengthEdge_mem (g s : ℕ) (hg : 2 ≤ g) (hs : AllowedLength g s)
    (x : ZMod (order g)) : lengthEdge g s x ∈ (graph g).edgeSet := by
  change (graph g).Adj x (x + (s : ZMod (order g)))
  refine ⟨?_, s, hs, Or.inl rfl⟩
  intro h
  apply length_cast_ne_zero g s hg hs
  exact add_left_cancel (show x + (s : ZMod (order g)) = x + 0 by simpa using h.symm)

theorem lengthEdge_injective (g s t : ℕ) (hg : 2 ≤ g)
    (hs : AllowedLength g s) (ht : AllowedLength g t)
    (x y : ZMod (order g)) (h : lengthEdge g s x = lengthEdge g t y) :
    s = t ∧ x = y := by
  obtain ⟨hspos, hsle⟩ := allowedLength_bounds g s hg hs
  obtain ⟨htpos, htle⟩ := allowedLength_bounds g t hg ht
  have hslt : s < order g := by simp only [order]; omega
  have htlt : t < order g := by simp only [order]; omega
  rcases Sym2.eq_iff.mp h with ⟨hxy, hst⟩ | ⟨hxt, hys⟩
  · refine ⟨?_, hxy⟩
    rw [hxy] at hst
    exact natCast_injective_below (order g) s t hslt htlt (add_left_cancel hst)
  · have hsum : ((s + t : ℕ) : ZMod (order g)) = 0 := by
      have : x + ((s : ZMod (order g)) + (t : ZMod (order g))) = x := by
        calc
          x + ((s : ZMod (order g)) + (t : ZMod (order g))) =
              (x + (s : ZMod (order g))) + (t : ZMod (order g)) := by ac_rfl
          _ = y + (t : ZMod (order g)) := by rw [hys]
          _ = x := hxt.symm
      simpa only [Nat.cast_add] using
        (add_left_cancel (show x + ((s : ZMod (order g)) + (t : ZMod (order g))) = x + 0 by
          simpa using this))
    have hstlt : s + t < order g := by simp only [order]; omega
    have hzero : 0 < order g := by simp only [order]; omega
    have he := natCast_injective_below (order g) (s + t) 0 hstlt hzero hsum
    omega

theorem edge_exists_length (g : ℕ) (_hg : 2 ≤ g) (e : (graph g).edgeSet) :
    ∃ s : ℕ, AllowedLength g s ∧ ∃ x : ZMod (order g), lengthEdge g s x = e.val := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    rcases he with ⟨_, s, hs, hxy | hyx⟩
    · exact ⟨s, hs, x, Sym2.eq_iff.mpr (Or.inl ⟨rfl, hxy.symm⟩)⟩
    · exact ⟨s, hs, y, Sym2.eq_iff.mpr (Or.inr ⟨rfl, hyx.symm⟩)⟩

def baseStart (g ε j : ℕ) : ℕ :=
  if j = 0 ∧ ε = 0 then baseRight g ε j else baseLeft g ε j

theorem baseStart_length_pair (g ε j : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hj : j < g) :
    s((baseStart g ε j : ZMod (order g)),
        (baseStart g ε j : ZMod (order g)) + (baseLength g ε j : ZMod (order g))) =
      s((baseLeft g ε j : ZMod (order g)), (baseRight g ε j : ZMod (order g))) := by
  by_cases h : j = 0 ∧ ε = 0
  · rcases h with ⟨rfl, rfl⟩
    have he : (4 * g : ℕ) + (2 * g + 1) = order g := by simp [order]; omega
    have hz : ((4 * g : ℕ) : ZMod (order g)) + ((2 * g + 1 : ℕ) : ZMod (order g)) = 0 := by
      rw [← Nat.cast_add, he]
      exact ZMod.natCast_self _
    simp only [baseStart, baseLeft, baseRight, baseLength, ↓reduceIte, and_self, Nat.cast_zero]
    rw [hz]
    exact Sym2.eq_swap
  · have he : baseLeft g ε j + baseLength g ε j = baseRight g ε j := by
      simp only [baseLeft, baseLength, baseRight]
      split_ifs <;> omega
    simp only [baseStart, h, ↓reduceIte]
    rw [← Nat.cast_add, he]

def translatedBaseEdge (g ε j : ℕ) (i : ZMod (order g)) : Sym2 (ZMod (order g)) :=
  s(i + (baseLeft g ε j : ZMod (order g)), i + (baseRight g ε j : ZMod (order g)))

theorem translatedBaseEdge_eq_lengthEdge (g ε j : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hj : j < g) (i : ZMod (order g)) :
    translatedBaseEdge g ε j i = lengthEdge g (baseLength g ε j)
      (i + (baseStart g ε j : ZMod (order g))) := by
  have hp := congrArg (Sym2.map (fun x : ZMod (order g) => i + x))
    (baseStart_length_pair g ε j hg hε hj)
  simpa only [Sym2.map_mk, translatedBaseEdge, lengthEdge, add_assoc] using hp.symm

theorem translatedBaseEdge_mem (g ε j : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hj : j < g) (i : ZMod (order g)) :
    translatedBaseEdge g ε j i ∈ (graph g).edgeSet := by
  rw [translatedBaseEdge_eq_lengthEdge g ε j hg hε hj]
  exact lengthEdge_mem g (baseLength g ε j) hg (baseLength_allowed g ε j hg hε hj) _

theorem translatedBaseEdge_injective (g ε η j k : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (hj : j < g) (hk : k < g)
    (x y : ZMod (order g))
    (h : translatedBaseEdge g ε j x = translatedBaseEdge g η k y) :
    ε = η ∧ j = k ∧ x = y := by
  rw [translatedBaseEdge_eq_lengthEdge g ε j hg hε hj,
    translatedBaseEdge_eq_lengthEdge g η k hg hη hk] at h
  obtain ⟨hl, hx⟩ := lengthEdge_injective g (baseLength g ε j) (baseLength g η k) hg
    (baseLength_allowed g ε j hg hε hj) (baseLength_allowed g η k hg hη hk) _ _ h
  obtain ⟨he, hjk⟩ := baseLength_injective g ε η j k hg hε hη hj hk hl
  subst η
  subst k
  exact ⟨rfl, rfl, add_right_cancel hx⟩

theorem translatedBaseEdge_surjective (g : ℕ) (hg : 2 ≤ g) (e : (graph g).edgeSet) :
    ∃ ε ≤ 1, ∃ j < g, ∃ x : ZMod (order g), translatedBaseEdge g ε j x = e.val := by
  obtain ⟨s, hs, y, hy⟩ := edge_exists_length g hg e
  obtain ⟨ε, hε, j, hj, hlen⟩ := baseLength_surjective g s hg hs
  refine ⟨ε, hε, j, hj, y - (baseStart g ε j : ZMod (order g)), ?_⟩
  rw [translatedBaseEdge_eq_lengthEdge g ε j hg hε hj, sub_add_cancel, hlen]
  exact hy

abbrev EdgeParam (g : ℕ) := Fin 2 × Fin g × ZMod (order g)

def edgeParamMap (g : ℕ) (hg : 2 ≤ g) (a : EdgeParam g) : (graph g).edgeSet :=
  ⟨translatedBaseEdge g a.1 a.2.1 a.2.2,
    translatedBaseEdge_mem g a.1 a.2.1 hg (by omega) a.2.1.isLt a.2.2⟩

theorem edgeParamMap_bijective (g : ℕ) (hg : 2 ≤ g) :
    Function.Bijective (edgeParamMap g hg) := by
  constructor
  · rintro ⟨ε, j, x⟩ ⟨η, k, y⟩ h
    have hh := congrArg Subtype.val h
    obtain ⟨he, hj, hx⟩ := translatedBaseEdge_injective g ε η j k hg
      (by omega) (by omega) j.isLt k.isLt x y hh
    have he' : ε = η := Fin.ext he
    have hj' : j = k := Fin.ext hj
    subst η
    subst k
    subst y
    rfl
  · intro e
    obtain ⟨ε, hε, j, hj, x, hx⟩ := translatedBaseEdge_surjective g hg e
    refine ⟨⟨⟨ε, by omega⟩, ⟨j, hj⟩, x⟩, ?_⟩
    exact Subtype.ext hx

noncomputable def edgeEquiv (g : ℕ) (hg : 2 ≤ g) : EdgeParam g ≃ (graph g).edgeSet :=
  Equiv.ofBijective (edgeParamMap g hg) (edgeParamMap_bijective g hg)

theorem card_edges (g : ℕ) (hg : 2 ≤ g) :
    Nat.card (graph g).edgeSet = 2 * g * order g := by
  rw [← Nat.card_congr (edgeEquiv g hg)]
  simp [EdgeParam, Nat.card_eq_fintype_card, ZMod.card, Nat.mul_assoc]

end CircularIndex
end

-- ===== from sc/lean/Conjectures/CircularIndexClassArithmetic.lean =====
section
/-!
# Translation arithmetic for the circulant color classes

Classes are indexed by `2*i + ε`.  The inverse of multiplication by three
on their cyclic index set gives the two shifts tested in this module.
-/

namespace CircularIndex

theorem mod_eq_alternatives (n a b : Nat) (_hn : 0 < n) (ha : a < 2 * n)
    (hb : b < n) (h : a % n = b) : a = b ∨ a = b + n := by
  by_cases hal : a < n
  · rw [Nat.mod_eq_of_lt hal] at h
    exact Or.inl h
  · have han : n ≤ a := by omega
    have has : a - n < n := by omega
    rw [Nat.mod_eq_sub_mod han, Nat.mod_eq_of_lt has] at h
    omega

theorem mod_eq_of_alternatives (n a b : Nat) (hb : b < n)
    (h : a = b ∨ a = b + n) : a % n = b := by
  rcases h with h | h
  · rw [h, Nat.mod_eq_of_lt hb]
  · rw [h, Nat.add_mod, Nat.mod_self, Nat.add_zero,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb]

def classIndex (ε i : Nat) : Nat := 2 * i + ε

theorem classIndex_lt (g ε i : Nat) (hε : ε ≤ 1) (hi : i < order g) :
    classIndex ε i < 2 * order g := by
  simp only [classIndex]
  omega

theorem classIndex_injective (ε η i k : Nat) (hε : ε ≤ 1) (hη : η ≤ 1)
    (h : classIndex ε i = classIndex η k) : ε = η ∧ i = k := by
  simp only [classIndex] at h
  omega

theorem class_shift_one (g ε η i k : Nat) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (hi : i < order g) (hk : k < order g)
    (h : classIndex η k = (classIndex ε i + (4 * g + 1)) % (2 * order g)) :
    ε + η = 1 ∧ k = (i + 2 * g + ε) % order g := by
  have hn : 0 < 2 * order g := by simp only [order]; omega
  have ha : classIndex ε i + (4 * g + 1) < 2 * (2 * order g) := by
    simp only [classIndex, order] at *
    omega
  have hb := classIndex_lt g η k hη hk
  have hc := mod_eq_alternatives (2 * order g)
    (classIndex ε i + (4 * g + 1)) (classIndex η k) hn ha hb h.symm
  have hpar : ε + η = 1 := by
    simp only [classIndex, order] at hc hi hk
    omega
  refine ⟨hpar, ?_⟩
  apply Eq.symm
  apply mod_eq_of_alternatives (order g) (i + 2 * g + ε) k hk
  simp only [classIndex] at hc
  omega

theorem class_shift_two (g ε η i k : Nat) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (hi : i < order g) (hk : k < order g)
    (h : classIndex η k = (classIndex ε i + (8 * g + 2)) % (2 * order g)) :
    ε = η ∧ k = (i + (4 * g + 1)) % order g := by
  have hn : 0 < 2 * order g := by simp only [order]; omega
  have ha : classIndex ε i + (8 * g + 2) < 2 * (2 * order g) := by
    simp only [classIndex, order] at *
    omega
  have hb := classIndex_lt g η k hη hk
  have hc := mod_eq_alternatives (2 * order g)
    (classIndex ε i + (8 * g + 2)) (classIndex η k) hn ha hb h.symm
  have hpar : ε = η := by
    simp only [classIndex] at hc
    omega
  refine ⟨hpar, ?_⟩
  apply Eq.symm
  apply mod_eq_of_alternatives (order g) (i + (4 * g + 1)) k hk
  simp only [classIndex] at hc
  omega

end CircularIndex
end

-- ===== from sc/lean/Conjectures/CircularIndexColoring.lean =====
section
/-!
# The circular coloring of the literal circulant

The color of translated base class `(ε,i)` is `3*(2*i+ε)` modulo twice
the number of vertices.  The shift lemmas link consecutive colors to the
four disjointness checks of the written proof.
-/

namespace CircularIndex

instance colorOrder_neZero (g : ℕ) : NeZero (2 * order g) := ⟨by simp [order]⟩

def classColor (g ε : ℕ) (i : ZMod (order g)) : ZMod (2 * order g) :=
  3 * (classIndex ε i.val : ZMod (2 * order g))

theorem inverse_three_zmod (g : ℕ) :
    (4 * g + 1 : ℕ) * (3 : ZMod (2 * order g)) = 1 := by
  calc
    (4 * g + 1 : ℕ) * (3 : ZMod (2 * order g)) =
        ((3 * (4 * g + 1) : ℕ) : ZMod (2 * order g)) := by push_cast; ring
    _ = ((2 * order g + 1 : ℕ) : ZMod (2 * order g)) :=
      congrArg (fun k : ℕ => (k : ZMod (2 * order g))) (inverse_three_identity g)
    _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]

theorem classColor_injective (g ε η : ℕ) (hε : ε ≤ 1) (hη : η ≤ 1)
    (i k : ZMod (order g)) (h : classColor g ε i = classColor g η k) :
    ε = η ∧ i = k := by
  have hh := congrArg (fun z : ZMod (2 * order g) => (4 * g + 1 : ℕ) * z) h
  simp only [classColor, ← mul_assoc, inverse_three_zmod, one_mul] at hh
  have hv := natCast_injective_below (2 * order g) (classIndex ε i.val)
    (classIndex η k.val) (classIndex_lt g ε i.val hε (ZMod.val_lt i))
    (classIndex_lt g η k.val hη (ZMod.val_lt k)) hh
  obtain ⟨he, hi⟩ := classIndex_injective ε η i.val k.val hε hη hv
  exact ⟨he, ZMod.val_injective (order g) hi⟩

theorem classColor_add_one_shift (g ε η : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (i k : ZMod (order g))
    (h : classColor g η k = classColor g ε i + 1) :
    ε + η = 1 ∧ k = i + ((2 * g + ε : ℕ) : ZMod (order g)) := by
  have hh := congrArg (fun z : ZMod (2 * order g) => (4 * g + 1 : ℕ) * z) h
  simp only [classColor, mul_add, ← mul_assoc, inverse_three_zmod, one_mul, mul_one] at hh
  have hv := congrArg ZMod.val hh
  rw [← Nat.cast_add] at hv
  rw [ZMod.val_natCast_of_lt (classIndex_lt g η k.val hη (ZMod.val_lt k)),
    ZMod.val_natCast] at hv
  obtain ⟨hp, hk⟩ := class_shift_one g ε η i.val k.val hg hε hη
    (ZMod.val_lt i) (ZMod.val_lt k) hv
  refine ⟨hp, ?_⟩
  have hc := congrArg (fun a : ℕ => (a : ZMod (order g))) hk
  simpa only [ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_add, add_assoc] using hc

theorem classColor_add_two_shift (g ε η : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (i k : ZMod (order g))
    (h : classColor g η k = classColor g ε i + 2) :
    ε = η ∧ k = i + ((4 * g + 1 : ℕ) : ZMod (order g)) := by
  have hh := congrArg (fun z : ZMod (2 * order g) => (4 * g + 1 : ℕ) * z) h
  simp only [classColor, mul_add, ← mul_assoc, inverse_three_zmod, one_mul] at hh
  have he : ((4 * g + 1 : ℕ) : ZMod (2 * order g)) * 2 =
      ((8 * g + 2 : ℕ) : ZMod (2 * order g)) := by push_cast; ring
  rw [he, ← Nat.cast_add] at hh
  have hv := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt (classIndex_lt g η k.val hη (ZMod.val_lt k)),
    ZMod.val_natCast] at hv
  obtain ⟨hp, hk⟩ := class_shift_two g ε η i.val k.val hg hε hη
    (ZMod.val_lt i) (ZMod.val_lt k) hv
  refine ⟨hp, ?_⟩
  have hc := congrArg (fun a : ℕ => (a : ZMod (order g))) hk
  simpa only [ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_add] using hc

theorem baseVertex_cast_shift_two_g (g ε η x y : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (hx : BaseVertex g ε x) (hy : BaseVertex g η y) :
    (x : ZMod (order g)) ≠ (y : ZMod (order g)) + ((2 * g : ℕ) : ZMod (order g)) := by
  intro h
  rw [← Nat.cast_add] at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (baseVertex_lt_order g ε x hg hε hx),
    ZMod.val_natCast] at hv
  exact baseVertex_shift_two_g g ε η x y hg hε hη hx hy hv

theorem baseVertex_cast_shift_two_g_succ (g x y : ℕ) (hg : 2 ≤ g)
    (hx : BaseVertex g 1 x) (hy : BaseVertex g 0 y) :
    (x : ZMod (order g)) ≠ (y : ZMod (order g)) + ((2 * g + 1 : ℕ) : ZMod (order g)) := by
  intro h
  rw [← Nat.cast_add] at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (baseVertex_lt_order g 1 x hg (by omega) hx),
    ZMod.val_natCast] at hv
  exact baseVertex_shift_two_g_succ g x y hg hx hy hv

theorem common_vertex_not_next_color (g ε η x y : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (hx : BaseVertex g ε x) (hy : BaseVertex g η y)
    (i k : ZMod (order g)) (hv : i + (x : ZMod (order g)) = k + (y : ZMod (order g))) :
    classColor g η k ≠ classColor g ε i + 1 := by
  intro h
  obtain ⟨hp, hk⟩ := classColor_add_one_shift g ε η hg hε hη i k h
  rw [hk, add_assoc] at hv
  have hv' := add_left_cancel hv
  by_cases he : ε = 0
  · have hη' : η = 1 := by omega
    subst ε
    subst η
    exact baseVertex_cast_shift_two_g g 0 1 x y hg (by omega) (by omega) hx hy
      (by simpa [add_comm] using hv')
  · have he' : ε = 1 := by omega
    have hη' : η = 0 := by omega
    subst ε
    subst η
    exact baseVertex_cast_shift_two_g_succ g x y hg hx hy (by simpa only [add_comm] using hv')

theorem common_vertex_not_second_color (g ε η x y : ℕ) (hg : 2 ≤ g)
    (hε : ε ≤ 1) (hη : η ≤ 1) (hx : BaseVertex g ε x) (hy : BaseVertex g η y)
    (i k : ZMod (order g)) (hv : i + (x : ZMod (order g)) = k + (y : ZMod (order g))) :
    classColor g η k ≠ classColor g ε i + 2 := by
  intro h
  obtain ⟨_, hk⟩ := classColor_add_two_shift g ε η hg hε hη i k h
  rw [hk, add_assoc] at hv
  have hv' := add_left_cancel hv
  have hs : ((4 * g + 1 : ℕ) : ZMod (order g)) + ((2 * g : ℕ) : ZMod (order g)) = 0 := by
    rw [← Nat.cast_add]
    have he : (4 * g + 1) + 2 * g = order g := by simp [order]; omega
    rw [he]
    exact ZMod.natCast_self _
  apply baseVertex_cast_shift_two_g g η ε y x hg hη hε hy hx
  rw [hv']
  linear_combination -hs

theorem baseEndpoint_mem (g ε j : ℕ) (hg : 2 ≤ g) (hε : ε ≤ 1)
    (hj : j < g) (side : Bool) : BaseVertex g ε (baseEndpoint g ε j side) := by
  cases side
  · exact baseLeft_mem g ε j hg hε hj
  · exact baseRight_mem g ε j hg hε hj

theorem mem_translatedBaseEdge_iff (g ε j : ℕ) (i v : ZMod (order g)) :
    v ∈ translatedBaseEdge g ε j i ↔
      ∃ side : Bool, v = i + (baseEndpoint g ε j side : ZMod (order g)) := by
  constructor
  · intro h
    rcases Sym2.mem_iff.mp h with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨side, h⟩
    cases side
    · exact Sym2.mem_iff.mpr (Or.inl h)
    · exact Sym2.mem_iff.mpr (Or.inr h)

theorem common_vertex_same_color_params (g : ℕ) (hg : 2 ≤ g)
    (a b : EdgeParam g) (v : ZMod (order g))
    (ha : v ∈ translatedBaseEdge g a.1 a.2.1 a.2.2)
    (hb : v ∈ translatedBaseEdge g b.1 b.2.1 b.2.2)
    (hc : classColor g a.1 a.2.2 = classColor g b.1 b.2.2) : a = b := by
  rcases a with ⟨ε, j, i⟩
  rcases b with ⟨η, k, t⟩
  obtain ⟨he, hi⟩ := classColor_injective g ε η (by omega) (by omega) i t hc
  have hef : ε = η := Fin.ext he
  subst η
  subst t
  obtain ⟨side, hs⟩ := (mem_translatedBaseEdge_iff g ε j i v).mp ha
  obtain ⟨side', hs'⟩ := (mem_translatedBaseEdge_iff g ε k i v).mp hb
  have hcast := add_left_cancel (hs.symm.trans hs')
  have heq := natCast_injective_below (order g)
    (baseEndpoint g ε j side) (baseEndpoint g ε k side')
    (baseVertex_lt_order g ε _ hg (by omega) (baseEndpoint_mem g ε j hg (by omega) j.isLt side))
    (baseVertex_lt_order g ε _ hg (by omega) (baseEndpoint_mem g ε k hg (by omega) k.isLt side')) hcast
  have heqp := baseEndpoint_injective g ε hg (by omega) (a₁ := (j, side))
    (a₂ := (k, side')) heq
  have hj : j = k := congrArg Prod.fst heqp
  subst k
  rfl

theorem paramColor_separated (g : ℕ) (hg : 2 ≤ g) (a b : EdgeParam g)
    (hab : a ≠ b) (v : ZMod (order g))
    (ha : v ∈ translatedBaseEdge g a.1 a.2.1 a.2.2)
    (hb : v ∈ translatedBaseEdge g b.1 b.2.1 b.2.2) :
    3 ≤ (classColor g b.1 b.2.2 - classColor g a.1 a.2.2).val := by
  obtain ⟨side, hs⟩ := (mem_translatedBaseEdge_iff g a.1 a.2.1 a.2.2 v).mp ha
  obtain ⟨side', hs'⟩ := (mem_translatedBaseEdge_iff g b.1 b.2.1 b.2.2 v).mp hb
  have hv := hs.symm.trans hs'
  have hma := baseEndpoint_mem g a.1 a.2.1 hg (by omega) a.2.1.isLt side
  have hmb := baseEndpoint_mem g b.1 b.2.1 hg (by omega) b.2.1.isLt side'
  let d := classColor g b.1 b.2.2 - classColor g a.1 a.2.2
  have hc : classColor g b.1 b.2.2 = classColor g a.1 a.2.2 + (d.val : ZMod (2 * order g)) := by
    rw [ZMod.natCast_zmod_val]
    dsimp [d]
    abel
  by_contra hn
  have hd : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 := by dsimp [d]; omega
  rcases hd with hd | hd | hd
  · rw [hd, Nat.cast_zero, add_zero] at hc
    exact hab (common_vertex_same_color_params g hg a b v ha hb hc.symm)
  · rw [hd, Nat.cast_one] at hc
    exact common_vertex_not_next_color g a.1 b.1 _ _ hg (by omega) (by omega)
      hma hmb a.2.2 b.2.2 hv hc
  · rw [hd, Nat.cast_ofNat] at hc
    exact common_vertex_not_second_color g a.1 b.1 _ _ hg (by omega) (by omega)
      hma hmb a.2.2 b.2.2 hv hc

/-- Directed modular separation.  Applying `separated` in both orders gives
the usual circular distance bound. -/
structure IntegerCircularEdgeColoring {V : Type*} (G : SimpleGraph V) (p q : ℕ) where
  colors : G.edgeSet → ZMod p
  separated : ∀ (e f : G.edgeSet), e ≠ f →
    (∃ v : V, v ∈ e.val ∧ v ∈ f.val) → q ≤ (colors f - colors e).val

noncomputable def circulantColoring (g : ℕ) (hg : 2 ≤ g) :
    IntegerCircularEdgeColoring (graph g) (2 * order g) 3 where
  colors e := let a := (edgeEquiv g hg).symm e; classColor g a.1 a.2.2
  separated e f hef hv := by
    obtain ⟨v, he, hf⟩ := hv
    let a := (edgeEquiv g hg).symm e
    let b := (edgeEquiv g hg).symm f
    have hae : edgeParamMap g hg a = e := (edgeEquiv g hg).apply_symm_apply e
    have hbf : edgeParamMap g hg b = f := (edgeEquiv g hg).apply_symm_apply f
    apply paramColor_separated g hg a b (fun h => hef (by rw [← hae, ← hbf, h])) v
    · change v ∈ (edgeParamMap g hg a).val
      rw [hae]
      exact he
    · change v ∈ (edgeParamMap g hg b).val
      rw [hbf]
      exact hf

theorem circulant_has_integerCircularEdgeColoring (g : ℕ) (hg : 2 ≤ g) :
    Nonempty (IntegerCircularEdgeColoring (graph g) (2 * order g) 3) :=
  ⟨circulantColoring g hg⟩

end CircularIndex
end

-- ===== from sc/lean/Conjectures/CircularIndexCounting.lean =====
section
/-!
# Counting windows in a circular edge coloring

The lower bound is proved by counting all pairs consisting of an edge and
a length-`q` color window containing its color.  Each window is a matching,
so at most half the vertices can support its edges.
-/

namespace CircularIndex

noncomputable def edgeEndpoint {V : Type*} {G : SimpleGraph V}
    (e : G.edgeSet) (side : Bool) : V :=
  if side then e.val.out.2 else e.val.out.1

theorem edgeEndpoint_mem {V : Type*} {G : SimpleGraph V}
    (e : G.edgeSet) (side : Bool) : edgeEndpoint e side ∈ e.val := by
  cases side
  · exact Sym2.out_fst_mem e.val
  · exact Sym2.out_snd_mem e.val

theorem edgeEndpoint_injective {V : Type*} {G : SimpleGraph V}
    (e : G.edgeSet) : Function.Injective (edgeEndpoint e) := by
  have hne : e.val.out.1 ≠ e.val.out.2 := by
    intro h
    apply G.not_isDiag_of_mem_edgeSet e.property
    rw [← Sym2.mk_fst_out_snd_out e.val, h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  intro a b h
  cases a <;> cases b
  · rfl
  · exact False.elim (hne h)
  · exact False.elim (hne h.symm)
  · rfl

theorem matching_card_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : Finset G.edgeSet)
    (hM : ∀ e ∈ M, ∀ f ∈ M, (∃ v : V, v ∈ e.val ∧ v ∈ f.val) → e = f) :
    2 * M.card ≤ Fintype.card V := by
  classical
  let endpoint : {e // e ∈ M} × Bool → V := fun a => edgeEndpoint a.1.val a.2
  have hinj : Function.Injective endpoint := by
    rintro ⟨⟨e, he⟩, a⟩ ⟨⟨f, hf⟩, b⟩ h
    have hfm : edgeEndpoint e a ∈ f.val := by
      rw [show edgeEndpoint e a = edgeEndpoint f b from h]
      exact edgeEndpoint_mem f b
    have hef : e = f := hM e he f hf ⟨edgeEndpoint e a,
      edgeEndpoint_mem e a, hfm⟩
    subst f
    have hab : a = b := edgeEndpoint_injective e h
    subst b
    rfl
  have hc := Fintype.card_le_of_injective endpoint hinj
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Nat.mul_comm] using hc

theorem same_window_close (p q : ℕ) [NeZero p] (x y c : ZMod p)
    (hx : (x - c).val < q) (hy : (y - c).val < q) :
    (x - y).val < q ∨ (y - x).val < q := by
  by_cases h : (x - c).val ≤ (y - c).val
  · right
    have he : y - x = (y - c) - (x - c) := by abel
    rw [he, ZMod.val_sub h]
    omega
  · left
    have he : x - y = (x - c) - (y - c) := by abel
    rw [he, ZMod.val_sub (by omega)]
    omega

theorem IntegerCircularEdgeColoring.window_matching {V : Type*} {G : SimpleGraph V}
    {p q : ℕ} [NeZero p] (C : IntegerCircularEdgeColoring G p q)
    (c : ZMod p) (e f : G.edgeSet)
    (he : (C.colors e - c).val < q) (hf : (C.colors f - c).val < q)
    (hv : ∃ v : V, v ∈ e.val ∧ v ∈ f.val) : e = f := by
  by_contra h
  obtain hl | hr := same_window_close p q (C.colors e) (C.colors f) c he hf
  · have hsep := C.separated f e (Ne.symm h) (by rcases hv with ⟨v, he, hf⟩; exact ⟨v, hf, he⟩)
    omega
  · have hsep := C.separated e f h hv
    omega

theorem IntegerCircularEdgeColoring.window_card_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet]
    {p q : ℕ} [NeZero p] (C : IntegerCircularEdgeColoring G p q) (c : ZMod p) :
    Fintype.card {e : G.edgeSet // (C.colors e - c).val < q} ≤ Fintype.card V / 2 := by
  classical
  let M := Finset.univ.filter (fun e : G.edgeSet => (C.colors e - c).val < q)
  have hm : ∀ e ∈ M, ∀ f ∈ M, (∃ v : V, v ∈ e.val ∧ v ∈ f.val) → e = f := by
    intro e he f hf hv
    exact C.window_matching c e f (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2 hv
  have hcard := matching_card_bound M hm
  have heq : Fintype.card {e : G.edgeSet // (C.colors e - c).val < q} = M.card := by
    exact Fintype.card_subtype _
  rw [heq]
  omega

noncomputable def windowEquiv {V : Type*} {G : SimpleGraph V}
    {p q : ℕ} [NeZero p] (C : IntegerCircularEdgeColoring G p q) (hqp : q ≤ p) :
    (Σ c : ZMod p, {e : G.edgeSet // (C.colors e - c).val < q}) ≃
      (G.edgeSet × Fin q) where
  toFun a := (a.2.val, ⟨(C.colors a.2.val - a.1).val, a.2.property⟩)
  invFun a := ⟨C.colors a.1 - (a.2.val : ZMod p), a.1, by
    have he : C.colors a.1 - (C.colors a.1 - (a.2.val : ZMod p)) = (a.2.val : ZMod p) := by abel
    rw [he, ZMod.val_natCast_of_lt (lt_of_lt_of_le a.2.isLt hqp)]
    exact a.2.isLt⟩
  left_inv a := by
    rcases a with ⟨c, e, he⟩
    dsimp only
    have hc : C.colors e - ((C.colors e - c).val : ZMod p) = c := by
      rw [ZMod.natCast_zmod_val, sub_sub_cancel]
    apply Sigma.ext hc
    exact (Subtype.heq_iff_coe_eq (by
      intro x
      change (C.colors x - (C.colors e - ((C.colors e - c).val : ZMod p))).val < q ↔
        (C.colors x - c).val < q
      rw [hc])).mpr rfl
  right_inv a := by
    rcases a with ⟨e, i⟩
    dsimp only
    apply Prod.ext
    · rfl
    · apply Fin.ext
      dsimp only
      rw [sub_sub_cancel, ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hqp)]

theorem IntegerCircularEdgeColoring.counting_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet]
    {p q : ℕ} [NeZero p] (C : IntegerCircularEdgeColoring G p q) (hqp : q ≤ p) :
    q * Fintype.card G.edgeSet ≤ p * (Fintype.card V / 2) := by
  classical
  calc
    q * Fintype.card G.edgeSet =
        Fintype.card (Σ c : ZMod p, {e : G.edgeSet // (C.colors e - c).val < q}) := by
      rw [Fintype.card_congr (windowEquiv C hqp), Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_comm _ _
    _ = ∑ c : ZMod p, Fintype.card {e : G.edgeSet // (C.colors e - c).val < q} :=
      Fintype.card_sigma
    _ ≤ ∑ _c : ZMod p, Fintype.card V / 2 :=
      Finset.sum_le_sum (fun c _ => C.window_card_bound c)
    _ = p * (Fintype.card V / 2) := by simp [ZMod.card]

theorem circulant_integerColoring_lower_bound (g : ℕ) (hg : 2 ≤ g)
    {p q : ℕ} [NeZero p] (hqp : q ≤ p)
    (C : IntegerCircularEdgeColoring (graph g) p q) :
    q * (2 * g * order g) ≤ p * (3 * g) := by
  classical
  let _ := Fintype.ofFinite (graph g).edgeSet
  have h := C.counting_bound hqp
  have he : Fintype.card (graph g).edgeSet = 2 * g * order g := by
    rw [← Nat.card_eq_fintype_card]
    exact card_edges g hg
  have hv : Fintype.card (ZMod (order g)) / 2 = 3 * g := by
    rw [ZMod.card]
    simp only [order]
    omega
  rwa [he, hv] at h

end CircularIndex
end

-- ===== from sc/lean/Conjectures/CircularIndexReal.lean =====
section
/-!
# The real-circle definition and the integer-to-real bridge

Colors are real numbers in `[0,r)`.  For incident distinct edges both
`1 ≤ |x-y|` and `|x-y| ≤ r-1` hold, exactly the circular-distance condition.
-/

namespace CircularIndex

structure RealCircularEdgeColoring {V : Type*} (G : SimpleGraph V) (r : ℝ) where
  one_le : 1 ≤ r
  colors : G.edgeSet → ℝ
  nonneg : ∀ e, 0 ≤ colors e
  lt_radius : ∀ e, colors e < r
  separated : ∀ e f : G.edgeSet, e ≠ f →
    (∃ v : V, v ∈ e.val ∧ v ∈ f.val) →
      1 ≤ |colors f - colors e| ∧ |colors f - colors e| ≤ r - 1

noncomputable def circularChromaticIndex {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | Nonempty (RealCircularEdgeColoring G r)}

theorem zmod_val_sub_wrap {p : ℕ} [NeZero p] (x y : ZMod p)
    (hle : x.val ≤ y.val) (hne : y ≠ x) :
    (x - y).val = p - (y.val - x.val) := by
  have hne' : y - x ≠ 0 := sub_ne_zero.mpr hne
  rw [show x - y = -(y - x) by abel, ZMod.neg_val, if_neg hne', ZMod.val_sub hle]

theorem integer_gap_bounds {p q : ℕ} [NeZero p] (hq : 0 < q) (x y : ZMod p)
    (hxy : q ≤ (y - x).val) (hyx : q ≤ (x - y).val) (hle : x.val ≤ y.val) :
    q ≤ y.val - x.val ∧ q ≤ p - (y.val - x.val) := by
  have hne : y ≠ x := by intro h; simp [h] at hxy; omega
  rw [ZMod.val_sub hle] at hxy
  rw [zmod_val_sub_wrap x y hle hne] at hyx
  exact ⟨hxy, hyx⟩

theorem real_gap_bounds (p q a b : ℕ) (hq : 0 < q) (hab : a ≤ b) (_hb : b < p)
    (hl : q ≤ b - a) (hu : q ≤ p - (b - a)) :
    1 ≤ |(b : ℝ) / q - (a : ℝ) / q| ∧
      |(b : ℝ) / q - (a : ℝ) / q| ≤ (p : ℝ) / q - 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hl' : (q : ℝ) ≤ (b : ℝ) - a := by
    have h := (show (q : ℝ) ≤ ((b - a : ℕ) : ℝ) by exact_mod_cast hl)
    rwa [Nat.cast_sub hab] at h
  have hu' : (q : ℝ) ≤ (p : ℝ) - ((b : ℝ) - a) := by
    have h := (show (q : ℝ) ≤ ((p - (b - a) : ℕ) : ℝ) by exact_mod_cast hu)
    rwa [Nat.cast_sub (show b - a ≤ p by omega), Nat.cast_sub hab] at h
  rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab') hq'.le)]
  constructor
  · exact (le_div_iff₀ hq').mpr (by simpa using hl')
  · apply (div_le_iff₀ hq').mpr
    rw [sub_mul, div_mul_cancel₀ _ hq'.ne', one_mul]
    linarith

theorem zmod_real_gap_bounds {p q : ℕ} [NeZero p] (hq : 0 < q) (x y : ZMod p)
    (hxy : q ≤ (y - x).val) (hyx : q ≤ (x - y).val) :
    1 ≤ |(y.val : ℝ) / q - (x.val : ℝ) / q| ∧
      |(y.val : ℝ) / q - (x.val : ℝ) / q| ≤ (p : ℝ) / q - 1 := by
  rcases le_total x.val y.val with hle | hle
  · obtain ⟨hl, hu⟩ := integer_gap_bounds hq x y hxy hyx hle
    exact real_gap_bounds p q x.val y.val hq hle (ZMod.val_lt y) hl hu
  · obtain ⟨hl, hu⟩ := integer_gap_bounds hq y x hyx hxy hle
    simpa only [abs_sub_comm] using
      (real_gap_bounds p q y.val x.val hq hle (ZMod.val_lt x) hl hu)

noncomputable def IntegerCircularEdgeColoring.toReal {V : Type*} {G : SimpleGraph V}
    {p q : ℕ} [NeZero p] (C : IntegerCircularEdgeColoring G p q) (hq : 0 < q)
    (hqp : q ≤ p) : RealCircularEdgeColoring G ((p : ℝ) / q) where
  one_le := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    apply (le_div_iff₀ hq').mpr
    simpa using (show (q : ℝ) ≤ p by exact_mod_cast hqp)
  colors e := (C.colors e).val / (q : ℝ)
  nonneg e := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  lt_radius e := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    exact (div_lt_div_iff_of_pos_right hq').mpr (by exact_mod_cast ZMod.val_lt (C.colors e))
  separated e f hef hv := by
    exact zmod_real_gap_bounds hq (C.colors e) (C.colors f) (C.separated e f hef hv)
      (C.separated f e (Ne.symm hef) (by rcases hv with ⟨v, he, hf⟩; exact ⟨v, hf, he⟩))

theorem circularChromaticIndex_le_of_coloring {V : Type*} {G : SimpleGraph V}
    {r : ℝ} (C : RealCircularEdgeColoring G r) : circularChromaticIndex G ≤ r := by
  apply csInf_le
  · exact ⟨1, fun s hs => hs.some.one_le⟩
  · exact ⟨C⟩

theorem circulant_circularChromaticIndex_upper_bound (g : ℕ) (hg : 2 ≤ g) :
    circularChromaticIndex (graph g) ≤ (2 * order g : ℝ) / 3 := by
  have hpq : 3 ≤ 2 * order g := by simp only [order]; omega
  have C := (circulantColoring g hg).toReal (by omega : 0 < 3) hpq
  have h := circularChromaticIndex_le_of_coloring C
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

end CircularIndex
end

-- ===== from sc/lean/Conjectures/CircularIndexOptimality.lean =====
section
/-!
# Optimality for real circular edge colorings

Rounding the colors of a real `r`-coloring after multiplication by `k`
produces a `(ceil(k*r), k-1)`-coloring.  The finite window count applied
for arbitrarily large `k` gives the real lower bound without assuming
that the original colors or radius are rational.
-/

namespace CircularIndex

theorem floor_gap_bounds (k p : ℕ) (r a b : ℝ) (hk : 2 ≤ k)
    (ha : 0 ≤ a) (hb : b < r) (hab : a ≤ b)
    (hl : 1 ≤ b - a) (hu : b - a ≤ r - 1) (hp : (k : ℝ) * r ≤ p) :
    k - 1 ≤ ⌊(k : ℝ) * b⌋₊ - ⌊(k : ℝ) * a⌋₊ ∧
      k - 1 ≤ p - (⌊(k : ℝ) * b⌋₊ - ⌊(k : ℝ) * a⌋₊) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hka : 0 ≤ (k : ℝ) * a := mul_nonneg hk0.le ha
  have hkb : 0 ≤ (k : ℝ) * b := mul_nonneg hk0.le (ha.trans hab)
  have hAB : ⌊(k : ℝ) * a⌋₊ ≤ ⌊(k : ℝ) * b⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hab hk0.le)
  have hBp : ⌊(k : ℝ) * b⌋₊ < p :=
    (Nat.floor_lt hkb).mpr ((mul_lt_mul_of_pos_left hb hk0).trans_le hp)
  have hAl := Nat.floor_le hka
  have hAu := Nat.lt_floor_add_one ((k : ℝ) * a)
  have hBl := Nat.floor_le hkb
  have hBu := Nat.lt_floor_add_one ((k : ℝ) * b)
  have hmulL := mul_le_mul_of_nonneg_left hl hk0.le
  have hmulU := mul_le_mul_of_nonneg_left hu hk0.le
  have hk1 : 1 ≤ k := by omega
  constructor
  · have h : ((k - 1 : ℕ) : ℝ) ≤
        ((⌊(k : ℝ) * b⌋₊ - ⌊(k : ℝ) * a⌋₊ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk1, Nat.cast_one, Nat.cast_sub hAB]
      nlinarith
    exact_mod_cast h
  · have h : ((k - 1 : ℕ) : ℝ) ≤
        ((p - (⌊(k : ℝ) * b⌋₊ - ⌊(k : ℝ) * a⌋₊) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk1, Nat.cast_one,
        Nat.cast_sub (show ⌊(k : ℝ) * b⌋₊ - ⌊(k : ℝ) * a⌋₊ ≤ p by omega), Nat.cast_sub hAB]
      nlinarith
    exact_mod_cast h

theorem quantized_ordered_separation (k p : ℕ) [NeZero p] (r a b : ℝ)
    (hk : 2 ≤ k) (ha : 0 ≤ a) (hb : b < r) (hab : a ≤ b)
    (hl : 1 ≤ b - a) (hu : b - a ≤ r - 1) (hp : (k : ℝ) * r ≤ p) :
    k - 1 ≤ ((⌊(k : ℝ) * b⌋₊ : ZMod p) - (⌊(k : ℝ) * a⌋₊ : ZMod p)).val ∧
      k - 1 ≤ ((⌊(k : ℝ) * a⌋₊ : ZMod p) - (⌊(k : ℝ) * b⌋₊ : ZMod p)).val := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hb0 : 0 ≤ b := ha.trans hab
  have hap : ⌊(k : ℝ) * a⌋₊ < p := (Nat.floor_lt (mul_nonneg hk0.le ha)).mpr
    ((mul_lt_mul_of_pos_left (hab.trans_lt hb) hk0).trans_le hp)
  have hbp : ⌊(k : ℝ) * b⌋₊ < p := (Nat.floor_lt (mul_nonneg hk0.le hb0)).mpr
    ((mul_lt_mul_of_pos_left hb hk0).trans_le hp)
  have hAB : ⌊(k : ℝ) * a⌋₊ ≤ ⌊(k : ℝ) * b⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hab hk0.le)
  obtain ⟨hl', hu'⟩ := floor_gap_bounds k p r a b hk ha hb hab hl hu hp
  have hval : (⌊(k : ℝ) * a⌋₊ : ZMod p).val ≤ (⌊(k : ℝ) * b⌋₊ : ZMod p).val := by
    rwa [ZMod.val_natCast_of_lt hap, ZMod.val_natCast_of_lt hbp]
  have hne : (⌊(k : ℝ) * b⌋₊ : ZMod p) ≠ (⌊(k : ℝ) * a⌋₊ : ZMod p) := by
    intro h
    have hh := natCast_injective_below p _ _ hbp hap h
    omega
  constructor
  · rwa [ZMod.val_sub hval, ZMod.val_natCast_of_lt hap, ZMod.val_natCast_of_lt hbp]
  · rwa [zmod_val_sub_wrap _ _ hval hne, ZMod.val_natCast_of_lt hap, ZMod.val_natCast_of_lt hbp]

theorem ceil_scaled_radius_ge (k : ℕ) (r : ℝ) (hr : 1 ≤ r) :
    k ≤ ⌈(k : ℝ) * r⌉₊ := by
  have h : (k : ℝ) ≤ (⌈(k : ℝ) * r⌉₊ : ℕ) := by
    calc
      (k : ℝ) = (k : ℝ) * 1 := by simp
      _ ≤ (k : ℝ) * r := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
      _ ≤ ⌈(k : ℝ) * r⌉₊ := Nat.le_ceil _
  exact_mod_cast h

noncomputable def RealCircularEdgeColoring.quantize {V : Type*} {G : SimpleGraph V}
    {r : ℝ} (C : RealCircularEdgeColoring G r) (k : ℕ) (hk : 2 ≤ k) :
    IntegerCircularEdgeColoring G ⌈(k : ℝ) * r⌉₊ (k - 1) where
  colors e := (⌊(k : ℝ) * C.colors e⌋₊ : ZMod ⌈(k : ℝ) * r⌉₊)
  separated e f hef hv := by
    have hkceil := ceil_scaled_radius_ge k r C.one_le
    have hp : NeZero ⌈(k : ℝ) * r⌉₊ := ⟨by omega⟩
    let _ := hp
    have hpr : (k : ℝ) * r ≤ ⌈(k : ℝ) * r⌉₊ := Nat.le_ceil _
    obtain ⟨hl, hu⟩ := C.separated e f hef hv
    rcases le_total (C.colors e) (C.colors f) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hl hu
      exact (quantized_ordered_separation k _ r (C.colors e) (C.colors f) hk
        (C.nonneg e) (C.lt_radius f) h hl hu hpr).1
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hl hu
      exact (quantized_ordered_separation k _ r (C.colors f) (C.colors e) hk
        (C.nonneg f) (C.lt_radius e) h hl hu hpr).2

theorem RealCircularEdgeColoring.counting_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {r : ℝ} (C : RealCircularEdgeColoring G r) :
    (Fintype.card G.edgeSet : ℝ) ≤ r * ((Fintype.card V / 2 : ℕ) : ℝ) := by
  by_contra hn
  let E : ℝ := Fintype.card G.edgeSet
  let M : ℝ := (Fintype.card V / 2 : ℕ)
  have hgap : 0 < E - r * M := by dsimp [E, M]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 ((E + M) / (E - r * M)))
  have hk2real : (2 : ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hk2 : 2 ≤ k := by exact_mod_cast hk2real.le
  have hkbig : (E + M) / (E - r * M) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hbig : E + M < (k : ℝ) * (E - r * M) := (div_lt_iff₀ hgap).mp hkbig
  have hkceil := ceil_scaled_radius_ge k r C.one_le
  have hp : NeZero ⌈(k : ℝ) * r⌉₊ := ⟨by omega⟩
  let _ := hp
  have hcount := (C.quantize k hk2).counting_bound (show k - 1 ≤ ⌈(k : ℝ) * r⌉₊ by omega)
  have hcount' : (((k - 1) * Fintype.card G.edgeSet : ℕ) : ℝ) ≤
      ((⌈(k : ℝ) * r⌉₊ * (Fintype.card V / 2) : ℕ) : ℝ) := by exact_mod_cast hcount
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at hcount'
  have hceil : (⌈(k : ℝ) * r⌉₊ : ℝ) ≤ (k : ℝ) * r + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (by linarith [C.one_le]))).le
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hceilM := mul_le_mul_of_nonneg_right hceil hM
  change ((k : ℝ) - 1) * E ≤ (⌈(k : ℝ) * r⌉₊ : ℝ) * M at hcount'
  nlinarith

theorem circulant_realColoring_lower_bound (g : ℕ) (hg : 2 ≤ g) {r : ℝ}
    (C : RealCircularEdgeColoring (graph g) r) : (2 * order g : ℝ) / 3 ≤ r := by
  classical
  let _ := Fintype.ofFinite (graph g).edgeSet
  have h := C.counting_bound
  have he : Fintype.card (graph g).edgeSet = 2 * g * order g := by
    rw [← Nat.card_eq_fintype_card]
    exact card_edges g hg
  have hv : Fintype.card (ZMod (order g)) / 2 = 3 * g := by
    rw [ZMod.card]
    simp only [order]
    omega
  rw [he, hv] at h
  push_cast at h
  have hgpos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
  nlinarith

theorem circulant_circularChromaticIndex (g : ℕ) (hg : 2 ≤ g) :
    circularChromaticIndex (graph g) = (2 * order g : ℝ) / 3 := by
  apply le_antisymm (circulant_circularChromaticIndex_upper_bound g hg)
  apply le_csInf
  · exact ⟨_, ⟨(circulantColoring g hg).toReal (by omega : 0 < 3)
      (by simp only [order]; omega)⟩⟩
  · intro r hr
    exact circulant_realColoring_lower_bound g hg hr.some

theorem circulant_circularChromaticIndex_closed_form (g : ℕ) (hg : 2 ≤ g) :
    circularChromaticIndex (graph g) = 4 * (g : ℝ) + 2 / 3 := by
  rw [circulant_circularChromaticIndex g hg]
  simp only [order, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  ring

end CircularIndex
end

-- ===== from sc/lean/Conjectures/CircularInsertionSchedule.lean =====
section
/-! Counting and optimality for a cyclic list of equally large edge classes. -/

namespace CircularIndex.Insertion

open SimpleGraph

theorem incident_colour_bound {n p q : ℕ} [NeZero p] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (C : IntegerCircularEdgeColoring G p q) (hqp : q ≤ p) (v : Fin n) :
    G.degree v*q ≤ p := by
  classical
  let edge (e : G.incidenceSet v) : G.edgeSet := ⟨e.val,e.property.1⟩
  let start (a : G.incidenceSet v × Fin q) : ZMod p := C.colors (edge a.1) - (a.2.val : ZMod p)
  have offset (a : G.incidenceSet v × Fin q) : (C.colors (edge a.1) - start a).val = a.2.val := by
    dsimp only [start]
    rw [sub_sub_cancel, ZMod.val_natCast_of_lt (a.2.isLt.trans_le hqp)]
  have hinj : Function.Injective start := by
    intro a b h
    have he := C.window_matching (start a) (edge a.1) (edge b.1)
      (by rw [offset]; exact a.2.isLt) (by rw [h,offset]; exact b.2.isLt)
      ⟨v,a.1.property.2,b.1.property.2⟩
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun z : G.edgeSet => z.val) he)
    · apply Fin.ext
      rw [← offset a, ← offset b, h, he]
  have h := Fintype.card_le_of_injective start hinj
  simpa only [Fintype.card_prod, G.card_incidenceSet_eq_degree, Fintype.card_fin,ZMod.card] using h

structure ClassSchedule (n p k : ℕ) where
  pair : Fin p × Fin k → Sym2 (Fin n)
  loopless : ∀ i, ¬ (pair i).IsDiag
  pairs_injective : Function.Injective pair
  separated : ∀ i j, i ≠ j → (∃ v, v ∈ pair i ∧ v ∈ pair j) →
    3 ≤ ((j.1.val : ZMod p) - (i.1.val : ZMod p)).val

namespace ClassSchedule

variable {n p k : ℕ} (S : ClassSchedule n p k)

def graph : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (Set.range S.pair)

noncomputable instance : DecidableRel S.graph.Adj := Classical.decRel _

theorem edgeSet_eq : S.graph.edgeSet = Set.range S.pair := by
  rw [graph, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact fun h => h.1
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i,rfl⟩,S.loopless i⟩

noncomputable def edgeEquiv : (Fin p × Fin k) ≃ S.graph.edgeSet :=
  Equiv.ofBijective (fun i => ⟨S.pair i, by rw [S.edgeSet_eq]; exact ⟨i,rfl⟩⟩)
    ⟨fun _ _ h => S.pairs_injective (congrArg Subtype.val h), by
      intro e
      have he : e.val ∈ Set.range S.pair :=
        (congrArg (fun A : Set (Sym2 (Fin n)) => e.val ∈ A) S.edgeSet_eq).mp e.property
      obtain ⟨i,hi⟩ := he
      exact ⟨i,Subtype.ext hi⟩⟩

theorem card_edges : Fintype.card S.graph.edgeSet = p*k := by
  rw [← Fintype.card_congr S.edgeEquiv,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

noncomputable def coloring : IntegerCircularEdgeColoring S.graph p 3 where
  colors e := (S.edgeEquiv.symm e).1.val
  separated e f hef hv := by
    obtain ⟨v,hve,hvf⟩ := hv
    apply S.separated _ _ (fun h => hef (S.edgeEquiv.symm.injective h))
    have ev (x : S.graph.edgeSet) : S.pair (S.edgeEquiv.symm x) = x.val :=
      congrArg Subtype.val (S.edgeEquiv.apply_symm_apply x)
    exact ⟨v,(ev e) ▸ hve,(ev f) ▸ hvf⟩

theorem exact_index [NeZero p] (hk : 0 < k) (hn : n=6*k+1) (hp : 3 ≤ p) :
    circularChromaticIndex S.graph = (p : ℝ)/3 := by
  let C := S.coloring.toReal (by decide : 0 < 3) hp
  apply le_antisymm (circularChromaticIndex_le_of_coloring C)
  apply le_csInf
  · exact ⟨_,⟨C⟩⟩
  · intro r hr
    have hi := hr.some.counting_bound
    rw [S.card_edges,Fintype.card_fin,hn,show (6*k+1)/2=3*k by omega] at hi
    push_cast at hi
    have hkk : (0 : ℝ)< k := by exact_mod_cast hk
    apply (div_le_iff₀ (by norm_num : (0 : ℝ)<3)).mpr
    apply (mul_le_mul_iff_left₀ hkk).mp
    linarith only [hi]

/-- The window bound controls each degree. The degree sum forces some vertex to attain d. -/
theorem max_degree [NeZero p] (d : ℕ) (hp : p=3*d+2) (h3 : 3 ≤ p)
    (havg : n*(d-1)<2*(p*k)) :
    (∀ v, S.graph.degree v ≤ d) ∧ ∃ v, S.graph.degree v = d := by
  have upper (v : Fin n) : S.graph.degree v ≤ d := by
    have hv := incident_colour_bound S.graph S.coloring h3 v
    omega
  refine ⟨upper,?_⟩
  by_contra! h
  have hsum : ∑ v : Fin n, S.graph.degree v ≤ ∑ _v : Fin n, (d-1) :=
    Finset.sum_le_sum fun v _ => by have := upper v; have := h v; omega
  rw [S.graph.sum_degrees_eq_twice_card_edges,← S.graph.card_edgeSet,S.card_edges] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hsum
  omega

end ClassSchedule
end CircularIndex.Insertion
end

-- ===== from sc/lean/Conjectures/CircularInsertionGraphs.lean =====
section
/-! A cyclic schedule of actual edges on 6g+1 labelled vertices for both insertion graphs. -/

namespace CircularIndex.Insertion

private theorem near_of_small {p : ℕ} [NeZero p] (hp : 3≤ p) {c d : Fin p}
    (hne : c≠d) (hlt : ((d.val : ZMod p)-(c.val : ZMod p)).val < 3) :
    Near p c.val d.val := by
  let k := ((d.val : ZMod p)-(c.val : ZMod p)).val
  have he : (c.val+k)%p = d.val := by
    have eqn : (c.val : ZMod p) + ((d.val : ZMod p)-(c.val : ZMod p)) = (d.val : ZMod p) := by abel
    have eqv := congrArg ZMod.val eqn
    rw [ZMod.val_add,ZMod.val_natCast_of_lt c.isLt,ZMod.val_natCast_of_lt d.isLt] at eqv
    exact eqv
  have hk : k < 3 := hlt
  have hc := c.isLt
  have hdiff : c.val≠d.val := fun h => hne (Fin.ext h)
  unfold Near
  by_cases h : c.val+k < p
  · rw [Nat.mod_eq_of_lt h] at he
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : p≤ c.val+k),Nat.mod_eq_of_lt (by omega)] at he
    omega

section
variable {g blocks : ℕ} (hg : 7≤ g) (hb : blocks=1 ∨ blocks=2)

noncomputable def endpoints (i : Fin (classCount g blocks) × Fin g) :
    Fin (vertexCount g) × Fin (vertexCount g) :=
  let z := rotatedPair g blocks i.1.val i.2.val
  let h := rotatedPair_bounds hg hb i.1.isLt i.2.isLt
  (⟨z.1,h.1⟩,⟨z.2,h.2.1⟩)

noncomputable def scheduledPair (i : Fin (classCount g blocks) × Fin g) : Sym2 (Fin (vertexCount g)) :=
  s((endpoints hg hb i).1,(endpoints hg hb i).2)

theorem scheduledPair_loopless (i : Fin (classCount g blocks) × Fin g) :
    ¬(scheduledPair hg hb i).IsDiag := by
  intro h
  exact (rotatedPair_bounds hg hb i.1.isLt i.2.isLt).2.2
    (congrArg Fin.val (Sym2.mk_isDiag_iff.mp h))

theorem scheduledPair_inj : Function.Injective (scheduledPair hg hb) := by
  intro i j h
  have he : SameEnds (rotatedPair g blocks i.1.val i.2.val).1 (rotatedPair g blocks i.1.val i.2.val).2
    (rotatedPair g blocks j.1.val j.2.val).1 (rotatedPair g blocks j.1.val j.2.val).2 := by
    rcases Sym2.eq_iff.mp h with ⟨ha,hb'⟩|⟨ha,hb'⟩
    · exact Or.inl ⟨congrArg Fin.val ha,congrArg Fin.val hb'⟩
    · exact Or.inr ⟨congrArg Fin.val ha,congrArg Fin.val hb'⟩
  obtain ⟨hc,hk⟩ := rotatedPair_inj hg hb i.1.isLt j.1.isLt i.2.isLt j.2.isLt he
  exact Prod.ext (Fin.ext hc) (Fin.ext hk)

theorem scheduledPair_meeting (i j : Fin (classCount g blocks) × Fin g)
    (hv : ∃ v, v ∈ scheduledPair hg hb i ∧ v ∈ scheduledPair hg hb j) :
    Meeting (rotatedPair g blocks i.1.val i.2.val) (rotatedPair g blocks j.1.val j.2.val) := by
  obtain ⟨v,h₁,h₂⟩ := hv
  rcases Sym2.mem_iff.mp h₁ with h₁|h₁ <;> rcases Sym2.mem_iff.mp h₂ with h₂|h₂
  · exact Or.inl (congrArg Fin.val (h₁.symm.trans h₂))
  · exact Or.inr (Or.inl (congrArg Fin.val (h₁.symm.trans h₂)))
  · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val (h₁.symm.trans h₂))))
  · exact Or.inr (Or.inr (Or.inr (congrArg Fin.val (h₁.symm.trans h₂))))

noncomputable def insertionSchedule : ClassSchedule (vertexCount g) (classCount g blocks) g where
  pair := scheduledPair hg hb
  loopless := scheduledPair_loopless hg hb
  pairs_injective := scheduledPair_inj hg hb
  separated i j hne hv := by
    have hm := scheduledPair_meeting hg hb i j hv
    by_cases hcol : i.1=j.1
    · have hm' : Meeting (rotatedPair g blocks i.1.val i.2.val) (rotatedPair g blocks i.1.val j.2.val) := by
        simpa only [hcol] using hm
      have hk := same_class_matching hg hb i.1.isLt i.2.isLt j.2.isLt hm'
      exact False.elim (hne (Prod.ext hcol (Fin.ext hk)))
    · have hp : 3≤ classCount g blocks := by unfold classCount vertexCount; omega
      let _ : NeZero (classCount g blocks) := ⟨by omega⟩
      by_contra! hlt
      exact scheduled_window hg hb i.1.isLt j.1.isLt i.2.isLt j.2.isLt
        (near_of_small hp hcol hlt) hm

end

/-- Both literal graphs from the one- and two-block constructions have the
stated maximum degree, with attainment, and exact real circular index. -/
theorem insertion_family {g blocks : ℕ} (hg : 7≤ g) (hb : blocks=1 ∨ blocks=2) :
    let S := insertionSchedule hg hb
    (∀ v, S.graph.degree v ≤ 4*g+blocks) ∧ (∃ v, S.graph.degree v = 4*g+blocks) ∧
    circularChromaticIndex S.graph = ((4*g+blocks : ℕ) : ℝ)+2/3 := by
  let S := insertionSchedule hg hb
  have hp : 3≤ classCount g blocks := by unfold classCount vertexCount; omega
  have hp' : classCount g blocks = 3*(4*g+blocks)+2 := by unfold classCount vertexCount; omega
  let _ : NeZero (classCount g blocks) := ⟨by omega⟩
  have havg : vertexCount g*(4*g+blocks-1)<2*(classCount g blocks*g) := by
    rcases hb with rfl|rfl <;> unfold classCount vertexCount <;>
      simp only [Nat.add_sub_cancel,show 4*g+2-1=4*g+1 by omega] <;> nlinarith
  have hdeg := S.max_degree _ hp' hp havg
  refine ⟨hdeg.1,hdeg.2,?_⟩
  rw [S.exact_index (by omega) rfl hp,hp']
  push_cast
  ring

end CircularIndex.Insertion
end

-- ===== from sc/lean/Conjectures/CircularIndexDegree.lean =====
section
/-!
# Regularity of the circulant family

Translations are literal graph automorphisms.  Their degrees are equal;
the edge-set equivalence and the handshaking identity determine the degree.
-/

namespace CircularIndex

noncomputable instance graphDecidableAdj (g : ℕ) : DecidableRel (graph g).Adj :=
  fun _ _ => Classical.propDecidable _

theorem translate_adj_iff (g : ℕ) (x y t : ZMod (order g)) :
    (graph g).Adj (x + t) (y + t) ↔ (graph g).Adj x y := by
  constructor
  · rintro ⟨hne, s, hs, h | h⟩
    · refine ⟨fun hxy => hne (congrArg (fun z => z + t) hxy), s, hs, Or.inl ?_⟩
      apply add_right_cancel (b := t)
      calc
        y + t = (x + t) + (s : ZMod (order g)) := h
        _ = (x + (s : ZMod (order g))) + t := by abel
    · refine ⟨fun hxy => hne (congrArg (fun z => z + t) hxy), s, hs, Or.inr ?_⟩
      apply add_right_cancel (b := t)
      calc
        x + t = (y + t) + (s : ZMod (order g)) := h
        _ = (y + (s : ZMod (order g))) + t := by abel
  · rintro ⟨hne, s, hs, h | h⟩
    · refine ⟨fun hxy => hne (add_right_cancel hxy), s, hs, Or.inl ?_⟩
      rw [h]
      abel
    · refine ⟨fun hxy => hne (add_right_cancel hxy), s, hs, Or.inr ?_⟩
      rw [h]
      abel

def translationIso (g : ℕ) (t : ZMod (order g)) : graph g ≃g graph g where
  toFun x := x + t
  invFun x := x - t
  left_inv x := by change x + t - t = x; exact add_sub_cancel_right x t
  right_inv x := by change x - t + t = x; exact sub_add_cancel x t
  map_rel_iff' := by intro x y; exact translate_adj_iff g x y t

theorem degree_eq_degree_zero (g : ℕ) (x : ZMod (order g)) :
    (graph g).degree x = (graph g).degree 0 := by
  have h := Nat.card_congr ((translationIso g x).mapNeighborSet (0 : ZMod (order g)))
  change Nat.card ((graph g).neighborSet 0) = Nat.card ((graph g).neighborSet (0 + x)) at h
  simp only [zero_add] at h
  simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] using h.symm

theorem circulant_regular (g : ℕ) (hg : 2 ≤ g) : (graph g).IsRegularOfDegree (4 * g) := by
  classical
  have he : (graph g).edgeFinset.card = 2 * g * order g := by
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
    exact card_edges g hg
  have hsum := (graph g).sum_degrees_eq_twice_card_edges
  have hc : ∑ x : ZMod (order g), (graph g).degree x = order g * (graph g).degree 0 := by
    simp_rw [degree_eq_degree_zero g]
    simp [ZMod.card]
  rw [hc, he] at hsum
  have heq : order g * (graph g).degree 0 = order g * (4 * g) := by
    rw [hsum]
    ring
  have hd : (graph g).degree 0 = 4 * g :=
    Nat.eq_of_mul_eq_mul_left (by simp [order] : 0 < order g) heq
  intro x
  rw [degree_eq_degree_zero g x, hd]

theorem circulant_degree (g : ℕ) (hg : 2 ≤ g) (x : ZMod (order g)) :
    (graph g).degree x = 4 * g := circulant_regular g hg x

end CircularIndex
end

-- ===== from sc/lean/Conjectures/CircularDeletedColoring.lean =====
section
/-! Finite certificates for circular colourings of a complete graph with specified deleted edges. -/

namespace CircularIndex.Deleted

open SimpleGraph

/-- The graph is the complete graph on the labelled vertices with exactly the listed edges deleted. -/
def graph (n : ℕ) (F : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  (⊤ : SimpleGraph (Fin n)).deleteEdges (F : Set (Sym2 (Fin n)))

@[simp] theorem graph_adj {n : ℕ} (F : Finset (Sym2 (Fin n))) (v w : Fin n) :
    (graph n F).Adj v w ↔ v ≠ w ∧ s(v,w) ∉ F := by simp [graph]

instance {n : ℕ} (F : Finset (Sym2 (Fin n))) : DecidableRel (graph n F).Adj :=
  fun v w => decidable_of_iff (v ≠ w ∧ s(v,w) ∉ F) (graph_adj F v w).symm

theorem card_edges {n : ℕ} (F : Finset (Sym2 (Fin n)))
    (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    Fintype.card (graph n F).edgeSet = n.choose 2 - F.card := by
  have h : (graph n F).edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset \ F := by
    ext e
    simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
    rw [graph, SimpleGraph.edgeSet_deleteEdges]
    rfl
  have hs : F ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    intro e he
    simpa [SimpleGraph.mem_edgeFinset] using hF e he
  rw [SimpleGraph.card_edgeSet, h, Finset.card_sdiff_of_subset hs,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

theorem degree_at_uncovered {n : ℕ} (F : Finset (Sym2 (Fin n))) (v : Fin n)
    (hv : ∀ e ∈ F, v ∉ e) : (graph n F).degree v = n-1 := by
  have h : (graph n F).neighborFinset v = Finset.univ.erase v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, graph_adj, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · exact fun h => h.1.symm
    · intro hw
      exact ⟨hw.symm, fun he => hv _ he (Sym2.mem_mk_left ..)⟩
  rw [SimpleGraph.degree, h, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- Each row stores eight-bit entries starting with the least significant byte. -/
def byteAt (rows : Array ℕ) (row column : ℕ) : ℕ :=
  ((rows[row]?.getD 0) >>> (8 * column)) % 256

/-- An edge colour depends only on the unordered pair of endpoints. -/
def colour (rows : Array ℕ) {n : ℕ} (v w : Fin n) : ℕ :=
  byteAt rows (min v.val w.val) (max v.val w.val)

theorem colour_comm (rows : Array ℕ) {n : ℕ} (v w : Fin n) :
    colour rows v w = colour rows w v := by simp only [colour, min_comm, max_comm]

def edgeColour {n : ℕ} (rows : Array ℕ) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨colour rows, colour_comm rows⟩

/-- At an incident colour the inverse row identifies the other endpoint. Its
next q-1 positions must be unoccupied, including positions across the wrap. -/
def ValidAt {n : ℕ} (G : SimpleGraph (Fin n)) (p q : ℕ) (rows inverse : Array ℕ)
    (v : Fin n) : Prop :=
  ∀ w : Fin n, G.Adj v w →
    let a := colour rows v w
    a < p ∧ byteAt inverse v.val a = w.val ∧
      ∀ i : Fin q, 0 < i.val → n ≤ byteAt inverse v.val ((a+i.val)%p)

instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p q : ℕ)
    (rows inverse : Array ℕ) (v : Fin n) : Decidable (ValidAt G p q rows inverse v) := by
  unfold ValidAt
  infer_instance

abbrev RowValid {n : ℕ} (F : Finset (Sym2 (Fin n))) := ValidAt (graph n F)

private theorem add_residue {p a b : ℕ} [NeZero p] (hb : b < p) :
    (a + ((b : ZMod p) - (a : ZMod p)).val) % p = b := by
  have h : (a : ZMod p) + ((b : ZMod p) - (a : ZMod p)) = (b : ZMod p) := by abel
  have hh := congrArg ZMod.val h
  simpa only [ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod, Nat.mod_eq_of_lt hb] using hh

def integerColoring {n p q : ℕ} [NeZero p] {G : SimpleGraph (Fin n)} {rows inverse : Array ℕ}
    (h : ∀ v, ValidAt G p q rows inverse v) : IntegerCircularEdgeColoring G p q where
  colors e := edgeColour rows e.val
  separated e f hef hv := by
    obtain ⟨v,hve,hvf⟩ := hv
    let u := Sym2.Mem.other hve
    let w := Sym2.Mem.other hvf
    have heu : s(v,u) = e.val := Sym2.other_spec hve
    have hfw : s(v,w) = f.val := Sym2.other_spec hvf
    have hvu : G.Adj v u := by
      rw [← G.mem_edgeSet, heu]
      exact e.property
    have hvw : G.Adj v w := by
      rw [← G.mem_edgeSet, hfw]
      exact f.property
    obtain ⟨ha, hia, hgap⟩ := h v u hvu
    obtain ⟨hb, hib, _⟩ := h v w hvw
    rw [←heu, ←hfw]
    change q ≤ ((colour rows v w : ZMod p) - (colour rows v u : ZMod p)).val
    let i := ((colour rows v w : ZMod p) - (colour rows v u : ZMod p)).val
    have hi : (colour rows v u+i)%p = colour rows v w := add_residue hb
    by_contra! hlt
    change i < q at hlt
    by_cases hz : i = 0
    · rw [hz, Nat.add_zero, Nat.mod_eq_of_lt ha] at hi
      rw [hi, hib] at hia
      have hw : w=u := Fin.ext hia
      exact hef (Subtype.ext (heu.symm.trans (hw ▸ hfw)))
    · have hbad := hgap ⟨i,hlt⟩ (Nat.pos_of_ne_zero hz)
      change n ≤ byteAt inverse v.val ((colour rows v u+i)%p) at hbad
      rw [hi, hib] at hbad
      exact (Nat.not_le_of_gt w.isLt) hbad

theorem bounds_of_card {n p q e : ℕ} [NeZero p] {G : SimpleGraph (Fin n)}
    [Fintype G.edgeSet] {rows inverse : Array ℕ}
    (h : ∀ v, ValidAt G p q rows inverse v) (hn : 2 ≤ n) (hq : 0 < q) (hqp : q ≤ p)
    (he : Fintype.card G.edgeSet = e) :
    (e : ℝ)/((n/2 : ℕ) : ℝ) ≤ circularChromaticIndex G ∧
    circularChromaticIndex G ≤ (p : ℝ)/q := by
  let c := (integerColoring h).toReal hq hqp
  refine ⟨?_,circularChromaticIndex_le_of_coloring c⟩
  apply le_csInf
  · exact ⟨_, ⟨c⟩⟩
  · intro r hr
    have hi := hr.some.counting_bound
    rw [he, Fintype.card_fin] at hi
    have hm : 0 < ((n/2 : ℕ) : ℝ) := by exact_mod_cast (show 0< n/2 by omega)
    exact (div_le_iff₀ hm).mpr hi

theorem index_bounds {n p q : ℕ} [NeZero p] {F : Finset (Sym2 (Fin n))} {rows inverse : Array ℕ}
    (h : ∀ v, RowValid F p q rows inverse v) (hn : 2 ≤ n) (hq : 0 < q) (hqp : q ≤ p)
    (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    ((n.choose 2 - F.card : ℕ) : ℝ)/((n/2 : ℕ) : ℝ) ≤ circularChromaticIndex (graph n F) ∧
    circularChromaticIndex (graph n F) ≤ (p : ℝ)/q :=
  bounds_of_card h hn hq hqp (card_edges F hF)

end CircularIndex.Deleted
end

-- ===== from sc/lean/Conjectures/CircularDeletedWitness11.lean =====
section
/-! Labelled colourings on 11 vertices in the repository certificate. -/

namespace CircularIndex.Deleted

namespace Witness10

def deleted : Finset (Sym2 (Fin 11)) := {s(0,1), s(2,3)}

private def rows_CircularDeletedWitness11 : Array ℕ := #[
  0x19070e0a161d120300ffff,
  0x20a140d1f1118061cffff,
  0xb041107190e15ffffffff,
  0x1f0d171009141bffffffff,
  0xf011e040c08ffffffffff,
  0x5170b1a02ffffffffffff,
  0x1c100513ffffffffffffff,
  0x161e01ffffffffffffffff,
  0x81affffffffffffffffff,
  0x13ffffffffffffffffffff,
  0xffffffffffffffffffffff]

private def inverse_CircularDeletedWitness11 : Array ℕ := #[
  0xffff05ffffff0affff06ffffff04ffffff08ffffff07ffff09ffffff03ffff02,
  0x6ffff02ffffff04ffffff08ffff05ffffff07ffff09ffffff03ffffff0affff,
  0xffffff01ffff06ffffff04ffffff08ffff05ffff0affffff07ffff09ffffff00,
  0xaffffff04ffffff08ffff05ffffff07ffff09ffffff06ffff01ffff00ffffff,
  0xff08ffff03ffff01ffff02ffff00ffff0affff06ffffff05ffffff07ffff09ff,
  0xffff00ffff07ffff09ffff03ffff01ffff02ffff08ffff04ffff0affff06ffff,
  0x1ffff0affff02ffff00ffff07ffff09ffffff04ffff03ffffff08ffff05ffff,
  0xff09ffffff05ffffff0affff06ffff03ffff01ffff00ffff02ffff04ffff08ff,
  0xff04ffffff09ffff03ffff01ffff02ffff00ffff05ffff0affff06ffffff07ff,
  0xff07ffffff08ffff05ffffff0affff06ffff03ffff01ffff00ffff02ffff04ff,
  0x3ffff06ffff00ffff07ffff09ffffff04ffffff02ffff08ffff05ffff01ffff]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem checked_CircularDeletedWitness11 : ∀ v, RowValid deleted 32 3 rows_CircularDeletedWitness11 inverse_CircularDeletedWitness11 v := by decide +kernel

/-- The density lower bound and the circular colouring of the labelled graph. -/
theorem bounds :
    (53 : ℝ)/5 ≤ circularChromaticIndex (graph 11 deleted) ∧
    circularChromaticIndex (graph 11 deleted) ≤ (32 : ℝ)/3 := by
  have hF : ∀ a ∈ deleted, ¬a.IsDiag := by
    simp only [deleted, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      Sym2.mk_isDiag_iff]
    decide +kernel
  have c := index_bounds checked_CircularDeletedWitness11 (by decide +kernel) (by decide +kernel) (by decide +kernel) hF
  have hc : (Nat.choose 11 2 - deleted.card : ℕ) = 53 := by decide +kernel
  rw [hc] at c
  exact c

theorem upper_half :
    (∀ w, (graph 11 deleted).degree w ≤ 10) ∧
    (graph 11 deleted).degree 4 = 10 ∧
    (10 : ℝ)+1/2 < circularChromaticIndex (graph 11 deleted) ∧
    circularChromaticIndex (graph 11 deleted) < 11 := by
  refine ⟨fun w => ?_,degree_at_uncovered deleted 4 ?_,?_,?_⟩
  · have h := (graph 11 deleted).degree_lt_card_verts w
    rw [Fintype.card_fin] at h
    omega
  · simp only [deleted, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Sym2.mem_iff]
    decide +kernel
  · exact lt_of_lt_of_le (by norm_num) bounds.1
  · exact lt_of_le_of_lt bounds.2 (by norm_num)

end Witness10






end CircularIndex.Deleted
end

-- ===== from sc/lean/Conjectures/CircularDeletedWitness15.lean =====
section
/-! Labelled colourings on 15 vertices in the repository certificate. -/

namespace CircularIndex.Deleted

namespace Witness21

def deleted : Finset (Sym2 (Fin 15)) := {s(0,1), s(2,3), s(4,5)}

private def rows_CircularDeletedWitness15 : Array ℕ := #[
  0x1418102506031f0d0a221c2800ffff,
  0x111b072803180a000d2515211effff,
  0xe150a22291b0726041812ffffffff,
  0x171e132b0c061003241b09ffffffff,
  0x10c2005260f19232affffffffffff,
  0xb0f041f1215012907ffffffffffff,
  0x27210116191e1310ffffffffffffff,
  0x1a061d13200916ffffffffffffffff,
  0x42a0d1c2327ffffffffffffffffff,
  0x2112240c00ffffffffffffffffffff,
  0x1d09160fffffffffffffffffffffff,
  0x80219ffffffffffffffffffffffff,
  0x2a27ffffffffffffffffffffffffff,
  0x24ffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffff]

private def inverse_CircularDeletedWitness15 : Array ℕ := #[
  0xffffff03ffff0bffff05ffff08ffff04ffffff0dffffff0effffff0cffff07ffff06ffffff0affff09ffff02,
  0xffffff0bffff05ffffff03ffff02ffff0dffff09ffff04ffffff0effffff06ffff08ffff0cffffff0affff07,
  0xffff0affff07ffffff0bffffff01ffff09ffff05ffff0dffff04ffffff0effffff0cffff08ffff06ffffff00,
  0xbffff00ffffff06ffff01ffff0dffff05ffffff0effffff0cffff08ffffff0affff04ffff09ffff07ffffff,
  0xff06ffffff0affff07ffff0cffffff00ffff08ffffff01ffff02ffff09ffff0dffff03ffffff0bffffff0eff,
  0xffff07ffffff01ffff00ffff0bffffff03ffff02ffff09ffff0affff0dffffff0effffff06ffff0cffff08ff,
  0xff04ffff0effff03ffff0dffff09ffffffff0affff0bffff08ffff07ffff01ffff00ffff05ffff02ffff0cff,
  0xffff05ffff02ffff04ffff0affff0cffff0effffff08ffff0bffff06ffff00ffffff09ffff0dffff03ffff01,
  0xff0dffff09ffffff0affffff00ffff0bffff04ffff07ffff06ffff03ffff0cffff01ffff02ffff0effff05ff,
  0xffffffff08ffff0cffff0effff06ffff02ffff01ffff05ffff0dffff04ffff0bffff07ffff03ffff00ffff0a,
  0xffff02ffff04ffff08ffff07ffff0effffff06ffff0cffffff05ffff0bffff03ffff0dffff00ffff01ffff09,
  0x3ffff01ffff00ffff02ffff05ffff08ffff0cffff06ffff07ffffff0affff09ffffff0effff04ffff0dffff,
  0xff0effff0dffff09ffffff04ffff07ffffff0bffff0affff03ffff00ffff08ffff02ffff01ffff05ffff06ff,
  0xff08ffff0cffff0effff06ffff03ffff01ffff00ffff02ffff09ffff05ffff04ffff0affff07ffffff0bffff,
  0xff0cffff06ffff0dffff09ffffff0affff07ffff03ffff00ffff01ffff02ffff05ffff0bffffff08ffff04ff]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem checked_CircularDeletedWitness15 : ∀ v, RowValid deleted 44 3 rows_CircularDeletedWitness15 inverse_CircularDeletedWitness15 v := by decide +kernel

/-- The density lower bound and the circular colouring of the labelled graph. -/
theorem bounds :
    (102 : ℝ)/7 ≤ circularChromaticIndex (graph 15 deleted) ∧
    circularChromaticIndex (graph 15 deleted) ≤ (44 : ℝ)/3 := by
  have hF : ∀ a ∈ deleted, ¬a.IsDiag := by
    simp only [deleted, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      Sym2.mk_isDiag_iff]
    decide +kernel
  have c := index_bounds checked_CircularDeletedWitness15 (by decide +kernel) (by decide +kernel) (by decide +kernel) hF
  have hc : (Nat.choose 15 2 - deleted.card : ℕ) = 102 := by decide +kernel
  rw [hc] at c
  exact c

theorem upper_half :
    (∀ w, (graph 15 deleted).degree w ≤ 14) ∧
    (graph 15 deleted).degree 6 = 14 ∧
    (14 : ℝ)+1/2 < circularChromaticIndex (graph 15 deleted) ∧
    circularChromaticIndex (graph 15 deleted) < 15 := by
  refine ⟨fun w => ?_,degree_at_uncovered deleted 6 ?_,?_,?_⟩
  · have h := (graph 15 deleted).degree_lt_card_verts w
    rw [Fintype.card_fin] at h
    omega
  · simp only [deleted, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Sym2.mem_iff]
    decide +kernel
  · exact lt_of_lt_of_le (by norm_num) bounds.1
  · exact lt_of_le_of_lt bounds.2 (by norm_num)

end Witness21

end CircularIndex.Deleted
end

-- ===== from sc/lean/Conjectures/CircularDeletedWitness19.lean =====
section
/-! Labelled colourings on 19 vertices in the repository certificate. -/

namespace CircularIndex.Deleted

namespace Witness27

def deleted : Finset (Sym2 (Fin 19)) := {s(0,1), s(2,3), s(4,5), s(6,7)}

private def rows_CircularDeletedWitness19 : Array ℕ := #[
  0x25041c08351215192b0c222e311f0f2800ffff,
  0xa33072e1b211e010d15042b2427361811ffff,
  0x32142d0e0324270a352007171a2a1dffffffff,
  0x421360b2f151207322c011b1e0f24ffffffff,
  0x132d19020c270930160633212affffffffffff,
  0x19303337122d0c1622091c0306ffffffffffff,
  0x2e271634090c2110000313ffffffffffffffff,
  0x280d0a31001e0613253510ffffffffffffffff,
  0x160a0d252c36301f1929ffffffffffffffffff,
  0x1c182312320f00262fffffffffffffffffffff,
  0x1f1013280609031cffffffffffffffffffffff,
  0xd36042229332dffffffffffffffffffffffff,
  0x35242a180f1bffffffffffffffffffffffffff,
  0x12a300518ffffffffffffffffffffffffffff,
  0x221e2615ffffffffffffffffffffffffffffff,
  0x2b1b1fffffffffffffffffffffffffffffffff,
  0x1001ffffffffffffffffffffffffffffffffff,
  0x7ffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffff]

private def inverse_CircularDeletedWitness19 : Array ℕ := #[
  0xffff0effffff06ffff07ffff0affff03ffff12ffff08ffff05ffff10ffff0bffffff0cffff0dffff04ffff09ffffff0fffffff11ffffff02,
  0xff04ffff11ffffffff0fffff07ffffff05ffff06ffff0dffff0cffff0effff03ffff09ffffff02ffffff0affff12ffff10ffff08ffff0bff,
  0xffff0affff12ffffffff10ffff05ffff0cffff0dffffff09ffff04ffff06ffff07ffff11ffff01ffff0fffffff0bffff08ffffff0effff00,
  0xff10ffffff0affff0effff09ffffff00ffffff04ffff11ffff06ffff07ffff01ffff0dffff0cffff05ffffff0fffffff0bffff12ffff08ff,
  0xff01ffff08ffff0bffff11ffff06ffff0dffff03ffff07ffffff02ffffff10ffff0affff12ffffff00ffff0effff0cffff09ffffff0fffff,
  0xfffffff10ffff11ffff0dffff02ffff01ffffffff0affff00ffff08ffff12ffff0bffffff0effff03ffff0cffff09ffff06ffff07ffffff,
  0xffffff0fffff00ffff12ffffff04ffff11ffff01ffff0cffff03ffffff02ffffff10ffff08ffff0bffffff0dffff0effff05ffff09ffff0a,
  0xffff09ffffff0fffff00ffff01ffff12ffff0affffff04ffff0dffff03ffffff02ffffff0bffff08ffff11ffff10ffffff0cffff05ffff0e,
  0xff0dffff04ffff0cffffff0effff09ffffff0fffff00ffff0bffff05ffff0affff12ffff06ffff07ffff10ffff11ffff02ffff01ffff03ff,
  0xffff07ffff0effff0affff03ffff08ffff0bffff10ffff02ffffff12ffffff11ffff01ffff0fffff0dffff00ffff05ffff04ffff06ffff0c,
  0xffff02ffff03ffff09ffffff00ffff0fffff07ffff05ffff12ffff0bffff08ffff04ffff10ffff11ffff01ffffff0dffff0effff0cffff06,
  0xff11ffff0dffff04ffff0cffffff0effff09ffffff0fffff08ffff0affff00ffff05ffff07ffff06ffff12ffff02ffff03ffff10ffff01ff,
  0xffff12ffffffff08ffff0bffff10ffff02ffff11ffff06ffff01ffff0dffff0fffff00ffff03ffff0effff05ffff04ffff07ffff0affff09,
  0xff08ffff0bffff10ffff05ffff11ffff04ffff02ffff01ffff07ffff0cffff0effff03ffff00ffff09ffff06ffff0affffff0fffffff12ff,
  0xffff00ffff09ffff03ffff08ffff0bffff10ffffff12ffffff11ffff01ffff0dffff0fffff05ffff0cffff04ffff06ffff0affff02ffff07,
  0x5ffff06ffff07ffff01ffff12ffff0affff08ffff0bffff10ffffff11ffff0cffff0effff09ffffff02ffff03ffff00ffff0dffff04ffff,
  0xff03ffff05ffff0dffff02ffff0cffffff0effff09ffffff0fffff00ffff04ffff06ffff0affff12ffff08ffff07ffff01ffff0bffff11ff,
  0xff0bffff01ffff05ffff04ffff0dffff06ffff0cffff03ffff0effff0fffff09ffffff02ffffff0affff07ffff08ffff12ffff00ffff10ff,
  0xffff0cffff02ffffff06ffff0fffff07ffff00ffff0effff0affff09ffff05ffff08ffff04ffff10ffff0bffff01ffff11ffff03ffff0dff]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem checked_CircularDeletedWitness19 : ∀ v, RowValid deleted 56 3 rows_CircularDeletedWitness19 inverse_CircularDeletedWitness19 v := by decide +kernel

/-- The density lower bound and the circular colouring of the labelled graph. -/
theorem bounds :
    (167 : ℝ)/9 ≤ circularChromaticIndex (graph 19 deleted) ∧
    circularChromaticIndex (graph 19 deleted) ≤ (56 : ℝ)/3 := by
  have hF : ∀ a ∈ deleted, ¬a.IsDiag := by
    simp only [deleted, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      Sym2.mk_isDiag_iff]
    decide +kernel
  have c := index_bounds checked_CircularDeletedWitness19 (by decide +kernel) (by decide +kernel) (by decide +kernel) hF
  have hc : (Nat.choose 19 2 - deleted.card : ℕ) = 167 := by decide +kernel
  rw [hc] at c
  exact c

theorem upper_half :
    (∀ w, (graph 19 deleted).degree w ≤ 18) ∧
    (graph 19 deleted).degree 8 = 18 ∧
    (18 : ℝ)+1/2 < circularChromaticIndex (graph 19 deleted) ∧
    circularChromaticIndex (graph 19 deleted) < 19 := by
  refine ⟨fun w => ?_,degree_at_uncovered deleted 8 ?_,?_,?_⟩
  · have h := (graph 19 deleted).degree_lt_card_verts w
    rw [Fintype.card_fin] at h
    omega
  · simp only [deleted, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Sym2.mem_iff]
    decide +kernel
  · exact lt_of_lt_of_le (by norm_num) bounds.1
  · exact lt_of_le_of_lt bounds.2 (by norm_num)

end Witness27

end CircularIndex.Deleted
end

-- ===== from sc/lean/Conjectures/CircularDeletedWitness23.lean =====
section
/-! Labelled colourings on 23 vertices in the repository certificate. -/

namespace CircularIndex.Deleted

namespace Witness28

def deleted : Finset (Sym2 (Fin 23)) := {s(0,1), s(2,3), s(4,5), s(6,7), s(8,9)}

private def rows_CircularDeletedWitness23 : Array ℕ := #[
  0x3e37270a16333a060d1d202a130324192d41103000ffff,
  0x23402a1d2e08370c133d1a05313a27430f20160234ffff,
  0x1d212407311a2e412b3a04270d100a3d371713ffffffff,
  0x2943182c1f360515330b0e39251c3c08401122ffffffff,
  0x2f050142253f28321f2b3c361909391c0cffffffffffff,
  0x3b1404230a26313e07371d1a010d2d2934ffffffffffff,
  0x203a122619303d09164323021c062affffffffffffffff,
  0x2602152f220b401239052c0e1f3633ffffffffffffffff,
  0x1a17303f0d1d43031014362107ffffffffffffffffffff,
  0x2c3d332913231f001940263016ffffffffffffffffffff,
  0x42b3f35104222280a2e393cffffffffffffffffffffff,
  0x11242d1442170b1e3f0833ffffffffffffffffffffffff,
  0x140b42173f29082f0111ffffffffffffffffffffffffff,
  0x1731211a340e022528ffffffffffffffffffffffffffff,
  0x422e36041c3c2522ffffffffffffffffffffffffffffff,
  0x351b0f383b2c18ffffffffffffffffffffffffffffffff,
  0xe341b112b14ffffffffffffffffffffffffffffffffff,
  0x111392004ffffffffffffffffffffffffffffffffffff,
  0x38280701ffffffffffffffffffffffffffffffffffffff,
  0x320e3cffffffffffffffffffffffffffffffffffffffff,
  0xb1effffffffffffffffffffffffffffffffffffffffff,
  0x8ffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffff]

private def inverse_CircularDeletedWitness23 : Array ℕ := #[
  0xffff05ffff16ffffff10ffff15ffffff11ffff03ffff06ffff0bffff14ffff08ffffff0cffff0dffffff07ffff12ffff0affff04ffff0effff13ffffff0fffff09ffff02,
  0x7ffff15ffff0dffff09ffff10ffff02ffff0affff12ffffff14ffff08ffffff16ffff05ffff13ffff0cffffff04ffff0effffff06ffff0fffffff11ffff0bffff03ffff,
  0xffff0fffffff07ffff0dffff06ffff01ffff12ffff10ffff0effffff0bffff14ffff15ffffff16ffff11ffff05ffffff04ffff09ffff0affff08ffff13ffff0cffffff00,
  0x15ffff06ffffff08ffff0bffff11ffff0effff00ffffff13ffff16ffffff0affff04ffff12ffff09ffffff14ffff0fffffff05ffff0cffff0dffff07ffff10ffff01ffff,
  0xff13ffff11ffff0cffff08ffff0bffffff0fffff16ffffff0dffff10ffff12ffff03ffff0effff07ffff0affff01ffff02ffff00ffffff06ffff09ffffff15ffffff14ff,
  0xffff00ffff0fffff16ffffff0dffff06ffff10ffffff08ffffff07ffff11ffff13ffff01ffff0cffff0bffff02ffff15ffff03ffffff09ffff12ffff0effff14ffff0aff,
  0xdffff03ffff10ffff15ffff02ffff05ffffff11ffff00ffff08ffffff13ffff0cffff16ffffff0affff12ffff0effffff14ffff01ffff04ffff0fffff09ffffff0bffff,
  0x1ffff10ffff02ffffff0effff09ffff08ffffff13ffff0cffff05ffff16ffffff12ffff0affff04ffff00ffffff14ffff0fffffff0bffff11ffff03ffff0dffff15ffff,
  0x10ffffff13ffff03ffff04ffff0cffff07ffff14ffff05ffff06ffff01ffff00ffff0bffffff11ffff16ffff15ffff0dffffff0effff12ffff02ffff0affffff0fffffff,
  0xffffff0dffff15ffff01ffffff07ffff14ffff0bffffff16ffff13ffff0cffff11ffffff10ffff03ffff0effff0affff12ffff02ffff05ffffff04ffff06ffff00ffff0f,
  0xff11ffff14ffff0bffff0cffffff13ffffff01ffff0dffff15ffff0fffff03ffff10ffff07ffff06ffff04ffff09ffff00ffff12ffff02ffff0effff08ffff16ffff05ff,
  0xff12ffff0effff0affff03ffff04ffff0cffff09ffff14ffff00ffff02ffff15ffff08ffff0fffffff05ffff11ffff13ffff16ffff07ffff10ffff0dffff01ffff06ffff,
  0xff14ffff12ffff04ffff0affff08ffff0bffffff0fffff07ffff11ffff09ffff06ffff00ffff05ffff01ffff13ffff16ffff0dffff03ffff15ffff10ffffff02ffff0eff,
  0x6ffff09ffff01ffff02ffff05ffff12ffff15ffff0affff04ffff0effff0fffffff14ffffff00ffff13ffff16ffff08ffff0cffff11ffff03ffff0bffff07ffff10ffff,
  0xff16ffff0bffff11ffff07ffff14ffff03ffffffff15ffff02ffff0dffff10ffff0fffff04ffff12ffff09ffff06ffff01ffff08ffff00ffff0affff05ffff13ffff0cff,
  0xffff02ffff05ffff12ffff13ffff16ffff04ffff0cffff11ffffff0affff0dffff0effffff0bffff15ffff10ffff03ffff07ffff14ffff01ffff06ffff00ffff08ffff09,
  0x8ffff07ffff06ffff00ffff01ffff15ffff05ffff02ffff12ffff04ffff0effff0affff09ffffff14ffff0fffffff11ffff13ffff16ffff0bffff0cffff03ffff0dffff,
  0xff0affff04ffff0effff14ffff03ffff00ffff06ffffff0fffff0cffff05ffff09ffff13ffff08ffff02ffff0bffff10ffff15ffff0dffff07ffff01ffffff12ffff16ff,
  0xff0bffff0cffffff0fffff16ffffff0dffff02ffff01ffff10ffff15ffff04ffff07ffff03ffff0effff06ffff00ffff09ffff0affff08ffff05ffff14ffff11ffff13ff,
  0xff04ffff08ffff14ffffff0fffff0affff16ffff07ffff03ffff09ffff06ffff05ffff11ffff01ffff0dffff0cffff0bffff10ffff15ffffff00ffff02ffff0effff12ff,
  0xff0cffff0affff13ffff11ffff0effff09ffff08ffff0bffff01ffff00ffff02ffff0dffff15ffff10ffff03ffff07ffff06ffff0fffffff16ffffff12ffff05ffff04ff,
  0x3ffff01ffff09ffff06ffff00ffff10ffff0dffff0effff0affff12ffffff0bffff02ffff14ffff0fffffff08ffff05ffff11ffff13ffff0cffff16ffff04ffff07ffff,
  0xff0effffff00ffff05ffff12ffff0fffff13ffff04ffff09ffff03ffff07ffff01ffff06ffff02ffff08ffff0dffff0cffff0bffff10ffff14ffff15ffffff0affff11ff]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem checked_CircularDeletedWitness23 : ∀ v, RowValid deleted 68 3 rows_CircularDeletedWitness23 inverse_CircularDeletedWitness23 v := by decide +kernel

/-- The density lower bound and the circular colouring of the labelled graph. -/
theorem bounds :
    (248 : ℝ)/11 ≤ circularChromaticIndex (graph 23 deleted) ∧
    circularChromaticIndex (graph 23 deleted) ≤ (68 : ℝ)/3 := by
  have hF : ∀ a ∈ deleted, ¬a.IsDiag := by
    simp only [deleted, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      Sym2.mk_isDiag_iff]
    decide +kernel
  have c := index_bounds checked_CircularDeletedWitness23 (by decide +kernel) (by decide +kernel) (by decide +kernel) hF
  have hc : (Nat.choose 23 2 - deleted.card : ℕ) = 248 := by decide +kernel
  rw [hc] at c
  exact c

theorem upper_half :
    (∀ w, (graph 23 deleted).degree w ≤ 22) ∧
    (graph 23 deleted).degree 10 = 22 ∧
    (22 : ℝ)+1/2 < circularChromaticIndex (graph 23 deleted) ∧
    circularChromaticIndex (graph 23 deleted) < 23 := by
  refine ⟨fun w => ?_,degree_at_uncovered deleted 10 ?_,?_,?_⟩
  · have h := (graph 23 deleted).degree_lt_card_verts w
    rw [Fintype.card_fin] at h
    omega
  · simp only [deleted, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Sym2.mem_iff]
    decide +kernel
  · exact lt_of_lt_of_le (by norm_num) bounds.1
  · exact lt_of_le_of_lt bounds.2 (by norm_num)

end Witness28

end CircularIndex.Deleted
end

-- ===== from sc/lean/Conjectures/CircularTableColoring.lean =====
section
/-! Finite simple graphs specified by coloured edges, with a checked degree at every vertex. -/

namespace CircularIndex.Deleted

def tableGraph (n p : ℕ) (rows : Array ℕ) : SimpleGraph (Fin n) where
  Adj v w := v ≠ w ∧ colour rows v w < p
  symm := ⟨fun v w h => ⟨h.1.symm, (colour_comm rows v w) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n p : ℕ) (rows : Array ℕ) : DecidableRel (tableGraph n p rows).Adj :=
  fun v w => inferInstanceAs (Decidable (v ≠ w ∧ colour rows v w < p))

def countedDegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : ℕ :=
  (Finset.univ.filter (G.Adj v)).card

theorem degree_eq_counted {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    G.degree v = countedDegree G v := by
  rw [SimpleGraph.degree, G.neighborFinset_eq_filter]
  rfl

/-- Checking the degree table determines both the maximum degree and the edge count.
When edge density equals the exhibited real colouring radius the index is exact. -/
theorem table_exact {n p q d e : ℕ} [NeZero p] {rows inverse : Array ℕ}
    {degrees : Fin n → ℕ} (v₀ : Fin n)
    (hc : ∀ v, ValidAt (tableGraph n p rows) p q rows inverse v)
    (hd : ∀ v, countedDegree (tableGraph n p rows) v = degrees v)
    (hmax : ∀ v, degrees v ≤ d) (h₀ : degrees v₀ = d)
    (hE : ∑ v, degrees v = 2*e) (hm : e*q = p*(n/2))
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q ≤ p) :
    (∀ v, (tableGraph n p rows).degree v ≤ d) ∧
    (tableGraph n p rows).degree v₀ = d ∧
    circularChromaticIndex (tableGraph n p rows) = (p : ℝ)/q := by
  let G := tableGraph n p rows
  have hdegrees (v : Fin n) : G.degree v = degrees v := (degree_eq_counted _ _).trans (hd v)
  have hcount := G.sum_degrees_eq_twice_card_edges
  simp_rw [hdegrees] at hcount
  rw [hE, ← G.card_edgeSet] at hcount
  have hedge : Fintype.card G.edgeSet = e := by omega
  obtain ⟨hl,hu⟩ := bounds_of_card hc hn hq hqp hedge
  refine ⟨fun v => (hdegrees v).trans_le (hmax v), (hdegrees v₀).trans h₀, le_antisymm hu ?_⟩
  apply le_trans _ hl
  have hn' : 0 < ((n/2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n/2 by omega)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  apply (div_le_div_iff₀ hq' hn').mpr
  exact_mod_cast hm.symm.le

end CircularIndex.Deleted
end

-- ===== New for Prove2Me: a fast Boolean certificate checker for stored tables =====
section
/-! A single Boolean function `tableOK` checks a stored table: validity at every vertex,
the degree table, the maximum degree, the degree sum and the counting identity. The kernel
evaluates it once (`decide +kernel`). It walks the list of stored rows instead of indexing
the array for each pair of vertices, and it uses `Nat.beq`, `Nat.blt` and `Nat.ble`, which
the kernel evaluates directly. `table_exact_of_ok` turns its value into the conclusion of
`table_exact`. This replaces the source's `decide` over `Fin n` at every vertex. -/

namespace CircularIndex.Deleted

/-- The byte `k` of `x`, least significant first. -/
def byteOf (x k : ℕ) : ℕ := (x >>> (8 * k)) % 256

/-- `allBelow f n` is `f 0 && ... && f (n-1)`. -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => allBelow f k && f k

/-- `sumBelow f n` is `f 0 + ... + f (n-1)`. -/
def sumBelow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sumBelow f k + f k

/-- `scanList f w [x₀, x₁, ...]` is `f w x₀ && f (w+1) x₁ && ...`. -/
def scanList {α : Type} (f : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | w, x :: xs => f w x && scanList f (w+1) xs

/-- `countList f w [x₀, x₁, ...]` counts the `i` with `f (w+i) xᵢ`. -/
def countList {α : Type} (f : ℕ → α → Bool) : ℕ → List α → ℕ
  | _, [] => 0
  | w, x :: xs => (if f w x then 1 else 0) + countList f (w+1) xs

/-- The colour of `{v, w}`, given the stored row `rv` of `v` and the stored row `rw` of `w`. -/
def pairColour (v rv w rw : ℕ) : ℕ :=
  cond (Nat.blt w v) (byteOf rw v) (byteOf rv w)

/-- The colour `c` at `v` names `w` in the inverse row `iv` of `v`, and the next `q-1`
positions are free. -/
def colourOK (n p q iv w c : ℕ) : Bool :=
  Nat.beq (byteOf iv c) w && allBelow (fun i => Nat.beq i 0 || Nat.ble n (byteOf iv ((c + i) % p))) q

def pairOK (n p q v rv iv w rw : ℕ) : Bool :=
  Nat.beq w v || !(Nat.blt (pairColour v rv w rw) p) || colourOK n p q iv w (pairColour v rv w rw)

def isNbr (p v rv w rw : ℕ) : Bool :=
  !(Nat.beq w v) && Nat.blt (pairColour v rv w rw) p

/-- The check at vertex `v`, given its stored row, inverse row and degree `x`. -/
def vertexOK (n p q d : ℕ) (R : List ℕ) (v : ℕ) (x : ℕ × ℕ × ℕ) : Bool :=
  scanList (fun w rw => pairOK n p q v x.1 x.2.1 w rw) 0 R &&
    Nat.beq (countList (fun w rw => isNbr p v x.1 w rw) 0 R) x.2.2 && Nat.ble x.2.2 d

/-- The whole certificate. -/
def tableOK (n p q d e : ℕ) (rows inverse degrees : Array ℕ) : Bool :=
  Nat.beq rows.size n && Nat.beq inverse.size n && Nat.beq degrees.size n &&
    scanList (vertexOK n p q d rows.toList) 0 (rows.toList.zip (inverse.toList.zip degrees.toList)) &&
    Nat.beq (degrees[0]?.getD 0) d && Nat.beq (sumBelow (fun v => degrees[v]?.getD 0) n) (2*e) &&
    Nat.beq (e*q) (p*(n/2)) && Nat.ble 2 n && Nat.blt 0 q && Nat.ble q p

theorem allBelow_iff (f : ℕ → Bool) (n : ℕ) :
    allBelow f n = true ↔ ∀ k < n, f k = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact h1 k hk
      · exact h2
    · intro h
      exact ⟨fun k hk => h k (by omega), h n (by omega)⟩

theorem sumBelow_eq (f : ℕ → ℕ) (n : ℕ) : sumBelow f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih => rw [sumBelow, ih, Finset.sum_range_succ]

theorem scanList_iff {α : Type} (f : ℕ → α → Bool) (L : List α) (w : ℕ) :
    scanList f w L = true ↔ ∀ i (h : i < L.length), f (w+i) L[i] = true := by
  induction L generalizing w with
  | nil => simp [scanList]
  | cons x xs ih =>
    simp only [scanList, Bool.and_eq_true, ih, List.length_cons]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | zero => simpa using h1
      | succ i =>
        have := h2 i (by omega)
        rw [show w + (i+1) = w + 1 + i by omega]
        simpa using this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
      have := h (i+1) (by omega)
      rw [show w + (i+1) = w + 1 + i by omega] at this
      simpa using this

theorem countList_eq {α : Type} (f : ℕ → α → Bool) (g : ℕ → Bool) (L : List α) (w : ℕ)
    (h : ∀ i (hi : i < L.length), f (w+i) L[i] = g (w+i)) :
    countList f w L = ∑ i ∈ Finset.range L.length, if g (w+i) = true then 1 else 0 := by
  induction L generalizing w with
  | nil => simp [countList]
  | cons x xs ih =>
    rw [countList, List.length_cons, Finset.sum_range_succ', add_comm]
    have h0 : f w x = g w := h 0 (by simp)
    rw [h0, ih (w+1) (fun i hi => by
      have := h (i+1) (by simp; omega)
      rw [show w + (i+1) = w + 1 + i by omega] at this
      simpa using this)]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show w + 1 + i = w + (i+1) by omega]

theorem byteAt_eq (rows : Array ℕ) (r c : ℕ) : byteAt rows r c = byteOf (rows[r]?.getD 0) c := rfl

theorem pairColour_eq {n : ℕ} (rows : Array ℕ) (v w : Fin n) :
    pairColour v.val (rows[v.val]?.getD 0) w.val (rows[w.val]?.getD 0) = colour rows v w := by
  unfold pairColour colour
  rw [byteAt_eq]
  by_cases h : w.val < v.val
  · have hb : Nat.blt w.val v.val = true := Nat.blt_eq.mpr h
    rw [hb, cond_true, min_eq_right (Nat.le_of_lt h), max_eq_left (Nat.le_of_lt h)]
  · have hb : Nat.blt w.val v.val = false := by
      rw [Bool.eq_false_iff]; intro h'; exact h (Nat.blt_eq.mp h')
    rw [hb, cond_false, min_eq_left (by omega), max_eq_right (by omega)]

theorem toList_getElem_eq {a : Array ℕ} {i : ℕ} (h : i < a.toList.length) :
    a.toList[i] = a[i]?.getD 0 := by
  have h' : i < a.size := by simpa using h
  simp [Array.getElem?_eq_getElem h']

/-- The table's certificate gives every hypothesis of `table_exact`. -/
theorem table_hyps_of_ok {n p q d e : ℕ} {rows inverse degrees : Array ℕ}
    (h : tableOK n p q d e rows inverse degrees = true) :
    (∀ v, ValidAt (tableGraph n p rows) p q rows inverse v) ∧
    (∀ v : Fin n, countedDegree (tableGraph n p rows) v = degrees[v.val]?.getD 0) ∧
    (∀ v : Fin n, degrees[v.val]?.getD 0 ≤ d) ∧ degrees[0]?.getD 0 = d ∧
    (∑ v : Fin n, degrees[v.val]?.getD 0 = 2*e) ∧ e*q = p*(n/2) ∧ 2 ≤ n ∧ 0 < q ∧ q ≤ p := by
  simp only [tableOK, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hi⟩, hd⟩, hscan⟩, h0⟩, hsum⟩, hm⟩, hn⟩, hq⟩, hqp⟩ := h
  rw [scanList_iff] at hscan
  have hlen : (rows.toList.zip (inverse.toList.zip degrees.toList)).length = n := by
    simp [hr, hi, hd]
  have hv (v : Fin n) : vertexOK n p q d rows.toList v.val
      (rows[v.val]?.getD 0, inverse[v.val]?.getD 0, degrees[v.val]?.getD 0) = true := by
    have := hscan v.val (by rw [hlen]; exact v.isLt)
    simp only [List.getElem_zip, Nat.zero_add] at this
    rwa [toList_getElem_eq, toList_getElem_eq, toList_getElem_eq] at this
  have hR : rows.toList.length = n := by simp [hr]
  have hrow (w : Fin n) : rows.toList[w.val]'(by rw [hR]; exact w.isLt) = rows[w.val]?.getD 0 :=
    toList_getElem_eq _
  refine ⟨?_, ?_, ?_, h0, ?_, hm, hn, hq, hqp⟩
  · intro v w hvw
    have hall := (hv v)
    simp only [vertexOK, Bool.and_eq_true, scanList_iff] at hall
    have hpw := hall.1.1 w.val (by rw [hR]; exact w.isLt)
    simp only [Nat.zero_add] at hpw
    rw [hrow w] at hpw
    have hne : Nat.beq w.val v.val = false := by
      rw [Bool.eq_false_iff]; intro h'
      exact hvw.1 (Fin.ext (Nat.eq_of_beq_eq_true h')).symm
    have hlt : colour rows v w < p := hvw.2
    have hblt : Nat.blt (colour rows v w) p = true := Nat.blt_eq.mpr hlt
    simp only [pairOK, pairColour_eq, hne, hblt, Bool.false_or, Bool.not_true,
      colourOK, Bool.and_eq_true, Nat.beq_eq, allBelow_iff] at hpw
    refine ⟨hlt, hpw.1, fun i hi => ?_⟩
    have := hpw.2 i.val i.isLt
    simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at this
    exact this.resolve_left (by omega)
  · intro v
    have hall := (hv v)
    simp only [vertexOK, Bool.and_eq_true, Nat.beq_eq] at hall
    rw [← hall.1.2, countList_eq _ (fun w => decide (w ≠ v.val ∧ w < n ∧
        ∃ hw : w < n, colour rows v ⟨w, hw⟩ < p)) _ _ ?_]
    · simp only [Nat.zero_add]
      rw [countedDegree, Finset.card_filter, hR,
        ← Fin.sum_univ_eq_sum_range (fun w => if decide (w ≠ v.val ∧ w < n ∧
          ∃ hw : w < n, colour rows v ⟨w, hw⟩ < p) = true then 1 else 0) n]
      refine Finset.sum_congr rfl fun w _ => ?_
      congr 1
      simp only [decide_eq_true_eq, eq_iff_iff]
      change v ≠ w ∧ colour rows v w < p ↔ _
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (Fin.ext h).symm, w.isLt, w.isLt, h2⟩
      · rintro ⟨h1, _, _, h2⟩; exact ⟨fun h => h1 (congrArg Fin.val h).symm, h2⟩
    · intro i hi
      simp only [Nat.zero_add]
      have hin : i < n := by rw [← hR]; exact hi
      rw [toList_getElem_eq]
      simp only [isNbr]
      rw [pairColour_eq rows v ⟨i, hin⟩]
      by_cases hiv : i = v.val
      · have : Nat.beq i v.val = true := Nat.beq_eq.mpr hiv
        simp [hiv]
      · have : Nat.beq i v.val = false := by
          rw [Bool.eq_false_iff]; intro h'; exact hiv (Nat.eq_of_beq_eq_true h')
        rw [this]
        by_cases hc : colour rows v ⟨i, hin⟩ < p
        · simp [hc, hiv, hin, Nat.blt_eq.mpr hc]
        · have : Nat.blt (colour rows v ⟨i, hin⟩) p = false := by
            rw [Bool.eq_false_iff]; intro h'; exact hc (Nat.blt_eq.mp h')
          simp only [this, Bool.not_false, Bool.true_and, Bool.false_eq, decide_eq_false_iff_not]
          rintro ⟨_, _, _, h2⟩
          exact hc h2
  · intro v
    have hall := (hv v)
    simp only [vertexOK, Bool.and_eq_true, Nat.ble_eq] at hall
    exact hall.2
  · rw [Fin.sum_univ_eq_sum_range (fun w => degrees[w]?.getD 0) n, ← sumBelow_eq]
    exact hsum

/-- The conclusion of `table_exact` from the certificate. -/
theorem table_exact_of_ok {n p q d e : ℕ} [NeZero p] {rows inverse degrees : Array ℕ}
    (h : tableOK n p q d e rows inverse degrees = true) (v₀ : Fin n) (hv₀ : v₀.val = 0) :
    (∀ v, (tableGraph n p rows).degree v ≤ d) ∧
    (tableGraph n p rows).degree v₀ = d ∧
    circularChromaticIndex (tableGraph n p rows) = (p : ℝ)/q := by
  obtain ⟨hc, hd, hmax, h0, hE, hm, hn, hq, hqp⟩ := table_hyps_of_ok h
  exact table_exact (degrees := fun w => degrees[w.val]?.getD 0) v₀ hc hd hmax
    (by simp only [hv₀]; exact h0) hE hm hn hq hqp

end CircularIndex.Deleted
end


-- ===== from sc/lean/Conjectures/CircularInsertionDegree21.lean =====
section
/-! The nonregular 31-vertex graph with 1 insertion blocks from the Section 7 certificate, at parameter 5. -/

namespace CircularIndex.Deleted.Degree21

def rows : Array ℕ := #[
  0x1916ff13100d0affffff03ff28253e1c3b380007ffffff34312e2bff221fff,
  0x1cff19161310ffffff09ff2e2b0622033e000dffffff3a373431ff2825ffff,
  0xff1f1c1916ffffff0f0234310c280906ff13ffffff403d3a37ff2e2bffffff,
  0x25221f1cffffff15023a37122e0f0cff19ffffff0805403dff3431ffffffff,
  0x282522ffffff1bff403d18341512ff1fffffff0e0b0805023a37ffffffffff,
  0x2b28ffffff21ff08051e3a1b18ff25ffffff14110e0b02403dffffffffffff,
  0x2effffff27ff0e0b2440211eff2bffffff1a171411020805ffffffffffffff,
  0xffffff2dff14112a082724ff31ffffff201d1a17ff0e0bffffffffffffffff,
  0xffff33ff1a17300e2d2aff37ffffff2623201dff1411ffffffffffffffffff,
  0xff39ff201d36143330ff3dffffff2c292623ff1a17ffffffffffffffffffff,
  0x3f0126233c1a3936ff05ffffff322f2c29ff201dffffffffffffffffffffff,
  0x12c2904203f3cff0bffffff3835322fff2623ffffffffffffffffffffffff,
  0x322f0a260704ff11ffffff3e3b3835ff2c29ffffffffffffffffffffffffff,
  0x35102c0d0aff17ffffff06033e3bff322fffffffffffffffffffffffffffff,
  0x16321310ff1dffffff0c090603003835ffffffffffffffffffffffffffffff,
  0x381916ff23ffffff120f0c09003e3bffffffffffffffffffffffffffffffff,
  0x1f1cff29ffffff1815120f000603ffffffffffffffffffffffffffffffffff,
  0x22ff2fffffff1e1b1815ff0c09ffffffffffffffffffffffffffffffffffff,
  0xff35ffffff24211e1bff120fffffffffffffffffffffffffffffffffffffff,
  0x3bffffff2a272421ff1815ffffffffffffffffffffffffffffffffffffffff,
  0xffffff302d2a27ff1e1bffffffffffffffffffffffffffffffffffffffffff,
  0xffff3633302dff2421ffffffffffffffffffffffffffffffffffffffffffff,
  0xff3c393633ff2a27ffffffffffffffffffffffffffffffffffffffffffffff,
  0x43f3c3901302dffffffffffffffffffffffffffffffffffffffffffffffff,
  0x7043f013633ffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xa07013c39ffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xdff043fffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff0a07ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x100dffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x13ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]

private def inverse_CircularInsertionDegree21 : Array ℕ := #[
  0xffff10ffff0effff0dffffff07ffff06ffff05ffff04ffff12ffff11ffff02ffff01ffff0fffff1effff1dffff1bffff1affff19ffff18ffff0bffffff14ffff0c,
  0xffff0effffff08ffff07ffff06ffff05ffff13ffff12ffff03ffff02ffff10ffff00ffff1effff1cffff1bffff1affff19ffff0cffffff15ffff11ffff0fffff0d,
  0x9ffff08ffff07ffff06ffff14ffff13ffff04ffff03ffff11ffff01ffff00ffff1dffff1cffff1bffff1affff0dffffff16ffff12ffff10ffff0fffffff15ffff,
  0x8ffff07ffff15ffff14ffff05ffff04ffff12ffff02ffff01ffff1effff1dffff1cffff1bffff0effffff17ffff13ffff11ffff10ffffff0affff09ffff16ffff,
  0x16ffff15ffff06ffff05ffff13ffff03ffff02ffff00ffff1effff1dffff1cffff0fffffff18ffff14ffff12ffff11ffffff0bffff0affff09ffff08ffff07ffff,
  0x7ffff06ffff14ffff04ffff03ffff01ffff00ffff1effff1dffff10ffffff19ffff15ffff13ffff12ffffff0cffff0bffff0affff09ffff17ffff16ffff08ffff,
  0x15ffff05ffff04ffff02ffff01ffff00ffff1effff11ffffff1affff16ffff14ffff13ffffff0dffff0cffff0bffff0affff18ffff17ffff08ffff07ffff09ffff,
  0x5ffff03ffff02ffff01ffff00ffff12ffffff1bffff17ffff15ffff14ffffff0effff0dffff0cffff0bffff19ffff18ffff09ffff08ffff16ffff06ffff04ffff,
  0x3ffff02ffff01ffff13ffffff1cffff18ffff16ffff15ffffff0fffff0effff0dffff0cffff1affff19ffff0affff09ffff17ffff07ffff06ffff04ffff05ffff,
  0x2ffff14ffffff1dffff19ffff17ffff16ffffff10ffff0fffff0effff0dffff1bffff1affff0bffff0affff18ffff08ffff07ffff05ffff04ffff03ffff06ffff,
  0xff1effff1affff18ffff17ffffff11ffff10ffff0fffff0effff1cffff1bffff0cffff0bffff19ffff09ffff08ffff06ffff05ffff04ffff03ffff15ffffff1dff,
  0xff19ffff18ffffff12ffff11ffff10ffff0fffff1dffff1cffff0dffff0cffff1affff0affff09ffff07ffff06ffff05ffff04ffff16ffffff00ffff1bffff1eff,
  0xffff13ffff12ffff11ffff10ffff1effff1dffff0effff0dffff1bffff0bffff0affff08ffff07ffff06ffff05ffff17ffffff01ffff1cffff1affff19ffffff00,
  0xffff12ffff11ffff00ffff1effff0fffff0effff1cffff0cffff0bffff09ffff08ffff07ffff06ffff18ffffff02ffff1dffff1bffff1affffff14ffff13ffff01,
  0xffff01ffff00ffff10ffff0fffff1dffff0dffff0cffff0affff09ffff08ffff07ffff19ffffff03ffff1effff1cffff1bffffff15ffff14ffff13ffff12ffff11,
  0xffff11ffff10ffff1effff0effff0dffff0bffff0affff09ffff08ffff1affffff04ffff00ffff1dffff1cffffff16ffff15ffff14ffff13ffff02ffff01ffff12,
  0xffff00ffff0fffff0effff0cffff0bffff0affff09ffff1bffffff05ffff01ffff1effff1dffffff17ffff16ffff15ffff14ffff03ffff02ffff12ffff11ffff13,
  0xffff0fffff0dffff0cffff0bffff0affff1cffffff06ffff02ffff00ffff1effffff18ffff17ffff16ffff15ffff04ffff03ffff13ffff12ffff01ffff10ffff0e,
  0xffff0dffff0cffff0bffff1dffffff07ffff03ffff01ffff00ffffff19ffff18ffff17ffff16ffff05ffff04ffff14ffff13ffff02ffff11ffff10ffff0effff0f,
  0xffff0cffff1effffff08ffff04ffff02ffff01ffffff1affff19ffff18ffff17ffff06ffff05ffff15ffff14ffff03ffff12ffff11ffff0fffff0effff0dffff10,
  0xffffff09ffff05ffff03ffff02ffffff1bffff1affff19ffff18ffff07ffff06ffff16ffff15ffff04ffff13ffff12ffff10ffff0fffff0effff0dffff00ffffff,
  0x6ffff04ffff03ffffff1cffff1bffff1affff19ffff08ffff07ffff17ffff16ffff05ffff14ffff13ffff11ffff10ffff0fffff0effff01ffffff0affff02ffff,
  0x4ffffff1dffff1cffff1bffff1affff09ffff08ffff18ffff17ffff06ffff15ffff14ffff12ffff11ffff10ffff0fffff02ffffff0bffff07ffff05ffff03ffff,
  0xff1dffff1cffff1bffff0affff09ffff19ffff18ffff07ffff16ffff15ffff13ffff12ffff11ffff10ffff03ffffff0cffff08ffff06ffff05ffffff1effff1aff,
  0xff1cffff0bffff0affff1affff19ffff08ffff17ffff16ffff14ffff13ffff12ffff11ffff04ffffff0dffff09ffff07ffff06ffffff00ffff1effff1dffff1bff,
  0xff0bffff1bffff1affff09ffff18ffff17ffff15ffff14ffff13ffff12ffff05ffffff0effff0affff08ffff07ffffff01ffff00ffff1effff1dffff0cffff1cff,
  0xff1bffff0affff19ffff18ffff16ffff15ffff14ffff13ffff06ffffff0fffff0bffff09ffff08ffffff02ffff01ffff00ffff1effff0dffff0cffff1cffff17ff,
  0xff1affff19ffff17ffff16ffff15ffff14ffff07ffffff10ffff0cffff0affff09ffffff03ffff02ffff01ffff00ffff0effff0dffff1dffff1cffff0bffff18ff,
  0xff18ffff17ffff16ffff15ffff08ffffff11ffff0dffff0bffff0affffff04ffff03ffff02ffff01ffff0fffff0effff1effff1dffff0cffff1bffff1affff19ff,
  0xff17ffff16ffff09ffffff12ffff0effff0cffff0bffffff05ffff04ffff03ffff02ffff10ffff0fffff00ffff1effff0dffff1cffff1bffff19ffff18ffff0aff,
  0xff0affffff13ffff0fffff0dffff0cffffff06ffff05ffff04ffff03ffff11ffff10ffff01ffff00ffff0effff1dffff1cffff1affff19ffff18ffff17ffff0bff]

private def degrees : Array ℕ := #[21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21]

abbrev G := tableGraph 31 65 rows

private theorem table_checked : tableOK 31 65 3 21 325 rows inverse_CircularInsertionDegree21 degrees = true := by
  decide +kernel

theorem exact_index_and_degree :
    (∀ v, G.degree v ≤ 21) ∧ G.degree 0 = 21 ∧
    circularChromaticIndex G = (65 : ℝ)/3 := by
  have h := table_exact_of_ok table_checked 0 rfl
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2]
  norm_num

end CircularIndex.Deleted.Degree21
end

-- ===== from sc/lean/Conjectures/CircularInsertionDegree25.lean =====
section
/-! The labelled 37-vertex graph from the 1-block construction at parameter 6. -/

namespace CircularIndex.Deleted.Degree25

def rows : Array ℕ := #[
  0xff22191f1c0d0a1007ffffffffff034a282547441613ffffffffff3d4034313a372b2e00ff,
  0x281f25221310160dffffffffff09062e2b034a1c19ffffffffff43463a37403d3134ffffff,
  0x252b2819161c13ffffffffff0f0c34310906221fffffffffff494c403d4643373affffffff,
  0x312e1f1c2219ffffffffff15123a370f0c2825ffffffffff050846434c493d4002ffffffff,
  0x342522281fffffffffff1b18403d15122e2bffffffffff0b0e4c4908054346ffffffffffff,
  0x2b282e25ffffffffff211e46431b183431ffffffffff111408050e0b494c02ffffffffffff,
  0x2e342bffffffffff27244c49211e3a37ffffffffff171a0e0b14110508ffffffffffffffff,
  0x3a31ffffffffff2d2a08052724403dffffffffff1d2014111a170b0e02ffffffffffffffff,
  0x37ffffffffff33300e0b2d2a4643ffffffffff23261a17201d1114ffffffffffffffffffff,
  0xffffffffff3936141133304c49ffffffffff292c201d2623171a02ffffffffffffffffffff,
  0xffffffff3f3c1a1739360805ffffffffff2f3226232c291d20ffffffffffffffffffffffff,
  0xffffff4542201d3f3c0e0bffffffffff35382c29322f232602ffffffffffffffffffffffff,
  0xffff4b48262345421411ffffffffff3b3e322f3835292cffffffffffffffffffffffffffff,
  0xff07042c294b481a17ffffffffff414438353e3b2f3201ffffffffffffffffffffffffffff,
  0xd0a322f0704201dffffffffff474a3e3b44413538ffffffffffffffffffffffffffffffff,
  0x1038350d0a2623ffffffffff030644414a473b3e00ffffffffffffffffffffffffffffffff,
  0x3e3b13102c29ffffffffff090c4a4706034144ffffffffffffffffffffffffffffffffffff,
  0x411916322fffffffffff0f1206030c09474a00ffffffffffffffffffffffffffffffffffff,
  0x1f1c3835ffffffffff15180c09120f0306ffffffffffffffffffffffffffffffffffffffff,
  0x223e3bffffffffff1b1e120f1815090c00ffffffffffffffffffffffffffffffffffffffff,
  0x4441ffffffffff212418151e1b0f12ffffffffffffffffffffffffffffffffffffffffffff,
  0x47ffffffffff272a1e1b2421151800ffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffff2d3024212a271b1effffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffff33362a27302d212400ffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffff393c302d3633272affffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffff3f4236333c392d3002ffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff45483c39423f3336ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x4b04423f4845393c01ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xa4845044b3f42ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x44b0a07454801ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x7100d4b04ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1613070a01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x190d10ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x131601ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]

private def inverse_CircularInsertionDegree25 : Array ℕ := #[
  0xffff15ffff12ffff11ffffff08ffff09ffff05ffff04ffff07ffff06ffff02ffff03ffff14ffff13ffff23ffff21ffff20ffff22ffff10ffff0fffff1dffff1fffff1effff1cffffff16ffff01,
  0xffff12ffffff09ffff0affff06ffff05ffff08ffff07ffff03ffff04ffff15ffff14ffff24ffff22ffff21ffff23ffff11ffff10ffff1effff20ffff1fffff1dffffff17ffff16ffff13ffff00,
  0xaffff0bffff07ffff06ffff09ffff08ffff04ffff05ffff16ffff15ffff00ffff23ffff22ffff24ffff12ffff11ffff1fffff21ffff20ffff1effffff18ffff17ffff14ffff13ffffffffffff,
  0x8ffff07ffff0affff09ffff05ffff06ffff17ffff16ffff01ffff24ffff23ffff00ffff13ffff12ffff20ffff22ffff21ffff1fffffff19ffff18ffff15ffff14ffffff0bffff0cffff04ffff,
  0xbffff0affff06ffff07ffff18ffff17ffff02ffff00ffff24ffff01ffff14ffff13ffff21ffff23ffff22ffff20ffffff1affff19ffff16ffff15ffffff0cffff0dffff09ffff08ffff03ffff,
  0x7ffff08ffff19ffff18ffff03ffff01ffff00ffff02ffff15ffff14ffff22ffff24ffff23ffff21ffffff1bffff1affff17ffff16ffffff0dffff0effff0affff09ffff0cffff0bffff06ffff,
  0x1affff19ffff04ffff02ffff01ffff03ffff16ffff15ffff23ffff00ffff24ffff22ffffff1cffff1bffff18ffff17ffffff0effff0fffff0bffff0affff0dffff0cffff08ffff09ffff05ffff,
  0x5ffff03ffff02ffff04ffff17ffff16ffff24ffff01ffff00ffff23ffffff1dffff1cffff19ffff18ffffff0fffff10ffff0cffff0bffff0effff0dffff09ffff0affff1bffff1affff08ffff,
  0x3ffff05ffff18ffff17ffff00ffff02ffff01ffff24ffffff1effff1dffff1affff19ffffff10ffff11ffff0dffff0cffff0fffff0effff0affff0bffff1cffff1bffff06ffff04ffff07ffff,
  0x19ffff18ffff01ffff03ffff02ffff00ffffff1fffff1effff1bffff1affffff11ffff12ffff0effff0dffff10ffff0fffff0bffff0cffff1dffff1cffff07ffff05ffff04ffff06ffff0affff,
  0x2ffff04ffff03ffff01ffffff20ffff1fffff1cffff1bffffff12ffff13ffff0fffff0effff11ffff10ffff0cffff0dffff1effff1dffff08ffff06ffff05ffff07ffff1affff19ffff09ffff,
  0x4ffff02ffffff21ffff20ffff1dffff1cffffff13ffff14ffff10ffff0fffff12ffff11ffff0dffff0effff1fffff1effff09ffff07ffff06ffff08ffff1bffff1affff03ffff05ffff0cffff,
  0xff22ffff21ffff1effff1dffffff14ffff15ffff11ffff10ffff13ffff12ffff0effff0fffff20ffff1fffff0affff08ffff07ffff09ffff1cffff1bffff04ffff06ffff05ffff03ffff0bffff,
  0xff1fffff1effffff15ffff16ffff12ffff11ffff14ffff13ffff0fffff10ffff21ffff20ffff0bffff09ffff08ffff0affff1dffff1cffff05ffff07ffff06ffff04ffffff23ffff22ffff0eff,
  0xffff16ffff17ffff13ffff12ffff15ffff14ffff10ffff11ffff22ffff21ffff0cffff0affff09ffff0bffff1effff1dffff06ffff08ffff07ffff05ffffff24ffff23ffff20ffff1fffff0dff,
  0xffff14ffff13ffff16ffff15ffff11ffff12ffff23ffff22ffff0dffff0bffff0affff0cffff1fffff1effff07ffff09ffff08ffff06ffffff00ffff24ffff21ffff20ffffff17ffff18ffff10,
  0xffff17ffff16ffff12ffff13ffff24ffff23ffff0effff0cffff0bffff0dffff20ffff1fffff08ffff0affff09ffff07ffffff01ffff00ffff22ffff21ffffff18ffff19ffff15ffff14ffff0f,
  0xffff13ffff14ffff00ffff24ffff0fffff0dffff0cffff0effff21ffff20ffff09ffff0bffff0affff08ffffff02ffff01ffff23ffff22ffffff19ffff1affff16ffff15ffff18ffff17ffff12,
  0xffff01ffff00ffff10ffff0effff0dffff0fffff22ffff21ffff0affff0cffff0bffff09ffffff03ffff02ffff24ffff23ffffff1affff1bffff17ffff16ffff19ffff18ffff14ffff15ffff11,
  0xffff11ffff0fffff0effff10ffff23ffff22ffff0bffff0dffff0cffff0affffff04ffff03ffff00ffff24ffffff1bffff1cffff18ffff17ffff1affff19ffff15ffff16ffff02ffff01ffff14,
  0xffff0fffff11ffff24ffff23ffff0cffff0effff0dffff0bffffff05ffff04ffff01ffff00ffffff1cffff1dffff19ffff18ffff1bffff1affff16ffff17ffff03ffff02ffff12ffff10ffff13,
  0xffff00ffff24ffff0dffff0fffff0effff0cffffff06ffff05ffff02ffff01ffffff1dffff1effff1affff19ffff1cffff1bffff17ffff18ffff04ffff03ffff13ffff11ffff10ffff12ffff16,
  0xffff0effff10ffff0fffff0dffffff07ffff06ffff03ffff02ffffff1effff1fffff1bffff1affff1dffff1cffff18ffff19ffff05ffff04ffff14ffff12ffff11ffff13ffff01ffff00ffff15,
  0xffff10ffff0effffff08ffff07ffff04ffff03ffffff1fffff20ffff1cffff1bffff1effff1dffff19ffff1affff06ffff05ffff15ffff13ffff12ffff14ffff02ffff01ffff0fffff11ffff18,
  0xffffff09ffff08ffff05ffff04ffffff20ffff21ffff1dffff1cffff1fffff1effff1affff1bffff07ffff06ffff16ffff14ffff13ffff15ffff03ffff02ffff10ffff12ffff11ffff0fffff17,
  0x9ffff06ffff05ffffff21ffff22ffff1effff1dffff20ffff1fffff1bffff1cffff08ffff07ffff17ffff15ffff14ffff16ffff04ffff03ffff11ffff13ffff12ffff10ffffff0affff1affff,
  0x6ffffff22ffff23ffff1fffff1effff21ffff20ffff1cffff1dffff09ffff08ffff18ffff16ffff15ffff17ffff05ffff04ffff12ffff14ffff13ffff11ffffff0bffff0affff07ffff19ffff,
  0xff24ffff20ffff1fffff22ffff21ffff1dffff1effff0affff09ffff19ffff17ffff16ffff18ffff06ffff05ffff13ffff15ffff14ffff12ffffff0cffff0bffff08ffff07ffffff23ffff1cff,
  0xff20ffff23ffff22ffff1effff1fffff0bffff0affff1affff18ffff17ffff19ffff07ffff06ffff14ffff16ffff15ffff13ffffff0dffff0cffff09ffff08ffffff24ffff00ffff21ffff1bff,
  0xff23ffff1fffff20ffff0cffff0bffff1bffff19ffff18ffff1affff08ffff07ffff15ffff17ffff16ffff14ffffff0effff0dffff0affff09ffffff00ffff01ffff22ffff21ffff24ffff1eff,
  0xff21ffff0dffff0cffff1cffff1affff19ffff1bffff09ffff08ffff16ffff18ffff17ffff15ffffff0fffff0effff0bffff0affffff01ffff02ffff23ffff22ffff00ffff24ffff20ffff1dff,
  0xff0dffff1dffff1bffff1affff1cffff0affff09ffff17ffff19ffff18ffff16ffffff10ffff0fffff0cffff0bffffff02ffff03ffff24ffff23ffff01ffff00ffff21ffff22ffff0effff20ff,
  0xff1cffff1bffff1dffff0bffff0affff18ffff1affff19ffff17ffffff11ffff10ffff0dffff0cffffff03ffff04ffff00ffff24ffff02ffff01ffff22ffff23ffff0fffff0effff1effff1fff,
  0xff1effff0cffff0bffff19ffff1bffff1affff18ffffff12ffff11ffff0effff0dffffff04ffff05ffff01ffff00ffff03ffff02ffff23ffff24ffff10ffff0fffff1fffff1dffff1cffff22ff,
  0xff0cffff1affff1cffff1bffff19ffffff13ffff12ffff0fffff0effffff05ffff06ffff02ffff01ffff04ffff03ffff24ffff00ffff11ffff10ffff20ffff1effff1dffff1fffff0dffff21ff,
  0xff1dffff1cffff1affffff14ffff13ffff10ffff0fffffff06ffff07ffff03ffff02ffff05ffff04ffff00ffff01ffff12ffff11ffff21ffff1fffff1effff20ffff0effff0dffff1bffff24ff,
  0xff1bffffff15ffff14ffff11ffff10ffffff07ffff08ffff04ffff03ffff06ffff05ffff01ffff02ffff13ffff12ffff22ffff20ffff1fffff21ffff0fffff0effff1cffff1effff1dffff23ff]

private def degrees_CircularInsertionDegree25 : Array ℕ := #[25, 25, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25]

abbrev G := tableGraph 37 77 rows

private theorem table_checked : tableOK 37 77 3 25 462 rows inverse_CircularInsertionDegree25 degrees_CircularInsertionDegree25 = true := by
  decide +kernel

theorem exact_index_and_degree :
    (∀ v, G.degree v ≤ 25) ∧ G.degree 0 = 25 ∧
    circularChromaticIndex G = (77 : ℝ)/3 := by
  have h := table_exact_of_ok table_checked 0 rfl
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2]
  norm_num

end CircularIndex.Deleted.Degree25
end

-- ===== from sc/lean/Conjectures/CircularInsertionDegree26.lean =====
section
/-! The labelled 37-vertex graph from the 2-block construction at parameter 6. -/

namespace CircularIndex.Deleted.Degree26

def rows : Array ℕ := #[
  0xa251c221f100d1307ffffffffff034d2b284a471916ffffffffff404337343d3a2e3100ff,
  0x2b22282516131910ffffffffff0c06312e034d1f1cffffffffff46493d3a4340343709ffff,
  0x282e2b1c191f16ffffffffff120f37340c062522ffffffffff4c4f434049463a3dffffffff,
  0x3431221f251cffffffffff18153d3a120f2b28ffffffffff050849464f4c404302ffffffff,
  0x3728252b22ffffffffff1e1b43401815312effffffffff0e114f4c080546490bffffffffff,
  0x2e2b3128ffffffffff242149461e1b3734ffffffffff14170805110e4c4f02ffffffffffff,
  0x31372effffffffff2a274f4c24213d3affffffffff1a1d110e171405080bffffffffffffff,
  0x3d34ffffffffff302d08052a274340ffffffffff202317141d1a0e1102ffffffffffffffff,
  0x3affffffffff3633110e302d4946ffffffffff26291d1a232014170bffffffffffffffffff,
  0xffffffffff3c39171436334f4cffffffffff2c2f232029261a1d02ffffffffffffffffffff,
  0xffffffff423f1d1a3c390805ffffffffff323529262f2c20230bffffffffffffffffffffff,
  0xffffff48452320423f110effffffffff383b2f2c3532262902ffffffffffffffffffffffff,
  0xffff4e4b292648451714ffffffffff3e4135323b382c2f0bffffffffffffffffffffffffff,
  0xff07042f2c4e4b1d1affffffffff44473b38413e323501ffffffffffffffffffffffffffff,
  0x100d353207042320ffffffffff4a4d413e4744383b0affffffffffffffffffffffffffffff,
  0x133b38100d2926ffffffffff030647444d4a3e4100ffffffffffffffffffffffffffffffff,
  0x413e16132f2cffffffffff0c0f4d4a0603444709ffffffffffffffffffffffffffffffffff,
  0x441c193532ffffffffff121506030f0c4a4d00ffffffffffffffffffffffffffffffffffff,
  0x221f3b38ffffffffff181b0f0c1512030609ffffffffffffffffffffffffffffffffffffff,
  0x25413effffffffff1e2115121b180c0f00ffffffffffffffffffffffffffffffffffffffff,
  0x4744ffffffffff24271b18211e121509ffffffffffffffffffffffffffffffffffffffffff,
  0x4affffffffff2a2d211e2724181b00ffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffff303327242d2a1e2109ffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffff36392d2a3330242700ffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffff3c3f333039362a2d09ffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffff424539363f3c303302ffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff484b3f3c454236390bffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x4e0445424b483c3f01ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xd4b48044e42450affffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x44e0d07484b01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x713104e040affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1916070d01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1c10130affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x161901ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1f0affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]

private def inverse_CircularInsertionDegree26 : Array ℕ := #[
  0xffff15ffff12ffff11ffffff08ffff09ffff05ffff04ffff07ffff06ffff02ffff03ffff14ffff13ffff23ffff21ffff20ffff22ffff10ffff0fffff1dffff1fffff1effff24ffff1cffffff16ffff01,
  0xffff12ffffff09ffff0affff06ffff05ffff08ffff07ffff03ffff04ffff15ffff14ffff24ffff22ffff21ffff23ffff11ffff10ffff1effff20ffff1fffff1dffffff17ffff02ffff16ffff13ffff00,
  0xaffff0bffff07ffff06ffff09ffff08ffff04ffff05ffff16ffff15ffff00ffff23ffff22ffff24ffff12ffff11ffff1fffff21ffff20ffff1effffff18ffff17ffff14ffff01ffff13ffffffffffff,
  0x8ffff07ffff0affff09ffff05ffff06ffff17ffff16ffff01ffff24ffff23ffff00ffff13ffff12ffff20ffff22ffff21ffff1fffffff19ffff18ffff15ffff14ffffffffffff0bffff0cffff04ffff,
  0xbffff0affff06ffff07ffff18ffff17ffff02ffff00ffff24ffff01ffff14ffff13ffff21ffff23ffff22ffff20ffffff1affff19ffff16ffff15ffffff0cffff0dffff05ffff09ffff08ffff03ffff,
  0x7ffff08ffff19ffff18ffff03ffff01ffff00ffff02ffff15ffff14ffff22ffff24ffff23ffff21ffffff1bffff1affff17ffff16ffffff0dffff0effff0affff09ffff04ffff0cffff0bffff06ffff,
  0x1affff19ffff04ffff02ffff01ffff03ffff16ffff15ffff23ffff00ffff24ffff22ffffff1cffff1bffff18ffff17ffffff0effff0fffff0bffff0affff0dffff0cffff07ffff08ffff09ffff05ffff,
  0x5ffff03ffff02ffff04ffff17ffff16ffff24ffff01ffff00ffff23ffffff1dffff1cffff19ffff18ffffff0fffff10ffff0cffff0bffff0effff0dffff09ffff0affff06ffff1bffff1affff08ffff,
  0x3ffff05ffff18ffff17ffff00ffff02ffff01ffff24ffffff1effff1dffff1affff19ffffff10ffff11ffff0dffff0cffff0fffff0effff0affff0bffff1cffff1bffff09ffff06ffff04ffff07ffff,
  0x19ffff18ffff01ffff03ffff02ffff00ffffff1fffff1effff1bffff1affffff11ffff12ffff0effff0dffff10ffff0fffff0bffff0cffff1dffff1cffff07ffff05ffff08ffff04ffff06ffff0affff,
  0x2ffff04ffff03ffff01ffffff20ffff1fffff1cffff1bffffff12ffff13ffff0fffff0effff11ffff10ffff0cffff0dffff1effff1dffff08ffff06ffff05ffff07ffff0bffff1affff19ffff09ffff,
  0x4ffff02ffffff21ffff20ffff1dffff1cffffff13ffff14ffff10ffff0fffff12ffff11ffff0dffff0effff1fffff1effff09ffff07ffff06ffff08ffff1bffff1affff0affff03ffff05ffff0cffff,
  0xff22ffff21ffff1effff1dffffff14ffff15ffff11ffff10ffff13ffff12ffff0effff0fffff20ffff1fffff0affff08ffff07ffff09ffff1cffff1bffff04ffff06ffff0dffff05ffff03ffff0bffff,
  0xff1fffff1effffff15ffff16ffff12ffff11ffff14ffff13ffff0fffff10ffff21ffff20ffff0bffff09ffff08ffff0affff1dffff1cffff05ffff07ffff06ffff04ffff0cffffff23ffff22ffff0eff,
  0xffff16ffff17ffff13ffff12ffff15ffff14ffff10ffff11ffff22ffff21ffff0cffff0affff09ffff0bffff1effff1dffff06ffff08ffff07ffff05ffffff24ffff23ffff0fffff20ffff1fffff0dff,
  0xffff14ffff13ffff16ffff15ffff11ffff12ffff23ffff22ffff0dffff0bffff0affff0cffff1fffff1effff07ffff09ffff08ffff06ffffff00ffff24ffff21ffff20ffff0effffff17ffff18ffff10,
  0xffff17ffff16ffff12ffff13ffff24ffff23ffff0effff0cffff0bffff0dffff20ffff1fffff08ffff0affff09ffff07ffffff01ffff00ffff22ffff21ffffff18ffff19ffff11ffff15ffff14ffff0f,
  0xffff13ffff14ffff00ffff24ffff0fffff0dffff0cffff0effff21ffff20ffff09ffff0bffff0affff08ffffff02ffff01ffff23ffff22ffffff19ffff1affff16ffff15ffff10ffff18ffff17ffff12,
  0xffff01ffff00ffff10ffff0effff0dffff0fffff22ffff21ffff0affff0cffff0bffff09ffffff03ffff02ffff24ffff23ffffff1affff1bffff17ffff16ffff19ffff18ffff13ffff14ffff15ffff11,
  0xffff11ffff0fffff0effff10ffff23ffff22ffff0bffff0dffff0cffff0affffff04ffff03ffff00ffff24ffffff1bffff1cffff18ffff17ffff1affff19ffff15ffff16ffff12ffff02ffff01ffff14,
  0xffff0fffff11ffff24ffff23ffff0cffff0effff0dffff0bffffff05ffff04ffff01ffff00ffffff1cffff1dffff19ffff18ffff1bffff1affff16ffff17ffff03ffff02ffff15ffff12ffff10ffff13,
  0xffff00ffff24ffff0dffff0fffff0effff0cffffff06ffff05ffff02ffff01ffffff1dffff1effff1affff19ffff1cffff1bffff17ffff18ffff04ffff03ffff13ffff11ffff14ffff10ffff12ffff16,
  0xffff0effff10ffff0fffff0dffffff07ffff06ffff03ffff02ffffff1effff1fffff1bffff1affff1dffff1cffff18ffff19ffff05ffff04ffff14ffff12ffff11ffff13ffff17ffff01ffff00ffff15,
  0xffff10ffff0effffff08ffff07ffff04ffff03ffffff1fffff20ffff1cffff1bffff1effff1dffff19ffff1affff06ffff05ffff15ffff13ffff12ffff14ffff02ffff01ffff16ffff0fffff11ffff18,
  0xffffff09ffff08ffff05ffff04ffffff20ffff21ffff1dffff1cffff1fffff1effff1affff1bffff07ffff06ffff16ffff14ffff13ffff15ffff03ffff02ffff10ffff12ffff19ffff11ffff0fffff17,
  0x9ffff06ffff05ffffff21ffff22ffff1effff1dffff20ffff1fffff1bffff1cffff08ffff07ffff17ffff15ffff14ffff16ffff04ffff03ffff11ffff13ffff12ffff10ffff18ffffff0affff1affff,
  0x6ffffff22ffff23ffff1fffff1effff21ffff20ffff1cffff1dffff09ffff08ffff18ffff16ffff15ffff17ffff05ffff04ffff12ffff14ffff13ffff11ffffff0bffff1bffff0affff07ffff19ffff,
  0xff24ffff20ffff1fffff22ffff21ffff1dffff1effff0affff09ffff19ffff17ffff16ffff18ffff06ffff05ffff13ffff15ffff14ffff12ffffff0cffff0bffff08ffff1affff07ffffff23ffff1cff,
  0xff20ffff23ffff22ffff1effff1fffff0bffff0affff1affff18ffff17ffff19ffff07ffff06ffff14ffff16ffff15ffff13ffffff0dffff0cffff09ffff08ffffff24ffff1dffff00ffff21ffff1bff,
  0xff23ffff1fffff20ffff0cffff0bffff1bffff19ffff18ffff1affff08ffff07ffff15ffff17ffff16ffff14ffffff0effff0dffff0affff09ffffff00ffff01ffff22ffff1cffff21ffff24ffff1eff,
  0xff21ffff0dffff0cffff1cffff1affff19ffff1bffff09ffff08ffff16ffff18ffff17ffff15ffffff0fffff0effff0bffff0affffff01ffff02ffff23ffff22ffff00ffff1fffff24ffff20ffff1dff,
  0xff0dffff1dffff1bffff1affff1cffff0affff09ffff17ffff19ffff18ffff16ffffff10ffff0fffff0cffff0bffffff02ffff03ffff24ffff23ffff01ffff00ffff21ffff1effff22ffff0effff20ff,
  0xff1cffff1bffff1dffff0bffff0affff18ffff1affff19ffff17ffffff11ffff10ffff0dffff0cffffff03ffff04ffff00ffff24ffff02ffff01ffff22ffff23ffff0fffff21ffff0effff1effff1fff,
  0xff1effff0cffff0bffff19ffff1bffff1affff18ffffff12ffff11ffff0effff0dffffff04ffff05ffff01ffff00ffff03ffff02ffff23ffff24ffff10ffff0fffff1fffff20ffff1dffff1cffff22ff,
  0xff0cffff1affff1cffff1bffff19ffffff13ffff12ffff0fffff0effffff05ffff06ffff02ffff01ffff04ffff03ffff24ffff00ffff11ffff10ffff20ffff1effff1dffff23ffff1fffff0dffff21ff,
  0xff1dffff1cffff1affffff14ffff13ffff10ffff0fffffff06ffff07ffff03ffff02ffff05ffff04ffff00ffff01ffff12ffff11ffff21ffff1fffff1effff20ffff0effff22ffff0dffff1bffff24ff,
  0xff1bffffff15ffff14ffff11ffff10ffffff07ffff08ffff04ffff03ffff06ffff05ffff01ffff02ffff13ffff12ffff22ffff20ffff1fffff21ffff0fffff0effff1cffff00ffff1effff1dffff23ff]

private def degrees_CircularInsertionDegree26 : Array ℕ := #[26, 26, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]

abbrev G := tableGraph 37 80 rows

private theorem table_checked : tableOK 37 80 3 26 480 rows inverse_CircularInsertionDegree26 degrees_CircularInsertionDegree26 = true := by
  decide +kernel

theorem exact_index_and_degree :
    (∀ v, G.degree v ≤ 26) ∧ G.degree 0 = 26 ∧
    circularChromaticIndex G = (80 : ℝ)/3 := by
  have h := table_exact_of_ok table_checked 0 rfl
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2]
  norm_num

end CircularIndex.Deleted.Degree26
end

-- ===== from sc/lean/Conjectures/CircularInsertionFamilies.lean =====
section
/-! The full one- and two-block exact-index theorems and their degree corollaries. -/

namespace CircularIndex.Insertion

def ExactAtOrder (n d : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (i : DecidableRel G.Adj),
    letI := i
    (∀ v, G.degree v≤ d) ∧ (∃ v, G.degree v=d) ∧ circularChromaticIndex G = (d : ℝ)+2/3

def UpperHalf (d : ℕ) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (i : DecidableRel G.Adj),
    letI := i
    (∀ v, G.degree v≤ d) ∧ (∃ v, G.degree v=d) ∧
      (d : ℝ)+1/2 < circularChromaticIndex G ∧ circularChromaticIndex G < (d : ℝ)+1

private theorem exactAtOrder_of_checked {n d p : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) (hp : p=3*d+2)
    (h : (∀ w,G.degree w≤ d) ∧ G.degree v=d ∧ circularChromaticIndex G=(p : ℝ)/3) :
    ExactAtOrder n d := by
  refine ⟨G,inferInstance,h.1,⟨v,h.2.1⟩,?_⟩
  rw [h.2.2,hp]
  push_cast
  ring

/-- Theorems 1 and 1′, including the exceptional 37-vertex base at g=6. -/
theorem exact_one_two_blocks {g b : ℕ} (hg : 6≤ g) (hb : b=1 ∨ b=2) :
    ExactAtOrder (6*g+1) (4*g+b) := by
  by_cases h₆ : g=6
  · subst g
    rcases hb with rfl|rfl
    · exact exactAtOrder_of_checked _ _ (by decide +kernel) Deleted.Degree25.exact_index_and_degree
    · exact exactAtOrder_of_checked _ _ (by decide +kernel) Deleted.Degree26.exact_index_and_degree
  · have hg' : 7≤ g := by omega
    have h := insertion_family hg' hb
    exact ⟨(insertionSchedule hg' hb).graph,Classical.decRel _,h⟩

theorem upperHalf_of_exact {n d : ℕ} (h : ExactAtOrder n d) : UpperHalf d := by
  obtain ⟨G,i,hu,ha,he⟩ := h
  exact ⟨n,G,i,hu,ha,by rw [he]; linarith,by rw [he]; linarith⟩

private theorem upperHalf_of_checked {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) {r : ℝ} (hr : r=(d : ℝ)+1) (h : (∀ w, G.degree w≤ d) ∧ G.degree v=d ∧
    (d : ℝ)+1/2< circularChromaticIndex G ∧ circularChromaticIndex G< r) : UpperHalf d :=
  ⟨n,G,inferInstance,h.1,⟨v,h.2.1⟩,h.2.2.1,h.2.2.2.trans_eq hr⟩

/-- Corollary 3 for every eligible degree congruent to two modulo four. -/
theorem every_two_mod_four {d : ℕ} (hd : 10≤ d) (hm : d%4=2) : UpperHalf d := by
  by_cases h : d<26
  · rcases (show d=10 ∨ d=14 ∨ d=18 ∨ d=22 by omega) with rfl|rfl|rfl|rfl
    · exact upperHalf_of_checked (Deleted.graph 11 Deleted.Witness10.deleted) 4 (r := 11) (by norm_num) Deleted.Witness10.upper_half
    · exact upperHalf_of_checked (Deleted.graph 15 Deleted.Witness21.deleted) 6 (r := 15) (by norm_num) Deleted.Witness21.upper_half
    · exact upperHalf_of_checked (Deleted.graph 19 Deleted.Witness27.deleted) 8 (r := 19) (by norm_num) Deleted.Witness27.upper_half
    · exact upperHalf_of_checked (Deleted.graph 23 Deleted.Witness28.deleted) 10 (r := 23) (by norm_num) Deleted.Witness28.upper_half
  · have h' : d=4*(d/4)+2 := by omega
    exact h' ▸ upperHalf_of_exact (exact_one_two_blocks (g := d/4) (by omega) (Or.inr rfl))

/-- Together with the previously verified circulants, this covers every even degree from eight. -/
theorem every_even {d : ℕ} (hd : 8≤ d) (he : d%2=0) : UpperHalf d := by
  rcases (show d%4=2 ∨ d%4=0 by omega) with hm|hm
  · exact every_two_mod_four (by omega) hm
  · let g := d/4
    have hg : 2≤ g := by dsimp [g]; omega
    have h : 4*g=d := by dsimp [g]; omega
    have hu (v : ZMod (order g)) : (CircularIndex.graph g).degree v ≤ d :=
      (circulant_degree g hg v).trans_le h.le
    have hw : (CircularIndex.graph g).degree 0 = d := (circulant_degree g hg 0).trans h
    have hind : circularChromaticIndex (CircularIndex.graph g) = (d : ℝ)+2/3 := by
      rw [circulant_circularChromaticIndex_closed_form g hg,←h]
      push_cast
      rfl
    let dec := (inferInstance : DecidableRel (CircularIndex.graph g).Adj)
    exact upperHalf_of_exact (n := order g) ⟨CircularIndex.graph g,dec,hu,⟨0,hw⟩,hind⟩

/-- The extra degree-21 certificate fills the last case below the one-block family. -/
theorem every_one_mod_four {d : ℕ} (hd : 21≤ d) (hm : d%4=1) : UpperHalf d := by
  by_cases h : d=21
  · subst d
    exact upperHalf_of_exact (exactAtOrder_of_checked _ _ (by decide +kernel) Deleted.Degree21.exact_index_and_degree)
  · have h' : d=4*(d/4)+1 := by omega
    exact h' ▸ upperHalf_of_exact (exact_one_two_blocks (g := d/4) (by omega) (Or.inl rfl))

end CircularIndex.Insertion
end

-- ===== from sc/lean/Conjectures/CircularThreeBlockIntervals.lean =====
section
/-! The internal edges of the second matching in the three-block construction,
indexed by half their length inside the long interval. -/

namespace CircularIndex.Insertion.ThreeBlock

/-- Offsets in the long interval. The two nests are taken on its even and
odd vertices. In each congruence class one of the nest edges is replaced. -/
inductive Internal (N : ℕ) : ℕ → ℕ → ℕ → Prop where
  | evenNest {i t : ℕ} (hi : 2≤ i) (ht : 0< t) (center : 2*i+t+1=N)
      (h1 : N%4≠1 ∨ 4*i+1≠N) (h2 : N%4≠2 ∨ 4*i+2≠N)
      (h3 : N%4≠3 ∨ 4*i≠N+1) : Internal N t (2*i) (2*(i+t))
  | oddNest {i t : ℕ} (ht : 0< t) (center : 2*i+t+2=N)
      (h0 : N%4≠0 ∨ 4*i+4≠N) : Internal N t (2*i+1) (2*(i+t)+1)
  | evenReplacement (he : N%2=0) : Internal N (N/2) (N-1) (2*N-1)
  | oneReplacement (h1 : N%4=1) : Internal N ((N-1)/2) 0 (N-1)
  | threeReplacement (h3 : N%4=3) : Internal N ((N-3)/2) 2 (N-1)

/-- All differences from one to N−2 occur except N−3. -/
theorem internal_exists {N t : ℕ} (hN : 12≤ N) (ht : 1≤ t) (hl : t≤ N-2) (hx : t≠N-3) :
    ∃ a b, Internal N t a b := by
  by_cases h₀ : N%2=0 ∧ t=N/2
  · exact h₀.2 ▸ ⟨_,_,.evenReplacement h₀.1⟩
  by_cases h₁ : N%4=1 ∧ t=(N-1)/2
  · exact h₁.2 ▸ ⟨_,_,.oneReplacement h₁.1⟩
  by_cases h₃ : N%4=3 ∧ t=(N-3)/2
  · exact h₃.2 ▸ ⟨_,_,.threeReplacement h₃.1⟩
  by_cases h : (N-1-t)%2=0
  · let i := (N-1-t)/2
    have hc : 2*i+t+1=N := by dsimp [i]; omega
    exact ⟨_,_,.evenNest (i := i) (by omega) ht hc (by omega) (by omega) (by omega)⟩
  · let i := (N-2-t)/2
    have hc : 2*i+t+2=N := by dsimp [i]; omega
    exact ⟨_,_,.oddNest ht hc (by omega)⟩

theorem internal_bounds {N t a b : ℕ} (hN : 12≤ N) (h : Internal N t a b) :
    a< b ∧ b<2*N ∧ b=a+2*t := by
  cases h <;> omega

theorem internal_matching {N t s a b c d : ℕ} (hN : 12≤ N)
    (h : Internal N t a b) (k : Internal N s c d)
    (hv : a=c ∨ a=d ∨ b=c ∨ b=d) : t=s := by
  cases h <;> cases k <;> omega

/-- The six cross edges occupy exactly the holes of the two nests described
in Section 4.2. Each listed offset is unused by every internal edge. -/
def Hole (N v : ℕ) : Prop :=
  (N%2=0 ∧ (v=0 ∨ v=2 ∨ v=2*N-4 ∨ v=2*N-2 ∨ v=N/2-1 ∨ v=3*N/2-1)) ∨
  (N%4=1 ∧ (v=2 ∨ v=2*N-4 ∨ v=2*N-2 ∨ v=2*N-1 ∨ v=(N-1)/2 ∨ v=3*(N-1)/2)) ∨
  (N%4=3 ∧ (v=0 ∨ v=2*N-4 ∨ v=2*N-2 ∨ v=2*N-1 ∨ v=(N+1)/2 ∨ v=(3*N-5)/2))

theorem internal_avoids_holes {N t a b v : ℕ} (hN : 12≤ N)
    (h : Internal N t a b) (hv : Hole N v) : a≠v ∧ b≠v := by
  rcases hv with ⟨hN', hv|hv|hv|hv|hv|hv⟩|⟨hN', hv|hv|hv|hv|hv|hv⟩|⟨hN', hv|hv|hv|hv|hv|hv⟩ <;>
    subst hv <;> cases h <;> omega

end CircularIndex.Insertion.ThreeBlock
end

-- ===== from sc/lean/Conjectures/CircularThreeBlockCross.lean =====
section
/-! The six cross edges of the second matching and their cyclic lengths. -/

namespace CircularIndex.Insertion.ThreeBlock

/-- Row of the cross-edge table, indexed from zero. The other fields are the
offset from 2g+7 of the far endpoint and the cyclic length of the pair. -/
inductive Cross (g : ℕ) : ℕ → ℕ → ℕ → Prop where
  | oddZero (h : g%2=1) : Cross g 0 ((3*g-11)/2) ((5*g+1)/2)
  | zeroZero (h : g%4=0) : Cross g 0 ((3*g-12)/2) ((5*g+2)/2)
  | twoZero (h : g%4=2) : Cross g 0 ((3*g-14)/2) ((5*g+4)/2)
  | one : Cross g 1 (2*g-10) (2*g+6)
  | oddTwo (h : g%2=1) : Cross g 2 ((g-5)/2) ((5*g+3)/2)
  | zeroTwo (h : g%4=0) : Cross g 2 ((g-4)/2) ((5*g+4)/2)
  | twoTwo (h : g%4=2) : Cross g 2 ((g-2)/2) ((5*g+6)/2)
  | oddThree (h : g%2=1) : Cross g 3 2 (2*g+5)
  | evenThree (h : g%2=0) : Cross g 3 (2*g-7) (2*g+5)
  | oddFour (h : g%2=1) : Cross g 4 (2*g-8) (2*g+7)
  | zeroFour (h : g%4=0) : Cross g 4 2 (2*g+4)
  | twoFour (h : g%4=2) : Cross g 4 0 (2*g+2)
  | oddFive (h : g%2=1) : Cross g 5 0 (2*g+1)
  | evenFive (h : g%2=0) : Cross g 5 (2*g-8) (2*g+8)

theorem cross_exists {g j : ℕ} (hj : j<6) : ∃ a l, Cross g j a l := by
  rcases (show g%2=1 ∨ g%4=0 ∨ g%4=2 by omega) with he|he|he
  all_goals interval_cases j
  all_goals first
    | exact ⟨_,_,.one⟩
    | exact ⟨_,_,.oddZero he⟩ | exact ⟨_,_,.zeroZero he⟩ | exact ⟨_,_,.twoZero he⟩
    | exact ⟨_,_,.oddTwo he⟩ | exact ⟨_,_,.zeroTwo he⟩ | exact ⟨_,_,.twoTwo he⟩
    | exact ⟨_,_,.oddThree he⟩ | exact ⟨_,_,.evenThree (by omega)⟩
    | exact ⟨_,_,.oddFour he⟩ | exact ⟨_,_,.zeroFour he⟩ | exact ⟨_,_,.twoFour he⟩
    | exact ⟨_,_,.oddFive he⟩ | exact ⟨_,_,.evenFive (by omega)⟩

theorem cross_bounds {g j a l : ℕ} (hg : 15≤ g) (h : Cross g j a l) :
    j<6 ∧ a<2*(g-3) ∧ 2*g< l ∧ l≤3*g-6 ∧ cyclicLength (6*g+1) (j+1) (2*g+7+a)=l := by
  unfold cyclicLength
  cases h <;> omega

theorem cross_hole {g j a l : ℕ} (hg : 15≤ g) (h : Cross g j a l) : Hole (g-3) a := by
  unfold Hole
  rcases (show g%4=0 ∨ g%4=1 ∨ g%4=2 ∨ g%4=3 by omega) with hm|hm|hm|hm <;>
  cases h <;> first
  | (exfalso; omega)
  | exact Or.inl (⟨by omega, Or.inl (by omega)⟩)
  | exact Or.inl (⟨by omega, Or.inr (Or.inl (by omega))⟩)
  | exact Or.inl (⟨by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩)
  | exact Or.inl (⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩)
  | exact Or.inl (⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))⟩)
  | exact Or.inl (⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))⟩)
  | exact Or.inr (Or.inl (⟨by omega, Or.inl (by omega)⟩))
  | exact Or.inr (Or.inl (⟨by omega, Or.inr (Or.inl (by omega))⟩))
  | exact Or.inr (Or.inl (⟨by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩))
  | exact Or.inr (Or.inl (⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩))
  | exact Or.inr (Or.inl (⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))⟩))
  | exact Or.inr (Or.inl (⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))⟩))
  | exact Or.inr (Or.inr (⟨by omega, Or.inl (by omega)⟩))
  | exact Or.inr (Or.inr (⟨by omega, Or.inr (Or.inl (by omega))⟩))
  | exact Or.inr (Or.inr (⟨by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩))
  | exact Or.inr (Or.inr (⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩))
  | exact Or.inr (Or.inr (⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))⟩))
  | exact Or.inr (Or.inr (⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))⟩))


theorem cross_injective {g j k a b l m : ℕ} (hg : 15≤ g)
    (h : Cross g j a l) (h' : Cross g k b m) (he : a=b ∨ l=m) : j=k := by
  cases h <;> cases h' <;> omega

end CircularIndex.Insertion.ThreeBlock
end

-- ===== from sc/lean/Conjectures/CircularThreeBlockBase.lean =====
section
/-! The two indexed base matchings for the uniform three-block construction. -/

namespace CircularIndex.Insertion.ThreeBlock

def Support (g ε v : ℕ) : Prop := (ε≤ v ∧ v<ε+6) ∨ (2*g+7≤ v ∧ v≤4*g)

def halfGap (g j : ℕ) := if j+1=g then g-5 else j-5

theorem halfGap_range {g j : ℕ} (hg : 15≤ g) (h : 6≤ j) (hj : j< g) :
    1≤ halfGap g j ∧ halfGap g j≤(g-3)-2 ∧ halfGap g j≠(g-3)-3 := by
  unfold halfGap
  split <;> omega

theorem halfGap_inj {g i j : ℕ} (hi : 6≤ i) (hi' : i< g) (hj : 6≤ j) (hj' : j< g)
    (he : halfGap g i=halfGap g j) : i=j := by
  unfold halfGap at he
  split_ifs at he <;> omega

inductive Pair (g : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | firstCross (j : ℕ) (hj : j<6) : Pair g 0 j j (3*g+6-j)
  | firstNest (j : ℕ) (h : 6≤ j) (hj : j< g) : Pair g 0 j (3*g+6-j) (3*g+1+j)
  | secondCross {j x l : ℕ} (row : Cross g j x l) : Pair g 1 j (j+1) (2*g+7+x)
  | secondNest {j a b : ℕ} (h : 6≤ j) (hj : j< g)
      (row : Internal (g-3) (halfGap g j) a b) : Pair g 1 j (2*g+7+a) (2*g+7+b)

theorem pair_exists {g ε j : ℕ} (hg : 15≤ g) (hε : ε<2) (hj : j< g) :
    ∃ a b, Pair g ε j a b := by
  rcases (show ε=0 ∨ ε=1 by omega) with rfl|rfl
  · by_cases h : j<6
    · exact ⟨_,_,.firstCross _ h⟩
    · exact ⟨_,_,.firstNest _ (by omega) hj⟩
  · by_cases h : j<6
    · obtain ⟨x,l,hr⟩ := cross_exists (g := g) h
      exact ⟨_,_,.secondCross hr⟩
    · have h' : 6≤ j := by omega
      obtain ⟨h₁,h₂,h₃⟩ := halfGap_range hg h' hj
      obtain ⟨a,b,hr⟩ := internal_exists (by omega) h₁ h₂ h₃
      exact ⟨_,_,.secondNest h' hj hr⟩

theorem pair_bounds {g ε j a b : ℕ} (hg : 15≤ g) (h : Pair g ε j a b) :
    a< b ∧ b< vertexCount g ∧ Support g ε a ∧ Support g ε b := by
  unfold Support vertexCount
  cases h with
  | firstCross | firstNest => omega
  | secondCross r => obtain ⟨_,_,_,_,_⟩ := cross_bounds hg r; omega
  | secondNest _ _ r => obtain ⟨_,_,_⟩ := internal_bounds (by omega) r; omega

private theorem two_cross_meet {g i j a b l m : ℕ} (hg : 15≤ g)
    (r : Cross g i a l) (s : Cross g j b m)
    (hv : i+1=j+1 ∨ i+1=2*g+7+b ∨ 2*g+7+a=j+1 ∨ 2*g+7+a=2*g+7+b) : i=j := by
  obtain ⟨_,_,_,_,_⟩ := cross_bounds hg r
  obtain ⟨_,_,_,_,_⟩ := cross_bounds hg s
  rcases hv with h|h|h|h
  · omega
  · omega
  · omega
  · exact cross_injective hg r s (Or.inl (by omega))

private theorem cross_nest_disjoint {g i j x l a b : ℕ} (hg : 15≤ g)
    (r : Cross g i x l) (s : Internal (g-3) (halfGap g j) a b) :
    i+1≠2*g+7+a ∧ i+1≠2*g+7+b ∧ 2*g+7+x≠2*g+7+a ∧ 2*g+7+x≠2*g+7+b := by
  obtain ⟨_,_,_,_,_⟩ := cross_bounds hg r
  obtain ⟨_,_⟩ := internal_avoids_holes (by omega) s (cross_hole hg r)
  omega

theorem pair_matching {g ε i j a b c d : ℕ} (hg : 15≤ g)
    (h : Pair g ε i a b) (k : Pair g ε j c d) (hv : a=c ∨ a=d ∨ b=c ∨ b=d) : i=j := by
  cases h <;> cases k
  all_goals try omega
  case secondCross.secondCross => exact two_cross_meet hg (by assumption) (by assumption) hv
  case secondCross.secondNest =>
    obtain ⟨_,_,_,_⟩ := cross_nest_disjoint (i := i) (j := j) hg (by assumption) (by assumption)
    omega
  case secondNest.secondCross =>
    obtain ⟨_,_,_,_⟩ := cross_nest_disjoint (i := j) (j := i) hg (by assumption) (by assumption)
    omega
  case secondNest.secondNest =>
    apply halfGap_inj (by assumption) (by assumption) (by assumption) (by assumption)
    apply internal_matching (N := g-3) (by omega) (by assumption) (by assumption)
    omega

private theorem first_cross_length {g j : ℕ} (hg : 15≤ g) (hj : j<6) :
    cyclicLength (6*g+1) j (3*g+6-j) =
      (if j<3 then 3*g-5+2*j else 3*g+6-2*j) := by
  unfold cyclicLength
  split <;> omega

private theorem first_nest_length {g j : ℕ} (hg : 15≤ g) (h : 6≤ j) (hj : j< g) :
    cyclicLength (6*g+1) (3*g+6-j) (3*g+1+j)=2*j-5 := by
  unfold cyclicLength
  omega

private theorem second_nest_length {g j a b : ℕ} (hg : 15≤ g) (h : 6≤ j) (hj : j< g)
    (r : Internal (g-3) (halfGap g j) a b) :
    cyclicLength (6*g+1) (2*g+7+a) (2*g+7+b)=2*halfGap g j := by
  obtain ⟨_,_,_⟩ := internal_bounds (by omega) r
  obtain ⟨_,_,_⟩ := halfGap_range hg h hj
  unfold cyclicLength
  omega

/-- The four disjoint length ranges. The first six cross lengths alternate
parity when the direct distance passes half the circle. -/
private inductive LengthAt (g : ℕ) : ℕ → ℕ → ℕ → Prop where
  | low (j : ℕ) (h : j<3) : LengthAt g 0 j (3*g-5+2*j)
  | high (j : ℕ) (h : 3≤ j) (hj : j<6) : LengthAt g 0 j (3*g+6-2*j)
  | odd (j : ℕ) (h : 6≤ j) (hj : j< g) : LengthAt g 0 j (2*j-5)
  | cross {j x l : ℕ} (row : Cross g j x l) (hl : 2*g< l) (hu : l≤3*g-6) : LengthAt g 1 j l
  | even (j : ℕ) (h : 6≤ j) (hj : j< g) (hu : halfGap g j≤ g-5) : LengthAt g 1 j (2*halfGap g j)

private theorem length_at {g ε j a b : ℕ} (hg : 15≤ g) (h : Pair g ε j a b) :
    LengthAt g ε j (cyclicLength (6*g+1) a b) := by
  cases h with
  | firstCross j h =>
    rw [first_cross_length hg h]
    split
    · exact .low j (by omega)
    · exact .high j (by omega) h
  | firstNest j h hj => rw [first_nest_length hg h hj]; exact .odd j h hj
  | secondCross r =>
    obtain ⟨_,_,hl,hu,he⟩ := cross_bounds hg r
    rw [he]
    exact .cross r hl hu
  | secondNest h hj r =>
    rw [second_nest_length hg h hj r]
    obtain ⟨_,hu,_⟩ := halfGap_range hg h hj
    exact .even _ h hj (by omega)

theorem pair_length_injective {g ε η i j a b c d : ℕ} (hg : 15≤ g)
    (h : Pair g ε i a b) (k : Pair g η j c d)
    (he : cyclicLength (6*g+1) a b=cyclicLength (6*g+1) c d) : ε=η ∧ i=j := by
  generalize hL : cyclicLength (6*g+1) a b=L at he
  generalize hM : cyclicLength (6*g+1) c d=M at he
  have h₁ : LengthAt g ε i L := hL ▸ length_at hg h
  have h₂ : LengthAt g η j M := hM ▸ length_at hg k
  clear hL hM h k
  cases h₁ <;> cases h₂
  all_goals try omega
  case cross.cross => exact ⟨rfl,cross_injective hg (by assumption) (by assumption) (Or.inr he)⟩
  case even.even => exact ⟨rfl,halfGap_inj (g := g) (by assumption) (by assumption)
    (by assumption) (by assumption) (by omega)⟩

theorem pair_avoids_blocks {g ε j a b : ℕ} (hg : 15≤ g) (h : Pair g ε j a b) :
    let d := cyclicLength (6*g+1) a b
    d≠1 ∧ d≠3 ∧ d≠5 := by
  dsimp only
  cases h with
  | firstCross j h => rw [first_cross_length hg h]; split <;> omega
  | firstNest j h hj => rw [first_nest_length hg h hj]; omega
  | secondCross r => obtain ⟨_,_,_,_,he⟩ := cross_bounds hg r; rw [he]; omega
  | secondNest h hj r => rw [second_nest_length hg h hj r]; omega

end CircularIndex.Insertion.ThreeBlock
end

-- ===== from sc/lean/Conjectures/CircularThreeBlockSeparation.lean =====
section
/-! The displacement between consecutive original colour classes is 2g or
2g+1 according to parity. Two steps advance by 4g+1. These shifts carry the
two-interval supports off one another, including at the wraparound. -/

namespace CircularIndex.Insertion.ThreeBlock

private theorem shift_one {g c d : ℕ} (hc : c<2*vertexCount g)
    (h : d=c+1 ∨ d+2*vertexCount g=c+1) :
    c%2+d%2=1 ∧ (baseShift g c+(2*g+c%2)=baseShift g d ∨
       baseShift g c+(2*g+c%2)=baseShift g d+vertexCount g) := by
  unfold vertexCount at hc h ⊢
  constructor
  · omega
  · unfold baseShift
    split_ifs <;> omega

private theorem shift_two {g c d : ℕ} (hc : c<2*vertexCount g)
    (h : d=c+2 ∨ d+2*vertexCount g=c+2) :
    c%2=d%2 ∧ (baseShift g c+(4*g+1)=baseShift g d ∨
       baseShift g c+(4*g+1)=baseShift g d+vertexCount g) := by
  unfold vertexCount at hc h ⊢
  constructor
  · omega
  · unfold baseShift
    split_ifs <;> omega

theorem near_base_disjoint {g c d x y : ℕ} (hg : 15≤ g) (hc : c<2*vertexCount g)
    (hn : NearBase g c d) (hx : Support g (c%2) x) (hy : Support g (d%2) y) :
    rotate (vertexCount g) x (baseShift g c) ≠ rotate (vertexCount g) y (baseShift g d) := by
  intro he
  have hoff := rotate_eq_offset he
  unfold Support at hx hy
  have cases : (d=c+1 ∨ d+2*vertexCount g=c+1) ∨ (d=c+2 ∨ d+2*vertexCount g=c+2) := by
    unfold NearBase at hn
    tauto
  rcases cases with h|h
  · obtain ⟨hp,hs⟩ := shift_one hc h
    unfold vertexCount at hs hoff
    rcases hs with hs|hs <;> rcases hoff with hoff|hoff|hoff <;> rcases hx with hx|hx <;>
      rcases hy with hy|hy <;> omega
  · obtain ⟨hp,hs⟩ := shift_two hc h
    unfold vertexCount at hs hoff
    rcases hs with hs|hs <;> rcases hoff with hoff|hoff|hoff <;> rcases hx with hx|hx <;>
      rcases hy with hy|hy <;> omega

end CircularIndex.Insertion.ThreeBlock
end

-- ===== from sc/lean/Conjectures/CircularThreeBlockPositions.lean =====
section
/-! Cyclic locations of the three insertions and the starting points of
the two translated unit-edge blocks. -/

namespace CircularIndex.Insertion.ThreeBlock

def colours (g : ℕ) := 2*vertexCount g+9

def unitBlock (c : ℕ) : Prop := c<3 ∨ (9≤ c ∧ c<12)
def lastBlock (c : ℕ) : Prop := 18≤ c ∧ c<21

instance (c : ℕ) : Decidable (unitBlock c) := by unfold unitBlock; infer_instance
instance (c : ℕ) : Decidable (lastBlock c) := by unfold lastBlock; infer_instance

def reference (c : ℕ) :=
  if c<3 then c else if 21≤ c then c-9 else if 12≤ c then c-6 else c-3

theorem reference_lt {g c : ℕ} (hg : 15≤ g) (hc : c< colours g) :
    reference c<2*vertexCount g := by
  unfold reference colours vertexCount at *
  split_ifs <;> omega

theorem original_position_inj {c d : ℕ} (hc : ¬unitBlock c) (hd : ¬unitBlock d)
    (hc' : ¬lastBlock c) (hd' : ¬lastBlock d) (he : reference c=reference d) : c=d := by
  unfold unitBlock at hc hd
  unfold lastBlock at hc' hd'
  unfold reference at he
  split_ifs at he <;> omega

theorem near_reference {g c d : ℕ} (hg : 15≤ g) (hc : c< colours g) (hd : d< colours g)
    (hn : Near (colours g) c d) :
    NearBase g (reference c) (reference d) ∨ NearBase g (reference d) (reference c) := by
  unfold Near NearBase reference colours vertexCount at *
  split_ifs <;> omega

def parallelStart (g ε j : ℕ) := if j<3 then ε+2*j else 2*g+1+2*j

theorem parallel_support {g ε j : ℕ} (hg : 15≤ g) (hε : ε<2) (hj : j< g) :
    Support g ε (parallelStart g ε j) ∧ Support g ε (parallelStart g ε j+1) ∧
    parallelStart g ε j+1< vertexCount g := by
  unfold Support parallelStart vertexCount
  split <;> omega

theorem parallel_matching {g ε i j : ℕ} (hg : 15≤ g) (hε : ε<2)
    (h : parallelStart g ε i=parallelStart g ε j ∨ parallelStart g ε i=parallelStart g ε j+1 ∨
         parallelStart g ε i+1=parallelStart g ε j ∨ parallelStart g ε i+1=parallelStart g ε j+1) :
    i=j := by
  unfold parallelStart at h
  split_ifs at h <;> omega

def firstBlockStart (g r j : ℕ) :=
  if r=0 then (if j<3 then 2*j else 2*g+1+2*j)
  else if r=1 then (if j<3 then 2*g+1+2*j else 4*g+1+2*j)
  else (if j<3 then 4*g+1+2*j else 1+2*j)

theorem added_start {g c j : ℕ} (hg : 15≤ g) (hj : j< g) (ha : unitBlock c) :
    rotate (vertexCount g) (parallelStart g (reference c%2) j) (baseShift g (reference c)) =
      firstBlockStart g (if c<3 then c else c-9) j + (if c<3 then 0 else 1) := by
  unfold unitBlock at ha
  have hc : c=0 ∨ c=1 ∨ c=2 ∨ c=9 ∨ c=10 ∨ c=11 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [reference,baseShift,parallelStart,firstBlockStart,rotate,vertexCount] <;>
    split_ifs <;> omega

private theorem firstBlock_inj {g r s i j u v : ℕ} (hg : 15≤ g) (hr : r<3) (hs : s<3)
    (hi : i< g) (hj : j< g) (hu : u<2) (hv : v<2)
    (he : firstBlockStart g r i+u=firstBlockStart g s j+v) : r=s ∧ i=j ∧ u=v := by
  unfold firstBlockStart at he
  split_ifs at he <;> omega

theorem added_start_inj {g c d i j : ℕ} (hg : 15≤ g) (hi : i< g) (hj : j< g)
    (hc : unitBlock c) (hd : unitBlock d)
    (he : rotate (vertexCount g) (parallelStart g (reference c%2) i) (baseShift g (reference c)) =
          rotate (vertexCount g) (parallelStart g (reference d%2) j) (baseShift g (reference d))) :
    c=d ∧ i=j := by
  rw [added_start hg hi hc,added_start hg hj hd] at he
  obtain ⟨hr,hij,hu⟩ := firstBlock_inj hg (by unfold unitBlock at hc; split <;> omega)
    (by unfold unitBlock at hd; split <;> omega) hi hj (by split <;> omega) (by split <;> omega) he
  unfold unitBlock at hc hd
  split_ifs at hr hu <;> omega

end CircularIndex.Insertion.ThreeBlock
end

-- ===== from sc/lean/Conjectures/CircularThreeBlockTiles.lean =====
section
/-! Match the two intervals of a third-block class by edges of lengths three
and five. The long interval is partitioned into six- and ten-vertex pieces. -/

namespace CircularIndex.Insertion.ThreeBlock

def triples (g : ℕ) := (2*(g-3))%5
def quintuples (g : ℕ) := (g-3-3*triples g)/5

theorem packing {g : ℕ} (hg : 15≤ g) : 3*triples g+5*quintuples g=g-3 := by
  unfold triples quintuples
  unfold triples
  omega

/-- Both block sizes are arbitrary subject to the equation of Section 5. -/
structure Packing (g : ℕ) where
  six : ℕ
  ten : ℕ
  count : 3*six+5*ten=g-3

def canonicalPacking {g : ℕ} (hg : 15≤ g) : Packing g := ⟨triples g,quintuples g,packing hg⟩

inductive Tile (g : ℕ) (K : Packing g) (ε : ℕ) : ℕ → ℕ → ℕ → Prop where
  | short (j : ℕ) (hj : j<3) : Tile g K ε j (ε+j) (ε+j+3)
  | triple (k r : ℕ) (hk : k< K.six) (hr : r<3) :
      Tile g K ε (3+3*k+r) (2*g+7+6*k+r) (2*g+7+6*k+r+3)
  | quintuple (k r : ℕ) (hk : k< K.ten) (hr : r<5) :
      Tile g K ε (3+3*K.six+5*k+r)
        (2*g+7+6*K.six+10*k+r) (2*g+7+6*K.six+10*k+r+5)

theorem tile_exists {g ε j : ℕ} {K : Packing g} (_hg : 15≤ g) (hj : j< g) : ∃ a b, Tile g K ε j a b := by
  by_cases h : j<3
  · exact ⟨_,_,.short j h⟩
  have count := K.count
  by_cases h' : j-3<3*K.six
  · let k := (j-3)/3
    let r := (j-3)%3
    have e : j=3+3*k+r := by dsimp [k,r]; omega
    rw [e]
    exact ⟨_,_,.triple k r (by dsimp [k]; omega) (Nat.mod_lt _ (by decide +kernel))⟩
  · let k := (j-3-3*K.six)/5
    let r := (j-3-3*K.six)%5
    have e : j=3+3*K.six+5*k+r := by dsimp [k,r]; omega
    rw [e]
    exact ⟨_,_,.quintuple k r (by dsimp [k]; omega) (Nat.mod_lt _ (by decide +kernel))⟩

theorem tile_bounds {g ε j a b : ℕ} {K : Packing g} (hg : 15≤ g) (hε : ε<2) (h : Tile g K ε j a b) :
    a< b ∧ b< vertexCount g ∧ Support g ε a ∧ Support g ε b ∧ (b=a+3 ∨ b=a+5) := by
  have count := K.count
  unfold vertexCount Support
  cases h <;> omega

theorem tile_matching {g ε i j a b c d : ℕ} {K : Packing g} (hg : 15≤ g) (hε : ε<2)
    (h : Tile g K ε i a b) (k : Tile g K ε j c d) (hv : a=c ∨ a=d ∨ b=c ∨ b=d) : i=j := by
  cases h <;> cases k <;> omega

theorem tile_unique {g ε j a b c d : ℕ} {K : Packing g} (h : Tile g K ε j a b) (k : Tile g K ε j c d) :
    a=c ∧ b=d := by
  generalize he : j=j' at k
  cases h <;> cases k <;> omega

theorem tile_length {g ε j a b : ℕ} {K : Packing g} (hg : 15≤ g) (hε : ε<2) (h : Tile g K ε j a b) :
    cyclicLength (vertexCount g) a b=3 ∨ cyclicLength (vertexCount g) a b=5 := by
  obtain ⟨_,_,_,_,hl⟩ := tile_bounds hg hε h
  unfold cyclicLength vertexCount
  omega

end CircularIndex.Insertion.ThreeBlock
end

-- ===== from sc/lean/Conjectures/CircularThreeBlockEdges.lean =====
section
/-! Every scheduled edge is obtained by rotating one of the two original
base matchings or one of the three inserted matchings. -/

namespace CircularIndex.Insertion.ThreeBlock

noncomputable def chosenPair (g ε j : ℕ) : ℕ × ℕ :=
  Classical.epsilon (fun z : ℕ × ℕ => Pair g ε j z.1 z.2)

theorem chosenPair_spec {g ε j : ℕ} (hg : 15≤ g) (hε : ε<2) (hj : j< g) :
    Pair g ε j (chosenPair g ε j).1 (chosenPair g ε j).2 := by
  apply Classical.epsilon_spec (p := fun z : ℕ × ℕ => Pair g ε j z.1 z.2)
  obtain ⟨a,b,h⟩ := pair_exists hg hε hj
  exact ⟨(a,b),h⟩

noncomputable def chosenTile (g : ℕ) (K : Packing g) (ε j : ℕ) : ℕ × ℕ :=
  Classical.epsilon (fun z : ℕ × ℕ => Tile g K ε j z.1 z.2)

theorem chosenTile_spec {g ε j : ℕ} {K : Packing g} (hg : 15≤ g) (hj : j< g) :
    Tile g K ε j (chosenTile g K ε j).1 (chosenTile g K ε j).2 := by
  apply Classical.epsilon_spec (p := fun z : ℕ × ℕ => Tile g K ε j z.1 z.2)
  obtain ⟨a,b,h⟩ := tile_exists (K := K) (ε := ε) hg hj
  exact ⟨(a,b),h⟩

def kind (c : ℕ) := reference c%2

noncomputable def rawPair (g : ℕ) (K : Packing g) (c j : ℕ) : ℕ × ℕ :=
  if unitBlock c then
    let a := parallelStart g (kind c) j
    (a,a+1)
  else if lastBlock c then chosenTile g K (kind c) j else chosenPair g (kind c) j

theorem rawPair_spec {g c j : ℕ} {K : Packing g} (hg : 15≤ g) (hj : j< g) :
    let z := rawPair g K c j
    z.1< z.2 ∧ z.2< vertexCount g ∧ Support g (kind c) z.1 ∧ Support g (kind c) z.2 := by
  dsimp only
  have hε : kind c<2 := Nat.mod_lt _ (by decide +kernel)
  by_cases h : unitBlock c
  · rw [rawPair,if_pos h]
    obtain ⟨ha,hb,hn⟩ := parallel_support hg hε hj
    exact ⟨Nat.lt_succ_self _,hn,ha,hb⟩
  · rw [rawPair,if_neg h]
    by_cases k : lastBlock c
    · rw [if_pos k]
      obtain ⟨hab,hn,ha,hb,_⟩ := tile_bounds hg hε (chosenTile_spec (K := K) hg hj)
      exact ⟨hab,hn,ha,hb⟩
    · rw [if_neg k]
      exact pair_bounds hg (chosenPair_spec hg hε hj)

noncomputable def rotatedPair (g : ℕ) (K : Packing g) (c j : ℕ) : ℕ × ℕ :=
  let z := rawPair g K c j
  let t := baseShift g (reference c)
  (rotate (vertexCount g) z.1 t, rotate (vertexCount g) z.2 t)

theorem rotatedPair_bounds {g c j : ℕ} {K : Packing g} (hg : 15≤ g) (hc : c< colours g) (hj : j< g) :
    let z := rotatedPair g K c j
    z.1< vertexCount g ∧ z.2< vertexCount g ∧ z.1≠z.2 := by
  obtain ⟨hab,hr,_,_⟩ := rawPair_spec (K := K) (c := c) hg hj
  have hs := baseShift_lt (reference_lt hg hc)
  exact ⟨rotate_lt (hab.trans hr) hs,rotate_lt hr hs,fun h => hab.ne (rotate_left_inj (hab.trans hr) hr hs h)⟩

theorem rotatedPair_distance {g c j : ℕ} {K : Packing g} (hg : 15≤ g) (hc : c< colours g) (hj : j< g) :
    let z := rotatedPair g K c j
    let r := rawPair g K c j
    distance (vertexCount g) z.1 z.2=cyclicLength (vertexCount g) r.1 r.2 := by
  obtain ⟨hab,hr,_,_⟩ := rawPair_spec (K := K) (c := c) hg hj
  exact rotated_distance hab hr (baseShift_lt (reference_lt hg hc))


theorem unit_length {g c j : ℕ} {K : Packing g} (hg : 15≤ g) (h : unitBlock c) :
    cyclicLength (vertexCount g) (rawPair g K c j).1 (rawPair g K c j).2=1 := by
  simp only [rawPair,if_pos h]
  change min ((parallelStart g (kind c) j+1)-parallelStart g (kind c) j)
    (6*g+1-((parallelStart g (kind c) j+1)-parallelStart g (kind c) j))=1
  omega

theorem last_length {g c j : ℕ} {K : Packing g} (hg : 15≤ g) (hj : j< g) (h : lastBlock c) :
    let z := rawPair g K c j
    cyclicLength (vertexCount g) z.1 z.2=3 ∨ cyclicLength (vertexCount g) z.1 z.2=5 := by
  have h' : ¬unitBlock c := by unfold lastBlock at h; unfold unitBlock; omega
  dsimp only
  simp only [rawPair,if_neg h',if_pos h]
  exact tile_length hg (show kind c<2 from Nat.mod_lt _ (by decide +kernel)) (chosenTile_spec (K := K) hg hj)

theorem original_length {g c j : ℕ} {K : Packing g} (hg : 15≤ g) (hj : j< g) (h : ¬unitBlock c) (k : ¬lastBlock c) :
    let z := rawPair g K c j
    let d := cyclicLength (vertexCount g) z.1 z.2
    d≠1 ∧ d≠3 ∧ d≠5 := by
  dsimp only
  simp only [rawPair,if_neg h,if_neg k]
  exact pair_avoids_blocks hg (chosenPair_spec hg (show kind c<2 from Nat.mod_lt _ (by decide +kernel)) hj)

end CircularIndex.Insertion.ThreeBlock
end

-- ===== from sc/lean/Conjectures/CircularThreeBlockWindows.lean =====
section
/-! Any three consecutive scheduled classes are pairwise vertex-disjoint.
Each individual class is a matching. -/

namespace CircularIndex.Insertion.ThreeBlock

theorem same_class_matching {g c i j : Nat} {K : Packing g} (hg : 15≤ g)
    (hc : c< colours g) (hi : i< g) (hj : j< g)
    (hm : Meeting (rotatedPair g K c i) (rotatedPair g K c j)) : i=j := by
  obtain ⟨h₁,h₂,_,_⟩ := rawPair_spec (K := K) (c := c) hg hi
  obtain ⟨h₃,h₄,_,_⟩ := rawPair_spec (K := K) (c := c) hg hj
  have ht := baseShift_lt (reference_lt hg hc)
  have hraw : Meeting (rawPair g K c i) (rawPair g K c j) := by
    rcases hm with h|h|h|h
    · exact Or.inl (rotate_left_inj (h₁.trans h₂) (h₃.trans h₄) ht h)
    · exact Or.inr (Or.inl (rotate_left_inj (h₁.trans h₂) h₄ ht h))
    · exact Or.inr (Or.inr (Or.inl (rotate_left_inj h₂ (h₃.trans h₄) ht h)))
    · exact Or.inr (Or.inr (Or.inr (rotate_left_inj h₂ h₄ ht h)))
  have hε : kind c<2 := Nat.mod_lt _ (by decide +kernel)
  by_cases ha : unitBlock c
  · exact parallel_matching hg hε (by simpa only [Meeting,rawPair,if_pos ha] using hraw)
  by_cases ht : lastBlock c
  · exact tile_matching hg hε (chosenTile_spec (K := K) hg hi) (chosenTile_spec (K := K) hg hj)
      (by simpa only [Meeting,rawPair,if_neg ha,if_pos ht] using hraw)
  · exact pair_matching hg (chosenPair_spec hg hε hi) (chosenPair_spec hg hε hj)
      (by simpa only [Meeting,rawPair,if_neg ha,if_neg ht] using hraw)

theorem scheduled_window {g c d i j : Nat} {K : Packing g} (hg : 15≤ g)
    (hc : c< colours g) (hd : d< colours g) (hi : i< g) (hj : j< g)
    (hn : Near (colours g) c d) :
    ¬ Meeting (rotatedPair g K c i) (rotatedPair g K d j) := by
  obtain ⟨_,_,h₁,h₂⟩ := rawPair_spec (K := K) (c := c) hg hi
  obtain ⟨_,_,h₃,h₄⟩ := rawPair_spec (K := K) (c := d) hg hj
  have sep {x y : Nat} (hx : Support g (kind c) x) (hy : Support g (kind d) y) :
      rotate (vertexCount g) x (baseShift g (reference c)) ≠
      rotate (vertexCount g) y (baseShift g (reference d)) := by
    rcases near_reference hg hc hd hn with h|h
    · exact near_base_disjoint hg (reference_lt hg hc) h hx hy
    · exact (near_base_disjoint hg (reference_lt hg hd) h hy hx).symm
  intro hm
  rcases hm with h|h|h|h
  · exact sep h₁ h₃ h
  · exact sep h₁ h₄ h
  · exact sep h₂ h₃ h
  · exact sep h₂ h₄ h

end CircularIndex.Insertion.ThreeBlock
end

-- ===== from sc/lean/Conjectures/CircularThreeBlockInjective.lean =====
section
/-! Injectivity of the assignment of unordered edges to colour and slot. -/

namespace CircularIndex.Insertion.ThreeBlock

private theorem original_edges_inj_CircularThreeBlockInjective {g c d i j : Nat} {K : Packing g} (hg : 15≤ g)
    (hc : c< colours g) (hd : d< colours g) (hi : i< g) (hj : j< g)
    (hac : ¬unitBlock c) (had : ¬unitBlock d) (htc : ¬lastBlock c) (htd : ¬lastBlock d)
    (hl : cyclicLength (vertexCount g) (rawPair g K c i).1 (rawPair g K c i).2 =
          cyclicLength (vertexCount g) (rawPair g K d j).1 (rawPair g K d j).2)
    (he : SameEnds (rotatedPair g K c i).1 (rotatedPair g K c i).2
                   (rotatedPair g K d j).1 (rotatedPair g K d j).2) :
    c=d ∧ i=j := by
  have h₁ := chosenPair_spec hg (show kind c<2 from Nat.mod_lt _ (by decide +kernel)) hi
  have h₂ := chosenPair_spec hg (show kind d<2 from Nat.mod_lt _ (by decide +kernel)) hj
  simp only [rawPair,if_neg hac,if_neg had,if_neg htc,if_neg htd] at hl
  obtain ⟨hk,hij⟩ := pair_length_injective hg h₁ h₂ hl
  subst j
  simp only [rotatedPair,rawPair,if_neg hac,if_neg had,if_neg htc,if_neg htd,←hk] at he
  obtain ⟨hab,hr,_,_⟩ := pair_bounds hg h₁
  have hrc := reference_lt hg hc
  have hrd := reference_lt hg hd
  have ht := rotate_pair_inj hab hr (baseShift_lt hrc) (baseShift_lt hrd) he
  exact ⟨original_position_inj hac had htc htd (baseShift_inj hrc hrd hk ht),rfl⟩

private theorem last_edges_inj {g c d i j : ℕ} {K : Packing g} (hg : 15≤ g)
    (hc : c< colours g) (hd : d< colours g) (hi : i< g) (hj : j< g)
    (htc : lastBlock c) (htd : lastBlock d)
    (he : SameEnds (rotatedPair g K c i).1 (rotatedPair g K c i).2
                   (rotatedPair g K d j).1 (rotatedPair g K d j).2) : c=d ∧ i=j := by
  have hm : Meeting (rotatedPair g K c i) (rotatedPair g K d j) := by
    rcases he with h|h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
  by_cases eq : c=d
  · subst d
    exact ⟨rfl,same_class_matching hg hc hi hj hm⟩
  unfold lastBlock at htc htd
  by_cases lt : c< d
  · exact False.elim ((scheduled_window hg hc hd hi hj (by unfold Near; omega)) hm)
  · have hm' : Meeting (rotatedPair g K d j) (rotatedPair g K c i) := by
      rcases he with h|h
      · exact Or.inl h.1.symm
      · exact Or.inr (Or.inl h.2.symm)
    exact False.elim ((scheduled_window hg hd hc hj hi (by unfold Near; omega)) hm')

theorem rotatedPair_inj {g c d i j : ℕ} {K : Packing g} (hg : 15≤ g)
    (hc : c< colours g) (hd : d< colours g) (hi : i< g) (hj : j< g)
    (he : SameEnds (rotatedPair g K c i).1 (rotatedPair g K c i).2
                   (rotatedPair g K d j).1 (rotatedPair g K d j).2) : c=d ∧ i=j := by
  have hl := (rotatedPair_distance (K := K) hg hc hi).symm.trans
    ((same_distance (n := vertexCount g) he).trans (rotatedPair_distance hg hd hj))
  by_cases hac : unitBlock c <;> by_cases had : unitBlock d
  · have hs₁ := baseShift_lt (reference_lt hg hc)
    have hs₂ := baseShift_lt (reference_lt hg hd)
    have hb₁ := (parallel_support hg (show kind c<2 from Nat.mod_lt _ (by decide +kernel)) hi).2.2
    have hb₂ := (parallel_support hg (show kind d<2 from Nat.mod_lt _ (by decide +kernel)) hj).2.2
    simp only [rotatedPair,rawPair,if_pos hac,if_pos had] at he
    exact added_start_inj hg hi hj hac had
      (unit_start (by unfold vertexCount; omega) hb₁ hb₂ hs₁ hs₂ he)
  · have hu := unit_length (K := K) (j := i) hg hac
    by_cases ht : lastBlock d
    · have hv := last_length (K := K) hg hj ht; omega
    · have hv := original_length (K := K) hg hj had ht; omega
  · have hu := unit_length (K := K) (j := j) hg had
    by_cases ht : lastBlock c
    · have hv := last_length (K := K) hg hi ht; omega
    · have hv := original_length (K := K) hg hi hac ht; omega
  · by_cases htc : lastBlock c <;> by_cases htd : lastBlock d
    · exact last_edges_inj hg hc hd hi hj htc htd he
    · have hu := last_length (K := K) hg hi htc
      have hv := original_length (K := K) hg hj had htd
      omega
    · have hu := last_length (K := K) hg hj htd
      have hv := original_length (K := K) hg hi hac htc
      omega
    · exact original_edges_inj_CircularThreeBlockInjective hg hc hd hi hj hac had htc htd hl he

end CircularIndex.Insertion.ThreeBlock
end

-- ===== from sc/lean/Conjectures/CircularThreeBlockGraphs.lean =====
section
/-! The three-block construction as a finite simple graph for every permitted
decomposition of the interval into six- and ten-vertex pieces. -/

namespace CircularIndex.Insertion.ThreeBlock

private theorem near_of_small_CircularThreeBlockGraphs {p : ℕ} [NeZero p] (hp : 3≤ p) {c d : Fin p}
    (hne : c≠d) (hlt : ((d.val : ZMod p)-(c.val : ZMod p)).val < 3) :
    Near p c.val d.val := by
  let k := ((d.val : ZMod p)-(c.val : ZMod p)).val
  have he : (c.val+k)%p = d.val := by
    have eqn : (c.val : ZMod p) + ((d.val : ZMod p)-(c.val : ZMod p)) = (d.val : ZMod p) := by abel
    have eqv := congrArg ZMod.val eqn
    rw [ZMod.val_add,ZMod.val_natCast_of_lt c.isLt,ZMod.val_natCast_of_lt d.isLt] at eqv
    exact eqv
  have hk : k < 3 := hlt
  have hc := c.isLt
  have hdiff : c.val≠d.val := fun h => hne (Fin.ext h)
  unfold Near
  by_cases h : c.val+k < p
  · rw [Nat.mod_eq_of_lt h] at he
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : p≤ c.val+k),Nat.mod_eq_of_lt (by omega)] at he
    omega

section
variable {g : ℕ} (hg : 15≤ g) (K : Packing g)

noncomputable def endpoints (i : Fin (colours g) × Fin g) :
    Fin (vertexCount g) × Fin (vertexCount g) :=
  let z := rotatedPair g K i.1.val i.2.val
  let h := rotatedPair_bounds (K := K) hg i.1.isLt i.2.isLt
  (⟨z.1,h.1⟩,⟨z.2,h.2.1⟩)

noncomputable def scheduledPair (i : Fin (colours g) × Fin g) : Sym2 (Fin (vertexCount g)) :=
  s((endpoints hg K i).1,(endpoints hg K i).2)

theorem scheduledPair_loopless (i : Fin (colours g) × Fin g) :
    ¬(scheduledPair hg K i).IsDiag := by
  intro h
  exact (rotatedPair_bounds (K := K) hg i.1.isLt i.2.isLt).2.2
    (congrArg Fin.val (Sym2.mk_isDiag_iff.mp h))

theorem scheduledPair_inj : Function.Injective (scheduledPair hg K) := by
  intro i j h
  have he : SameEnds (rotatedPair g K i.1.val i.2.val).1 (rotatedPair g K i.1.val i.2.val).2
    (rotatedPair g K j.1.val j.2.val).1 (rotatedPair g K j.1.val j.2.val).2 := by
    rcases Sym2.eq_iff.mp h with ⟨ha,hb'⟩|⟨ha,hb'⟩
    · exact Or.inl ⟨congrArg Fin.val ha,congrArg Fin.val hb'⟩
    · exact Or.inr ⟨congrArg Fin.val ha,congrArg Fin.val hb'⟩
  obtain ⟨hc,hk⟩ := rotatedPair_inj (K := K) hg i.1.isLt j.1.isLt i.2.isLt j.2.isLt he
  exact Prod.ext (Fin.ext hc) (Fin.ext hk)

theorem scheduledPair_meeting (i j : Fin (colours g) × Fin g)
    (hv : ∃ v, v ∈ scheduledPair hg K i ∧ v ∈ scheduledPair hg K j) :
    Meeting (rotatedPair g K i.1.val i.2.val) (rotatedPair g K j.1.val j.2.val) := by
  obtain ⟨v,h₁,h₂⟩ := hv
  rcases Sym2.mem_iff.mp h₁ with h₁|h₁ <;> rcases Sym2.mem_iff.mp h₂ with h₂|h₂
  · exact Or.inl (congrArg Fin.val (h₁.symm.trans h₂))
  · exact Or.inr (Or.inl (congrArg Fin.val (h₁.symm.trans h₂)))
  · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val (h₁.symm.trans h₂))))
  · exact Or.inr (Or.inr (Or.inr (congrArg Fin.val (h₁.symm.trans h₂))))

noncomputable def schedule : ClassSchedule (vertexCount g) (colours g) g where
  pair := scheduledPair hg K
  loopless := scheduledPair_loopless hg K
  pairs_injective := scheduledPair_inj hg K
  separated i j hne hv := by
    have hm := scheduledPair_meeting hg K i j hv
    by_cases hcol : i.1=j.1
    · have hm' : Meeting (rotatedPair g K i.1.val i.2.val) (rotatedPair g K i.1.val j.2.val) := by
        simpa only [hcol] using hm
      have hk := same_class_matching (K := K) hg i.1.isLt i.2.isLt j.2.isLt hm'
      exact False.elim (hne (Prod.ext hcol (Fin.ext hk)))
    · have hp : 3≤ colours g := by unfold colours vertexCount; omega
      let _ : NeZero (colours g) := ⟨by omega⟩
      by_contra! hlt
      exact scheduled_window (K := K) hg i.1.isLt j.1.isLt i.2.isLt j.2.isLt
        (near_of_small_CircularThreeBlockGraphs hp hcol hlt) hm

end

theorem graph_degree_and_index {g : ℕ} (hg : 15≤ g) (K : Packing g) :
    let S := schedule hg K
    (∀ v, S.graph.degree v ≤ 4*g+3) ∧ (∃ v, S.graph.degree v=4*g+3) ∧
    circularChromaticIndex S.graph=((4*g+3 : ℕ) : ℝ)+2/3 := by
  let S := schedule hg K
  have hp : 3≤ colours g := by unfold colours vertexCount; omega
  have hp' : colours g=3*(4*g+3)+2 := by unfold colours vertexCount; omega
  let _ : NeZero (colours g) := ⟨by omega⟩
  have havg : vertexCount g*(4*g+3-1)<2*(colours g*g) := by
    unfold vertexCount colours
    change (6*g+1)*(4*g+2)<2*((2*(6*g+1)+9)*g)
    nlinarith
  have hdeg := S.max_degree _ hp' hp havg
  refine ⟨hdeg.1,hdeg.2,?_⟩
  rw [S.exact_index (by omega) rfl hp,hp']
  push_cast
  ring

end CircularIndex.Insertion.ThreeBlock
end

-- ===== from sc/lean/Conjectures/CircularThreeBlockDeficit.lean =====
section
/-! Three unused colour windows force the degree of a vertex strictly below
the general window bound. -/

namespace CircularIndex.Insertion.ThreeBlock

open SimpleGraph

theorem degree_lt_of_empty_windows {n p k d z : ℕ} [NeZero p] (S : ClassSchedule n p k)
    (v : Fin n) (hp : p=3*d+2) (hz : z+4< p)
    (miss : ∀ i : Fin p × Fin k, z ≤ i.1.val → i.1.val ≤ z+4 → v ∉ S.pair i) :
    S.graph.degree v< d := by
  classical
  let edge (e : S.graph.incidenceSet v) : S.graph.edgeSet := ⟨e.val,e.property.1⟩
  let start (a : S.graph.incidenceSet v × Fin 3) : ZMod p :=
    S.coloring.colors (edge a.1)-(a.2.val : ZMod p)
  let reserve (a : Fin 3) : ZMod p := ((z+a.val : ℕ) : ZMod p)
  have offset (a : S.graph.incidenceSet v × Fin 3) :
      (S.coloring.colors (edge a.1)-start a).val=a.2.val := by
    dsimp only [start]
    rw [sub_sub_cancel,ZMod.val_natCast_of_lt (a.2.isLt.trans_le (by omega))]
  have left : Function.Injective start := by
    intro a b h
    have e := S.coloring.window_matching (start a) (edge a.1) (edge b.1)
      (by rw [offset]; exact a.2.isLt) (by rw [h,offset]; exact b.2.isLt)
      ⟨v,a.1.property.2,b.1.property.2⟩
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun x : S.graph.edgeSet => x.val) e)
    · apply Fin.ext
      rw [←offset a,←offset b,h,e]
  have right : Function.Injective reserve := by
    intro a b h
    have ev := congrArg ZMod.val h
    dsimp only [reserve] at ev
    rw [ZMod.val_natCast_of_lt (by omega : z+a.val< p),ZMod.val_natCast_of_lt (by omega : z+b.val< p)] at ev
    exact Fin.ext (by omega)
  have apart (a : S.graph.incidenceSet v × Fin 3) (r : Fin 3) : start a ≠ reserve r := by
    intro eq
    let i := S.edgeEquiv.symm (edge a.1)
    have val : ((i.1.val : ℕ) : ZMod p)=((z+r.val+a.2.val : ℕ) : ZMod p) := by
      rw [Nat.cast_add]
      exact sub_eq_iff_eq_add.mp eq
    have hv := congrArg ZMod.val val
    rw [ZMod.val_natCast_of_lt i.1.isLt,ZMod.val_natCast_of_lt (by omega : z+r.val+a.2.val< p)] at hv
    have ep : S.pair i=(edge a.1).val := congrArg Subtype.val (S.edgeEquiv.apply_symm_apply _)
    exact miss i (by omega) (by omega) (ep ▸ a.1.property.2)
  let assign := Sum.elim start reserve
  have inj : Function.Injective assign := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (left h)
      | inr b => exact False.elim (apart a b h)
    | inr a =>
      cases b with
      | inl b => exact False.elim (apart b a h.symm)
      | inr b => exact congrArg Sum.inr (right h)
  have count := Fintype.card_le_of_injective assign inj
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,S.graph.card_incidenceSet_eq_degree,ZMod.card] at count
  omega

/-- Vertex 6, 7 or 8 is outside the consecutive copies of the same
three original class supports at the corresponding insertion. -/
theorem misses_support {g c x t : ℕ} (hg : 15≤ g) (ht : t<3)
    (hc : 9*t≤ c) (hd : c≤9*t+4) (hx : Support g (kind c) x) :
    rotate (vertexCount g) x (baseShift g (reference c)) ≠ 6+t := by
  rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl
  all_goals interval_cases c
  all_goals norm_num [Support,kind,reference,rotate,baseShift,vertexCount] at hx ⊢
  all_goals split_ifs <;> omega

theorem deficient {g : ℕ} (hg : 15≤ g) (K : Packing g) (t : Fin 3) :
    (schedule hg K).graph.degree (⟨6+t.val,by unfold vertexCount; omega⟩ : Fin (vertexCount g)) < 4*g+3 := by
  let _ : NeZero (colours g) := ⟨by unfold colours vertexCount; omega⟩
  apply degree_lt_of_empty_windows (z := 9*t.val) _ _ (by unfold colours vertexCount; omega)
    (by unfold colours vertexCount; omega)
  intro i h₁ h₂ hv
  obtain ⟨_,_,ha,hb⟩ := rawPair_spec (K := K) (c := i.1.val) hg i.2.isLt
  rcases Sym2.mem_iff.mp hv with h|h
  · exact misses_support hg t.isLt h₁ h₂ ha (congrArg Fin.val h).symm
  · exact misses_support hg t.isLt h₁ h₂ hb (congrArg Fin.val h).symm

end CircularIndex.Insertion.ThreeBlock
end

-- ===== from sc/lean/Conjectures/CircularThreeBlockDegree.lean =====
section
/-! Summing the vertex degrees shows that the three deficient vertices each
miss exactly one edge relative to the maximum. Every other vertex attains it. -/

namespace CircularIndex.Insertion.ThreeBlock

theorem degree_formula {g : ℕ} (hg : 15≤ g) (K : Packing g) (v : Fin (vertexCount g)) :
    (schedule hg K).graph.degree v =
      if v.val=6 ∨ v.val=7 ∨ v.val=8 then 4*g+2 else 4*g+3 := by
  classical
  let S := schedule hg K
  let x : Fin (vertexCount g) := ⟨6,by unfold vertexCount; omega⟩
  let y : Fin (vertexCount g) := ⟨7,by unfold vertexCount; omega⟩
  let z : Fin (vertexCount g) := ⟨8,by unfold vertexCount; omega⟩
  have hxy : x≠y := by simp [x,y]
  have hxz : x≠z := by simp [x,z]
  have hyz : y≠z := by simp [y,z]
  have hx : S.graph.degree x<4*g+3 := deficient hg K 0
  have hy : S.graph.degree y<4*g+3 := deficient hg K 1
  have hz : S.graph.degree z<4*g+3 := deficient hg K 2
  let adjusted (w : Fin (vertexCount g)) := S.graph.degree w +
    (if w=x then 1 else 0) + (if w=y then 1 else 0) + (if w=z then 1 else 0)
  have upper (w : Fin (vertexCount g)) : adjusted w≤4*g+3 := by
    have max := (graph_degree_and_index hg K).1 w
    change S.graph.degree w≤4*g+3 at max
    by_cases hw : w=x
    · subst w; simp [adjusted,hxy,hxz]; omega
    by_cases hw' : w=y
    · subst w; simp [adjusted,hw,hyz]; omega
    by_cases hw'' : w=z
    · subst w; simp [adjusted,hw,hw']; omega
    simp [adjusted,hw,hw',hw'',max]
  have total : (∑ w, adjusted w)=∑ _w : Fin (vertexCount g), (4*g+3) := by
    simp only [adjusted,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    rw [S.graph.sum_degrees_eq_twice_card_edges,← S.graph.card_edgeSet,S.card_edges]
    unfold colours vertexCount
    ring
  have eq : adjusted v=4*g+3 := by
    apply le_antisymm (upper v)
    by_contra! h
    have lt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin (vertexCount g))))
      (fun w _ => upper w) ⟨v,Finset.mem_univ v,h⟩
    omega
  change S.graph.degree v=_
  have ex : v=x ↔ v.val=6 := Fin.ext_iff
  have ey : v=y ↔ v.val=7 := Fin.ext_iff
  have ez : v=z ↔ v.val=8 := Fin.ext_iff
  simp only [adjusted,ex,ey,ez] at eq
  split_ifs at eq ⊢ <;> omega

end CircularIndex.Insertion.ThreeBlock
end

-- ===== from sc/lean/Conjectures/CircularThreeBlockUnique.lean =====
section
/-! The enumerated formulas determine each indexed base edge uniquely. -/

namespace CircularIndex.Insertion.ThreeBlock

private theorem internal_unique {N t s a b c d : ℕ} (hN : 12≤ N)
    (h : Internal N t a b) (k : Internal N s c d) (he : t=s) : a=c ∧ b=d := by
  cases h <;> cases k <;> omega

private theorem cross_unique {g i j x y l m : ℕ} (h : Cross g i x l) (k : Cross g j y m)
    (he : i=j) : x=y ∧ l=m := by
  cases h <;> cases k <;> omega

theorem pair_unique {g ε η i j a b c d : ℕ} (hg : 15≤ g)
    (h : Pair g ε i a b) (k : Pair g η j c d) (he : ε=η) (hi : i=j) : a=c ∧ b=d := by
  cases h <;> cases k
  all_goals try omega
  case secondCross.secondCross =>
    obtain ⟨_,_⟩ := cross_unique (g := g) (by assumption) (by assumption) hi
    omega
  case secondCross.secondNest =>
    obtain ⟨_,_,_,_,_⟩ := cross_bounds (j := i) hg (by assumption)
    omega
  case secondNest.secondCross =>
    obtain ⟨_,_,_,_,_⟩ := cross_bounds (j := j) hg (by assumption)
    omega
  case secondNest.secondNest =>
    obtain ⟨_,_⟩ := internal_unique (N := g-3) (by omega) (t := halfGap g i)
      (s := halfGap g j) (by assumption) (by assumption) (congrArg (halfGap g) hi)
    omega

end CircularIndex.Insertion.ThreeBlock
end

-- ===== from sc/lean/Conjectures/CircularInsertionDegree27.lean =====
section
/-! The labelled 37-vertex graph from the 3-block construction at parameter 6. -/

namespace CircularIndex.Deleted.Degree27

def rows : Array ℕ := #[
  0x2825191613100d0a07ffffff4600ff03504d221f1cffff4affffff43403d3a372b2e3431ff,
  0x2e1f161c1913100dffffff4c00ff090603282522ffff50ffffff494643403d2b343a37ffff,
  0x252b221f1c1913ffffff52ffff0f0c09312e2816ff06ffffff4f4c494643ff3a403dffffff,
  0x2b2825221f1cffffff08ffff18120f37343115ff0cffffff05524f4c4902404643ffffffff,
  0x312e282522ffffff0e15ff1e1b183d3a37ffff12ffffff0b0805524f02464c49ffffffffff,
  0x34312e28ffffff14ffff24211e43403dffff1bffffff110e0b0805024c524fffffffffffff,
  0x373431ffffff1dff172d27244946432aff21ffffff1a14110e0b02520805ffffffffffffff,
  0x3a37ffffff23ffff33302d4f4c492aff27ffffff201d1a141117080e0bffffffffffffffff,
  0x3dffffff29ffff39363305524fffff30ffffff2623201d1a170e1411ffffffffffffffffff,
  0xffffff32ff2c3f3c390b0805ffff36ffffff2f2926232017141d1affffffffffffffffffff,
  0xffff38ff2c45423f110e0bffff3cffffff35322f2926171d2320ffffffffffffffffffffff,
  0xff3effff4b48451a1411ff0242ffffff3b3835322f2c232926ffffffffffffffffffffffff,
  0x44ffff514e4b201d1aff0248ffffff413e3b38352c29322fffffffffffffffffffffffffff,
  0xff01070451262320ffff4effffff4744413e3b2c323835ffffffffffffffffffffffffffff,
  0x10d0a072f2926ffff04ffffff4d4a4744412c383e3bffffffffffffffffffffffffffffff,
  0x13100d35322fff170affffff03504d4a47003e4441ffffffffffffffffffffffffffffffff,
  0x19133b3835ff1610ffffff090603504d00444a47ffffffffffffffffffffffffffffffffff,
  0x1c413e3bffff19ffffff0f0c090603004a504dffffffffffffffffffffffffffffffffffff,
  0x474441ffff1fffffff18120f0c0900500603ffffffffffffffffffffffffffffffffffffff,
  0x4a47ff2b25ffffff1e1b18120f15060c09ffffffffffffffffffffffffffffffffffffffff,
  0x4dff2b2effffff24211e1b18150c120fffffffffffffffffffffffffffffffffffffffffff,
  0xffff34ffffff2d2724211e15121b18ffffffffffffffffffffffffffffffffffffffffffff,
  0xff3affffff33302d2724151b211effffffffffffffffffffffffffffffffffffffffffffff,
  0x40ffffff393633302d2a212724ffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffff3f3c3936332a27302dffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffff45423f3c392a303633ffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff4b4845423f2a363c39ffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x514e4b4845013c423fffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x4514e4b01424845ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x7045101484e4bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xa07014e0451ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xd16040a07ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x160a100dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x101913ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1f1cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x22ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]

private def inverse_CircularInsertionDegree27 : Array ℕ := #[
  0xffff14ffff13ffff0dffffff18ffff09ffff08ffff07ffff06ffff05ffff02ffff01ffff03ffff04ffff24ffff23ffff12ffff11ffff10ffff22ffff21ffff20ffff1fffff1effff1dffff1cffffff15ffff17,
  0xffff0effffff19ffff0affff09ffff08ffff07ffff06ffff03ffff02ffff04ffff00ffff24ffff05ffff13ffff12ffff11ffff23ffff21ffff20ffff22ffff1fffff1effff1dffffff16ffff15ffff14ffff18,
  0x1affff0bffff0affff09ffff08ffff07ffff04ffff03ffff05ffff01ffff00ffff14ffff13ffff23ffff12ffff24ffff22ffff21ffff20ffff1fffff11ffff1effffff17ffff16ffff15ffff0fffffffffffff,
  0xbffff0affff09ffff08ffff05ffff04ffff06ffff02ffff01ffff15ffff14ffff13ffff00ffff24ffff23ffff22ffff21ffff20ffff1fffffff18ffff12ffff17ffff16ffff10ffffff1bffff0cffff07ffff,
  0xaffff09ffff06ffff05ffff07ffff03ffff02ffff16ffff15ffff14ffff01ffff24ffff23ffff00ffff22ffff21ffff20ffffff19ffff18ffff17ffff1bffff11ffffff1cffff0dffff0cffff0bffff08ffff,
  0x7ffff06ffff08ffff04ffff03ffff17ffff16ffff15ffff02ffff00ffff24ffff23ffff22ffff01ffff21ffffff1affff19ffff18ffff12ffffffffffff1dffff0effff0dffff0cffff0bffff0affff09ffff,
  0x9ffff05ffff04ffff18ffff17ffff16ffff03ffff01ffff00ffff24ffff23ffff22ffffff1bffff15ffff1affff19ffff13ffffff1effff0fffff1cffff0effff0dffff0cffff0bffff08ffff07ffff0affff,
  0x5ffff19ffff18ffff17ffff04ffff02ffff01ffff00ffff24ffff23ffffff1cffff1bffff1affff16ffff14ffffff1fffff10ffff0fffff0effff0bffff0dffff0cffff09ffff08ffff0affff06ffff03ffff,
  0x19ffff18ffff05ffff03ffff02ffff01ffff00ffff24ffffff1dffff1cffff1bffff15ffffffffffff20ffff11ffff10ffff0fffff0effff0dffff0cffff0affff09ffff0bffff07ffff06ffff1affff04ffff,
  0x6ffff04ffff03ffff02ffff01ffff00ffffff1effff1dffff1cffff16ffffff21ffff12ffff1fffff11ffff10ffff0fffff0effff0bffff0affff0dffff0cffff08ffff07ffff1bffff1affff19ffff05ffff,
  0x4ffff03ffff02ffff01ffffff1fffff1effff1dffff17ffffff22ffff13ffff12ffff11ffff20ffff10ffff0fffff0cffff0bffff0dffff09ffff0effff08ffff1cffff1bffff1affff07ffff05ffff06ffff,
  0x3ffff02ffffff20ffff1fffff1effff18ffffff23ffff14ffff13ffff12ffff11ffff10ffff0fffff0dffff0cffff0effff0affff09ffff1dffff07ffff1cffff1bffff08ffff06ffff05ffff04ffff19ffff,
  0xff21ffff20ffff1fffff19ffffff24ffff15ffff14ffff13ffff12ffff11ffff0effff0dffff10ffff0fffff0bffff0affff1effff1dffff1cffff08ffff09ffff07ffff06ffff05ffff04ffff03ffff1affff,
  0xff20ffff1affffff00ffff16ffff15ffff14ffff13ffff12ffff0fffff0effff10ffff0cffff11ffff0bffff1fffff1effff1dffff0affff08ffff09ffff07ffff06ffff05ffff04ffffff22ffff21ffff23ff,
  0xffff01ffff17ffff16ffff15ffff14ffff13ffff10ffff0fffff11ffff0dffff0cffff20ffff12ffff1fffff1effff0bffff09ffff08ffff07ffff0affff06ffff05ffffff23ffff22ffff21ffff1bffff24ff,
  0xffff17ffff16ffff15ffff14ffff11ffff10ffff12ffff0effff0dffff21ffff20ffff1fffff0bffff0cffff0affff09ffff08ffff07ffff06ffff1dffffff24ffff23ffff22ffff1cffffff02ffff18ffff13,
  0xffff16ffff15ffff12ffff11ffff13ffff0fffff0effff22ffff21ffff20ffff0dffff0bffff0cffff0affff09ffff08ffff07ffffff00ffff24ffff1effff23ffff1dffffff03ffff19ffff18ffff17ffff14,
  0xffff13ffff12ffff14ffff10ffff0fffff23ffff22ffff21ffff0effff0cffff0bffff0affff0dffff09ffff08ffffff01ffff00ffff24ffff1effff02ffffff04ffff1affff19ffff18ffff17ffff16ffff15,
  0xffff15ffff11ffff10ffff24ffff23ffff22ffff0fffff0dffff0cffff0bffff0affff09ffff0effffff02ffff01ffff00ffff1fffffff05ffff1bffff03ffff1affff19ffff18ffff17ffff14ffff13ffff16,
  0xffff11ffff00ffff24ffff23ffff10ffff0effff0dffff0cffff0bffff0affffff03ffff02ffff21ffff01ffff20ffffff06ffff1cffff1bffff1affff17ffff19ffff18ffff15ffff14ffff16ffff12ffff0f,
  0xffff00ffff24ffff11ffff0fffff0effff0dffff0cffff0bffffff04ffff03ffff02ffff21ffff22ffffff07ffff1dffff1cffff1bffff1affff19ffff18ffff16ffff15ffff17ffff13ffff12ffff01ffff10,
  0xffff12ffff10ffff0fffff0effff0dffff0cffffff05ffff04ffff03ffff22ffffff08ffff1effff06ffff1dffff1cffff1bffff1affff17ffff16ffff19ffff18ffff14ffff13ffff02ffff01ffff00ffff11,
  0xffff10ffff0fffff0effff0dffffff06ffff05ffff04ffff23ffffff09ffff1fffff1effff1dffff07ffff1cffff1bffff18ffff17ffff19ffff15ffff1affff14ffff03ffff02ffff01ffff13ffff11ffff12,
  0xffff0fffff0effffff07ffff06ffff05ffff24ffffff0affff20ffff1fffff1effff1dffff1cffff1bffff19ffff18ffff1affff16ffff15ffff04ffff13ffff03ffff02ffff14ffff12ffff11ffff10ffff00,
  0xffffff08ffff07ffff06ffff00ffffff0bffff21ffff20ffff1fffff1effff1dffff1affff19ffff1cffff1bffff17ffff16ffff05ffff04ffff03ffff14ffff15ffff13ffff12ffff11ffff10ffff0fffff01,
  0x8ffff07ffff01ffffff0cffff22ffff21ffff20ffff1fffff1effff1bffff1affff1cffff18ffff1dffff17ffff06ffff05ffff04ffff16ffff14ffff15ffff13ffff12ffff11ffff10ffffff09ffff0bffff,
  0x2ffffff0dffff23ffff22ffff21ffff20ffff1fffff1cffff1bffff1dffff19ffff18ffff07ffff1effff06ffff05ffff17ffff15ffff14ffff13ffff16ffff12ffff11ffffff0affff09ffff08ffff0cffff,
  0xff24ffff23ffff22ffff21ffff20ffff1dffff1cffff1effff1affff19ffff08ffff07ffff06ffff17ffff18ffff16ffff15ffff14ffff13ffff12ffff04ffffff0bffff0affff09ffff03ffffff0effff1fff,
  0xff23ffff22ffff21ffff1effff1dffff1fffff1bffff1affff09ffff08ffff07ffff19ffff17ffff18ffff16ffff15ffff14ffff13ffffff0cffff06ffff0bffff0affff04ffffff0fffff00ffff24ffff20ff,
  0xff22ffff1fffff1effff20ffff1cffff1bffff0affff09ffff08ffff1affff18ffff17ffff16ffff19ffff15ffff14ffffff0dffff0cffff0bffff0fffff05ffffff10ffff01ffff00ffff24ffff23ffff21ff,
  0xff1fffff21ffff1dffff1cffff0bffff0affff09ffff1bffff19ffff18ffff17ffff16ffff15ffff1affffff0effff0dffff0cffff06ffffff11ffff10ffff02ffff01ffff00ffff24ffff23ffff20ffff22ff,
  0xff1effff1dffff0cffff0bffff0affff1cffff1affff19ffff18ffff17ffff16ffffff0fffff09ffff0effff0dffff07ffffff12ffff03ffff02ffff23ffff01ffff00ffff24ffff21ffff20ffff22ffff1bff,
  0xff0dffff0cffff0bffff1dffff1bffff1affff19ffff18ffff17ffffff10ffff0fffff0effff0affff08ffffff13ffff04ffff03ffff02ffff01ffff24ffff00ffff22ffff21ffff23ffff1fffff1effff1cff,
  0xff0cffff1effff1cffff1bffff1affff19ffff18ffffff11ffff10ffff0fffff09ffffff14ffff13ffff05ffff04ffff03ffff02ffff01ffff23ffff00ffff22ffff24ffff20ffff1fffff0effff0dffff1dff,
  0xff1dffff1cffff1bffff1affff19ffffff12ffff11ffff10ffff0affffff15ffff06ffff05ffff14ffff04ffff03ffff02ffff24ffff23ffff00ffff01ffff21ffff20ffff0fffff0effff0dffff1fffff1eff,
  0xff1cffff1bffff1affffff13ffff12ffff11ffff0bffffff16ffff07ffff06ffff05ffff04ffff02ffff03ffff00ffff24ffff01ffff22ffff21ffff1fffff10ffff0fffff0effff20ffff1effff1dffff0dff,
  0xff1bffffff14ffff13ffff12ffff0cffffff17ffff08ffff07ffff06ffff05ffff04ffff01ffff03ffff00ffff02ffff23ffff22ffff11ffff10ffff20ffff0fffff21ffff1fffff1effff1dffff1cffff0eff]

private def degrees_CircularInsertionDegree27 : Array ℕ := #[27, 27, 26, 27, 27, 26, 27, 27, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27]

abbrev G := tableGraph 37 83 rows

private theorem table_checked : tableOK 37 83 3 27 498 rows inverse_CircularInsertionDegree27 degrees_CircularInsertionDegree27 = true := by
  decide +kernel

theorem exact_index_and_degree :
    (∀ v, G.degree v ≤ 27) ∧ G.degree 0 = 27 ∧
    circularChromaticIndex G = (83 : ℝ)/3 := by
  have h := table_exact_of_ok table_checked 0 rfl
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2]
  norm_num

end CircularIndex.Deleted.Degree27
end

-- ===== from sc/lean/Conjectures/CircularInsertionDegree31.lean =====
section
/-! The labelled 43-vertex graph from the 3-block construction at parameter 7. -/

namespace CircularIndex.Deleted.Degree31

def rows : Array ℕ := #[
  0x2b19251f13ff160a07ffffffffff4c4959565c00032e221c100d5350ffffffffff433d4640343a372831ff,
  0x1f2b2819221c100dffffffffff524f035c06000934ff2516135956ffffffffff49464c403a433d2e37ffff,
  0x312e1f22251613ffffffffff585509060cff0f3a002b1c19035cffffffffff4f4c5240434946343dffffff,
  0x3428222b1c19ffffffffff5e5b0f0c12401543ff31251f0906ffffffffff555258ff494f4c3a46ffffffff,
  0x2eff31251f22ffffffff0805151218ff1b4940372b280f0cffffffff025b585eff4f5552434cffffffffff,
  0xff372b28ffffffffff0e0b1b181e21244f403d312e1512ffffffffff055e0802555b584952ffffffffffff,
  0x3d312effffffffff1411241e27212a55ff4637341b18ffffffffff0b080e025b055e4f58ffffffffffffff,
  0x3734ffffffffff1a172a272dff305b214c3d3a241effffffffff110e1402050b08555effffffffffffffff,
  0x3affffffffff231d302d33023605ff5246432a27ffffffff2017141aff0b110e5b08ffffffffffffffffff,
  0x40ffffffff2926363339ff3c0b02584c49302dffffffffff1d1a2320111714050effffffffffffffffffff,
  0xffffffff2f2c3c393f424511025e524f3633ffffffffff26232920171d1a0b14ffffffffffffffffffffff,
  0xffffff3532453f48424b17ff0858553c39ffffffffff2c292f201d2623111affffffffffffffffffffffff,
  0xffff3b384b484e20511d420e5e5b453fffffffffff322f35ff262c291723ffffffffffffffffffffffffff,
  0xff443e514e54205726ff1408054b48ffffffff4138353bff2c322f1d29ffffffffffffffffffffffffffff,
  0x4a4757545aff5d2c201a0e0b514effffffffff3e3b4441323835262fffffffffffffffffffffffffffffff,
  0x4d5d5a04010732ff2314115754ffffffffff47444a41383e3b2c35ffffffffffffffffffffffffffffffff,
  0x7040aff0d3801291a175d5affffffffff4d4a50413e4744323bffffffffffffffffffffffffffffffffff,
  0xa1041133e012f231d0704ffffffffff535056ff474d4a3844ffffffffffffffffffffffffffffffffffff,
  0x16411947ff3529260d0affffffff0059565cff4d53503e4affffffffffffffffffffffffffffffffffffff,
  0xff1f4d413b2f2c1310ffffffffff035c06005359564750ffffffffffffffffffffffffffffffffffffffff,
  0x2853ff4435321916ffffffffff09060c0059035c4d56ffffffffffffffffffffffffffffffffffffffffff,
  0x59224a3b381f1cffffffffff0f0c1200030906535cffffffffffffffffffffffffffffffffffffffffffff,
  0x2250443e2825ffffffffff151218ff090f0c5906ffffffffffffffffffffffffffffffffffffffffffffff,
  0x564a472e2bffffffff211b181eff0f1512030cffffffffffffffffffffffffffffffffffffffffffffffff,
  0x504d3431ffffffffff241e2721151b180912ffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x533a37ffffffffff2a272d211b241e0f18ffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x433dffffffffff302d3321242a27151effffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x46ffffffffff363339ff2a302d1b27ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffff423c393fff303633242dffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffff453f4842363c392a33ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffff4b484e423c453f3039ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffff514e5442454b48363fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x157545aff4b514e3c48ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x5d5a0401515754454effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x40a01575d5a4b54ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x10015d0704515affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff070d0a5704ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xd13105d0affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x19160710ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1c0d16ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x131cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x25ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]

private def inverse_CircularInsertionDegree31 : Array ℕ := #[
  0xffff18ffff1affff19ffff10ffff0fffffff1cffff1bffff07ffff09ffff06ffff08ffff04ffff03ffff05ffff01ffff15ffff2affff02ffff28ffff14ffff27ffff13ffff29ffff24ffff26ffff12ffff11ffff23ffff22ffffff16ffff17,
  0xffff1affff11ffff10ffffff1dffff1cffff08ffff0affff09ffff05ffff07ffff04ffff06ffff02ffff16ffff00ffff03ffff29ffff28ffff14ffff26ffff2affff25ffff27ffff13ffff12ffff24ffff23ffffff17ffff19ffff1bffff18,
  0xffff11ffffff1effff1dffff09ffff0bffff0affff06ffff05ffff07ffff08ffff03ffff17ffff01ffff04ffff2affff29ffff15ffff00ffff26ffff27ffff28ffff14ffff13ffff25ffff24ffffff18ffff1affff1cffff1bffff12ffff16,
  0x1fffff1effff0affff0cffff0bffff07ffff06ffff08ffff04ffff18ffff1affff02ffff05ffff00ffff2affff16ffff01ffff27ffff29ffff15ffff28ffff14ffff26ffff25ffffff19ffff1bffff1dffff1cffff13ffff12ffffffffffff,
  0xbffff0dffff0cffff08ffff07ffff09ffff05ffff19ffff03ffff06ffff18ffff01ffff00ffff17ffff02ffff28ffff2affff16ffff15ffff27ffff25ffff26ffffff1affff1cffff1effff1dffff14ffff13ffffff20ffff1fffff0effff,
  0xdffff09ffff08ffff0affff06ffff1affff04ffff07ffff02ffff01ffff19ffff18ffff03ffff29ffff00ffff17ffff16ffff28ffff27ffffff1bffff1cffff1dffff1fffff1effff15ffff14ffffff21ffff20ffff0cffff0effff0bffff,
  0x9ffff0bffff07ffff1bffff05ffff08ffff03ffff02ffff19ffff04ffff00ffff2affff01ffff18ffff17ffff29ffff28ffffff1cffff1effff20ffff1dffff1fffff16ffff15ffffff22ffff21ffff0dffff0fffff0effff0affff0cffff,
  0x8ffff1cffff06ffff09ffff04ffff03ffff1affff05ffff00ffff02ffff01ffff19ffff18ffff2affff29ffffff1dffff1fffff21ffff20ffff17ffff1bffff16ffffff23ffff22ffff0effff10ffff0fffff0bffff0affff0cffff0dffff,
  0x7ffff0affff05ffff04ffff1bffff06ffff01ffff03ffff1affff19ffff02ffff00ffff2affffff1effff20ffff22ffff21ffff18ffff17ffffff24ffff12ffff23ffff0fffff11ffff10ffff0cffff0bffff0dffff09ffff1dffff1fffff,
  0x6ffff05ffff1cffff07ffff02ffff04ffff1bffff1affff01ffff00ffff2affffff1fffff21ffff23ffff22ffff19ffff18ffffff25ffff24ffff10ffff0fffff12ffff11ffff0dffff0cffff0effff0affff1effff08ffff0bffff1dffff,
  0x1dffff08ffff03ffff05ffff1cffff1bffff02ffff01ffffff20ffff21ffff22ffff24ffff23ffff1affff19ffffff26ffff25ffff11ffff13ffff12ffff10ffff0effff0dffff0fffff0bffff1fffff09ffff0cffff07ffff06ffff1effff,
  0x4ffff06ffff1dffff1cffff03ffff02ffffff21ffff23ffff25ffff22ffff24ffff1bffff1affffff27ffff26ffff12ffff14ffff13ffff0fffff0effff11ffff10ffff0cffff20ffff0affff0dffff08ffff07ffff1effff09ffff05ffff,
  0x1effff1dffff04ffff03ffffff22ffff24ffff26ffff25ffff1cffff20ffff1bffffff28ffff27ffff13ffff15ffff14ffff10ffff0fffff11ffff0dffff23ffff21ffff0bffff0effff09ffff08ffff1fffff0affff05ffff07ffff06ffff,
  0x5ffff04ffffff23ffff25ffff27ffff26ffff1dffff1cffffff29ffff17ffff28ffff14ffff16ffff15ffff11ffff10ffff12ffff0effff22ffff0cffff24ffff0fffff0affff09ffff20ffff0bffff06ffff08ffff1fffff1effff07ffff,
  0xff24ffff26ffff28ffff27ffff1effff1dffffff2affff29ffff15ffff14ffff17ffff16ffff12ffff11ffff13ffff0fffff23ffff0dffff10ffff0bffff22ffff0affff21ffff0cffff07ffff09ffff20ffff1fffff06ffff05ffff04ffff,
  0xff29ffff28ffff1fffff1effffff00ffff2affff16ffff18ffff17ffff15ffff13ffff12ffff14ffff10ffff24ffff0effff11ffff0cffff0bffff22ffff09ffff0dffff08ffff0affff21ffff20ffff07ffff06ffffff25ffff27ffff26ff,
  0xff20ffff1fffffff01ffff00ffff17ffff19ffff18ffff14ffff13ffff16ffff15ffff11ffff25ffff0fffff12ffff0dffff0cffff23ffff0effff09ffff0affff0bffff22ffff21ffff08ffff07ffffff26ffff28ffff2affff29ffff24ff,
  0xffff02ffff01ffff18ffff1affff19ffff15ffff14ffff16ffff12ffff28ffff26ffff10ffff13ffff0effff0dffff24ffff0fffff0affff0cffff23ffff0bffff22ffff09ffff08ffffff27ffff29ffff00ffff2affff21ffff20ffff25ff,
  0xffff19ffff1bffff1affff16ffff15ffff17ffff13ffff27ffff11ffff29ffff14ffff0fffff0effff25ffff10ffff0bffff0dffff24ffff23ffff0affff08ffff09ffffff28ffff2affff01ffff00ffff22ffff21ffffff03ffff02ffff1c,
  0xffff1bffff17ffff16ffff18ffff14ffff28ffff12ffff15ffff10ffff27ffff0fffff26ffff11ffff0cffff0effff25ffff24ffff0bffff0affffffffffff29ffff00ffff02ffff01ffff23ffff22ffffff04ffff03ffff1affff1cffff19,
  0xffff17ffff19ffff15ffff29ffff13ffff16ffff11ffff10ffff27ffff0effff12ffff0dffff0fffff26ffff25ffff0cffff0bffffff2affff01ffff00ffff03ffff02ffff24ffff23ffffff05ffff04ffff1bffff1dffff1cffff18ffff1a,
  0xffff16ffff2affff14ffff17ffff12ffff11ffff28ffff13ffff0effff0fffff10ffff27ffff26ffff0dffff0cffffff00ffff02ffff04ffff03ffff29ffff25ffff24ffffff06ffff05ffff1cffff1effff1dffff19ffff18ffff1affff1b,
  0xffff15ffff18ffff13ffff12ffff29ffff14ffff0fffff11ffff28ffff10ffff27ffff0effff0dffffff01ffff03ffff05ffff04ffff26ffff25ffff2affffff07ffff06ffff1dffff1fffff1effff1affff19ffff1bffff17ffff00ffff02,
  0xffff14ffff13ffff2affff15ffff10ffff12ffff29ffff28ffff0fffff0dffff0effffff02ffff04ffff06ffff05ffff27ffff26ffffff08ffff07ffff21ffff1effff20ffff1fffff1bffff1affff1cffff18ffff01ffff16ffff19ffff00,
  0xffff00ffff16ffff11ffff13ffff2affff29ffff10ffff0fffffff03ffff04ffff05ffff07ffff06ffff28ffff27ffffff09ffff08ffff1fffff21ffff1effff20ffff1cffff1bffff1dffff19ffff02ffff17ffff1affff15ffff14ffff01,
  0xffff12ffff14ffff00ffff2affff11ffff10ffffff04ffff06ffff08ffff05ffff07ffff29ffff28ffffff0affff09ffff20ffff22ffff21ffff1dffff1fffff1cffff1effff1affff03ffff18ffff1bffff16ffff15ffff01ffff17ffff13,
  0xffff01ffff00ffff12ffff11ffffff05ffff07ffff09ffff08ffff2affff03ffff29ffffff0bffff0affff21ffff23ffff22ffff1effff1dffff1fffff20ffff1bffff04ffff19ffff1cffff17ffff16ffff02ffff18ffff13ffff15ffff14,
  0xffff13ffff12ffffff06ffff08ffff0affff09ffff00ffff2affffffffffff0cffff0bffff22ffff24ffff23ffff1fffff1effff20ffff1cffff05ffff07ffff1affff1dffff18ffff17ffff03ffff19ffff14ffff16ffff02ffff01ffff15,
  0xffffff07ffff09ffff0bffff0affff01ffff00ffffff0dffff0cffff26ffff23ffff25ffff24ffff20ffff1fffff21ffff1dffff06ffff1bffff1effff05ffff19ffff18ffff04ffff1affff15ffff17ffff03ffff02ffff14ffff13ffff12,
  0xaffff0cffff0bffff02ffff01ffffff0effff0dffff24ffff26ffff23ffff25ffff21ffff20ffff22ffff1effff07ffff1cffff1fffff1affff19ffff06ffff05ffff1bffff16ffff18ffff04ffff03ffff15ffff14ffffff08ffff09ffff,
  0xcffff03ffff02ffffff0fffff0effff25ffff27ffff26ffff22ffff24ffff21ffff23ffff1fffff08ffff1dffff20ffff1bffff1affff06ffff1cffff18ffff17ffff19ffff05ffff04ffff16ffff15ffffff09ffff0bffff0dffff0affff,
  0x3ffffff10ffff0fffff26ffff28ffff27ffff23ffff22ffff24ffff25ffff20ffff09ffff1effff21ffff1cffff1bffff07ffff1dffff18ffff1affff19ffff06ffff05ffff17ffff16ffffff0affff0cffff0effff0dffff04ffff08ffff,
  0xff10ffff27ffff29ffff28ffff24ffff23ffff25ffff21ffff0affff0cffff1fffff22ffff1dffff1cffff08ffff1effff19ffff1bffff07ffff06ffff1affff18ffff17ffffff0bffff0dffff0fffff0effff05ffff04ffffff11ffff2aff,
  0xff2affff29ffff25ffff24ffff26ffff22ffff0bffff20ffff23ffff0affff1effff1dffff09ffff1fffff1affff1cffff08ffff07ffff19ffff18ffff17ffffff0cffff0effff10ffff0fffff06ffff05ffffff12ffff11ffff28ffff27ff,
  0xff26ffff25ffff27ffff23ffff0cffff21ffff24ffff1fffff1effff0bffff0affff20ffff1bffff1dffff09ffff08ffff1affff19ffffff0dffff0fffff0effff11ffff10ffff07ffff06ffffff13ffff12ffff29ffff00ffff2affff28ff,
  0xff28ffff24ffff0dffff22ffff25ffff20ffff1fffff0bffff21ffff1dffff1cffff1effff0affff09ffff1bffff1affffff0effff10ffff12ffff11ffff0cffff08ffff07ffffff14ffff13ffff2affff01ffff00ffff27ffff26ffff29ff,
  0xff0effff23ffff26ffff21ffff20ffff0cffff22ffff1dffff1fffff1effff0bffff0affff1cffff1bffffff0fffff11ffff13ffff12ffff09ffff08ffff0dffffff15ffff14ffff00ffff02ffff01ffff28ffff27ffff29ffff25ffff10ff,
  0xff27ffff22ffff21ffff0dffff23ffff1effff20ffff0cffff0bffff1fffff1dffff1cffffff10ffff12ffff14ffff13ffff0affff09ffffff16ffff04ffff15ffff01ffff03ffff02ffff29ffff28ffff2affff26ffff0fffff24ffff11ff,
  0xff22ffff0effff24ffff1fffff21ffff0dffff0cffff1effff1dffff1cffffff11ffff13ffff15ffff14ffff0bffff0affffff17ffff16ffff02ffff01ffff04ffff03ffff2affff29ffff00ffff27ffff10ffff25ffff28ffff23ffff0fff,
  0xff25ffff20ffff22ffff0effff0dffff1fffff1effffff12ffff14ffff13ffff16ffff15ffff0cffff0bffffff18ffff17ffff03ffff05ffff04ffff02ffff00ffff2affff01ffff28ffff11ffff26ffff29ffff24ffff23ffff0fffff21ff,
  0xff23ffff0fffff0effff20ffff1fffffff13ffff15ffff17ffff16ffff11ffff0dffff0cffffff19ffff18ffff04ffff06ffff05ffff01ffff00ffff03ffff02ffff29ffff12ffff27ffff2affff25ffff24ffff10ffff26ffff21ffff22ff,
  0xff0fffff21ffff20ffffff14ffff16ffff18ffff17ffff0effff0dffff12ffffff1affff19ffff05ffff07ffff06ffff02ffff01ffff03ffff2affff15ffff13ffff28ffff00ffff26ffff25ffff11ffff27ffff22ffff24ffff10ffff23ff,
  0xff21ffffff15ffff17ffff19ffff18ffff0fffff0effffff1bffff1affff09ffff06ffff08ffff07ffff03ffff02ffff04ffff00ffff14ffff29ffff16ffff01ffff27ffff26ffff12ffff28ffff23ffff25ffff11ffff10ffff22ffff20ff]

private def degrees_CircularInsertionDegree31 : Array ℕ := #[31, 31, 31, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 31, 31, 31, 31, 31, 31, 31, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31]

abbrev G := tableGraph 43 95 rows

private theorem table_checked : tableOK 43 95 3 31 665 rows inverse_CircularInsertionDegree31 degrees_CircularInsertionDegree31 = true := by
  decide +kernel

theorem exact_index_and_degree :
    (∀ v, G.degree v ≤ 31) ∧ G.degree 0 = 31 ∧
    circularChromaticIndex G = (95 : ℝ)/3 := by
  have h := table_exact_of_ok table_checked 0 rfl
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2]
  norm_num

end CircularIndex.Deleted.Degree31
end

-- ===== from sc/lean/Conjectures/CircularInsertionDegree35.lean =====
section
/-! The labelled 49-vertex graph from the 3-block construction at parameter 8. -/

namespace CircularIndex.Deleted.Degree35

def rows : Array ℕ := #[
  0xa2b312e1c25281f220d1307ffffffffff036865403d003462ff5f5c191610ffffffffff55ff4c584f52493a464337ffff,
  0x313734222b2e2528161310ffffffffff0c06034643093a680065621f1c19ffffffffff5bff525e55584f404c493dffffff,
  0x3d3a2831342b2e1cff19ffffffffff150f0c4c4909400600036825221fffffffffff61ff58645b5e5546524f4312ffffff,
  0x402e373a313422ff1fffffffffff1b1815524f09460fff0c062b2825ffffffffff67ff5e6a61645b4c585549ffffffffff,
  0x343d40373a28ff25ffffffffff211e1b5855124c18ff150f312e2bffffffffff05026408676a61525e5b4fffffffffffff,
  0x43463d402eff2bffffffffff2724215e5bff521eff1b18373431ffffffffff0e026a11050867586461550bffffffffffff,
  0x4c434634ff31ffffffffff2d2a276461ff5824ff211e3d3a37ffffffffff1714081a0e11055e6a675b02ffffffffffffff,
  0x494c3aff37ffffffffff33302d6a67ff5e2aff272443403dffffffffff1d141120171a0e640805610bffffffffffffffff,
  0x5240ff3dffffffffff3936330805026430ff2d2a494643ffffffffff23ff1a261d20176a110e6714ffffffffffffffffff,
  0x46ff43ffffffffff3f3c39110e026a36ff33304f4c49ffffffffff29ff202c23261d081a17050bffffffffffffffffffff,
  0xff49ffffffffff45423f1a17ff083c02393655524fffffffffff2fff2632292c2311201d0e14ffffffffffffffffffffff,
  0x4fffffffffff4b4845201dff11420b3f3c5b5855ffffffffff35ff2c382f32291a26231702ffffffffffffffffffffffff,
  0xffffffffff514e4b2623ff1a48144542615e5bffffffffff3bff323e35382f202c291d0bffffffffffffffffffffffffff,
  0xffffffff5754512c29ff204e144b48676461ffffffffff41ff38443b3e3526322f2302ffffffffffffffffffffffffffff,
  0xffffff5d5a57322fff265414514e056a67ffffffffff47ff3e4a41443b2c3835290bffffffffffffffffffffffffffffff,
  0xffff63605d3835ff2c5aff57540e0805ffffffffff4dff4450474a41323e3b2f14ffffffffffffffffffffffffffffffff,
  0xff6966633e3bff3260ff5d5a17110effffffffff53ff4a564d5047384441350bffffffffffffffffffffffffffffffffff,
  0x704694441ff38660163601d1a17ffffffffff59ff505c53564d3e4a473bffffffffffffffffffffffffffffffffffffff,
  0xd074a47ff3e040a696623201dffffffffff5fff5662595c5344504d4101ffffffffffffffffffffffffffffffffffffff,
  0x10504d13440d0a0704292623ffffffffff65ff5c685f62594a565347ffffffffffffffffffffffffffffffffffffffffff,
  0x5653134a160a100d2f2c29ffffffffff0300620665685f505c594dffffffffffffffffffffffffffffffffffffffffffff,
  0x59ff501c13191635322fffffffffff0c00680f03066556625f5309ffffffffffffffffffffffffffffffffffffffffffff,
  0xff5622ff1f1c3b3835ffffffffff151206180c0f035c68655900ffffffffffffffffffffffffffffffffffffffffffffff,
  0x5c28ff2522413e3bffffffffff1b120f1e15180c6206035f09ffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2eff2b28474441ffffffffff21ff18241b1e15680f0c6512ffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff312e4d4a47ffffffffff27ff1e2a21241b0618150309ffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x373453504dffffffffff2dff2430272a210f1e1b0c12ffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x3a595653ffffffffff33ff2a362d30271824211500ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x5f5c59ffffffffff39ff303c33362d1e2a271b12ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x625fffffffffff3fff3642393c3324302d2100ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x65ffffffffff45ff3c483f42392a36332709ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffff4bff424e45483f303c392d12ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffff51ff48544b4e4536423f3309ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffff57ff4e5a51544b3c484539ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffff5dff5460575a51424e4b3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff63ff5a665d6057485451450bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x6901600463665d4e5a574bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1660d69046354605d510affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x416070d695a66635701ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1c1016076004695d0affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x191c10660d076313ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x22190416106901ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1f0d1c190713ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x16221f1001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2825190affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2b1f01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x250affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x13ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]

private def inverse_CircularInsertionDegree35 : Array ℕ := #[
  0xffff1effff1dffff18ffff16ffff15ffffff09ffff0cffff07ffff08ffff0affff06ffff04ffff03ffff1cffff1bffff05ffff02ffff19ffff2effff2dffff2fffff2affff2bffff28ffff29ffff2cffff14ffff13ffff26ffff12ffff27ffff30ffff25ffffff1fffff1a,
  0xffff19ffff17ffff16ffffff0affff0dffff08ffff09ffff0bffff07ffff05ffff04ffff1dffff1cffff06ffff03ffff1affff2fffff2effff30ffff2bffff2cffff29ffff2affff2dffff15ffff14ffff13ffff28ffff27ffff26ffffff20ffff1bffff1fffff1effff18,
  0xffff17ffffff0bffff0effff09ffff0affff0cffff08ffff06ffff05ffff1effff1dffff07ffff04ffff1bffff30ffff2fffff00ffff2cffff2dffff2affff2bffff2effff16ffff15ffff14ffff29ffff27ffffff21ffff03ffff20ffff1fffff1cffff1affff18ffff19,
  0xcffff0fffff0affff0bffff0dffff09ffff07ffff06ffff1fffff1effff08ffff05ffff1cffff00ffff30ffff01ffff2dffff2effff2bffff2cffff2fffff17ffff16ffff15ffff2affff28ffffff22ffff21ffff20ffff02ffff1bffff19ffff1dffff18ffffffffffff,
  0xbffff0cffff0effff0affff08ffff07ffff20ffff1fffff09ffff06ffff1dffff01ffff00ffff02ffff2effff2fffff2cffff2dffff30ffff18ffff17ffff16ffff2bffff29ffffff23ffff22ffff21ffff1cffff1affff1effff19ffffffffffff0dffff10ffff0fffff,
  0xfffff0bffff09ffff08ffff21ffff20ffff0affff07ffff1effff02ffff01ffff03ffff2fffff30ffff2dffff2effff00ffff19ffff18ffff17ffff2cffff2affffff24ffff23ffff22ffff1dffff1bffff1affffffffffff0effff11ffff06ffff0cffff0dffff10ffff,
  0xaffff09ffff22ffff21ffff0bffff08ffff1fffff03ffff02ffff04ffff30ffff00ffff2effff2fffff01ffff1affff19ffff18ffff2dffff2bffffff25ffff24ffff23ffff1effff1cffff1bffffff0fffff12ffff11ffff0dffff0effff05ffff10ffff0cffff07ffff,
  0x23ffff22ffff0cffff09ffff20ffff04ffff03ffff05ffff00ffff01ffff2fffff30ffff02ffff1bffff1affff19ffff2effff2cffffff26ffff25ffff24ffff1fffff1dffff1cffffff10ffff13ffff0effff0fffff12ffff11ffff0dffff08ffff0bffff0affff06ffff,
  0xdffff0affff21ffff05ffff04ffff06ffff01ffff02ffff30ffff00ffff03ffff1cffff1bffff1affff2fffff2dffffff27ffff26ffff25ffff20ffff1effff1dffffff11ffff14ffff0fffff10ffff12ffff0effff09ffff0cffff0bffff07ffff24ffff23ffff22ffff,
  0x22ffff06ffff05ffff07ffff02ffff03ffff00ffff01ffff04ffff1dffff1cffff1bffff30ffff2effffff28ffff27ffff26ffff21ffff1fffff1effffff12ffff15ffff10ffff11ffff13ffff0fffff0dffff0cffff08ffff25ffff24ffff0affff0effff0bffff23ffff,
  0x6ffff08ffff03ffff04ffff01ffff02ffff05ffff1effff1dffff1cffff00ffff2fffffff29ffff28ffff27ffff22ffff20ffff1fffffff13ffff16ffff11ffff12ffff14ffff10ffff0effff0dffff26ffff25ffff0bffff0fffff0cffff09ffff23ffff07ffff21ffff,
  0x4ffff05ffff02ffff03ffff06ffff1fffff1effff1dffff01ffff30ffffff2affff29ffff28ffff23ffff21ffff20ffffff14ffff17ffff12ffff13ffff15ffff11ffff0fffff0effff27ffff26ffff10ffff0dffff0affff24ffff08ffff22ffff07ffff09ffff0cffff,
  0x3ffff04ffff07ffff20ffff1fffff1effff02ffff00ffffff2bffff2affff29ffff24ffff22ffff21ffffff15ffff18ffff13ffff14ffff16ffff12ffff10ffff0fffff28ffff27ffff11ffff0effff25ffff09ffff23ffff08ffff0affff0dffff05ffff06ffff0bffff,
  0x8ffff21ffff20ffff1fffff03ffff01ffffff2cffff2bffff2affff25ffff23ffff22ffffff16ffff19ffff14ffff15ffff17ffff13ffff11ffff10ffff29ffff28ffff12ffff0fffff26ffff0affff09ffff0bffff24ffff06ffff07ffff0cffff04ffff05ffff0effff,
  0x21ffff20ffff04ffff02ffffff2dffff2cffff2bffff26ffff24ffff23ffffff17ffff1affff15ffff16ffff18ffff14ffff12ffff11ffff2affff29ffff13ffff10ffff27ffff0bffff0affff0cffff07ffff08ffff25ffff05ffff06ffff0fffff09ffff22ffff0dffff,
  0x5ffff03ffffff2effff2dffff2cffff27ffff25ffff24ffffff18ffff1bffff16ffff17ffff19ffff15ffff13ffff12ffff2bffff2affff14ffff11ffff28ffff0cffff0bffff0dffff08ffff09ffff06ffff07ffff10ffff0affff23ffff0effff22ffff21ffff04ffff,
  0xff2fffff2effff2dffff28ffff26ffff25ffffff19ffff1cffff17ffff18ffff1affff16ffff14ffff13ffff2cffff2bffff15ffff12ffff29ffff0dffff0cffff0effff09ffff0affff07ffff08ffff0bffff24ffff0fffff23ffff22ffff11ffff06ffff04ffff05ffff,
  0xff2effff29ffff27ffff26ffffff1affff1dffff18ffff19ffff1bffff17ffff15ffff14ffff2dffff2cffff16ffff13ffff2affff0effff0dffff0fffff0affff0bffff08ffff09ffff0cffff25ffff24ffff23ffff06ffff07ffff05ffff10ffffff30ffff2fffff28ff,
  0xff28ffff27ffffff1bffff1effff19ffff1affff1cffff18ffff16ffff15ffff2effff2dffff17ffff14ffff2bffff0fffff0effff10ffff0bffff0cffff09ffff0affff0dffff26ffff25ffff24ffff08ffff06ffff07ffffff00ffff30ffff29ffff2fffff2affff13ff,
  0xffff1cffff1fffff1affff1bffff1dffff19ffff17ffff16ffff2fffff2effff18ffff15ffff2cffff10ffff0fffff11ffff0cffff0dffff0affff0bffff0effff27ffff26ffff25ffff09ffff07ffffff01ffff00ffff2dffff30ffff2bffff2affff29ffff28ffff12ff,
  0xffff1bffff1cffff1effff1affff18ffff17ffff30ffff2fffff19ffff16ffff2dffff11ffff10ffff12ffff0dffff0effff0bffff0cffff0fffff28ffff27ffff26ffff0affff08ffffff02ffff01ffff00ffff2cffff2effff2affff29ffff2bffffff1dffff20ffff1f,
  0xffff1fffff1bffff19ffff18ffff00ffff30ffff1affff17ffff2effff12ffff11ffff13ffff0effff0fffff0cffff0dffff10ffff29ffff28ffff27ffff0bffff09ffffff03ffff02ffff01ffff2dffff2bffff2affff2cffffff1effff21ffff16ffff1cffff1dffff20,
  0xffff1affff19ffff01ffff00ffff1bffff18ffff2fffff13ffff12ffff14ffff0fffff10ffff0dffff0effff11ffff2affff29ffff28ffff0cffff0affffff04ffff03ffff02ffff2effff2cffff2bffffff1fffff22ffff21ffff1dffff1effff15ffff20ffff1cffff17,
  0xffff02ffff01ffff1cffff19ffff30ffff14ffff13ffff15ffff10ffff11ffff0effff0fffff12ffff2bffff2affff29ffff0dffff0bffffff05ffff04ffff03ffff2fffff2dffff2cffffff20ffff23ffff1effff1fffff22ffff21ffff1dffff18ffff1bffff1affff16,
  0xffff1dffff1affff00ffff15ffff14ffff16ffff11ffff12ffff0fffff10ffff13ffff2cffff2bffff2affff0effff0cffffff06ffff05ffff04ffff30ffff2effff2dffffff21ffff24ffff1fffff20ffff22ffff1effff19ffff1cffff1bffff17ffff03ffff02ffff01,
  0xffff01ffff16ffff15ffff17ffff12ffff13ffff10ffff11ffff14ffff2dffff2cffff2bffff0fffff0dffffff07ffff06ffff05ffff00ffff2fffff2effffff22ffff25ffff20ffff21ffff23ffff1fffff1dffff1cffff18ffff04ffff03ffff1affff1effff1bffff02,
  0xffff16ffff18ffff13ffff14ffff11ffff12ffff15ffff2effff2dffff2cffff10ffff0effffff08ffff07ffff06ffff01ffff30ffff2fffffff23ffff26ffff21ffff22ffff24ffff20ffff1effff1dffff05ffff04ffff1bffff1fffff1cffff19ffff02ffff17ffff00,
  0xffff14ffff15ffff12ffff13ffff16ffff2fffff2effff2dffff11ffff0fffffff09ffff08ffff07ffff02ffff00ffff30ffffff24ffff27ffff22ffff23ffff25ffff21ffff1fffff1effff06ffff05ffff20ffff1dffff1affff03ffff18ffff01ffff17ffff19ffff1c,
  0xffff13ffff14ffff17ffff30ffff2fffff2effff12ffff10ffffff0affff09ffff08ffff03ffff01ffff00ffffff25ffff28ffff23ffff24ffff26ffff22ffff20ffff1fffff07ffff06ffff21ffff1effff04ffff19ffff1dffff18ffff1affff02ffff15ffff16ffff1b,
  0xffff18ffff00ffff30ffff2fffff13ffff11ffffff0bffff0affff09ffff04ffff02ffff01ffffff26ffff29ffff24ffff25ffff27ffff23ffff21ffff20ffff08ffff07ffff22ffff1fffff05ffff1affff19ffff1bffff1cffff16ffff17ffff03ffff14ffff15ffff1e,
  0xffff00ffff30ffff14ffff12ffffff0cffff0bffff0affff05ffff03ffff02ffffff27ffff2affff25ffff26ffff28ffff24ffff22ffff21ffff09ffff08ffff23ffff20ffff06ffff1bffff1affff1cffff17ffff18ffff04ffff15ffff16ffff1fffff19ffff01ffff1d,
  0xffff15ffff13ffffff0dffff0cffff0bffff06ffff04ffff03ffffff28ffff2bffff26ffff27ffff29ffff25ffff23ffff22ffff0affff09ffff24ffff21ffff07ffff1cffff1bffff1dffff18ffff19ffff16ffff17ffff20ffff1affff02ffff1effff01ffff00ffff14,
  0xffffff0effff0dffff0cffff07ffff05ffff04ffffff29ffff2cffff27ffff28ffff2affff26ffff24ffff23ffff0bffff0affff25ffff22ffff08ffff1dffff1cffff1effff19ffff1affff17ffff18ffff1bffff03ffff1fffff02ffff01ffff21ffff16ffff14ffff15,
  0xeffff0dffff08ffff06ffff05ffffff2affff2dffff28ffff29ffff2bffff27ffff25ffff24ffff0cffff0bffff26ffff23ffff09ffff1effff1dffff1fffff1affff1bffff18ffff19ffff1cffff04ffff03ffff02ffff16ffff17ffff15ffff20ffffff0fffff0affff,
  0x9ffff07ffff06ffffff2bffff2effff29ffff2affff2cffff28ffff26ffff25ffff0dffff0cffff27ffff24ffff0affff1fffff1effff20ffff1bffff1cffff19ffff1affff1dffff05ffff04ffff03ffff18ffff16ffff17ffffff10ffff0bffff0fffff0effff08ffff,
  0x7ffffff2cffff2fffff2affff2bffff2dffff29ffff27ffff26ffff0effff0dffff28ffff25ffff0bffff20ffff1fffff21ffff1cffff1dffff1affff1bffff1effff06ffff05ffff04ffff19ffff17ffffff11ffff0cffff10ffff0fffff24ffff0affff08ffff09ffff,
  0xff30ffff2bffff2cffff2effff2affff28ffff27ffff0fffff0effff29ffff26ffff0cffff21ffff20ffff22ffff1dffff1effff1bffff1cffff1fffff07ffff06ffff05ffff1affff18ffffff12ffff11ffff10ffff0dffff0bffff09ffff23ffff08ffffff2dffff2fff,
  0xff2dffff2fffff2bffff29ffff28ffff10ffff0fffff2affff27ffff0dffff22ffff21ffff23ffff1effff1fffff1cffff1dffff20ffff08ffff07ffff06ffff1bffff19ffffff13ffff12ffff11ffff0cffff0affff0effff09ffffff2effff26ffff00ffff2cffff30ff,
  0xff2cffff2affff29ffff11ffff10ffff2bffff28ffff0effff23ffff22ffff24ffff1fffff20ffff1dffff1effff21ffff09ffff08ffff07ffff1cffff1affffff14ffff13ffff12ffff0dffff0bffff0affffff2fffff00ffff01ffff2dffff25ffff2effff30ffff27ff,
  0xff2affff12ffff11ffff2cffff29ffff0fffff24ffff23ffff25ffff20ffff21ffff1effff1fffff22ffff0affff09ffff08ffff1dffff1bffffff15ffff14ffff13ffff0effff0cffff0bffffff30ffff02ffff2effff01ffff2fffff00ffff28ffff2dffff2bffff26ff,
  0xff12ffff2dffff2affff10ffff25ffff24ffff26ffff21ffff22ffff1fffff20ffff23ffff0bffff0affff09ffff1effff1cffffff16ffff15ffff14ffff0fffff0dffff0cffffff00ffff03ffff2fffff30ffff01ffff29ffff2effff2cffff27ffff2bffff13ffff11ff,
  0xff2bffff11ffff26ffff25ffff27ffff22ffff23ffff20ffff21ffff24ffff0cffff0bffff0affff1fffff1dffffff17ffff16ffff15ffff10ffff0effff0dffffff01ffff04ffff30ffff00ffff02ffff2fffff2dffff28ffff2cffff14ffff12ffff13ffff2effff2aff,
  0xff27ffff26ffff28ffff23ffff24ffff21ffff22ffff25ffff0dffff0cffff0bffff20ffff1effffff18ffff17ffff16ffff11ffff0fffff0effffff02ffff05ffff00ffff01ffff03ffff30ffff2effff2dffff15ffff2bffff14ffff2fffff13ffff2cffff12ffff29ff,
  0xff29ffff24ffff25ffff22ffff23ffff26ffff0effff0dffff0cffff21ffff1fffffff19ffff18ffff17ffff12ffff10ffff0fffffff03ffff06ffff01ffff02ffff04ffff00ffff2fffff2effff16ffff15ffff30ffff2affff2dffff13ffff14ffff28ffff27ffff2cff,
  0xff26ffff23ffff24ffff27ffff0fffff0effff0dffff22ffff20ffffff1affff19ffff18ffff13ffff11ffff10ffffff04ffff07ffff02ffff03ffff05ffff01ffff30ffff2fffff17ffff16ffff00ffff2effff14ffff15ffff29ffff28ffff2dffff2affff25ffff2bff,
  0xff25ffff28ffff10ffff0fffff0effff23ffff21ffffff1bffff1affff19ffff14ffff12ffff11ffffff05ffff08ffff03ffff04ffff06ffff02ffff00ffff30ffff18ffff17ffff01ffff2fffff15ffff2affff29ffff13ffff2bffff26ffff2cffff27ffff24ffff2eff,
  0xff11ffff10ffff0fffff24ffff22ffffff1cffff1bffff1affff15ffff13ffff12ffffff06ffff09ffff04ffff05ffff07ffff03ffff01ffff00ffff19ffff18ffff02ffff30ffff16ffff2bffff2affff2cffff27ffff14ffff28ffff25ffff2fffff26ffff29ffff2dff,
  0xff10ffff25ffff23ffffff1dffff1cffff1bffff16ffff14ffff13ffffff07ffff0affff05ffff06ffff08ffff04ffff02ffff01ffff1affff19ffff03ffff00ffff17ffff2cffff2bffff2dffff28ffff29ffff26ffff30ffff27ffff2affff2effff12ffff11ffff24ff,
  0xff24ffffff1effff1dffff1cffff17ffff15ffff14ffffff08ffff0bffff06ffff07ffff09ffff05ffff03ffff02ffff1bffff1affff04ffff01ffff18ffff2dffff2cffff2effff29ffff2affff27ffff28ffff2bffff2fffff13ffff12ffff00ffff11ffff26ffff25ff]

private def degrees_CircularInsertionDegree35 : Array ℕ := #[35, 35, 35, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]

abbrev G := tableGraph 49 107 rows

private theorem table_checked : tableOK 49 107 3 35 856 rows inverse_CircularInsertionDegree35 degrees_CircularInsertionDegree35 = true := by
  decide +kernel

theorem exact_index_and_degree :
    (∀ v, G.degree v ≤ 35) ∧ G.degree 0 = 35 ∧
    circularChromaticIndex G = (107 : ℝ)/3 := by
  have h := table_exact_of_ok table_checked 0 rfl
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2]
  norm_num

end CircularIndex.Deleted.Degree35
end

-- ===== from sc/lean/Conjectures/CircularInsertionDegree39.lean =====
section
/-! The labelled 55-vertex graph from the 3-block construction at parameter 9. -/

namespace CircularIndex.Deleted.Degree39

def rows : Array ℕ := #[
  0xa31ff1f2e222b0d101c0716ffffffffffffff5b52710374433a6e34686b2825196265ffffffffffffff5e4f58494055464c37003d13ff,
  0x37ff25342831161922101cffffffffffffff6158030c064940743a6e712e2b1f686bffffffffffffff64555e4f465b4c523d094300ffff,
  0xff2b3a2e371c1f281922ffffffffffffff675e0c150f4f46064074033431256e71ffffffffffffff6a5b64554c61525843124909ffffff,
  0x3140343d22252e1f28ffffffffffffff6d64151b18554c0f46060c3a372b7403ffffffffffffff70616a5b5267585e49ff4f12ffffffff,
  0x463a43282b34252effffffffffffff736a1b211e5b52184c0f15403d31060cffffffffffffff76677061586d5e644fff55ffffffffffff,
  0x40492e313a2b34ffffffffffffff057021272461581e52181b4643370f15ffffffffffffff086d76675e73646a55ff5b02ffffffffffff,
  0x4f343740313affffffffffffff0e76272d2a675e24581e214c493d181bffffffffffff0b1173086d64056a705bff61ffffffffffffffff,
  0x3a3d463740ffffffffffffff17082d33306d642a5e2427524f431e21ffffffffffff141a0511736a0e70766102670bffffffffffffffff,
  0x434c3d46ffffffffffffff1d11333936736a30642a2d5855492427ffffffffffffff200e1a057017760867146d02ffffffffffffffffff,
  0x52434cffffffffffffff231a393f3c0570366a30335e5b4f2a2dffffffffffffff2617200e761d08116d0b7314ffffffffffffffffffff,
  0x4952ffffffffffffff29203f45420e763c7036396461553033ffffffffffffff2c1d26170823111a73ff050bffffffffffffffffffffff,
  0x58ffffffffffffff2f26454b48170842763c3f6a675b3639ffffffffffffff32232c1d11291a2005020effffffffffffffffffffffffff,
  0xffffffffffffff352c4b514e1d1148084245706d613c3fffffffffffffff382932231a2f20260e021714ffffffffffffffffffffffffff,
  0xffffffffffff3b32515754231a4e11484b7673674245ffffffffffffff3e2f38292035262c17021d0bffffffffffffffffffffffffffff,
  0xffffffffff4138575d5a2920541a4e5108056d484bffffffffffffff44353e2f263b2c321d1423ffffffffffffffffffffffffffffffff,
  0xffffffff473e5d63602f265a205457110e734e51ffffffffffffff4a3b44352c413238230b2914ffffffffffffffffffffffffffffffff,
  0xffffff4d44636966352c60265a5d1a17055457ffffffffffffff50414a3b3247383e29ff2f0bffffffffffffffffffffffffffffffffff,
  0xffff534a696f6c3b32662c6063201d0e5a5dffffffffffffff56475041384d3e442fff3502ffffffffffffffffffffffffffffffffffff,
  0xff59506f757241386c3266692623176063ffffffffffffff5c4d56473e53444a35ff3b14ffffffffffffffffffffffffffffffffffffff,
  0x5f56750704473e72386c6f2c291d6669ffffffffffffff62535c4d44594a503b0141ffffffffffffffffffffffffffffffffffffffffff,
  0x5c07100d4d44043e7275322f236c6fffffffffffffff685962534a5f5056410a4701ffffffffffffffffffffffffffffffffffffffffff,
  0x101916534a0d4404073835297275ffffffffffffff6e5f68595065565c47134d0affffffffffffffffffffffffffffffffffffffffffff,
  0x1f1c5950164a0d103e3b2f0407ffffffffffffff74656e5f566b5c624dff5313ffffffffffffffffffffffffffffffffffffffffffffff,
  0x225f561c5016194441350d10ffffffffffff00066b74655c71626853ff59ffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x655c22561c1f4a473b1619ffffffffffffff0f71066b6203686e59095f00ffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x62285c2225504d411c1fffffffffffffff18030f71680c6e745f096512ffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2e62282b5653472225ffffffffffffff1e0c18036e15740665096b00ffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x682e315c594d282bffffffffffffff24151e0c741b060f6bff7112ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x3437625f532e31ffffffffffffff2a1b241506210f1871ff0300ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x3d6865593437ffffffffffffff30212a1b0f27181e03ff0c12ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x6e6b5f3a3dffffffffffffff36273021182d1e240c001509ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x71654043ffffffffffffff3c2d36271e33242a15001b12ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x6b4649ffffffffffffff42333c2d24392a301b002109ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x4c4fffffffffffffff483942332a3f3036211227ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x55ffffffffffffff4e3f48393045363c27122d09ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffff54454e3f364b3c422d1233ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffff5a4b54453c51424833ff3909ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffff60515a4b4257484e39023fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffff66576051485d4e543f0b4502ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffff6c5d66574e63545a45144b0bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffff72636c5d54695a604bff5114ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff046972635a6f6066510157ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xd6f04696075666c570a5d01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x750d6f66076c725d0a6313ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x16756c107204630a69ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x77219040d69016f13ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x41f0d166fff7501ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x25161c75ff0713ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1c2207ff100affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2810011913ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x190a1f01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x13250affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2b13ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]

private def inverse_CircularInsertionDegree39 : Array ℕ := #[
  0xffff1fffff21ffff1cffff19ffff1affff14ffff15ffffff0cffff23ffff0affff07ffff22ffff0bffff05ffff09ffff06ffff1effff08ffff02ffff1dffff04ffff1bffff35ffff32ffff30ffff18ffff17ffff31ffff33ffff2dffff16ffff2bffff01ffff2effff2fffff36ffff2cffffff20ffff03,
  0xffff1dffff1affff1bffff15ffff16ffffff0dffff24ffff0bffff08ffff23ffff0cffff06ffff0affff07ffff1fffff09ffff03ffff1effff05ffff1cffff36ffff33ffff31ffff19ffff18ffff32ffff34ffff2effff17ffff2cffff2fffff30ffff00ffff2dffffff21ffff04ffff20ffff22ffff02,
  0xffff1cffff16ffff17ffffff0effff25ffff0cffff09ffff24ffff0dffff07ffff0bffff08ffff20ffff0affff04ffff1fffff06ffff1dffff00ffff34ffff32ffff1affff19ffff33ffff35ffff2fffff18ffff2dffff30ffff31ffff2effffff22ffff05ffff21ffff23ffff03ffff1effff1bffff01,
  0xffff18ffffff0fffff26ffff0dffff0affff25ffff0effff08ffff0cffff09ffff21ffff0bffff05ffff20ffff07ffff1effff01ffff35ffff33ffff1bffff1affff34ffff36ffff30ffff19ffff2effff31ffff32ffff2fffffff23ffff22ffff24ffff04ffff1fffff1cffff02ffff1dffff17ffff00,
  0x10ffff27ffff0effff0bffff26ffff0fffff09ffff0dffff0affff22ffff0cffff06ffff21ffff08ffff1fffff02ffff36ffff34ffff1cffff1bffff35ffff00ffff31ffff1affff2fffff32ffff33ffff30ffffff24ffff23ffff25ffff20ffff1dffff03ffff1effff18ffff01ffff19ffffffffffff,
  0xfffff0cffff27ffff10ffff0affff0effff0bffff23ffff0dffff07ffff22ffff09ffff20ffff03ffff00ffff35ffff1dffff1cffff36ffff01ffff32ffff1bffff30ffff33ffff34ffff31ffffff25ffff24ffff26ffff21ffff1effff1fffff19ffff02ffff1affffffffffff11ffff28ffff06ffff,
  0x28ffff11ffff0bffff0fffff0cffff24ffff0effff08ffff23ffff0affff21ffff04ffff01ffff36ffff1effff1dffff00ffff02ffff33ffff1cffff31ffff34ffff35ffff32ffffff26ffff25ffff27ffff22ffff1fffff20ffff1affff1bffffffffffff12ffff29ffff13ffff10ffff0dffff05ffff,
  0xcffff10ffff0dffff25ffff0fffff09ffff24ffff0bffff22ffff05ffff02ffff00ffff1fffff1effff01ffff03ffff34ffff1dffff32ffff35ffff36ffff33ffffff27ffff26ffff28ffff23ffff20ffff21ffff1bffff1cffffff13ffff2affff14ffff11ffff0effff08ffff29ffff12ffff0affff,
  0xeffff26ffff10ffff0affff25ffff0cffff23ffff06ffff03ffff01ffff20ffff1fffff02ffff04ffff35ffff1effff33ffff36ffff00ffff34ffffff28ffff27ffff29ffff24ffff21ffff22ffff1cffff1dffffff14ffff2bffff12ffff0fffff0bffff2affff13ffff07ffff0dffff11ffff09ffff,
  0x11ffff0bffff26ffff0dffff24ffff07ffff04ffff02ffff21ffff20ffff03ffff05ffff36ffff1fffff34ffff00ffff01ffff35ffffff29ffff28ffff2affff25ffff22ffff23ffff1dffff1effffff15ffff2cffff13ffff10ffff2bffff14ffff0affff0effff12ffff0cffff0fffff27ffff08ffff,
  0x27ffff0effff25ffff08ffff05ffff03ffff22ffff21ffff04ffff06ffff00ffff20ffff35ffff01ffff02ffff36ffffff2affff29ffff2bffff26ffff23ffff24ffff1effff1fffffff16ffff2dffff14ffff11ffff2cffff15ffff0fffff13ffff09ffff10ffff28ffff0bffff12ffff0cffff07ffff,
  0x26ffff09ffff06ffff04ffff23ffff22ffff05ffff07ffff01ffff21ffff36ffff02ffff03ffff00ffffff2bffff2affff2cffff27ffff24ffff25ffff1fffff20ffffff17ffff2effff15ffff12ffff2dffff16ffff10ffff14ffff11ffff29ffff08ffff13ffff0dffff0affff28ffff0fffff0effff,
  0x7ffff05ffff24ffff23ffff06ffff08ffff02ffff22ffff00ffff03ffff04ffff01ffffff2cffff2bffff2dffff28ffff25ffff26ffff20ffff21ffffff18ffff2fffff16ffff13ffff2effff17ffff11ffff15ffff12ffff2affff14ffff0effff0dffff29ffff10ffff09ffff27ffff0affff0fffff,
  0x25ffff24ffff07ffff09ffff03ffff23ffff01ffff04ffff05ffff02ffffff2dffff2cffff2effff29ffff26ffff27ffff21ffff22ffffff19ffff30ffff17ffff14ffff2fffff18ffff12ffff16ffff13ffff2bffff15ffff0fffff2affff11ffff0cffff28ffff0bffff0effff08ffff06ffff10ffff,
  0x8ffff0affff04ffff24ffff02ffff05ffff06ffff03ffffff2effff2dffff2fffff2affff27ffff28ffff22ffff23ffffff1affff31ffff18ffff15ffff30ffff19ffff13ffff17ffff14ffff2cffff16ffff10ffff2bffff12ffff29ffff0cffff11ffff09ffff07ffff0dffff26ffff25ffff0bffff,
  0x5ffff25ffff03ffff06ffff07ffff04ffffff2fffff2effff30ffff2bffff28ffff29ffff23ffff24ffffff1bffff32ffff19ffff16ffff31ffff1affff14ffff18ffff15ffff2dffff17ffff11ffff2cffff13ffff2affff0dffff0affff08ffff10ffff27ffff26ffff12ffff09ffff0bffff0cffff,
  0x4ffff07ffff08ffff05ffffff30ffff2fffff31ffff2cffff29ffff2affff24ffff25ffffff1cffff33ffff1affff17ffff32ffff1bffff15ffff19ffff16ffff2effff18ffff12ffff2dffff14ffff2bffff0effff0bffff09ffff28ffff27ffff0fffff0affff0cffff11ffff06ffff26ffff0dffff,
  0x9ffff06ffffff31ffff30ffff32ffff2dffff2affff2bffff25ffff26ffffff1dffff34ffff1bffff18ffff33ffff1cffff16ffff1affff17ffff2fffff19ffff13ffff2effff15ffff2cffff0fffff0cffff0affff29ffff28ffff0bffff0dffff0effff07ffff27ffff10ffff05ffff08ffff12ffff,
  0xff32ffff31ffff33ffff2effff2bffff2cffff26ffff27ffffff1effff35ffff1cffff19ffff34ffff1dffff17ffff1bffff18ffff30ffff1affff14ffff2fffff16ffff2dffff10ffff0dffff0bffff2affff29ffff0cffff0effff08ffff28ffff13ffff06ffff09ffff0fffff0affff07ffff11ffff,
  0xff34ffff2fffff2cffff2dffff27ffff28ffffff1fffff36ffff1dffff1affff35ffff1effff18ffff1cffff19ffff31ffff1bffff15ffff30ffff17ffff2effff11ffff0effff0cffff2bffff2affff0dffff0fffff09ffff29ffff07ffff0affff12ffff0bffff08ffff06ffffff33ffff32ffff16ff,
  0xff2dffff2effff28ffff29ffffff20ffff00ffff1effff1bffff36ffff1fffff19ffff1dffff1affff32ffff1cffff16ffff31ffff18ffff2fffff12ffff0fffff0dffff2cffff2bffff0effff10ffff0affff2affff08ffff0bffff0cffff09ffff07ffffff34ffff33ffff17ffff35ffff30ffff15ff,
  0xff29ffff2affffff21ffff01ffff1fffff1cffff00ffff20ffff1affff1effff1bffff33ffff1dffff17ffff32ffff19ffff30ffff13ffff10ffff0effff2dffff2cffff0fffff11ffff0bffff2bffff09ffff0cffff0dffff0affffff35ffff34ffff18ffff36ffff31ffff16ffff2effff2fffff14ff,
  0xffff22ffff02ffff20ffff1dffff01ffff21ffff1bffff1fffff1cffff34ffff1effff18ffff33ffff1affff31ffff14ffff11ffff0fffff2effff2dffff10ffff12ffff0cffff2cffff0affff0dffff0effff0bffffff36ffff35ffff00ffff32ffff17ffff2fffff30ffff15ffff2affff2bffff13ff,
  0xffff21ffff1effff02ffff22ffff1cffff20ffff1dffff35ffff1fffff19ffff34ffff1bffff32ffff15ffff12ffff10ffff2fffff2effff11ffff13ffff0dffff2dffff0bffff0effff0fffff0cffffff00ffff36ffff01ffff33ffff30ffff31ffff16ffff2bffff2cffff14ffffff23ffff03ffff24,
  0xffff03ffff23ffff1dffff21ffff1effff36ffff20ffff1affff35ffff1cffff33ffff16ffff13ffff11ffff30ffff2fffff12ffff14ffff0effff2effff0cffff0fffff10ffff0dffffff01ffff00ffff02ffff34ffff31ffff32ffff2cffff2dffff15ffffff24ffff04ffff1bffff22ffff1fffff19,
  0xffff1effff22ffff1fffff00ffff21ffff1bffff36ffff1dffff34ffff17ffff14ffff12ffff31ffff30ffff13ffff15ffff0fffff2fffff0dffff10ffff11ffff0effffff02ffff01ffff03ffff35ffff32ffff33ffff2dffff2effffff25ffff05ffff1affff23ffff20ffff1cffff04ffff24ffff18,
  0xffff20ffff01ffff22ffff1cffff00ffff1effff35ffff18ffff15ffff13ffff32ffff31ffff14ffff16ffff10ffff30ffff0effff11ffff12ffff0fffffff03ffff02ffff04ffff36ffff33ffff34ffff2effff2fffffff26ffff06ffff24ffff21ffff19ffff05ffff25ffff1dffff1fffff23ffff1b,
  0xffff23ffff1dffff01ffff1fffff36ffff19ffff16ffff14ffff33ffff32ffff15ffff17ffff11ffff31ffff0fffff12ffff13ffff10ffffff04ffff03ffff05ffff00ffff34ffff35ffff2fffff30ffffff27ffff07ffff25ffff22ffff06ffff26ffff1cffff20ffff24ffff18ffff21ffff02ffff1a,
  0xffff02ffff20ffff00ffff1affff17ffff15ffff34ffff33ffff16ffff18ffff12ffff32ffff10ffff13ffff14ffff11ffffff05ffff04ffff06ffff01ffff35ffff36ffff30ffff31ffffff28ffff08ffff26ffff23ffff07ffff27ffff21ffff25ffff1bffff22ffff03ffff19ffff24ffff1effff1d,
  0xffff01ffff1bffff18ffff16ffff35ffff34ffff17ffff19ffff13ffff33ffff11ffff14ffff15ffff12ffffff06ffff05ffff07ffff02ffff36ffff00ffff31ffff32ffffff29ffff09ffff27ffff24ffff08ffff28ffff22ffff26ffff23ffff04ffff1effff25ffff1fffff1affff03ffff21ffff1c,
  0xffff19ffff17ffff36ffff35ffff18ffff1affff14ffff34ffff12ffff15ffff16ffff13ffffff07ffff06ffff08ffff03ffff00ffff01ffff32ffff33ffffff2affff0affff28ffff25ffff09ffff29ffff23ffff27ffff24ffff05ffff26ffff20ffff1dffff04ffff22ffff1fffff02ffff1cffff21,
  0xffff00ffff36ffff19ffff1bffff15ffff35ffff13ffff16ffff17ffff14ffffff08ffff07ffff09ffff04ffff01ffff02ffff33ffff34ffffff2bffff0bffff29ffff26ffff0affff2affff24ffff28ffff25ffff06ffff27ffff21ffff05ffff23ffff20ffff03ffff1dffff1effff1affff18ffff22,
  0xffff1affff1cffff16ffff36ffff14ffff17ffff18ffff15ffffff09ffff08ffff0affff05ffff02ffff03ffff34ffff35ffffff2cffff0cffff2affff27ffff0bffff2bffff25ffff29ffff26ffff07ffff28ffff22ffff06ffff24ffff04ffff1effff1fffff1bffff19ffff21ffff01ffff00ffff23,
  0xffff17ffff00ffff15ffff18ffff19ffff16ffffff0affff09ffff0bffff06ffff03ffff04ffff35ffff36ffffff2dffff0dffff2bffff28ffff0cffff2cffff26ffff2affff27ffff08ffff29ffff23ffff07ffff25ffff05ffff1fffff1cffff1affff24ffff02ffff01ffff20ffff1bffff1dffff1e,
  0xffff16ffff19ffff1affff17ffffff0bffff0affff0cffff07ffff04ffff05ffff36ffff00ffffff2effff0effff2cffff29ffff0dffff2dffff27ffff2bffff28ffff09ffff2affff24ffff08ffff26ffff06ffff20ffff1dffff1bffff03ffff02ffff25ffff1cffff1effff23ffff18ffff01ffff1f,
  0xffff1bffff18ffffff0cffff0bffff0dffff08ffff05ffff06ffff00ffff01ffffff2fffff0fffff2dffff2affff0effff2effff28ffff2cffff29ffff0affff2bffff25ffff09ffff27ffff07ffff21ffff1effff1cffff04ffff03ffff1dffff1fffff26ffff19ffff02ffff22ffff17ffff1affff20,
  0xffffff0dffff0cffff0effff09ffff06ffff07ffff01ffff02ffffff30ffff10ffff2effff2bffff0fffff2fffff29ffff2dffff2affff0bffff2cffff26ffff0affff28ffff08ffff22ffff1fffff1dffff05ffff04ffff1effff20ffff1affff03ffff21ffff18ffff1bffff25ffff1cffff19ffff17,
  0xdffff0fffff0affff07ffff08ffff02ffff03ffffff31ffff11ffff2fffff2cffff10ffff30ffff2affff2effff2bffff0cffff2dffff27ffff0bffff29ffff09ffff23ffff20ffff1effff06ffff05ffff1fffff21ffff1bffff04ffff19ffff1cffff22ffff1dffff1affff24ffffff0effff28ffff,
  0xbffff08ffff09ffff03ffff04ffffff32ffff12ffff30ffff2dffff11ffff31ffff2bffff2fffff2cffff0dffff2effff28ffff0cffff2affff0affff24ffff21ffff1fffff07ffff06ffff20ffff22ffff1cffff05ffff1affff1dffff1effff1bffff23ffffff0fffff29ffff0effff10ffff27ffff,
  0xaffff04ffff05ffffff33ffff13ffff31ffff2effff12ffff32ffff2cffff30ffff2dffff0effff2fffff29ffff0dffff2bffff0bffff25ffff22ffff20ffff08ffff07ffff21ffff23ffff1dffff06ffff1bffff1effff1fffff1cffffff10ffff2affff0fffff11ffff28ffff0cffff09ffff26ffff,
  0x6ffffff34ffff14ffff32ffff2fffff13ffff33ffff2dffff31ffff2effff0fffff30ffff2affff0effff2cffff0cffff26ffff23ffff21ffff09ffff08ffff22ffff24ffff1effff07ffff1cffff1fffff20ffff1dffffff11ffff10ffff12ffff29ffff0dffff0affff27ffff0bffff05ffff25ffff,
  0xff15ffff33ffff30ffff14ffff34ffff2effff32ffff2fffff10ffff31ffff2bffff0fffff2dffff0dffff27ffff24ffff22ffff0affff09ffff23ffff25ffff1fffff08ffff1dffff20ffff21ffff1effffff12ffff11ffff13ffff0effff0bffff28ffff0cffff06ffff26ffff07ffffff35ffff2cff,
  0xff31ffff15ffff35ffff2fffff33ffff30ffff11ffff32ffff2cffff10ffff2effff0effff28ffff25ffff23ffff0bffff0affff24ffff26ffff20ffff09ffff1effff21ffff22ffff1fffffff13ffff12ffff14ffff0fffff0cffff0dffff07ffff27ffff08ffffff36ffff2dffff16ffff34ffff2bff,
  0xff36ffff30ffff34ffff31ffff12ffff33ffff2dffff11ffff2fffff0fffff29ffff26ffff24ffff0cffff0bffff25ffff27ffff21ffff0affff1fffff22ffff23ffff20ffffff14ffff13ffff15ffff10ffff0dffff0effff08ffff09ffffff00ffff2cffff17ffff35ffff2effff32ffff16ffff2aff,
  0xff35ffff32ffff13ffff34ffff2effff12ffff30ffff10ffff2affff27ffff25ffff0dffff0cffff26ffff28ffff22ffff0bffff20ffff23ffff24ffff21ffffff15ffff14ffff16ffff11ffff0effff0fffff09ffff0affffff01ffff18ffff36ffff2bffff33ffff17ffff2fffff00ffff31ffff29ff,
  0xff14ffff35ffff2fffff13ffff31ffff11ffff2bffff28ffff26ffff0effff0dffff27ffff29ffff23ffff0cffff21ffff24ffff25ffff22ffffff16ffff15ffff17ffff12ffff0fffff10ffff0affff0bffffff02ffff19ffff00ffff34ffff18ffff2effff01ffff32ffff2affff36ffff33ffff30ff,
  0xff30ffff14ffff32ffff12ffff2cffff29ffff27ffff0fffff0effff28ffff2affff24ffff0dffff22ffff25ffff26ffff23ffffff17ffff16ffff18ffff13ffff10ffff11ffff0bffff0cffffff03ffff1affff01ffff35ffff19ffff02ffff33ffff2dffff00ffff34ffff2bffff15ffff36ffff2fff,
  0xff33ffff13ffff2dffff2affff28ffff10ffff0fffff29ffff2bffff25ffff0effff23ffff26ffff27ffff24ffffff18ffff17ffff19ffff14ffff11ffff12ffff0cffff0dffffff04ffff1bffff02ffff36ffff1affff03ffff34ffff01ffff35ffff30ffff16ffff00ffff2cffff31ffff15ffff2eff,
  0xff2effff2bffff29ffff11ffff10ffff2affff2cffff26ffff0fffff24ffff27ffff28ffff25ffffff19ffff18ffff1affff15ffff12ffff13ffff0dffff0effffff05ffff1cffff03ffff00ffff1bffff04ffff35ffff02ffff36ffff17ffff01ffff2fffff32ffff16ffff31ffff34ffff14ffff2dff,
  0xff2affff12ffff11ffff2bffff2dffff27ffff10ffff25ffff28ffff29ffff26ffffff1affff19ffff1bffff16ffff13ffff14ffff0effff0fffffff06ffff1dffff04ffff01ffff1cffff05ffff36ffff03ffff00ffff18ffff02ffff33ffff17ffff32ffff35ffff15ffff30ffff2fffff2cffff34ff,
  0xff12ffff2cffff2effff28ffff11ffff26ffff29ffff2affff27ffffff1bffff1affff1cffff17ffff14ffff15ffff0fffff10ffffff07ffff1effff05ffff02ffff1dffff06ffff00ffff04ffff01ffff19ffff03ffff34ffff18ffff36ffff16ffff31ffff30ffff2dffff35ffff2bffff13ffff33ff,
  0xff2fffff29ffff12ffff27ffff2affff2bffff28ffffff1cffff1bffff1dffff18ffff15ffff16ffff10ffff11ffffff08ffff1fffff06ffff03ffff1effff07ffff01ffff05ffff02ffff1affff04ffff35ffff19ffff00ffff17ffff31ffff2effff36ffff2cffff14ffff34ffff13ffff2dffff32ff,
  0xff13ffff28ffff2bffff2cffff29ffffff1dffff1cffff1effff19ffff16ffff17ffff11ffff12ffffff09ffff20ffff07ffff04ffff1fffff08ffff02ffff06ffff03ffff1bffff05ffff36ffff1affff01ffff18ffff32ffff2fffff2dffff15ffff35ffff14ffff2effff33ffff30ffff2affff31ff,
  0xff2cffff2dffff2affffff1effff1dffff1fffff1affff17ffff18ffff12ffff13ffffff0affff21ffff08ffff05ffff20ffff09ffff03ffff07ffff04ffff1cffff06ffff00ffff1bffff02ffff19ffff33ffff30ffff2effff16ffff15ffff2fffff34ffff31ffff2bffff32ffff14ffff29ffff36ff,
  0xff2bffffff1fffff1effff20ffff1bffff18ffff19ffff13ffff14ffffff0bffff22ffff09ffff06ffff21ffff0affff04ffff08ffff05ffff1dffff07ffff01ffff1cffff03ffff1affff34ffff31ffff2fffff17ffff16ffff30ffff32ffff2cffff33ffff15ffff2affff00ffff2dffff2effff35ff]

private def degrees_CircularInsertionDegree39 : Array ℕ := #[39, 39, 39, 39, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39]

abbrev G := tableGraph 55 119 rows

private theorem table_checked : tableOK 55 119 3 39 1071 rows inverse_CircularInsertionDegree39 degrees_CircularInsertionDegree39 = true := by
  decide +kernel

theorem exact_index_and_degree :
    (∀ v, G.degree v ≤ 39) ∧ G.degree 0 = 39 ∧
    circularChromaticIndex G = (119 : ℝ)/3 := by
  have h := table_exact_of_ok table_checked 0 rfl
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2]
  norm_num

end CircularIndex.Deleted.Degree39
end

-- ===== from sc/lean/Conjectures/CircularInsertionDegree43.lean =====
section
/-! The labelled 61-vertex graph from the 3-block construction at parameter 10. -/

namespace CircularIndex.Deleted.Degree43

def rows : Array ℕ := #[
  0x343137ff252eff1f161c28190d100affffffffff0364005b80557d46ff407aff742b772271136e07ffffffffffff675e616a584c4fff5243ff493d3aff,
  0x373dff2b34ff251c222e1f1619ffffffffffff0c6a0061065b034cff4680097a317d2877137410ffffffffffff6d6467705e5255ff5849ff4f4340ffff,
  0x43ff313aff2b222834251c1fffffffffffff157009670f610c52004c06128037032e7dff7a19ffffffffffff736a6d7664585bff5e4fff554946ffffff,
  0xff3740ff31282e3a2b2225ffffffffffff1b76126d18671558ff520f00063d0c340309801fffffffffffff7970737c6a5e61ff6455ff5b4f4cffffffff,
  0x3d46ff372e344031282bffffffffffff217cff731e6d1b5e095818ff0f43153a0c120625ffffffffffff7f767982706467ff6a5bff615552ffffffffff,
  0x4cff3d343a46372e31ffffffffffff2782ff7924732164ff5e1eff18491b4015120f2bffffffffffff057c7f08766a6dff706102675b58ffffffffffff,
  0xff433a404c3d3437ffffffffffff2d080b7f2a79276aff6424ff1e4f21461bff1831ffffffffffff0e8205117c7073ff7667026d615effffffffffffff,
  0x49404652433a3dffffffffffff33110b05307f2d70ff6a2aff2455274c21ff1e37ffffffffffff17080e1a827679027c6d14736764ffffffffffffffff,
  0x464c58494043ffffffffffff391a140e36053376ff7030ff2a5b2d5227ff243dffffffffffff1d111720087c7f0282730b796d6affffffffffffffffff,
  0x525e4f4649ffffffffffff3f20ff173c0e397cff7636ff306133582dff2a43ffffffffffff231a1d261182050b0879147f7370ffffffffffffffffffff,
  0x64554c4fffffffffffff4526ff1d42173f820b7c3cff3667395e33ff3049ffffffffffff2920232c1a080e14117fff057976ffffffffffffffffffffff,
  0x5b5255ffffffffffff4b2cff23481d4508028242ff3c6d3f6439ff364fffffffffffff2f2629322011170b1a05ff0e7f7cffffffffffffffffffffffff,
  0x585bffffffffffff5132ff294e234b11020848ff4273456a3fff3c55ffffffffffff352c2f38261a1d14200eff170582ffffffffffffffffffffffffff,
  0x61ffffffffffff5738ff2f5429511aff114eff48794b7045ff425bffffffffffff3b32353e2c20230b2617021d0e08ffffffffffffffffffffffffffff,
  0xffffffffffff5d3eff355a2f5720ff1a540b4e7f51764bff4861ffffffffffff41383b44322629ff2c1d14231711ffffffffffffffffffffffffffffff,
  0xffffffffff6344ff3b60355d26ff205aff5405577c51ff4e67ffffffffffff473e414a382c2f1432230b291d1affffffffffffffffffffffffffffffff,
  0xffffffff694aff41663b632cff2660145a0e5d8257ff546dffffffffffff4d4447503e3235ff3829022f2320ffffffffffffffffffffffffffffffffff,
  0xffffff6f50ff476c416932ff2c66ff601763085dff5a73ffffffffffff534a4d5644383bff3e2f0b352926ffffffffffffffffffffffffffffffffffff,
  0xffff7556ff4d72476f38ff326cff661d691163026079ffffffffffff5950535c4a3e41ff4435ff3b2f2cffffffffffffffffffffffffffffffffffffff,
  0xff7b5cff53784d753eff3872ff6c236f1a6902667fffffffffffff5f565962504447ff4a3bff413532ffffffffffffffffffffffffffffffffffffffff,
  0x8162ff597e537b44ff3e78ff722975206f146c05ffffffffffff655c5f68564a4dff5041ff473b38ffffffffffffffffffffffffffffffffffffffffff,
  0x68015f0459814aff447eff782f7b267514720effffffffffff6b62656e5c5053ff5647ff4d413effffffffffffffffffffffffffffffffffffffffffff,
  0x1650d5f0750ff4a040a7e35812c7bff7817ffffffffffff71686b74625659ff5c4dff534744ffffffffffffffffffffffffffffffffffffffffffffff,
  0x6b166510560a500d01043b073281ff7e1dffffffffffff776e717a685c5fff6253ff594d4affffffffffffffffffffffffffffffffffffffffffffffff,
  0x1c6b195c015616ff0d411038070a0423ffffffffffff7d7477806e6265ff6859ff5f5350ffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x711f62135c1cff1647193e100a0d29ffffffffffff037a7d0674686bff6e5f00655956ffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2568136222ff1c4d1f4419ff162fffffffffffff0c80030f7a6e71ff7465006b5f5cffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x6eff6828ff2253254a1fff1c35ffffffffffff15060c18807477097a6b00716562ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff6e2eff28592b5025ff223bffffffffffff1b0f151e067a7d00807109776b68ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x7434ff2e5f31562bff2841ffffffffffff21181b240f8003120677097d716effffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x3aff3465375c31ff2e47ffffffffffff271e212a18060c120f7dff037774ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff3a6b3d6237ff344dffffffffffff2d2427301e0f15091803ff0c7d7affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x407143683dff3a53ffffffffffff332a2d3624181b121e0cff150380ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x77496e43ff4059ffffffffffff3930333c2a1e21122415001b0c06ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x4f7449ff465fffffffffffff3f363942302427ff2a1b1221150fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x7a4fff4c65ffffffffffff453c3f48362a2d12302109271b18ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x55ff526bffffffffffff4b42454e3c3033ff3627002d211effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff5871ffffffffffff51484b54423639ff3c2d09332724ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x5e77ffffffffffff574e515a483c3fff4233ff392d2affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x7dffffffffffff5d5457604e4245ff4839ff3f3330ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffff635a5d6654484bff4e3fff453936ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffff6960636c5a4e51ff5445ff4b3f3cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffff6f666972605457ff5a4bff514542ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffff756c6f78665a5dff6051ff574b48ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffff7b72757e6c6063ff6657ff5d514effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff81787b04726669ff6c5d01635754ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x77e810d786c6fff726301695d5affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x407167e7275017869136f6360ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x101c04787b017e6f13756966ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x220d7e811304750a7b6f6cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1604070a0d7b13817572ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xd10011681ff077b78ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x190a1c07ff10817effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x13221001190704ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x28190a1f100dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1f13251916ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xa2b1f1cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x312522ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2b28ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]

private def inverse_CircularInsertionDegree43 : Array ℕ := #[
  0xffff24ffff22ffff1effff1affff1cffff18ffff16ffffff0bffff0effff27ffff0cffff0dffff25ffff0affff23ffff06ffff08ffff09ffff03ffff21ffff05ffff1fffff02ffff01ffff3affff3cffff3bffff37ffff1bffff32ffff38ffff19ffff35ffff33ffff31ffff34ffff17ffff2fffff30ffff2effff15ffffff28ffff26,
  0xffff1fffff1bffff1dffff19ffff17ffffff0cffff0fffff28ffff0dffff0effff26ffff0bffff24ffff07ffff09ffff0affff04ffff22ffff06ffff20ffff03ffff02ffff3bffff00ffff3cffff38ffff1cffff33ffff39ffff1affff36ffff34ffff32ffff35ffff30ffff31ffff18ffff16ffffff29ffff1effff25ffff23ffff27,
  0xffff1effff1affff18ffffff0dffff10ffff29ffff0effff0fffff27ffff0cffff25ffff08ffff0affff0bffff05ffff23ffff07ffff21ffff04ffff03ffff3cffff01ffff00ffff39ffff1dffff34ffff3affff1bffff37ffff35ffff33ffff36ffff31ffff32ffff17ffffff2affff1fffff26ffff24ffff28ffff20ffff1cffff22,
  0xffff19ffffff0effff11ffff2affff0fffff10ffff28ffff0dffff26ffff09ffff0bffff0cffff06ffff24ffff08ffff22ffff05ffff04ffff00ffff02ffff01ffff3affff1effff35ffff3bffff1cffff38ffff36ffff34ffff37ffff32ffff33ffff18ffffff2bffff27ffff25ffff29ffff21ffff1dffff1affff1fffff1bffff20,
  0xfffff12ffff2bffff10ffff11ffff29ffff0effff27ffff0affff0cffff0dffff07ffff25ffff09ffff23ffff06ffff05ffff01ffff03ffff02ffff3bffff1fffff36ffff3cffff1dffff39ffff37ffff35ffff38ffff33ffff34ffff19ffffff2cffff28ffff26ffff22ffff1effff1bffff20ffff1cffff24ffff1affffffffffff,
  0x2cffff11ffff12ffff2affff0fffff28ffff0bffff0dffff0effff08ffff26ffff0affff24ffff07ffff06ffff02ffff04ffff03ffff3cffff20ffff37ffff00ffff1effff3affff38ffff36ffff39ffff34ffff35ffff1affffff2dffff29ffff27ffff23ffff1fffff21ffff1dffff1cffff1bffffffffffff10ffff13ffff09ffff,
  0x13ffff2bffff10ffff29ffff0cffff0effff0fffff09ffff27ffff0bffff25ffff08ffff07ffff03ffff05ffff04ffff00ffff21ffff38ffff01ffff1fffff3bffff39ffff37ffff3affff35ffff36ffff1bffffff2effff2affff28ffff24ffff20ffff22ffff1effff1cffffffffffff11ffff14ffff2cffff2dffff12ffff0affff,
  0x11ffff2affff0dffff0fffff10ffff0affff28ffff0cffff26ffff09ffff08ffff04ffff06ffff05ffff01ffff22ffff39ffff02ffff20ffff3cffff3affff38ffff3bffff36ffff37ffff1cffffff2fffff2bffff29ffff25ffff21ffff23ffff1fffff1dffffff12ffff15ffff0bffff2effff13ffff2dffff14ffff2cffff0effff,
  0xeffff10ffff11ffff0bffff29ffff0dffff27ffff0affff09ffff05ffff07ffff06ffff02ffff23ffff3affff03ffff21ffff00ffff3bffff39ffff3cffff37ffff38ffff1dffffff30ffff2cffff2affff26ffff22ffff24ffff20ffff1effffff13ffff16ffff2fffff14ffff2effff15ffff2dffff0cffff12ffff2bffff0fffff,
  0x12ffff0cffff2affff0effff28ffff0bffff0affff06ffff08ffff07ffff03ffff24ffff3bffff04ffff22ffff01ffff3cffff3affff00ffff38ffff39ffff1effffff31ffff2dffff2bffff27ffff23ffff25ffff21ffff1fffffff14ffff17ffff30ffff15ffff16ffff2effff0dffff13ffff2cffff10ffff0fffff11ffff05ffff,
  0x2bffff0fffff29ffff0cffff0bffff07ffff09ffff08ffff04ffff25ffff3cffff05ffff23ffff02ffff00ffff3bffff01ffff39ffff3affff1fffffff32ffff2effff2cffff28ffff24ffff26ffff22ffff20ffffff15ffff18ffff31ffff16ffff17ffff2fffff14ffff2dffff11ffff10ffff12ffff2affff13ffff0dffff06ffff,
  0x2affff0dffff0cffff08ffff0affff09ffff05ffff26ffff00ffff06ffff24ffff03ffff01ffff3cffff02ffff3affff3bffff20ffffff33ffff2fffff2dffff29ffff25ffff27ffff23ffff21ffffff16ffff19ffff32ffff17ffff18ffff30ffff15ffff2effff11ffff13ffff07ffff14ffff0effff12ffff2cffff10ffff2bffff,
  0xdffff09ffff0bffff0affff06ffff27ffff01ffff07ffff25ffff04ffff02ffff00ffff03ffff3bffff3cffff21ffffff34ffff30ffff2effff2affff26ffff28ffff24ffff22ffffff17ffff1affff33ffff18ffff19ffff31ffff16ffff2fffff12ffff14ffff15ffff0fffff13ffff2dffff11ffff08ffff2bffff0effff2cffff,
  0xcffff0bffff07ffff28ffff02ffff08ffff26ffff05ffff03ffff01ffff04ffff3cffff00ffff22ffffff35ffff31ffff2fffff2bffff27ffff29ffff25ffff23ffffff18ffff1bffff34ffff19ffff1affff32ffff17ffff30ffff13ffff15ffff16ffff10ffff2effff12ffff09ffff2cffff0fffff14ffff0effff0affff11ffff,
  0x8ffff29ffff03ffff09ffff27ffff06ffff04ffff02ffff05ffff00ffff01ffff23ffffff36ffff32ffff30ffff2cffff28ffff2affff26ffff24ffffff19ffff1cffff35ffff1affff1bffff33ffff18ffff31ffff14ffff16ffff17ffff11ffff2fffff13ffff2dffff10ffff12ffff0fffff0bffff2bffff0dffff0cffff07ffff,
  0x4ffff0affff28ffff07ffff05ffff03ffff06ffff01ffff02ffff24ffffff37ffff33ffff31ffff2dffff29ffff2bffff27ffff25ffffff1affff1dffff36ffff1bffff1cffff34ffff19ffff32ffff15ffff17ffff18ffff12ffff30ffff14ffff2effff11ffff10ffff0cffff16ffff0effff0dffff13ffff09ffff2affff08ffff,
  0x29ffff08ffff06ffff04ffff07ffff02ffff03ffff25ffffff38ffff34ffff32ffff2effff2affff2cffff28ffff26ffffff1bffff1effff37ffff1cffff1dffff35ffff1affff33ffff16ffff18ffff19ffff13ffff31ffff15ffff2fffff12ffff11ffff0dffff0fffff0effff2dffff0affff2bffff09ffff05ffff0bffff14ffff,
  0x7ffff05ffff08ffff03ffff04ffff26ffffff39ffff35ffff33ffff2fffff2bffff2dffff29ffff27ffffff1cffff1fffff38ffff1dffff1effff36ffff1bffff34ffff17ffff19ffff1affff14ffff32ffff16ffff30ffff13ffff12ffff0effff10ffff0fffff0bffff2cffff0affff06ffff0cffff15ffff2affff09ffff0dffff,
  0x9ffff04ffff05ffff27ffffff3affff36ffff34ffff30ffff2cffff2effff2affff28ffffff1dffff20ffff39ffff1effff1fffff37ffff1cffff35ffff18ffff1affff1bffff15ffff33ffff17ffff31ffff14ffff13ffff0fffff11ffff10ffff0cffff2dffff07ffff0dffff0effff2bffff0affff0bffff08ffff06ffff29ffff,
  0x6ffff28ffffff3bffff37ffff35ffff31ffff2dffff2fffff2bffff29ffffff1effff21ffff3affff1fffff20ffff38ffff1dffff36ffff19ffff1bffff1cffff16ffff34ffff18ffff32ffff15ffff14ffff10ffff12ffff11ffff0dffff2effff08ffff0effff2cffff0bffff0cffff09ffff07ffff0fffff0affff05ffff2affff,
  0xff3cffff38ffff36ffff32ffff2effff30ffff2cffff2affffff1fffff22ffff3bffff20ffff21ffff39ffff1effff37ffff1affff1cffff1dffff17ffff35ffff19ffff33ffff16ffff15ffff11ffff13ffff12ffff0effff2fffff09ffff0fffff2dffff0cffff0affff08ffff2bffff0bffff06ffff0dffff07ffff29ffff10ffff,
  0xff37ffff33ffff2fffff31ffff2dffff2bffffff20ffff23ffff3cffff21ffff22ffff3affff1fffff38ffff1bffff1dffff1effff18ffff36ffff1affff34ffff17ffff16ffff12ffff14ffff13ffff0fffff30ffff0affff10ffff2effff0dffff0bffff09ffff0cffff07ffff2cffff08ffff2affff11ffffff00ffff39ffff3bff,
  0xff30ffff32ffff2effff2cffffff21ffff24ffff00ffff22ffff23ffff3bffff20ffff39ffff1cffff1effff1fffff19ffff37ffff1bffff35ffff18ffff17ffff13ffff15ffff14ffff10ffff31ffff0bffff11ffff2fffff0effff0cffff0affff0dffff08ffff09ffff2bffff0fffffff01ffff3affff33ffff38ffff34ffff3cff,
  0xff2fffff2dffffff22ffff25ffff01ffff23ffff24ffff3cffff21ffff3affff1dffff1fffff20ffff1affff38ffff1cffff36ffff19ffff18ffff14ffff16ffff15ffff11ffff32ffff0cffff12ffff30ffff0fffff0dffff0bffff0effff09ffff0affff2cffffff02ffff3bffff00ffff39ffff35ffff37ffff31ffff33ffff34ff,
  0xffff23ffff26ffff02ffff24ffff25ffff00ffff22ffff3bffff1effff20ffff21ffff1bffff39ffff1dffff37ffff1affff19ffff15ffff17ffff16ffff12ffff33ffff0dffff13ffff31ffff10ffff0effff0cffff0fffff0affff0bffff2dffffff03ffff3cffff3affff36ffff01ffff32ffff34ffff2fffff30ffff2effff38ff,
  0xffff03ffff25ffff26ffff01ffff23ffff3cffff1fffff21ffff22ffff1cffff3affff1effff38ffff1bffff1affff16ffff18ffff17ffff13ffff34ffff0effff14ffff32ffff11ffff0fffff0dffff10ffff0bffff0cffff2effffff04ffff00ffff3bffff37ffff33ffff35ffff39ffff31ffff2fffff30ffffff24ffff27ffff1d,
  0xffff27ffff02ffff24ffff00ffff20ffff22ffff23ffff1dffff3bffff1fffff39ffff1cffff1bffff17ffff19ffff18ffff14ffff35ffff0fffff15ffff33ffff12ffff10ffff0effff11ffff0cffff0dffff2fffffff05ffff01ffff3cffff38ffff34ffff36ffff32ffff30ffff3affffff25ffff28ffff03ffff04ffff26ffff1e,
  0xffff25ffff01ffff21ffff23ffff24ffff1effff3cffff20ffff3affff1dffff1cffff18ffff1affff19ffff15ffff36ffff10ffff16ffff34ffff13ffff11ffff0fffff12ffff0dffff0effff30ffffff06ffff02ffff00ffff39ffff35ffff37ffff33ffff31ffffff26ffff29ffff04ffff05ffff27ffff22ffff28ffff03ffff1f,
  0xffff22ffff24ffff25ffff1fffff00ffff21ffff3bffff1effff1dffff19ffff1bffff1affff16ffff37ffff11ffff17ffff35ffff14ffff12ffff10ffff13ffff0effff0fffff31ffffff07ffff03ffff01ffff3affff36ffff38ffff34ffff32ffffff27ffff2affff06ffff28ffff05ffff29ffff04ffff20ffff26ffff02ffff23,
  0xffff26ffff20ffff01ffff22ffff3cffff1fffff1effff1affff1cffff1bffff17ffff38ffff12ffff18ffff36ffff15ffff13ffff11ffff14ffff0fffff10ffff32ffffff08ffff04ffff02ffff3bffff37ffff39ffff35ffff33ffffff28ffff2bffff07ffff29ffff2affff05ffff24ffff27ffff03ffff21ffff23ffff25ffff19,
  0xffff02ffff23ffff00ffff20ffff1fffff1bffff1dffff1cffff18ffff39ffff13ffff19ffff37ffff16ffff14ffff12ffff15ffff10ffff11ffff33ffffff09ffff05ffff03ffff3cffff38ffff3affff36ffff34ffffff29ffff2cffff08ffff2affff2bffff06ffff28ffff04ffff25ffff24ffff26ffff01ffff27ffff21ffff1a,
  0xffff01ffff21ffff20ffff1cffff1effff1dffff19ffff3affff14ffff1affff38ffff17ffff15ffff13ffff16ffff11ffff12ffff34ffffff0affff06ffff04ffff00ffff39ffff3bffff37ffff35ffffff2affff2dffff09ffff2bffff2cffff07ffff29ffff05ffff25ffff27ffff02ffff28ffff22ffff26ffff03ffff24ffff1b,
  0xffff21ffff1dffff1fffff1effff1affff3bffff15ffff1bffff39ffff18ffff16ffff14ffff17ffff12ffff13ffff35ffffff0bffff07ffff05ffff01ffff3affff3cffff38ffff36ffffff2bffff2effff0affff2cffff2dffff08ffff2affff06ffff26ffff28ffff29ffff23ffff27ffff04ffff25ffff1cffff02ffff22ffff03,
  0xffff20ffff1fffff1bffff3cffff16ffff1cffff3affff19ffff17ffff15ffff18ffff13ffff14ffff36ffffff0cffff08ffff06ffff02ffff3bffff00ffff39ffff37ffffff2cffff2fffff0bffff2dffff2effff09ffff2bffff07ffff27ffff29ffff2affff24ffff05ffff26ffff28ffff03ffff23ffff1dffff22ffff1effff25,
  0xffff1cffff00ffff17ffff1dffff3bffff1affff18ffff16ffff19ffff14ffff15ffff37ffffff0dffff09ffff07ffff03ffff3cffff01ffff3affff38ffffff2dffff30ffff0cffff2effff2fffff0affff2cffff08ffff28ffff2affff2bffff25ffff06ffff27ffff04ffff24ffff26ffff23ffff1fffff1bffff21ffff20ffff02,
  0xffff18ffff1effff3cffff1bffff19ffff17ffff1affff15ffff16ffff38ffffff0effff0affff08ffff04ffff00ffff02ffff3bffff39ffffff2effff31ffff0dffff2fffff30ffff0bffff2dffff09ffff29ffff2bffff2cffff26ffff07ffff28ffff05ffff25ffff24ffff20ffff2affff22ffff21ffff27ffff1dffff01ffff1c,
  0xffff00ffff1cffff1affff18ffff1bffff16ffff17ffff39ffffff0fffff0bffff09ffff05ffff01ffff03ffff3cffff3affffff2fffff32ffff0effff30ffff31ffff0cffff2effff0affff2affff2cffff2dffff27ffff08ffff29ffff06ffff26ffff25ffff21ffff23ffff22ffff1dffff1effff02ffff04ffff19ffff1fffff28,
  0xffff1bffff19ffff1cffff17ffff18ffff3affffff10ffff0cffff0affff06ffff02ffff04ffff00ffff3bffffff30ffff33ffff0fffff31ffff32ffff0dffff2fffff0bffff2bffff2dffff2effff28ffff09ffff2affff07ffff27ffff26ffff22ffff24ffff23ffff1fffff03ffff1effff1affff20ffff29ffff01ffff1dffff21,
  0xffff1dffff18ffff19ffff3bffffff11ffff0dffff0bffff07ffff03ffff05ffff01ffff3cffffff31ffff34ffff10ffff32ffff33ffff0effff30ffff0cffff2cffff2effff2fffff29ffff0affff2bffff08ffff28ffff27ffff23ffff25ffff24ffff20ffff04ffff1bffff21ffff22ffff02ffff1effff1fffff1cffff1affff00,
  0xffff1affff3cffffff12ffff0effff0cffff08ffff04ffff06ffff02ffff00ffffff32ffff35ffff11ffff33ffff34ffff0fffff31ffff0dffff2dffff2fffff30ffff2affff0bffff2cffff09ffff29ffff28ffff24ffff26ffff25ffff21ffff05ffff1cffff22ffff03ffff1fffff20ffff1dffff1bffff23ffff1effff19ffff01,
  0xffffff13ffff0fffff0dffff09ffff05ffff07ffff03ffff01ffffff33ffff36ffff12ffff34ffff35ffff10ffff32ffff0effff2effff30ffff31ffff2bffff0cffff2dffff0affff2affff29ffff25ffff27ffff26ffff22ffff06ffff1dffff23ffff04ffff20ffff1effff1cffff21ffff1fffff1affff02ffff1bffff00ffff24,
  0x10ffff0effff0affff06ffff08ffff04ffff02ffffff34ffff37ffff13ffff35ffff36ffff11ffff33ffff0fffff2fffff31ffff32ffff2cffff0dffff2effff0bffff2bffff2affff26ffff28ffff27ffff23ffff07ffff1effff24ffff05ffff21ffff1fffff1dffff20ffff1bffff03ffff1cffff01ffff25ffffff14ffff12ffff,
  0xbffff07ffff09ffff05ffff03ffffff35ffff38ffff14ffff36ffff37ffff12ffff34ffff10ffff30ffff32ffff33ffff2dffff0effff2fffff0cffff2cffff2bffff27ffff29ffff28ffff24ffff08ffff1fffff25ffff06ffff22ffff20ffff1effff21ffff1cffff1dffff02ffff23ffffff15ffff0affff11ffff0fffff13ffff,
  0xaffff06ffff04ffffff36ffff39ffff15ffff37ffff38ffff13ffff35ffff11ffff31ffff33ffff34ffff2effff0fffff30ffff0dffff2dffff2cffff28ffff2affff29ffff25ffff09ffff20ffff26ffff07ffff23ffff21ffff1fffff22ffff1dffff1effff03ffffff16ffff14ffff12ffff10ffff0effff0cffff08ffff0bffff,
  0x5ffffff37ffff3affff16ffff38ffff39ffff14ffff36ffff12ffff32ffff34ffff35ffff2fffff10ffff31ffff0effff2effff2dffff29ffff2bffff2affff26ffff0affff21ffff27ffff08ffff24ffff22ffff20ffff23ffff1effff1fffff04ffffff17ffff13ffff11ffff15ffff0dffff09ffff06ffff0bffff07ffff0cffff,
  0xff3bffff17ffff39ffff3affff15ffff37ffff13ffff33ffff35ffff36ffff30ffff11ffff32ffff0fffff2fffff2effff2affff2cffff2bffff27ffff0bffff22ffff28ffff09ffff25ffff23ffff21ffff24ffff1fffff20ffff05ffffff18ffff14ffff12ffff0effff0affff10ffff0cffff08ffff07ffff06ffffff38ffff31ff,
  0xff3affff3bffff16ffff38ffff14ffff34ffff36ffff37ffff31ffff12ffff33ffff10ffff30ffff2fffff2bffff2dffff2cffff28ffff0cffff23ffff29ffff0affff26ffff24ffff22ffff25ffff20ffff21ffff06ffffff19ffff15ffff13ffff0fffff0bffff0dffff09ffff08ffff07ffffff39ffff00ffff3cffff18ffff32ff,
  0xff17ffff39ffff15ffff35ffff37ffff38ffff32ffff13ffff34ffff11ffff31ffff30ffff2cffff2effff2dffff29ffff0dffff24ffff2affff0bffff27ffff25ffff23ffff26ffff21ffff22ffff07ffffff1affff16ffff14ffff10ffff0cffff0effff0affff08ffffff3affff33ffff00ffff19ffff18ffff3bffff3cffff36ff,
  0xff16ffff36ffff38ffff39ffff33ffff14ffff35ffff12ffff32ffff31ffff2dffff2fffff2effff2affff0effff25ffff2bffff0cffff28ffff26ffff24ffff27ffff22ffff23ffff08ffffff1bffff17ffff15ffff11ffff0dffff0fffff0bffff09ffffff3bffff01ffff1affff34ffff3cffff00ffff19ffff18ffff3affff37ff,
  0xff39ffff3affff34ffff15ffff36ffff13ffff33ffff32ffff2effff30ffff2fffff2bffff0fffff26ffff2cffff0dffff29ffff27ffff25ffff28ffff23ffff24ffff09ffffff1cffff18ffff16ffff12ffff0effff10ffff0cffff0affffff3cffff02ffff1bffff00ffff01ffff38ffff19ffff3bffff35ffff17ffff37ffff2dff,
  0xff35ffff16ffff37ffff14ffff34ffff33ffff2fffff31ffff30ffff2cffff10ffff27ffff2dffff0effff2affff28ffff26ffff29ffff24ffff25ffff0affffff1dffff19ffff17ffff13ffff0fffff11ffff0dffff0bffffff00ffff03ffff1cffff01ffff02ffff1affff3cffff36ffff18ffff38ffff39ffff3affff3bffff2eff,
  0xff38ffff15ffff35ffff34ffff30ffff32ffff31ffff2dffff11ffff28ffff2effff0fffff2bffff29ffff27ffff2affff25ffff26ffff0bffffff1effff1affff18ffff14ffff10ffff12ffff0effff0cffffff01ffff04ffff1dffff02ffff03ffff1bffff00ffff19ffff39ffff2fffff3bffff3cffff16ffff36ffff17ffff3aff,
  0xff36ffff35ffff31ffff33ffff32ffff2effff12ffff29ffff2fffff10ffff2cffff2affff28ffff2bffff26ffff27ffff0cffffff1fffff1bffff19ffff15ffff11ffff13ffff0fffff0dffffff02ffff05ffff1effff03ffff04ffff1cffff01ffff1affff3affff3cffff00ffff30ffff37ffff18ffff3bffff39ffff16ffff17ff,
  0xff32ffff34ffff33ffff2fffff13ffff2affff30ffff11ffff2dffff2bffff29ffff2cffff27ffff28ffff0dffffff20ffff1cffff1affff16ffff12ffff14ffff10ffff0effffff03ffff06ffff1fffff04ffff05ffff1dffff02ffff1bffff3bffff00ffff01ffff38ffff19ffff3cffff3affff17ffff31ffff37ffff36ffff39ff,
  0xff34ffff30ffff14ffff2bffff31ffff12ffff2effff2cffff2affff2dffff28ffff29ffff0effffff21ffff1dffff1bffff17ffff13ffff15ffff11ffff0fffffff04ffff07ffff20ffff05ffff06ffff1effff03ffff1cffff3cffff01ffff02ffff39ffff1affff3bffff18ffff32ffff38ffff37ffff3affff33ffff35ffff2fff,
  0xff15ffff2cffff32ffff13ffff2fffff2dffff2bffff2effff29ffff2affff0fffffff22ffff1effff1cffff18ffff14ffff16ffff12ffff10ffffff05ffff08ffff21ffff06ffff07ffff1fffff04ffff1dffff00ffff02ffff03ffff3affff1bffff3cffff19ffff39ffff38ffff3bffff34ffff36ffff17ffff35ffff31ffff30ff,
  0xff33ffff14ffff30ffff2effff2cffff2fffff2affff2bffff10ffffff23ffff1fffff1dffff19ffff15ffff17ffff13ffff11ffffff06ffff09ffff22ffff07ffff08ffff20ffff05ffff1effff01ffff03ffff04ffff3bffff1cffff00ffff1affff3affff39ffff35ffff37ffff31ffff36ffff32ffff3cffff16ffff2dffff18ff,
  0xff31ffff2fffff2dffff30ffff2bffff2cffff11ffffff24ffff20ffff1effff1affff16ffff18ffff14ffff12ffffff07ffff0affff23ffff08ffff09ffff21ffff06ffff1fffff02ffff04ffff05ffff3cffff1dffff01ffff1bffff3bffff3affff36ffff38ffff37ffff33ffff19ffff17ffff2effff32ffff34ffff15ffff35ff,
  0xff2effff31ffff2cffff2dffff12ffffff25ffff21ffff1fffff1bffff17ffff19ffff15ffff13ffffff08ffff0bffff24ffff09ffff0affff22ffff07ffff20ffff03ffff05ffff06ffff00ffff1effff02ffff1cffff3cffff3bffff37ffff39ffff38ffff34ffff18ffff2fffff1affff35ffff16ffff36ffff32ffff30ffff33ff,
  0xff2dffff2effff13ffffff26ffff22ffff20ffff1cffff18ffff1affff16ffff14ffffff09ffff0cffff25ffff0affff0bffff23ffff08ffff21ffff04ffff06ffff07ffff01ffff1fffff03ffff1dffff00ffff3cffff38ffff3affff39ffff35ffff19ffff30ffff36ffff17ffff37ffff33ffff31ffff34ffff2fffff32ffff15ff,
  0xff14ffffff27ffff23ffff21ffff1dffff19ffff1bffff17ffff15ffffff0affff0dffff26ffff0bffff0cffff24ffff09ffff22ffff05ffff07ffff08ffff02ffff20ffff04ffff1effff01ffff00ffff39ffff3bffff3affff36ffff1affff31ffff37ffff18ffff34ffff32ffff35ffff30ffff33ffff38ffff2effff2fffff16ff]

private def degrees_CircularInsertionDegree43 : Array ℕ := #[43, 43, 43, 43, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]

abbrev G := tableGraph 61 131 rows

private theorem table_checked : tableOK 61 131 3 43 1310 rows inverse_CircularInsertionDegree43 degrees_CircularInsertionDegree43 = true := by
  decide +kernel

theorem exact_index_and_degree :
    (∀ v, G.degree v ≤ 43) ∧ G.degree 0 = 43 ∧
    circularChromaticIndex G = (131 : ℝ)/3 := by
  have h := table_exact_of_ok table_checked 0 rfl
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2]
  norm_num

end CircularIndex.Deleted.Degree43
end

-- ===== from sc/lean/Conjectures/CircularInsertionDegree47.lean =====
section
/-! The labelled 67-vertex graph from the 3-block construction at parameter 11. -/

namespace CircularIndex.Deleted.Degree47

def rows : Array ℕ := #[
  0x7a133428372b1f222e0d1916100affffffffffffffff6a67838c5889030043863d7d3a77ff3125741c07716effffffffffffffffff615e5b4c6452494f554046ff80ff,
  0xff3a2e3d31252834161f1c1913ffffffffffffffff706d89065e030c09498c4383407d00372b7a22107774ffffffffffffffffff676461526a584f555b464cff86ffff,
  0x403443372b2e3a1c25221fffffffffffffffffff7673030f640c15124f0649894683093d318028197d7affffffffffffffffff6d6a6758705e555b614c52008cffffff,
  0x3a493d313440222b2825ffffffffffffffffff7c790c186a151b09550f4f034c89124337862e1f8380ffffffffffffffffff73706d5e76645b616752580006ffffffff,
  0x4f43373a4628312e2bffffffffffffffffff827f151e701b21095b18550c520312493d8c34258986ffffffffffffffffff797673647c6a61676d585eff0fffffffffff,
  0x493d404c2e373431ffffffffffffffffff88851b2476212712611e5b15580c094f43063a2b038cffffffffffffffffff7f7c796a8270676d735e64ff18ffffffffffff,
  0x434652343d3a37ffffffffffffffffff8e8b212a7c272d096724611b5e151255490f40310c06ffffffffffffffffff85827f7088766d7379646aff1effffffffffffff,
  0x4c583a43403dffffffffffffffffff08052730822d33126d2a6721641bff5b4f184637150fffffffffffffff02ff8b8885768e7c73797f6a70ff24ffffffffffffffff,
  0x5e40494643ffffffffffffffffff110e2d368833390273306d276a21ff61551e4c3d1b18ffffffffffffffff0b058e8b7c0882797f857076ff2affffffffffffffffff,
  0x464f4c49ffffffffffffffffff1a17333c8e393f027936732d7027ff675b245243211effffffffffffffff140e08058211887f858b767c0b30ffffffffffffffffffff,
  0x55524fffffffffffffffffff201d3942083f450b7f3c7933762dff6d612a58492724ffffffffffffffff1417110e881a8e858b057c820236ffffffffffffffffffffff,
  0x5855ffffffffffffffffff26233f4811454b0285427f397c33ff7367305e4f2d2affffffffffffffffff1d1a178e20088b050e8288143cffffffffffffffffffffffff,
  0x5bffffffffffffffffff2c29454e1a4b510b8b48853f8239ff796d3664553330ffffffffffffffffff23201d082611050e17888e1442ffffffffffffffffffffffffff,
  0xffffffffffffffffff322f4b5420515702054e8b45883fff7f733c6a5b3936ffffffffffffffffff292623112c1a0e171d8e080b48ffffffffffffffffffffffffffff,
  0xffffffffffffffff3835515a26575d0b0e54054b8e45ff85794270613f3cffffffffffffffffff2f2c291a3220171d230811024effffffffffffffffffffffffffffff,
  0xffffffffffffff3e3b57602c5d6314175a0e51084bff8b7f4876674542ffffffffffffffffff35322f2038261d2329111a0254ffffffffffffffffffffffffffffffff,
  0xffffffffffff44415d66326369ff1d60175711510b05854e7c6d4b48ffffffffffffffffff3b3835263e2c23292f1a20145affffffffffffffffffffffffffffffffff,
  0xffffffffff4a47636c38696fff23661d5d1a57140e8b548273514effffffffffffffffff413e3b2c4432292f3520260b60ffffffffffffffffffffffffffffffffffff,
  0xffffffff504d69723e6f75ff296c2363205d0b17055a88795754ffffffffffffffffff474441324a382f353b262c0266ffffffffffffffffffffffffffffffffffffff,
  0xffffff56536f7844757bff2f7229692663141d0e608e7f5d5affffffffffffffffff4d4a4738503e353b412c32026cffffffffffffffffffffffffffffffffffffffff,
  0xffff5c59757e4a7b81ff35782f6f2c690b23176608856360ffffffffffffffffff53504d3e56443b414732381472ffffffffffffffffffffffffffffffffffffffffff,
  0xff625f7b84508187ff3b7e3575326f14291d6c118b6966ffffffffffffffffff595653445c4a41474d383e0b78ffffffffffffffffffffffffffffffffffffffffffff,
  0x6865818a56878dff41843b7b3875ff2f23721a056f6cffffffffffffffffff5f5c594a6250474d533e44ff7effffffffffffffffffffffffffffffffffffffffffffff,
  0x6b87045c8d0701478a41813e7bff352978200e7572ffffffffffffffffff65625f5068564d5359444aff84ffffffffffffffffffffffffffffffffffffffffffffffff,
  0x8d0d6207100a4d0447874481ff3b2f7e26177b78ffffffffffffffffff6b6865566e5c53595f4a50018affffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1668101901530d4d8d4a870a4135842c1d817effffffffffffffffff716e6b5c7462595f6550561304ffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x6e191f0a59165307508d13473b8a32238784ffffffffffffffffff777471627a685f656b565cff0dffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1f25015f1c591056070a4d410438298d8affffffffffffffffff7d7a7768806e656b715c62ff16ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2b0a65225f195c100153470d3e2f0704ffffffffffffffffff83807d6e86746b71776268131cffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x136b28651f62190a594d164435100dffffffffffffffff00898683748c7a71777d686eff22ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x712e6b25681fff5f531c4a3b1916ffffffffffffff0900038c897a0680777d836e74ff28ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x34712b6e25ff65592250411f1cffffffffffffffff120c0603800f867d8389747a092effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x7731742bff6b5f2856472522ffffffffffffffff12150f0c86188c8389037a800034ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x377a31ff71652e5c4d2b28ffffffffffffffffff1b18158c1e0689030c8086003affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x8037ff776b346253312effffffffffffffffff211e1b06240f030c15868c0940ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x3dff7d713a68593734ffffffffffffffffff2724210f2a180c151b8c061246ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff8377406e5f3d3affffffffffffffffff2d2a2718301e151b21060f004cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x897d4674654340ffffffffffffffffff33302d1e36241b21270f180952ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x834c7a6b4946ffffffffffffffffff393633243c2a21272d181e1258ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x5280714f4cffffffffffffffffff3f3c392a4230272d331e24005effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x86775552ffffffffffffffffff45423f3048362d3339242a0064ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x7d5b58ffffffffffffffffff4b4845364e3c33393f2a30126affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x615effffffffffffffffff514e4b3c5442393f4530360970ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x64ffffffffffffffffff575451425a483f454b363cff76ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffff5d5a5748604e454b513c42ff7cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffff63605d4e66544b51574248ff82ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffff696663546c5a51575d484eff88ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffff6f6c695a7260575d634e54028effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffff75726f6078665d6369545a1408ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffff7b7875667e6c63696f5a60ff11ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffff817e7b6c8472696f756066ff1affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffff878481728a786f757b666c0120ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x18d8a8778047e757b816c720a26ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x7048d7e0d847b81877278132cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xd0784168a81878d787e0132ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x108a1c04878d077e840138ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x4220d8d0710848a0a3effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x28160710198a041344ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1c10191f040d134affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x191f250d160150ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x252b161c0a56ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x311c22135cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x22281362ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2e0168ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xa6effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x74ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]

private def inverse_CircularInsertionDegree47 : Array ℕ := #[
  0xffff29ffff27ffff23ffff2affff01ffff21ffff42ffff1fffff1bffff18ffff17ffffff2cffff2bffff09ffff0dffff0cffff0bffff28ffff05ffff08ffff06ffff0affff07ffff03ffff24ffff04ffff22ffff20ffff3effff40ffff1dffff3affff3dffff3fffff1cffff3bffff3cffff1affff38ffff37ffff41ffff36ffff39ffff35ffff19ffffff26ffff25,
  0xffff24ffff2bffff02ffff22ffff00ffff20ffff1cffff19ffff18ffffff2dffff2cffff0affff0effff0dffff0cffff29ffff06ffff09ffff07ffff0bffff08ffff04ffff25ffff05ffff23ffff21ffff3fffff41ffff1effff3bffff3effff40ffff1dffff3cffff3dffff1bffff39ffff38ffff37ffff3affff36ffff1affffff27ffff26ffff2affff28ffff1f,
  0xffff03ffff23ffff01ffff21ffff1dffff1affff19ffffff2effff2dffff0bffff0fffff0effff0dffff2affff07ffff0affff08ffff0cffff09ffff05ffff26ffff06ffff24ffff22ffff40ffff42ffff1fffff3cffff3fffff41ffff1effff3dffff3effff1cffff3affff39ffff38ffff3bffff1bffffff28ffff27ffff2bffff29ffff20ffff25ffff2cffff04,
  0xffff02ffff22ffff1effff1bffff1affffff2fffff2effff0cffff10ffff0fffff0effff2bffff08ffff0bffff09ffff0dffff0affff06ffff27ffff07ffff25ffff23ffff41ffff00ffff20ffff3dffff40ffff42ffff1fffff3effff3fffff1dffff3bffff3affff39ffff3cffff1cffffff29ffff2cffff2affff21ffff26ffff2dffff28ffff04ffff24ffff05,
  0xffff1fffff1cffff1bffffff30ffff2fffff0dffff11ffff10ffff0fffff2cffff09ffff0cffff0affff0effff0bffff07ffff28ffff08ffff26ffff24ffff42ffff01ffff21ffff3effff41ffff00ffff20ffff3fffff40ffff1effff3cffff3bffff3affff3dffff1dffffff2affff2dffff2bffff27ffff2effff22ffff05ffff25ffff29ffff03ffff23ffff02,
  0xffff1cffffff31ffff30ffff0effff12ffff11ffff10ffff2dffff0affff0dffff0bffff0fffff0cffff08ffff29ffff09ffff27ffff25ffff00ffff02ffff22ffff3fffff42ffff01ffff21ffff40ffff41ffff1fffff3dffff3cffff3bffff3effff1effffff2bffff2effff2cffff28ffff2fffff06ffff26ffff2affff04ffff24ffff23ffff20ffff1dffff03,
  0x32ffff31ffff0fffff13ffff12ffff11ffff2effff0bffff0effff0cffff10ffff0dffff09ffff2affff0affff28ffff26ffff01ffff03ffff23ffff40ffff00ffff02ffff22ffff41ffff42ffff20ffff3effff3dffff3cffff3fffff1fffffff2cffff2fffff2dffff29ffff30ffff07ffff27ffff05ffff25ffff24ffff21ffff1effff2bffff1dffffffffffff,
  0x10ffff14ffff13ffff12ffff2fffff0cffff0fffff0dffff11ffff0effff0affff2bffff0bffff29ffff27ffff02ffff04ffff24ffff41ffff01ffff03ffff23ffff42ffff00ffff21ffff3fffff3effff3dffff40ffff20ffffff2dffff30ffff2effff2affff31ffff08ffff28ffff06ffff26ffff22ffff1fffff2cffff1effffffffffff33ffff32ffff16ffff,
  0x14ffff13ffff30ffff0dffff10ffff0effff12ffff0fffff0bffff2cffff0cffff2affff28ffff03ffff05ffff25ffff42ffff02ffff04ffff24ffff00ffff01ffff22ffff40ffff3fffff3effff41ffff21ffffff2effff31ffff2fffff2bffff32ffff09ffff29ffff07ffff27ffff23ffff20ffff1fffffffffffff34ffff33ffff16ffff11ffff15ffff2dffff,
  0x31ffff0effff11ffff0fffff13ffff10ffff0cffff2dffff0dffff2bffff29ffff04ffff06ffff26ffff00ffff03ffff05ffff25ffff01ffff02ffff23ffff41ffff40ffff3fffff42ffff22ffffff2fffff32ffff30ffff2cffff33ffff0affff2affff08ffff28ffff24ffff21ffff20ffffff35ffff34ffff17ffff12ffff16ffff0bffff15ffff14ffff2effff,
  0x12ffff10ffff14ffff11ffff0dffff2effff0effff2cffff2affff05ffff07ffff27ffff01ffff04ffff06ffff26ffff02ffff03ffff24ffff42ffff41ffff40ffff00ffff23ffffff30ffff33ffff31ffff2dffff34ffff0bffff2bffff09ffff29ffff25ffff22ffff21ffffff36ffff35ffff13ffff17ffff18ffff16ffff15ffff2fffff32ffff0fffff0cffff,
  0x15ffff12ffff0effff2fffff0fffff2dffff2bffff06ffff08ffff28ffff02ffff05ffff07ffff27ffff03ffff04ffff25ffff00ffff42ffff41ffff01ffff24ffffff31ffff34ffff32ffff2effff35ffff0cffff2cffff0affff2affff26ffff23ffff22ffffff37ffff36ffff14ffff18ffff17ffff16ffff0dffff33ffff10ffff09ffff13ffff11ffff30ffff,
  0xfffff30ffff10ffff2effff2cffff07ffff09ffff29ffff03ffff06ffff08ffff28ffff04ffff05ffff26ffff01ffff00ffff42ffff02ffff25ffffff32ffff35ffff33ffff2fffff36ffff0dffff2dffff0bffff2bffff27ffff24ffff23ffffff38ffff37ffff15ffff19ffff18ffff17ffff34ffff11ffff0effff14ffff12ffff31ffff16ffff13ffff0affff,
  0x11ffff2fffff2dffff08ffff0affff2affff04ffff07ffff09ffff29ffff05ffff06ffff27ffff02ffff01ffff00ffff03ffff26ffffff33ffff36ffff34ffff30ffff37ffff0effff2effff0cffff2cffff28ffff25ffff24ffffff39ffff38ffff16ffff1affff19ffff18ffff35ffff12ffff15ffff13ffff0bffff17ffff14ffff0fffff10ffff31ffff32ffff,
  0x2effff09ffff0bffff2bffff05ffff08ffff0affff2affff06ffff07ffff28ffff03ffff02ffff01ffff04ffff27ffffff34ffff37ffff35ffff31ffff38ffff0fffff2fffff0dffff2dffff29ffff26ffff25ffffff3affff39ffff17ffff1bffff1affff19ffff36ffff13ffff16ffff14ffff18ffff15ffff0cffff11ffff32ffff33ffff12ffff30ffff10ffff,
  0xcffff2cffff06ffff09ffff0bffff2bffff07ffff08ffff29ffff04ffff03ffff02ffff05ffff28ffffff35ffff38ffff36ffff32ffff39ffff10ffff30ffff0effff2effff2affff27ffff26ffffff3bffff3affff18ffff1cffff1bffff1affff37ffff14ffff17ffff15ffff19ffff16ffff12ffff33ffff34ffff13ffff31ffff0dffff2fffff0affff11ffff,
  0x7ffff0affff0cffff2cffff08ffff09ffff2affff05ffff04ffff03ffff06ffff29ffffff36ffff39ffff37ffff33ffff3affff11ffff31ffff0fffff2fffff2bffff28ffff27ffffff3cffff3bffff19ffff1dffff1cffff1bffff38ffff15ffff18ffff16ffff1affff17ffff13ffff34ffff14ffff32ffff12ffff30ffff0bffff2effff0dffff2dffff0effff,
  0xdffff2dffff09ffff0affff2bffff06ffff05ffff04ffff07ffff2affffff37ffff3affff38ffff34ffff3bffff12ffff32ffff10ffff30ffff2cffff29ffff28ffffff3dffff3cffff1affff1effff1dffff1cffff39ffff16ffff19ffff17ffff1bffff18ffff14ffff35ffff15ffff33ffff31ffff0cffff2fffff0effff2effff13ffff08ffff0bffff0fffff,
  0xaffff0bffff2cffff07ffff06ffff05ffff08ffff2bffffff38ffff3bffff39ffff35ffff3cffff13ffff33ffff11ffff31ffff2dffff2affff29ffffff3effff3dffff1bffff1fffff1effff1dffff3affff17ffff1affff18ffff1cffff19ffff15ffff36ffff16ffff34ffff32ffff0dffff0fffff2fffff10ffff09ffff0cffff30ffff0effff2effff14ffff,
  0x2dffff08ffff07ffff06ffff09ffff2cffffff39ffff3cffff3affff36ffff3dffff14ffff34ffff12ffff32ffff2effff2bffff2affffff3fffff3effff1cffff20ffff1fffff1effff3bffff18ffff1bffff19ffff1dffff1affff16ffff37ffff17ffff35ffff33ffff0effff10ffff30ffff0affff0dffff31ffff0fffff2fffff11ffff0bffff0cffff15ffff,
  0x8ffff07ffff0affff2dffffff3affff3dffff3bffff37ffff3effff15ffff35ffff13ffff33ffff2fffff2cffff2bffffff40ffff3fffff1dffff21ffff20ffff1fffff3cffff19ffff1cffff1affff1effff1bffff17ffff38ffff18ffff36ffff34ffff0fffff11ffff31ffff0bffff0effff10ffff30ffff16ffff0cffff0dffff32ffff2effff09ffff12ffff,
  0xbffff2effffff3bffff3effff3cffff38ffff3fffff16ffff36ffff14ffff34ffff30ffff2dffff2cffffff41ffff40ffff1effff22ffff21ffff20ffff3dffff1affff1dffff1bffff1fffff1cffff18ffff39ffff19ffff37ffff35ffff10ffff12ffff32ffff0cffff0fffff11ffff31ffff0dffff0effff33ffff2fffff0affff17ffff09ffff08ffff13ffff,
  0xff3cffff3fffff3dffff39ffff40ffff17ffff37ffff15ffff35ffff31ffff2effff2dffffff42ffff41ffff1fffff23ffff22ffff21ffff3effff1bffff1effff1cffff20ffff1dffff19ffff3affff1affff38ffff36ffff11ffff13ffff33ffff0dffff10ffff12ffff32ffff0effff0fffff30ffff0bffff14ffff0affff09ffff08ffff0cffff2fffff07ffff,
  0xff3effff3affff41ffff18ffff38ffff16ffff36ffff32ffff2fffff2effffff00ffff42ffff20ffff24ffff23ffff22ffff3fffff1cffff1fffff1dffff21ffff1effff1affff3bffff1bffff39ffff37ffff12ffff14ffff34ffff0effff11ffff13ffff33ffff0fffff10ffff31ffff0cffff0bffff0affff09ffff0dffff30ffff15ffffff3dffff40ffff3cff,
  0xff42ffff19ffff39ffff17ffff37ffff33ffff30ffff2fffffff01ffff00ffff21ffff25ffff24ffff23ffff40ffff1dffff20ffff1effff22ffff1fffff1bffff3cffff1cffff3affff38ffff13ffff15ffff35ffff0fffff12ffff14ffff34ffff10ffff11ffff32ffff0dffff0cffff0bffff0effff31ffff0affffff3effff41ffff3dffff3fffff3bffff1aff,
  0xff3affff18ffff38ffff34ffff31ffff30ffffff02ffff01ffff22ffff26ffff25ffff24ffff41ffff1effff21ffff1fffff23ffff20ffff1cffff3dffff1dffff3bffff39ffff14ffff16ffff36ffff10ffff13ffff15ffff35ffff11ffff12ffff33ffff0effff0dffff0cffff0fffff32ffffff3fffff42ffff1bffff40ffff3cffff37ffff00ffff1affff3eff,
  0xff39ffff35ffff32ffff31ffffff03ffff02ffff23ffff27ffff26ffff25ffff42ffff1fffff22ffff20ffff24ffff21ffff1dffff3effff1effff3cffff3affff15ffff17ffff37ffff11ffff14ffff16ffff36ffff12ffff13ffff34ffff0fffff0effff0dffff10ffff33ffffff40ffff00ffff41ffff3dffff38ffff01ffff1bffff3fffff3bffff19ffff18ff,
  0xff33ffff32ffffff04ffff03ffff24ffff28ffff27ffff26ffff00ffff20ffff23ffff21ffff25ffff22ffff1effff3fffff1fffff3dffff3bffff16ffff18ffff38ffff12ffff15ffff17ffff37ffff13ffff14ffff35ffff10ffff0fffff0effff11ffff34ffffff41ffff01ffff42ffff3effff02ffff1cffff19ffff3cffff1affff39ffff3affff36ffff40ff,
  0xffff05ffff04ffff25ffff29ffff28ffff27ffff01ffff21ffff24ffff22ffff26ffff23ffff1fffff40ffff20ffff3effff3cffff17ffff19ffff39ffff13ffff16ffff18ffff38ffff14ffff15ffff36ffff11ffff10ffff0fffff12ffff35ffffff42ffff02ffff00ffff3fffff03ffff1dffff3dffff1bffff1effff3bffff37ffff41ffff34ffff33ffff3aff,
  0xffff26ffff2affff29ffff28ffff02ffff22ffff25ffff23ffff27ffff24ffff20ffff41ffff21ffff3fffff3dffff18ffff1affff3affff14ffff17ffff19ffff39ffff15ffff16ffff37ffff12ffff11ffff10ffff13ffff36ffffff00ffff03ffff01ffff40ffff04ffff1effff3effff1cffff3cffff38ffff42ffff35ffff34ffff3bffffff06ffff05ffff2b,
  0xffff2affff29ffff03ffff23ffff26ffff24ffff28ffff25ffff21ffff42ffff22ffff40ffff3effff19ffff1bffff3bffff15ffff18ffff1affff3affff16ffff17ffff38ffff13ffff12ffff11ffff14ffff37ffffff01ffff04ffff02ffff41ffff05ffff1fffff3fffff1dffff3dffff39ffff36ffff35ffff1cffffff07ffff06ffff2dffff27ffff2bffff2c,
  0xffff04ffff24ffff27ffff25ffff29ffff26ffff22ffff00ffff23ffff41ffff3fffff1affff1cffff3cffff16ffff19ffff1bffff3bffff17ffff18ffff39ffff14ffff13ffff12ffff15ffff38ffffff02ffff05ffff03ffff42ffff06ffff20ffff40ffff1effff3effff3affff37ffff36ffffff08ffff07ffff2dffff28ffff2cffff21ffff2bffff2affff01,
  0xffff28ffff26ffff2affff27ffff23ffff01ffff24ffff42ffff40ffff1bffff1dffff3dffff17ffff1affff1cffff3cffff18ffff19ffff3affff15ffff14ffff13ffff16ffff39ffffff03ffff06ffff04ffff00ffff07ffff21ffff41ffff1fffff3fffff3bffff38ffff37ffffff09ffff08ffff29ffff2dffff2effff2cffff2bffff02ffff05ffff25ffff22,
  0xffff2bffff28ffff24ffff02ffff25ffff00ffff41ffff1cffff1effff3effff18ffff1bffff1dffff3dffff19ffff1affff3bffff16ffff15ffff14ffff17ffff3affffff04ffff07ffff05ffff01ffff08ffff22ffff42ffff20ffff40ffff3cffff39ffff38ffffff0affff09ffff2affff2effff2dffff2cffff03ffff06ffff26ffff1fffff29ffff27ffff23,
  0xffff25ffff03ffff26ffff01ffff42ffff1dffff1fffff3fffff19ffff1cffff1effff3effff1affff1bffff3cffff17ffff16ffff15ffff18ffff3bffffff05ffff08ffff06ffff02ffff09ffff23ffff00ffff21ffff41ffff3dffff3affff39ffffff0bffff0affff2bffff2fffff2effff2dffff07ffff27ffff04ffff2affff28ffff24ffff2cffff29ffff20,
  0xffff27ffff02ffff00ffff1effff20ffff40ffff1affff1dffff1fffff3fffff1bffff1cffff3dffff18ffff17ffff16ffff19ffff3cffffff06ffff09ffff07ffff03ffff0affff24ffff01ffff22ffff42ffff3effff3bffff3affffff0cffff0bffff2cffff30ffff2fffff2effff08ffff28ffff2bffff29ffff25ffff2dffff2affff05ffff26ffff04ffff21,
  0xffff01ffff1fffff21ffff41ffff1bffff1effff20ffff40ffff1cffff1dffff3effff19ffff18ffff17ffff1affff3dffffff07ffff0affff08ffff04ffff0bffff25ffff02ffff23ffff00ffff3fffff3cffff3bffffff0dffff0cffff2dffff31ffff30ffff2fffff09ffff29ffff2cffff2affff2effff2bffff06ffff27ffff05ffff22ffff28ffff03ffff26,
  0xffff22ffff42ffff1cffff1fffff21ffff41ffff1dffff1effff3fffff1affff19ffff18ffff1bffff3effffff08ffff0bffff09ffff05ffff0cffff26ffff03ffff24ffff01ffff40ffff3dffff3cffffff0effff0dffff2effff32ffff31ffff30ffff0affff2affff2dffff2bffff2fffff2cffff28ffff06ffff23ffff29ffff04ffff27ffff02ffff20ffff00,
  0xffff1dffff20ffff22ffff42ffff1effff1fffff40ffff1bffff1affff19ffff1cffff3fffffff09ffff0cffff0affff06ffff0dffff27ffff04ffff25ffff02ffff41ffff3effff3dffffff0fffff0effff2fffff33ffff32ffff31ffff0bffff2bffff2effff2cffff30ffff2dffff29ffff07ffff2affff05ffff28ffff03ffff21ffff01ffff23ffff00ffff24,
  0xffff23ffff00ffff1fffff20ffff41ffff1cffff1bffff1affff1dffff40ffffff0affff0dffff0bffff07ffff0effff28ffff05ffff26ffff03ffff42ffff3fffff3effffff10ffff0fffff30ffff34ffff33ffff32ffff0cffff2cffff2fffff2dffff31ffff2effff2affff08ffff2bffff06ffff04ffff22ffff02ffff24ffff01ffff25ffff1effff21ffff29,
  0xffff20ffff21ffff42ffff1dffff1cffff1bffff1effff41ffffff0bffff0effff0cffff08ffff0fffff29ffff06ffff27ffff04ffff00ffff40ffff3fffffff11ffff10ffff31ffff35ffff34ffff33ffff0dffff2dffff30ffff2effff32ffff2fffff2bffff09ffff2cffff07ffff05ffff23ffff25ffff02ffff26ffff1fffff22ffff03ffff24ffff01ffff2a,
  0xffff00ffff1effff1dffff1cffff1fffff42ffffff0cffff0fffff0dffff09ffff10ffff2affff07ffff28ffff05ffff01ffff41ffff40ffffff12ffff11ffff32ffff36ffff35ffff34ffff0effff2effff31ffff2fffff33ffff30ffff2cffff0affff2dffff08ffff06ffff24ffff26ffff03ffff20ffff23ffff2bffff25ffff02ffff04ffff21ffff22ffff27,
  0xffff1effff1dffff20ffff00ffffff0dffff10ffff0effff0affff11ffff2bffff08ffff29ffff06ffff02ffff42ffff41ffffff13ffff12ffff33ffff37ffff36ffff35ffff0fffff2fffff32ffff30ffff34ffff31ffff2dffff0bffff2effff09ffff07ffff25ffff27ffff04ffff21ffff24ffff26ffff03ffff05ffff22ffff23ffff2cffff01ffff1fffff28,
  0xffff21ffff01ffffff0effff11ffff0fffff0bffff12ffff2cffff09ffff2affff07ffff03ffff00ffff42ffffff14ffff13ffff34ffff38ffff37ffff36ffff10ffff30ffff33ffff31ffff35ffff32ffff2effff0cffff2fffff0affff08ffff26ffff28ffff05ffff22ffff25ffff27ffff04ffff23ffff24ffff29ffff02ffff20ffff06ffff1fffff1effff1d,
  0xffffff0fffff12ffff10ffff0cffff13ffff2dffff0affff2bffff08ffff04ffff01ffff00ffffff15ffff14ffff35ffff39ffff38ffff37ffff11ffff31ffff34ffff32ffff36ffff33ffff2fffff0dffff30ffff0bffff09ffff27ffff29ffff06ffff23ffff26ffff28ffff05ffff24ffff25ffff03ffff21ffff07ffff20ffff1fffff2affff22ffff02ffff1e,
  0x13ffff11ffff0dffff14ffff2effff0bffff2cffff09ffff05ffff02ffff01ffffff16ffff15ffff36ffff3affff39ffff38ffff12ffff32ffff35ffff33ffff37ffff34ffff30ffff0effff31ffff0cffff0affff28ffff2affff07ffff24ffff27ffff29ffff06ffff25ffff26ffff04ffff22ffff21ffff20ffff1fffff23ffff03ffff1effffff10ffff08ffff,
  0xeffff15ffff2fffff0cffff2dffff0affff06ffff03ffff02ffffff17ffff16ffff37ffff3bffff3affff39ffff13ffff33ffff36ffff34ffff38ffff35ffff31ffff0fffff32ffff0dffff0bffff29ffff2bffff08ffff25ffff28ffff2affff07ffff26ffff27ffff05ffff23ffff22ffff21ffff24ffff04ffff20ffffff11ffff10ffff14ffff12ffff09ffff,
  0x30ffff0dffff2effff0bffff07ffff04ffff03ffffff18ffff17ffff38ffff3cffff3bffff3affff14ffff34ffff37ffff35ffff39ffff36ffff32ffff10ffff33ffff0effff0cffff2affff2cffff09ffff26ffff29ffff2bffff08ffff27ffff28ffff06ffff24ffff23ffff22ffff25ffff05ffffff12ffff11ffff15ffff13ffff0affff0fffff16ffff31ffff,
  0x2fffff0cffff08ffff05ffff04ffffff19ffff18ffff39ffff3dffff3cffff3bffff15ffff35ffff38ffff36ffff3affff37ffff33ffff11ffff34ffff0fffff0dffff2bffff2dffff0affff27ffff2affff2cffff09ffff28ffff29ffff07ffff25ffff24ffff23ffff26ffff06ffffff13ffff16ffff14ffff32ffff10ffff17ffff12ffff31ffff0effff0bffff,
  0x9ffff06ffff05ffffff1affff19ffff3affff3effff3dffff3cffff16ffff36ffff39ffff37ffff3bffff38ffff34ffff12ffff35ffff10ffff0effff2cffff2effff0bffff28ffff2bffff2dffff0affff29ffff2affff08ffff26ffff25ffff24ffff27ffff07ffffff14ffff17ffff15ffff11ffff18ffff13ffff32ffff0fffff0cffff30ffff0dffff2fffff,
  0x6ffffff1bffff1affff3bffff3fffff3effff3dffff17ffff37ffff3affff38ffff3cffff39ffff35ffff13ffff36ffff11ffff0fffff2dffff2fffff0cffff29ffff2cffff2effff0bffff2affff2bffff09ffff27ffff26ffff25ffff28ffff08ffffff15ffff18ffff16ffff12ffff19ffff33ffff10ffff30ffff31ffff0effff14ffff0affff07ffff0dffff,
  0xff1bffff3cffff40ffff3fffff3effff18ffff38ffff3bffff39ffff3dffff3affff36ffff14ffff37ffff12ffff10ffff2effff30ffff0dffff2affff2dffff2fffff0cffff2bffff2cffff0affff28ffff27ffff26ffff29ffff09ffffff16ffff19ffff17ffff13ffff1affff34ffff11ffff32ffff0fffff15ffff0bffff08ffff0effff07ffffff1cffff35ff,
  0xff41ffff40ffff3fffff19ffff39ffff3cffff3affff3effff3bffff37ffff15ffff38ffff13ffff11ffff2fffff31ffff0effff2bffff2effff30ffff0dffff2cffff2dffff0bffff29ffff28ffff27ffff2affff0affffff17ffff1affff18ffff14ffff1bffff35ffff12ffff33ffff10ffff0cffff09ffff0fffff08ffffff1dffff36ffff1cffff3dffff42ff,
  0xff40ffff1affff3affff3dffff3bffff3fffff3cffff38ffff16ffff39ffff14ffff12ffff30ffff32ffff0fffff2cffff2fffff31ffff0effff2dffff2effff0cffff2affff29ffff28ffff2bffff0bffffff18ffff1bffff19ffff15ffff1cffff36ffff13ffff34ffff11ffff0dffff0affff09ffffff1effff37ffff1dffff3effff00ffff42ffff41ffff33ff,
  0xff3bffff3effff3cffff40ffff3dffff39ffff17ffff3affff15ffff13ffff31ffff33ffff10ffff2dffff30ffff32ffff0fffff2effff2fffff0dffff2bffff2affff29ffff2cffff0cffffff19ffff1cffff1affff16ffff1dffff37ffff14ffff35ffff12ffff0effff0bffff0affffff1fffff1effff3fffff01ffff00ffff42ffff34ffff41ffff1bffff38ff,
  0xff3dffff41ffff3effff3affff18ffff3bffff16ffff14ffff32ffff34ffff11ffff2effff31ffff33ffff10ffff2fffff30ffff0effff2cffff2bffff2affff2dffff0dffffff1affff1dffff1bffff17ffff1effff38ffff15ffff36ffff13ffff0fffff0cffff0bffffff20ffff1fffff40ffff01ffff00ffff35ffff42ffff1cffff19ffff3cffff3fffff39ff,
  0xff3fffff3bffff19ffff3cffff17ffff15ffff33ffff35ffff12ffff2fffff32ffff34ffff11ffff30ffff31ffff0fffff2dffff2cffff2bffff2effff0effffff1bffff1effff1cffff18ffff1fffff39ffff16ffff37ffff14ffff10ffff0dffff0cffffff21ffff20ffff41ffff02ffff01ffff00ffff1dffff1affff3dffff40ffff3affff3effff42ffff36ff,
  0xff1affff3dffff18ffff16ffff34ffff36ffff13ffff30ffff33ffff35ffff12ffff31ffff32ffff10ffff2effff2dffff2cffff2fffff0fffffff1cffff1fffff1dffff19ffff20ffff3affff17ffff38ffff15ffff11ffff0effff0dffffff22ffff21ffff42ffff03ffff02ffff01ffff1effff3effff41ffff3bffff3fffff00ffff1bffff40ffff3cffff37ff,
  0xff19ffff17ffff35ffff37ffff14ffff31ffff34ffff36ffff13ffff32ffff33ffff11ffff2fffff2effff2dffff30ffff10ffffff1dffff20ffff1effff1affff21ffff3bffff18ffff39ffff16ffff12ffff0fffff0effffff23ffff22ffff00ffff04ffff03ffff02ffff1fffff3fffff42ffff40ffff01ffff3cffff41ffff3dffff38ffff1bffff3effff1cff,
  0xff36ffff38ffff15ffff32ffff35ffff37ffff14ffff33ffff34ffff12ffff30ffff2fffff2effff31ffff11ffffff1effff21ffff1fffff1bffff22ffff3cffff19ffff3affff17ffff13ffff10ffff0fffffff24ffff23ffff01ffff05ffff04ffff03ffff20ffff40ffff00ffff41ffff02ffff42ffff3effff39ffff1cffff3fffff1dffff1affff18ffff3dff,
  0xff16ffff33ffff36ffff38ffff15ffff34ffff35ffff13ffff31ffff30ffff2fffff32ffff12ffffff1fffff22ffff20ffff1cffff23ffff3dffff1affff3bffff18ffff14ffff11ffff10ffffff25ffff24ffff02ffff06ffff05ffff04ffff21ffff41ffff01ffff42ffff03ffff00ffff3fffff1dffff40ffff3affff1bffff19ffff3effff37ffff39ffff17ff,
  0xff37ffff39ffff16ffff35ffff36ffff14ffff32ffff31ffff30ffff33ffff13ffffff20ffff23ffff21ffff1dffff24ffff3effff1bffff3cffff19ffff15ffff12ffff11ffffff26ffff25ffff03ffff07ffff06ffff05ffff22ffff42ffff02ffff00ffff04ffff01ffff40ffff1effff41ffff1cffff1affff3fffff38ffff3affff18ffff17ffff34ffff3bff,
  0xff17ffff36ffff37ffff15ffff33ffff32ffff31ffff34ffff14ffffff21ffff24ffff22ffff1effff25ffff3fffff1cffff3dffff1affff16ffff13ffff12ffffff27ffff26ffff04ffff08ffff07ffff06ffff23ffff00ffff03ffff01ffff05ffff02ffff41ffff1fffff42ffff1dffff1bffff39ffff3bffff40ffff18ffff35ffff3cffff38ffff3affff19ff,
  0xff38ffff16ffff34ffff33ffff32ffff35ffff15ffffff22ffff25ffff23ffff1fffff26ffff40ffff1dffff3effff1bffff17ffff14ffff13ffffff28ffff27ffff05ffff09ffff08ffff07ffff24ffff01ffff04ffff02ffff06ffff03ffff42ffff20ffff00ffff1effff1cffff3affff3cffff19ffff36ffff3dffff39ffff3bffff1affff18ffff37ffff41ff,
  0xff35ffff34ffff33ffff36ffff16ffffff23ffff26ffff24ffff20ffff27ffff41ffff1effff3fffff1cffff18ffff15ffff14ffffff29ffff28ffff06ffff0affff09ffff08ffff25ffff02ffff05ffff03ffff07ffff04ffff00ffff21ffff01ffff1fffff1dffff3bffff3dffff1affff37ffff3affff3cffff3effff19ffff38ffff42ffff39ffff17ffff1bff,
  0xff34ffff37ffff17ffffff24ffff27ffff25ffff21ffff28ffff42ffff1fffff40ffff1dffff19ffff16ffff15ffffff2affff29ffff07ffff0bffff0affff09ffff26ffff03ffff06ffff04ffff08ffff05ffff01ffff22ffff02ffff20ffff1effff3cffff3effff1bffff38ffff3bffff3dffff1affff39ffff00ffff3affff18ffff1cffff36ffff35ffff3fff,
  0xff18ffffff25ffff28ffff26ffff22ffff29ffff00ffff20ffff41ffff1effff1affff17ffff16ffffff2bffff2affff08ffff0cffff0bffff0affff27ffff04ffff07ffff05ffff09ffff06ffff02ffff23ffff03ffff21ffff1fffff3dffff3fffff1cffff39ffff3cffff3effff1bffff3affff3bffff19ffff1dffff37ffff36ffff40ffff35ffff38ffff34ff]

private def degrees_CircularInsertionDegree47 : Array ℕ := #[47, 47, 47, 47, 47, 47, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47]

abbrev G := tableGraph 67 143 rows

private theorem table_checked : tableOK 67 143 3 47 1573 rows inverse_CircularInsertionDegree47 degrees_CircularInsertionDegree47 = true := by
  decide +kernel

theorem exact_index_and_degree :
    (∀ v, G.degree v ≤ 47) ∧ G.degree 0 = 47 ∧
    circularChromaticIndex G = (143 : ℝ)/3 := by
  have h := table_exact_of_ok table_checked 0 rfl
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2]
  norm_num

end CircularIndex.Deleted.Degree47
end

-- ===== from sc/lean/Conjectures/CircularInsertionDegree51.lean =====
section
/-! The labelled 73-vertex graph from the 3-block construction at parameter 12. -/

namespace CircularIndex.Deleted.Degree51

def rows : Array ℕ := #[
  0x37ff437d2b28310a2234251c0d071916ffffffffffffffffff036aff6d8f98524f92468c40863a83802e1f89137a10ffffffffffffffffff7673615e64677058ff5b4c499555003dff,
  0xff4983312e3713283a2b2216101f1cffffffffffffffff090c70ff7395065855984c92468c40898634258fff8019ffffffffffffffffff7c7967646a6d765eff61524f035b0043ffff,
  0x4f8937343dff2e4031281c192522ffffffffffffffffff15761279030f5e5b0652984c92468f8c3a2b95ff861fffffffffffffffffff827f6d6a70737c64ff6758550c610949ffffff,
  0x8f3d3a43ff3446372e221f2b28ffffffffffffffffff1b7c127f0c1864610f580652984c9592403103ff8c25ffffffffffffffffff888573707679826aff6d5e5b1567094fffffffff,
  0x434049ff3a4c3d342825312effffffffffffffffff2182ff85151e6a67185e0f580652039846370c00922bffffffffffffffffff8e8b79767c7f8870ff7364611b6d1255ffffffffff,
  0x464fff4052433a2e2b3734ffffffffffffffffff2788ff8b1b24706d1e64185e0f580c064c3d15009831ffffffffffffffffff94917f7c82858e76ff796a672173125bffffffffffff,
  0x55ff4658494034313d3affffffffffffffffff2d8eff91212a7673246a1e64185e150f52431b090637ffffffffffffffffff9a978582888b947cff7f706d2779ff61ffffffffffffff,
  0xff4c5e4f463a374340ffffffffffffffffff3394ff9727307c792a70246a1e641b18584921ff0f3dffffffffffffffff0208058b888e919a82ff8576732d7fff67ffffffffffffffff,
  0x5264554c403d4946ffffffffffffffffff399a02052d36827f30762a70246a211e5e4f27ff1843ffffffffffffffff0b110e918e94970888ff8b7c793385ff6dffffffffffffffffff,
  0x6a5b5246434f4cffffffffffffffffff3f080b0e333c8885367c30762a70272464552dff1e49ffffffffffffffffff1a1797949a05118e0291827f398b1473ffffffffffffffffffff,
  0x61584c495552ffffffffffffffffff4511141739428e8b3c82367c30762d2a6a5b33ff244fffffffffffffffffff201d059a080e1a940b9788853f910279ffffffffffffffffffffff,
  0x5e524f5b58ffffffffffffffffff4b1aff1d3f48949142883c82367c3330706139ff2a55ffffffffffffffffff26230e081117209a02058e8b45970b7fffffffffffffffffffffffff,
  0x5855615effffffffffffffffff5120ff23454e9a97488e42883c82393676673fff305bffffffffffffffffff2c2917111a1d26080b0e94914b051485ffffffffffffffffffffffffff,
  0x5b6764ffffffffffffffffff5726ff294b5408054e94488e42883f3c7c6d45ff3661ffffffffffffffffff322f1d1a20232c1114179a97510e028bffffffffffffffffffffffffffff,
  0x6d6affffffffffffffffff5d2cff2f515a110e549a4e94488e454282734bff3c67ffffffffffffffffff383523202629321a0b1d080557170291ffffffffffffffffffffffffffffff,
  0x70ffffffffffffffffff6332ff3557601a175a08549a4e944b48887951ff426dffffffffffffffffff3e3b29262c2f38201423110e5d1d0b97ffffffffffffffffffffffffffffffff,
  0xffffffffffffffffff6938ff3b5d66201d60115a08549a514e8e7f57ff4873ffffffffffffffffff44412f2c32353e260b291a1763231405ffffffffffffffffffffffffffffffffff,
  0xffffffffffffffff6f3eff41636c2623661a60115a08575494855dff4e79ffffffffffffffffff4a473532383b442cff2f201d6929140effffffffffffffffffffffffffffffffffff,
  0xffffffffffffff7544ff4769722c296c20661a60115d5a9a8b63ff547fffffffffffffffffff504d3b383e414a32ff3526236f2f0217ffffffffffffffffffffffffffffffffffffff,
  0xffffffffffff7b4aff4d6f78322f72266c20661a6360089169ff5a85ffffffffffffffffff5653413e44475038ff3b2c2975350b1dffffffffffffffffffffffffffffffffffffffff,
  0xffffffffff8150ff53757e3835782c72266c20696611976fff608bffffffffffffffffff5c5947444a4d563eff41322f7b3b1423ffffffffffffffffffffffffffffffffffffffffff,
  0xffffffff8756ff597b843e3b7e32782c72266f6c1a0575ff6691ffffffffffffffffff625f4d4a50535c44ff47383581410229ffffffffffffffffffffffffffffffffffffffffffff,
  0xffffff8d5cff5f818a444184387e32782c7572200e7b026c97ffffffffffffffffff686553505659624aff4d3e3b8747ff2fffffffffffffffffffffffffffffffffffffffffffffff,
  0xffff9362ff6587904a478a3e84387e327b782617810b7205ffffffffffffffffff6e6b59565c5f6850ff5344418d4dff35ffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff9968ff6b8d96504d90448a3e8438817e2c1d8714780effffffffffffffffff74715f5c62656e56ff594a479353ff3bffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x76eff7193045653964a90448a3e878432238d147e17ffffffffffffffffff7a776562686b745cff5f504d99590141ffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x740a77990d5c590450964a90448d8a382993ff841d14ffffffffffffffff807d6b686e717a62ff655653075f0147ffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x137d0716625f0d560450964a93903e2f99ff8a23ffffffffffffffffff8683716e74778068ff6b5c5910650a4dffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x83101c6865165c0d5604509996443507ff9029ffffffffffffffffff8c8977747a7d866eff71625f196b0a53ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x19226e6b1c62165c0d5607044a3b1001962fffffffffffffffffff928f7d7a80838c74ff7768651f711359ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x28747122681c62165c100d504119010435ffffffffffffffffff989583808689927aff7d6e6b2577135fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x7a77286e22681c62191656471fff0d3b0affffffffffffffff060389868c8f9880008374712b7dff65ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x7d2e74286e22681f1c5c4d25ff1641ffffffffffffffffff0f0c8f8c9295068609897a773183ff6bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x347a2e74286e252262532bff1c47ffffffffffffffffff1815959298030f8c098f807d37891271ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x80347a2e742b28685931ff224dffffffffffffffffff1e1b0398060c1892009586833d8f1277ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x3a80347a312e6e5f37ff2853ffffffffffffffffff24210c060f151e9809038c894395007dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x863a80373474653dff2e59ffffffffffffffffff2a27150f181b2406000c928f49030983ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x40863d3a7a6b43ff345fffffffffffffffffff302d1b181e212a0f091598954f0c1289ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x8c4340807149ff3a65ffffffffffffffffff3633211e24273018001b06035515128fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x494686774fff406bffffffffffffffffff3c3927242a2d361e09210f0c5b1bff95ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x4c8c7d55ff4671ffffffffffffffffff423f2d2a30333c24002718156121ff03ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x92835bff4c77ffffffffffffffffff484533303639422a122d1e1b6727000cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x8961ff527dffffffffffffffffff4e4b39363c3f4830123324216d2d0915ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x67ff5883ffffffffffffffffff54513f3c42454e36ff392a277333121bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff5e89ffffffffffffffffff5a574542484b543cff3f302d79391221ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x648fffffffffffffffffff605d4b484e515a42ff4536337f3f0027ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x95ffffffffffffffffff6663514e54576048ff4b3c398545092dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffff6c6957545a5d664eff51423f8b4bff33ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffff726f5d5a60636c54ff5748459151ff39ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffff787563606669725aff5d4e4b9757023fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffff7e7b69666c6f7860ff635451055d0b45ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffff84816f6c72757e66ff695a570e63ff4bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffff8a877572787b846cff6f605d17690251ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffff908d7b787e818a72ff7566631d6f0b57ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffff9693817e84879078ff7b6c692375145dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff049987848a8d967e0181726f297bff63ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xd078d8a90930484018778752f81ff69ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x10939096990d8a138d7e7b35870a6fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x9996040716900a9384813b8d1375ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x40d101c9613998a874193017bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x161922040a07908d47990181ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1f280d131096934d070a87ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2e160a1904995310138dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1c131f0d075919ff93ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xa2516105f1fff99ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2b1c1965250107ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x221f6b2b0110ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2571310a19ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x7737131fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x3d0125ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x12bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x31ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]

private def inverse_CircularInsertionDegree51 : Array ℕ := #[
  0xffff2affff04ffff27ffff2bffff25ffff1dffff23ffff21ffff20ffff45ffff1bffffff10ffff0fffff0affff2cffff2effff0bffff0cffff0effff0dffff07ffff09ffff03ffff29ffff28ffff06ffff05ffff26ffff46ffff24ffff01ffff22ffff48ffff3fffff42ffff1fffff44ffff43ffff3effff40ffff1effff3dffff3affff39ffff1cffff1affff3cffff41ffff3bffffff2fffff02,
  0xffff28ffff2cffff26ffff1effff24ffff22ffff21ffff46ffff1cffffff11ffff10ffff0bffff2dffff2fffff0cffff0dffff0fffff0effff08ffff0affff04ffff2affff29ffff07ffff06ffff27ffff47ffff25ffff02ffff23ffff00ffff40ffff43ffff20ffff45ffff44ffff3fffff41ffff1fffff3effff3bffff3affff1bffff3dffff42ffff3cffffff30ffff31ffff2bffff05ffff03,
  0xffff27ffff1fffff25ffff23ffff22ffff47ffff1dffffff12ffff11ffff0cffff2effff30ffff0dffff0effff10ffff0fffff09ffff0bffff05ffff2bffff2affff08ffff07ffff28ffff48ffff26ffff03ffff24ffff01ffff41ffff44ffff21ffff46ffff45ffff40ffff42ffff20ffff3fffff3cffff3bffff1cffff3effff3dffffff31ffff2fffff2cffff06ffff04ffff29ffff2dffff00,
  0xffff26ffff24ffff23ffff48ffff1effffff13ffff12ffff0dffff2fffff31ffff0effff0fffff11ffff10ffff0affff0cffff06ffff2cffff2bffff09ffff08ffff29ffff00ffff27ffff04ffff25ffff02ffff42ffff45ffff22ffff47ffff46ffff41ffff43ffff21ffff40ffff3dffff3cffff1dffff3fffff3effffff32ffff2dffff07ffff30ffff2affff2effff05ffff28ffff20ffff01,
  0xffff24ffff00ffff1fffffff14ffff13ffff0effff30ffff32ffff0fffff10ffff12ffff11ffff0bffff0dffff07ffff2dffff2cffff0affff09ffff2affff01ffff28ffff05ffff26ffff03ffff43ffff46ffff23ffff48ffff47ffff42ffff44ffff22ffff41ffff3effff3dffff1effff40ffff3fffffff33ffff2effff08ffff2bffff2fffff06ffff29ffff21ffff02ffff27ffff25ffff20,
  0xffff20ffffff15ffff14ffff0fffff31ffff33ffff10ffff11ffff13ffff12ffff0cffff0effff08ffff2effff2dffff0bffff0affff2bffff02ffff29ffff06ffff27ffff04ffff44ffff47ffff24ffff00ffff48ffff43ffff45ffff23ffff42ffff3fffff3effff1fffff41ffff40ffffff34ffff2fffff09ffff2cffff30ffff2affff22ffff07ffff28ffff26ffff03ffff25ffff01ffff21,
  0x16ffff15ffff10ffff32ffff34ffff11ffff12ffff14ffff13ffff0dffff0fffff09ffff2fffff2effff0cffff0bffff2cffff03ffff2affff07ffff28ffff05ffff45ffff48ffff25ffff01ffff00ffff44ffff46ffff24ffff43ffff40ffff3fffff20ffff42ffff41ffffff35ffff30ffff0affff2dffff31ffff2bffff23ffff29ffff27ffff04ffff26ffff02ffff22ffff21ffffffffffff,
  0x11ffff33ffff35ffff12ffff13ffff15ffff14ffff0effff10ffff0affff30ffff2fffff0dffff0cffff2dffff04ffff2bffff08ffff29ffff06ffff46ffff00ffff26ffff02ffff01ffff45ffff47ffff25ffff44ffff41ffff40ffff21ffff43ffff42ffffff36ffff31ffff0bffff2effff32ffff2cffff24ffff2affff28ffff27ffff03ffff05ffff22ffffffffffff17ffff16ffff18ffff,
  0x36ffff13ffff14ffff16ffff15ffff0fffff11ffff0bffff31ffff30ffff0effff0dffff2effff05ffff2cffff09ffff2affff07ffff47ffff01ffff27ffff03ffff02ffff46ffff48ffff26ffff45ffff42ffff41ffff22ffff44ffff43ffffff37ffff32ffff0cffff2fffff33ffff2dffff25ffff2bffff29ffff28ffff04ffff23ffffffffffff18ffff17ffff19ffff12ffff34ffff35ffff,
  0x15ffff17ffff16ffff10ffff12ffff0cffff32ffff31ffff0fffff0effff2fffff06ffff2dffff0affff2bffff08ffff48ffff02ffff28ffff04ffff03ffff47ffff00ffff27ffff46ffff43ffff42ffff23ffff45ffff44ffffff38ffff33ffff0dffff30ffff34ffff2effff26ffff2cffff2affff29ffff05ffff24ffffff19ffff18ffff0bffff13ffff35ffff36ffff37ffff14ffff11ffff,
  0x17ffff11ffff13ffff0dffff33ffff32ffff10ffff0fffff30ffff07ffff2effff0bffff2cffff09ffff00ffff03ffff29ffff05ffff04ffff48ffff01ffff28ffff47ffff44ffff43ffff24ffff46ffff45ffffff39ffff34ffff0effff31ffff35ffff2fffff27ffff2dffff2bffff2affff06ffff25ffffff1affff19ffff14ffff36ffff37ffff38ffff15ffff12ffff16ffff18ffff0cffff,
  0x14ffff0effff34ffff33ffff11ffff10ffff31ffff08ffff2fffff0cffff2dffff0affff01ffff04ffff2affff06ffff05ffff00ffff02ffff29ffff48ffff45ffff44ffff25ffff47ffff46ffffff3affff35ffff0fffff32ffff36ffff30ffff28ffff2effff2cffff2bffff07ffff26ffffff1bffff1affff15ffff37ffff39ffff16ffff09ffff17ffff19ffff0dffff18ffff12ffff13ffff,
  0x35ffff34ffff12ffff11ffff32ffff09ffff30ffff0dffff2effff0bffff02ffff05ffff2bffff07ffff06ffff01ffff03ffff2affff00ffff46ffff45ffff26ffff48ffff47ffffff3bffff36ffff10ffff33ffff37ffff31ffff29ffff2fffff2dffff2cffff08ffff27ffffff1cffff1bffff16ffff38ffff3affff17ffff18ffff1affff0effff19ffff13ffff14ffff15ffff0fffff0affff,
  0x13ffff12ffff33ffff0affff31ffff0effff2fffff0cffff03ffff06ffff2cffff08ffff07ffff02ffff04ffff2bffff01ffff47ffff46ffff27ffff00ffff48ffffff3cffff37ffff11ffff34ffff38ffff32ffff2affff30ffff2effff2dffff09ffff28ffffff1dffff1cffff17ffff39ffff3bffff18ffff19ffff1bffff1affff14ffff15ffff16ffff10ffff0bffff36ffff35ffff0fffff,
  0x34ffff0bffff32ffff0fffff30ffff0dffff04ffff07ffff2dffff09ffff08ffff03ffff05ffff2cffff02ffff48ffff47ffff28ffff01ffff00ffffff3dffff38ffff12ffff35ffff39ffff33ffff2bffff31ffff2fffff2effff0affff29ffffff1effff1dffff18ffff3affff3cffff19ffff1affff1cffff1bffff15ffff17ffff11ffff0cffff37ffff36ffff16ffff14ffff13ffff10ffff,
  0x33ffff10ffff31ffff0effff05ffff08ffff2effff0affff09ffff04ffff06ffff2dffff03ffff00ffff48ffff29ffff02ffff01ffffff3effff39ffff13ffff36ffff3affff34ffff2cffff32ffff30ffff2fffff0bffff2affffff1fffff1effff19ffff3bffff3dffff1affff1bffff1dffff1cffff16ffff18ffff12ffff38ffff37ffff17ffff15ffff14ffff11ffff35ffff0cffff0dffff,
  0x32ffff0fffff06ffff09ffff2fffff0bffff0affff05ffff07ffff2effff04ffff01ffff00ffff2affff03ffff02ffffff3fffff3affff14ffff37ffff3bffff35ffff2dffff33ffff31ffff30ffff0cffff2bffffff20ffff1fffff1affff3cffff3effff1bffff1cffff1effff1dffff17ffff19ffff13ffff39ffff38ffff16ffff15ffff12ffff36ffff0dffff18ffff34ffff11ffff0effff,
  0x7ffff0affff30ffff0cffff0bffff06ffff08ffff2fffff05ffff02ffff01ffff2bffff04ffff03ffffff40ffff3bffff15ffff38ffff3cffff36ffff2effff34ffff32ffff31ffff0dffff2cffffff21ffff20ffff1bffff3dffff3fffff1cffff1dffff1fffff1effff18ffff1affff14ffff3affff39ffff17ffff16ffff37ffff0effff13ffff35ffff12ffff0fffff33ffff10ffff09ffff,
  0x31ffff0dffff0cffff07ffff09ffff30ffff06ffff03ffff02ffff2cffff05ffff04ffffff41ffff3cffff16ffff39ffff3dffff37ffff2fffff35ffff33ffff32ffff0effff2dffffff22ffff21ffff1cffff3effff40ffff1dffff1effff20ffff1fffff19ffff1bffff15ffff3bffff3affff18ffff17ffff38ffff0fffff36ffff13ffff10ffff34ffff11ffff0affff08ffff0bffff14ffff,
  0xdffff08ffff0affff31ffff07ffff04ffff03ffff2dffff06ffff05ffffff42ffff3dffff17ffff3affff3effff38ffff30ffff36ffff34ffff33ffff0fffff2effffff23ffff22ffff1dffff3fffff41ffff1effff1fffff21ffff20ffff1affff1cffff16ffff3cffff3bffff19ffff18ffff39ffff10ffff37ffff14ffff35ffff12ffff11ffff09ffff0cffff15ffff32ffff0effff0bffff,
  0xbffff32ffff08ffff05ffff04ffff2effff07ffff06ffffff43ffff3effff18ffff3bffff3fffff39ffff31ffff37ffff35ffff34ffff10ffff2fffffff24ffff23ffff1effff40ffff42ffff1fffff20ffff22ffff21ffff1bffff1dffff17ffff3dffff3cffff1affff19ffff3affff11ffff38ffff15ffff36ffff13ffff0affff0dffff16ffff33ffff0fffff0cffff0effff09ffff12ffff,
  0x9ffff06ffff05ffff2fffff08ffff07ffffff44ffff3fffff19ffff3cffff40ffff3affff32ffff38ffff36ffff35ffff11ffff30ffffff25ffff24ffff1fffff41ffff43ffff20ffff21ffff23ffff22ffff1cffff1effff18ffff3effff3dffff1bffff1affff3bffff12ffff39ffff16ffff37ffff14ffff0bffff0effff34ffff10ffff0dffff0fffff0affff13ffff0cffff33ffff17ffff,
  0x6ffff30ffff09ffff08ffffff45ffff40ffff1affff3dffff41ffff3bffff33ffff39ffff37ffff36ffff12ffff31ffffff26ffff25ffff20ffff42ffff44ffff21ffff22ffff24ffff23ffff1dffff1fffff19ffff3fffff3effff1cffff1bffff3cffff13ffff3affff17ffff38ffff15ffff0cffff0fffff35ffff11ffff10ffff0bffff14ffff0dffff34ffff0effff0affff07ffff32ffff,
  0xaffff09ffffff46ffff41ffff1bffff3effff42ffff3cffff34ffff3affff38ffff37ffff13ffff32ffffff27ffff26ffff21ffff43ffff45ffff22ffff23ffff25ffff24ffff1effff20ffff1affff40ffff3fffff1dffff1cffff3dffff14ffff3bffff18ffff39ffff16ffff0dffff10ffff36ffff12ffff11ffff0cffff0effff35ffff0fffff0bffff08ffff33ffff07ffff31ffff15ffff,
  0xff47ffff42ffff1cffff3fffff43ffff3dffff35ffff3bffff39ffff38ffff14ffff33ffffff28ffff27ffff22ffff44ffff46ffff23ffff24ffff26ffff25ffff1fffff21ffff1bffff41ffff40ffff1effff1dffff3effff15ffff3cffff19ffff3affff17ffff0effff11ffff37ffff13ffff12ffff0dffff0fffff36ffff0cffff09ffff34ffff08ffff32ffff10ffff0bffff0affff07ffff,
  0xff1dffff40ffff44ffff3effff36ffff3cffff3affff39ffff15ffff34ffffff29ffff28ffff23ffff45ffff47ffff24ffff25ffff27ffff26ffff20ffff22ffff1cffff42ffff41ffff1fffff1effff3fffff16ffff3dffff1affff3bffff18ffff0fffff12ffff38ffff14ffff13ffff0effff10ffff37ffff0dffff0affff09ffff33ffff35ffff0cffff0bffff08ffffff48ffff43ffff1bff,
  0xff45ffff3fffff37ffff3dffff3bffff3affff16ffff35ffffff2affff29ffff24ffff46ffff48ffff25ffff26ffff28ffff27ffff21ffff23ffff1dffff43ffff42ffff20ffff1fffff40ffff17ffff3effff1bffff3cffff19ffff10ffff13ffff39ffff15ffff14ffff0fffff11ffff38ffff0effff0bffff0affff34ffff0dffff0cffff33ffffff00ffff44ffff47ffff1effff41ffff1cff,
  0xff38ffff3effff3cffff3bffff17ffff36ffffff2bffff2affff25ffff47ffff00ffff26ffff27ffff29ffff28ffff22ffff24ffff1effff44ffff43ffff21ffff20ffff41ffff18ffff3fffff1cffff3dffff1affff11ffff14ffff3affff16ffff15ffff10ffff12ffff39ffff0fffff0cffff0bffff35ffff0effff0dffffff01ffff45ffff48ffff1fffff42ffff1dffff46ffff40ffff19ff,
  0xff3dffff3cffff18ffff37ffffff2cffff2bffff26ffff48ffff01ffff27ffff28ffff2affff29ffff23ffff25ffff1fffff45ffff44ffff22ffff21ffff42ffff19ffff40ffff1dffff3effff1bffff12ffff15ffff3bffff17ffff16ffff11ffff13ffff3affff10ffff0dffff0cffff36ffff0fffff0effffff02ffff46ffff20ffff43ffff00ffff47ffff41ffff1effff39ffff3fffff1aff,
  0xff19ffff38ffffff2dffff2cffff27ffff00ffff02ffff28ffff29ffff2bffff2affff24ffff26ffff20ffff46ffff45ffff23ffff22ffff43ffff1affff41ffff1effff3fffff1cffff13ffff16ffff3cffff18ffff17ffff12ffff14ffff3bffff11ffff0effff0dffff37ffff10ffff0fffffff03ffff47ffff21ffff44ffff48ffff42ffff1fffff3affff40ffff1bffff3effff3dffff39ff,
  0xffff2effff2dffff28ffff01ffff03ffff29ffff2affff2cffff2bffff25ffff27ffff21ffff47ffff46ffff24ffff23ffff44ffff1bffff42ffff1fffff40ffff1dffff14ffff17ffff3dffff19ffff18ffff13ffff15ffff3cffff12ffff0fffff0effff38ffff11ffff10ffffff04ffff48ffff22ffff45ffff00ffff43ffff3bffff41ffff20ffff3fffff3effff1cffff1affff39ffff3aff,
  0xffff29ffff02ffff04ffff2affff2bffff2dffff2cffff26ffff28ffff22ffff48ffff47ffff25ffff24ffff45ffff1cffff43ffff20ffff41ffff1effff15ffff18ffff3effff1affff19ffff14ffff16ffff3dffff13ffff10ffff0fffff39ffff12ffff11ffffff05ffff00ffff23ffff46ffff01ffff44ffff3cffff42ffff40ffff3fffff1dffff1bffff3affff38ffffff2fffff2effff27,
  0xffff05ffff2bffff2cffff2effff2dffff27ffff29ffff23ffff00ffff48ffff26ffff25ffff46ffff1dffff44ffff21ffff42ffff1fffff16ffff19ffff3fffff1bffff1affff15ffff17ffff3effff14ffff11ffff10ffff3affff13ffff12ffffff06ffff01ffff24ffff47ffff02ffff45ffff3dffff43ffff41ffff40ffff1cffff3bffff1effffff30ffff2fffff28ffff2affff03ffff04,
  0xffff2dffff2fffff2effff28ffff2affff24ffff01ffff00ffff27ffff26ffff47ffff1effff45ffff22ffff43ffff20ffff17ffff1affff40ffff1cffff1bffff16ffff18ffff3fffff15ffff12ffff11ffff3bffff14ffff13ffffff07ffff02ffff25ffff48ffff03ffff46ffff3effff44ffff42ffff41ffff1dffff3cffffff31ffff30ffff23ffff2bffff04ffff29ffff06ffff2cffff05,
  0xffff2fffff29ffff2bffff25ffff02ffff01ffff28ffff27ffff48ffff1fffff46ffff23ffff44ffff21ffff18ffff1bffff41ffff1dffff1cffff17ffff19ffff40ffff16ffff13ffff12ffff3cffff15ffff14ffffff08ffff03ffff26ffff00ffff04ffff47ffff3fffff45ffff43ffff42ffff1effff3dffffff32ffff31ffff2cffff05ffff24ffff07ffff2dffff06ffff2effff30ffff2a,
  0xffff2cffff26ffff03ffff02ffff29ffff28ffff00ffff20ffff47ffff24ffff45ffff22ffff19ffff1cffff42ffff1effff1dffff18ffff1affff41ffff17ffff14ffff13ffff3dffff16ffff15ffffff09ffff04ffff27ffff01ffff05ffff48ffff40ffff46ffff44ffff43ffff1fffff3effffff33ffff32ffff2dffff06ffff08ffff2effff21ffff2fffff31ffff2bffff30ffff2affff25,
  0xffff04ffff03ffff2affff29ffff01ffff21ffff48ffff25ffff46ffff23ffff1affff1dffff43ffff1fffff1effff19ffff1bffff42ffff18ffff15ffff14ffff3effff17ffff16ffffff0affff05ffff28ffff02ffff06ffff00ffff41ffff47ffff45ffff44ffff20ffff3fffffff34ffff33ffff2effff07ffff09ffff2fffff30ffff32ffff22ffff31ffff2bffff26ffff2dffff27ffff2c,
  0xffff2bffff2affff02ffff22ffff00ffff26ffff47ffff24ffff1bffff1effff44ffff20ffff1fffff1affff1cffff43ffff19ffff16ffff15ffff3fffff18ffff17ffffff0bffff06ffff29ffff03ffff07ffff01ffff42ffff48ffff46ffff45ffff21ffff40ffffff35ffff34ffff2fffff08ffff0affff30ffff31ffff33ffff32ffff2cffff27ffff2effff28ffff2dffff05ffff04ffff23,
  0xffff03ffff23ffff01ffff27ffff48ffff25ffff1cffff1fffff45ffff21ffff20ffff1bffff1dffff44ffff1affff17ffff16ffff40ffff19ffff18ffffff0cffff07ffff2affff04ffff08ffff02ffff43ffff00ffff47ffff46ffff22ffff41ffffff36ffff35ffff30ffff09ffff0bffff31ffff32ffff34ffff33ffff2dffff2fffff29ffff28ffff06ffff05ffff24ffff2cffff2bffff2e,
  0xffff02ffff28ffff00ffff26ffff1dffff20ffff46ffff22ffff21ffff1cffff1effff45ffff1bffff18ffff17ffff41ffff1affff19ffffff0dffff08ffff2bffff05ffff09ffff03ffff44ffff01ffff48ffff47ffff23ffff42ffffff37ffff36ffff31ffff0affff0cffff32ffff33ffff35ffff34ffff2effff30ffff2affff07ffff06ffff25ffff2dffff2cffff2fffff04ffff24ffff1f,
  0xffff01ffff27ffff1effff21ffff47ffff23ffff22ffff1dffff1fffff46ffff1cffff19ffff18ffff42ffff1bffff1affffff0effff09ffff2cffff06ffff0affff04ffff45ffff02ffff00ffff48ffff24ffff43ffffff38ffff37ffff32ffff0bffff0dffff33ffff34ffff36ffff35ffff2fffff31ffff2bffff08ffff07ffff2effff2dffff26ffff05ffff25ffff20ffff03ffff29ffff30,
  0xffff1fffff22ffff48ffff24ffff23ffff1effff20ffff47ffff1dffff1affff19ffff43ffff1cffff1bffffff0fffff0affff2dffff07ffff0bffff05ffff46ffff03ffff01ffff00ffff25ffff44ffffff39ffff38ffff33ffff0cffff0effff34ffff35ffff37ffff36ffff30ffff32ffff2cffff09ffff08ffff2fffff2effff06ffff26ffff31ffff04ffff2affff21ffff02ffff28ffff2b,
  0xffff00ffff25ffff24ffff1fffff21ffff48ffff1effff1bffff1affff44ffff1dffff1cffffff10ffff0bffff2effff08ffff0cffff06ffff47ffff04ffff02ffff01ffff26ffff45ffffff3affff39ffff34ffff0dffff0fffff35ffff36ffff38ffff37ffff31ffff33ffff2dffff0affff09ffff30ffff2fffff07ffff27ffff05ffff2bffff32ffff03ffff29ffff2cffff20ffff23ffff22,
  0xffff25ffff20ffff22ffff00ffff1fffff1cffff1bffff45ffff1effff1dffffff11ffff0cffff2fffff09ffff0dffff07ffff48ffff05ffff03ffff02ffff27ffff46ffffff3bffff3affff35ffff0effff10ffff36ffff37ffff39ffff38ffff32ffff34ffff2effff0bffff0affff31ffff30ffff08ffff28ffff06ffff2cffff04ffff2affff2dffff21ffff24ffff23ffff01ffff26ffff29,
  0xffff23ffff01ffff20ffff1dffff1cffff46ffff1fffff1effffff12ffff0dffff30ffff0affff0effff08ffff00ffff06ffff04ffff03ffff28ffff47ffffff3cffff3bffff36ffff0fffff11ffff37ffff38ffff3affff39ffff33ffff35ffff2fffff0cffff0bffff32ffff31ffff09ffff29ffff07ffff2dffff05ffff2bffff22ffff25ffff2effff02ffff27ffff2affff26ffff21ffff24,
  0xffff21ffff1effff1dffff47ffff20ffff1fffffff13ffff0effff31ffff0bffff0fffff09ffff01ffff07ffff05ffff04ffff29ffff48ffffff3dffff3cffff37ffff10ffff12ffff38ffff39ffff3bffff3affff34ffff36ffff30ffff0dffff0cffff33ffff32ffff0affff2affff08ffff2effff06ffff2cffff23ffff26ffff03ffff28ffff2bffff27ffff22ffff25ffff24ffff02ffff2f,
  0xffff1effff48ffff21ffff20ffffff14ffff0fffff32ffff0cffff10ffff0affff02ffff08ffff06ffff05ffff2affff00ffffff3effff3dffff38ffff11ffff13ffff39ffff3affff3cffff3bffff35ffff37ffff31ffff0effff0dffff34ffff33ffff0bffff2bffff09ffff2fffff07ffff2dffff24ffff27ffff04ffff29ffff28ffff23ffff2cffff25ffff03ffff30ffff22ffff1fffff26,
  0xffff22ffff21ffffff15ffff10ffff33ffff0dffff11ffff0bffff03ffff09ffff07ffff06ffff2bffff01ffffff3fffff3effff39ffff12ffff14ffff3affff3bffff3dffff3cffff36ffff38ffff32ffff0fffff0effff35ffff34ffff0cffff2cffff0affff30ffff08ffff2effff25ffff28ffff05ffff2affff29ffff24ffff26ffff04ffff02ffff23ffff20ffff27ffff1fffff00ffff2d,
  0xffffff16ffff11ffff34ffff0effff12ffff0cffff04ffff0affff08ffff07ffff2cffff02ffffff40ffff3fffff3affff13ffff15ffff3bffff3cffff3effff3dffff37ffff39ffff33ffff10ffff0fffff36ffff35ffff0dffff2dffff0bffff31ffff09ffff2fffff26ffff29ffff06ffff2bffff2affff25ffff27ffff05ffff24ffff21ffff03ffff20ffff01ffff2effff23ffff22ffff28,
  0x12ffff35ffff0fffff13ffff0dffff05ffff0bffff09ffff08ffff2dffff03ffffff41ffff40ffff3bffff14ffff16ffff3cffff3dffff3fffff3effff38ffff3affff34ffff11ffff10ffff37ffff36ffff0effff2effff0cffff32ffff0affff30ffff27ffff2affff07ffff2cffff2bffff26ffff28ffff06ffff25ffff22ffff21ffff02ffff29ffff24ffff23ffff01ffffff17ffff33ffff,
  0x10ffff14ffff0effff06ffff0cffff0affff09ffff2effff04ffffff42ffff41ffff3cffff15ffff17ffff3dffff3effff40ffff3fffff39ffff3bffff35ffff12ffff11ffff38ffff37ffff0fffff2fffff0dffff33ffff0bffff31ffff28ffff2bffff08ffff2dffff2cffff27ffff29ffff07ffff26ffff23ffff22ffff03ffff25ffff24ffff2affffff18ffff34ffff13ffff36ffff16ffff,
  0xfffff07ffff0dffff0bffff0affff2fffff05ffffff43ffff42ffff3dffff16ffff18ffff3effff3fffff41ffff40ffff3affff3cffff36ffff13ffff12ffff39ffff38ffff10ffff30ffff0effff34ffff0cffff32ffff29ffff2cffff09ffff2effff2dffff28ffff2affff08ffff27ffff24ffff23ffff04ffff26ffff25ffffff19ffff1affff14ffff37ffff17ffff11ffff15ffff31ffff,
  0xeffff0cffff0bffff30ffff06ffffff44ffff43ffff3effff17ffff19ffff3fffff40ffff42ffff41ffff3bffff3dffff37ffff14ffff13ffff3affff39ffff11ffff31ffff0fffff35ffff0dffff33ffff2affff2dffff0affff2fffff2effff29ffff2bffff09ffff28ffff25ffff24ffff05ffff27ffff26ffffff1affff15ffff38ffff18ffff12ffff16ffff32ffff10ffff08ffff36ffff,
  0xcffff31ffff07ffffff45ffff44ffff3fffff18ffff1affff40ffff41ffff43ffff42ffff3cffff3effff38ffff15ffff14ffff3bffff3affff12ffff32ffff10ffff36ffff0effff34ffff2bffff2effff0bffff30ffff2fffff2affff2cffff0affff29ffff26ffff25ffff06ffff28ffff27ffffff1bffff16ffff39ffff13ffff17ffff19ffff11ffff09ffff37ffff0fffff0dffff08ffff,
  0x8ffffff46ffff45ffff40ffff19ffff1bffff41ffff42ffff44ffff43ffff3dffff3fffff39ffff16ffff15ffff3cffff3bffff13ffff33ffff11ffff37ffff0fffff35ffff2cffff2fffff0cffff31ffff30ffff2bffff2dffff0bffff2affff27ffff26ffff07ffff29ffff28ffffff1cffff17ffff3affff14ffff18ffff12ffff0affff38ffff10ffff0effff09ffff0dffff32ffff34ffff,
  0xff46ffff41ffff1affff1cffff42ffff43ffff45ffff44ffff3effff40ffff3affff17ffff16ffff3dffff3cffff14ffff34ffff12ffff38ffff10ffff36ffff2dffff30ffff0dffff32ffff31ffff2cffff2effff0cffff2bffff28ffff27ffff08ffff2affff29ffffff1dffff18ffff3bffff15ffff19ffff13ffff0bffff11ffff0fffff0affff0effff33ffff35ffff09ffffff47ffff3fff,
  0xff1bffff1dffff43ffff44ffff46ffff45ffff3fffff41ffff3bffff18ffff17ffff3effff3dffff15ffff35ffff13ffff39ffff11ffff37ffff2effff31ffff0effff33ffff32ffff2dffff2fffff0dffff2cffff29ffff28ffff09ffff2bffff2affffff1effff19ffff3cffff16ffff1affff14ffff0cffff12ffff10ffff0fffff34ffff36ffff0affffff48ffff1fffff47ffff42ffff40ff,
  0xff44ffff45ffff47ffff46ffff40ffff42ffff3cffff19ffff18ffff3fffff3effff16ffff36ffff14ffff3affff12ffff38ffff2fffff32ffff0fffff34ffff33ffff2effff30ffff0effff2dffff2affff29ffff0affff2cffff2bffffff1fffff1affff3dffff17ffff1bffff15ffff0dffff13ffff11ffff10ffff35ffff0bffffff00ffff41ffff48ffff43ffff3bffff1cffff1effff1dff,
  0xff48ffff47ffff41ffff43ffff3dffff1affff19ffff40ffff3fffff17ffff37ffff15ffff3bffff13ffff39ffff30ffff33ffff10ffff35ffff34ffff2fffff31ffff0fffff2effff2bffff2affff0bffff2dffff2cffffff20ffff1bffff3effff18ffff1cffff16ffff0effff14ffff12ffff11ffff36ffff0cffffff01ffff00ffff44ffff3cffff1dffff1fffff42ffff45ffff46ffff1eff,
  0xff42ffff44ffff3effff1bffff1affff41ffff40ffff18ffff38ffff16ffff3cffff14ffff3affff31ffff34ffff11ffff36ffff35ffff30ffff32ffff10ffff2fffff2cffff2bffff0cffff2effff2dffffff21ffff1cffff3fffff19ffff1dffff17ffff0fffff15ffff13ffff12ffff37ffff0dffffff02ffff01ffff45ffff1effff20ffff43ffff46ffff47ffff39ffff00ffff48ffff3dff,
  0xff3fffff1cffff1bffff42ffff41ffff19ffff39ffff17ffff3dffff15ffff3bffff32ffff35ffff12ffff37ffff36ffff31ffff33ffff11ffff30ffff2dffff2cffff0dffff2fffff2effffff22ffff1dffff40ffff1affff1effff18ffff10ffff16ffff14ffff13ffff38ffff0effffff03ffff02ffff46ffff1fffff21ffff47ffff48ffff3affff01ffff00ffff44ffff43ffff45ffff3eff,
  0xff1cffff43ffff42ffff1affff3affff18ffff3effff16ffff3cffff33ffff36ffff13ffff38ffff37ffff32ffff34ffff12ffff31ffff2effff2dffff0effff30ffff2fffffff23ffff1effff41ffff1bffff1fffff19ffff11ffff17ffff15ffff14ffff39ffff0fffffff04ffff03ffff47ffff20ffff22ffff48ffff00ffff02ffff01ffff45ffff44ffff46ffff3fffff40ffff1dffff3bff,
  0xff43ffff1bffff3bffff19ffff3fffff17ffff3dffff34ffff37ffff14ffff39ffff38ffff33ffff35ffff13ffff32ffff2fffff2effff0fffff31ffff30ffffff24ffff1fffff42ffff1cffff20ffff1affff12ffff18ffff16ffff15ffff3affff10ffffff05ffff04ffff48ffff21ffff23ffff00ffff01ffff03ffff02ffff45ffff47ffff40ffff41ffff1effff46ffff1dffff44ffff3cff,
  0xff3cffff1affff40ffff18ffff3effff35ffff38ffff15ffff3affff39ffff34ffff36ffff14ffff33ffff30ffff2fffff10ffff32ffff31ffffff25ffff20ffff43ffff1dffff21ffff1bffff13ffff19ffff17ffff16ffff3bffff11ffffff06ffff05ffff00ffff22ffff24ffff01ffff02ffff04ffff03ffff46ffff48ffff42ffff1fffff47ffff1effff45ffff3dffff44ffff1cffff37ff,
  0xff41ffff19ffff3fffff36ffff39ffff16ffff3bffff3affff35ffff37ffff15ffff34ffff31ffff30ffff11ffff33ffff32ffffff26ffff21ffff44ffff1effff22ffff1cffff14ffff1affff18ffff17ffff3cffff12ffffff07ffff06ffff01ffff23ffff25ffff02ffff03ffff05ffff04ffff47ffff00ffff43ffff20ffff1fffff46ffff3effff45ffff1dffff48ffff3dffff1bffff38ff,
  0xff40ffff37ffff3affff17ffff3cffff3bffff36ffff38ffff16ffff35ffff32ffff31ffff12ffff34ffff33ffffff27ffff22ffff45ffff1fffff23ffff1dffff15ffff1bffff19ffff18ffff3dffff13ffffff08ffff07ffff02ffff24ffff26ffff03ffff04ffff06ffff05ffff48ffff01ffff44ffff21ffff20ffff47ffff46ffff1effff39ffff3effff1cffff00ffff42ffff1affff43ff,
  0xff3bffff18ffff3dffff3cffff37ffff39ffff17ffff36ffff33ffff32ffff13ffff35ffff34ffffff28ffff23ffff46ffff20ffff24ffff1effff16ffff1cffff1affff19ffff3effff14ffffff09ffff08ffff03ffff25ffff27ffff04ffff05ffff07ffff06ffff00ffff02ffff45ffff22ffff21ffff48ffff47ffff1fffff3fffff1dffff01ffff43ffff1bffff3affff41ffff38ffff44ff,
  0xff3effff3dffff38ffff3affff18ffff37ffff34ffff33ffff14ffff36ffff35ffffff29ffff24ffff47ffff21ffff25ffff1fffff17ffff1dffff1bffff1affff3fffff15ffffff0affff09ffff04ffff26ffff28ffff05ffff06ffff08ffff07ffff01ffff03ffff46ffff23ffff22ffff00ffff48ffff20ffff40ffff1effff44ffff1cffff3bffff42ffff39ffff45ffff3cffff19ffff41ff,
  0xff39ffff3bffff19ffff38ffff35ffff34ffff15ffff37ffff36ffffff2affff25ffff48ffff22ffff26ffff20ffff18ffff1effff1cffff1bffff40ffff16ffffff0bffff0affff05ffff27ffff29ffff06ffff07ffff09ffff08ffff02ffff04ffff47ffff24ffff23ffff01ffff00ffff21ffff41ffff1fffff45ffff1dffff43ffff3affff46ffff3dffff1affff3cffff3fffff3effff42ff,
  0xff1affff39ffff36ffff35ffff16ffff38ffff37ffffff2bffff26ffff00ffff23ffff27ffff21ffff19ffff1fffff1dffff1cffff41ffff17ffffff0cffff0bffff06ffff28ffff2affff07ffff08ffff0affff09ffff03ffff05ffff48ffff25ffff24ffff02ffff01ffff22ffff42ffff20ffff46ffff1effff44ffff3bffff3effff1bffff3dffff40ffff3fffff43ffff3affff3cffff47ff,
  0xff37ffff36ffff17ffff39ffff38ffffff2cffff27ffff01ffff24ffff28ffff22ffff1affff20ffff1effff1dffff42ffff18ffffff0dffff0cffff07ffff29ffff2bffff08ffff09ffff0bffff0affff04ffff06ffff00ffff26ffff25ffff03ffff02ffff23ffff43ffff21ffff47ffff1fffff45ffff3cffff3fffff1cffff41ffff40ffff44ffff3bffff3dffff3effff1bffff3affff48ff,
  0xff18ffff3affff39ffffff2dffff28ffff02ffff25ffff29ffff23ffff1bffff21ffff1fffff1effff43ffff19ffffff0effff0dffff08ffff2affff2cffff09ffff0affff0cffff0bffff05ffff07ffff01ffff27ffff26ffff04ffff03ffff24ffff44ffff22ffff48ffff20ffff46ffff3dffff40ffff1dffff42ffff41ffff3cffff3effff3fffff1cffff3bffff1affff38ffff37ffff45ff,
  0xff3affffff2effff29ffff03ffff26ffff2affff24ffff1cffff22ffff20ffff1fffff44ffff1affffff0fffff0effff09ffff2bffff2dffff0affff0bffff0dffff0cffff06ffff08ffff02ffff28ffff27ffff05ffff04ffff25ffff45ffff23ffff00ffff21ffff47ffff3effff41ffff1effff43ffff42ffff3dffff3fffff1dffff3cffff1bffff39ffff38ffff40ffff19ffff3bffff46ff]

private def degrees_CircularInsertionDegree51 : Array ℕ := #[51, 51, 51, 51, 51, 51, 50, 50, 50, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]

abbrev G := tableGraph 73 155 rows

private theorem table_checked : tableOK 73 155 3 51 1860 rows inverse_CircularInsertionDegree51 degrees_CircularInsertionDegree51 = true := by
  decide +kernel

theorem exact_index_and_degree :
    (∀ v, G.degree v ≤ 51) ∧ G.degree 0 = 51 ∧
    circularChromaticIndex G = (155 : ℝ)/3 := by
  have h := table_exact_of_ok table_checked 0 rfl
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2]
  norm_num

end CircularIndex.Deleted.Degree51
end

-- ===== from sc/lean/Conjectures/CircularInsertionDegree55.lean =====
section
/-! The labelled 79-vertex graph from the 3-block construction at parameter 13. -/

namespace CircularIndex.Deleted.Degree55

def rows : Array ℕ := #[
  0x40495237863a220a25ff2e1f2b0710161c0dffffffffffffffffff7fffa1736a030092989b5895439e3d3428ff318c8f191389ffffffffffffffffff7c82766d61796770ff5bff4c5ea44f645546ff,
  0x4f583d8c4028ff2bff34253110191c2216ffffffffffffffffff85ff0379700c09989ea15e9b49a4433a2e003792951f138fffffffffffffffffff82887c73677f6d76ff61ff526406556a5b4cffff,
  0x5e4392462eff31ff3a2b37191f22281cffffffffffffffffff8b000c7f7615129ea40364a14f06494034093d989b25ff95ffffffffffffffffff888e82796d85737cff67ff586a0f5b706152ffffff,
  0x49984c34ff37ff40313d1f25282e22ffffffffffffffffff911215857c1b09a4060c6a03550f4f463a00439ea12bff9bffffffffffffffffff8e94887f738b7982ff6dff5e701861766758ffffffff,
  0x9e523aff3dff463743252b2e3428ffffffffffffffffff97ff1b8b822112060f15700c5b18554c400949a4033100a1ffffffffffffffffff949a8e8579917f88ff73ff64761e677c6d5effffffffff,
  0x5840ff43ff4c3d492b31343a2effffffffffffffffff9dff21918827090f181b7615611e5b5246124f060c370003ffffffffffffffffff9aa0948b7f97858eff79ff6a7c246d827364ffffffffffff,
  0x46ff49ff52434f31373a4034ffffffffffffffffffa3ff27978e2d12181e217c1b672461584c09550f153dff0cffffffffffffffffffa0a69a91859d8b94ff7fff70822a7388796affffffffffffff,
  0xff4fff584955373d40463affffffffffffffffff05022d9d9433ff1e242782216d2a675e52125b181b43ff15ffffffffffffffffffa608a0978ba3919aff85ff768830798e7f70ffffffffffffffff,
  0x55ff5e4f5b3d43464c40ffffffffffffffffff0e0b33a39a39ff242a2d882773306d6458ff611e2149ff1bffffffffffffffffff0811a69d910597a0ff8b027c8e367f948576ffffffffffffffffff,
  0xff64556143494c5246ffffffffffffffffff170b3905a03fff2a30338e2d7936736a5eff6724274fff21ffffffffffffffffff111a08a3970e9da614910282943c859a8b7cffffffffffffffffffff,
  0x6a5b67494f52584cffffffffffffffffff1dff3f0ea6450230363994337f3c797064ff6d2a2d55ff27ffffffffffffffffff1a2011059d17a30814970b889a428ba09182ffffffffffffffffffffff,
  0x616d4f55585e52ffffffffffffffffff23ff4517084b02363c3f9a3985427f766aff7330335bff2dffffffffffffffffff20261a0ea31d0511149d0b8ea04891a69788ffffffffffffffffffffffff,
  0x73555b5e6458ffffffffffffffffff29ff4b1d11510b3c4245a03f8b48857c70ff79363961ff33ffffffffffffffffff262c201705230e1a14a30294a64e97089d8effffffffffffffffffffffffff,
  0x5b61646a5effffffffffffffffff2fff51231a571442484ba645914e8b8276ff7f3c3f67ff39ffffffffffffffffff2c32261d0e2917200b05029a08549d11a394ffffffffffffffffffffffffffff,
  0x676a7064ffffffffffffffffff35ff5729205d14484e51084b975491887cff8542456dff3fffffffffffffffffff32382c23172f1d260b0e02a0115aa31a059affffffffffffffffffffffffffffff,
  0x70766affffffffffffffffff3bff5d2f2663144e545711519d5a978e82ff8b484b73ff45ffffffffffffffffff383e32291d35232c0b1702a61a6005200ea0ffffffffffffffffffffffffffffffff,
  0x7c70ffffffffffffffffff41ff63352c69ff545a5d1a57a3609d9488ff914e5179ff4bffffffffffffffffff3e44382f233b29320b1d140820660e2617a6ffffffffffffffffffffffffffffffffff,
  0x76ffffffffffffffffff47ff693b326fff5a6063205d0566a39a8eff9754577fff51ffffffffffffffffff444a3e3529412f380b231411266c172c1d08ffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffff4dff6f413875ff60666926630e6c05a094ff9d5a5d85ff57ffffffffffffffffff4a50443b2f47353e1429021a2c721d322311ffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffff53ff75473e7bff666c6f2c6917720ea69a02a360638bff5dffffffffffffffffff50564a41354d3b44ff2fff2032782338291affffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffff59ff7b4d4481ff6c7275326f1d781708a00b05666991ff63ffffffffffffffffff565c50473b53414aff35ff26387e293e2f20ffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffff5fff81534a87ff72787b3875237e1d11a60b0e6c6f97ff69ffffffffffffffffff5c62564d41594750ff3bff2c3e842f443526ffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffff65ff8759508dff787e813e7b2984231a080b1772759dff6fffffffffffffffffff62685c53475f4d56ff41ff32448a354a3b2cffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffff6bff8d5f5693ff7e848744812f8a292011141d787ba3ff75ffffffffffffffffff686e62594d65535cff47ff384a903b504132ffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffff71ff93655c99ff848a8d4a8735902f261a02237e8105ff7bffffffffffffffffff6e74685f536b5962ff4dff3e509641564738ffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffff77ff996b629fff8a9093508d3b96352c20ff2984870e0281ffffffffffffffffff747a6e6559715f68ff53ff44569c475c4d3effffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff7dff9f7168a5ff9096995693419c3b3226ff2f8a8d171487ffffffffffffffffff7a80746b5f77656eff59ff4a5ca24d625344ffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x83ffa5776e0701969c9f5c9947a241382cff3590931d148dffffffffffffffffff80867a71657d6b74ff5fff5062045368594affffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff077d74100a9ca2a5629f4d04473e32013b969923ff93ffffffffffffffffff868c80776b83717aff65ff56680d596e5f50ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x10837a1901a2040768a5530d4d44380a419c9f29ff99ffffffffffffffffff8c92867d71897780ff6bff5c6e165f746556ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x89801f0a040d106e075916534a3e0147a2a52fff9fffffffffffffffffff92988c83778f7d86ff71ff62741c657a6b5cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x8625130d161974105f1c5950440a4d04073501a5ffffffffffffffffff989e92897d95838cff77ff687a226b807162ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2b13161c1f7a1965225f564a01530d103b0a07ffffffffffffffffff9ea4988f839b8992ff7dff6e802871867768ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x131c2225801f6b28655c500a59161941ff10ffffffffffffffffffa4069e9589a18f98ff83ff74862e778c7d6effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x22282b8625712e6b6256135f1c1f47ff19ffffffffffffffffff060fa49b8f03959eff89097a8c347d928374ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2e318c2b773471685cff6522254dff1fffffffffffffffffff0f1806a1950c9ba4098f1280923a8398897affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x3792317d3a776e62ff6b282b53ff25ffffffffffffffffff181e0f039b15a106129500869840899e8f80ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x983783407d7468ff712e3159ff2bffffffffffffffffff1e24180ca11b030f099b128c9e468fa49586ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x3d8946837a6eff7734375fff31ffffffffffffffffff242a1e1503210c1812a10092a44c95069b8cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x8f4c898074ff7d3a3d65ff37ffffffffffffffffff2a30241b0c27151e0903009806529b0fa192ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x528f867aff8340436bff3dffffffffffffffffff30362a21152d1b24120c009e0f58a1180398ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x958c80ff89464971ff43ffffffffffffffffff363c30271b33212a091500a4185e031e0c9effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x9286ff8f4c4f77ff49ffffffffffffffffff3c42362d21392730121b00061e640c2415a4ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x8cff9552557dff4fffffffffffffffffff42483c33273f2d360921000f246a152a1b06ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff9b585b83ff55ffffffffffffffffff484e42392d45333c122709182a701b30210fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xa15e6189ff5bffffffffffffffffff4e54483f334b3942ff2dff1e307621362718ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x64678fff61ffffffffffffffffff545a4e4539513f48ff33ff24367c273c2d1effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x6d95ff67ffffffffffffffffff5a60544b3f57454eff39ff2a3c822d423324ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x9bff6dffffffffffffffffff60665a51455d4b54ff3fff3042883348392affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xff73ffffffffffffffffff666c60574b63515aff45ff36488e394e3f30ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x79ffffffffffffffffff6c72665d51695760ff4bff3c4e943f544536ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffff72786c63576f5d66ff51ff42549a455a4b3cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffff787e72695d75636cff57ff485aa04b605142ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffff7e84786f637b6972ff5dff4e60a651665748ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffff848a7e7569816f78ff63ff546608576c5d4effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffff8a90847b6f87757eff69ff5a6c115d726354ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffff90968a81758d7b84ff6fff60721a6378695affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffff969c90877b93818aff75ff667820697e6f60ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffff9ca2968d81998790ff7bff6c7e266f847566ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffa2049c93879f8d960181ff72842c758a7b6cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x40da2998da5939c0a87ff788a327b908172ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x16049f930799a2018d137e903881968778ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xda599109f040a931384963e879c8d7effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x79f19a50d0199138a9c448da29384ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xa51f07160a9f1390a24a9304998affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x25101c01a513960450990d9f90ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x19220a07139c0d569f16a596ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x28011013a2165ca51c079cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xa1901041c62072210a2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1f0a0d226810281904ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x116286e192e1f0dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1c2e741f342516ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x347a253a2b1cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x802b403122ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x31463728ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x4c3d2effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x4334ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x3affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]

private def inverse_CircularInsertionDegree55 : Array ℕ := #[
  0xffff05ffff31ffff26ffff2affff2bffff28ffff2cffff1fffff20ffff1cffff4affffff11ffff33ffff12ffff0dffff10ffff30ffff0bffff0fffff2fffff0cffff03ffff0effff06ffff09ffff29ffff02ffff4cffff04ffff07ffff4dffff01ffff27ffff4effff25ffff49ffff4bffff24ffff21ffff44ffff42ffff23ffff46ffff48ffff43ffff3effff1effff3fffff1dffff40ffff3dffff47ffff41ffffff2effff2d,
  0xffff27ffff2bffff2cffff29ffff2dffff20ffff21ffff1dffff4bffffff12ffff34ffff13ffff0effff11ffff31ffff0cffff10ffff30ffff0dffff04ffff0fffff07ffff0affff2affff03ffff4dffff05ffff08ffff4effff02ffff28ffff00ffff26ffff4affff4cffff25ffff22ffff45ffff43ffff24ffff47ffff49ffff44ffff3fffff1fffff40ffff41ffff3effff1effff42ffffff2fffff2effff06ffff32ffff23,
  0xffff2dffff2affff2effff21ffff22ffff1effff4cffffff13ffff35ffff14ffff0fffff12ffff32ffff0dffff11ffff31ffff0effff05ffff10ffff08ffff0bffff2bffff04ffff4effff06ffff09ffff00ffff03ffff29ffff01ffff27ffff4bffff4dffff26ffff23ffff46ffff44ffff25ffff48ffff4affff45ffff40ffff20ffff41ffff42ffff3fffff43ffffff30ffff2fffff07ffff33ffff24ffff28ffff2cffff34,
  0xffff2fffff22ffff23ffff1fffff4dffffff14ffff36ffff15ffff10ffff13ffff33ffff0effff12ffff32ffff0fffff06ffff11ffff09ffff0cffff2cffff05ffff00ffff07ffff0affff01ffff04ffff2affff02ffff28ffff4cffff4effff27ffff24ffff47ffff45ffff26ffff49ffff4bffff46ffff41ffff21ffff42ffff43ffff40ffff44ffffff31ffff08ffff34ffff35ffff29ffff2dffff30ffff2effff2bffff25,
  0xffff24ffff20ffff4effffff15ffff37ffff16ffff11ffff14ffff34ffff0fffff13ffff33ffff10ffff07ffff12ffff0affff0dffff2dffff06ffff01ffff08ffff0bffff02ffff05ffff2bffff03ffff29ffff4dffff00ffff28ffff25ffff48ffff46ffff27ffff4affff4cffff47ffff42ffff22ffff43ffff44ffff41ffff45ffffff32ffff09ffff35ffff2affff2effff31ffff2fffff2cffff26ffff30ffff23ffff21,
  0xffff00ffffff16ffff38ffff17ffff12ffff15ffff35ffff10ffff14ffff34ffff11ffff08ffff13ffff0bffff0effff2effff07ffff02ffff09ffff0cffff03ffff06ffff2cffff04ffff2affff4effff01ffff29ffff26ffff49ffff47ffff28ffff4bffff4dffff48ffff43ffff23ffff44ffff45ffff42ffff46ffffff33ffff0affff36ffff2bffff2fffff30ffff2dffff27ffff31ffff24ffff32ffff25ffff21ffff22,
  0x17ffff39ffff18ffff13ffff16ffff36ffff11ffff15ffff35ffff12ffff09ffff14ffff0cffff0fffff2fffff08ffff03ffff0affff0dffff04ffff07ffff2dffff05ffff2bffff00ffff02ffff2affff27ffff4affff48ffff29ffff4cffff4effff49ffff44ffff24ffff45ffff46ffff43ffff47ffffff34ffff0bffff37ffff2cffff30ffff31ffff2effff32ffff25ffff33ffff26ffff22ffff28ffff01ffffffffffff,
  0x19ffff14ffff17ffff37ffff12ffff16ffff36ffff13ffff0affff15ffff0dffff10ffff30ffff09ffff04ffff0bffff0effff05ffff08ffff2effff06ffff2cffff01ffff03ffff2bffff28ffff4bffff49ffff2affff4dffff00ffff4affff45ffff25ffff46ffff47ffff44ffff48ffffff35ffff0cffff38ffff2dffff31ffff32ffff2fffff33ffff26ffff27ffff23ffff29ffff02ffffffffffff18ffff3affff39ffff,
  0x18ffff38ffff13ffff17ffff37ffff14ffff0bffff16ffff0effff11ffff31ffff0affff05ffff0cffff0fffff06ffff09ffff2fffff07ffff2dffff02ffff04ffff2cffff29ffff4cffff4affff2bffff4effff01ffff4bffff46ffff26ffff47ffff48ffff45ffff49ffffff36ffff0dffff39ffff2effff32ffff33ffff30ffff34ffff27ffff28ffff24ffff03ffffffffffff19ffff3bffff3affff1affff15ffff10ffff,
  0x14ffff18ffff38ffff15ffff0cffff17ffff0fffff12ffff32ffff0bffff06ffff0dffff10ffff07ffff0affff30ffff08ffff2effff03ffff05ffff2dffff2affff4dffff4bffff2cffff00ffff02ffff4cffff47ffff27ffff48ffff49ffff46ffff4affffff37ffff0effff3affff2fffff33ffff34ffff31ffff35ffff28ffff29ffff25ffff04ffffff1affff3cffff13ffff1bffff16ffff3bffff19ffff39ffff11ffff,
  0x39ffff16ffff0dffff18ffff10ffff13ffff33ffff0cffff07ffff0effff11ffff08ffff0bffff31ffff09ffff2fffff04ffff06ffff2effff2bffff4effff4cffff2dffff01ffff03ffff4dffff48ffff28ffff49ffff4affff47ffff4bffffff38ffff0fffff3bffff30ffff34ffff35ffff32ffff36ffff29ffff2affff26ffff05ffffff1bffff3dffff1cffff17ffff14ffff1affff3affff12ffff15ffff19ffff37ffff,
  0xeffff19ffff11ffff14ffff34ffff0dffff08ffff0fffff12ffff09ffff0cffff32ffff0affff30ffff05ffff07ffff2fffff2cffff00ffff4dffff2effff02ffff04ffff4effff49ffff29ffff4affff4bffff48ffff4cffffff39ffff10ffff3cffff31ffff35ffff36ffff33ffff37ffff2affff2bffff27ffff06ffffff1cffff3effff1dffff18ffff1bffff3bffff15ffff16ffff1affff13ffff3affff17ffff38ffff,
  0x12ffff15ffff35ffff0effff09ffff10ffff13ffff0affff0dffff33ffff0bffff31ffff06ffff08ffff30ffff2dffff01ffff4effff2fffff03ffff05ffff00ffff4affff2affff4bffff4cffff49ffff4dffffff3affff11ffff3dffff32ffff36ffff37ffff34ffff38ffff2bffff2cffff28ffff07ffffff1dffff3fffff1effff19ffff1cffff3cffff17ffff1bffff16ffff3bffff18ffff39ffff0fffff1affff14ffff,
  0x36ffff0fffff0affff11ffff14ffff0bffff0effff34ffff0cffff32ffff07ffff09ffff31ffff2effff02ffff00ffff30ffff04ffff06ffff01ffff4bffff2bffff4cffff4dffff4affff4effffff3bffff12ffff3effff33ffff37ffff38ffff35ffff39ffff2cffff2dffff29ffff08ffffff1effff40ffff1fffff1affff1dffff3dffff18ffff1cffff3cffff19ffff3affff10ffff1bffff17ffff13ffff16ffff15ffff,
  0xbffff12ffff15ffff0cffff0fffff35ffff0dffff33ffff08ffff0affff32ffff2fffff03ffff01ffff31ffff05ffff07ffff02ffff4cffff2cffff4dffff4effff4bffff00ffffff3cffff13ffff3fffff34ffff38ffff39ffff36ffff3affff2dffff2effff2affff09ffffff1fffff41ffff20ffff1bffff1effff3effff19ffff1dffff3dffff1affff11ffff1cffff3bffff14ffff17ffff18ffff37ffff10ffff16ffff,
  0x16ffff0dffff10ffff36ffff0effff34ffff09ffff0bffff33ffff30ffff04ffff02ffff32ffff06ffff08ffff03ffff4dffff2dffff4effff00ffff4cffff01ffffff3dffff14ffff40ffff35ffff39ffff3affff37ffff3bffff2effff2fffff2bffff0affffff20ffff42ffff21ffff1cffff1fffff3fffff1affff1effff3effff1bffff12ffff1dffff15ffff18ffff3cffff38ffff11ffff19ffff0cffff13ffff17ffff,
  0x11ffff37ffff0fffff35ffff0affff0cffff34ffff31ffff05ffff03ffff33ffff07ffff09ffff04ffff4effff2effff00ffff01ffff4dffff02ffffff3effff15ffff41ffff36ffff3affff3bffff38ffff3cffff2fffff30ffff2cffff0bffffff21ffff43ffff22ffff1dffff20ffff40ffff1bffff1fffff3fffff1cffff13ffff1effff16ffff19ffff39ffff12ffff18ffff0dffff14ffff1affff17ffff0effff08ffff,
  0x10ffff36ffff0bffff0dffff35ffff32ffff06ffff04ffff34ffff08ffff0affff05ffff00ffff2fffff01ffff02ffff4effff03ffffff3fffff16ffff42ffff37ffff3bffff3cffff39ffff3dffff30ffff31ffff2dffff0cffffff22ffff44ffff23ffff1effff21ffff41ffff1cffff20ffff40ffff1dffff14ffff1fffff17ffff1affff3affff13ffff0effff15ffff19ffff18ffff0fffff1bffff12ffff38ffff09ffff,
  0xcffff0effff36ffff33ffff07ffff05ffff35ffff09ffff0bffff06ffff01ffff30ffff02ffff03ffff00ffff04ffffff40ffff17ffff43ffff38ffff3cffff3dffff3affff3effff31ffff32ffff2effff0dffffff23ffff45ffff24ffff1fffff22ffff42ffff1dffff21ffff41ffff1effff15ffff20ffff18ffff1bffff3bffff14ffff0fffff16ffff19ffff10ffff1cffff13ffff39ffff0affff11ffff37ffff1affff,
  0x37ffff34ffff08ffff06ffff36ffff0affff0cffff07ffff02ffff31ffff03ffff04ffff01ffff05ffffff41ffff18ffff44ffff39ffff3dffff3effff3bffff3fffff32ffff33ffff2fffff0effffff24ffff46ffff25ffff20ffff23ffff43ffff1effff22ffff42ffff1fffff16ffff21ffff19ffff1cffff3cffff15ffff10ffff17ffff1affff11ffff14ffff3affff09ffff12ffff38ffff0bffff0dffff0fffff35ffff,
  0x9ffff07ffff37ffff0bffff0dffff08ffff03ffff32ffff04ffff05ffff02ffff06ffffff42ffff19ffff45ffff3affff3effff3fffff3cffff40ffff33ffff34ffff30ffff0fffffff25ffff47ffff26ffff21ffff24ffff44ffff1fffff23ffff43ffff20ffff17ffff22ffff1affff1dffff3dffff16ffff11ffff18ffff1bffff12ffff15ffff3bffff13ffff39ffff0affff0effff10ffff36ffff38ffff35ffff0cffff,
  0x38ffff0cffff0effff09ffff04ffff33ffff05ffff06ffff03ffff07ffffff43ffff1affff46ffff3bffff3fffff40ffff3dffff41ffff34ffff35ffff31ffff10ffffff26ffff48ffff27ffff22ffff25ffff45ffff20ffff24ffff44ffff21ffff18ffff23ffff1bffff1effff3effff17ffff12ffff19ffff1cffff13ffff16ffff3cffff14ffff3affff0fffff11ffff0bffff39ffff36ffff37ffff0affff08ffff0dffff,
  0xfffff0affff05ffff34ffff06ffff07ffff04ffff08ffffff44ffff1bffff47ffff3cffff40ffff41ffff3effff42ffff35ffff36ffff32ffff11ffffff27ffff49ffff28ffff23ffff26ffff46ffff21ffff25ffff45ffff22ffff19ffff24ffff1cffff1fffff3fffff18ffff13ffff1affff1dffff14ffff17ffff3dffff15ffff3bffff10ffff12ffff3affff37ffff0cffff0bffff09ffff38ffff39ffff0dffff0effff,
  0x6ffff35ffff07ffff08ffff05ffff09ffffff45ffff1cffff48ffff3dffff41ffff42ffff3fffff43ffff36ffff37ffff33ffff12ffffff28ffff4affff29ffff24ffff27ffff47ffff22ffff26ffff46ffff23ffff1affff25ffff1dffff20ffff40ffff19ffff14ffff1bffff1effff15ffff18ffff3effff16ffff3cffff11ffff13ffff3bffff38ffff0cffff0affff39ffff3affff0effff0dffff10ffff0bffff0fffff,
  0x8ffff09ffff06ffff0affffff46ffff1dffff49ffff3effff42ffff43ffff40ffff44ffff37ffff38ffff34ffff13ffffff29ffff4bffff2affff25ffff28ffff48ffff23ffff27ffff47ffff24ffff1bffff26ffff1effff21ffff41ffff1affff15ffff1cffff1fffff16ffff19ffff3fffff17ffff3dffff12ffff14ffff3cffff39ffff0dffff0bffff3bffff0fffff10ffff11ffff0cffff0effff07ffff36ffff3affff,
  0x7ffff0bffffff47ffff1effff4affff3fffff43ffff44ffff41ffff45ffff38ffff39ffff35ffff14ffffff2affff4cffff2bffff26ffff29ffff49ffff24ffff28ffff48ffff25ffff1cffff27ffff1fffff22ffff42ffff1bffff16ffff1dffff20ffff17ffff1affff40ffff18ffff3effff13ffff15ffff3dffff3affff0effff0cffff3cffff10ffff12ffff0dffff11ffff08ffff37ffff0fffff09ffff0affff36ffff,
  0xff48ffff1fffff4bffff40ffff44ffff45ffff42ffff46ffff39ffff3affff36ffff15ffffff2bffff4dffff2cffff27ffff2affff4affff25ffff29ffff49ffff26ffff1dffff28ffff20ffff23ffff43ffff1cffff17ffff1effff21ffff18ffff1bffff41ffff19ffff3fffff14ffff16ffff3effff3bffff0fffff0dffff3dffff11ffff13ffff0effff09ffff38ffff37ffff0affff0bffff10ffff08ffff0cffff12ffff,
  0xff4cffff41ffff45ffff46ffff43ffff47ffff3affff3bffff37ffff16ffffff2cffff4effff2dffff28ffff2bffff4bffff26ffff2affff4affff27ffff1effff29ffff21ffff24ffff44ffff1dffff18ffff1fffff22ffff19ffff1cffff42ffff1affff40ffff15ffff17ffff3fffff3cffff10ffff0effff3effff12ffff14ffff0fffff0affff39ffff0bffff0cffff38ffff09ffff0dffff11ffffff49ffff20ffff48ff,
  0xff46ffff47ffff44ffff48ffff3bffff3cffff38ffff17ffffff2dffff00ffff2effff29ffff2cffff4cffff27ffff2bffff4bffff28ffff1fffff2affff22ffff25ffff45ffff1effff19ffff20ffff23ffff1affff1dffff43ffff1bffff41ffff16ffff18ffff40ffff3dffff11ffff0fffff3fffff13ffff15ffff10ffff0bffff3affff0cffff0dffff0affff0effff12ffffff4affff21ffff49ffff4dffff42ffff3eff,
  0xff45ffff49ffff3cffff3dffff39ffff18ffffff2effff01ffff2fffff2affff2dffff4dffff28ffff2cffff4cffff29ffff20ffff2bffff23ffff26ffff46ffff1fffff1affff21ffff24ffff1bffff1effff44ffff1cffff42ffff17ffff19ffff41ffff3effff12ffff10ffff40ffff14ffff16ffff11ffff0cffff3bffff0dffff0effff0bffff0fffffff4bffff22ffff00ffff4effff43ffff3fffff47ffff48ffff4aff,
  0xff3dffff3effff3affff19ffffff2fffff02ffff30ffff2bffff2effff4effff29ffff2dffff4dffff2affff21ffff2cffff24ffff27ffff47ffff20ffff1bffff22ffff25ffff1cffff1fffff45ffff1dffff43ffff18ffff1affff42ffff3fffff13ffff11ffff41ffff15ffff17ffff12ffff0dffff3cffff0effff0fffff0cffff10ffffff4cffff23ffff00ffff44ffff01ffff48ffff49ffff4bffff46ffff4affff40ff,
  0xff3bffff1affffff30ffff03ffff31ffff2cffff2fffff00ffff2affff2effff4effff2bffff22ffff2dffff25ffff28ffff48ffff21ffff1cffff23ffff26ffff1dffff20ffff46ffff1effff44ffff19ffff1bffff43ffff40ffff14ffff12ffff42ffff16ffff18ffff13ffff0effff3dffff0fffff10ffff0dffff11ffffff4dffff24ffff01ffff45ffff49ffff4affff4cffff47ffff4bffff41ffff3effff3fffff3cff,
  0xffff31ffff04ffff32ffff2dffff30ffff01ffff2bffff2fffff00ffff2cffff23ffff2effff26ffff29ffff49ffff22ffff1dffff24ffff27ffff1effff21ffff47ffff1fffff45ffff1affff1cffff44ffff41ffff15ffff13ffff43ffff17ffff19ffff14ffff0fffff3effff10ffff11ffff0effff12ffffff4effff25ffff02ffff46ffff4affff4bffff48ffff4cffff4dffff3fffff40ffff3dffff3cffff1bffff42ff,
  0xffff33ffff2effff31ffff02ffff2cffff30ffff01ffff2dffff24ffff2fffff27ffff2affff4affff23ffff1effff25ffff28ffff1fffff22ffff48ffff20ffff46ffff1bffff1dffff45ffff42ffff16ffff14ffff44ffff18ffff1affff15ffff10ffff3fffff11ffff12ffff0fffff13ffffff00ffff26ffff03ffff47ffff4bffff4cffff49ffff4dffff40ffff41ffff4effff3dffff1cffff43ffffff32ffff05ffff04,
  0xffff32ffff03ffff2dffff31ffff02ffff2effff25ffff30ffff28ffff2bffff4bffff24ffff1fffff26ffff29ffff20ffff23ffff49ffff21ffff47ffff1cffff1effff46ffff43ffff17ffff15ffff45ffff19ffff1bffff16ffff11ffff40ffff12ffff13ffff10ffff14ffffff01ffff27ffff04ffff48ffff4cffff4dffff4affff4effff41ffff42ffff3effff1dffff44ffffff33ffff06ffff2affff34ffff2fffff05,
  0xffff2effff32ffff03ffff2fffff26ffff31ffff29ffff2cffff4cffff25ffff20ffff27ffff2affff21ffff24ffff4affff22ffff48ffff1dffff1fffff47ffff44ffff18ffff16ffff46ffff1affff1cffff17ffff12ffff41ffff13ffff14ffff11ffff15ffffff02ffff28ffff05ffff49ffff4dffff4effff4bffff00ffff42ffff43ffff3fffff1effffff34ffff07ffff2bffff35ffff30ffff2dffff33ffff04ffff01,
  0xffff04ffff30ffff27ffff32ffff2affff2dffff4dffff26ffff21ffff28ffff2bffff22ffff25ffff4bffff23ffff49ffff1effff20ffff48ffff45ffff19ffff17ffff47ffff1bffff1dffff18ffff13ffff42ffff14ffff15ffff12ffff16ffffff03ffff29ffff06ffff4affff4effff00ffff4cffff01ffff43ffff44ffff40ffff1fffffff35ffff08ffff36ffff31ffff2effff34ffff05ffff02ffff2fffff33ffff2c,
  0xffff28ffff33ffff2bffff2effff4effff27ffff22ffff29ffff2cffff23ffff26ffff4cffff24ffff4affff1fffff21ffff49ffff46ffff1affff18ffff48ffff1cffff1effff19ffff14ffff43ffff15ffff16ffff13ffff17ffffff04ffff2affff07ffff4bffff00ffff01ffff4dffff02ffff44ffff45ffff41ffff20ffffff36ffff09ffff37ffff32ffff35ffff06ffff2dffff30ffff34ffff2fffff05ffff31ffff03,
  0xffff2cffff2fffff00ffff28ffff23ffff2affff2dffff24ffff27ffff4dffff25ffff4bffff20ffff22ffff4affff47ffff1bffff19ffff49ffff1dffff1fffff1affff15ffff44ffff16ffff17ffff14ffff18ffffff05ffff2bffff08ffff4cffff01ffff02ffff4effff03ffff45ffff46ffff42ffff21ffffff37ffff0affff38ffff33ffff36ffff07ffff31ffff35ffff30ffff06ffff32ffff04ffff29ffff34ffff2e,
  0xffff01ffff29ffff24ffff2bffff2effff25ffff28ffff4effff26ffff4cffff21ffff23ffff4bffff48ffff1cffff1affff4affff1effff20ffff1bffff16ffff45ffff17ffff18ffff15ffff19ffffff06ffff2cffff09ffff4dffff02ffff03ffff00ffff04ffff46ffff47ffff43ffff22ffffff38ffff0bffff39ffff34ffff37ffff08ffff32ffff36ffff07ffff33ffff05ffff2affff35ffff31ffff2dffff30ffff2f,
  0xffff25ffff2cffff2fffff26ffff29ffff00ffff27ffff4dffff22ffff24ffff4cffff49ffff1dffff1bffff4bffff1fffff21ffff1cffff17ffff46ffff18ffff19ffff16ffff1affffff07ffff2dffff0affff4effff03ffff04ffff01ffff05ffff47ffff48ffff44ffff23ffffff39ffff0cffff3affff35ffff38ffff09ffff33ffff37ffff08ffff34ffff2bffff36ffff32ffff2effff31ffff06ffff02ffff2affff30,
  0xffff30ffff27ffff2affff01ffff28ffff4effff23ffff25ffff4dffff4affff1effff1cffff4cffff20ffff22ffff1dffff18ffff47ffff19ffff1affff17ffff1bffffff08ffff2effff0bffff00ffff04ffff05ffff02ffff06ffff48ffff49ffff45ffff24ffffff3affff0dffff3bffff36ffff39ffff0affff34ffff38ffff09ffff35ffff2cffff37ffff2fffff32ffff07ffff03ffff2bffff33ffff26ffff2dffff31,
  0xffff2bffff02ffff29ffff00ffff24ffff26ffff4effff4bffff1fffff1dffff4dffff21ffff23ffff1effff19ffff48ffff1affff1bffff18ffff1cffffff09ffff2fffff0cffff01ffff05ffff06ffff03ffff07ffff49ffff4affff46ffff25ffffff3bffff0effff3cffff37ffff3affff0bffff35ffff39ffff0affff36ffff2dffff38ffff30ffff33ffff04ffff2cffff34ffff27ffff2effff22ffff31ffff28ffff32,
  0xffff2affff01ffff25ffff27ffff00ffff4cffff20ffff1effff4effff22ffff24ffff1fffff1affff49ffff1bffff1cffff19ffff1dffffff0affff30ffff0dffff02ffff06ffff07ffff04ffff08ffff4affff4bffff47ffff26ffffff3cffff0fffff3dffff38ffff3bffff0cffff36ffff3affff0bffff37ffff2effff39ffff31ffff34ffff05ffff2dffff28ffff2fffff23ffff32ffff29ffff35ffff2cffff03ffff33,
  0xffff26ffff28ffff01ffff4dffff21ffff1fffff00ffff23ffff25ffff20ffff1bffff4affff1cffff1dffff1affff1effffff0bffff31ffff0effff03ffff07ffff08ffff05ffff09ffff4bffff4cffff48ffff27ffffff3dffff10ffff3effff39ffff3cffff0dffff37ffff3bffff0cffff38ffff2fffff3affff32ffff35ffff06ffff2effff29ffff30ffff33ffff2affff36ffff2dffff04ffff34ffff2bffff02ffff24,
  0xffff02ffff4effff22ffff20ffff01ffff24ffff26ffff21ffff1cffff4bffff1dffff1effff1bffff1fffffff0cffff32ffff0fffff04ffff08ffff09ffff06ffff0affff4cffff4dffff49ffff28ffffff3effff11ffff3fffff3affff3dffff0effff38ffff3cffff0dffff39ffff30ffff3bffff33ffff36ffff07ffff2fffff2affff31ffff34ffff2bffff2effff05ffff25ffff2cffff03ffff23ffff27ffff29ffff00,
  0xffff23ffff21ffff02ffff25ffff27ffff22ffff1dffff4cffff1effff1fffff1cffff20ffffff0dffff33ffff10ffff05ffff09ffff0affff07ffff0bffff4dffff4effff4affff29ffffff3fffff12ffff40ffff3bffff3effff0fffff39ffff3dffff0effff3affff31ffff3cffff34ffff37ffff08ffff30ffff2bffff32ffff35ffff2cffff2fffff06ffff2dffff04ffff24ffff28ffff2affff01ffff03ffff00ffff26,
  0xffff03ffff26ffff28ffff23ffff1effff4dffff1fffff20ffff1dffff21ffffff0effff34ffff11ffff06ffff0affff0bffff08ffff0cffff4effff00ffff4bffff2affffff40ffff13ffff41ffff3cffff3fffff10ffff3affff3effff0fffff3bffff32ffff3dffff35ffff38ffff09ffff31ffff2cffff33ffff36ffff2dffff30ffff07ffff2effff05ffff29ffff2bffff02ffff04ffff01ffff25ffff24ffff22ffff27,
  0xffff29ffff24ffff1fffff4effff20ffff21ffff1effff22ffffff0fffff35ffff12ffff07ffff0bffff0cffff09ffff0dffff00ffff01ffff4cffff2bffffff41ffff14ffff42ffff3dffff40ffff11ffff3bffff3fffff10ffff3cffff33ffff3effff36ffff39ffff0affff32ffff2dffff34ffff37ffff2effff31ffff08ffff2fffff06ffff2affff2cffff05ffff02ffff26ffff25ffff23ffff03ffff04ffff27ffff28,
  0xffff20ffff00ffff21ffff22ffff1fffff23ffffff10ffff36ffff13ffff08ffff0cffff0dffff0affff0effff01ffff02ffff4dffff2cffffff42ffff15ffff43ffff3effff41ffff12ffff3cffff40ffff11ffff3dffff34ffff3fffff37ffff3affff0bffff33ffff2effff35ffff38ffff2fffff32ffff09ffff30ffff07ffff2bffff2dffff06ffff03ffff26ffff24ffff04ffff05ffff28ffff27ffff2affff25ffff29,
  0xffff22ffff23ffff20ffff24ffffff11ffff37ffff14ffff09ffff0dffff0effff0bffff0fffff02ffff03ffff4effff2dffffff43ffff16ffff44ffff3fffff42ffff13ffff3dffff41ffff12ffff3effff35ffff40ffff38ffff3bffff0cffff34ffff2fffff36ffff39ffff30ffff33ffff0affff31ffff08ffff2cffff2effff07ffff04ffff27ffff25ffff06ffff29ffff28ffff2bffff26ffff05ffff21ffff01ffff2a,
  0xffff21ffff25ffffff12ffff38ffff15ffff0affff0effff0fffff0cffff10ffff03ffff04ffff00ffff2effffff44ffff17ffff45ffff40ffff43ffff14ffff3effff42ffff13ffff3fffff36ffff41ffff39ffff3cffff0dffff35ffff30ffff37ffff3affff31ffff34ffff0bffff32ffff09ffff2dffff2fffff08ffff05ffff28ffff26ffff07ffff2affff2cffff27ffff06ffff22ffff02ffff29ffff23ffff24ffff2b,
  0xffffff13ffff39ffff16ffff0bffff0fffff10ffff0dffff11ffff04ffff05ffff01ffff2fffffff45ffff18ffff46ffff41ffff44ffff15ffff3fffff43ffff14ffff40ffff37ffff42ffff3affff3dffff0effff36ffff31ffff38ffff3bffff32ffff35ffff0cffff33ffff0affff2effff30ffff09ffff06ffff29ffff27ffff08ffff2bffff2dffff28ffff23ffff03ffff2affff24ffff25ffff2cffff22ffff26ffff02,
  0x3affff17ffff0cffff10ffff11ffff0effff12ffff05ffff06ffff02ffff30ffffff46ffff19ffff47ffff42ffff45ffff16ffff40ffff44ffff15ffff41ffff38ffff43ffff3bffff3effff0fffff37ffff32ffff39ffff3cffff33ffff36ffff0dffff34ffff0bffff2fffff31ffff0affff07ffff2affff28ffff09ffff2cffff2effff29ffff24ffff04ffff25ffff26ffff03ffff23ffff27ffff2bffffff14ffff13ffff,
  0xdffff11ffff12ffff0fffff13ffff06ffff07ffff03ffff31ffffff47ffff1affff48ffff43ffff46ffff17ffff41ffff45ffff16ffff42ffff39ffff44ffff3cffff3fffff10ffff38ffff33ffff3affff3dffff34ffff37ffff0effff35ffff0cffff30ffff32ffff0bffff08ffff2bffff29ffff0affff2dffff2fffff2affff25ffff05ffff26ffff27ffff24ffff28ffff2cffffff15ffff14ffff3bffff18ffff19ffff,
  0x13ffff10ffff14ffff07ffff08ffff04ffff32ffffff48ffff1bffff49ffff44ffff47ffff18ffff42ffff46ffff17ffff43ffff3affff45ffff3dffff40ffff11ffff39ffff34ffff3bffff3effff35ffff38ffff0fffff36ffff0dffff31ffff33ffff0cffff09ffff2cffff2affff0bffff2effff30ffff2bffff26ffff06ffff27ffff28ffff25ffff29ffffff16ffff1affff3cffff19ffff15ffff0effff12ffff0affff,
  0x15ffff08ffff09ffff05ffff33ffffff49ffff1cffff4affff45ffff48ffff19ffff43ffff47ffff18ffff44ffff3bffff46ffff3effff41ffff12ffff3affff35ffff3cffff3fffff36ffff39ffff10ffff37ffff0effff32ffff34ffff0dffff0affff2dffff2bffff0cffff2fffff31ffff2cffff27ffff07ffff28ffff29ffff26ffff2affffff17ffff3dffff1affff1bffff0fffff13ffff16ffff14ffff11ffff0bffff,
  0xaffff06ffff34ffffff4affff1dffff4bffff46ffff49ffff1affff44ffff48ffff19ffff45ffff3cffff47ffff3fffff42ffff13ffff3bffff36ffff3dffff40ffff37ffff3affff11ffff38ffff0fffff33ffff35ffff0effff0bffff2effff2cffff0dffff30ffff32ffff2dffff28ffff08ffff29ffff2affff27ffff2bffffff18ffff3effff1bffff10ffff14ffff17ffff15ffff12ffff0cffff16ffff09ffff07ffff,
  0x35ffffff4bffff1effff4cffff47ffff4affff1bffff45ffff49ffff1affff46ffff3dffff48ffff40ffff43ffff14ffff3cffff37ffff3effff41ffff38ffff3bffff12ffff39ffff10ffff34ffff36ffff0fffff0cffff2fffff2dffff0effff31ffff33ffff2effff29ffff09ffff2affff2bffff28ffff2cffffff19ffff3fffff1cffff11ffff15ffff16ffff13ffff0dffff17ffff0affff08ffff0bffff07ffff18ffff,
  0xff1fffff4dffff48ffff4bffff1cffff46ffff4affff1bffff47ffff3effff49ffff41ffff44ffff15ffff3dffff38ffff3fffff42ffff39ffff3cffff13ffff3affff11ffff35ffff37ffff10ffff0dffff30ffff2effff0fffff32ffff34ffff2fffff2affff0affff2bffff2cffff29ffff2dffffff1affff40ffff1dffff12ffff16ffff17ffff14ffff18ffff0bffff0effff0cffff08ffff09ffff36ffffff4cffff45ff,
  0xff49ffff4cffff1dffff47ffff4bffff1cffff48ffff3fffff4affff42ffff45ffff16ffff3effff39ffff40ffff43ffff3affff3dffff14ffff3bffff12ffff36ffff38ffff11ffff0effff31ffff2fffff10ffff33ffff35ffff30ffff2bffff0bffff2cffff2dffff2affff2effffff1bffff41ffff1effff13ffff17ffff18ffff15ffff19ffff0cffff0dffff09ffff0fffff37ffffff4dffff46ffff20ffff4effff1fff,
  0xff1effff48ffff4cffff1dffff49ffff40ffff4bffff43ffff46ffff17ffff3fffff3affff41ffff44ffff3bffff3effff15ffff3cffff13ffff37ffff39ffff12ffff0fffff32ffff30ffff11ffff34ffff36ffff31ffff2cffff0cffff2dffff2effff2bffff2fffffff1cffff42ffff1fffff14ffff18ffff19ffff16ffff1affff0dffff0effff0affff38ffffff4effff45ffff21ffff00ffff20ffff4affff4dffff47ff,
  0xff4dffff1effff4affff41ffff4cffff44ffff47ffff18ffff40ffff3bffff42ffff45ffff3cffff3fffff16ffff3dffff14ffff38ffff3affff13ffff10ffff33ffff31ffff12ffff35ffff37ffff32ffff2dffff0dffff2effff2fffff2cffff30ffffff1dffff43ffff20ffff15ffff19ffff1affff17ffff1bffff0effff0fffff0bffff39ffffff00ffff22ffff01ffff46ffff4bffff4effff48ffff1fffff49ffff1cff,
  0xff4bffff42ffff4dffff45ffff48ffff19ffff41ffff3cffff43ffff46ffff3dffff40ffff17ffff3effff15ffff39ffff3bffff14ffff11ffff34ffff32ffff13ffff36ffff38ffff33ffff2effff0effff2fffff30ffff2dffff31ffffff1effff44ffff21ffff16ffff1affff1bffff18ffff1cffff0fffff10ffff0cffff3affffff01ffff23ffff02ffff4cffff00ffff47ffff20ffff4affff1dffff4effff1fffff49ff,
  0xff4effff46ffff49ffff1affff42ffff3dffff44ffff47ffff3effff41ffff18ffff3fffff16ffff3affff3cffff15ffff12ffff35ffff33ffff14ffff37ffff39ffff34ffff2fffff0fffff30ffff31ffff2effff32ffffff1fffff45ffff22ffff17ffff1bffff1cffff19ffff1dffff10ffff11ffff0dffff3bffffff02ffff24ffff03ffff4dffff01ffff21ffff4bffff48ffff00ffff20ffff4affff4cffff43ffff1eff,
  0xff4affff1bffff43ffff3effff45ffff48ffff3fffff42ffff19ffff40ffff17ffff3bffff3dffff16ffff13ffff36ffff34ffff15ffff38ffff3affff35ffff30ffff10ffff31ffff32ffff2fffff33ffffff20ffff46ffff23ffff18ffff1cffff1dffff1affff1effff11ffff12ffff0effff3cffffff03ffff25ffff04ffff4effff02ffff22ffff4cffff01ffff21ffff49ffff4dffff44ffff1fffff00ffff47ffff4bff,
  0xff44ffff3fffff46ffff49ffff40ffff43ffff1affff41ffff18ffff3cffff3effff17ffff14ffff37ffff35ffff16ffff39ffff3bffff36ffff31ffff11ffff32ffff33ffff30ffff34ffffff21ffff47ffff24ffff19ffff1dffff1effff1bffff1fffff12ffff13ffff0fffff3dffffff04ffff26ffff05ffff00ffff03ffff23ffff4dffff02ffff22ffff4effff45ffff4affff01ffff48ffff4cffff4bffff1cffff20ff,
  0xff47ffff4affff41ffff44ffff1bffff42ffff19ffff3dffff3fffff18ffff15ffff38ffff36ffff17ffff3affff3cffff37ffff32ffff12ffff33ffff34ffff31ffff35ffffff22ffff48ffff25ffff1affff1effff1fffff1cffff20ffff13ffff14ffff10ffff3effffff05ffff27ffff06ffff01ffff04ffff24ffff4effff03ffff23ffff00ffff46ffff02ffff49ffff4bffff4cffff1dffff21ffff45ffff40ffff4dff,
  0xff42ffff45ffff1cffff43ffff1affff3effff40ffff19ffff16ffff39ffff37ffff18ffff3bffff3dffff38ffff33ffff13ffff34ffff35ffff32ffff36ffffff23ffff49ffff26ffff1bffff1fffff20ffff1dffff21ffff14ffff15ffff11ffff3fffffff06ffff28ffff07ffff02ffff05ffff25ffff00ffff04ffff24ffff01ffff47ffff03ffff4affff4dffff1effff22ffff46ffff41ffff4effff48ffff4bffff4cff,
  0xff1dffff44ffff1bffff3fffff41ffff1affff17ffff3affff38ffff19ffff3cffff3effff39ffff34ffff14ffff35ffff36ffff33ffff37ffffff24ffff4affff27ffff1cffff20ffff21ffff1effff22ffff15ffff16ffff12ffff40ffffff07ffff29ffff08ffff03ffff06ffff26ffff01ffff05ffff25ffff02ffff48ffff04ffff4bffff4effff1fffff47ffff42ffff3dffff49ffff4cffff4dffff43ffff46ffff3bff,
  0xff1cffff40ffff42ffff1bffff18ffff3bffff39ffff1affff3dffff3fffff3affff35ffff15ffff36ffff37ffff34ffff38ffffff25ffff4bffff28ffff1dffff21ffff22ffff1fffff23ffff16ffff17ffff13ffff41ffffff08ffff2affff09ffff04ffff07ffff27ffff02ffff06ffff26ffff03ffff49ffff05ffff4cffff00ffff20ffff48ffff43ffff4affff4dffff3effff44ffff47ffff3cffff1effff45ffff4eff,
  0xff43ffff1cffff19ffff3cffff3affff1bffff3effff40ffff3bffff36ffff16ffff37ffff38ffff35ffff39ffffff26ffff4cffff29ffff1effff22ffff23ffff20ffff24ffff17ffff18ffff14ffff42ffffff09ffff2bffff0affff05ffff08ffff28ffff03ffff07ffff27ffff04ffff4affff06ffff4dffff01ffff21ffff49ffff44ffff4bffff4effff45ffff48ffff3fffff1fffff46ffff00ffff1dffff41ffff3dff,
  0xff1affff3dffff3bffff1cffff3fffff41ffff3cffff37ffff17ffff38ffff39ffff36ffff3affffff27ffff4dffff2affff1fffff23ffff24ffff21ffff25ffff18ffff19ffff15ffff43ffffff0affff2cffff0bffff06ffff09ffff29ffff04ffff08ffff28ffff05ffff4bffff07ffff4effff02ffff22ffff4affff45ffff4cffff00ffff46ffff49ffff20ffff47ffff40ffff1effff42ffff3effff44ffff1dffff1bff,
  0xff3cffff1dffff40ffff42ffff3dffff38ffff18ffff39ffff3affff37ffff3bffffff28ffff4effff2bffff20ffff24ffff25ffff22ffff26ffff19ffff1affff16ffff44ffffff0bffff2dffff0cffff07ffff0affff2affff05ffff09ffff29ffff06ffff4cffff08ffff00ffff03ffff23ffff4bffff46ffff4dffff01ffff47ffff4affff21ffff48ffff1fffff43ffff41ffff45ffff1effff1cffff1bffff3effff3fff,
  0xff41ffff43ffff3effff39ffff19ffff3affff3bffff38ffff3cffffff29ffff00ffff2cffff21ffff25ffff26ffff23ffff27ffff1affff1bffff17ffff45ffffff0cffff2effff0dffff08ffff0bffff2bffff06ffff0affff2affff07ffff4dffff09ffff01ffff04ffff24ffff4cffff47ffff4effff02ffff48ffff4bffff22ffff49ffff20ffff44ffff46ffff1fffff42ffff1cffff3fffff40ffff3dffff1effff1dff,
  0xff3fffff3affff1affff3bffff3cffff39ffff3dffffff2affff01ffff2dffff22ffff26ffff27ffff24ffff28ffff1bffff1cffff18ffff46ffffff0dffff2fffff0effff09ffff0cffff2cffff07ffff0bffff2bffff08ffff4effff0affff02ffff05ffff25ffff4dffff48ffff00ffff03ffff49ffff4cffff23ffff4affff21ffff45ffff47ffff20ffff1dffff40ffff43ffff3effff1fffff1effff42ffff44ffff41ff,
  0xff1bffff3cffff3dffff3affff3effffff2bffff02ffff2effff23ffff27ffff28ffff25ffff29ffff1cffff1dffff19ffff47ffffff0effff30ffff0fffff0affff0dffff2dffff08ffff0cffff2cffff09ffff00ffff0bffff03ffff06ffff26ffff4effff49ffff01ffff04ffff4affff4dffff24ffff4bffff22ffff46ffff48ffff21ffff1effff41ffff3fffff20ffff1fffff43ffff45ffff42ffff40ffff3bffff44ff,
  0xff3effff3bffff3fffffff2cffff03ffff2fffff24ffff28ffff29ffff26ffff2affff1dffff1effff1affff48ffffff0fffff31ffff10ffff0bffff0effff2effff09ffff0dffff2dffff0affff01ffff0cffff04ffff07ffff27ffff00ffff4affff02ffff05ffff4bffff4effff25ffff4cffff23ffff47ffff49ffff22ffff1fffff42ffff40ffff21ffff44ffff46ffff20ffff41ffff3cffff45ffff1cffff3dffff43ff,
  0xff40ffffff2dffff04ffff30ffff25ffff29ffff2affff27ffff2bffff1effff1fffff1bffff49ffffff10ffff32ffff11ffff0cffff0fffff2fffff0affff0effff2effff0bffff02ffff0dffff05ffff08ffff28ffff01ffff4bffff03ffff06ffff4cffff00ffff26ffff4dffff24ffff48ffff4affff23ffff20ffff43ffff41ffff22ffff45ffff47ffff42ffff3dffff21ffff1dffff3effff44ffff3fffff3cffff46ff]

private def degrees_CircularInsertionDegree55 : Array ℕ := #[55, 55, 55, 55, 55, 55, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55]

abbrev G := tableGraph 79 167 rows

private theorem table_checked : tableOK 79 167 3 55 2171 rows inverse_CircularInsertionDegree55 degrees_CircularInsertionDegree55 = true := by
  decide +kernel

theorem exact_index_and_degree :
    (∀ v, G.degree v ≤ 55) ∧ G.degree 0 = 55 ∧
    circularChromaticIndex G = (167 : ℝ)/3 := by
  have h := table_exact_of_ok table_checked 0 rfl
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2]
  norm_num

end CircularIndex.Deleted.Degree55
end

-- ===== from sc/lean/Conjectures/CircularInsertionDegree59.lean =====
section
/-! The labelled 85-vertex graph from the 3-block construction at parameter 14. -/

namespace CircularIndex.Deleted.Degree59

def rows : Array ℕ := #[
  0xff5249402e556443342b0a371fff1c22250d10ffffffffffffffffffffad0088a7b003926170a4a14f46989b3d3aaa95163128199e1307ffffffffffffffffffff857c8b8276ff6d7fff676a738e794c585b5effff,
  0x584f46345b6a493a31ff3d25ff22282b1619ffffffffffffffffffff03098ead060c986776aaa7554c9ea14340b09b1c372e1fa41310ffffffffffffffffffff8b8291887cff7385ff6d7079947f525e616400ffff,
  0x554c3a61704f4037ff432bff282e311c1fffffffffffffffffffff0c0994030f159e6d7cb0ad5b52a4a7494606a1223d3425aaff19ffffffffffffffffffff9188978e82ff798bff73767f9a855864676a12ffffff,
  0x5240677655463dff4931ff2e34372225ffffffffffffffffffff15099a0c181ba4738206036158aaad4f4c0fa728433a2bb0ff1fffffffffffffffffffff978e9d9488ff7f91ff797c85a08b5e6a6d7000ffffffff,
  0x466d7c5b4c43ff4f37ff343a3d282bffffffffffffffffffff1b12a0151e21aa79880f0c675eb003555218ad2e49403106ff25ffffffffffffffffffff9d94a39a8eff8597ff7f828ba6916470737609ffffffffff,
  0x7382615249ff553dff3a40432e31ffffffffffffffffffff21ffa61b2427b07f8e18156d64060c5b581e03344f46370f002bffffffffffffffffffffa39aa9a094ff8b9dff858891ac976a76797c12ffffffffffff,
  0x8867584fff5b43ff4046493437ffffffffffffffffffff27ffac212a2d0685941e1b736a0f15615e240c3a554c3d180931ffffffffffffffffffffa9a0afa69aff91a3ff8b8e97b29d707c7f82ffffffffffffffff,
  0x6d5e55ff6149ff464c4f3a3dffffffffffffffffffff2d02b22730330f8b9a24217970181b67642a15405b52431e1237ffffffffffffffffffffafa605aca0ff97a9ff91949d08a376828588ffffffffffffffffff,
  0x645bff674fff4c52554043ffffffffffffffffffff3302082d36391891a02a277f761e216d6a301b4661584924ff3dffffffffffffffffffff05ac0eb2a6ff9daf0b979aa311a97c888b8effffffffffffffffffff,
  0x61ff6d55ff52585b4649ffffffffffffffffffff39ff11333c3f1e97a6302d857c2427737036214c675e4f2aff43ffffffffffffffffffff0eb21708ac02a305149da0a91aaf828e91940bffffffffffffffffffff,
  0xff735bff585e614c4fffffffffffffffffffff3fff1a394245249dac36338b822a2d79763c27526d645530ff49ffffffffffffffffffff17081d11b202a90e14a3a6af20058894979affffffffffffffffffffffff,
  0x7961ff5e64675255ffffffffffffffffffff45ff203f484b2aa3b23c39918830337f7c422d58736a5b36ff4fffffffffffffffffffff1d11231a0802af170ba9ac05260e8e9a9da014ffffffffffffffffffffffff,
  0x67ff646a6d585bffffffffffffffffffff4bff26454e5130a908423f978e3639858248335e7970613cff55ffffffffffffffffffff231a29201102051d0bafb20e2c1794a0a3a6ffffffffffffffffffffffffffff,
  0xff6a70735e61ffffffffffffffffffff51ff2c4b545736af1148459d943c3f8b884e39647f766742ff5bffffffffffffffffffff29202f261a020e230b050817321d9aa6a9ac14ffffffffffffffffffffffffffff,
  0x7076796467ffffffffffffffffffff57ff32515a5d3c051a4e4ba39a4245918e543f6a857c6d48ff61ffffffffffffffffffff2f26352c20021729ff0e111d3823a0acafb20bffffffffffffffffffffffffffffff,
  0x7c7f6a6dffffffffffffffffffff5dff38576063420e205451a9a0484b97945a45708b82734eff67ffffffffffffffffffff352c3b3226ff1d2f14171a233e29a6b2050802ffffffffffffffffffffffffffffffff,
  0x857073ffffffffffffffffffff63ff3e5d66694817265a57afa64e519d9a604b7691887954ff6dffffffffffffffffffff3b3241382cff23350b1d2029442fac080e1114ffffffffffffffffffffffffffffffffff,
  0x7679ffffffffffffffffffff69ff44636c6f4e1d2c605d05ac5457a3a066517c978e7f5aff73ffffffffffffffffffff4138473e32ff293b0b23262f4a35b211171a02ffffffffffffffffffffffffffffffffffff,
  0x7fffffffffffffffffffff6fff4a69727554233266630eb25a5da9a66c57829d948560ff79ffffffffffffffffffff473e4d4438ff2f410b292c35503b081a1d2014ffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffff75ff506f787b5a29386c6917086063afac725d88a39a8b66ff7fffffffffffffffffffff4d44534a3eff3547ff2f323b56411120232602ffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffff7bff56757e81602f3e726f1d11666905b278638ea9a0916cff85ffffffffffffffffffff534a595044ff3b4dff3538415c471a26292c0bffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffff81ff5c7b84876635447875231a6c6f0e087e6994afa69772ff8bffffffffffffffffffff59505f564aff4153ff3b3e47624d202c2f3202ffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffff87ff62818a8d6c3b4a7e7b292072751711846f9a05ac9d78ff91ffffffffffffffffffff5f56655c50ff4759ff41444d68532632353814ffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffff8dff6887909372415084812f26787b1d1a8a75a00eb2a37eff97ffffffffffffffffffff655c6b6256ff4d5fff474a536e592c383b3effffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffff93ff6e8d96997847568a87352c7e812320907ba61708a984ff9dffffffffffffffffffff6b6271685cff5365ff4d5059745f323e414414ffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffff99ff74939c9f7e4d5c908d3b32848729269681ac1d11af8affa3ffffffffffffffffffff7168776e62ff596bff53565f7a653844474a0bffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffff9fff7a99a2a5845362969341388a8d2f2c9c87b2231a0590ffa9ffffffffffffffffffff776e7d7468ff5f71ff595c65806b3e4a4d50ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffa5ff809fa8ab8a59689c99473e90933532a28d0829200e96ffafffffffffffffffffffff7d74837a6eff6577ff5f626b86714450535614ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffabff86a5aeb1905f6ea29f4d4496993b38a893112f26179cff05ffffffffffffffffffff837a898074ff6b7dff6568718c774a56595cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xb1018cab0407966574a8a5534a9c9f413eae991a352c1da2140effffffffffffffffffff89808f867aff7183ff6b6e77927d505c5f62ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x192b10d109c6b7aaeab5950a2a54744049f203b3223a8ff1714ffffffffffffffffff8f86958c80ff7789ff71747d9883566265680affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x98071619a2718004b15f56a8ab4d4a0da526413829aeff1dffffffffffffffffffff958c9b9286ff7d8fff777a839e895c686b6e01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x101c1fa877860d07655caeb1535016ab2c473e2f04ff23ffffffffffffffffffff9b92a1988cff8395ff7d8089a48f626e71740affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2225ae7d8c16106b62040759561cb1324d44350d0129ffffffffffffffffffffa198a79e92ff899bff83868faa956874777a13ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2b0483921c1971680d105f5c220738534a3b16012fffffffffffffffffffffa79eada498ff8fa1ff898c95b09b6e7a7d800affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xd8998221f776e1619656228103e5950411c1335ffffffffffffffff00ffada403aa9eff95a7ff8f929b06a174808386ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x8f9e28257d741c1f6b682e19445f564722ff3b13ffffffffffffffffff03aa0cb0a4ff9bad099598a10fa77a86898cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xa42e2b837a2225716e341f4a655c4d28ff41ffffffffffffffffffff0cb01506aa12a103009b9ea718ad808c8f92ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x34318980282b77743a25506b62532eff47ffffffffffffffffffff15061b0fb009a70c00a1a4ad1e0386929598ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x378f862e317d7a402b5671685934ff4dffffffffffffffffffff1b0f21180609ad1500a7aa03240c8c989b9e12ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x958c3437838046315c776e5f3aff53ffffffffffffffffffff2118271e0f09031b00adb00c2a15929ea1a4ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x923a3d89864c37627d746540ff59ffffffffffffffffffff271e2d2418000c2112030615301b98a4a7aa09ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x40438f8c523d68837a6b46ff5fffffffffffffffffffff2d24332a1eff1527120c0f1b36219eaaadb000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x49959258436e8980714cff65ffffffffffffffffffff332a393024ff1b2d121518213c27a4b0030609ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x9b985e49748f867752ff6bffffffffffffffffffff39303f362aff2133121b1e27422daa060c0f00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x9e644f7a958c7d58ff71ffffffffffffffffffff3f36453c30ff27391221242d4833b00f151809ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x6a55809b92835eff77ffffffffffffffffffff453c4b4236ff2d3f12272a334e3906181b1e00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x5b86a1988964ff7dffffffffffffffffffff4b4251483cff3345ff2d3039543f0f1e212412ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x8ca79e8f6aff83ffffffffffffffffffff5148574e42ff394bff33363f5a451824272a09ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xada49570ff89ffffffffffffffffffff574e5d5448ff3f51ff393c45604b1e2a2d3012ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xaa9b76ff8fffffffffffffffffffff5d54635a4eff4557ff3f424b66512430333609ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xa17cff95ffffffffffffffffffff635a696054ff4b5dff4548516c572a36393cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x82ff9bffffffffffffffffffff69606f665aff5163ff4b4e57725d303c3f4200ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffa1ffffffffffffffffffff6f66756c60ff5769ff51545d786336424548ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xa7ffffffffffffffffffff756c7b7266ff5d6fff575a637e693c484b4effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffff7b7281786cff6375ff5d6069846f424e5154ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffff8178877e72ff697bff63666f8a754854575affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffff877e8d8478ff6f81ff696c75907b4e5a5d6002ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffff8d84938a7eff7587ff6f727b9681546063660bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffff938a999084ff7b8dff7578819c875a66696c02ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffff99909f968aff8193ff7b7e87a28d606c6f720bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffff9f96a59c90ff8799ff81848da8936672757814ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffa59caba296ff8d9fff878a93ae996c787b7e0bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffaba2b1a89c0193a5ff8d9099049f727e818414ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffb1a807aea2ff99ab0a93969f0da57884878affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x7ae1004a8ff9fb10a999ca516ab7e8a8d90ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x4190dae01a507ff9fa2ab1cb1849093960affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1f160401ab1013a5a8b122078a96999cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1c0d01b1190aabae072810909c9fa213ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x160a071fffb104102e1996a2a5a801ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xa1025ff070d19341f9ca8abae13ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x192b0a10161f3a25a2aeb10401ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x3113191c25402ba804070d0affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x131f222b4631ae0d101601ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2528314c370416191c13ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2e37523d0d1c1f2201ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x3d58431622252813ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x5e491c282b2e0affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x4f222e313401ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2834373a13ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x3a3d400affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x434613ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x4cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]

private def inverse_CircularInsertionDegree59 : Array ℕ := #[
  0xffff33ffff37ffff26ffff34ffff2effff2dffff20ffff29ffff2affff25ffff31ffffff07ffff11ffff35ffff13ffff10ffff0cffff12ffff06ffff0fffff08ffff2fffff0dffff09ffff0affff4effff30ffff02ffff03ffff04ffff4fffff53ffff2cffff05ffff52ffff2bffff4dffff51ffff28ffff27ffff49ffff4cffff23ffff50ffff4bffff22ffff44ffff45ffff48ffff46ffff21ffff24ffff1fffff42ffff43ffff4affff1effffff32ffff36,
  0xffff27ffff35ffff2fffff2effff21ffff2affff2bffff26ffff32ffffff08ffff12ffff36ffff14ffff11ffff0dffff13ffff07ffff10ffff09ffff30ffff0effff0affff0bffff4fffff31ffff03ffff04ffff05ffff50ffff54ffff2dffff06ffff53ffff2cffff4effff52ffff29ffff28ffff4affff4dffff24ffff51ffff4cffff23ffff45ffff46ffff49ffff47ffff22ffff25ffff43ffff44ffff20ffff1fffffff33ffff37ffff34ffff38ffff02,
  0xffff30ffff2fffff22ffff2bffff2cffff27ffff33ffffff09ffff13ffff37ffff15ffff12ffff0effff14ffff08ffff11ffff0affff31ffff0fffff0bffff0cffff50ffff32ffff04ffff05ffff06ffff51ffff00ffff2effff07ffff54ffff2dffff4fffff53ffff2affff29ffff4bffff4effff25ffff52ffff4dffff24ffff46ffff47ffff4affff48ffff23ffff26ffff44ffff45ffff20ffffff34ffff03ffff35ffff39ffff38ffff28ffff36ffff01,
  0xffff23ffff2cffff2dffff28ffff34ffffff0affff14ffff38ffff16ffff13ffff0fffff15ffff09ffff12ffff0bffff32ffff10ffff0cffff0dffff51ffff33ffff05ffff06ffff07ffff52ffff01ffff2fffff08ffff00ffff2effff50ffff54ffff2bffff2affff4cffff4fffff26ffff53ffff4effff25ffff47ffff48ffff4bffff49ffff24ffff27ffff45ffff46ffff21ffffff35ffff36ffff3affff02ffff29ffff37ffff39ffff31ffff30ffff04,
  0xffff2effff29ffff35ffffff0bffff15ffff39ffff17ffff14ffff10ffff16ffff0affff13ffff0cffff33ffff11ffff0dffff0effff52ffff34ffff06ffff07ffff08ffff53ffff02ffff30ffff09ffff01ffff2fffff51ffff00ffff2cffff2bffff4dffff50ffff27ffff54ffff4fffff26ffff48ffff49ffff4cffff4affff25ffff28ffff46ffff47ffff22ffffff36ffff37ffff3bffff2affff38ffff3affff32ffff31ffff05ffff24ffff2dffff03,
  0xffff36ffffff0cffff16ffff3affff18ffff15ffff11ffff17ffff0bffff14ffff0dffff34ffff12ffff0effff0fffff53ffff35ffff07ffff08ffff09ffff54ffff03ffff31ffff0affff02ffff30ffff52ffff01ffff2dffff2cffff4effff51ffff28ffff00ffff50ffff27ffff49ffff4affff4dffff4bffff26ffff29ffff47ffff48ffff23ffffff37ffff38ffff3cffff2bffff39ffff33ffff32ffff06ffff25ffff2effff04ffff2fffff2affff24,
  0xdffff17ffff3bffff19ffff16ffff12ffff18ffff0cffff15ffff0effff35ffff13ffff0fffff10ffff54ffff36ffff08ffff09ffff0affff00ffff04ffff32ffff0bffff03ffff31ffff53ffff02ffff2effff2dffff4fffff52ffff29ffff01ffff51ffff28ffff4affff4bffff4effff4cffff27ffff2affff48ffff49ffff24ffffff38ffff39ffff3dffff2cffff3affff34ffff33ffff26ffff2fffff05ffff30ffff2bffff25ffff37ffffffffffff,
  0x3cffff1affff17ffff13ffff19ffff0dffff16ffff0fffff36ffff14ffff10ffff11ffff00ffff37ffff09ffff0affff0bffff01ffff05ffff33ffff0cffff04ffff32ffff54ffff03ffff2fffff2effff50ffff53ffff2affff02ffff52ffff29ffff4bffff4cffff4fffff4dffff28ffff2bffff49ffff4affff25ffffff39ffff3affff3effff2dffff3bffff35ffff34ffff27ffff30ffff31ffff2cffff26ffff38ffffffffffff0effff18ffff3dffff,
  0x18ffff14ffff1affff0effff17ffff10ffff37ffff15ffff11ffff12ffff01ffff38ffff0affff0bffff0cffff02ffff06ffff34ffff0dffff05ffff33ffff00ffff04ffff30ffff2fffff51ffff54ffff2bffff03ffff53ffff2affff4cffff4dffff50ffff4effff29ffff2cffff4affff4bffff26ffffff3affff3bffff3fffff2effff3cffff36ffff35ffff28ffff31ffff32ffff2dffff39ffffffffffff0fffff19ffff13ffff3dffff1bffff3effff,
  0x1bffff0fffff18ffff11ffff38ffff16ffff12ffff13ffff02ffff39ffff0bffff0cffff0dffff03ffff07ffff35ffff0effff06ffff34ffff01ffff05ffff31ffff30ffff52ffff00ffff2cffff04ffff54ffff2bffff4dffff4effff51ffff4fffff2affff2dffff4bffff4cffff27ffffff3bffff3cffff40ffff2fffff3dffff37ffff36ffff29ffff32ffff33ffff2effff3affffff10ffff1affff14ffff3effff1cffff0affff19ffff15ffff17ffff,
  0x19ffff12ffff39ffff17ffff13ffff14ffff03ffff3affff0cffff0dffff0effff04ffff08ffff36ffff0fffff07ffff35ffff02ffff06ffff32ffff31ffff53ffff01ffff2dffff05ffff00ffff2cffff4effff4fffff52ffff50ffff2bffff2effff4cffff4dffff28ffffff3cffff3dffff41ffff30ffff3effff38ffff37ffff2affff33ffff34ffff2fffff3bffffff11ffff1bffff3fffff1dffff15ffff1affff16ffff09ffff1cffff10ffff18ffff,
  0x3affff18ffff14ffff15ffff04ffff3bffff0dffff0effff0fffff05ffff09ffff37ffff10ffff08ffff36ffff03ffff07ffff33ffff32ffff54ffff02ffff2effff06ffff01ffff2dffff4fffff50ffff53ffff51ffff2cffff2fffff4dffff4effff29ffffff3dffff3effff42ffff31ffff3fffff39ffff38ffff2bffff34ffff35ffff30ffff3cffffff12ffff1cffff40ffff1effff1bffff17ffff0cffff1dffff11ffff16ffff1affff13ffff19ffff,
  0x15ffff16ffff05ffff3cffff0effff0fffff10ffff06ffff0affff38ffff11ffff09ffff37ffff04ffff08ffff34ffff33ffff00ffff03ffff2fffff07ffff02ffff2effff50ffff51ffff54ffff52ffff2dffff30ffff4effff4fffff2affffff3effff3fffff43ffff32ffff40ffff3affff39ffff2cffff35ffff36ffff31ffff3dffffff13ffff1dffff41ffff1fffff1cffff18ffff1effff12ffff0bffff1bffff14ffff17ffff3bffff19ffff1affff,
  0x6ffff3dffff0fffff10ffff11ffff07ffff0bffff39ffff12ffff0affff38ffff05ffff09ffff35ffff34ffff01ffff04ffff30ffff08ffff03ffff2fffff51ffff52ffff00ffff53ffff2effff31ffff4fffff50ffff2bffffff3fffff40ffff44ffff33ffff41ffff3bffff3affff2dffff36ffff37ffff32ffff3effffff14ffff1effff42ffff20ffff1dffff19ffff1fffff13ffff1cffff15ffff0effff3cffff1affff18ffff16ffff17ffff1bffff,
  0x10ffff11ffff12ffff08ffff0cffff3affff13ffff0bffff39ffff06ffff0affff36ffff35ffff02ffff05ffff31ffff09ffff04ffff30ffff52ffff53ffff01ffff54ffff2fffff32ffff50ffff51ffff2cffffff40ffff41ffff45ffff34ffff42ffff3cffff3bffff2effff37ffff38ffff33ffff3fffffff15ffff1fffff43ffff21ffff1effff1affff20ffff14ffff1dffff16ffff3dffff1bffff0dffff17ffff18ffff0fffff07ffff3effff1cffff,
  0x13ffff09ffff0dffff3bffff14ffff0cffff3affff07ffff0bffff37ffff36ffff03ffff06ffff32ffff0affff05ffff31ffff53ffff54ffff02ffff00ffff30ffff33ffff51ffff52ffff2dffffff41ffff42ffff46ffff35ffff43ffff3dffff3cffff2fffff38ffff39ffff34ffff40ffffff16ffff20ffff44ffff22ffff1fffff1bffff21ffff15ffff1effff17ffff3effff1cffff18ffff19ffff1affff08ffff3fffff0effff11ffff12ffff10ffff,
  0xeffff3cffff15ffff0dffff3bffff08ffff0cffff38ffff37ffff04ffff07ffff33ffff0bffff06ffff32ffff54ffff00ffff03ffff01ffff31ffff34ffff52ffff53ffff2effffff42ffff43ffff47ffff36ffff44ffff3effff3dffff30ffff39ffff3affff35ffff41ffffff17ffff21ffff45ffff23ffff20ffff1cffff22ffff16ffff1fffff18ffff3fffff1dffff19ffff1affff09ffff40ffff11ffff12ffff13ffff1bffff14ffff0affff0fffff,
  0x16ffff0effff3cffff09ffff0dffff39ffff38ffff05ffff08ffff34ffff0cffff07ffff33ffff00ffff01ffff04ffff02ffff32ffff35ffff53ffff54ffff2fffffff43ffff44ffff48ffff37ffff45ffff3fffff3effff31ffff3affff3bffff36ffff42ffffff18ffff22ffff46ffff24ffff21ffff1dffff23ffff17ffff20ffff19ffff40ffff1effff1affff1bffff0affff41ffff13ffff14ffff10ffff15ffff0bffff1cffff0fffff3dffff12ffff,
  0x3dffff0affff0effff3affff39ffff06ffff09ffff35ffff0dffff08ffff34ffff01ffff02ffff05ffff03ffff33ffff36ffff54ffff00ffff30ffffff44ffff45ffff49ffff38ffff46ffff40ffff3fffff32ffff3bffff3cffff37ffff43ffffff19ffff23ffff47ffff25ffff22ffff1effff24ffff18ffff21ffff1affff41ffff1fffff1bffff1cffff0bffff42ffff14ffff15ffff16ffff0cffff13ffff10ffff3effff1dffff17ffff0fffff11ffff,
  0xfffff3bffff3affff07ffff0affff36ffff0effff09ffff35ffff02ffff03ffff06ffff04ffff34ffff37ffff00ffff01ffff31ffffff45ffff46ffff4affff39ffff47ffff41ffff40ffff33ffff3cffff3dffff38ffff44ffffff1affff24ffff48ffff26ffff23ffff1fffff25ffff19ffff22ffff1bffff42ffff20ffff1cffff1dffff0cffff43ffff15ffff16ffff17ffff0dffff11ffff3fffff12ffff18ffff10ffff08ffff3effff0bffff14ffff,
  0x3bffff08ffff0bffff37ffff0fffff0affff36ffff03ffff04ffff07ffff05ffff35ffff38ffff01ffff02ffff32ffffff46ffff47ffff4bffff3affff48ffff42ffff41ffff34ffff3dffff3effff39ffff45ffffff1bffff25ffff49ffff27ffff24ffff20ffff26ffff1affff23ffff1cffff43ffff21ffff1dffff1effff0dffff44ffff16ffff17ffff18ffff0effff12ffff40ffff19ffff11ffff09ffff3fffff0cffff15ffff10ffff3cffff13ffff,
  0xcffff38ffff10ffff0bffff37ffff04ffff05ffff08ffff06ffff36ffff39ffff02ffff03ffff33ffffff47ffff48ffff4cffff3bffff49ffff43ffff42ffff35ffff3effff3fffff3affff46ffffff1cffff26ffff4affff28ffff25ffff21ffff27ffff1bffff24ffff1dffff44ffff22ffff1effff1fffff0effff45ffff17ffff18ffff19ffff0fffff13ffff41ffff1affff12ffff40ffff0dffff0affff11ffff3dffff14ffff3cffff09ffff16ffff,
  0x11ffff0cffff38ffff05ffff06ffff09ffff07ffff37ffff3affff03ffff04ffff34ffffff48ffff49ffff4dffff3cffff4affff44ffff43ffff36ffff3fffff40ffff3bffff47ffffff1dffff27ffff4bffff29ffff26ffff22ffff28ffff1cffff25ffff1effff45ffff23ffff1fffff20ffff0fffff46ffff18ffff19ffff1affff10ffff14ffff42ffff1bffff13ffff41ffff0effff12ffff3effff17ffff3dffff0affff0bffff0dffff39ffff15ffff,
  0x39ffff06ffff07ffff0affff08ffff38ffff3bffff04ffff05ffff35ffffff49ffff4affff4effff3dffff4bffff45ffff44ffff37ffff40ffff41ffff3cffff48ffffff1effff28ffff4cffff2affff27ffff23ffff29ffff1dffff26ffff1fffff46ffff24ffff20ffff21ffff10ffff47ffff19ffff1affff1bffff11ffff15ffff43ffff1cffff14ffff42ffff0fffff13ffff3fffff3effff0bffff16ffff0effff3affff0cffff12ffff0dffff09ffff,
  0x8ffff0bffff09ffff39ffff3cffff05ffff06ffff36ffffff4affff4bffff4fffff3effff4cffff46ffff45ffff38ffff41ffff42ffff3dffff49ffffff1fffff29ffff4dffff2bffff28ffff24ffff2affff1effff27ffff20ffff47ffff25ffff21ffff22ffff11ffff48ffff1affff1bffff1cffff12ffff16ffff44ffff1dffff15ffff43ffff10ffff14ffff40ffff3fffff0cffff0fffff3bffff19ffff13ffff0effff0dffff3affff07ffff0affff,
  0xaffff3affff3dffff06ffff07ffff37ffffff4bffff4cffff50ffff3fffff4dffff47ffff46ffff39ffff42ffff43ffff3effff4affffff20ffff2affff4effff2cffff29ffff25ffff2bffff1fffff28ffff21ffff48ffff26ffff22ffff23ffff12ffff49ffff1bffff1cffff1dffff13ffff17ffff45ffff1effff16ffff44ffff11ffff15ffff41ffff40ffff0dffff10ffff3cffff14ffff0fffff18ffff3bffff08ffff1affff09ffff0cffff0bffff,
  0x3effff07ffff08ffff38ffffff4cffff4dffff51ffff40ffff4effff48ffff47ffff3affff43ffff44ffff3fffff4bffffff21ffff2bffff4fffff2dffff2affff26ffff2cffff20ffff29ffff22ffff49ffff27ffff23ffff24ffff13ffff4affff1cffff1dffff1effff14ffff18ffff46ffff1fffff17ffff45ffff12ffff16ffff42ffff41ffff0effff11ffff3dffff15ffff10ffff3cffff09ffff0fffff0affff0dffff19ffff0bffff3bffff0cffff,
  0x9ffff39ffffff4dffff4effff52ffff41ffff4fffff49ffff48ffff3bffff44ffff45ffff40ffff4cffffff22ffff2cffff50ffff2effff2bffff27ffff2dffff21ffff2affff23ffff4affff28ffff24ffff25ffff14ffff4bffff1dffff1effff1fffff15ffff19ffff47ffff20ffff18ffff46ffff13ffff17ffff43ffff42ffff0fffff12ffff3effff16ffff11ffff3dffff0affff0bffff0effff1cffff0cffff3cffff10ffff3fffff08ffff0dffff,
  0xff4effff4fffff53ffff42ffff50ffff4affff49ffff3cffff45ffff46ffff41ffff4dffffff23ffff2dffff51ffff2fffff2cffff28ffff2effff22ffff2bffff24ffff4bffff29ffff25ffff26ffff15ffff4cffff1effff1fffff20ffff16ffff1affff48ffff21ffff19ffff47ffff14ffff18ffff44ffff43ffff10ffff13ffff3fffff17ffff12ffff3effff0bffff0cffff0fffff0dffff3dffff1bffff40ffff09ffff11ffff0affff3affff0effff,
  0xff54ffff43ffff51ffff4bffff4affff3dffff46ffff47ffff42ffff4effffff24ffff2effff52ffff30ffff2dffff29ffff2fffff23ffff2cffff25ffff4cffff2affff26ffff27ffff16ffff4dffff1fffff20ffff21ffff17ffff1bffff49ffff22ffff1affff48ffff15ffff19ffff45ffff44ffff11ffff14ffff40ffff18ffff13ffff3fffff0cffff0dffff10ffff0effff3effff41ffff0affff3cffff0bffff3bffff12ffffff4fffff50ffff53ff,
  0xff52ffff4cffff4bffff3effff47ffff48ffff43ffff4fffffff25ffff2fffff53ffff31ffff2effff2affff30ffff24ffff2dffff26ffff4dffff2bffff27ffff28ffff17ffff4effff20ffff21ffff22ffff18ffff1cffff4affff23ffff1bffff49ffff16ffff1affff46ffff45ffff12ffff15ffff41ffff19ffff14ffff40ffff0dffff0effff11ffff0fffff3fffff42ffff0bffff0cffff3cffff3bffffff50ffff51ffff1fffff00ffff44ffff54ff,
  0xff4cffff3fffff48ffff49ffff44ffff50ffffff26ffff30ffff54ffff32ffff2fffff2bffff31ffff25ffff2effff27ffff4effff2cffff28ffff29ffff18ffff4fffff21ffff22ffff23ffff19ffff1dffff4bffff24ffff1cffff4affff17ffff1bffff47ffff46ffff13ffff16ffff42ffff1affff15ffff41ffff0effff0fffff12ffff10ffff40ffff43ffff0cffff0dffff3dffffff51ffff52ffff00ffff01ffff45ffff1effff53ffff4dffff20ff,
  0xff49ffff4affff45ffff51ffffff27ffff31ffff00ffff33ffff30ffff2cffff32ffff26ffff2fffff28ffff4fffff2dffff29ffff2affff19ffff50ffff22ffff23ffff24ffff1affff1effff4cffff25ffff1dffff4bffff18ffff1cffff48ffff47ffff14ffff17ffff43ffff1bffff16ffff42ffff0fffff10ffff13ffff11ffff41ffff44ffff0dffff0effff3effffff52ffff53ffff02ffff46ffff01ffff54ffff4effff21ffff4dffff40ffff1fff,
  0xff46ffff52ffffff28ffff32ffff01ffff34ffff31ffff2dffff33ffff27ffff30ffff29ffff50ffff2effff2affff2bffff1affff51ffff23ffff24ffff25ffff1bffff1fffff4dffff26ffff1effff4cffff19ffff1dffff49ffff48ffff15ffff18ffff44ffff1cffff17ffff43ffff10ffff11ffff14ffff12ffff42ffff45ffff0effff0fffff3fffffff53ffff54ffff03ffff47ffff00ffff4fffff22ffff4effff41ffff20ffff4affff4bffff40ff,
  0xffff29ffff33ffff02ffff35ffff32ffff2effff34ffff28ffff31ffff2affff51ffff2fffff2bffff2cffff1bffff52ffff24ffff25ffff26ffff1cffff20ffff4effff27ffff1fffff4dffff1affff1effff4affff49ffff16ffff19ffff45ffff1dffff18ffff44ffff11ffff12ffff15ffff13ffff43ffff46ffff0fffff10ffff40ffffff54ffff00ffff04ffff48ffff01ffff50ffff4fffff42ffff21ffff4bffff4cffff23ffff47ffff53ffff41ff,
  0xffff03ffff36ffff33ffff2fffff35ffff29ffff32ffff2bffff52ffff30ffff2cffff2dffff1cffff53ffff25ffff26ffff27ffff1dffff21ffff4fffff28ffff20ffff4effff1bffff1fffff4bffff4affff17ffff1affff46ffff1effff19ffff45ffff12ffff13ffff16ffff14ffff44ffff47ffff10ffff11ffff41ffffff00ffff01ffff05ffff49ffff02ffff51ffff50ffff43ffff4cffff4dffff42ffff48ffff54ffff22ffffff2affff34ffff38,
  0xffff34ffff30ffff36ffff2affff33ffff2cffff53ffff31ffff2dffff2effff1dffff54ffff26ffff27ffff28ffff1effff22ffff50ffff29ffff21ffff4fffff1cffff20ffff4cffff4bffff18ffff1bffff47ffff1fffff1affff46ffff13ffff14ffff17ffff15ffff45ffff48ffff11ffff12ffff42ffffff01ffff02ffff06ffff4affff03ffff52ffff51ffff44ffff4dffff4effff49ffff00ffff41ffffff2bffff35ffff2fffff04ffff37ffff05,
  0xffff37ffff2bffff34ffff2dffff54ffff32ffff2effff2fffff1effff00ffff27ffff28ffff29ffff1fffff23ffff51ffff2affff22ffff50ffff1dffff21ffff4dffff4cffff19ffff1cffff48ffff20ffff1bffff47ffff14ffff15ffff18ffff16ffff46ffff49ffff12ffff13ffff43ffffff02ffff03ffff07ffff4bffff04ffff53ffff52ffff45ffff4effff4fffff4affff01ffffff2cffff36ffff33ffff05ffff38ffff06ffff35ffff31ffff30,
  0xffff35ffff2effff00ffff33ffff2fffff30ffff1fffff01ffff28ffff29ffff2affff20ffff24ffff52ffff2bffff23ffff51ffff1effff22ffff4effff4dffff1affff1dffff49ffff21ffff1cffff48ffff15ffff16ffff19ffff17ffff47ffff4affff13ffff14ffff44ffffff03ffff04ffff08ffff4cffff05ffff54ffff53ffff46ffff4fffff50ffff4bffff02ffffff2dffff37ffff06ffff39ffff07ffff36ffff32ffff34ffff38ffff2cffff31,
  0xffff01ffff34ffff30ffff31ffff20ffff02ffff29ffff2affff2bffff21ffff25ffff53ffff2cffff24ffff52ffff1fffff23ffff4fffff4effff1bffff1effff4affff22ffff1dffff49ffff16ffff17ffff1affff18ffff48ffff4bffff14ffff15ffff45ffffff04ffff05ffff09ffff4dffff06ffff00ffff54ffff47ffff50ffff51ffff4cffff03ffffff2effff38ffff07ffff3affff37ffff33ffff28ffff39ffff2dffff35ffff36ffff2fffff32,
  0xffff31ffff32ffff21ffff03ffff2affff2bffff2cffff22ffff26ffff54ffff2dffff25ffff53ffff20ffff24ffff50ffff4fffff1cffff1fffff4bffff23ffff1effff4affff17ffff18ffff1bffff19ffff49ffff4cffff15ffff16ffff46ffffff05ffff06ffff0affff4effff07ffff01ffff00ffff48ffff51ffff52ffff4dffff04ffffff2fffff39ffff08ffff3bffff38ffff34ffff3affff2effff27ffff37ffff30ffff36ffff02ffff35ffff33,
  0xffff22ffff04ffff2bffff2cffff2dffff23ffff27ffff00ffff2effff26ffff54ffff21ffff25ffff51ffff50ffff1dffff20ffff4cffff24ffff1fffff4bffff18ffff19ffff1cffff1affff4affff4dffff16ffff17ffff47ffffff06ffff07ffff0bffff4fffff08ffff02ffff01ffff49ffff52ffff53ffff4effff05ffffff30ffff3affff09ffff3cffff39ffff35ffff3bffff2fffff38ffff31ffff34ffff03ffff36ffff2affff32ffff33ffff37,
  0xffff2cffff2dffff2effff24ffff28ffff01ffff2fffff27ffff00ffff22ffff26ffff52ffff51ffff1effff21ffff4dffff25ffff20ffff4cffff19ffff1affff1dffff1bffff4bffff4effff17ffff18ffff48ffffff07ffff08ffff0cffff50ffff09ffff03ffff02ffff4affff53ffff54ffff4fffff06ffffff31ffff3bffff0affff3dffff3affff36ffff3cffff30ffff39ffff32ffff04ffff37ffff35ffff33ffff34ffff29ffff23ffff05ffff2b,
  0xffff2fffff25ffff29ffff02ffff30ffff28ffff01ffff23ffff27ffff53ffff52ffff1fffff22ffff4effff26ffff21ffff4dffff1affff1bffff1effff1cffff4cffff4fffff18ffff19ffff49ffffff08ffff09ffff0dffff51ffff0affff04ffff03ffff4bffff54ffff00ffff50ffff07ffffff32ffff3cffff0bffff3effff3bffff37ffff3dffff31ffff3affff33ffff05ffff38ffff34ffff35ffff36ffff24ffff06ffff2cffff2dffff2effff2a,
  0xffff2affff03ffff31ffff29ffff02ffff24ffff28ffff54ffff53ffff20ffff23ffff4fffff27ffff22ffff4effff1bffff1cffff1fffff1dffff4dffff50ffff19ffff1affff4affffff09ffff0affff0effff52ffff0bffff05ffff04ffff4cffff00ffff01ffff51ffff08ffffff33ffff3dffff0cffff3fffff3cffff38ffff3effff32ffff3bffff34ffff06ffff39ffff35ffff36ffff25ffff07ffff37ffff2effff2fffff2bffff30ffff26ffff2d,
  0xffff32ffff2affff03ffff25ffff29ffff00ffff54ffff21ffff24ffff50ffff28ffff23ffff4fffff1cffff1dffff20ffff1effff4effff51ffff1affff1bffff4bffffff0affff0bffff0fffff53ffff0cffff06ffff05ffff4dffff01ffff02ffff52ffff09ffffff34ffff3effff0dffff40ffff3dffff39ffff3fffff33ffff3cffff35ffff07ffff3affff36ffff37ffff26ffff08ffff2fffff30ffff38ffff31ffff27ffff2effff2bffff04ffff2c,
  0xffff04ffff26ffff2affff01ffff00ffff22ffff25ffff51ffff29ffff24ffff50ffff1dffff1effff21ffff1fffff4fffff52ffff1bffff1cffff4cffffff0bffff0cffff10ffff54ffff0dffff07ffff06ffff4effff02ffff03ffff53ffff0affffff35ffff3fffff0effff41ffff3effff3affff40ffff34ffff3dffff36ffff08ffff3bffff37ffff38ffff27ffff09ffff30ffff31ffff32ffff28ffff39ffff2cffff05ffff2dffff33ffff2bffff2f,
  0xffff2bffff02ffff01ffff23ffff26ffff52ffff2affff25ffff51ffff1effff1fffff22ffff20ffff50ffff53ffff1cffff1dffff4dffffff0cffff0dffff11ffff00ffff0effff08ffff07ffff4fffff03ffff04ffff54ffff0bffffff36ffff40ffff0fffff42ffff3fffff3bffff41ffff35ffff3effff37ffff09ffff3cffff38ffff39ffff28ffff0affff31ffff32ffff33ffff29ffff2dffff06ffff30ffff34ffff2cffff24ffff05ffff27ffff2e,
  0xffff02ffff24ffff27ffff53ffff2bffff26ffff52ffff1fffff20ffff23ffff21ffff51ffff54ffff1dffff1effff4effffff0dffff0effff12ffff01ffff0fffff09ffff08ffff50ffff04ffff05ffff00ffff0cffffff37ffff41ffff10ffff43ffff40ffff3cffff42ffff36ffff3fffff38ffff0affff3dffff39ffff3affff29ffff0bffff32ffff33ffff34ffff2affff2effff07ffff35ffff2dffff2fffff06ffff28ffff31ffff2cffff03ffff25,
  0xffff28ffff54ffff2cffff27ffff53ffff20ffff21ffff24ffff22ffff52ffff00ffff1effff1fffff4fffffff0effff0fffff13ffff02ffff10ffff0affff09ffff51ffff05ffff06ffff01ffff0dffffff38ffff42ffff11ffff44ffff41ffff3dffff43ffff37ffff40ffff39ffff0bffff3effff3affff3bffff2affff0cffff33ffff34ffff35ffff2bffff2fffff08ffff36ffff2effff07ffff29ffff32ffff2dffff04ffff30ffff03ffff25ffff26,
  0xffff2dffff28ffff54ffff21ffff22ffff25ffff23ffff53ffff01ffff1fffff20ffff50ffffff0fffff10ffff14ffff03ffff11ffff0bffff0affff52ffff06ffff07ffff02ffff0effffff39ffff43ffff12ffff45ffff42ffff3effff44ffff38ffff41ffff3affff0cffff3fffff3bffff3cffff2bffff0dffff34ffff35ffff36ffff2cffff30ffff09ffff37ffff2fffff08ffff2affff2effff05ffff31ffff04ffff26ffff33ffff29ffff00ffff27,
  0xffff00ffff22ffff23ffff26ffff24ffff54ffff02ffff20ffff21ffff51ffffff10ffff11ffff15ffff04ffff12ffff0cffff0bffff53ffff07ffff08ffff03ffff0fffffff3affff44ffff13ffff46ffff43ffff3fffff45ffff39ffff42ffff3bffff0dffff40ffff3cffff3dffff2cffff0effff35ffff36ffff37ffff2dffff31ffff0affff38ffff30ffff09ffff2bffff2fffff06ffff05ffff27ffff25ffff2affff01ffff32ffff2effff29ffff28,
  0xffff24ffff27ffff25ffff00ffff03ffff21ffff22ffff52ffffff11ffff12ffff16ffff05ffff13ffff0dffff0cffff54ffff08ffff09ffff04ffff10ffffff3bffff45ffff14ffff47ffff44ffff40ffff46ffff3affff43ffff3cffff0effff41ffff3dffff3effff2dffff0fffff36ffff37ffff38ffff2effff32ffff0bffff39ffff31ffff0affff2cffff30ffff07ffff06ffff28ffff2bffff02ffff29ffff2fffff2affff26ffff01ffff23ffff35,
  0xffff26ffff01ffff04ffff22ffff23ffff53ffffff12ffff13ffff17ffff06ffff14ffff0effff0dffff00ffff09ffff0affff05ffff11ffffff3cffff46ffff15ffff48ffff45ffff41ffff47ffff3bffff44ffff3dffff0fffff42ffff3effff3fffff2effff10ffff37ffff38ffff39ffff2fffff33ffff0cffff3affff32ffff0bffff2dffff31ffff08ffff07ffff29ffff2cffff03ffff30ffff2bffff2affff02ffff24ffff27ffff25ffff28ffff34,
  0xffff05ffff23ffff24ffff54ffffff13ffff14ffff18ffff07ffff15ffff0fffff0effff01ffff0affff0bffff06ffff12ffffff3dffff47ffff16ffff49ffff46ffff42ffff48ffff3cffff45ffff3effff10ffff43ffff3fffff40ffff2fffff11ffff38ffff39ffff3affff30ffff34ffff0dffff3bffff33ffff0cffff2effff32ffff09ffff08ffff2affff2dffff04ffff31ffff2cffff03ffff25ffff2bffff26ffff29ffff28ffff27ffff02ffff00,
  0xffff25ffff00ffffff14ffff15ffff19ffff08ffff16ffff10ffff0fffff02ffff0bffff0cffff07ffff13ffffff3effff48ffff17ffff4affff47ffff43ffff49ffff3dffff46ffff3fffff11ffff44ffff40ffff41ffff30ffff12ffff39ffff3affff3bffff31ffff35ffff0effff3cffff34ffff0dffff2fffff33ffff0affff09ffff2bffff2effff05ffff32ffff2dffff04ffff26ffff27ffff2affff2cffff28ffff03ffff01ffff06ffff24ffff29,
  0xffffff15ffff16ffff1affff09ffff17ffff11ffff10ffff03ffff0cffff0dffff08ffff14ffffff3fffff49ffff18ffff4bffff48ffff44ffff4affff3effff47ffff40ffff12ffff45ffff41ffff42ffff31ffff13ffff3affff3bffff3cffff32ffff36ffff0fffff3dffff35ffff0effff30ffff34ffff0bffff0affff2cffff2fffff06ffff33ffff2effff05ffff27ffff28ffff2bffff29ffff04ffff2dffff07ffff25ffff02ffff26ffff01ffff23,
  0x17ffff1bffff0affff18ffff12ffff11ffff04ffff0dffff0effff09ffff15ffffff40ffff4affff19ffff4cffff49ffff45ffff4bffff3fffff48ffff41ffff13ffff46ffff42ffff43ffff32ffff14ffff3bffff3cffff3dffff33ffff37ffff10ffff3effff36ffff0fffff31ffff35ffff0cffff0bffff2dffff30ffff07ffff34ffff2fffff06ffff28ffff29ffff2cffff2affff05ffff08ffff26ffff2effff27ffff02ffff03ffffff16ffff3affff,
  0xbffff19ffff13ffff12ffff05ffff0effff0fffff0affff16ffffff41ffff4bffff1affff4dffff4affff46ffff4cffff40ffff49ffff42ffff14ffff47ffff43ffff44ffff33ffff15ffff3cffff3dffff3effff34ffff38ffff11ffff3fffff37ffff10ffff32ffff36ffff0dffff0cffff2effff31ffff08ffff35ffff30ffff07ffff29ffff2affff2dffff2bffff06ffff09ffff27ffff28ffff03ffff04ffffff17ffff3bffff18ffff1cffff39ffff,
  0x14ffff13ffff06ffff0fffff10ffff0bffff17ffffff42ffff4cffff1bffff4effff4bffff47ffff4dffff41ffff4affff43ffff15ffff48ffff44ffff45ffff34ffff16ffff3dffff3effff3fffff35ffff39ffff12ffff40ffff38ffff11ffff33ffff37ffff0effff0dffff2fffff32ffff09ffff36ffff31ffff08ffff2affff2bffff2effff2cffff07ffff0affff28ffff29ffff04ffffff18ffff1effff19ffff1dffff3affff0cffff1affff3cffff,
  0x7ffff10ffff11ffff0cffff18ffffff43ffff4dffff1cffff4fffff4cffff48ffff4effff42ffff4bffff44ffff16ffff49ffff45ffff46ffff35ffff17ffff3effff3fffff40ffff36ffff3affff13ffff41ffff39ffff12ffff34ffff38ffff0fffff0effff30ffff33ffff0affff37ffff32ffff09ffff2bffff2cffff2fffff2dffff08ffff0bffff29ffff2affff05ffffff19ffff1affff1effff1dffff0dffff1bffff3dffff15ffff14ffff3bffff,
  0x12ffff0dffff19ffffff44ffff4effff1dffff50ffff4dffff49ffff4fffff43ffff4cffff45ffff17ffff4affff46ffff47ffff36ffff18ffff3fffff40ffff41ffff37ffff3bffff14ffff42ffff3affff13ffff35ffff39ffff10ffff0fffff31ffff34ffff0bffff38ffff33ffff0affff2cffff2dffff30ffff2effff09ffff0cffff2affff2bffff06ffffff1affff1bffff1fffff0effff1cffff3effff16ffff15ffff3cffff08ffff11ffff07ffff,
  0x1affffff45ffff4fffff1effff51ffff4effff4affff50ffff44ffff4dffff46ffff18ffff4bffff47ffff48ffff37ffff19ffff40ffff41ffff42ffff38ffff3cffff15ffff43ffff3bffff14ffff36ffff3affff11ffff10ffff32ffff35ffff0cffff39ffff34ffff0bffff2dffff2effff31ffff2fffff0affff0dffff2bffff2cffff07ffffff1bffff1cffff20ffff0fffff1dffff17ffff16ffff3dffff09ffff12ffff3fffff13ffff0effff08ffff,
  0xff50ffff1fffff52ffff4fffff4bffff51ffff45ffff4effff47ffff19ffff4cffff48ffff49ffff38ffff1affff41ffff42ffff43ffff39ffff3dffff16ffff44ffff3cffff15ffff37ffff3bffff12ffff11ffff33ffff36ffff0dffff3affff35ffff0cffff2effff2fffff32ffff30ffff0bffff0effff2cffff2dffff08ffffff1cffff1dffff21ffff10ffff1effff18ffff17ffff0affff13ffff40ffff14ffff0fffff3effff1bffffff46ffff4dff,
  0xff53ffff50ffff4cffff52ffff46ffff4fffff48ffff1affff4dffff49ffff4affff39ffff1bffff42ffff43ffff44ffff3affff3effff17ffff45ffff3dffff16ffff38ffff3cffff13ffff12ffff34ffff37ffff0effff3bffff36ffff0dffff2fffff30ffff33ffff31ffff0cffff0fffff2dffff2effff09ffffff1dffff1effff22ffff11ffff1fffff19ffff18ffff0bffff14ffff15ffff10ffff3fffff1cffffff47ffff4bffff51ffff20ffff21ff,
  0xff4dffff53ffff47ffff50ffff49ffff1bffff4effff4affff4bffff3affff1cffff43ffff44ffff45ffff3bffff3fffff18ffff46ffff3effff17ffff39ffff3dffff14ffff13ffff35ffff38ffff0fffff3cffff37ffff0effff30ffff31ffff34ffff32ffff0dffff10ffff2effff2fffff0affffff1effff1fffff23ffff12ffff20ffff1affff19ffff0cffff15ffff16ffff11ffff1dffffff48ffff24ffff52ffff21ffff4cffff54ffff51ffff22ff,
  0xff48ffff51ffff4affff1cffff4fffff4bffff4cffff3bffff1dffff44ffff45ffff46ffff3cffff40ffff19ffff47ffff3fffff18ffff3affff3effff15ffff14ffff36ffff39ffff10ffff3dffff38ffff0fffff31ffff32ffff35ffff33ffff0effff11ffff2fffff30ffff0bffffff1fffff20ffff24ffff13ffff21ffff1bffff1affff0dffff16ffff17ffff12ffff1effffff49ffff53ffff22ffff23ffff00ffff52ffff43ffff4effff54ffff50ff,
  0xff4bffff1dffff50ffff4cffff4dffff3cffff1effff45ffff46ffff47ffff3dffff41ffff1affff48ffff40ffff19ffff3bffff3fffff16ffff15ffff37ffff3affff11ffff3effff39ffff10ffff32ffff33ffff36ffff34ffff0fffff12ffff30ffff31ffff0cffffff20ffff21ffff25ffff14ffff22ffff1cffff1bffff0effff17ffff18ffff13ffff1fffffff4affff54ffff23ffff01ffff53ffff4effff4fffff00ffff42ffff49ffff52ffff51ff,
  0xff51ffff4dffff4effff3dffff1fffff46ffff47ffff48ffff3effff42ffff1bffff49ffff41ffff1affff3cffff40ffff17ffff16ffff38ffff3bffff12ffff3fffff3affff11ffff33ffff34ffff37ffff35ffff10ffff13ffff31ffff32ffff0dffffff21ffff22ffff26ffff15ffff23ffff1dffff1cffff0fffff18ffff19ffff14ffff20ffffff4bffff00ffff24ffff02ffff54ffff50ffff01ffff45ffff4affff53ffff4fffff4cffff1effff52ff,
  0xff4fffff3effff20ffff47ffff48ffff49ffff3fffff43ffff1cffff4affff42ffff1bffff3dffff41ffff18ffff17ffff39ffff3cffff13ffff40ffff3bffff12ffff34ffff35ffff38ffff36ffff11ffff14ffff32ffff33ffff0effffff22ffff23ffff27ffff16ffff24ffff1effff1dffff10ffff19ffff1affff15ffff21ffffff4cffff01ffff25ffff03ffff00ffff51ffff02ffff4bffff54ffff44ffff4dffff1fffff53ffff52ffff4effff46ff,
  0xff21ffff48ffff49ffff4affff40ffff44ffff1dffff4bffff43ffff1cffff3effff42ffff19ffff18ffff3affff3dffff14ffff41ffff3cffff13ffff35ffff36ffff39ffff37ffff12ffff15ffff33ffff34ffff0fffffff23ffff24ffff28ffff17ffff25ffff1fffff1effff11ffff1affff1bffff16ffff22ffffff4dffff02ffff26ffff04ffff01ffff52ffff03ffff4cffff00ffff4effff20ffff47ffff53ffff4fffff54ffff50ffff3fffff45ff,
  0xff4affff4bffff41ffff45ffff1effff4cffff44ffff1dffff3fffff43ffff1affff19ffff3bffff3effff15ffff42ffff3dffff14ffff36ffff37ffff3affff38ffff13ffff16ffff34ffff35ffff10ffffff24ffff25ffff29ffff18ffff26ffff20ffff1fffff12ffff1bffff1cffff17ffff23ffffff4effff03ffff27ffff05ffff02ffff53ffff04ffff4dffff01ffff4fffff21ffff54ffff50ffff46ffff51ffff40ffff52ffff22ffff49ffff48ff,
  0xff42ffff46ffff1fffff4dffff45ffff1effff40ffff44ffff1bffff1affff3cffff3fffff16ffff43ffff3effff15ffff37ffff38ffff3bffff39ffff14ffff17ffff35ffff36ffff11ffffff25ffff26ffff2affff19ffff27ffff21ffff20ffff13ffff1cffff1dffff18ffff24ffffff4fffff04ffff28ffff06ffff03ffff54ffff05ffff4effff02ffff50ffff22ffff00ffff51ffff52ffff41ffff53ffff23ffff4affff49ffff4bffff4cffff47ff,
  0xff20ffff4effff46ffff1fffff41ffff45ffff1cffff1bffff3dffff40ffff17ffff44ffff3fffff16ffff38ffff39ffff3cffff3affff15ffff18ffff36ffff37ffff12ffffff26ffff27ffff2bffff1affff28ffff22ffff21ffff14ffff1dffff1effff19ffff25ffffff50ffff05ffff29ffff07ffff04ffff00ffff06ffff4fffff03ffff51ffff23ffff01ffff52ffff53ffff42ffff24ffff4bffff54ffff4cffff4dffff48ffff43ffff47ffff4aff,
  0xff47ffff20ffff42ffff46ffff1dffff1cffff3effff41ffff18ffff45ffff40ffff17ffff39ffff3affff3dffff3bffff16ffff19ffff37ffff38ffff13ffffff27ffff28ffff2cffff1bffff29ffff23ffff22ffff15ffff1effff1fffff1affff26ffffff51ffff06ffff2affff08ffff05ffff01ffff07ffff50ffff04ffff52ffff24ffff02ffff53ffff54ffff43ffff25ffff4cffff4dffff4effff4bffff44ffff48ffff00ffff21ffff4fffff49ff,
  0xff43ffff47ffff1effff1dffff3fffff42ffff19ffff46ffff41ffff18ffff3affff3bffff3effff3cffff17ffff1affff38ffff39ffff14ffffff28ffff29ffff2dffff1cffff2affff24ffff23ffff16ffff1fffff20ffff1bffff27ffffff52ffff07ffff2bffff09ffff06ffff02ffff08ffff51ffff05ffff53ffff25ffff03ffff54ffff00ffff44ffff26ffff4dffff4effff4fffff45ffff49ffff4affff22ffff50ffff40ffff48ffff21ffff4cff,
  0xff1fffff1effff40ffff43ffff1affff47ffff42ffff19ffff3bffff3cffff3fffff3dffff18ffff1bffff39ffff3affff15ffffff29ffff2affff2effff1dffff2bffff25ffff24ffff17ffff20ffff21ffff1cffff28ffffff53ffff08ffff2cffff0affff07ffff03ffff09ffff52ffff06ffff54ffff26ffff04ffff00ffff01ffff45ffff27ffff4effff4fffff50ffff46ffff4affff23ffff51ffff4dffff49ffff22ffff41ffff44ffff48ffff4bff,
  0xff41ffff44ffff1bffff48ffff43ffff1affff3cffff3dffff40ffff3effff19ffff1cffff3affff3bffff16ffffff2affff2bffff2fffff1effff2cffff26ffff25ffff18ffff21ffff22ffff1dffff29ffffff54ffff09ffff2dffff0bffff08ffff04ffff0affff53ffff07ffff00ffff27ffff05ffff01ffff02ffff46ffff28ffff4fffff50ffff51ffff47ffff4bffff24ffff52ffff4affff23ffff4cffff45ffff49ffff4effff20ffff1fffff3fff,
  0xff1cffff49ffff44ffff1bffff3dffff3effff41ffff3fffff1affff1dffff3bffff3cffff17ffffff2bffff2cffff30ffff1fffff2dffff27ffff26ffff19ffff22ffff23ffff1effff2affffff00ffff0affff2effff0cffff09ffff05ffff0bffff54ffff08ffff01ffff28ffff06ffff02ffff03ffff47ffff29ffff50ffff51ffff52ffff48ffff4cffff25ffff53ffff4bffff24ffff46ffff4affff43ffff21ffff20ffff4dffff42ffff45ffff4fff,
  0xff45ffff1cffff3effff3fffff42ffff40ffff1bffff1effff3cffff3dffff18ffffff2cffff2dffff31ffff20ffff2effff28ffff27ffff1affff23ffff24ffff1fffff2bffffff01ffff0bffff2fffff0dffff0affff06ffff0cffff00ffff09ffff02ffff29ffff07ffff03ffff04ffff48ffff2affff51ffff52ffff53ffff49ffff4dffff26ffff54ffff4cffff25ffff47ffff4bffff22ffff21ffff50ffff43ffff46ffff44ffff1dffff4affff4eff,
  0xff3fffff40ffff43ffff41ffff1cffff1fffff3dffff3effff19ffffff2dffff2effff32ffff21ffff2fffff29ffff28ffff1bffff24ffff25ffff20ffff2cffffff02ffff0cffff30ffff0effff0bffff07ffff0dffff01ffff0affff03ffff2affff08ffff04ffff05ffff49ffff2bffff52ffff53ffff54ffff4affff4effff27ffff00ffff4dffff26ffff48ffff4cffff23ffff22ffff44ffff47ffff4fffff1effff4bffff51ffff46ffff1dffff42ff,
  0xff44ffff42ffff1dffff20ffff3effff3fffff1affffff2effff2fffff33ffff22ffff30ffff2affff29ffff1cffff25ffff26ffff21ffff2dffffff03ffff0dffff31ffff0fffff0cffff08ffff0effff02ffff0bffff04ffff2bffff09ffff05ffff06ffff4affff2cffff53ffff54ffff00ffff4bffff4fffff28ffff01ffff4effff27ffff49ffff4dffff24ffff23ffff45ffff48ffff1fffff4cffff52ffff47ffff1effff50ffff40ffff41ffff43ff,
  0xff1effff21ffff3fffff40ffff1bffffff2fffff30ffff34ffff23ffff31ffff2bffff2affff1dffff26ffff27ffff22ffff2effffff04ffff0effff32ffff10ffff0dffff09ffff0fffff03ffff0cffff05ffff2cffff0affff06ffff07ffff4bffff2dffff54ffff00ffff01ffff4cffff50ffff29ffff02ffff4fffff28ffff4affff4effff25ffff24ffff46ffff49ffff20ffff4dffff48ffff1fffff51ffff41ffff42ffff47ffff45ffff43ffff44ff,
  0xff40ffff41ffff1cffffff30ffff31ffff35ffff24ffff32ffff2cffff2bffff1effff27ffff28ffff23ffff2fffffff05ffff0fffff33ffff11ffff0effff0affff10ffff04ffff0dffff06ffff2dffff0bffff07ffff08ffff4cffff2effff00ffff01ffff02ffff4dffff51ffff2affff03ffff50ffff29ffff4bffff4fffff26ffff25ffff47ffff4affff21ffff4effff49ffff20ffff42ffff43ffff48ffff46ffff44ffff45ffff1fffff22ffff1dff,
  0xff1dffffff31ffff32ffff36ffff25ffff33ffff2dffff2cffff1fffff28ffff29ffff24ffff30ffffff06ffff10ffff34ffff12ffff0fffff0bffff11ffff05ffff0effff07ffff2effff0cffff08ffff09ffff4dffff2fffff01ffff02ffff03ffff4effff52ffff2bffff04ffff51ffff2affff4cffff50ffff27ffff26ffff48ffff4bffff22ffff4fffff4affff21ffff43ffff44ffff47ffff45ffff49ffff20ffff23ffff46ffff41ffff42ffff1eff]

private def degrees_CircularInsertionDegree59 : Array ℕ := #[59, 59, 59, 59, 59, 59, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]

abbrev G := tableGraph 85 179 rows

private theorem table_checked : tableOK 85 179 3 59 2506 rows inverse_CircularInsertionDegree59 degrees_CircularInsertionDegree59 = true := by
  decide +kernel

theorem exact_index_and_degree :
    (∀ v, G.degree v ≤ 59) ∧ G.degree 0 = 59 ∧
    circularChromaticIndex G = (179 : ℝ)/3 := by
  have h := table_exact_of_ok table_checked 0 rfl
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2]
  norm_num

end CircularIndex.Deleted.Degree59
end

-- ===== from sc/lean/Conjectures/CircularFiniteIndexTheorems.lean =====
section
/-! Published finite circular-index colourings of deleted graphs and the insertion examples. -/

namespace CircularIndex.Deleted

/-- A labelled simple graph attaining its maximum degree and the exact real circular index. -/
def ExactUpperHalf (degree : ℕ) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (i : DecidableRel G.Adj),
    letI := i
    (∀ v, G.degree v ≤ degree) ∧ (∃ v, G.degree v = degree) ∧
      circularChromaticIndex G = (degree : ℝ) + 2/3

theorem insertion_example {n d p : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (hp : p = 3*d+2)
    (h : (∀ w, G.degree w ≤ d) ∧ G.degree v = d ∧ circularChromaticIndex G = (p : ℝ)/3) :
    ExactUpperHalf d := by
  refine ⟨n,G,inferInstance,h.1,⟨v,h.2.1⟩,?_⟩
  rw [h.2.2,hp]
  push_cast
  ring

/-- Proposition B, the full finite range of the three-block family. -/
theorem finite_three_block {g : ℕ} (hg : 6 ≤ g) (hg' : g ≤ 14) : ExactUpperHalf (4*g+3) := by
  interval_cases g
  · exact insertion_example _ _ (by decide +kernel) Degree27.exact_index_and_degree
  · exact insertion_example _ _ (by decide +kernel) Degree31.exact_index_and_degree
  · exact insertion_example _ _ (by decide +kernel) Degree35.exact_index_and_degree
  · exact insertion_example _ _ (by decide +kernel) Degree39.exact_index_and_degree
  · exact insertion_example _ _ (by decide +kernel) Degree43.exact_index_and_degree
  · exact insertion_example _ _ (by decide +kernel) Degree47.exact_index_and_degree
  · exact insertion_example _ _ (by decide +kernel) Degree51.exact_index_and_degree
  · exact insertion_example _ _ (by decide +kernel) Degree55.exact_index_and_degree
  · exact insertion_example _ _ (by decide +kernel) Degree59.exact_index_and_degree

end CircularIndex.Deleted
end

-- ===== from sc/lean/Conjectures/CircularThreeBlockTheorems.lean =====
section
/-! Theorem A for every permitted packing, Proposition B's finite witnesses,
and the complete degree range in Corollary C. -/

namespace CircularIndex.Insertion.ThreeBlock

/-- The vertices are labelled 0 through 6g. Exactly the labels 6, 7 and 8
have degree one below the maximum, independently of the permitted packing. -/
theorem theorem_A {g : ℕ} (hg : 15≤ g) (K : Packing g) :
    let G := (schedule hg K).graph
    (∀ v, G.degree v = if v.val=6 ∨ v.val=7 ∨ v.val=8 then 4*g+2 else 4*g+3) ∧
    (∀ v, G.degree v≤4*g+3) ∧ (∃ v, G.degree v=4*g+3) ∧
    circularChromaticIndex G=((4*g+3 : ℕ) : ℝ)+2/3 :=
  ⟨degree_formula hg K,graph_degree_and_index hg K⟩

/-- Corollary C, combining the nine stored graphs with the unbounded family. -/
theorem every_three_mod_four {d : ℕ} (hd : 27≤ d) (hm : d%4=3) :
    Deleted.ExactUpperHalf d := by
  let g := d/4
  have he : d=4*g+3 := by dsimp [g]; omega
  have h₆ : 6≤ g := by omega
  rw [he]
  by_cases h : g≤14
  · exact Deleted.finite_three_block h₆ h
  · have hg : 15≤ g := by omega
    let K := canonicalPacking hg
    exact ⟨vertexCount g,(schedule hg K).graph,Classical.decRel _,graph_degree_and_index hg K⟩

end CircularIndex.Insertion.ThreeBlock
end

-- ===== from sc/lean/Conjectures/TomdifCircularIndexCertificates.lean =====
section
/-!
Lean certificate checks for the seven graphs supplied by GitHub contributor
tomdif in #647 (original commit 3a322cb10a9f476f79026e63691ae27d509b4063).
The declarations in this file concern exact finite edge, degree, coloring
and edge-density data, not the separate infinite covering constructions.
-/

namespace CircularIndex.Tomdif

structure ColoredEdge where
  left : ℕ
  right : ℕ
  color : ℕ
deriving DecidableEq

def occurs (v : ℕ) (e : ColoredEdge) : Bool := v == e.left || v == e.right

def incident (es : List ColoredEdge) (v : ℕ) : List ColoredEdge := es.filter (occurs v)

def separated (p : ℕ) (e f : ColoredEdge) : Bool :=
  decide (3 ≤ (e.color + p - f.color) % p ∧ 3 ≤ (f.color + p - e.color) % p)

def enoughSeparation (p : ℕ) : List ColoredEdge → Bool
  | [] => true
  | e::es => es.all (separated p e) && enoughSeparation p es

def edgeId (n : ℕ) (e : ColoredEdge) : ℕ := e.left*n+e.right

def strictlyIncreasingIds (n : ℕ) : List ColoredEdge → Bool
  | e₁ :: e₂ :: rest => decide (edgeId n e₁ < edgeId n e₂) && strictlyIncreasingIds n (e₂::rest)
  | _ => true

def verified (d n : ℕ) (es : List ColoredEdge) : Bool :=
  let p := 3*d+2
  let vertices := List.range n
  let m := n/2
  decide (n%2=1 ∧ 0< m ∧ (2*d+1)*m<2*es.length ∧
    3*es.length≤ p*m ∧ p<3*(d+1)) &&
  es.all (fun e => decide (e.left< e.right ∧ e.right< n ∧ e.color< p)) &&
  strictlyIncreasingIds n es &&
  vertices.all (fun v => (incident es v).length ≤ d && enoughSeparation p (incident es v)) &&
  vertices.any (fun v => (incident es v).length == d)

def edges9 : List ColoredEdge := [
  ⟨0,1,0⟩, ⟨0,2,26⟩, ⟨0,3,19⟩, ⟨0,4,13⟩, ⟨0,6,10⟩, ⟨0,7,7⟩, ⟨0,8,3⟩,
  ⟨0,10,22⟩, ⟨0,11,16⟩, ⟨1,2,20⟩, ⟨1,3,3⟩, ⟨1,4,26⟩, ⟨1,7,23⟩, ⟨1,8,6⟩,
  ⟨1,9,15⟩, ⟨1,10,12⟩, ⟨1,11,9⟩, ⟨2,3,0⟩, ⟨2,4,23⟩, ⟨2,5,11⟩, ⟨2,6,4⟩,
  ⟨2,7,17⟩, ⟨2,9,8⟩, ⟨2,12,14⟩, ⟨3,4,16⟩, ⟨3,6,13⟩, ⟨3,8,9⟩, ⟨3,10,25⟩,
  ⟨3,11,22⟩, ⟨3,12,6⟩, ⟨4,5,1⟩, ⟨4,6,7⟩, ⟨4,7,4⟩, ⟨4,11,19⟩, ⟨4,12,10⟩,
  ⟨5,6,27⟩, ⟨5,7,14⟩, ⟨5,8,24⟩, ⟨5,9,21⟩, ⟨5,10,8⟩, ⟨5,11,5⟩, ⟨5,12,17⟩,
  ⟨6,7,1⟩, ⟨6,8,21⟩, ⟨6,9,24⟩, ⟨6,10,18⟩, ⟨7,8,27⟩, ⟨7,9,11⟩, ⟨7,12,20⟩,
  ⟨8,9,18⟩, ⟨8,10,15⟩, ⟨8,11,12⟩, ⟨9,10,5⟩, ⟨9,11,2⟩, ⟨9,12,28⟩, ⟨10,11,28⟩,
  ⟨10,12,2⟩, ⟨11,12,25⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem verifies9 : verified 9 13 edges9 = true := by decide +kernel

def edges11 : List ColoredEdge := [
  ⟨0,1,0⟩, ⟨0,2,3⟩, ⟨0,3,25⟩, ⟨0,4,29⟩, ⟨0,5,15⟩, ⟨0,6,18⟩, ⟨0,7,32⟩,
  ⟨0,9,21⟩, ⟨0,10,12⟩, ⟨0,11,6⟩, ⟨0,12,9⟩, ⟨1,2,32⟩, ⟨1,3,22⟩, ⟨1,4,7⟩,
  ⟨1,5,4⟩, ⟨1,7,10⟩, ⟨1,8,25⟩, ⟨1,9,28⟩, ⟨1,10,19⟩, ⟨1,11,13⟩, ⟨1,12,16⟩,
  ⟨2,3,0⟩, ⟨2,4,26⟩, ⟨2,6,8⟩, ⟨2,7,29⟩, ⟨2,8,11⟩, ⟨2,9,14⟩, ⟨2,10,23⟩,
  ⟨2,11,17⟩, ⟨2,12,20⟩, ⟨3,4,19⟩, ⟨3,5,12⟩, ⟨3,6,15⟩, ⟨3,8,28⟩, ⟨3,9,31⟩,
  ⟨3,10,9⟩, ⟨3,11,3⟩, ⟨3,12,6⟩, ⟨4,5,1⟩, ⟨4,6,33⟩, ⟨4,7,4⟩, ⟨4,8,22⟩,
  ⟨4,10,16⟩, ⟨4,11,10⟩, ⟨4,12,13⟩, ⟨5,6,21⟩, ⟨5,7,7⟩, ⟨5,8,18⟩, ⟨5,9,24⟩,
  ⟨5,10,33⟩, ⟨5,11,27⟩, ⟨5,12,30⟩, ⟨6,7,1⟩, ⟨6,8,5⟩, ⟨6,9,11⟩, ⟨6,10,30⟩,
  ⟨6,11,24⟩, ⟨6,12,27⟩, ⟨7,8,14⟩, ⟨7,9,17⟩, ⟨7,10,26⟩, ⟨7,11,20⟩, ⟨7,12,23⟩,
  ⟨8,9,8⟩, ⟨8,10,2⟩, ⟨8,11,31⟩, ⟨8,12,34⟩, ⟨9,10,5⟩, ⟨9,11,34⟩, ⟨9,12,2⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem verifies11 : verified 11 13 edges11 = true := by decide +kernel

def edges13 : List ColoredEdge := [
  ⟨0,1,0⟩, ⟨0,2,38⟩, ⟨0,3,29⟩, ⟨0,4,32⟩, ⟨0,6,17⟩, ⟨0,8,35⟩, ⟨0,10,20⟩,
  ⟨0,11,23⟩, ⟨0,13,8⟩, ⟨0,14,5⟩, ⟨0,15,11⟩, ⟨0,17,14⟩, ⟨0,18,26⟩, ⟨1,2,35⟩,
  ⟨1,3,38⟩, ⟨1,4,3⟩, ⟨1,6,7⟩, ⟨1,7,10⟩, ⟨1,8,13⟩, ⟨1,10,29⟩, ⟨1,11,32⟩,
  ⟨1,12,22⟩, ⟨1,14,25⟩, ⟨1,16,19⟩, ⟨1,18,16⟩, ⟨2,3,0⟩, ⟨2,4,18⟩, ⟨2,5,6⟩,
  ⟨2,6,27⟩, ⟨2,9,12⟩, ⟨2,12,3⟩, ⟨2,13,24⟩, ⟨2,14,9⟩, ⟨2,15,21⟩, ⟨2,16,15⟩,
  ⟨2,18,30⟩, ⟨3,4,35⟩, ⟨3,5,3⟩, ⟨3,6,10⟩, ⟨3,7,13⟩, ⟨3,8,32⟩, ⟨3,10,23⟩,
  ⟨3,11,26⟩, ⟨3,12,16⟩, ⟨3,13,20⟩, ⟨3,16,6⟩, ⟨4,5,0⟩, ⟨4,8,38⟩, ⟨4,9,15⟩,
  ⟨4,10,26⟩, ⟨4,11,29⟩, ⟨4,12,6⟩, ⟨4,14,12⟩, ⟨4,16,9⟩, ⟨4,17,23⟩, ⟨5,6,24⟩,
  ⟨5,9,21⟩, ⟨5,10,33⟩, ⟨5,12,9⟩, ⟨5,13,30⟩, ⟨5,14,15⟩, ⟨5,15,18⟩, ⟨5,16,12⟩,
  ⟨5,17,27⟩, ⟨5,18,36⟩, ⟨6,7,1⟩, ⟨6,8,4⟩, ⟨6,9,30⟩, ⟨6,10,36⟩, ⟨6,11,39⟩,
  ⟨6,12,13⟩, ⟨6,13,33⟩, ⟨6,14,21⟩, ⟨7,8,16⟩, ⟨7,9,39⟩, ⟨7,10,7⟩, ⟨7,11,4⟩,
  ⟨7,12,25⟩, ⟨7,14,28⟩, ⟨7,15,34⟩, ⟨7,16,22⟩, ⟨7,17,31⟩, ⟨7,18,19⟩, ⟨8,9,1⟩,
  ⟨8,10,10⟩, ⟨8,11,7⟩, ⟨8,12,19⟩, ⟨8,15,28⟩, ⟨8,16,25⟩, ⟨8,18,22⟩, ⟨9,10,4⟩,
  ⟨9,11,36⟩, ⟨9,13,27⟩, ⟨9,14,18⟩, ⟨9,15,24⟩, ⟨9,17,8⟩, ⟨9,18,33⟩, ⟨10,11,1⟩,
  ⟨10,13,14⟩, ⟨10,17,17⟩, ⟨10,18,39⟩, ⟨11,13,17⟩, ⟨11,15,14⟩, ⟨11,17,20⟩, ⟨11,18,11⟩,
  ⟨12,13,37⟩, ⟨12,14,31⟩, ⟨12,15,40⟩, ⟨12,16,28⟩, ⟨12,17,34⟩, ⟨13,14,2⟩, ⟨13,15,5⟩,
  ⟨13,16,40⟩, ⟨13,17,11⟩, ⟨14,15,37⟩, ⟨14,16,34⟩, ⟨14,17,40⟩, ⟨15,16,31⟩, ⟨15,17,2⟩,
  ⟨15,18,8⟩, ⟨16,17,37⟩, ⟨16,18,2⟩, ⟨17,18,5⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem verifies13 : verified 13 19 edges13 = true := by decide +kernel

def edges15 : List ColoredEdge := [
  ⟨0,1,0⟩, ⟨0,2,3⟩, ⟨0,3,13⟩, ⟨0,4,6⟩, ⟨0,5,9⟩, ⟨0,8,41⟩, ⟨0,9,23⟩,
  ⟨0,12,38⟩, ⟨0,13,16⟩, ⟨0,14,26⟩, ⟨0,17,32⟩, ⟨0,18,29⟩, ⟨0,19,20⟩, ⟨0,21,35⟩,
  ⟨0,22,44⟩, ⟨1,2,6⟩, ⟨1,3,19⟩, ⟨1,4,3⟩, ⟨1,8,44⟩, ⟨1,11,15⟩, ⟨1,12,41⟩,
  ⟨1,13,22⟩, ⟨1,14,32⟩, ⟨1,17,35⟩, ⟨1,18,38⟩, ⟨1,19,26⟩, ⟨1,20,29⟩, ⟨1,21,12⟩,
  ⟨1,22,9⟩, ⟨2,3,22⟩, ⟨2,4,9⟩, ⟨2,5,12⟩, ⟨2,6,37⟩, ⟨2,10,34⟩, ⟨2,11,43⟩,
  ⟨2,12,28⟩, ⟨2,13,31⟩, ⟨2,15,15⟩, ⟨2,16,40⟩, ⟨2,17,0⟩, ⟨2,21,25⟩, ⟨2,22,18⟩,
  ⟨3,4,41⟩, ⟨3,6,34⟩, ⟨3,7,45⟩, ⟨3,8,10⟩, ⟨3,9,1⟩, ⟨3,10,28⟩, ⟨3,13,25⟩,
  ⟨3,14,4⟩, ⟨3,16,31⟩, ⟨3,18,7⟩, ⟨3,19,16⟩, ⟨3,22,38⟩, ⟨4,5,21⟩, ⟨4,6,31⟩,
  ⟨4,7,27⟩, ⟨4,8,0⟩, ⟨4,10,15⟩, ⟨4,11,24⟩, ⟨4,13,34⟩, ⟨4,15,18⟩, ⟨4,16,37⟩,
  ⟨4,17,44⟩, ⟨4,22,12⟩, ⟨5,6,2⟩, ⟨5,7,30⟩, ⟨5,9,27⟩, ⟨5,10,37⟩, ⟨5,11,18⟩,
  ⟨5,13,40⟩, ⟨5,15,24⟩, ⟨5,16,43⟩, ⟨5,17,6⟩, ⟨5,19,33⟩, ⟨5,20,46⟩, ⟨5,22,15⟩,
  ⟨6,8,25⟩, ⟨6,9,20⟩, ⟨6,10,46⟩, ⟨6,11,40⟩, ⟨6,13,28⟩, ⟨6,14,14⟩, ⟨6,15,8⟩,
  ⟨6,16,5⟩, ⟨6,18,17⟩, ⟨6,20,11⟩, ⟨6,21,43⟩, ⟨7,8,4⟩, ⟨7,9,39⟩, ⟨7,10,18⟩,
  ⟨7,11,21⟩, ⟨7,12,7⟩, ⟨7,14,36⟩, ⟨7,15,33⟩, ⟨7,16,24⟩, ⟨7,17,10⟩, ⟨7,18,1⟩,
  ⟨7,19,42⟩, ⟨7,20,14⟩, ⟨8,9,7⟩, ⟨8,10,31⟩, ⟨8,12,22⟩, ⟨8,13,19⟩, ⟨8,16,28⟩,
  ⟨8,17,38⟩, ⟨8,18,35⟩, ⟨8,19,13⟩, ⟨8,21,16⟩, ⟨9,12,4⟩, ⟨9,13,10⟩, ⟨9,14,42⟩,
  ⟨9,15,30⟩, ⟨9,16,17⟩, ⟨9,17,13⟩, ⟨9,18,45⟩, ⟨9,19,36⟩, ⟨9,20,33⟩, ⟨10,11,8⟩,
  ⟨10,12,25⟩, ⟨10,13,43⟩, ⟨10,15,11⟩, ⟨10,16,2⟩, ⟨10,20,40⟩, ⟨10,21,22⟩, ⟨10,22,5⟩,
  ⟨11,13,37⟩, ⟨11,15,27⟩, ⟨11,16,34⟩, ⟨11,18,11⟩, ⟨11,19,30⟩, ⟨11,20,5⟩, ⟨11,21,46⟩,
  ⟨11,22,2⟩, ⟨12,13,13⟩, ⟨12,14,45⟩, ⟨12,15,1⟩, ⟨12,17,16⟩, ⟨12,18,32⟩, ⟨12,19,10⟩,
  ⟨12,21,19⟩, ⟨12,22,35⟩, ⟨13,16,46⟩, ⟨13,17,3⟩, ⟨13,19,7⟩, ⟨14,15,39⟩, ⟨14,16,11⟩,
  ⟨14,17,20⟩, ⟨14,18,23⟩, ⟨14,19,1⟩, ⟨14,20,17⟩, ⟨14,21,8⟩, ⟨14,22,29⟩, ⟨15,16,21⟩,
  ⟨15,18,42⟩, ⟨15,19,45⟩, ⟨15,20,36⟩, ⟨15,21,5⟩, ⟨16,18,14⟩, ⟨16,20,8⟩, ⟨17,18,26⟩,
  ⟨17,20,23⟩, ⟨17,21,29⟩, ⟨17,22,41⟩, ⟨18,19,4⟩, ⟨18,20,20⟩, ⟨19,21,39⟩, ⟨19,22,23⟩,
  ⟨20,21,2⟩, ⟨20,22,26⟩, ⟨21,22,32⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem verifies15 : verified 15 23 edges15 = true := by decide +kernel

def edges17 : List ColoredEdge := [
  ⟨0,1,0⟩, ⟨0,2,50⟩, ⟨0,3,44⟩, ⟨0,4,3⟩, ⟨0,5,41⟩, ⟨0,6,47⟩, ⟨0,8,16⟩,
  ⟨0,11,35⟩, ⟨0,12,32⟩, ⟨0,13,38⟩, ⟨0,14,29⟩, ⟨0,16,20⟩, ⟨0,17,6⟩, ⟨0,18,23⟩,
  ⟨0,21,9⟩, ⟨0,22,12⟩, ⟨0,23,26⟩, ⟨1,2,12⟩, ⟨1,3,6⟩, ⟨1,4,30⟩, ⟨1,7,3⟩,
  ⟨1,9,33⟩, ⟨1,10,48⟩, ⟨1,12,45⟩, ⟨1,14,42⟩, ⟨1,15,39⟩, ⟨1,16,36⟩, ⟨1,17,9⟩,
  ⟨1,19,24⟩, ⟨1,20,21⟩, ⟨1,21,27⟩, ⟨1,22,18⟩, ⟨1,24,15⟩, ⟨2,3,0⟩, ⟨2,4,6⟩,
  ⟨2,5,47⟩, ⟨2,6,3⟩, ⟨2,7,34⟩, ⟨2,9,24⟩, ⟨2,11,41⟩, ⟨2,13,44⟩, ⟨2,16,27⟩,
  ⟨2,17,15⟩, ⟨2,19,30⟩, ⟨2,20,18⟩, ⟨2,21,21⟩, ⟨2,22,37⟩, ⟨2,24,9⟩, ⟨3,4,47⟩,
  ⟨3,5,38⟩, ⟨3,6,50⟩, ⟨3,7,22⟩, ⟨3,8,28⟩, ⟨3,10,16⟩, ⟨3,11,13⟩, ⟨3,12,19⟩,
  ⟨3,13,41⟩, ⟨3,15,10⟩, ⟨3,17,31⟩, ⟨3,20,34⟩, ⟨3,21,3⟩, ⟨3,22,25⟩, ⟨4,5,0⟩,
  ⟨4,6,9⟩, ⟨4,7,37⟩, ⟨4,8,50⟩, ⟨4,9,27⟩, ⟨4,11,44⟩, ⟨4,15,33⟩, ⟨4,17,12⟩,
  ⟨4,19,40⟩, ⟨4,20,24⟩, ⟨4,21,18⟩, ⟨4,22,15⟩, ⟨4,24,21⟩, ⟨5,6,44⟩, ⟨5,7,50⟩,
  ⟨5,10,32⟩, ⟨5,11,29⟩, ⟨5,12,35⟩, ⟨5,13,17⟩, ⟨5,14,23⟩, ⟨5,16,8⟩, ⟨5,18,14⟩,
  ⟨5,19,5⟩, ⟨5,20,11⟩, ⟨5,23,20⟩, ⟨5,24,26⟩, ⟨6,7,0⟩, ⟨6,8,19⟩, ⟨6,10,25⟩,
  ⟨6,11,38⟩, ⟨6,12,16⟩, ⟨6,13,35⟩, ⟨6,15,13⟩, ⟨6,17,22⟩, ⟨6,20,31⟩, ⟨6,21,6⟩,
  ⟨6,22,28⟩, ⟨6,23,41⟩, ⟨7,8,25⟩, ⟨7,9,7⟩, ⟨7,10,19⟩, ⟨7,12,13⟩, ⟨7,14,10⟩,
  ⟨7,15,16⟩, ⟨7,17,40⟩, ⟨7,19,46⟩, ⟨7,20,28⟩, ⟨7,21,31⟩, ⟨7,22,43⟩, ⟨8,9,1⟩,
  ⟨8,10,13⟩, ⟨8,11,10⟩, ⟨8,12,22⟩, ⟨8,13,47⟩, ⟨8,14,4⟩, ⟨8,15,7⟩, ⟨8,17,37⟩,
  ⟨8,20,40⟩, ⟨8,21,34⟩, ⟨8,22,31⟩, ⟨8,24,43⟩, ⟨9,10,42⟩, ⟨9,11,48⟩, ⟨9,12,4⟩,
  ⟨9,13,51⟩, ⟨9,14,45⟩, ⟨9,15,36⟩, ⟨9,16,30⟩, ⟨9,18,39⟩, ⟨9,19,21⟩, ⟨9,21,15⟩,
  ⟨9,23,11⟩, ⟨9,24,18⟩, ⟨10,11,1⟩, ⟨10,12,10⟩, ⟨10,13,4⟩, ⟨10,14,7⟩, ⟨10,15,51⟩,
  ⟨10,16,39⟩, ⟨10,17,28⟩, ⟨10,18,45⟩, ⟨10,22,22⟩, ⟨10,23,35⟩, ⟨11,12,7⟩, ⟨11,13,32⟩,
  ⟨11,14,26⟩, ⟨11,15,4⟩, ⟨11,16,51⟩, ⟨11,18,20⟩, ⟨11,19,17⟩, ⟨11,23,23⟩, ⟨12,13,1⟩,
  ⟨12,14,51⟩, ⟨12,15,48⟩, ⟨12,16,42⟩, ⟨12,17,25⟩, ⟨12,18,29⟩, ⟨12,23,38⟩, ⟨13,14,20⟩,
  ⟨13,15,23⟩, ⟨13,16,14⟩, ⟨13,18,26⟩, ⟨13,19,11⟩, ⟨13,22,8⟩, ⟨13,23,29⟩, ⟨14,15,1⟩,
  ⟨14,16,48⟩, ⟨14,18,17⟩, ⟨14,19,36⟩, ⟨14,20,14⟩, ⟨14,23,32⟩, ⟨14,24,39⟩, ⟨15,16,45⟩,
  ⟨15,17,19⟩, ⟨15,18,42⟩, ⟨15,19,27⟩, ⟨15,24,30⟩, ⟨16,18,11⟩, ⟨16,19,2⟩, ⟨16,20,5⟩,
  ⟨16,21,24⟩, ⟨16,23,17⟩, ⟨16,24,33⟩, ⟨17,18,49⟩, ⟨17,20,43⟩, ⟨17,21,46⟩, ⟨17,22,34⟩,
  ⟨17,23,2⟩, ⟨17,24,52⟩, ⟨18,19,33⟩, ⟨18,20,2⟩, ⟨18,21,52⟩, ⟨18,22,5⟩, ⟨18,23,8⟩,
  ⟨18,24,36⟩, ⟨19,20,8⟩, ⟨19,21,43⟩, ⟨19,22,52⟩, ⟨19,23,14⟩, ⟨19,24,49⟩, ⟨20,21,37⟩,
  ⟨20,22,49⟩, ⟨20,23,52⟩, ⟨20,24,46⟩, ⟨21,22,40⟩, ⟨21,23,49⟩, ⟨21,24,12⟩, ⟨22,23,46⟩,
  ⟨22,24,2⟩, ⟨23,24,5⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem verifies17 : verified 17 25 edges17 = true := by decide +kernel

def edges19 : List ColoredEdge := [
  ⟨0,1,0⟩, ⟨0,2,47⟩, ⟨0,3,9⟩, ⟨0,4,50⟩, ⟨0,5,6⟩, ⟨0,6,56⟩, ⟨0,7,3⟩,
  ⟨0,8,31⟩, ⟨0,9,34⟩, ⟨0,10,24⟩, ⟨0,11,53⟩, ⟨0,14,27⟩, ⟨0,15,38⟩, ⟨0,17,18⟩,
  ⟨0,19,41⟩, ⟨0,20,12⟩, ⟨0,21,15⟩, ⟨0,22,44⟩, ⟨0,23,21⟩, ⟨1,2,56⟩, ⟨1,3,6⟩,
  ⟨1,4,25⟩, ⟨1,5,3⟩, ⟨1,6,53⟩, ⟨1,7,12⟩, ⟨1,8,19⟩, ⟨1,9,28⟩, ⟨1,11,50⟩,
  ⟨1,15,16⟩, ⟨1,16,37⟩, ⟨1,17,40⟩, ⟨1,18,43⟩, ⟨1,19,47⟩, ⟨1,20,9⟩, ⟨1,21,31⟩,
  ⟨1,22,34⟩, ⟨1,24,22⟩, ⟨2,3,0⟩, ⟨2,4,53⟩, ⟨2,5,9⟩, ⟨2,6,41⟩, ⟨2,7,6⟩,
  ⟨2,8,44⟩, ⟨2,9,13⟩, ⟨2,11,38⟩, ⟨2,12,16⟩, ⟨2,13,23⟩, ⟨2,15,35⟩, ⟨2,16,29⟩,
  ⟨2,18,26⟩, ⟨2,19,32⟩, ⟨2,20,3⟩, ⟨2,21,19⟩, ⟨2,22,50⟩, ⟨3,4,56⟩, ⟨3,5,33⟩,
  ⟨3,6,3⟩, ⟨3,7,21⟩, ⟨3,9,53⟩, ⟨3,10,36⟩, ⟨3,12,30⟩, ⟨3,13,39⟩, ⟨3,14,24⟩,
  ⟨3,16,46⟩, ⟨3,17,49⟩, ⟨3,20,15⟩, ⟨3,21,43⟩, ⟨3,22,12⟩, ⟨3,23,18⟩, ⟨3,24,27⟩,
  ⟨4,5,0⟩, ⟨4,6,47⟩, ⟨4,8,16⟩, ⟨4,9,22⟩, ⟨4,10,4⟩, ⟨4,11,41⟩, ⟨4,12,10⟩,
  ⟨4,13,7⟩, ⟨4,15,13⟩, ⟨4,17,37⟩, ⟨4,19,44⟩, ⟨4,20,34⟩, ⟨4,21,28⟩, ⟨4,22,31⟩,
  ⟨4,24,19⟩, ⟨5,7,27⟩, ⟨5,10,30⟩, ⟨5,11,56⟩, ⟨5,12,45⟩, ⟨5,13,42⟩, ⟨5,14,39⟩,
  ⟨5,15,48⟩, ⟨5,16,52⟩, ⟨5,17,21⟩, ⟨5,20,18⟩, ⟨5,21,12⟩, ⟨5,22,15⟩, ⟨5,23,24⟩,
  ⟨5,24,36⟩, ⟨6,7,0⟩, ⟨6,8,10⟩, ⟨6,9,50⟩, ⟨6,10,17⟩, ⟨6,11,44⟩, ⟨6,12,13⟩,
  ⟨6,13,29⟩, ⟨6,14,20⟩, ⟨6,15,23⟩, ⟨6,16,26⟩, ⟨6,18,32⟩, ⟨6,19,35⟩, ⟨6,20,6⟩,
  ⟨6,23,38⟩, ⟨7,10,33⟩, ⟨7,12,39⟩, ⟨7,13,36⟩, ⟨7,14,42⟩, ⟨7,15,45⟩, ⟨7,16,49⟩,
  ⟨7,17,24⟩, ⟨7,18,52⟩, ⟨7,20,55⟩, ⟨7,21,9⟩, ⟨7,22,18⟩, ⟨7,23,15⟩, ⟨7,24,30⟩,
  ⟨8,9,1⟩, ⟨8,10,57⟩, ⟨8,11,4⟩, ⟨8,12,48⟩, ⟨8,13,51⟩, ⟨8,14,54⟩, ⟨8,15,7⟩,
  ⟨8,18,35⟩, ⟨8,19,38⟩, ⟨8,20,22⟩, ⟨8,21,25⟩, ⟨8,22,28⟩, ⟨8,23,41⟩, ⟨8,24,13⟩,
  ⟨9,11,7⟩, ⟨9,12,19⟩, ⟨9,13,4⟩, ⟨9,14,57⟩, ⟨9,15,10⟩, ⟨9,16,43⟩, ⟨9,17,46⟩,
  ⟨9,18,40⟩, ⟨9,20,31⟩, ⟨9,21,37⟩, ⟨9,22,25⟩, ⟨9,24,16⟩, ⟨10,11,1⟩, ⟨10,12,42⟩,
  ⟨10,13,45⟩, ⟨10,14,51⟩, ⟨10,15,54⟩, ⟨10,16,8⟩, ⟨10,17,27⟩, ⟨10,18,11⟩, ⟨10,19,14⟩,
  ⟨10,22,21⟩, ⟨10,23,48⟩, ⟨10,24,39⟩, ⟨11,13,26⟩, ⟨11,14,17⟩, ⟨11,15,32⟩, ⟨11,16,23⟩,
  ⟨11,17,14⟩, ⟨11,18,20⟩, ⟨11,19,29⟩, ⟨11,22,47⟩, ⟨11,23,35⟩, ⟨11,24,10⟩, ⟨12,13,1⟩,
  ⟨12,14,36⟩, ⟨12,15,4⟩, ⟨12,16,33⟩, ⟨12,19,51⟩, ⟨12,20,25⟩, ⟨12,21,22⟩, ⟨12,22,57⟩,
  ⟨12,23,54⟩, ⟨12,24,7⟩, ⟨13,14,48⟩, ⟨13,15,57⟩, ⟨13,16,14⟩, ⟨13,17,11⟩, ⟨13,18,17⟩,
  ⟨13,19,20⟩, ⟨13,22,54⟩, ⟨13,23,32⟩, ⟨14,15,1⟩, ⟨14,16,11⟩, ⟨14,17,30⟩, ⟨14,18,14⟩,
  ⟨14,19,8⟩, ⟨14,21,5⟩, ⟨14,23,45⟩, ⟨14,24,33⟩, ⟨15,16,20⟩, ⟨15,18,29⟩, ⟨15,19,26⟩,
  ⟨15,23,51⟩, ⟨15,24,42⟩, ⟨16,17,58⟩, ⟨16,18,5⟩, ⟨16,19,17⟩, ⟨16,20,40⟩, ⟨16,21,55⟩,
  ⟨16,24,2⟩, ⟨17,18,55⟩, ⟨17,19,5⟩, ⟨17,20,43⟩, ⟨17,21,34⟩, ⟨17,22,8⟩, ⟨17,23,2⟩,
  ⟨17,24,52⟩, ⟨18,19,23⟩, ⟨18,20,46⟩, ⟨18,21,49⟩, ⟨18,22,2⟩, ⟨18,23,8⟩, ⟨18,24,58⟩,
  ⟨19,20,58⟩, ⟨19,21,2⟩, ⟨19,23,11⟩, ⟨19,24,55⟩, ⟨20,21,52⟩, ⟨20,22,37⟩, ⟨20,23,28⟩,
  ⟨20,24,49⟩, ⟨21,22,40⟩, ⟨21,23,58⟩, ⟨21,24,46⟩, ⟨22,23,5⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem verifies19 : verified 19 25 edges19 = true := by decide +kernel

def edges23 : List ColoredEdge := [
  ⟨0,1,0⟩, ⟨0,2,18⟩, ⟨0,3,59⟩, ⟨0,4,65⟩, ⟨0,5,3⟩, ⟨0,6,12⟩, ⟨0,7,62⟩,
  ⟨0,8,40⟩, ⟨0,9,9⟩, ⟨0,10,44⟩, ⟨0,11,56⟩, ⟨0,13,21⟩, ⟨0,14,34⟩, ⟨0,15,30⟩,
  ⟨0,16,47⟩, ⟨0,19,68⟩, ⟨0,20,15⟩, ⟨0,21,37⟩, ⟨0,22,24⟩, ⟨0,26,6⟩, ⟨0,27,27⟩,
  ⟨0,29,53⟩, ⟨0,30,50⟩, ⟨1,2,68⟩, ⟨1,3,65⟩, ⟨1,4,37⟩, ⟨1,5,28⟩, ⟨1,6,3⟩,
  ⟨1,7,50⟩, ⟨1,8,6⟩, ⟨1,9,62⟩, ⟨1,10,13⟩, ⟨1,11,53⟩, ⟨1,12,22⟩, ⟨1,14,56⟩,
  ⟨1,16,16⟩, ⟨1,17,19⟩, ⟨1,18,25⟩, ⟨1,19,47⟩, ⟨1,22,34⟩, ⟨1,23,41⟩, ⟨1,26,31⟩,
  ⟨1,27,9⟩, ⟨1,29,44⟩, ⟨1,30,59⟩, ⟨2,3,0⟩, ⟨2,4,3⟩, ⟨2,5,65⟩, ⟨2,6,9⟩,
  ⟨2,7,6⟩, ⟨2,8,12⟩, ⟨2,9,15⟩, ⟨2,11,59⟩, ⟨2,12,46⟩, ⟨2,13,24⟩, ⟨2,14,43⟩,
  ⟨2,15,33⟩, ⟨2,18,36⟩, ⟨2,19,62⟩, ⟨2,20,21⟩, ⟨2,21,55⟩, ⟨2,22,40⟩, ⟨2,25,52⟩,
  ⟨2,26,49⟩, ⟨2,27,30⟩, ⟨2,30,27⟩, ⟨3,4,22⟩, ⟨3,5,62⟩, ⟨3,6,6⟩, ⟨3,7,53⟩,
  ⟨3,8,3⟩, ⟨3,9,68⟩, ⟨3,10,41⟩, ⟨3,11,47⟩, ⟨3,14,19⟩, ⟨3,17,38⟩, ⟨3,18,16⟩,
  ⟨3,19,44⟩, ⟨3,23,35⟩, ⟨3,24,26⟩, ⟨3,25,29⟩, ⟨3,26,9⟩, ⟨3,27,12⟩, ⟨3,28,32⟩,
  ⟨3,29,50⟩, ⟨3,30,56⟩, ⟨4,5,0⟩, ⟨4,6,55⟩, ⟨4,7,68⟩, ⟨4,8,52⟩, ⟨4,10,19⟩,
  ⟨4,12,34⟩, ⟨4,14,28⟩, ⟨4,15,10⟩, ⟨4,16,40⟩, ⟨4,17,16⟩, ⟨4,18,31⟩, ⟨4,19,7⟩,
  ⟨4,20,61⟩, ⟨4,21,46⟩, ⟨4,22,49⟩, ⟨4,25,58⟩, ⟨4,26,43⟩, ⟨4,28,13⟩, ⟨4,29,25⟩,
  ⟨5,6,68⟩, ⟨5,7,41⟩, ⟨5,8,9⟩, ⟨5,9,6⟩, ⟨5,10,22⟩, ⟨5,11,50⟩, ⟨5,12,19⟩,
  ⟨5,14,59⟩, ⟨5,16,25⟩, ⟨5,17,44⟩, ⟨5,19,56⟩, ⟨5,20,12⟩, ⟨5,22,31⟩, ⟨5,23,38⟩,
  ⟨5,26,34⟩, ⟨5,27,15⟩, ⟨5,29,47⟩, ⟨5,30,53⟩, ⟨6,7,0⟩, ⟨6,8,15⟩, ⟨6,9,18⟩,
  ⟨6,10,48⟩, ⟨6,13,27⟩, ⟨6,15,24⟩, ⟨6,18,45⟩, ⟨6,20,33⟩, ⟨6,21,64⟩, ⟨6,22,52⟩,
  ⟨6,23,58⟩, ⟨6,24,39⟩, ⟨6,25,61⟩, ⟨6,26,21⟩, ⟨6,27,36⟩, ⟨6,28,42⟩, ⟨6,30,30⟩,
  ⟨7,9,3⟩, ⟨7,10,35⟩, ⟨7,11,44⟩, ⟨7,12,56⟩, ⟨7,14,65⟩, ⟨7,16,10⟩, ⟨7,17,47⟩,
  ⟨7,18,13⟩, ⟨7,19,59⟩, ⟨7,21,23⟩, ⟨7,22,17⟩, ⟨7,23,29⟩, ⟨7,24,20⟩, ⟨7,25,32⟩,
  ⟨7,28,26⟩, ⟨7,29,38⟩, ⟨8,9,0⟩, ⟨8,12,37⟩, ⟨8,13,18⟩, ⟨8,14,31⟩, ⟨8,15,27⟩,
  ⟨8,16,34⟩, ⟨8,20,24⟩, ⟨8,21,49⟩, ⟨8,22,43⟩, ⟨8,23,61⟩, ⟨8,24,67⟩, ⟨8,25,46⟩,
  ⟨8,26,58⟩, ⟨8,27,21⟩, ⟨8,28,55⟩, ⟨8,29,64⟩, ⟨9,10,54⟩, ⟨9,13,36⟩, ⟨9,15,42⟩,
  ⟨9,16,57⟩, ⟨9,17,51⟩, ⟨9,18,48⟩, ⟨9,19,65⟩, ⟨9,20,27⟩, ⟨9,21,30⟩, ⟨9,22,21⟩,
  ⟨9,23,45⟩, ⟨9,24,33⟩, ⟨9,26,12⟩, ⟨9,27,24⟩, ⟨9,28,39⟩, ⟨10,11,1⟩, ⟨10,12,16⟩,
  ⟨10,13,66⟩, ⟨10,14,7⟩, ⟨10,15,63⟩, ⟨10,16,69⟩, ⟨10,17,4⟩, ⟨10,18,10⟩, ⟨10,19,38⟩,
  ⟨10,23,32⟩, ⟨10,24,51⟩, ⟨10,26,25⟩, ⟨10,27,57⟩, ⟨10,28,29⟩, ⟨10,29,60⟩, ⟨11,12,66⟩,
  ⟨11,13,11⟩, ⟨11,15,69⟩, ⟨11,16,4⟩, ⟨11,17,32⟩, ⟨11,18,63⟩, ⟨11,19,41⟩, ⟨11,20,8⟩,
  ⟨11,21,17⟩, ⟨11,22,14⟩, ⟨11,23,26⟩, ⟨11,24,29⟩, ⟨11,25,38⟩, ⟨11,28,23⟩, ⟨11,29,35⟩,
  ⟨11,30,20⟩, ⟨12,13,1⟩, ⟨12,14,25⟩, ⟨12,15,4⟩, ⟨12,16,31⟩, ⟨12,17,13⟩, ⟨12,18,7⟩,
  ⟨12,19,53⟩, ⟨12,20,49⟩, ⟨12,24,60⟩, ⟨12,25,43⟩, ⟨12,26,40⟩, ⟨12,27,63⟩, ⟨12,28,10⟩,
  ⟨12,29,28⟩, ⟨12,30,69⟩, ⟨13,14,69⟩, ⟨13,15,57⟩, ⟨13,16,54⟩, ⟨13,17,63⟩, ⟨13,18,60⟩,
  ⟨13,20,30⟩, ⟨13,21,33⟩, ⟨13,22,5⟩, ⟨13,23,48⟩, ⟨13,24,42⟩, ⟨13,25,8⟩, ⟨13,26,15⟩,
  ⟨13,27,39⟩, ⟨13,28,51⟩, ⟨13,30,45⟩, ⟨14,15,1⟩, ⟨14,16,13⟩, ⟨14,17,10⟩, ⟨14,18,22⟩,
  ⟨14,19,4⟩, ⟨14,20,52⟩, ⟨14,21,40⟩, ⟨14,22,37⟩, ⟨14,25,49⟩, ⟨14,26,46⟩, ⟨14,28,16⟩,
  ⟨14,30,62⟩, ⟨15,16,7⟩, ⟨15,17,60⟩, ⟨15,18,66⟩, ⟨15,19,20⟩, ⟨15,20,36⟩, ⟨15,21,14⟩,
  ⟨15,23,51⟩, ⟨15,24,45⟩, ⟨15,25,17⟩, ⟨15,27,54⟩, ⟨15,28,48⟩, ⟨15,30,39⟩, ⟨16,17,1⟩,
  ⟨16,18,19⟩, ⟨16,19,50⟩, ⟨16,21,43⟩, ⟨16,22,28⟩, ⟨16,24,63⟩, ⟨16,26,37⟩, ⟨16,27,60⟩,
  ⟨16,29,22⟩, ⟨16,30,66⟩, ⟨17,18,69⟩, ⟨17,19,29⟩, ⟨17,21,26⟩, ⟨17,23,54⟩, ⟨17,24,57⟩,
  ⟨17,25,35⟩, ⟨17,27,66⟩, ⟨17,28,7⟩, ⟨17,29,41⟩, ⟨17,30,23⟩, ⟨18,19,1⟩, ⟨18,20,39⟩,
  ⟨18,24,54⟩, ⟨18,26,28⟩, ⟨18,27,51⟩, ⟨18,28,4⟩, ⟨18,29,57⟩, ⟨18,30,42⟩, ⟨19,22,11⟩,
  ⟨19,23,14⟩, ⟨19,24,23⟩, ⟨19,25,26⟩, ⟨19,28,35⟩, ⟨19,29,32⟩, ⟨19,30,17⟩, ⟨20,21,58⟩,
  ⟨20,22,46⟩, ⟨20,23,67⟩, ⟨20,24,5⟩, ⟨20,25,70⟩, ⟨20,26,55⟩, ⟨20,27,42⟩, ⟨20,28,64⟩,
  ⟨20,29,18⟩, ⟨20,30,2⟩, ⟨21,22,67⟩, ⟨21,23,2⟩, ⟨21,24,8⟩, ⟨21,25,20⟩, ⟨21,26,52⟩,
  ⟨21,27,70⟩, ⟨21,28,61⟩, ⟨21,29,11⟩, ⟨21,30,5⟩, ⟨22,23,64⟩, ⟨22,24,70⟩, ⟨22,25,55⟩,
  ⟨22,26,61⟩, ⟨22,28,58⟩, ⟨22,29,2⟩, ⟨22,30,8⟩, ⟨23,24,17⟩, ⟨23,25,23⟩, ⟨23,26,70⟩,
  ⟨23,27,5⟩, ⟨23,28,20⟩, ⟨23,29,8⟩, ⟨23,30,11⟩, ⟨24,25,11⟩, ⟨24,26,2⟩, ⟨24,27,48⟩,
  ⟨24,29,14⟩, ⟨24,30,36⟩, ⟨25,26,64⟩, ⟨25,27,2⟩, ⟨25,28,67⟩, ⟨25,29,5⟩, ⟨25,30,14⟩,
  ⟨26,27,18⟩, ⟨26,29,67⟩, ⟨27,28,45⟩, ⟨27,30,33⟩, ⟨28,29,70⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem verifies23 : verified 23 31 edges23 = true := by decide +kernel

end CircularIndex.Tomdif
end

-- ===== from sc/lean/Conjectures/TomdifCircularIndexSound.lean =====
section
namespace CircularIndex.Tomdif

theorem occurs_iff {v : ℕ} {e : ColoredEdge} : occurs v e = true ↔
    v = e.left ∨ v = e.right := by simp [occurs]

theorem verified_ranges {d n : ℕ} {es : List ColoredEdge} (h : verified d n es = true)
    {e : ColoredEdge} (he : e ∈ es) : e.left < e.right ∧ e.right < n ∧ e.color < 3*d+2 := by
  simp only [verified, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2 e he

theorem verified_density {d n : ℕ} {es : List ColoredEdge} (h : verified d n es = true) :
    n%2=1 ∧ 0< n/2 ∧ (2*d+1)*(n/2)<2*es.length ∧
      3*es.length≤(3*d+2)*(n/2) ∧ 3*d+2<3*(d+1) := by
  simp only [verified, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

theorem verified_degree_bound {d n : ℕ} {es : List ColoredEdge} (h : verified d n es = true)
    (v : Fin n) : (incident es v.val).length ≤ d := by
  simp only [verified, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact (h.1.2 v.val (List.mem_range.mpr v.isLt)).1

theorem verified_degree_attained {d n : ℕ} {es : List ColoredEdge} (h : verified d n es = true) :
    ∃ v : Fin n, (incident es v.val).length = d := by
  simp only [verified, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨v,hv,hd⟩ := h.2
  exact ⟨⟨v,List.mem_range.mp hv⟩,hd⟩

theorem separated_symm {p : ℕ} {e f : ColoredEdge} (h : separated p e f = true) :
    separated p f e = true := by
  simpa [separated, and_comm] using h

theorem separated_of_mem {p : ℕ} {es : List ColoredEdge}
    (h : enoughSeparation p es = true) {e f : ColoredEdge} (he : e∈es) (hf : f∈es)
    (hne : e≠f) : separated p e f = true := by
  induction es with
  | nil => simp at he
  | cons a rest ih =>
    simp only [enoughSeparation, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp he with heq | he
    · rcases List.mem_cons.mp hf with hfq | hf
      · exact (hne (heq.trans hfq.symm)).elim
      · rw [heq]
        exact h.1 f hf
    · rcases List.mem_cons.mp hf with hfq | hf
      · rw [hfq]
        exact separated_symm (h.1 e he)
      · exact ih h.2 he hf

theorem verified_separation {d n : ℕ} {es : List ColoredEdge} (h : verified d n es = true)
    (v : Fin n) {e f : ColoredEdge} (he : e∈incident es v.val) (hf : f∈incident es v.val)
    (hne : e≠f) : 3 ≤ (e.color+(3*d+2)-f.color)%(3*d+2) ∧
      3 ≤ (f.color+(3*d+2)-e.color)%(3*d+2) := by
  simp only [verified, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact of_decide_eq_true (separated_of_mem (h.1.2 v.val (List.mem_range.mpr v.isLt)).2 he hf hne)

theorem ids_pairwise {n : ℕ} {es : List ColoredEdge} (h : strictlyIncreasingIds n es = true) :
    es.Pairwise (fun a b => edgeId n a < edgeId n b) := by
  induction es with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      simp only [strictlyIncreasingIds, Bool.and_eq_true, decide_eq_true_eq] at h
      have ht := ih h.2
      refine List.pairwise_cons.mpr ⟨?_,ht⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp ht).1 c hc)

theorem verified_ids {d n : ℕ} {es : List ColoredEdge} (h : verified d n es = true) :
    es.Pairwise (fun a b => edgeId n a < edgeId n b) := by
  simp only [verified, Bool.and_eq_true] at h
  exact ids_pairwise h.1.1.2

theorem distinct_ids {n : ℕ} {es : List ColoredEdge}
    (h : es.Pairwise (fun a b => edgeId n a < edgeId n b)) {a b : ColoredEdge}
    (ha : a ∈ es) (hb : b ∈ es) (hab : edgeId n a = edgeId n b) : a=b := by
  induction es with
  | nil => simp at ha
  | cons e rest ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with hae | ha <;> rcases List.mem_cons.mp hb with hbe | hb
    · exact hae.trans hbe.symm
    · rw [hae] at hab
      exact (hh b hb).ne hab |>.elim
    · rw [hbe] at hab
      exact (hh a ha).ne hab.symm |>.elim
    · exact ih ht ha hb

end CircularIndex.Tomdif
end

-- ===== from sc/lean/Conjectures/TomdifCircularIndexGraph.lean =====
section
namespace CircularIndex.Tomdif
open SimpleGraph
open scoped Classical

abbrev Entry (es : List ColoredEdge) := {e : ColoredEdge // e ∈ es}

variable {d n : ℕ} {es : List ColoredEdge}

def certifiedEndpoints (h : verified d n es = true) (e : Entry es) : Fin n × Fin n :=
  let hr := verified_ranges h e.property
  (⟨e.val.left,hr.1.trans hr.2.1⟩,⟨e.val.right,hr.2.1⟩)

def certifiedPair (h : verified d n es = true) (e : Entry es) : Sym2 (Fin n) :=
  s((certifiedEndpoints h e).1,(certifiedEndpoints h e).2)

theorem certifiedPair_inj (h : verified d n es = true) : Function.Injective (certifiedPair h) := by
  intro a b he
  have ha := (verified_ranges h a.property).1
  have hb := (verified_ranges h b.property).1
  rcases Sym2.eq_iff.mp he with h₁ | h₁
  · apply Subtype.ext
    apply distinct_ids (verified_ids h) a.property b.property
    have hl : a.val.left=b.val.left := congrArg (fun x : Fin n => x.val) h₁.1
    have hr : a.val.right=b.val.right := congrArg (fun x : Fin n => x.val) h₁.2
    exact congrArg₂ (fun x y : ℕ => x*n+y) hl hr
  · have hl : a.val.left=b.val.right := congrArg (fun x : Fin n => x.val) h₁.1
    have hr : a.val.right=b.val.left := congrArg (fun x : Fin n => x.val) h₁.2
    omega

def certifiedGraph (h : verified d n es = true) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (Set.range (certifiedPair h))

noncomputable instance (h : verified d n es = true) : DecidableRel (certifiedGraph h).Adj :=
  Classical.decRel _

theorem certifiedGraph_edgeSet (h : verified d n es = true) :
    (certifiedGraph h).edgeSet = Set.range (certifiedPair h) := by
  rw [certifiedGraph, SimpleGraph.edgeSet_fromEdgeSet]
  ext x
  constructor
  · exact fun hx => hx.1
  · rintro ⟨e,rfl⟩
    refine ⟨⟨e,rfl⟩,?_⟩
    intro hh
    have he : (certifiedEndpoints h e).1=(certifiedEndpoints h e).2 := by
      simpa [certifiedPair, Sym2.mem_diagSet] using hh
    have hl := congrArg (fun x : Fin n => x.val) he
    exact (verified_ranges h e.property).1.ne hl

def certifiedEdgeMap (h : verified d n es = true) (e : Entry es) :
    (certifiedGraph h).edgeSet :=
  ⟨certifiedPair h e,by rw [certifiedGraph_edgeSet]; exact ⟨e,rfl⟩⟩

noncomputable def certifiedEdgeEquiv (h : verified d n es = true) :
    Entry es ≃ (certifiedGraph h).edgeSet :=
  Equiv.ofBijective (certifiedEdgeMap h) ⟨by
    intro a b he
    exact certifiedPair_inj h (congrArg Subtype.val he), by
    intro f
    have hf : f.val ∈ Set.range (certifiedPair h) :=
      (congrArg (fun s : Set (Sym2 (Fin n)) => f.val ∈ s) (certifiedGraph_edgeSet h)).mp f.property
    obtain ⟨e,he⟩ := hf
    exact ⟨e, Subtype.ext he⟩⟩

theorem certifiedEdgeEquiv_val (h : verified d n es = true) (e : Entry es) :
    (certifiedEdgeEquiv h e).val = certifiedPair h e := rfl

theorem certifiedPair_hasVertex (h : verified d n es = true) (v : Fin n) (e : Entry es) :
    v ∈ certifiedPair h e ↔ occurs v.val e.val = true := by
  rw [certifiedPair, Sym2.mem_iff, occurs_iff]
  constructor
  · intro hh
    exact hh.imp (congrArg fun x : Fin n => x.val) (congrArg fun x : Fin n => x.val)
  · intro hh
    exact hh.imp Fin.ext Fin.ext

theorem nodup_certified_edges (h : verified d n es = true) : es.Nodup :=
  (verified_ids h).imp (fun hlt he => hlt.ne (congrArg _ he))

noncomputable instance entryFintype (es : List ColoredEdge) : Fintype (Entry es) :=
  Fintype.ofFinset es.toFinset (fun _ => List.mem_toFinset)

theorem entries_card (h : verified d n es = true) : Fintype.card (Entry es) = es.length := by
  have he : Entry es ≃ (es.toFinset : Type) :=
    Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm)
  rw [Fintype.card_congr he, Fintype.card_coe]
  exact List.toFinset_card_of_nodup (nodup_certified_edges h)

theorem certifiedGraph_card_edges (h : verified d n es = true) :
    Fintype.card (certifiedGraph h).edgeSet = es.length := by
  rw [← Fintype.card_congr (certifiedEdgeEquiv h), entries_card h]

noncomputable def incident_equiv_degree (h : verified d n es = true) (v : Fin n) :
    Entry (incident es v.val) ≃ (certifiedGraph h).incidenceSet v := by
  let e := certifiedEdgeEquiv h
  let f : Entry (incident es v.val) ≃ {a : Entry es // occurs v.val a.val = true} :=
    { toFun := fun a =>
        ⟨⟨a.val, (List.mem_filter.mp a.property).1⟩,(List.mem_filter.mp a.property).2⟩
      invFun := fun a => ⟨a.val.val,List.mem_filter.mpr ⟨a.val.property,a.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g := e.subtypeEquiv (q := fun a => v ∈ a.val) (fun a =>
    (certifiedPair_hasVertex h v a).symm)
  let j : {a : (certifiedGraph h).edgeSet // v ∈ a.val} ≃ (certifiedGraph h).incidenceSet v :=
    { toFun := fun a => ⟨a.val.val, (edge_mem_incidenceSet_iff (G := certifiedGraph h) (e := a.val)).mpr a.property⟩
      invFun := fun a => ⟨⟨a.val, a.property.1⟩, a.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact f.trans (g.trans j)

theorem certifiedGraph_degree (h : verified d n es = true) (v : Fin n) :
    (certifiedGraph h).degree v = (incident es v.val).length := by
  have hnd : (incident es v.val).Nodup :=
    (nodup_certified_edges h).filter _
  have he : Entry (incident es v.val) ≃ ((incident es v.val).toFinset : Type) :=
    Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm)
  rw [← SimpleGraph.card_incidenceSet_eq_degree, ← Fintype.card_congr (incident_equiv_degree h v),
    Fintype.card_congr he, Fintype.card_coe]
  exact List.toFinset_card_of_nodup hnd

/-- In the modulus representing the submitted number of colours, the
positive residue is the ordinary `(a+p-b)%p` with no accidental NAT truncation. -/
theorem color_nat_sub_val {p a b : ℕ} [NeZero p] (hb : b< p) :
    ((a : ZMod p)-(b : ZMod p)).val=(a+p-b)%p := by
  have hi : ((a+p:ℕ) : ZMod p)=(a:ZMod p) := by simp
  rw [← hi, ← Nat.cast_sub (show b≤ a+p by omega), ZMod.val_natCast]

noncomputable def certifiedColoring (h : verified d n es = true) :
    IntegerCircularEdgeColoring (certifiedGraph h) (3*d+2) 3 where
  colors e := ((certifiedEdgeEquiv h).symm e).val.color
  separated e f hef hv := by
    obtain ⟨v,hve,hvf⟩ := hv
    let a := (certifiedEdgeEquiv h).symm e
    let b := (certifiedEdgeEquiv h).symm f
    have haeq := (certifiedEdgeEquiv h).apply_symm_apply e
    have hbeq := (certifiedEdgeEquiv h).apply_symm_apply f
    have ha : v ∈ certifiedPair h a := by
      rw [← certifiedEdgeEquiv_val, haeq]
      exact hve
    have hb : v ∈ certifiedPair h b := by
      rw [← certifiedEdgeEquiv_val, hbeq]
      exact hvf
    have ha' : a.val ∈ incident es v.val := List.mem_filter.mpr
      ⟨a.property,(certifiedPair_hasVertex h v a).mp ha⟩
    have hb' : b.val ∈ incident es v.val := List.mem_filter.mpr
      ⟨b.property,(certifiedPair_hasVertex h v b).mp hb⟩
    have hab : a.val≠b.val := fun eq => hef ((certifiedEdgeEquiv h).symm.injective (Subtype.ext eq))
    have hs := (verified_separation h v ha' hb' hab).2
    change 3 ≤ ((b.val.color : ZMod (3*d+2))-(a.val.color : ZMod (3*d+2))).val
    rw [color_nat_sub_val (verified_ranges h a.property).2.2]
    exact hs

end CircularIndex.Tomdif
end

-- ===== from sc/lean/Conjectures/TomdifCircularIndexBounds.lean =====
section
/-! Actual simple-graph and real-circle bounds for the seven examples in #647. -/

namespace CircularIndex.Tomdif
open SimpleGraph

theorem verified_pos_degree {d n : ℕ} {es : List ColoredEdge}
    (h : verified d n es = true) : 0< d := by
  cases heq : es with
  | nil =>
    have hh := (verified_density h).2.2.1
    simp [heq] at hh
  | cons e tail =>
    have he : e ∈ es := by rw [heq]; simp
    have hr := verified_ranges h he
    let v : Fin n := ⟨e.left,hr.1.trans hr.2.1⟩
    have hei : e ∈ incident es v.val :=
      List.mem_filter.mpr ⟨he,occurs_iff.mpr (Or.inl rfl)⟩
    exact (List.length_pos_of_mem hei).trans_le (verified_degree_bound h v)

theorem certifiedGraph_lower {d n : ℕ} {es : List ColoredEdge}
    (h : verified d n es = true) :
    ((es.length : ℕ) : ℝ)/((n/2 : ℕ):ℝ) ≤ circularChromaticIndex (certifiedGraph h) := by
  have hdens := verified_density h
  have hd := verified_pos_degree h
  let c := (certifiedColoring h).toReal (by omega : 0<3) (by omega)
  have hm : 0<((n/2 : ℕ):ℝ) := by exact_mod_cast hdens.2.1
  apply le_csInf
  · exact ⟨_,⟨c⟩⟩
  · intro r hr
    have hi := hr.some.counting_bound
    rw [certifiedGraph_card_edges h, Fintype.card_fin] at hi
    exact (div_le_iff₀ hm).mpr hi

theorem certifiedGraph_upper {d n : ℕ} {es : List ColoredEdge}
    (h : verified d n es = true) :
    circularChromaticIndex (certifiedGraph h) ≤ (3*d+2:ℝ)/3 := by
  have hd := verified_pos_degree h
  have c := circularChromaticIndex_le_of_coloring
    ((certifiedColoring h).toReal (by omega : 0<3) (by omega))
  simpa [Nat.cast_add,Nat.cast_mul] using c

theorem certifiedGraph_upper_half {d n : ℕ} {es : List ColoredEdge}
    (h : verified d n es = true) :
    (d:ℝ)+1/2 < circularChromaticIndex (certifiedGraph h) ∧
      circularChromaticIndex (certifiedGraph h)<(d:ℝ)+1 := by
  have hdens := verified_density h
  have hm : 0<((n/2 : ℕ):ℝ) := by exact_mod_cast hdens.2.1
  constructor
  · apply lt_of_lt_of_le _ (certifiedGraph_lower h)
    apply (lt_div_iff₀ hm).mpr
    have he : ((2*d+1 : ℕ):ℝ)*((n/2:ℕ):ℝ) < ((2*es.length:ℕ):ℝ) := by
      exact_mod_cast hdens.2.2.1
    push_cast at he
    linarith only [he]
  · exact (certifiedGraph_upper h).trans_lt (by linarith)

theorem certifiedGraph_exact_if_tight {d n : ℕ} {es : List ColoredEdge}
    (h : verified d n es = true) (ht : 3*es.length=(3*d+2)*(n/2)) :
    circularChromaticIndex (certifiedGraph h)=(3*d+2:ℝ)/3 := by
  apply le_antisymm (certifiedGraph_upper h)
  apply le_trans _ (certifiedGraph_lower h)
  have hm : 0<((n/2 : ℕ):ℝ) := by exact_mod_cast (verified_density h).2.1
  apply (le_div_iff₀ hm).mpr
  have hh := congrArg (fun z : ℕ => (z:ℝ)) ht
  push_cast at hh
  linarith only [hh]

/-- Maximum degree is asserted with both the bound and an attaining vertex. -/
def UpperHalfExample (d : ℕ) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (i : DecidableRel G.Adj),
    letI := i
    (∀ v, G.degree v≤ d) ∧ (∃ v, G.degree v=d) ∧
      (d:ℝ)+1/2< circularChromaticIndex G ∧ circularChromaticIndex G<(d:ℝ)+1

theorem example_of_verified {d n : ℕ} {es : List ColoredEdge}
    (h : verified d n es = true) : UpperHalfExample d := by
  refine ⟨n,certifiedGraph h,inferInstance,?_,?_,certifiedGraph_upper_half h⟩
  · intro v
    rw [certifiedGraph_degree]
    exact verified_degree_bound h v
  · obtain ⟨v,hv⟩ := verified_degree_attained h
    exact ⟨v,(certifiedGraph_degree h v).trans hv⟩

theorem tomdif_upper_half_degrees {d : ℕ}
    (h : d∈({9,11,13,15,17,19,23} : Finset ℕ)) : UpperHalfExample d := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact example_of_verified verifies9
  · exact example_of_verified verifies11
  · exact example_of_verified verifies13
  · exact example_of_verified verifies15
  · exact example_of_verified verifies17
  · exact example_of_verified verifies19
  · exact example_of_verified verifies23

theorem tomdif_degree15_bracket :
    (171:ℝ)/11 ≤ circularChromaticIndex (certifiedGraph verifies15) ∧
      circularChromaticIndex (certifiedGraph verifies15) ≤ 47/3 :=
  ⟨certifiedGraph_lower verifies15, by
    calc
      _ ≤ (3*(15:ℝ)+2)/3 := certifiedGraph_upper verifies15
      _ = 47/3 := by norm_num⟩

set_option maxRecDepth 18000 in
theorem tomdif_degree9_exact :
    circularChromaticIndex (certifiedGraph verifies9) = (29:ℝ)/3 := by
  calc
    _ = (3*(9:ℝ)+2)/3 := certifiedGraph_exact_if_tight verifies9 (by decide +kernel)
    _ = (29:ℝ)/3 := by norm_num

set_option maxRecDepth 18000 in
theorem tomdif_degree11_exact :
    circularChromaticIndex (certifiedGraph verifies11) = (35:ℝ)/3 := by
  calc
    _ = (3*(11:ℝ)+2)/3 := certifiedGraph_exact_if_tight verifies11 (by decide +kernel)
    _ = (35:ℝ)/3 := by norm_num

set_option maxRecDepth 18000 in
theorem tomdif_degree13_exact :
    circularChromaticIndex (certifiedGraph verifies13) = (41:ℝ)/3 := by
  calc
    _ = (3*(13:ℝ)+2)/3 := certifiedGraph_exact_if_tight verifies13 (by decide +kernel)
    _ = (41:ℝ)/3 := by norm_num

set_option maxRecDepth 18000 in
theorem tomdif_degree17_exact :
    circularChromaticIndex (certifiedGraph verifies17) = (53:ℝ)/3 := by
  calc
    _ = (3*(17:ℝ)+2)/3 := certifiedGraph_exact_if_tight verifies17 (by decide +kernel)
    _ = (53:ℝ)/3 := by norm_num

set_option maxRecDepth 18000 in
theorem tomdif_degree19_exact :
    circularChromaticIndex (certifiedGraph verifies19) = (59:ℝ)/3 := by
  calc
    _ = (3*(19:ℝ)+2)/3 := certifiedGraph_exact_if_tight verifies19 (by decide +kernel)
    _ = (59:ℝ)/3 := by norm_num

set_option maxRecDepth 18000 in
theorem tomdif_degree23_exact :
    circularChromaticIndex (certifiedGraph verifies23) = (71:ℝ)/3 := by
  calc
    _ = (3*(23:ℝ)+2)/3 := certifiedGraph_exact_if_tight verifies23 (by decide +kernel)
    _ = (71:ℝ)/3 := by norm_num

end CircularIndex.Tomdif
end

-- ===== from sc/lean/Conjectures/CircularIndexAllDegrees.lean =====
section
/-! The combined answer to the Mazák–Zrubák upper-half question, using the
circulant construction, the insertion families, and tomdif's seven graphs. -/

namespace CircularIndex.Insertion

/-- Every integer maximum degree at least eight occurs for a finite simple
graph with real circular chromatic index strictly in the upper half. -/
theorem every_degree {d : ℕ} (hd : 8≤ d) : UpperHalf d := by
  by_cases he : d%2=0
  · exact every_even hd he
  by_cases h₁ : d%4=1 ∧ 21≤ d
  · exact every_one_mod_four h₁.2 h₁.1
  by_cases h₃ : d%4=3 ∧ 27≤ d
  · obtain ⟨n,G,i,hu,ha,hx⟩ := ThreeBlock.every_three_mod_four h₃.2 h₃.1
    exact upperHalf_of_exact (n := n) ⟨G,i,hu,ha,hx⟩
  apply Tomdif.tomdif_upper_half_degrees
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

end CircularIndex.Insertion
end

open Prove2MeCircularUpperHalfAllDegrees

open scoped BigOperators


/-! ## Bridge to the Prove2Me statement (new in this port) -/

namespace AllDegreesBridge

theorem colorable_iff {V : Type*} (G : SimpleGraph V) (r : ℝ) :
    Prove2MeCircularUpperHalfAllDegrees.Colorable G r ↔
      Nonempty (CircularIndex.RealCircularEdgeColoring G r) := by
  constructor
  · rintro ⟨h1, c, hc, hsep⟩
    exact ⟨⟨h1, c, fun e => (hc e).1, fun e => (hc e).2, fun e f hef hv => by
      rw [abs_sub_comm]; exact hsep e f hef hv⟩⟩
  · rintro ⟨C⟩
    exact ⟨C.one_le, C.colors, fun e => ⟨C.nonneg e, C.lt_radius e⟩, fun e f hef hv => by
      rw [abs_sub_comm]; exact C.separated e f hef hv⟩

theorem circleIndex_eq {V : Type*} (G : SimpleGraph V) :
    Prove2MeCircularUpperHalfAllDegrees.circleIndex G = CircularIndex.circularChromaticIndex G := by
  unfold Prove2MeCircularUpperHalfAllDegrees.circleIndex CircularIndex.circularChromaticIndex
  simp only [colorable_iff]

end AllDegreesBridge

theorem solution (d : ℕ) (hd : 8 ≤ d) : UpperHalf d := by
  obtain ⟨n, G, i, hle, ⟨v, hv⟩, hlo, hhi⟩ := CircularIndex.Insertion.every_degree hd
  letI := i
  refine ⟨n, G, ⟨fun w => ?_, ⟨v, ?_⟩⟩, ?_, ?_⟩
  · rw [SimpleGraph.ncard_neighborSet]; exact hle w
  · rw [SimpleGraph.ncard_neighborSet]; exact hv
  · rw [AllDegreesBridge.circleIndex_eq]; exact hlo
  · rw [AllDegreesBridge.circleIndex_eq]; exact hhi
