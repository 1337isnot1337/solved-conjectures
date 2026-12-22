import Mathlib
import Definitions.Def_Prove2MeCircularUpperHalfTwoResidues

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b, the
modules in the import closure of lean/Conjectures/CircularInsertionFamilies.lean (CircularIndex*,
CircularInsertion* and CircularDeleted* files), curated by OpenAI Codex and Cinna Davis (issue
#152). The construction is credited to contributor @aadrianvv. The question is from J. Mazak and
F. Zrubak, "Circular chromatic index of small graphs", arXiv:2603.08822, Section 8. Used under the MIT License:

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

Changes for Prove2Me: imports removed and each module wrapped in a `section`. Backports for
Mathlib 0df444a, written for this port and placed before the first module: the lemmas
`Sym2.mk_fst_out_snd_out` and `SimpleGraph.ncard_neighborSet` of newer Mathlib, with short proofs.
No other change to the source. The namespace `InsertionBridge` and the final theorem `solution`
are new: they identify the platform's `MaximumDegree` and `circleIndex` with the repository's
degree conditions and `circularChromaticIndex`, then apply `exact_one_two_blocks`.
-/

-- ===== backports for Mathlib 0df444a (written for this port) =====
section
theorem Sym2.mk_fst_out_snd_out {α : Type*} (e : Sym2 α) : s(e.out.1, e.out.2) = e :=
  Quot.out_eq e

theorem SimpleGraph.ncard_neighborSet {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : (G.neighborSet v).ncard = G.degree v := by
  rw [Set.ncard_eq_toFinset_card']
  rfl
end

-- ===== from lean/Conjectures/CircularIndexBase.lean =====
section
/-!
# The base matchings for the upper-half circulant family

These definitions are the two base edge classes in Section 2.3 of
`results/circular-index-upper-half-circulants/PROOF.md`.  All bounds below
hold for every `g ≥ 2`; there is no finite parameter cutoff.

This module proves the arithmetic properties of the base classes.  Circular
edge coloring, its optimality, and vertex connectivity are separate obligations.
-/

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

-- ===== from lean/Conjectures/CircularInsertionBasePairs.lean =====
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

-- ===== from lean/Conjectures/CircularInsertionBaseUnique.lean =====
section
/-! The formulas determine each labelled base edge uniquely. -/

namespace CircularIndex.Insertion

set_option maxHeartbeats 4000000 in
theorem basePair_unique {g ε η i j a b c d : Nat} (hg : 7≤g)
    (h : BasePair g ε i a b) (k : BasePair g η j c d) (he : ε=η) (hi : i=j) :
    a=c ∧ b=d := by
  cases h <;> cases k <;> omega

end CircularIndex.Insertion
end

-- ===== from lean/Conjectures/CircularInsertionBaseDisjoint.lean =====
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

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem basePair_length_injective {g ε η i j a b c d : Nat} (hg : 7 ≤ g)
    (h : BasePair g ε i a b) (k : BasePair g η j c d)
    (he : cyclicLength (6*g+1) a b = cyclicLength (6*g+1) c d) : ε=η ∧ i=j := by
  unfold cyclicLength at he
  cases h <;> cases k <;> omega

end CircularIndex.Insertion
end

-- ===== from lean/Conjectures/CircularInsertionRotations.lean =====
section
/-! Rotation indices and circular distances in the base colouring. -/

namespace CircularIndex.Insertion

def vertexCount (g : Nat) := 6*g+1

def rotate (n v shift : Nat) := if v+shift<n then v+shift else v+shift-n

theorem rotate_lt {n v s : Nat} (hv : v<n) (hs : s<n) : rotate n v s<n := by
  unfold rotate
  split <;> omega

theorem rotate_left_inj {n a b s : Nat} (ha : a<n) (hb : b<n) (_hs : s<n)
    (h : rotate n a s = rotate n b s) : a=b := by
  unfold rotate at h
  split at h <;> split at h <;> omega

theorem rotate_right_inj {n a s t : Nat} (_ha : a<n) (hs : s<n) (ht : t<n)
    (h : rotate n a s = rotate n a t) : s=t := by
  unfold rotate at h
  split at h <;> split at h <;> omega

def distance (n x y : Nat) := cyclicLength n (min x y) (max x y)

theorem distance_swap (n x y : Nat) : distance n x y = distance n y x := by
  simp only [distance,Nat.min_comm,Nat.max_comm]

theorem rotated_distance {n a b s : Nat} (hab : a<b) (hb : b<n) (hs : s<n) :
    distance n (rotate n a s) (rotate n b s) = cyclicLength n a b := by
  unfold distance rotate cyclicLength
  split <;> split <;> omega

theorem rotate_pair_inj {g a b s t : Nat} (hab : a<b) (hb : b<vertexCount g)
    (hs : s<vertexCount g) (ht : t<vertexCount g)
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

-- ===== from lean/Conjectures/CircularInsertionPositions.lean =====
section
/-! Locations of the inserted matching classes in the cyclic colour order. -/

namespace CircularIndex.Insertion

def classCount (g blocks : Nat) := 2*vertexCount g+3*blocks

/-- The first three positions form the first inserted block. In the two-block
schedule, positions 9, 10 and 11 give the translate of the first block. -/
def added (blocks c : Nat) : Prop := c<3 ∨ (blocks=2 ∧ 9≤c ∧ c<12)

instance (blocks c : Nat) : Decidable (added blocks c) := by unfold added; infer_instance

/-- The original class with the same allowed vertices as the scheduled class. -/
def reference (blocks c : Nat) :=
  if c<3 then c else if blocks=2 ∧ 12≤c then c-6 else c-3

theorem reference_lt {g blocks c : Nat} (hg : 7≤g) (hb : blocks=1 ∨ blocks=2)
    (hc : c<classCount g blocks) : reference blocks c < 2*vertexCount g := by
  unfold reference classCount vertexCount at *
  split_ifs <;> omega

theorem original_position_inj {blocks c d : Nat} (hc : ¬added blocks c)
    (hd : ¬added blocks d) (h : reference blocks c = reference blocks d) : c=d := by
  unfold added at hc hd
  unfold reference at h
  split_ifs at h <;> omega

def Near (p c d : Nat) : Prop := d=c+1 ∨ d=c+2 ∨ d+p=c+1 ∨ d+p=c+2

theorem near_reference {g blocks c d : Nat} (hg : 7≤g) (hb : blocks=1 ∨ blocks=2)
    (hc : c<classCount g blocks) (hd : d<classCount g blocks)
    (hn : Near (classCount g blocks) c d) :
    NearBase g (reference blocks c) (reference blocks d) ∨
    NearBase g (reference blocks d) (reference blocks c) := by
  unfold Near NearBase reference classCount vertexCount at *
  split_ifs <;> omega

def parallelStart (g ε j : Nat) := if j=0 then ε else 2*g+1+2*j

theorem parallel_support {g ε j : Nat} (hg : 7≤g) (hε : ε<2) (hj : j<g) :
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
theorem added_start {g blocks c j : Nat} (hg : 7≤g) (hj : j<g) (ha : added blocks c) :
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

theorem firstBlock_inj {g r s i j u v : Nat} (hg : 7≤g) (hr : r<3) (hs : s<3)
    (hi : i<g) (hj : j<g) (hu : u<2) (hv : v<2)
    (he : firstBlockStart g r i+u=firstBlockStart g s j+v) : r=s ∧ i=j ∧ u=v := by
  unfold firstBlockStart at he
  split_ifs at he <;> omega

theorem added_start_inj {g blocks c d i j : Nat} (hg : 7≤g) (hi : i<g) (hj : j<g)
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

-- ===== from lean/Conjectures/CircularInsertionEdges.lean =====
section
/-! Raw and rotated endpoints of the actual matching classes. -/

namespace CircularIndex.Insertion

noncomputable def chosenPair (g ε j : Nat) : Nat × Nat :=
  Classical.epsilon (fun z : Nat × Nat => BasePair g ε j z.1 z.2)

theorem chosenPair_spec {g ε j : Nat} (hg : 7≤g) (hε : ε<2) (hj : j<g) :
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

theorem rawPair_spec {g blocks c j : Nat} (hg : 7≤g) (hj : j<g) :
    let z := rawPair g blocks c j
    z.1<z.2 ∧ z.2<vertexCount g ∧ Support g (kind blocks c) z.1 ∧
      Support g (kind blocks c) z.2 := by
  dsimp only
  have he : kind blocks c < 2 := Nat.mod_lt _ (by decide)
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

theorem unit_start {n a b s t : Nat} (hn : 2<n) (ha : a+1<n) (_hb : b+1<n)
    (hs : s<n) (_ht : t<n)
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

theorem rotatedPair_bounds {g blocks c j : Nat} (hg : 7≤g) (hb : blocks=1 ∨ blocks=2)
    (hc : c<classCount g blocks) (hj : j<g) :
    let z := rotatedPair g blocks c j
    z.1<vertexCount g ∧ z.2<vertexCount g ∧ z.1≠z.2 := by
  obtain ⟨hab,hr,_,_⟩ := rawPair_spec (blocks := blocks) (c := c) hg hj
  have hs := baseShift_lt (reference_lt hg hb hc)
  exact ⟨rotate_lt (hab.trans hr) hs,rotate_lt hr hs,
    fun h => hab.ne (rotate_left_inj (hab.trans hr) hr hs h)⟩

theorem rotatedPair_distance {g blocks c j : Nat} (hg : 7≤g) (hb : blocks=1 ∨ blocks=2)
    (hc : c<classCount g blocks) (hj : j<g) :
    let z := rotatedPair g blocks c j
    let r := rawPair g blocks c j
    distance (vertexCount g) z.1 z.2 = cyclicLength (vertexCount g) r.1 r.2 := by
  obtain ⟨hab,hr,_,_⟩ := rawPair_spec (blocks := blocks) (c := c) hg hj
  exact rotated_distance hab hr (baseShift_lt (reference_lt hg hb hc))

theorem rawPair_unit {g blocks c j : Nat} (hg : 7≤g) (hc : added blocks c) :
    let r := rawPair g blocks c j
    cyclicLength (vertexCount g) r.1 r.2 = 1 := by
  dsimp only
  rw [rawPair,if_pos hc]
  change min ((parallelStart g (kind blocks c) j + 1) - parallelStart g (kind blocks c) j)
    (6*g+1-((parallelStart g (kind blocks c) j+1)-parallelStart g (kind blocks c) j)) = 1
  omega

theorem rawPair_long {g blocks c j : Nat} (hg : 7≤g) (hj : j<g) (hc : ¬added blocks c) :
    let r := rawPair g blocks c j
    2 ≤ cyclicLength (vertexCount g) r.1 r.2 := by
  dsimp only
  rw [rawPair,if_neg hc]
  exact (basePair_length_range hg (chosenPair_spec hg (Nat.mod_lt _ (by decide)) hj)).1

end CircularIndex.Insertion
end

-- ===== from lean/Conjectures/CircularInsertionEdgeInjective.lean =====
section
/-! No two entries of either circular schedule describe the same unordered edge. -/

namespace CircularIndex.Insertion

private theorem original_edges_inj {g blocks c d i j : Nat} (hg : 7≤g) (hb : blocks=1 ∨ blocks=2)
    (hc : c<classCount g blocks) (hd : d<classCount g blocks) (hi : i<g) (hj : j<g)
    (hac : ¬added blocks c) (had : ¬added blocks d)
    (hl : cyclicLength (vertexCount g) (rawPair g blocks c i).1 (rawPair g blocks c i).2 =
          cyclicLength (vertexCount g) (rawPair g blocks d j).1 (rawPair g blocks d j).2)
    (he : SameEnds (rotatedPair g blocks c i).1 (rotatedPair g blocks c i).2
                   (rotatedPair g blocks d j).1 (rotatedPair g blocks d j).2) :
    c=d ∧ i=j := by
  have h₁ := chosenPair_spec hg (show kind blocks c<2 from Nat.mod_lt _ (by decide)) hi
  have h₂ := chosenPair_spec hg (show kind blocks d<2 from Nat.mod_lt _ (by decide)) hj
  simp only [rawPair,if_neg hac,if_neg had] at hl
  obtain ⟨hk,hij⟩ := basePair_length_injective hg h₁ h₂ hl
  subst j
  simp only [rotatedPair,rawPair,if_neg hac,if_neg had,←hk] at he
  obtain ⟨hab,hr,_,_⟩ := basePair_bounds hg h₁
  have hrc := reference_lt hg hb hc
  have hrd := reference_lt hg hb hd
  have ht := rotate_pair_inj hab hr (baseShift_lt hrc) (baseShift_lt hrd) he
  exact ⟨original_position_inj hac had (baseShift_inj hrc hrd hk ht),rfl⟩

theorem rotatedPair_inj {g blocks c d i j : Nat} (hg : 7≤g) (hb : blocks=1 ∨ blocks=2)
    (hc : c<classCount g blocks) (hd : d<classCount g blocks) (hi : i<g) (hj : j<g)
    (he : SameEnds (rotatedPair g blocks c i).1 (rotatedPair g blocks c i).2
                   (rotatedPair g blocks d j).1 (rotatedPair g blocks d j).2) :
    c=d ∧ i=j := by
  have hl := (rotatedPair_distance hg hb hc hi).symm.trans
    ((same_distance (n := vertexCount g) he).trans (rotatedPair_distance hg hb hd hj))
  by_cases hac : added blocks c <;> by_cases had : added blocks d
  · have hs₁ := baseShift_lt (reference_lt hg hb hc)
    have hs₂ := baseShift_lt (reference_lt hg hb hd)
    have hb₁ := (parallel_support hg (show kind blocks c<2 from Nat.mod_lt _ (by decide)) hi).2.2
    have hb₂ := (parallel_support hg (show kind blocks d<2 from Nat.mod_lt _ (by decide)) hj).2.2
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

-- ===== from lean/Conjectures/CircularInsertionWindows.lean =====
section
/-! Meeting edges have different colours separated by at least three positions. -/

namespace CircularIndex.Insertion

def Meeting (z w : Nat × Nat) : Prop :=
  z.1=w.1 ∨ z.1=w.2 ∨ z.2=w.1 ∨ z.2=w.2

theorem same_class_matching {g blocks c i j : Nat} (hg : 7≤g) (hb : blocks=1 ∨ blocks=2)
    (hc : c<classCount g blocks) (hi : i<g) (hj : j<g)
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
  have hε : kind blocks c<2 := Nat.mod_lt _ (by decide)
  by_cases ha : added blocks c
  · exact parallel_matching hε (by simpa only [Meeting,rawPair,if_pos ha] using hraw)
  · exact basePair_matching hg (chosenPair_spec hg hε hi) (chosenPair_spec hg hε hj)
      (by simpa only [Meeting,rawPair,if_neg ha] using hraw)

theorem scheduled_window {g blocks c d i j : Nat} (hg : 7≤g) (hb : blocks=1 ∨ blocks=2)
    (hc : c<classCount g blocks) (hd : d<classCount g blocks) (hi : i<g) (hj : j<g)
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

-- ===== from lean/Conjectures/CircularIndexCirculant.lean =====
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

-- ===== from lean/Conjectures/CircularIndexClassArithmetic.lean =====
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

-- ===== from lean/Conjectures/CircularIndexColoring.lean =====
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

-- ===== from lean/Conjectures/CircularIndexCounting.lean =====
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

-- ===== from lean/Conjectures/CircularIndexReal.lean =====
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

-- ===== from lean/Conjectures/CircularIndexOptimality.lean =====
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

-- ===== from lean/Conjectures/CircularInsertionSchedule.lean =====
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
    have hkk : (0 : ℝ)<k := by exact_mod_cast hk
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

-- ===== from lean/Conjectures/CircularInsertionGraphs.lean =====
section
/-! A cyclic schedule of actual edges on 6g+1 labelled vertices for both insertion graphs. -/

namespace CircularIndex.Insertion

private theorem near_of_small {p : ℕ} [NeZero p] (hp : 3≤p) {c d : Fin p}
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
  · rw [Nat.mod_eq_sub_mod (by omega : p≤c.val+k),Nat.mod_eq_of_lt (by omega)] at he
    omega

section
variable {g blocks : ℕ} (hg : 7≤g) (hb : blocks=1 ∨ blocks=2)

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
    · have hp : 3≤classCount g blocks := by unfold classCount vertexCount; omega
      let _ : NeZero (classCount g blocks) := ⟨by omega⟩
      by_contra! hlt
      exact scheduled_window hg hb i.1.isLt j.1.isLt i.2.isLt j.2.isLt
        (near_of_small hp hcol hlt) hm

end

/-- Both literal graphs from the one- and two-block constructions have the
stated maximum degree, with attainment, and exact real circular index. -/
theorem insertion_family {g blocks : ℕ} (hg : 7≤g) (hb : blocks=1 ∨ blocks=2) :
    let S := insertionSchedule hg hb
    (∀ v, S.graph.degree v ≤ 4*g+blocks) ∧ (∃ v, S.graph.degree v = 4*g+blocks) ∧
    circularChromaticIndex S.graph = ((4*g+blocks : ℕ) : ℝ)+2/3 := by
  let S := insertionSchedule hg hb
  have hp : 3≤classCount g blocks := by unfold classCount vertexCount; omega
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

-- ===== from lean/Conjectures/CircularIndexDegree.lean =====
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

-- ===== from lean/Conjectures/CircularDeletedColoring.lean =====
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
    have hm : 0 < ((n/2 : ℕ) : ℝ) := by exact_mod_cast (show 0<n/2 by omega)
    exact (div_le_iff₀ hm).mpr hi

theorem index_bounds {n p q : ℕ} [NeZero p] {F : Finset (Sym2 (Fin n))} {rows inverse : Array ℕ}
    (h : ∀ v, RowValid F p q rows inverse v) (hn : 2 ≤ n) (hq : 0 < q) (hqp : q ≤ p)
    (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    ((n.choose 2 - F.card : ℕ) : ℝ)/((n/2 : ℕ) : ℝ) ≤ circularChromaticIndex (graph n F) ∧
    circularChromaticIndex (graph n F) ≤ (p : ℝ)/q :=
  bounds_of_card h hn hq hqp (card_edges F hF)

end CircularIndex.Deleted
end

-- ===== from lean/Conjectures/CircularDeletedWitness11.lean =====
section
/-! Labelled colourings on 11 vertices in the repository certificate. -/

namespace CircularIndex.Deleted

namespace Witness10

def deleted : Finset (Sym2 (Fin 11)) := {s(0,1), s(2,3)}

private def rows : Array ℕ := #[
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

private def inverse : Array ℕ := #[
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
private theorem checked : ∀ v, RowValid deleted 32 3 rows inverse v := by decide

/-- The density lower bound and the circular colouring of the labelled graph. -/
theorem bounds :
    (53 : ℝ)/5 ≤ circularChromaticIndex (graph 11 deleted) ∧
    circularChromaticIndex (graph 11 deleted) ≤ (32 : ℝ)/3 := by
  have hF : ∀ a ∈ deleted, ¬a.IsDiag := by
    simp only [deleted, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      Sym2.mk_isDiag_iff]
    decide
  have c := index_bounds checked (by decide) (by decide) (by decide) hF
  have hc : (Nat.choose 11 2 - deleted.card : ℕ) = 53 := by decide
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
    decide
  · exact lt_of_lt_of_le (by norm_num) bounds.1
  · exact lt_of_le_of_lt bounds.2 (by norm_num)

end Witness10

namespace Witness11

def deleted : Finset (Sym2 (Fin 11)) := {s(0,1), s(2,3), s(4,5)}

private def rows : Array ℕ := #[
  0x5130f07030a0d1100ffff,
  0xb0402101406120d08ffff,
  0x130a1103050c0fffffffff,
  0xf02070509000bffffffff,
  0x906041401ffffffffffff,
  0x308130e10ffffffffffff,
  0x70e0b12ffffffffffffff,
  0x10c09ffffffffffffffff,
  0xd00ffffffffffffffffff,
  0x11ffffffffffffffffffff,
  0xffffffffffffffffffffff]

private def inverse : Array ℕ := #[
  0xff09ff03ff08ff04ffff05ffff07ff0aff06ffff02,
  0x6ff04ff07ffff03ff0affff02ff05ff09ff08ffff,
  0xff0aff08ff04ffff05ff09ff01ffff06ff07ffff00,
  0xffffff00ff0aff01ff04ff06ff08ff07ffff09ff05,
  0x7ff01ffff02ff00ff03ff0affff09ff08ffff06ff,
  0xff08ffff06ff07ff02ff00ff09ff01ffff0affff03,
  0x1ff07ff05ff09ffff08ff03ff0aff02ff00ff04ff,
  0x4ff06ff01ff05ff09ffff08ff00ff03ff02ff0aff,
  0xff05ff02ff00ff0aff06ff07ff03ffff04ff01ff09,
  0xff00ff0affff06ff07ff02ff05ff04ff01ff03ff08,
  0xff02ff09ff03ff08ff01ff04ff06ff00ff05ff07ff]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem checked : ∀ v, RowValid deleted 21 2 rows inverse v := by decide

/-- The density lower bound and the circular colouring of the labelled graph. -/
theorem bounds :
    (52 : ℝ)/5 ≤ circularChromaticIndex (graph 11 deleted) ∧
    circularChromaticIndex (graph 11 deleted) ≤ (21 : ℝ)/2 := by
  have hF : ∀ a ∈ deleted, ¬a.IsDiag := by
    simp only [deleted, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      Sym2.mk_isDiag_iff]
    decide
  have c := index_bounds checked (by decide) (by decide) (by decide) hF
  have hc : (Nat.choose 11 2 - deleted.card : ℕ) = 52 := by decide
  rw [hc] at c
  exact c

end Witness11

namespace Witness12

def deleted : Finset (Sym2 (Fin 11)) := {s(0,1), s(1,2), s(0,2)}

private def rows : Array ℕ := #[
  0x120f0803050d0a00ffffff,
  0x100b0e1401090604ffffff,
  0x80d0601030b1311ffffff,
  0x613020a0c0f08ffffffff,
  0xc0204100e00ffffffffff,
  0x211130507ffffffffffff,
  0x14091012ffffffffffffff,
  0xe070cffffffffffffffff,
  0xa00ffffffffffffffffff,
  0x4ffffffffffffffffffff,
  0xffffffffffffffffffffff]

private def inverse : Array ℕ := #[
  0xffff0affff09ff05ffff04ff08ffff06ff07ffff03,
  0x7ffffff0aff08ffff09ff05ffff04ff03ffff06ff,
  0xff04ff03ffffff09ff05ffff0aff08ffff06ff07ff,
  0xff09ff02ff05ffff06ff07ff04ff0aff01ff08ff00,
  0xff02ffff07ff06ff0aff00ff03ff01ff08ff09ff05,
  0xff08ff09ff03ff00ff02ff01ff06ff07ffff0aff04,
  0xaff07ff08ff04ff03ffff09ff05ff00ff02ff01ff,
  0x1ff06ff04ff0aff08ff03ffff09ff05ff00ff02ff,
  0xff05ffff06ff01ff07ff0aff00ff02ff04ff03ff09,
  0xff03ff05ff00ff02ff01ff06ff07ffff0aff04ff08,
  0x6ff00ff01ff07ff04ff08ff02ff03ff09ff05ffff]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem checked : ∀ v, RowValid deleted 21 2 rows inverse v := by decide

/-- The density lower bound and the circular colouring of the labelled graph. -/
theorem bounds :
    (52 : ℝ)/5 ≤ circularChromaticIndex (graph 11 deleted) ∧
    circularChromaticIndex (graph 11 deleted) ≤ (21 : ℝ)/2 := by
  have hF : ∀ a ∈ deleted, ¬a.IsDiag := by
    simp only [deleted, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      Sym2.mk_isDiag_iff]
    decide
  have c := index_bounds checked (by decide) (by decide) (by decide) hF
  have hc : (Nat.choose 11 2 - deleted.card : ℕ) = 52 := by decide
  rw [hc] at c
  exact c

end Witness12

namespace Witness13

def deleted : Finset (Sym2 (Fin 11)) := {s(0,1), s(0,2), s(0,3)}

private def rows : Array ℕ := #[
  0x13110e07030c00ffffffff,
  0x204100b120e080600ffff,
  0xd1305090710020bffffff,
  0xf02140d090411ffffffff,
  0x4060c130f0affffffffff,
  0x608120114ffffffffffff,
  0xb0d0105ffffffffffffff,
  0x110f03ffffffffffffffff,
  0x80affffffffffffffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffffff]

private def inverse : Array ℕ := #[
  0xff0aff09ffff08ff05ffffffff07ffffff06ffff04,
  0xffff06ff08ff05ffff07ffff04ff03ff09ff0aff02,
  0xff09ffff05ffff0aff03ff07ff06ff08ffff04ff01,
  0x8ffff04ff0aff07ff02ff06ffff01ff05ff09ffff,
  0xff07ff03ff06ffff08ff05ff01ff09ff0aff02ff00,
  0x6ff08ff02ff01ff00ff04ff09ff0aff03ffff07ff,
  0x5ff01ffff04ff09ff0aff03ff02ff07ff00ff08ff,
  0xff04ff0aff09ff03ff01ff02ff00ff06ff08ff05ff,
  0x3ff05ff01ff00ff04ff09ff0affff02ff07ff06ff,
  0xff02ff00ff07ff06ffff08ff05ff04ff01ff03ff0a,
  0xff00ff07ff03ff02ff06ffff08ff05ff04ff01ff09]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem checked : ∀ v, RowValid deleted 21 2 rows inverse v := by decide

/-- The density lower bound and the circular colouring of the labelled graph. -/
theorem bounds :
    (52 : ℝ)/5 ≤ circularChromaticIndex (graph 11 deleted) ∧
    circularChromaticIndex (graph 11 deleted) ≤ (21 : ℝ)/2 := by
  have hF : ∀ a ∈ deleted, ¬a.IsDiag := by
    simp only [deleted, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      Sym2.mk_isDiag_iff]
    decide
  have c := index_bounds checked (by decide) (by decide) (by decide) hF
  have hc : (Nat.choose 11 2 - deleted.card : ℕ) = 52 := by decide
  rw [hc] at c
  exact c

end Witness13

namespace Witness14

def deleted : Finset (Sym2 (Fin 11)) := {s(0,1), s(1,2), s(2,3)}

private def rows : Array ℕ := #[
  0xe04110813060c0200ffff,
  0x1080d120f0a1404ffffff,
  0x5020f0c11080affffffff,
  0x9060b100d1412ffffffff,
  0x30e05010710ffffffffff,
  0x120c010e03ffffffffffff,
  0xb000905ffffffffffffff,
  0x140a03ffffffffffffffff,
  0x713ffffffffffffffffff,
  0x10ffffffffffffffffffff,
  0xffffffffffffffffffffff]

private def inverse : Array ℕ := #[
  0xff06ff08ffff0aff04ffffff07ff05ff09ff03ff02,
  0x4ff07ffff06ff08ffff05ff09ffffff03ffff0aff,
  0xffffff06ff08ffff07ff04ff05ffff0affff09ff00,
  0x5ff04ff07ffff06ff08ff0affff09ff01ff00ffff,
  0x1ff03ff05ff09ff00ff02ffff06ff08ff0aff07ff,
  0x3ff0aff04ff07ff09ff01ff02ff00ffff06ff08ff,
  0xff00ff02ff01ff03ff0aff08ff04ff07ff05ffff09,
  0xaff01ff03ff05ff02ff09ff00ffff06ff08ff04ff,
  0xff09ff00ff02ff01ff03ff06ff0aff04ff07ff05ff,
  0xff08ffff0aff04ff05ff07ff01ff03ff00ff02ff06,
  0x7ff05ff09ff00ffff06ff03ff08ff02ff04ff01ff]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem checked : ∀ v, RowValid deleted 21 2 rows inverse v := by decide

/-- The density lower bound and the circular colouring of the labelled graph. -/
theorem bounds :
    (52 : ℝ)/5 ≤ circularChromaticIndex (graph 11 deleted) ∧
    circularChromaticIndex (graph 11 deleted) ≤ (21 : ℝ)/2 := by
  have hF : ∀ a ∈ deleted, ¬a.IsDiag := by
    simp only [deleted, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      Sym2.mk_isDiag_iff]
    decide
  have c := index_bounds checked (by decide) (by decide) (by decide) hF
  have hc : (Nat.choose 11 2 - deleted.card : ℕ) = 52 := by decide
  rw [hc] at c
  exact c

end Witness14

namespace Witness15

def deleted : Finset (Sym2 (Fin 11)) := {s(0,1), s(1,2), s(3,4)}

private def rows : Array ℕ := #[
  0xe0710130c02050900ffff,
  0xa030c0f08061401ffffff,
  0xc050e070a130311ffffff,
  0x60b040d130fffffffffff,
  0x1001120b0e08ffffffffff,
  0xd0a1104ffffffffffff,
  0x2100600ffffffffffffff,
  0x40902ffffffffffffffff,
  0x814ffffffffffffffffff,
  0x12ffffffffffffffffffff,
  0xffffffffffffffffffffff]

private def inverse : Array ℕ := #[
  0xff07ffff08ff0aff06ffff03ff09ff04ffff05ff02,
  0x4ffffffff07ffff08ff0aff06ff05ffff09ff03ff,
  0xff05ff03ffff08ff0aff06ffff07ff09ff04ffff00,
  0xff06ff02ff05ff07ff09ff00ffff0aff08ffff01ff,
  0x1ff08ff0aff06ffff07ffff05ffff00ff02ff09ff,
  0xff02ff07ff03ff09ffff08ff04ff01ff06ff00ff0a,
  0xff03ffff09ff04ff00ff02ff01ff08ff05ff0aff07,
  0xff00ff05ff01ff03ff04ff09ff02ffff0aff08ff06,
  0x9ff04ff00ff02ff01ff05ff0aff06ff03ff07ffff,
  0x8ff0aff06ffff05ff03ff07ff00ff02ff01ff04ff,
  0xffff09ff04ff00ff02ff01ff08ff03ff07ff06ff05]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem checked : ∀ v, RowValid deleted 21 2 rows inverse v := by decide

/-- The density lower bound and the circular colouring of the labelled graph. -/
theorem bounds :
    (52 : ℝ)/5 ≤ circularChromaticIndex (graph 11 deleted) ∧
    circularChromaticIndex (graph 11 deleted) ≤ (21 : ℝ)/2 := by
  have hF : ∀ a ∈ deleted, ¬a.IsDiag := by
    simp only [deleted, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      Sym2.mk_isDiag_iff]
    decide
  have c := index_bounds checked (by decide) (by decide) (by decide) hF
  have hc : (Nat.choose 11 2 - deleted.card : ℕ) = 52 := by decide
  rw [hc] at c
  exact c

end Witness15

end CircularIndex.Deleted
end

-- ===== from lean/Conjectures/CircularDeletedWitness15.lean =====
section
/-! Labelled colourings on 15 vertices in the repository certificate. -/

namespace CircularIndex.Deleted

namespace Witness21

def deleted : Finset (Sym2 (Fin 15)) := {s(0,1), s(2,3), s(4,5)}

private def rows : Array ℕ := #[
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

private def inverse : Array ℕ := #[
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
private theorem checked : ∀ v, RowValid deleted 44 3 rows inverse v := by decide

/-- The density lower bound and the circular colouring of the labelled graph. -/
theorem bounds :
    (102 : ℝ)/7 ≤ circularChromaticIndex (graph 15 deleted) ∧
    circularChromaticIndex (graph 15 deleted) ≤ (44 : ℝ)/3 := by
  have hF : ∀ a ∈ deleted, ¬a.IsDiag := by
    simp only [deleted, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      Sym2.mk_isDiag_iff]
    decide
  have c := index_bounds checked (by decide) (by decide) (by decide) hF
  have hc : (Nat.choose 15 2 - deleted.card : ℕ) = 102 := by decide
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
    decide
  · exact lt_of_lt_of_le (by norm_num) bounds.1
  · exact lt_of_le_of_lt bounds.2 (by norm_num)

end Witness21

end CircularIndex.Deleted
end

-- ===== from lean/Conjectures/CircularDeletedWitness19.lean =====
section
/-! Labelled colourings on 19 vertices in the repository certificate. -/

namespace CircularIndex.Deleted

namespace Witness27

def deleted : Finset (Sym2 (Fin 19)) := {s(0,1), s(2,3), s(4,5), s(6,7)}

private def rows : Array ℕ := #[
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

private def inverse : Array ℕ := #[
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
private theorem checked : ∀ v, RowValid deleted 56 3 rows inverse v := by decide

/-- The density lower bound and the circular colouring of the labelled graph. -/
theorem bounds :
    (167 : ℝ)/9 ≤ circularChromaticIndex (graph 19 deleted) ∧
    circularChromaticIndex (graph 19 deleted) ≤ (56 : ℝ)/3 := by
  have hF : ∀ a ∈ deleted, ¬a.IsDiag := by
    simp only [deleted, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      Sym2.mk_isDiag_iff]
    decide
  have c := index_bounds checked (by decide) (by decide) (by decide) hF
  have hc : (Nat.choose 19 2 - deleted.card : ℕ) = 167 := by decide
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
    decide
  · exact lt_of_lt_of_le (by norm_num) bounds.1
  · exact lt_of_le_of_lt bounds.2 (by norm_num)

end Witness27

end CircularIndex.Deleted
end

-- ===== from lean/Conjectures/CircularDeletedWitness23.lean =====
section
/-! Labelled colourings on 23 vertices in the repository certificate. -/

namespace CircularIndex.Deleted

namespace Witness28

def deleted : Finset (Sym2 (Fin 23)) := {s(0,1), s(2,3), s(4,5), s(6,7), s(8,9)}

private def rows : Array ℕ := #[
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

private def inverse : Array ℕ := #[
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
private theorem checked : ∀ v, RowValid deleted 68 3 rows inverse v := by decide

/-- The density lower bound and the circular colouring of the labelled graph. -/
theorem bounds :
    (248 : ℝ)/11 ≤ circularChromaticIndex (graph 23 deleted) ∧
    circularChromaticIndex (graph 23 deleted) ≤ (68 : ℝ)/3 := by
  have hF : ∀ a ∈ deleted, ¬a.IsDiag := by
    simp only [deleted, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      Sym2.mk_isDiag_iff]
    decide
  have c := index_bounds checked (by decide) (by decide) (by decide) hF
  have hc : (Nat.choose 23 2 - deleted.card : ℕ) = 248 := by decide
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
    decide
  · exact lt_of_lt_of_le (by norm_num) bounds.1
  · exact lt_of_le_of_lt bounds.2 (by norm_num)

end Witness28

end CircularIndex.Deleted
end

-- ===== from lean/Conjectures/CircularTableColoring.lean =====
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

-- ===== from lean/Conjectures/CircularInsertionDegree21.lean =====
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

private def inverse : Array ℕ := #[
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

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem checked : ∀ v, ValidAt G 65 3 rows inverse v := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem degree_table : ∀ v : Fin 31, countedDegree G v = degrees[v.val]?.getD 0 := by
  decide

set_option maxRecDepth 8000 in
theorem exact_index_and_degree :
    (∀ v, G.degree v ≤ 21) ∧ G.degree 0 = 21 ∧
    circularChromaticIndex G = (65 : ℝ)/3 := by
  apply table_exact (d := 21) (e := 325) (degrees := fun w => degrees[w.val]?.getD 0) 0
    checked degree_table <;> decide

end CircularIndex.Deleted.Degree21
end

-- ===== from lean/Conjectures/CircularInsertionDegree25.lean =====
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

private def inverse : Array ℕ := #[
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

private def degrees : Array ℕ := #[25, 25, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25]

abbrev G := tableGraph 37 77 rows

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem checked : ∀ v, ValidAt G 77 3 rows inverse v := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem degree_table : ∀ v : Fin 37, countedDegree G v = degrees[v.val]?.getD 0 := by
  decide

theorem exact_index_and_degree :
    (∀ v, G.degree v ≤ 25) ∧ G.degree 0 = 25 ∧
    circularChromaticIndex G = (77 : ℝ)/3 := by
  apply table_exact (d := 25) (e := 462) (degrees := fun w => degrees[w.val]?.getD 0) 0
    checked degree_table <;> decide

end CircularIndex.Deleted.Degree25
end

-- ===== from lean/Conjectures/CircularInsertionDegree26.lean =====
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

private def inverse : Array ℕ := #[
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

private def degrees : Array ℕ := #[26, 26, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]

abbrev G := tableGraph 37 80 rows

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem checked : ∀ v, ValidAt G 80 3 rows inverse v := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem degree_table : ∀ v : Fin 37, countedDegree G v = degrees[v.val]?.getD 0 := by
  decide

theorem exact_index_and_degree :
    (∀ v, G.degree v ≤ 26) ∧ G.degree 0 = 26 ∧
    circularChromaticIndex G = (80 : ℝ)/3 := by
  apply table_exact (d := 26) (e := 480) (degrees := fun w => degrees[w.val]?.getD 0) 0
    checked degree_table <;> decide

end CircularIndex.Deleted.Degree26
end

-- ===== from lean/Conjectures/CircularInsertionFamilies.lean =====
section
/-! The full one- and two-block exact-index theorems and their degree corollaries. -/

namespace CircularIndex.Insertion

def ExactAtOrder (n d : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (i : DecidableRel G.Adj),
    letI := i
    (∀ v, G.degree v≤d) ∧ (∃ v, G.degree v=d) ∧ circularChromaticIndex G = (d : ℝ)+2/3

def UpperHalf (d : ℕ) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (i : DecidableRel G.Adj),
    letI := i
    (∀ v, G.degree v≤d) ∧ (∃ v, G.degree v=d) ∧
      (d : ℝ)+1/2 < circularChromaticIndex G ∧ circularChromaticIndex G < (d : ℝ)+1

private theorem exactAtOrder_of_checked {n d p : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) (hp : p=3*d+2)
    (h : (∀ w,G.degree w≤d) ∧ G.degree v=d ∧ circularChromaticIndex G=(p : ℝ)/3) :
    ExactAtOrder n d := by
  refine ⟨G,inferInstance,h.1,⟨v,h.2.1⟩,?_⟩
  rw [h.2.2,hp]
  push_cast
  ring

/-- Theorems 1 and 1′, including the exceptional 37-vertex base at g=6. -/
theorem exact_one_two_blocks {g b : ℕ} (hg : 6≤g) (hb : b=1 ∨ b=2) :
    ExactAtOrder (6*g+1) (4*g+b) := by
  by_cases h₆ : g=6
  · subst g
    rcases hb with rfl|rfl
    · exact exactAtOrder_of_checked _ _ (by decide) Deleted.Degree25.exact_index_and_degree
    · exact exactAtOrder_of_checked _ _ (by decide) Deleted.Degree26.exact_index_and_degree
  · have hg' : 7≤g := by omega
    have h := insertion_family hg' hb
    exact ⟨(insertionSchedule hg' hb).graph,Classical.decRel _,h⟩

theorem upperHalf_of_exact {n d : ℕ} (h : ExactAtOrder n d) : UpperHalf d := by
  obtain ⟨G,i,hu,ha,he⟩ := h
  exact ⟨n,G,i,hu,ha,by rw [he]; linarith,by rw [he]; linarith⟩

private theorem upperHalf_of_checked {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) {r : ℝ} (hr : r=(d : ℝ)+1) (h : (∀ w, G.degree w≤d) ∧ G.degree v=d ∧
    (d : ℝ)+1/2<circularChromaticIndex G ∧ circularChromaticIndex G<r) : UpperHalf d :=
  ⟨n,G,inferInstance,h.1,⟨v,h.2.1⟩,h.2.2.1,h.2.2.2.trans_eq hr⟩

/-- Corollary 3 for every eligible degree congruent to two modulo four. -/
theorem every_two_mod_four {d : ℕ} (hd : 10≤d) (hm : d%4=2) : UpperHalf d := by
  by_cases h : d<26
  · rcases (show d=10 ∨ d=14 ∨ d=18 ∨ d=22 by omega) with rfl|rfl|rfl|rfl
    · exact upperHalf_of_checked (Deleted.graph 11 Deleted.Witness10.deleted) 4 (r := 11) (by norm_num) Deleted.Witness10.upper_half
    · exact upperHalf_of_checked (Deleted.graph 15 Deleted.Witness21.deleted) 6 (r := 15) (by norm_num) Deleted.Witness21.upper_half
    · exact upperHalf_of_checked (Deleted.graph 19 Deleted.Witness27.deleted) 8 (r := 19) (by norm_num) Deleted.Witness27.upper_half
    · exact upperHalf_of_checked (Deleted.graph 23 Deleted.Witness28.deleted) 10 (r := 23) (by norm_num) Deleted.Witness28.upper_half
  · have h' : d=4*(d/4)+2 := by omega
    exact h' ▸ upperHalf_of_exact (exact_one_two_blocks (g := d/4) (by omega) (Or.inr rfl))

/-- Together with the previously verified circulants, this covers every even degree from eight. -/
theorem every_even {d : ℕ} (hd : 8≤d) (he : d%2=0) : UpperHalf d := by
  rcases (show d%4=2 ∨ d%4=0 by omega) with hm|hm
  · exact every_two_mod_four (by omega) hm
  · let g := d/4
    have hg : 2≤g := by dsimp [g]; omega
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
theorem every_one_mod_four {d : ℕ} (hd : 21≤d) (hm : d%4=1) : UpperHalf d := by
  by_cases h : d=21
  · subst d
    exact upperHalf_of_exact (exactAtOrder_of_checked _ _ (by decide) Deleted.Degree21.exact_index_and_degree)
  · have h' : d=4*(d/4)+1 := by omega
    exact h' ▸ upperHalf_of_exact (exact_one_two_blocks (g := d/4) (by omega) (Or.inl rfl))

end CircularIndex.Insertion
end

open Prove2MeCircularUpperHalfTwoResidues

open scoped BigOperators

/-! Bridge (new for this port): the platform's `MaximumDegree` and `circleIndex` are the
repository's degree conditions and `circularChromaticIndex`. -/
namespace InsertionBridge

theorem circleIndex_eq {V : Type*} (G : SimpleGraph V) :
    circleIndex G = CircularIndex.circularChromaticIndex G := by
  unfold circleIndex CircularIndex.circularChromaticIndex
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, c, hc, hsep⟩
    exact ⟨⟨h1, c, fun e => (hc e).1, fun e => (hc e).2, fun e f hef hv => by
      rw [abs_sub_comm]; exact hsep e f hef hv⟩⟩
  · rintro ⟨C⟩
    exact ⟨C.one_le, C.colors, fun e => ⟨C.nonneg e, C.lt_radius e⟩, fun e f hef hv => by
      rw [abs_sub_comm]; exact C.separated e f hef hv⟩

theorem ncard_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    Set.ncard (G.neighborSet v) = G.degree v := by
  exact SimpleGraph.ncard_neighborSet G v

theorem exists_of_exact {n d : ℕ} (h : CircularIndex.Insertion.ExactAtOrder n d) :
    ExistsWithIndex n d ((d : ℝ) + 2/3) := by
  obtain ⟨G, i, hle, ⟨v, hv⟩, hidx⟩ := h
  let _ := i
  refine ⟨G, ⟨fun w => ?_, v, ?_⟩, ?_⟩
  · rw [ncard_eq_degree]; exact hle w
  · rw [ncard_eq_degree]; exact hv
  · rw [circleIndex_eq]; exact hidx

end InsertionBridge

theorem solution :
    (∀ g : ℕ, 7 ≤ g → ExistsWithIndex (6*g+1) (4*g+2) (4*(g : ℝ)+2+2/3)) ∧
    (∀ g : ℕ, 6 ≤ g → ExistsWithIndex (6*g+1) (4*g+1) (4*(g : ℝ)+1+2/3)) := by
  constructor
  · intro g hg
    have h := InsertionBridge.exists_of_exact
      (CircularIndex.Insertion.exact_one_two_blocks (g := g) (b := 2) (by omega) (Or.inr rfl))
    have e : ((4*g+2 : ℕ) : ℝ) + 2/3 = 4*(g : ℝ)+2+2/3 := by push_cast; ring
    rw [e] at h
    exact h
  · intro g hg
    have h := InsertionBridge.exists_of_exact
      (CircularIndex.Insertion.exact_one_two_blocks (g := g) (b := 1) hg (Or.inl rfl))
    have e : ((4*g+1 : ℕ) : ℝ) + 2/3 = 4*(g : ℝ)+1+2/3 := by push_cast; ring
    rw [e] at h
    exact h
