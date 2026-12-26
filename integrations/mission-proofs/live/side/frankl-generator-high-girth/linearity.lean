import Definitions.Def_Prove2MeFranklHighGirthFrequencies
import Mathlib

/-!
Ported from the solved-conjectures repository,
https://github.com/1337isnot1337/solved-conjectures, commit 63769c62
(directory `lean/Conjectures/`, the 16 modules in the import closure of
`FranklLargeTheorem`: FranklLopsided, FranklArithmetic, FranklLargeBound, FranklLargeIncidence,
FranklLargeSelection, FranklLargeNeighbors, FranklLargeCoverage, FranklLopsidedHarris,
FranklLopsidedCoordinates, FranklLargeLopsided, FranklLargeProbability, FranklFamily,
FranklFamilyIndependent, FranklLargeQuery, FranklFamilyCanonical, FranklLargeTheorem).
Lean formalization committed by Cinna Davis; written proof in
`results/frankl-generator-families/HIGH-GIRTH.md`.
This file uses only the imports `Definitions.Def_Prove2MeFranklHighGirthFrequencies` and `Mathlib`.

Modified for Prove2Me: the modules are concatenated in dependency order
(imports, `module` and `public section` lines removed; the code compiles unchanged
under Lean 4.33.1 / Mathlib 0df444a3), and a new bridge (in `solution`)
instantiates the source theorem `Frankl.Large.large_generator_frequency` with the
generators indexed by the subtype of `F`.

The source code is distributed under the MIT License:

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
-/

set_option autoImplicit false
-- ===== from lean/Conjectures/FranklLopsided.lean =====
section
public section

/-! Finite counting form of the lopsided local lemma used for canonical
generator selections. All conditional estimates are expressed without division,
so empty conditioning events need no exceptional convention. -/

namespace Frankl.Lopsided

open Finset

variable {R Ω ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [Fintype Ω] [DecidableEq Ω]

/-- Configurations that avoid every event indexed by `s`. -/
def avoid (bad : ι → Finset Ω) (s : Finset ι) : Finset Ω :=
  univ.filter fun ω => ∀ i ∈ s, ω ∉ bad i

@[simp] theorem mem_avoid (bad : ι → Finset Ω) (s : Finset ι) (ω : Ω) :
    ω ∈ avoid bad s ↔ ∀ i ∈ s, ω ∉ bad i := by
  simp [avoid]

@[simp] theorem avoid_empty (bad : ι → Finset Ω) : avoid bad ∅ = univ := by
  ext ω
  simp

theorem avoid_antitone (bad : ι → Finset Ω) {s t : Finset ι} (hst : s ⊆ t) :
    avoid bad t ⊆ avoid bad s := by
  intro ω hω
  simp only [mem_avoid] at hω ⊢
  exact fun i hi => hω i (hst hi)

variable [DecidableEq ι]

theorem avoid_insert (bad : ι → Finset Ω) (s : Finset ι) (i : ι) :
    avoid bad (insert i s) = avoid bad s \ bad i := by
  ext ω
  simp [and_comm]

theorem avoid_union (bad : ι → Finset Ω) (s t : Finset ι) :
    avoid bad (s ∪ t) = avoid bad s ∩ avoid bad t := by
  ext ω
  simp only [mem_avoid, mem_union, mem_inter]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨hs, ht⟩ i (hi | hi)
    · exact hs i hi
    · exact ht i hi

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem card_avoid_insert_add (bad : ι → Finset Ω) (s : Finset ι) (i : ι) :
    ((avoid bad (insert i s)).card : R) + ((bad i ∩ avoid bad s).card : R) =
      ((avoid bad s).card : R) := by
  rw [avoid_insert, inter_comm]
  have h := congrArg (fun n : ℕ => (n : R))
    (card_sdiff_add_card_inter (avoid bad s) (bad i))
  simpa only [Nat.cast_add] using h

/-- Multiply successive avoidance estimates. The starting set and the added
set need not be disjoint. -/
theorem avoid_union_card_lower (bad : ι → Finset Ω) (s t : Finset ι)
    {x : R} (hx : x ≤ 1)
    (hbound : ∀ i ∈ t, ∀ r ⊆ t, i ∉ r →
      ((bad i ∩ avoid bad (s ∪ r)).card : R) ≤
        x * ((avoid bad (s ∪ r)).card : R)) :
    (1 - x) ^ t.card * ((avoid bad s).card : R) ≤
      ((avoid bad (s ∪ t)).card : R) := by
  revert hbound
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    intro hbound
    have ht := ih (fun j hj r hr hjr =>
      hbound j (mem_insert_of_mem hj) r (hr.trans (subset_insert i t)) hjr)
    have hb := hbound i (mem_insert_self i t) t (subset_insert i t) hi
    have hstep : (1 - x) * ((avoid bad (s ∪ t)).card : R) ≤
        ((avoid bad (insert i (s ∪ t))).card : R) := by
      have hsplit := card_avoid_insert_add (R := R) bad (s ∪ t) i
      calc
        (1 - x) * ((avoid bad (s ∪ t)).card : R)
            = ((avoid bad (s ∪ t)).card : R) -
                x * ((avoid bad (s ∪ t)).card : R) := by rw [sub_mul, one_mul]
        _ ≤ ((avoid bad (s ∪ t)).card : R) -
              ((bad i ∩ avoid bad (s ∪ t)).card : R) := sub_le_sub_left hb _
        _ = ((avoid bad (insert i (s ∪ t))).card : R) :=
          (eq_sub_iff_add_eq.mpr hsplit).symm
    have hx0 : 0 ≤ 1 - x := sub_nonneg.mpr hx
    calc
      (1 - x) ^ (insert i t).card * ((avoid bad s).card : R)
          = (1 - x) * ((1 - x) ^ t.card * ((avoid bad s).card : R)) := by
              rw [card_insert_of_notMem hi, pow_succ', mul_assoc]
      _ ≤ (1 - x) * ((avoid bad (s ∪ t)).card : R) := mul_le_mul_of_nonneg_left ht hx0
      _ ≤ ((avoid bad (s ∪ insert i t)).card : R) := by
        simpa only [union_insert] using hstep

/-- The symmetric lopsided local lemma, as a bound for every finite
conditioning set. The nonneighbor hypothesis is the only probabilistic input. -/
theorem conditional_card_bound (bad : ι → Finset Ω) (neighbors : ι → Finset ι)
    (D : ℕ) {p x : R} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hdegree : ∀ i, (neighbors i).card ≤ D)
    (hp : p ≤ x * (1 - x) ^ D)
    (hlopsided : ∀ i t, i ∉ t → Disjoint t (neighbors i) →
      ((bad i ∩ avoid bad t).card : R) ≤ p * ((avoid bad t).card : R)) :
    ∀ s i, i ∉ s →
      ((bad i ∩ avoid bad s).card : R) ≤ x * ((avoid bad s).card : R) := by
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro i his
    let t := s \ neighbors i
    let u := s ∩ neighbors i
    have htu : t ∪ u = s := by
      dsimp [t, u]
      exact sdiff_union_inter s (neighbors i)
    have hts : t ⊆ s := sdiff_subset
    have hus : u ⊆ s := inter_subset_left
    have huN : u ⊆ neighbors i := inter_subset_right
    have htN : Disjoint t (neighbors i) := sdiff_disjoint
    have hti : i ∉ t := fun hi => his (hts hi)
    have hconditional : ∀ j ∈ u, ∀ r ⊆ u, j ∉ r →
        ((bad j ∩ avoid bad (t ∪ r)).card : R) ≤
          x * ((avoid bad (t ∪ r)).card : R) := by
      intro j hju r hru hjr
      have hjt : j ∉ t := by
        intro hjt
        exact disjoint_left.mp htN hjt (huN hju)
      have hjtr : j ∉ t ∪ r := by simpa only [mem_union, not_or] using ⟨hjt, hjr⟩
      have htr : t ∪ r ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨union_subset hts (hru.trans hus), ?_⟩
        intro heq
        exact hjtr (heq.symm ▸ hus hju)
      exact ih (t ∪ r) htr j hjtr
    have hden := avoid_union_card_lower bad t u hx1 hconditional
    rw [htu] at hden
    have hnum : ((bad i ∩ avoid bad s).card : R) ≤
        ((bad i ∩ avoid bad t).card : R) := by
      exact Nat.cast_le.mpr
        (card_le_card (inter_subset_inter_left (avoid_antitone bad hts)))
    have huD : u.card ≤ D := (card_le_card huN).trans (hdegree i)
    have hpow : (1 - x) ^ D ≤ (1 - x) ^ u.card :=
      pow_le_pow_of_le_one (sub_nonneg.mpr hx1) (sub_le_self _ hx0) huD
    have hp' : p ≤ x * (1 - x) ^ u.card :=
      hp.trans (mul_le_mul_of_nonneg_left hpow hx0)
    calc
      ((bad i ∩ avoid bad s).card : R)
          ≤ ((bad i ∩ avoid bad t).card : R) := hnum
      _ ≤ p * ((avoid bad t).card : R) := hlopsided i t hti htN
      _ ≤ (x * (1 - x) ^ u.card) * ((avoid bad t).card : R) :=
        mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg _)
      _ = x * ((1 - x) ^ u.card * ((avoid bad t).card : R)) := mul_assoc _ _ _
      _ ≤ x * ((avoid bad s).card : R) := mul_le_mul_of_nonneg_left hden hx0

/-- A query depends on only the added conditioning events. An upper bound
after the other events are avoided loses at most one factor `1-x` per added
event. This is the counting form used for point absence. -/
theorem query_card_bound (bad : ι → Finset Ω) (query : Finset Ω)
    (s t : Finset ι) {x q : R} (hx1 : x ≤ 1) (hq : 0 ≤ q)
    (hbound : ∀ i ∈ t, ∀ r ⊆ t, i ∉ r →
      ((bad i ∩ avoid bad (s ∪ r)).card : R) ≤
        x * ((avoid bad (s ∪ r)).card : R))
    (hquery : ((query ∩ avoid bad s).card : R) ≤
      q * ((avoid bad s).card : R)) :
    (1 - x) ^ t.card * ((query ∩ avoid bad (s ∪ t)).card : R) ≤
      q * ((avoid bad (s ∪ t)).card : R) := by
  have hden := avoid_union_card_lower bad s t hx1 hbound
  have hnum : ((query ∩ avoid bad (s ∪ t)).card : R) ≤
      ((query ∩ avoid bad s).card : R) := by
    exact Nat.cast_le.mpr (card_le_card
      (inter_subset_inter_left (avoid_antitone bad (subset_union_left : s ⊆ s ∪ t))))
  have hpow : 0 ≤ (1 - x) ^ t.card := pow_nonneg (sub_nonneg.mpr hx1) _
  calc
    (1 - x) ^ t.card * ((query ∩ avoid bad (s ∪ t)).card : R)
        ≤ (1 - x) ^ t.card * (q * ((avoid bad s).card : R)) :=
      mul_le_mul_of_nonneg_left (hnum.trans hquery) hpow
    _ = q * ((1 - x) ^ t.card * ((avoid bad s).card : R)) := mul_left_comm _ _ _
    _ ≤ q * ((avoid bad (s ∪ t)).card : R) := mul_le_mul_of_nonneg_left hden hq

end Frankl.Lopsided
end

-- ===== from lean/Conjectures/FranklArithmetic.lean =====
section
/-!
Exact numerical bounds for the large-generator argument in
`results/frankl-generator-families/HIGH-GIRTH.md`.

These theorems only discharge its arithmetic. They do not assume or assert
the combinatorial lopsided-dependence or uniform-union statements.
-/

namespace FranklArithmetic

/-- The sufficient local-lemma test holds for every integer `k ≥ 15`. -/
theorem sufficient_test (k : ℕ) (hk : 15 ≤ k) :
    (2 * (k : ℝ)) * (3 / 4 : ℝ) ^ k ≤ 20 / 49 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hkR : (15 : ℝ) ≤ k := by exact_mod_cast hk
    have hp : 0 ≤ (3 / 4 : ℝ) ^ k := by positivity
    have hstep : (2 * ((k : ℝ) + 1)) * (3 / 4 : ℝ) ≤ 2 * (k : ℝ) := by
      nlinarith
    calc
      (2 * ((k + 1 : ℕ) : ℝ)) * (3 / 4 : ℝ) ^ (k + 1) =
          ((2 * ((k : ℝ) + 1)) * (3 / 4 : ℝ)) * (3 / 4 : ℝ) ^ k := by
        push_cast
        rw [pow_succ]
        ring
      _ ≤ (2 * (k : ℝ)) * (3 / 4 : ℝ) ^ k := mul_le_mul_of_nonneg_right hstep hp
      _ ≤ 20 / 49 := ih

/-- The chosen conditional-event bound. -/
noncomputable def eventBound (k : ℕ) : ℝ := 1 / (7 * (k : ℝ))

theorem eventBound_pos {k : ℕ} (hk : 0 < k) : 0 < eventBound k := by
  unfold eventBound
  positivity

theorem eventBound_le_one {k : ℕ} (hk : 0 < k) : eventBound k ≤ 1 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold eventBound
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 7 * k)).2
  nlinarith

theorem avoidance_block {k : ℕ} (hk : 0 < k) :
    5 / 7 ≤ (1 - eventBound k) ^ (2 * k) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : eventBound k ≤ 1 := eventBound_le_one hk
  have h := one_add_mul_le_pow (a := -eventBound k) (by linarith : -2 ≤ -eventBound k)
    (2 * k)
  have hid : 1 + ((2 * k : ℕ) : ℝ) * (-eventBound k) = 5 / 7 := by
    unfold eventBound
    push_cast
    field_simp
    ring
  rw [hid] at h
  simpa only [sub_eq_add_neg] using h

/-- The exact event probability meets the lopsided local-lemma criterion. -/
theorem lopsided_criterion {k : ℕ} (hk : 15 ≤ k) :
    (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k ≤
      eventBound k * (1 - eventBound k) ^ (2 * k) := by
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have htest := sufficient_test k hk
  have hnum : (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k ≤ eventBound k * (5 / 7) := by
    unfold eventBound
    calc
      (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k ≤ (5 / 7) / (7 * (k : ℝ)) := by
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < 7 * k)).2
        nlinarith
      _ = 1 / (7 * (k : ℝ)) * (5 / 7) := by ring
  exact hnum.trans (mul_le_mul_of_nonneg_left (avoidance_block hk0)
    (eventBound_pos hk0).le)

/-- Three blocks of at most `2k` conditioning events have avoidance at least `(5/7)^3`. -/
theorem avoidance_three_blocks {k : ℕ} (hk : 0 < k) :
    (5 / 7 : ℝ) ^ 3 ≤ (1 - eventBound k) ^ (3 * (2 * k)) := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 7) (avoidance_block hk) 3
  simpa [pow_mul, Nat.mul_comm] using h

/-- The query factor is exactly `343/1000`, without decimal rounding. -/
theorem absence_bound {k : ℕ} (hk : 0 < k) :
    (1 / 8 : ℝ) / (1 - eventBound k) ^ (3 * (2 * k)) ≤ 343 / 1000 := by
  have h := avoidance_three_blocks hk
  have hd : (0 : ℝ) < (1 - eventBound k) ^ (3 * (2 * k)) :=
    lt_of_lt_of_le (by norm_num) h
  apply (div_le_iff₀ hd).2
  nlinarith

theorem presence_of_absence {p : ℝ} (hp : p ≤ 343 / 1000) : 657 / 1000 ≤ 1 - p := by
  linarith

end FranklArithmetic
end

-- ===== from lean/Conjectures/FranklLargeBound.lean =====
section
/-! Assemble the exact cardinal conditioning estimates with the all-parameter
numerical inequalities. The separate incidence/selection modules discharge
the hypotheses for actual three-regular linear generating families. -/

namespace Frankl.LargeBound

open Finset Frankl.Lopsided FranklArithmetic

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]

/-- The exact `343/1000` absence bound, without division by the size of the
conditioning event. Every combinatorial hypothesis remains explicit here. -/
theorem cardinal_absence_bound (k : ℕ) (hk : 15 ≤ k)
    (bad : ι → Finset Ω) (neighbors : ι → Finset ι)
    (query : Finset Ω) (readers : Finset ι)
    (hdegree : ∀ i, (neighbors i).card ≤ 2 * k)
    (hreaders : readers.card ≤ 3 * (2 * k))
    (hlopsided : ∀ i t, i ∉ t → Disjoint t (neighbors i) →
      ((bad i ∩ avoid bad t).card : ℝ) ≤
        ((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) * ((avoid bad t).card : ℝ))
    (hquery : 8 * (query ∩ avoid bad (univ \ readers)).card =
      (avoid bad (univ \ readers)).card) :
    1000 * (query ∩ avoid bad univ).card ≤ 343 * (avoid bad univ).card := by
  have hk0 : 0 < k := by omega
  let x := eventBound k
  have hx0 : 0 ≤ x := (eventBound_pos hk0).le
  have hx1 : x ≤ 1 := eventBound_le_one hk0
  have hb := conditional_card_bound bad neighbors (2 * k) hx0 hx1 hdegree
    (lopsided_criterion hk) hlopsided
  have hq : ((query ∩ avoid bad (univ \ readers)).card : ℝ) ≤
      (1 / 8 : ℝ) * ((avoid bad (univ \ readers)).card : ℝ) := by
    have he : (8 : ℝ) * ((query ∩ avoid bad (univ \ readers)).card : ℝ) =
        ((avoid bad (univ \ readers)).card : ℝ) := by exact_mod_cast hquery
    linarith
  have hbounds : ∀ i ∈ readers, ∀ r ⊆ readers, i ∉ r →
      ((bad i ∩ avoid bad ((univ \ readers) ∪ r)).card : ℝ) ≤
        x * ((avoid bad ((univ \ readers) ∪ r)).card : ℝ) := by
    intro i hi r hr hir
    apply hb
    simp only [mem_union, mem_sdiff, mem_univ, true_and, not_or, not_not]
    exact ⟨hi, hir⟩
  have hconditioning := query_card_bound bad query (univ \ readers) readers hx1
    (by norm_num : (0 : ℝ) ≤ 1 / 8) hbounds hq
  have hunion : (univ \ readers : Finset ι) ∪ readers = univ := by
    ext i
    simp
  rw [hunion] at hconditioning
  have hpower : (1 - x) ^ (3 * (2 * k)) ≤ (1 - x) ^ readers.card :=
    pow_le_pow_of_le_one (sub_nonneg.mpr hx1) (by linarith) hreaders
  have hcount : (0 : ℝ) ≤ ((query ∩ avoid bad univ).card : ℝ) := by positivity
  have hsmall := mul_le_mul_of_nonneg_right hpower hcount
  have hfloor := avoidance_three_blocks hk0
  have hfloorCount := mul_le_mul_of_nonneg_right hfloor hcount
  have hout : (1000 : ℝ) * ((query ∩ avoid bad univ).card : ℝ) ≤
      343 * ((avoid bad univ).card : ℝ) := by
    dsimp [x] at hconditioning hsmall
    norm_num at hfloorCount
    nlinarith
  exact_mod_cast hout

end Frankl.LargeBound
end

-- ===== from lean/Conjectures/FranklLargeIncidence.lean =====
section
/-! The exact dependency neighborhoods for three-regular linear generating
families. A generator of size `k` has exactly `2*k` distinct neighbors. -/


namespace Frankl.Large

open Finset

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Generator indices containing a point. -/
def incident (G : ι → Finset α) (a : α) : Finset ι :=
  univ.filter fun e => a ∈ G e

@[simp] theorem mem_incident (G : ι → Finset α) (a : α) (e : ι) :
    e ∈ incident G a ↔ a ∈ G e := by simp [incident]

variable [DecidableEq ι]

/-- The other generators containing a given point of `e`. -/
def otherIncident (G : ι → Finset α) (e : ι) (a : α) : Finset ι :=
  (incident G a).erase e

@[simp] theorem mem_otherIncident (G : ι → Finset α) (e : ι) (a : α) (f : ι) :
    f ∈ otherIncident G e a ↔ f ≠ e ∧ a ∈ G f := by
  simp [otherIncident]

/-- Distinct generators meeting `e`. -/
def neighbors (G : ι → Finset α) (e : ι) : Finset ι :=
  univ.filter fun f => f ≠ e ∧ (G e ∩ G f).Nonempty

@[simp] theorem mem_neighbors (G : ι → Finset α) (e f : ι) :
    f ∈ neighbors G e ↔ f ≠ e ∧ (G e ∩ G f).Nonempty := by
  simp [neighbors]

@[simp] theorem self_not_mem_neighbors (G : ι → Finset α) (e : ι) :
    e ∉ neighbors G e := by simp

theorem neighbors_symm (G : ι → Finset α) (e f : ι) :
    f ∈ neighbors G e ↔ e ∈ neighbors G f := by
  simp only [mem_neighbors, ne_comm, inter_comm]

theorem neighbors_eq_biUnion (G : ι → Finset α) (e : ι) :
    neighbors G e = (G e).biUnion (otherIncident G e) := by
  ext f
  simp only [mem_neighbors, mem_biUnion, mem_otherIncident, nonempty_def, mem_inter]
  constructor
  · rintro ⟨hfe, a, hae, haf⟩
    exact ⟨a, hae, hfe, haf⟩
  · rintro ⟨a, hae, hfe, haf⟩
    exact ⟨hfe, a, hae, haf⟩

theorem card_otherIncident (G : ι → Finset α)
    (hregular : ∀ a, (incident G a).card = 3) {e : ι} {a : α} (ha : a ∈ G e) :
    (otherIncident G e a).card = 2 := by
  rw [otherIncident, card_erase_of_mem (mem_incident G a e |>.mpr ha), hregular]

theorem otherIncident_pairwiseDisjoint (G : ι → Finset α)
    (hlinear : ∀ e f, e ≠ f → (G e ∩ G f).card ≤ 1) (e : ι) :
    (G e : Set α).PairwiseDisjoint (otherIncident G e) := by
  intro a ha b hb hab
  apply disjoint_left.mpr
  intro f hfa hfb
  obtain ⟨hfe, haf⟩ := (mem_otherIncident G e a f).mp hfa
  obtain ⟨_, hbf⟩ := (mem_otherIncident G e b f).mp hfb
  exact hab (card_le_one.mp (hlinear e f hfe.symm) a (mem_inter.mpr ⟨ha, haf⟩)
    b (mem_inter.mpr ⟨hb, hbf⟩))

/-- Every point of `e` contributes its own two distinct neighboring
generators; linearity prevents repetitions between different points. -/
theorem card_neighbors (G : ι → Finset α) (k : ℕ)
    (hsize : ∀ e, (G e).card = k)
    (hregular : ∀ a, (incident G a).card = 3)
    (hlinear : ∀ e f, e ≠ f → (G e ∩ G f).card ≤ 1) (e : ι) :
    (neighbors G e).card = 2 * k := by
  rw [neighbors_eq_biUnion, card_biUnion (otherIncident_pairwiseDisjoint G hlinear e)]
  calc
    ∑ a ∈ G e, (otherIncident G e a).card = ∑ _a ∈ G e, 2 :=
      sum_congr rfl (fun a ha => card_otherIncident G hregular ha)
    _ = 2 * k := by simp [hsize, Nat.mul_comm]

/-- The omitted-generator event reads exactly these possible bits. -/
def eventSupport (G : ι → Finset α) (e : ι) : Finset ι :=
  insert e (neighbors G e)

@[simp] theorem mem_eventSupport (G : ι → Finset α) (e f : ι) :
    f ∈ eventSupport G e ↔ f = e ∨ f ∈ neighbors G e := by
  simp [eventSupport]

theorem incident_subset_eventSupport (G : ι → Finset α) {a : α} {e : ι}
    (hae : a ∈ G e) : incident G a ⊆ eventSupport G e := by
  intro f hf
  by_cases hfe : f = e
  · exact mem_eventSupport G e f |>.mpr (Or.inl hfe)
  · apply (mem_eventSupport G e f).mpr
    right
    exact (mem_neighbors G e f).mpr
      ⟨hfe, a, mem_inter.mpr ⟨hae, (mem_incident G a f).mp hf⟩⟩

theorem card_eventSupport (G : ι → Finset α) (k : ℕ)
    (hsize : ∀ e, (G e).card = k)
    (hregular : ∀ a, (incident G a).card = 3)
    (hlinear : ∀ e f, e ≠ f → (G e ∩ G f).card ≤ 1) (e : ι) :
    (eventSupport G e).card = 2 * k + 1 := by
  rw [eventSupport, card_insert_of_notMem (self_not_mem_neighbors G e),
    card_neighbors G k hsize hregular hlinear e]

/-- Events whose support reads one of the bits incident to a point. -/
def pointReaders (G : ι → Finset α) (a : α) : Finset ι :=
  (incident G a).biUnion (eventSupport G)

theorem mem_pointReaders (G : ι → Finset α) (a : α) (f : ι) :
    f ∈ pointReaders G a ↔ (eventSupport G f ∩ incident G a).Nonempty := by
  simp only [pointReaders, mem_biUnion, nonempty_def, mem_inter, mem_eventSupport]
  constructor
  · rintro ⟨e, he, hfe | hfe⟩
    · subst f
      exact ⟨e, Or.inl rfl, he⟩
    · exact ⟨e, Or.inr ((neighbors_symm G e f).mp hfe), he⟩
  · rintro ⟨e, hef | hef, he⟩
    · subst e
      exact ⟨f, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr ((neighbors_symm G f e).mp hef)⟩

/-- The point-absence query needs at most `3D` conditioning events, where
`D=2k`. The three bits incident to the point are counted only once. -/
theorem card_pointReaders_le (G : ι → Finset α) (k : ℕ) (hk : 1 ≤ k)
    (hsize : ∀ e, (G e).card = k)
    (hregular : ∀ a, (incident G a).card = 3)
    (hlinear : ∀ e f, e ≠ f → (G e ∩ G f).card ≤ 1) (a : α) :
    (pointReaders G a).card ≤ 3 * (2 * k) := by
  let I := incident G a
  let extra := I.biUnion fun e => eventSupport G e \ I
  have hsubset : pointReaders G a ⊆ I ∪ extra := by
    intro f hf
    obtain ⟨e, he, hfe⟩ := mem_biUnion.mp hf
    by_cases hfi : f ∈ I
    · exact mem_union_left _ hfi
    · exact mem_union_right _ (mem_biUnion.mpr ⟨e, he, mem_sdiff.mpr ⟨hfe, hfi⟩⟩)
  have hcard (e : ι) (he : e ∈ I) :
      (eventSupport G e \ I).card = 2 * k - 2 := by
    have hI : I ⊆ eventSupport G e :=
      incident_subset_eventSupport G ((mem_incident G a e).mp he)
    rw [card_sdiff_of_subset hI, card_eventSupport G k hsize hregular hlinear e,
      show I.card = 3 from hregular a]
    exact Nat.add_sub_add_right (2 * k) 1 2
  have hextra : extra.card ≤ ∑ e ∈ I, (eventSupport G e \ I).card := card_biUnion_le
  have hsum : ∑ e ∈ I, (eventSupport G e \ I).card = 3 * (2 * k - 2) := by
    calc
      ∑ e ∈ I, (eventSupport G e \ I).card = ∑ _e ∈ I, (2 * k - 2) :=
        sum_congr rfl hcard
      _ = 3 * (2 * k - 2) := by simp [show I.card = 3 from hregular a]
  have htwo : 2 ≤ 2 * k := by simpa using Nat.mul_le_mul_left 2 hk
  calc
    (pointReaders G a).card ≤ I.card + extra.card :=
      (card_le_card hsubset).trans (card_union_le I extra)
    _ ≤ 3 + ∑ e ∈ I, (eventSupport G e \ I).card := by
      rw [show I.card = 3 from hregular a]
      exact Nat.add_le_add_left hextra 3
    _ = 3 + 3 * (2 * k - 2) := by rw [hsum]
    _ ≤ 6 + 3 * (2 * k - 2) := Nat.add_le_add_right (by decide) _
    _ = 3 * (2 + (2 * k - 2)) := by rw [Nat.mul_add]
    _ = 3 * (2 * k) := by rw [Nat.add_comm 2, Nat.sub_add_cancel htwo]

end Frankl.Large
end

-- ===== from lean/Conjectures/FranklLargeSelection.lean =====
section
/-! Literal unions, canonical selections, and locality of the omitted but
covered generator events. -/


namespace Frankl.Large

open Finset

variable {α ι : Type*} [DecidableEq α]

def generated (G : ι → Finset α) (s : Finset ι) : Finset α := s.biUnion G

@[simp] theorem mem_generated (G : ι → Finset α) (s : Finset ι) (a : α) :
    a ∈ generated G s ↔ ∃ e ∈ s, a ∈ G e := by simp [generated]

theorem generated_mono (G : ι → Finset α) {s t : Finset ι} (hst : s ⊆ t) :
    generated G s ⊆ generated G t := by
  intro a ha
  obtain ⟨e, he, hae⟩ := (mem_generated G s a).mp ha
  exact (mem_generated G t a).mpr ⟨e, hst he, hae⟩

theorem generator_subset_generated (G : ι → Finset α) {s : Finset ι} {e : ι}
    (he : e ∈ s) : G e ⊆ generated G s := by
  intro a ha
  exact (mem_generated G s a).mpr ⟨e, he, ha⟩

/-- The event that a generator was omitted but all its points were covered. -/
def Bad (G : ι → Finset α) (e : ι) (s : Finset ι) : Prop :=
  e ∉ s ∧ G e ⊆ generated G s

instance [DecidableEq ι] (G : ι → Finset α) (e : ι) (s : Finset ι) : Decidable (Bad G e s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The selected indices are exactly the generators contained in their union. -/
def canonical (G : ι → Finset α) (s : Finset ι) : Prop :=
  ∀ e, e ∈ s ↔ G e ⊆ generated G s

theorem canonical_iff_no_bad (G : ι → Finset α) (s : Finset ι) :
    canonical G s ↔ ∀ e, ¬ Bad G e s := by
  classical
  constructor
  · intro h e hb
    exact hb.1 ((h e).mpr hb.2)
  · intro h e
    constructor
    · exact generator_subset_generated G
    · intro hcovered
      by_contra hnot
      exact h e ⟨hnot, hcovered⟩

variable [Fintype ι] [DecidableEq ι]

def badEvent (G : ι → Finset α) (e : ι) : Finset (Finset ι) :=
  univ.filter (Bad G e)

@[simp] theorem mem_badEvent (G : ι → Finset α) (e : ι) (s : Finset ι) :
    s ∈ badEvent G e ↔ Bad G e s := by simp [badEvent]

omit [DecidableEq ι] in
theorem point_absent_iff (G : ι → Finset α) (s : Finset ι) (a : α) :
    a ∉ generated G s ↔ Disjoint s (incident G a) := by
  rw [Finset.disjoint_left]
  simp only [mem_generated, not_exists, mem_incident, not_and]

omit [Fintype ι] in
theorem bad_of_enlargement (G : ι → Finset α) {s t : Finset ι} {e : ι}
    (hst : s ⊆ t) (henew : e ∉ t \ s) (hbad : Bad G e s) : Bad G e t := by
  constructor
  · intro het
    exact henew (mem_sdiff.mpr ⟨het, hbad.1⟩)
  · exact hbad.2.trans (generated_mono G hst)

/-- Agreement on the actual dependency support completely determines a bad
event, with no regularity or linearity assumptions. -/
theorem bad_iff_of_agree_on_support (G : ι → Finset α) (e : ι)
    {s t : Finset ι}
    (hagree : ∀ f ∈ eventSupport G e, f ∈ s ↔ f ∈ t) :
    Bad G e s ↔ Bad G e t := by
  have hsupp (a : α) (ha : a ∈ G e) (f : ι) (haf : a ∈ G f) :
      f ∈ eventSupport G e := by
    by_cases hfe : f = e
    · exact (mem_eventSupport G e f).mpr (Or.inl hfe)
    · exact (mem_eventSupport G e f).mpr
        (Or.inr ((mem_neighbors G e f).mpr ⟨hfe, a, mem_inter.mpr ⟨ha, haf⟩⟩))
  have hcover : G e ⊆ generated G s ↔ G e ⊆ generated G t := by
    constructor
    · intro hs a ha
      obtain ⟨f, hf, haf⟩ := (mem_generated G s a).mp (hs ha)
      exact (mem_generated G t a).mpr ⟨f, (hagree f (hsupp a ha f haf)).mp hf, haf⟩
    · intro ht a ha
      obtain ⟨f, hf, haf⟩ := (mem_generated G t a).mp (ht ha)
      exact (mem_generated G s a).mpr ⟨f, (hagree f (hsupp a ha f haf)).mpr hf, haf⟩
  have he := hagree e ((mem_eventSupport G e e).mpr (Or.inl rfl))
  exact and_congr (not_congr he) hcover

/-- Adding a generator outside an event's support leaves that event unchanged. -/
theorem bad_insert_outside (G : ι → Finset α) (e f : ι) (s : Finset ι)
    (hf : f ∉ eventSupport G e) : Bad G e (insert f s) ↔ Bad G e s := by
  apply bad_iff_of_agree_on_support
  intro j hj
  have hjf : j ≠ f := fun h => hf (h ▸ hj)
  simp [hjf]

/-- Nonneighbor-event avoidance decreases as the central event's neighbor
bits are switched on. This gives the lower families in the Harris slices. -/
theorem no_bad_antitone_on_neighbors (G : ι → Finset α) (e : ι) (T : Finset ι)
    (hT : Disjoint T (neighbors G e)) {s t : Finset ι}
    (hst : s ⊆ t) (hnew : t \ s ⊆ neighbors G e)
    (ht : ∀ f ∈ T, ¬ Bad G f t) : ∀ f ∈ T, ¬ Bad G f s := by
  intro f hf hb
  apply ht f hf
  apply bad_of_enlargement G hst ?_ hb
  intro hfn
  exact disjoint_left.mp hT hf (hnew hfn)

/-- The same nonneighbor avoidance is independent of the central generator's
own bit. -/
theorem no_bad_insert_center (G : ι → Finset α) (e : ι) (T s : Finset ι)
    (he : e ∉ T) (hT : Disjoint T (neighbors G e)) :
    (∀ f ∈ T, ¬ Bad G f (insert e s)) ↔ ∀ f ∈ T, ¬ Bad G f s := by
  have hfoutside (f : ι) (hf : f ∈ T) : e ∉ eventSupport G f := by
    intro hef
    rcases (mem_eventSupport G f e).mp hef with hef | hef
    · exact he (hef.symm ▸ hf)
    · exact disjoint_left.mp hT hf ((neighbors_symm G f e).mp hef)
  constructor
  · intro h f hf hb
    exact h f hf ((bad_insert_outside G f e s (hfoutside f hf)).mpr hb)
  · intro h f hf hb
    exact h f hf ((bad_insert_outside G f e s (hfoutside f hf)).mp hb)

end Frankl.Large
end

-- ===== from lean/Conjectures/FranklLargeNeighbors.lean =====
section
/-! The local covering selections for one generator. -/


namespace Frankl.Large

open Finset

variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

def localSelection (G : ι → Finset α) (e : ι)
    (n : Finset (↑(neighbors G e))) : Finset ι :=
  n.map (Function.Embedding.subtype _)

def coveringNeighbors (G : ι → Finset α) (e : ι) :
    Finset (Finset (↑(neighbors G e))) :=
  univ.filter fun n => G e ⊆ generated G (localSelection G e n)

end Frankl.Large
end

-- ===== from lean/Conjectures/FranklLargeCoverage.lean =====
section
/-! Exact enumeration of local covering selections. The disjoint two-element
incident pairs give three choices per point, hence `3^k` choices in total. -/


namespace Frankl.Large

open Finset

section FiberCounting

variable {A : Type*} [Fintype A] [DecidableEq A]
  {B : A → Type*} [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]

def HitsEveryFiber (s : Finset (Σ a, B a)) : Prop := ∀ a, ∃ b, Sigma.mk a b ∈ s

instance (s : Finset (Σ a, B a)) : Decidable (HitsEveryFiber s) :=
  inferInstanceAs (Decidable (∀ a, ∃ b, Sigma.mk a b ∈ s))

def fiberSelectionsEquiv : {s : Finset (Σ a, B a) // HitsEveryFiber s} ≃
    ((a : A) → {t : Finset (B a) // t.Nonempty}) where
  toFun s a := ⟨univ.filter (fun b => Sigma.mk a b ∈ s.1), by
    obtain ⟨b, hb⟩ := s.2 a
    exact ⟨b, mem_filter.mpr ⟨mem_univ _, hb⟩⟩⟩
  invFun f := ⟨univ.sigma (fun a => (f a).1), by
    intro a
    obtain ⟨b, hb⟩ := (f a).2
    exact ⟨b, mem_sigma.mpr ⟨mem_univ a, hb⟩⟩⟩
  left_inv s := by
    apply Subtype.ext
    ext x
    rcases x with ⟨a, b⟩
    simp
  right_inv f := by
    funext a
    apply Subtype.ext
    ext b
    simp

theorem card_nonempty_finsets_of_two (X : Type*) [Fintype X] [DecidableEq X]
    (hX : Fintype.card X = 2) : Fintype.card {s : Finset X // s.Nonempty} = 3 := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight
    (fun s : Finset X => nonempty_iff_ne_empty))]
  rw [Fintype.card_subtype_compl (fun s : Finset X => s = ∅),
    Fintype.card_subtype_eq (∅ : Finset X), Fintype.card_finset, hX]
  decide

theorem card_hitsEveryFiber (hB : ∀ a, Fintype.card (B a) = 2) :
    Fintype.card {s : Finset (Σ a, B a) // HitsEveryFiber s} = 3 ^ Fintype.card A := by
  classical
  rw [Fintype.card_congr fiberSelectionsEquiv, Fintype.card_pi]
  simp_rw [card_nonempty_finsets_of_two _ (hB _)]
  simp

end FiberCounting

variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

abbrev NeighborOccurrence (G : ι → Finset α) (e : ι) :=
  Σ a : ↑(G e), ↑(otherIncident G e a.1)

def occurrenceToNeighbor (G : ι → Finset α) (e : ι)
    (p : NeighborOccurrence G e) : ↑(neighbors G e) :=
  ⟨p.2.1, by
    obtain ⟨hfe, haf⟩ := (mem_otherIncident G e p.1.1 p.2.1).mp p.2.2
    exact (mem_neighbors G e p.2.1).mpr
      ⟨hfe, p.1.1, mem_inter.mpr ⟨p.1.2, haf⟩⟩⟩

theorem occurrenceToNeighbor_injective (G : ι → Finset α) (e : ι)
    (hlinear : ∀ e f, e ≠ f → (G e ∩ G f).card ≤ 1) :
    Function.Injective (occurrenceToNeighbor G e) := by
  rintro ⟨a, f⟩ ⟨b, g⟩ h
  have hfg : (f : ι) = g := congrArg Subtype.val h
  obtain ⟨hfe, haf⟩ := (mem_otherIncident G e a.1 f.1).mp f.2
  obtain ⟨_, hbg⟩ := (mem_otherIncident G e b.1 g.1).mp g.2
  have hbf : b.1 ∈ G f.1 := by rw [hfg]; exact hbg
  have hab : a = b := Subtype.ext
    (card_le_one.mp (hlinear e f.1 hfe.symm) a.1 (mem_inter.mpr ⟨a.2, haf⟩)
      b.1 (mem_inter.mpr ⟨b.2, hbf⟩))
  subst b
  have hfg' : f = g := Subtype.ext hfg
  subst g
  rfl

theorem occurrenceToNeighbor_surjective (G : ι → Finset α) (e : ι) :
    Function.Surjective (occurrenceToNeighbor G e) := by
  intro f
  obtain ⟨hfe, a, ha⟩ := (mem_neighbors G e f.1).mp f.2
  obtain ⟨hae, haf⟩ := mem_inter.mp ha
  refine ⟨⟨⟨a, hae⟩, ⟨f.1, (mem_otherIncident G e a f.1).mpr ⟨hfe, haf⟩⟩⟩, ?_⟩
  rfl

noncomputable def occurrenceEquiv (G : ι → Finset α) (e : ι)
    (hlinear : ∀ e f, e ≠ f → (G e ∩ G f).card ≤ 1) :
    NeighborOccurrence G e ≃ ↑(neighbors G e) :=
  Equiv.ofBijective (occurrenceToNeighbor G e)
    ⟨occurrenceToNeighbor_injective G e hlinear, occurrenceToNeighbor_surjective G e⟩

theorem occurrence_generator_iff (G : ι → Finset α) (e : ι)
    (hlinear : ∀ e f, e ≠ f → (G e ∩ G f).card ≤ 1)
    (p : NeighborOccurrence G e) (a : ↑(G e)) :
    a.1 ∈ G (occurrenceToNeighbor G e p).1 ↔ p.1 = a := by
  obtain ⟨hfe, hpf⟩ := (mem_otherIncident G e p.1.1 p.2.1).mp p.2.2
  constructor
  · intro haf
    exact Subtype.ext
      (card_le_one.mp (hlinear e p.2.1 hfe.symm) p.1.1 (mem_inter.mpr ⟨p.1.2, hpf⟩)
        a.1 (mem_inter.mpr ⟨a.2, haf⟩))
  · intro ha
    subst a
    exact hpf

theorem coveringNeighbors_iff_hits (G : ι → Finset α) (e : ι)
    (hlinear : ∀ e f, e ≠ f → (G e ∩ G f).card ≤ 1)
    (n : Finset ↑(neighbors G e)) :
    n ∈ coveringNeighbors G e ↔
      HitsEveryFiber (n.map (occurrenceEquiv G e hlinear).symm.toEmbedding) := by
  let E := occurrenceEquiv G e hlinear
  simp only [coveringNeighbors, mem_filter, mem_univ, true_and]
  constructor
  · intro hcov a
    obtain ⟨f, hf, haf⟩ := (mem_generated G (localSelection G e n) a.1).mp (hcov a.2)
    obtain ⟨f', hf', hval⟩ := mem_map.mp hf
    change f'.1 = f at hval
    subst f
    let p := E.symm f'
    have hpin : a.1 ∈ G (occurrenceToNeighbor G e p).1 := by
      change a.1 ∈ G (E p).1
      simpa only [p, Equiv.apply_symm_apply] using haf
    have hpa := (occurrence_generator_iff G e hlinear p a).mp hpin
    have hps : p ∈ n.map E.symm.toEmbedding := mem_map_of_mem E.symm.toEmbedding hf'
    rcases p with ⟨a', b⟩
    change a' = a at hpa
    subst a
    exact ⟨b, hps⟩
  · intro hhit a ha
    obtain ⟨b, hb⟩ := hhit ⟨a, ha⟩
    let p : NeighborOccurrence G e := ⟨⟨a, ha⟩, b⟩
    have hp : E p ∈ n := by
      rw [mem_map_equiv] at hb
      exact hb
    have hloc : (E p).1 ∈ localSelection G e n :=
      mem_map_of_mem (Function.Embedding.subtype _) hp
    have hgen : a ∈ G (E p).1 :=
      (occurrence_generator_iff G e hlinear p ⟨a, ha⟩).mpr rfl
    exact (mem_generated G (localSelection G e n) a).mpr ⟨(E p).1, hloc, hgen⟩

/-- There are exactly three local choices at each point of a generator. -/
theorem card_coveringNeighbors (G : ι → Finset α) (k : ℕ)
    (hsize : ∀ e, (G e).card = k)
    (hregular : ∀ a, (incident G a).card = 3)
    (hlinear : ∀ e f, e ≠ f → (G e ∩ G f).card ≤ 1) (e : ι) :
    (coveringNeighbors G e).card = 3 ^ k := by
  classical
  let E := occurrenceEquiv G e hlinear
  let F : {n : Finset ↑(neighbors G e) // n ∈ coveringNeighbors G e} ≃
      {s : Finset (NeighborOccurrence G e) // HitsEveryFiber s} :=
    (Equiv.finsetCongr E.symm).subtypeEquiv (coveringNeighbors_iff_hits G e hlinear)
  calc
    (coveringNeighbors G e).card =
        Fintype.card {n : Finset ↑(neighbors G e) // n ∈ coveringNeighbors G e} :=
      (Fintype.card_coe _).symm
    _ = Fintype.card {s : Finset (NeighborOccurrence G e) // HitsEveryFiber s} :=
      Fintype.card_congr F
    _ = 3 ^ Fintype.card ↑(G e) := card_hitsEveryFiber
      (A := ↑(G e)) (B := fun a : ↑(G e) => ↑(otherIncident G e a.1)) (fun a => by
      rw [Fintype.card_coe, card_otherIncident G hregular a.2])
    _ = 3 ^ k := by rw [Fintype.card_coe, hsize e]

end Frankl.Large
end

-- ===== from lean/Conjectures/FranklLopsidedHarris.lean =====
section
/-! Opposite-monotonicity on finite coordinate slices. The first coordinate
records arbitrary fixed exterior bits, the Boolean coordinate is the omitted
generator, and the finset coordinate records its neighboring generators. -/


namespace Frankl.Lopsided

open Finset

private theorem nat_mul_sum {τ : Type*} (c : ℕ) (s : Finset τ) (f : τ → ℕ) :
    c * ∑ i ∈ s, f i = ∑ i ∈ s, c * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, Nat.mul_add, ih]

private theorem nat_sum_le_sum {τ : Type*} (s : Finset τ) (f g : τ → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro h
    simp only [sum_insert hi]
    exact Nat.add_le_add (h i (mem_insert_self i s))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

variable {α β : Type*} [Fintype β]

abbrev SlicedConfiguration (α β : Type*) := Σ _ : β, Bool × Finset α

/-- A family independent of the distinguished Boolean bit. -/
def sliceAvoid (lower : β → Finset (Finset α)) : Finset (SlicedConfiguration α β) :=
  univ.sigma fun b => univ.product (lower b)

/-- The distinguished generator is omitted, while the neighboring bits
satisfy the upward-closed covering event. -/
def sliceBad (upper : Finset (Finset α)) : Finset (SlicedConfiguration α β) :=
  univ.sigma fun _ => ({false} : Finset Bool).product upper

theorem card_sliceAvoid (lower : β → Finset (Finset α)) :
    (sliceAvoid lower).card = 2 * ∑ b, (lower b).card := by
  simp [sliceAvoid, card_sigma, card_product, ← nat_mul_sum]

theorem card_sliceBad (upper : Finset (Finset α)) :
    (sliceBad (β := β) upper).card = Fintype.card β * upper.card := by
  simp [sliceBad, card_sigma]

variable [DecidableEq α] [DecidableEq β]

theorem sliceBad_inter_sliceAvoid (upper : Finset (Finset α))
    (lower : β → Finset (Finset α)) :
    sliceBad upper ∩ sliceAvoid lower =
      univ.sigma (fun b => ({false} : Finset Bool).product (upper ∩ lower b)) := by
  ext z
  rcases z with ⟨b, c, u⟩
  simp [sliceBad, sliceAvoid, and_assoc, and_comm]

theorem card_sliceBad_inter (upper : Finset (Finset α))
    (lower : β → Finset (Finset α)) :
    (sliceBad upper ∩ sliceAvoid lower).card = ∑ b, (upper ∩ lower b).card := by
  rw [sliceBad_inter_sliceAvoid, card_sigma]
  simp

variable [Fintype α]

/-- Harris-Kleitman, after arbitrary exterior conditioning and with one
independent omitted-generator bit. This is precisely the local lopsided
estimate needed by canonical generator selections. -/
theorem sliced_harris_lopsided (upper : Finset (Finset α))
    (lower : β → Finset (Finset α))
    (hupper : IsUpperSet (upper : Set (Finset α)))
    (hlower : ∀ b, IsLowerSet (lower b : Set (Finset α))) :
    (2 * 2 ^ Fintype.card α) * (sliceBad upper ∩ sliceAvoid lower).card ≤
      upper.card * (sliceAvoid lower).card := by
  rw [card_sliceBad_inter, card_sliceAvoid]
  have h : ∑ b, 2 ^ Fintype.card α * (upper ∩ lower b).card ≤
      ∑ b, upper.card * (lower b).card :=
    nat_sum_le_sum _ _ _ (fun b _ => hupper.card_inter_le_finset (hlower b))
  rw [← nat_mul_sum, ← nat_mul_sum] at h
  have h2 := Nat.mul_le_mul_left 2 h
  simpa only [← mul_assoc, mul_comm 2 upper.card] using h2

end Frankl.Lopsided
end

-- ===== from lean/Conjectures/FranklLopsidedCoordinates.lean =====
section
/-! An exact coordinate decomposition of a uniformly chosen finite selection:
one distinguished bit, its local bits, and the exterior bits. -/


namespace Frankl.Lopsided.Coordinates

open Finset

variable {ι : Type*} [DecidableEq ι]

abbrev Local (N : Finset ι) := {f : ι // f ∈ N}
abbrev Exterior (e : ι) (N : Finset ι) := {f : ι // f ∉ insert e N}
abbrev Slice (e : ι) (N : Finset ι) :=
  SlicedConfiguration (Local N) (Finset (Exterior e N))

def join (e : ι) (N : Finset ι) (z : Slice e N) : Finset ι :=
  let base := z.1.map (Function.Embedding.subtype _) ∪
    z.2.2.map (Function.Embedding.subtype _)
  if z.2.1 then insert e base else base

def split (e : ι) (N : Finset ι) (s : Finset ι) : Slice e N :=
  ⟨s.subtype (fun f => f ∉ insert e N), decide (e ∈ s), s.subtype (fun f => f ∈ N)⟩

theorem exterior_mem_join (e : ι) (N : Finset ι) (z : Slice e N)
    (f : Exterior e N) : (f : ι) ∈ join e N z ↔ f ∈ z.1 := by
  have hfe : (f : ι) ≠ e := fun h => f.2 (mem_insert.mpr (Or.inl h))
  have hfN : (f : ι) ∉ N := fun h => f.2 (mem_insert_of_mem h)
  have hn : (f : ι) ∉ z.2.2.map (Function.Embedding.subtype _) :=
    notMem_map_subtype_of_not_property _ hfN
  cases hbit : z.2.1 <;> simp [join, hbit, hfe, hn, hfN]

theorem local_mem_join (e : ι) (N : Finset ι) (he : e ∉ N) (z : Slice e N)
    (f : Local N) : (f : ι) ∈ join e N z ↔ f ∈ z.2.2 := by
  have hfe : (f : ι) ≠ e := fun h => he (h ▸ f.2)
  have hno : (f : ι) ∉ z.1.map (Function.Embedding.subtype _) := by
    intro hf
    exact property_of_mem_map_subtype z.1 hf (mem_insert_of_mem f.2)
  cases hbit : z.2.1 <;> simp [join, hbit, hfe, hno]

theorem center_mem_join (e : ι) (N : Finset ι) (he : e ∉ N) (z : Slice e N) :
    e ∈ join e N z ↔ z.2.1 = true := by
  have hn : e ∉ z.2.2.map (Function.Embedding.subtype _) :=
    notMem_map_subtype_of_not_property _ he
  have hno : e ∉ z.1.map (Function.Embedding.subtype _) := by
    intro hf
    exact property_of_mem_map_subtype z.1 hf (mem_insert_self e N)
  cases hbit : z.2.1 <;> simp [join, hbit, hn, hno]

theorem join_split (e : ι) (N : Finset ι) (he : e ∉ N) (s : Finset ι) :
    join e N (split e N s) = s := by
  ext f
  by_cases hfe : f = e
  · subst f
    simp only [center_mem_join e N he, split, decide_eq_true_eq]
  · by_cases hfN : f ∈ N
    · simpa only [split, mem_subtype] using
        local_mem_join e N he (split e N s) ⟨f, hfN⟩
    · have hfo : f ∉ insert e N := by simp [hfe, hfN]
      simpa only [split, mem_subtype] using
        exterior_mem_join e N (split e N s) ⟨f, hfo⟩

theorem split_join (e : ι) (N : Finset ι) (he : e ∉ N) (z : Slice e N) :
    split e N (join e N z) = z := by
  have ho : (join e N z).subtype (fun f => f ∉ insert e N) = z.1 := by
    ext f
    simpa only [mem_subtype] using exterior_mem_join e N z f
  have hn : (join e N z).subtype (fun f => f ∈ N) = z.2.2 := by
    ext f
    simpa only [mem_subtype] using local_mem_join e N he z f
  have hb : decide (e ∈ join e N z) = z.2.1 := by
    cases hbit : z.2.1 <;> simp [center_mem_join e N he, hbit]
  cases z with
  | mk o bn =>
    rcases bn with ⟨b, n⟩
    simp only [split, ho, hn, hb]

/-- The decomposition is a bijection of the literal finite configuration
spaces; no assumption of independence is added. -/
def equiv (e : ι) (N : Finset ι) (he : e ∉ N) : Finset ι ≃ Slice e N where
  toFun := split e N
  invFun := join e N
  left_inv := join_split e N he
  right_inv := split_join e N he

end Frankl.Lopsided.Coordinates
end

-- ===== from lean/Conjectures/FranklLargeLopsided.lean =====
section
/-! The lopsided dependency property for the actual omitted but covered
generator events, derived from Harris-Kleitman and an explicit coordinate
bijection. -/


namespace Frankl.Large

open Finset

variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

def avoidingNeighbors (G : ι → Finset α) (e : ι) (T : Finset ι)
    (o : Finset (Lopsided.Coordinates.Exterior e (neighbors G e))) :
    Finset (Finset (Lopsided.Coordinates.Local (neighbors G e))) :=
  univ.filter fun n => ∀ f ∈ T,
    ¬ Bad G f (Lopsided.Coordinates.join e (neighbors G e) ⟨o, false, n⟩)

theorem coveringNeighbors_isUpper (G : ι → Finset α) (e : ι) :
    IsUpperSet (coveringNeighbors G e : Set (Finset ↑(neighbors G e))) := by
  intro n m hnm hn
  simp only [coveringNeighbors, mem_coe, mem_filter, mem_univ, true_and] at hn ⊢
  exact hn.trans (generated_mono G (map_subset_map.mpr hnm))

theorem avoidingNeighbors_isLower (G : ι → Finset α) (e : ι) (T : Finset ι)
    (hT : Disjoint T (neighbors G e))
    (o : Finset (Lopsided.Coordinates.Exterior e (neighbors G e))) :
    IsLowerSet (avoidingNeighbors G e T o : Set (Finset ↑(neighbors G e))) := by
  intro m n hnm hm
  simp only [avoidingNeighbors, mem_coe, mem_filter, mem_univ, true_and] at hm ⊢
  apply no_bad_antitone_on_neighbors G e T hT ?_ ?_ hm
  · change
      (o.map (Function.Embedding.subtype _) ∪ n.map (Function.Embedding.subtype _) : Finset ι) ⊆
        o.map (Function.Embedding.subtype _) ∪ m.map (Function.Embedding.subtype _)
    exact union_subset_union Subset.rfl (map_subset_map.mpr hnm)
  · intro f hf
    obtain ⟨hft, hfs⟩ := mem_sdiff.mp hf
    change f ∈ o.map (Function.Embedding.subtype _) ∪
      m.map (Function.Embedding.subtype _) at hft
    rcases mem_union.mp hft with hfo | hfm
    · exact False.elim (hfs (mem_union_left _ hfo))
    · exact property_of_mem_map_subtype m hfm

theorem bad_join_iff (G : ι → Finset α) (e : ι)
    (z : Lopsided.Coordinates.Slice e (neighbors G e)) :
    Bad G e (Lopsided.Coordinates.join e (neighbors G e) z) ↔
      z.2.1 = false ∧ z.2.2 ∈ coveringNeighbors G e := by
  rcases z with ⟨o, b, n⟩
  cases b with
  | false =>
    have hen : e ∉ localSelection G e n :=
      notMem_map_subtype_of_not_property _ (self_not_mem_neighbors G e)
    have hagree : ∀ f ∈ eventSupport G e,
        f ∈ Lopsided.Coordinates.join e (neighbors G e) ⟨o, false, n⟩ ↔
          f ∈ localSelection G e n := by
      intro f hf
      have hfo : f ∉ o.map (Function.Embedding.subtype _) := by
        intro h
        exact property_of_mem_map_subtype o h hf
      simp only [Lopsided.Coordinates.join, Bool.false_eq_true, ite_false,
        mem_union, hfo, false_or, localSelection]
    have h := bad_iff_of_agree_on_support G e hagree
    simpa only [Bad, hen, not_false_eq_true, true_and, coveringNeighbors,
      mem_filter, mem_univ] using h
  | true =>
    have hei := (Lopsided.Coordinates.center_mem_join e (neighbors G e)
      (self_not_mem_neighbors G e) ⟨o, true, n⟩).mpr rfl
    simp [Bad, hei]

theorem avoids_join_iff (G : ι → Finset α) (e : ι) (T : Finset ι)
    (he : e ∉ T) (hT : Disjoint T (neighbors G e))
    (z : Lopsided.Coordinates.Slice e (neighbors G e)) :
    (∀ f ∈ T, ¬ Bad G f (Lopsided.Coordinates.join e (neighbors G e) z)) ↔
      z.2.2 ∈ avoidingNeighbors G e T z.1 := by
  rcases z with ⟨o, b, n⟩
  cases b with
  | false => simp [avoidingNeighbors]
  | true =>
    simpa [Lopsided.Coordinates.join, avoidingNeighbors] using
      no_bad_insert_center G e T
        (o.map (Function.Embedding.subtype _) ∪ n.map (Function.Embedding.subtype _)) he hT

theorem map_badEvent (G : ι → Finset α) (e : ι) :
    (badEvent G e).map
        (Lopsided.Coordinates.equiv e (neighbors G e) (self_not_mem_neighbors G e)).toEmbedding =
      Lopsided.sliceBad (β := Finset (Lopsided.Coordinates.Exterior e (neighbors G e)))
        (coveringNeighbors G e) := by
  ext z
  rw [mem_map_equiv, mem_badEvent]
  change Bad G e (Lopsided.Coordinates.join e (neighbors G e) z) ↔ _
  rw [bad_join_iff]
  rcases z with ⟨o, b, n⟩
  simp [Lopsided.sliceBad, and_comm]

theorem map_nonneighbor_avoid (G : ι → Finset α) (e : ι) (T : Finset ι)
    (he : e ∉ T) (hT : Disjoint T (neighbors G e)) :
    (Lopsided.avoid (badEvent G) T).map
        (Lopsided.Coordinates.equiv e (neighbors G e) (self_not_mem_neighbors G e)).toEmbedding =
      Lopsided.sliceAvoid (avoidingNeighbors G e T) := by
  ext z
  simp only [mem_map_equiv, Lopsided.mem_avoid, mem_badEvent]
  change (∀ f ∈ T, ¬ Bad G f (Lopsided.Coordinates.join e (neighbors G e) z)) ↔ _
  rw [avoids_join_iff G e T he hT]
  rcases z with ⟨o, b, n⟩
  simp [Lopsided.sliceAvoid]

/-- The full nonneighbor-conditioning inequality, with a literal count of
local covering selections in its coefficient. -/
theorem nonneighbor_harris_card (G : ι → Finset α) (e : ι) (T : Finset ι)
    (he : e ∉ T) (hT : Disjoint T (neighbors G e)) :
    (2 * 2 ^ (neighbors G e).card) *
        (badEvent G e ∩ Lopsided.avoid (badEvent G) T).card ≤
      (coveringNeighbors G e).card * (Lopsided.avoid (badEvent G) T).card := by
  have h := Lopsided.sliced_harris_lopsided (coveringNeighbors G e)
    (avoidingNeighbors G e T) (coveringNeighbors_isUpper G e)
    (avoidingNeighbors_isLower G e T hT)
  have hbad := map_badEvent G e
  have hav := map_nonneighbor_avoid G e T he hT
  have hi : (badEvent G e ∩ Lopsided.avoid (badEvent G) T).card =
      (Lopsided.sliceBad (coveringNeighbors G e) ∩
        Lopsided.sliceAvoid (avoidingNeighbors G e T)).card := by
    rw [← hbad, ← hav, ← map_inter, card_map]
  have ha : (Lopsided.avoid (badEvent G) T).card =
      (Lopsided.sliceAvoid (avoidingNeighbors G e T)).card := by
    rw [← hav, card_map]
  simpa only [Lopsided.Coordinates.Local, Fintype.card_coe, ← hi, ← ha] using h

end Frankl.Large
end

-- ===== from lean/Conjectures/FranklLargeProbability.lean =====
section
/-! The exact lopsided probability coefficient for the actual generating
family. Its value is derived from the independent two-generator pairs. -/


namespace Frankl.Large

open Finset

variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem nonneighbor_event_bound (G : ι → Finset α) (k : ℕ)
    (hsize : ∀ e, (G e).card = k)
    (hregular : ∀ a, (incident G a).card = 3)
    (hlinear : ∀ e f, e ≠ f → (G e ∩ G f).card ≤ 1)
    (e : ι) (T : Finset ι) (he : e ∉ T) (hT : Disjoint T (neighbors G e)) :
    ((badEvent G e ∩ Lopsided.avoid (badEvent G) T).card : ℝ) ≤
      ((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) *
        ((Lopsided.avoid (badEvent G) T).card : ℝ) := by
  have h := nonneighbor_harris_card G e T he hT
  rw [card_neighbors G k hsize hregular hlinear e,
    card_coveringNeighbors G k hsize hregular hlinear e] at h
  have hcast : (2 * 2 ^ (2 * k) : ℝ) *
      ((badEvent G e ∩ Lopsided.avoid (badEvent G) T).card : ℝ) ≤
      (3 : ℝ) ^ k * ((Lopsided.avoid (badEvent G) T).card : ℝ) := by
    exact_mod_cast h
  have hcoefficient : (3 : ℝ) ^ k =
      ((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) * (2 * 2 ^ (2 * k)) := by
    rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, div_pow]
    have hfour : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * 2 ^ (2 * k))).mp
  calc
    (2 * 2 ^ (2 * k) : ℝ) *
        ((badEvent G e ∩ Lopsided.avoid (badEvent G) T).card : ℝ)
        ≤ (3 : ℝ) ^ k * ((Lopsided.avoid (badEvent G) T).card : ℝ) := hcast
    _ = (2 * 2 ^ (2 * k) : ℝ) *
        (((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) *
          ((Lopsided.avoid (badEvent G) T).card : ℝ)) := by
      rw [hcoefficient]
      ring

end Frankl.Large
end

-- ===== from lean/Conjectures/FranklFamily.lean =====
section
/-! Distinct unions of a finite generating family. The image construction
counts each resulting set once, independently of its representations. -/

namespace FranklLocal

variable {α : Type*} [DecidableEq α]

def unionOf (H : Finset (Finset α)) : Finset α := H.biUnion id

@[simp] theorem mem_unionOf {H : Finset (Finset α)} {x : α} :
    x ∈ unionOf H ↔ ∃ g ∈ H, x ∈ g := by
  simp [unionOf]

def family (G : Finset (Finset α)) : Finset (Finset α) := G.powerset.image unionOf

theorem mem_family {G : Finset (Finset α)} {U : Finset α} :
    U ∈ family G ↔ ∃ H ⊆ G, unionOf H = U := by
  simp [family, Finset.mem_powerset]

theorem unionOf_mem_family {G H : Finset (Finset α)} (h : H ⊆ G) :
    unionOf H ∈ family G := mem_family.mpr ⟨H,h,rfl⟩

theorem mem_family_iff_covered {G : Finset (Finset α)} {U : Finset α} :
    U ∈ family G ↔ ∀ x ∈ U, ∃ g ∈ G, g ⊆ U ∧ x ∈ g := by
  constructor
  · rintro h x hx
    obtain ⟨H,hHG,rfl⟩ := mem_family.mp h
    obtain ⟨g,hg,hxg⟩ := mem_unionOf.mp hx
    exact ⟨g,hHG hg,fun y hy => mem_unionOf.mpr ⟨g,hg,hy⟩,hxg⟩
  · intro h
    refine mem_family.mpr ⟨G.filter (fun g => g ⊆ U),Finset.filter_subset _ _,?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨g,hg,hxg⟩ := mem_unionOf.mp hx
      exact (Finset.mem_filter.mp hg).2 hxg
    · intro hx
      obtain ⟨g,hg,hgU,hxg⟩ := h x hx
      exact mem_unionOf.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,hgU⟩,hxg⟩

@[simp] theorem empty_mem_family (G : Finset (Finset α)) : ∅ ∈ family G := by
  apply mem_family_iff_covered.mpr
  simp

theorem generator_mem_family {G : Finset (Finset α)} {g : Finset α}
    (hg : g ∈ G) : g ∈ family G := by
  exact mem_family_iff_covered.mpr (fun x hx => ⟨g,hg,Finset.Subset.refl _,hx⟩)

theorem union_mem_family {G : Finset (Finset α)} {U V : Finset α}
    (hU : U ∈ family G) (hV : V ∈ family G) : U ∪ V ∈ family G := by
  apply mem_family_iff_covered.mpr
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨g,hg,hgU,hxg⟩ := mem_family_iff_covered.mp hU x hx
    exact ⟨g,hg,fun y hy => Finset.mem_union_left _ (hgU hy),hxg⟩
  · obtain ⟨g,hg,hgV,hxg⟩ := mem_family_iff_covered.mp hV x hx
    exact ⟨g,hg,fun y hy => Finset.mem_union_right _ (hgV hy),hxg⟩

theorem family_mono {G H : Finset (Finset α)} (h : G ⊆ H) :
    family G ⊆ family H := by
  intro U hU
  obtain ⟨K,hKG,hKU⟩ := mem_family.mp hU
  exact mem_family.mpr ⟨K,Finset.Subset.trans hKG h,hKU⟩

def interior (W U : Finset α) : Finset α := U ∩ W

def exterior (W U : Finset α) : Finset α := U \ W

theorem interior_union_exterior (W U : Finset α) :
    interior W U ∪ exterior W U = U := by
  ext x
  simp only [interior,exterior,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
  tauto

theorem eq_of_traces_eq {W U V : Finset α}
    (hi : interior W U=interior W V) (he : exterior W U=exterior W V) : U=V := by
  rw [← interior_union_exterior W U,hi,he,interior_union_exterior]

end FranklLocal
end

-- ===== from lean/Conjectures/FranklFamilyIndependent.lean =====
section
/-! Exact independence by a bijection of finite selections: freely varying
the coordinates in I contributes a factor 2^|I|. -/

namespace FranklLocal

variable {ι : Type*} [DecidableEq ι]

theorem separated_union_outside {s t I : Finset ι}
    (hs : Disjoint s I) (ht : t ⊆ I) : (s ∪ t) \ I=s := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxst,hxI⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp hxst with hxs | hxt
    · exact hxs
    · exact False.elim (hxI (ht hxt))
  · intro hxs
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_left _ hxs,fun hxI => Finset.disjoint_left.mp hs hxs hxI⟩

theorem separated_union_inside {s t I : Finset ι}
    (hs : Disjoint s I) (ht : t ⊆ I) : (s ∪ t) ∩ I=t := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxst,hxI⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_union.mp hxst with hxs | hxt
    · exact False.elim (Finset.disjoint_left.mp hs hxs hxI)
    · exact hxt
  · intro hxt
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hxt,ht hxt⟩

/-- If membership in F depends only on the selected indices outside I,
the empty I-slice has exactly a 2^|I| fraction of all members of F. -/
theorem independent_empty_slice_card (F : Finset (Finset ι)) (I : Finset ι)
    (hind : ∀ s t : Finset ι, s \ I=t \ I → (s ∈ F ↔ t ∈ F)) :
    2^I.card*(F.filter (fun s => Disjoint s I)).card=F.card := by
  let C := F.filter (fun s => Disjoint s I)
  let pairs := C.product I.powerset
  let join : Finset ι × Finset ι → Finset ι := fun p => p.1 ∪ p.2
  have himage : pairs.image join=F := by
    ext U
    constructor
    · intro hU
      obtain ⟨⟨s,t⟩,hst,rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨hsC,htI⟩ := Finset.mem_product.mp hst
      obtain ⟨hsF,hsD⟩ := Finset.mem_filter.mp hsC
      have ht := Finset.mem_powerset.mp htI
      exact (hind (s ∪ t) s
        ((separated_union_outside hsD ht).trans
          (Finset.sdiff_eq_self_of_disjoint hsD).symm)).mpr hsF
    · intro hUF
      have hdiff : (U \ I) \ I=U \ I := by
        ext x
        simp only [Finset.mem_sdiff]
        tauto
      have hsF := (hind (U \ I) U hdiff).mpr hUF
      refine Finset.mem_image.mpr ⟨(U \ I,U ∩ I),?_,?_⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hsF,Finset.sdiff_disjoint⟩,
            Finset.mem_powerset.mpr Finset.inter_subset_right⟩
      · exact Finset.sdiff_union_inter U I
  have hinj : Set.InjOn join (pairs:Set (Finset ι × Finset ι)) := by
    intro p hp q hq hpq
    obtain ⟨hpC,hpI⟩ := Finset.mem_product.mp hp
    obtain ⟨hqC,hqI⟩ := Finset.mem_product.mp hq
    have hpD := (Finset.mem_filter.mp hpC).2
    have hqD := (Finset.mem_filter.mp hqC).2
    have hpS := Finset.mem_powerset.mp hpI
    have hqS := Finset.mem_powerset.mp hqI
    change p.1 ∪ p.2=q.1 ∪ q.2 at hpq
    have hfirst := congrArg (fun U : Finset ι => U \ I) hpq
    have hsecond := congrArg (fun U : Finset ι => U ∩ I) hpq
    rw [separated_union_outside hpD hpS,separated_union_outside hqD hqS] at hfirst
    rw [separated_union_inside hpD hpS,separated_union_inside hqD hqS] at hsecond
    exact Prod.ext hfirst hsecond
  calc
    2^I.card*(F.filter (fun s => Disjoint s I)).card=C.card*I.powerset.card := by
      rw [Finset.card_powerset,Nat.mul_comm]
    _=pairs.card := (Finset.card_product C I.powerset).symm
    _=(pairs.image join).card := (Finset.card_image_of_injOn hinj).symm
    _=F.card := congrArg Finset.card himage

end FranklLocal
end

-- ===== from lean/Conjectures/FranklLargeQuery.lean =====
section
/-! Avoiding events which do not read a point's incident bits leaves its
absence probability exactly 1/8 in the three-regular case. -/

namespace Frankl.Large

open Finset

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

def pointAbsent (G : ι → Finset α) (a : α) : Finset (Finset ι) :=
  univ.filter (fun s => a ∉ generated G s)

@[simp] theorem mem_pointAbsent (G : ι → Finset α) (a : α) (s : Finset ι) :
    s ∈ pointAbsent G a ↔ a ∉ generated G s := by simp [pointAbsent]

variable [DecidableEq ι]

theorem no_bad_nonreaders_of_same_outside (G : ι → Finset α) (a : α) (T : Finset ι)
    (hT : Disjoint T (pointReaders G a)) {s t : Finset ι}
    (hst : s \ incident G a=t \ incident G a) :
    s ∈ Lopsided.avoid (badEvent G) T ↔ t ∈ Lopsided.avoid (badEvent G) T := by
  have hagree (f : ι) (hf : f ∈ T) : Bad G f s ↔ Bad G f t := by
    apply bad_iff_of_agree_on_support
    intro j hj
    have hjI : j ∉ incident G a := by
      intro hja
      have hreader := (mem_pointReaders G a f).mpr
        ⟨j,mem_inter.mpr ⟨hj,hja⟩⟩
      exact disjoint_left.mp hT hf hreader
    have hmem := Finset.ext_iff.mp hst j
    simpa only [mem_sdiff,hjI,not_false_eq_true,and_true] using hmem
  simp only [Lopsided.mem_avoid,mem_badEvent]
  constructor
  · intro hs f hf
    exact (not_congr (hagree f hf)).mp (hs f hf)
  · intro ht f hf
    exact (not_congr (hagree f hf)).mpr (ht f hf)

theorem pointAbsent_inter_avoid (G : ι → Finset α) (a : α) (T : Finset ι) :
    pointAbsent G a ∩ Lopsided.avoid (badEvent G) T=
      (Lopsided.avoid (badEvent G) T).filter (fun s => Disjoint s (incident G a)) := by
  ext s
  simp only [mem_inter,mem_pointAbsent,mem_filter,point_absent_iff,and_comm]

/-- The exact finite counting identity for any collection of nonreader
events, including conditioning sets whose avoidance family is empty. -/
theorem point_absence_independent_nonreaders (G : ι → Finset α) (a : α) (T : Finset ι)
    (hT : Disjoint T (pointReaders G a)) :
    2^(incident G a).card*(pointAbsent G a ∩ Lopsided.avoid (badEvent G) T).card=
      (Lopsided.avoid (badEvent G) T).card := by
  rw [pointAbsent_inter_avoid]
  exact FranklLocal.independent_empty_slice_card
    (Lopsided.avoid (badEvent G) T) (incident G a)
    (fun s t hst => no_bad_nonreaders_of_same_outside G a T hT hst)

theorem three_regular_point_absence_independent_nonreaders
    (G : ι → Finset α) (a : α) (T : Finset ι)
    (hthree : (incident G a).card=3) (hT : Disjoint T (pointReaders G a)) :
    8*(pointAbsent G a ∩ Lopsided.avoid (badEvent G) T).card=
      (Lopsided.avoid (badEvent G) T).card := by
  have h := point_absence_independent_nonreaders G a T hT
  rw [hthree] at h
  exact h

end Frankl.Large
end

-- ===== from lean/Conjectures/FranklFamilyCanonical.lean =====
section
/-! Canonical index selections are in bijection with the actual distinct
unions. Repeated and empty generators are allowed. -/

namespace Frankl.Large

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

def canonicalFor (G : ι → Finset α) (U : Finset α) : Finset ι :=
  Finset.univ.filter (fun e => G e ⊆ U)

@[simp] theorem mem_canonicalFor (G : ι → Finset α) (U : Finset α) (e : ι) :
    e ∈ canonicalFor G U ↔ G e ⊆ U := by simp [canonicalFor]

variable [DecidableEq ι]

def canonicalSelections (G : ι → Finset α) : Finset (Finset ι) :=
  Finset.univ.filter (fun s => ∀ e, e ∈ s ↔ G e ⊆ generated G s)

@[simp] theorem mem_canonicalSelections (G : ι → Finset α) (s : Finset ι) :
    s ∈ canonicalSelections G ↔ canonical G s := by
  simp [canonicalSelections,canonical]

omit [Fintype ι] [DecidableEq ι] in
theorem unionOf_image (G : ι → Finset α) (s : Finset ι) :
    FranklLocal.unionOf (s.image G)=generated G s := by
  ext a
  simp [FranklLocal.unionOf,generated]

omit [DecidableEq ι] in
theorem generated_mem_family (G : ι → Finset α) (s : Finset ι) :
    generated G s ∈ FranklLocal.family (Finset.univ.image G) := by
  apply FranklLocal.mem_family.mpr
  refine ⟨s.image G,?_,unionOf_image G s⟩
  intro g hg
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hg
  exact Finset.mem_image_of_mem G (Finset.mem_univ e)

omit [DecidableEq ι] in
theorem generated_canonicalFor {G : ι → Finset α} {U : Finset α}
    (hU : U ∈ FranklLocal.family (Finset.univ.image G)) :
    generated G (canonicalFor G U)=U := by
  ext a
  constructor
  · intro ha
    obtain ⟨e,he,hae⟩ := (mem_generated G (canonicalFor G U) a).mp ha
    exact (mem_canonicalFor G U e).mp he hae
  · intro ha
    obtain ⟨g,hg,hgU,hag⟩ := FranklLocal.mem_family_iff_covered.mp hU a ha
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hg
    exact (mem_generated G (canonicalFor G U) a).mpr
      ⟨e,(mem_canonicalFor G U e).mpr hgU,hag⟩

omit [DecidableEq ι] in
theorem canonical_canonicalFor {G : ι → Finset α} {U : Finset α}
    (hU : U ∈ FranklLocal.family (Finset.univ.image G)) :
    canonical G (canonicalFor G U) := by
  intro e
  rw [generated_canonicalFor hU]
  exact mem_canonicalFor G U e

omit [DecidableEq ι] in
theorem canonicalFor_generated {G : ι → Finset α} {s : Finset ι}
    (hs : canonical G s) : canonicalFor G (generated G s)=s := by
  ext e
  exact (mem_canonicalFor G (generated G s) e).trans (hs e).symm

omit [Fintype ι] [DecidableEq ι] in
theorem generated_injective_on_canonical {G : ι → Finset α} {s t : Finset ι}
    (hs : canonical G s) (ht : canonical G t)
    (h : generated G s=generated G t) : s=t := by
  ext e
  exact (hs e).trans (by rw [h]; exact (ht e).symm)

omit [DecidableEq ι] in
theorem indexed_family (G : ι → Finset α) :
    FranklLocal.family (Finset.univ.image G)=
      (Finset.univ:Finset (Finset ι)).image (generated G) := by
  ext U
  constructor
  · intro hU
    exact Finset.mem_image.mpr
      ⟨canonicalFor G U,Finset.mem_univ _,generated_canonicalFor hU⟩
  · intro hU
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hU
    exact generated_mem_family G s

theorem canonical_image_family (G : ι → Finset α) :
    (canonicalSelections G).image (generated G)=
      FranklLocal.family (Finset.univ.image G) := by
  ext U
  constructor
  · intro hU
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hU
    exact generated_mem_family G s
  · intro hU
    exact Finset.mem_image.mpr ⟨canonicalFor G U,
      (mem_canonicalSelections G _).mpr (canonical_canonicalFor hU),
      generated_canonicalFor hU⟩

theorem canonicalSelections_nonempty (G : ι → Finset α) :
    (canonicalSelections G).Nonempty :=
  ⟨canonicalFor G ∅,(mem_canonicalSelections G _).mpr
    (canonical_canonicalFor (FranklLocal.empty_mem_family _))⟩

theorem canonical_card_eq_distinct_unions (G : ι → Finset α) :
    (canonicalSelections G).card=(FranklLocal.family (Finset.univ.image G)).card := by
  rw [← canonical_image_family G]
  symm
  apply Finset.card_image_of_injOn
  intro s hs t ht h
  exact generated_injective_on_canonical
    ((mem_canonicalSelections G s).mp hs) ((mem_canonicalSelections G t).mp ht) h

/-- The bijection also preserves every condition on the resulting union,
including the event that a specified point is absent. -/
theorem canonical_filtered_card (G : ι → Finset α) (P : Finset α → Prop)
    [DecidablePred P] :
    ((canonicalSelections G).filter (fun s => P (generated G s))).card=
      ((FranklLocal.family (Finset.univ.image G)).filter P).card := by
  have himage :
      ((canonicalSelections G).filter (fun s => P (generated G s))).image (generated G)=
        (FranklLocal.family (Finset.univ.image G)).filter P := by
    ext U
    constructor
    · intro hU
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hU
      exact Finset.mem_filter.mpr ⟨generated_mem_family G s,(Finset.mem_filter.mp hs).2⟩
    · intro hU
      obtain ⟨hUF,hUP⟩ := Finset.mem_filter.mp hU
      refine Finset.mem_image.mpr ⟨canonicalFor G U,?_,generated_canonicalFor hUF⟩
      apply Finset.mem_filter.mpr
      exact ⟨(mem_canonicalSelections G _).mpr (canonical_canonicalFor hUF),
        by simpa only [generated_canonicalFor hUF] using hUP⟩
  rw [← himage]
  symm
  apply Finset.card_image_of_injOn
  intro s hs t ht h
  exact generated_injective_on_canonical
    ((mem_canonicalSelections G s).mp (Finset.mem_filter.mp hs).1)
    ((mem_canonicalSelections G t).mp (Finset.mem_filter.mp ht).1) h

theorem canonicalSelections_eq_avoiding_bad (G : ι → Finset α) :
    canonicalSelections G=Finset.univ.filter (fun s => ∀ e, ¬ Bad G e s) := by
  ext s
  simp [canonical_iff_no_bad]

end Frankl.Large
end

-- ===== from lean/Conjectures/FranklLargeTheorem.lean =====
section
/-! The full large-generator point-frequency statement, with the original
regularity, size and pairwise-intersection hypotheses. The family below is
the set of distinct unions, including the empty union. -/

namespace Frankl.Large

open Finset

variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem canonicalSelections_eq_avoid (G : ι → Finset α) :
    canonicalSelections G = Lopsided.avoid (badEvent G) univ := by
  ext s
  simp only [mem_canonicalSelections, canonical_iff_no_bad,
    Lopsided.mem_avoid, mem_badEvent, mem_univ, forall_const]

/-- Every point is present in at least 657/1000 of the distinct unions,
for every `k ≥ 15`. No unproved probabilistic hypothesis remains. -/
theorem large_generator_frequency (G : ι → Finset α) (k : ℕ) (hk : 15 ≤ k)
    (hsize : ∀ e, (G e).card = k)
    (hregular : ∀ a, (incident G a).card = 3)
    (hlinear : ∀ e f, e ≠ f → (G e ∩ G f).card ≤ 1) (a : α) :
    657 * (FranklLocal.family (univ.image G)).card ≤
      1000 * ((FranklLocal.family (univ.image G)).filter (fun U => a ∈ U)).card := by
  have hdegree : ∀ e, (neighbors G e).card ≤ 2 * k := fun e =>
    (card_neighbors G k hsize hregular hlinear e).le
  have hreaders := card_pointReaders_le G k (by omega) hsize hregular hlinear a
  have hquery := three_regular_point_absence_independent_nonreaders G a
    (univ \ pointReaders G a) (hregular a) sdiff_disjoint
  have habs := LargeBound.cardinal_absence_bound k hk (badEvent G) (neighbors G)
    (pointAbsent G a) (pointReaders G a) hdegree hreaders
    (nonneighbor_event_bound G k hsize hregular hlinear) hquery
  have htotal : (Lopsided.avoid (badEvent G) univ).card =
      (FranklLocal.family (univ.image G)).card := by
    rw [← canonicalSelections_eq_avoid]
    exact canonical_card_eq_distinct_unions G
  have hfiltered : (pointAbsent G a ∩ Lopsided.avoid (badEvent G) univ).card =
      ((FranklLocal.family (univ.image G)).filter (fun U => a ∉ U)).card := by
    rw [← canonicalSelections_eq_avoid]
    have heq : pointAbsent G a ∩ canonicalSelections G =
        (canonicalSelections G).filter (fun s => a ∉ generated G s) := by
      ext s
      simp only [mem_inter, mem_pointAbsent, mem_filter, and_comm]
    rw [heq]
    exact canonical_filtered_card G (fun U => a ∉ U)
  rw [htotal, hfiltered] at habs
  have hsplit := card_filter_add_card_filter_not
    (s := FranklLocal.family (univ.image G)) (fun U : Finset α => a ∈ U)
  omega

end Frankl.Large
end

-- ===== bridge to the platform statement (new, written for this port) =====
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (hk : 15 ≤ k)
    (F : Finset (Finset V)) (hU : ∀ B ∈ F, B.card=k)
    (hD : Prove2MeFranklHighGirthFrequencies.ThreeRegular F)
    (hL : ∀ B ∈ F, ∀ D ∈ F, B ≠ D → (B ∩ D).card ≤ 1) :
    ∀ x, 657*(Prove2MeFranklHighGirthFrequencies.Generated F).card ≤
      1000*Prove2MeFranklHighGirthFrequencies.frequency F x := by
  intro x
  let G : {B // B ∈ F} → Finset V := Subtype.val
  have himage : Finset.univ.image G = F := by
    simp [G, Finset.univ_eq_attach, Finset.attach_image_val]
  have hfam : FranklLocal.family (Finset.univ.image G) =
      Prove2MeFranklHighGirthFrequencies.Generated F := by
    rw [himage]; rfl
  have hreg : ∀ a, (Frankl.Large.incident G a).card = 3 := by
    intro a
    rw [← hD a]
    have hmap : ((Finset.univ : Finset {B // B ∈ F}).filter fun e => a ∈ G e).map
        (Function.Embedding.subtype _) = F.filter (fun B => a ∈ B) := by
      ext B
      simp [G, and_comm]
    rw [← hmap, Finset.card_map]
    rfl
  have hlin : ∀ e f : {B // B ∈ F}, e ≠ f → (G e ∩ G f).card ≤ 1 :=
    fun e f hef => hL e.1 e.2 f.1 f.2 (fun h => hef (Subtype.ext h))
  have h := Frankl.Large.large_generator_frequency G k hk (fun e => hU e.1 e.2) hreg hlin x
  rw [hfam] at h
  exact h
