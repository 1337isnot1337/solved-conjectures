import Mathlib
import Definitions.Def_Prove2MeAgnosticThresholdLearning

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b, the
modules in the import closure of lean/Conjectures/SteinkeZakynthinou.lean (SteinkeZakynthinou/*
and AgnosticVC/* files), curated by OpenAI Codex and Cinna Davis. The problem is the proper
real-threshold case of Conjecture 6 (Section 3) of T. Steinke and L. Zakynthinou, "Open Problem:
Information Complexity of VC Learning", COLT 2020. Used under the MIT License:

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

Changes for Prove2Me: imports, `module` and `public section` lines removed and each module wrapped
in a `section`. Backports for Mathlib 0df444a, written for this port and placed before the first
module: `List.Pairwise.rel_getElem_of_lt`, `continuous_of_isClosed_graph` (compact codomain, via
`isClosedMap_fst_of_compactSpace`) and `Measurable.of_eval`; after each `convert ... using n` an
instance-equality side goal, which this Mathlib leaves open, is closed by
`with_reducible_and_instances rfl`. No other change to the source. The namespace `AgBridge` and
the final theorem `solution` are new: with A the output kernel of the repository's learner, they
identify the platform's joint law, selector law, conditional information, expected loss and
empirical loss with the repository's, then apply `properThresholdTheorem_source`.
-/

-- ===== backports for Mathlib 0df444a (written for this port) =====
section
theorem List.Pairwise.rel_getElem_of_lt {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.Pairwise R) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    R l[i] l[j] :=
  List.pairwise_iff_getElem.mp h i j hi hj hij

theorem continuous_of_isClosed_graph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {f : X → Y} (hf : IsClosed (Function.graph f : Set (X × Y))) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro C hC
  have he : f ⁻¹' C = Prod.fst '' ((Function.graph f : Set (X × Y)) ∩ Prod.snd ⁻¹' C) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩
    · rintro ⟨⟨y, z⟩, ⟨hyz, hz⟩, rfl⟩
      have hyz' : f y = z := hyz
      show f y ∈ C
      rw [hyz']
      exact hz
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hf.inter (hC.preimage continuous_snd))

theorem Measurable.of_eval {α ι : Type*} {X : ι → Type*} [MeasurableSpace α]
    [∀ i, MeasurableSpace (X i)] {f : α → ∀ i, X i} (hf : ∀ i, Measurable fun a => f a i) :
    Measurable f :=
  measurable_pi_lambda f hf
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Branch.lean =====
section
/-!
The rational child-selection rule of the threshold learner. The signed
gap is the chosen child's cost minus its sibling's cost, divided by
the positive noise scale.
-/


namespace SteinkeZakynthinou

noncomputable def choice (d : ℝ) : ℝ :=
  if 0 ≤ d then 1 / (2 * (1 + d)) else 1 - 1 / (2 * (1 - d))

theorem choice_pos (d : ℝ) : 0 < choice d := by
  unfold choice
  split
  · positivity
  · rename_i h
    rw [sub_pos, div_lt_one (by linarith)]
    linarith

theorem choice_add_neg (d : ℝ) : choice d + choice (-d) = 1 := by
  rcases lt_trichotomy d 0 with h | h | h
  · simp [choice, not_le.mpr h, neg_nonneg.mpr h.le, sub_eq_add_neg]
  · norm_num [h, choice]
  · simp [choice, le_of_lt h, not_le.mpr (neg_neg_of_pos h)]

theorem choice_le_one (d : ℝ) : choice d ≤ 1 := by
  linarith [choice_pos (-d), choice_add_neg d]

theorem choice_mul_excess_le {s x y : ℝ} (hs : 0 < s) :
    choice ((x - y) / s) * (x - min x y) +
      choice ((y - x) / s) * (y - min x y) ≤ s / 2 := by
  wlog h : x ≤ y generalizing x y
  · rw [min_comm, add_comm]
    exact this (le_of_not_ge h)
  have hg : 0 ≤ (y - x) / s := div_nonneg (sub_nonneg.mpr h) hs.le
  have hd : 0 < 2 * (1 + (y - x) / s) := by positivity
  rw [min_eq_left h, sub_self, mul_zero, zero_add, choice, if_pos hg, one_div, ← div_eq_inv_mul,
    div_le_iff₀ hd]
  field_simp
  nlinarith

private theorem log_choice_pos {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ Real.log (choice x) - Real.log (choice y) ∧
      Real.log (choice x) - Real.log (choice y) ≤ y - x := by
  have hy : 0 ≤ y := hx.trans hxy
  have h1x : 0 < 1 + x := by positivity
  have h1y : 0 < 1 + y := by positivity
  have heq : choice x / choice y = (1 + y) / (1 + x) := by
    rw [choice, choice, if_pos hx, if_pos hy]
    field_simp
  rw [← Real.log_div (choice_pos x).ne' (choice_pos y).ne', heq]
  constructor
  · exact Real.log_nonneg ((le_div_iff₀ h1x).mpr (by linarith))
  · apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [div_sub_one h1x.ne', div_le_iff₀ h1x]
    nlinarith

private theorem log_choice_neg {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) :
    0 ≤ Real.log (choice x) - Real.log (choice y) ∧
      Real.log (choice x) - Real.log (choice y) ≤ y - x := by
  have form (u : ℝ) (hu : u ≤ 0) : choice u = (1 - 2 * u) / (2 * (1 - u)) := by
    rcases eq_or_lt_of_le hu with rfl | h
    · norm_num [choice]
    · rw [choice, if_neg (not_le.mpr h)]
      have hn : (1 - u) ≠ 0 := by linarith
      field_simp [hn]
      ring
  have hx : x ≤ 0 := hxy.trans hy
  have ha : 0 < 1 - x := by linarith
  have hb : 0 < 1 - 2 * y := by linarith
  have heq : choice x / choice y - 1 = (y - x) / ((1 - x) * (1 - 2 * y)) := by
    rw [form x hx, form y hy]
    have : 0 < 1 - y := by linarith
    field_simp
    ring
  have hn : 0 ≤ (y - x) / ((1 - x) * (1 - 2 * y)) := by positivity
  rw [← Real.log_div (choice_pos x).ne' (choice_pos y).ne']
  constructor
  · exact Real.log_nonneg (by linarith [heq])
  · refine (Real.log_le_sub_one_of_pos (div_pos (choice_pos x) (choice_pos y))).trans ?_
    rw [heq, div_le_iff₀ (mul_pos ha hb)]
    have hs : 1 ≤ (1 - x) * (1 - 2 * y) := by nlinarith [mul_nonneg (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)]
    simpa using mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hxy)

theorem abs_log_choice_sub_le (x y : ℝ) :
    |Real.log (choice x) - Real.log (choice y)| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [abs_sub_comm] using this y x (le_of_not_ge hxy)
  have hpair : 0 ≤ Real.log (choice x) - Real.log (choice y) ∧
      Real.log (choice x) - Real.log (choice y) ≤ y - x := by
    by_cases hx : 0 ≤ x
    · exact log_choice_pos hx hxy
    by_cases hy : y ≤ 0
    · exact log_choice_neg hxy hy
    have h₁ := log_choice_neg (le_of_not_ge hx) (le_refl 0)
    have h₂ := log_choice_pos (le_refl 0) (le_of_not_ge hy)
    constructor <;> linarith
  rw [abs_of_nonneg hpair.1, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  exact hpair.2

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Tree.lean =====
section
/-!
A binary tree carrying the exact leaf law for the shifted threshold learner.
Local increases in the minimum telescope in expectation.
-/


open scoped BigOperators

namespace SteinkeZakynthinou

inductive Tree where
  | leaf : ℕ → Tree
  | fork : Tree → Tree → Tree

namespace Tree

/-- A leaf addressed by its path in the tree. -/
abbrev Path : Tree → Type
  | .leaf _ => Unit
  | .fork l r => Sum l.Path r.Path

instance pathFintype : (t : Tree) → Fintype t.Path
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .fork l r =>
    letI := pathFintype l
    letI := pathFintype r
    inferInstanceAs (Fintype (Sum l.Path r.Path))

instance pathDecidableEq : (t : Tree) → DecidableEq t.Path
  | .leaf _ => inferInstanceAs (DecidableEq Unit)
  | .fork l r =>
    letI := pathDecidableEq l
    letI := pathDecidableEq r
    inferInstanceAs (DecidableEq (Sum l.Path r.Path))

def position : (t : Tree) → t.Path → ℕ
  | .leaf i, _ => i
  | .fork l _, .inl p => l.position p
  | .fork _ r, .inr p => r.position p

noncomputable def minimum (cost : ℕ → ℝ) : Tree → ℝ
  | .leaf i => cost i
  | .fork l r => min (l.minimum cost) (r.minimum cost)

theorem minimum_le (t : Tree) (cost : ℕ → ℝ) (p : t.Path) :
    t.minimum cost ≤ cost (t.position p) := by
  induction t with
  | leaf => exact le_rfl
  | fork l r il ir =>
    change Sum l.Path r.Path at p
    cases p with
    | inl p => exact (min_le_left _ _).trans (il p)
    | inr p => exact (min_le_right _ _).trans (ir p)

theorem exists_minimum (t : Tree) (cost : ℕ → ℝ) :
    ∃ p : t.Path, cost (t.position p) = t.minimum cost := by
  induction t with
  | leaf => exact ⟨(), rfl⟩
  | fork l r il ir =>
    rcases il with ⟨p, hp⟩
    rcases ir with ⟨q, hq⟩
    by_cases h : l.minimum cost ≤ r.minimum cost
    · exact ⟨Sum.inl p, hp.trans (min_eq_left h).symm⟩
    · exact ⟨Sum.inr q, hq.trans (min_eq_right (le_of_not_ge h)).symm⟩

theorem abs_minimum_sub_le (t : Tree) {c d : ℕ → ℝ} {e : ℝ}
    (h : ∀ p : t.Path, |c (t.position p) - d (t.position p)| ≤ e) :
    |t.minimum c - t.minimum d| ≤ e := by
  obtain ⟨p, hp⟩ := t.exists_minimum c
  obtain ⟨q, hq⟩ := t.exists_minimum d
  exact abs_le.mpr ⟨by linarith [t.minimum_le d p, (abs_le.mp (h p)).1],
    by linarith [t.minimum_le c q, (abs_le.mp (h q)).2]⟩

noncomputable def probability (cost : ℕ → ℝ) (scale : ℕ → ℝ) :
    (t : Tree) → ℕ → t.Path → ℝ
  | .leaf _, _, _ => 1
  | .fork l r, j, .inl p =>
    choice ((l.minimum cost - r.minimum cost) / scale j) * l.probability cost scale (j + 1) p
  | .fork l r, j, .inr p =>
    choice ((r.minimum cost - l.minimum cost) / scale j) * r.probability cost scale (j + 1) p

theorem probability_pos (t : Tree) (cost scale : ℕ → ℝ) (j : ℕ) (p : t.Path) :
    0 < t.probability cost scale j p := by
  induction t generalizing j with
  | leaf => exact zero_lt_one
  | fork l r il ir =>
    change Sum l.Path r.Path at p
    cases p with
    | inl p => exact mul_pos (choice_pos _) (il _ p)
    | inr p => exact mul_pos (choice_pos _) (ir _ p)

theorem sum_probability (t : Tree) (cost scale : ℕ → ℝ) (j : ℕ) :
    ∑ p : t.Path, t.probability cost scale j p = 1 := by
  induction t generalizing j with
  | leaf => simp [probability]
  | fork l r il ir =>
    change (∑ p : Sum l.Path r.Path, (Tree.fork l r).probability cost scale j p) = 1
    rw [Fintype.sum_sum_type]
    simp only [probability, ← Finset.mul_sum, il, ir, mul_one]
    rw [← neg_sub (l.minimum cost) (r.minimum cost), neg_div]
    exact choice_add_neg _

theorem expected_cost_le (t : Tree) (cost scale budget : ℕ → ℝ)
    (hs : ∀ j, 0 < scale j) (hb : ∀ j, 0 ≤ budget j)
    (hstep : ∀ j, scale j / 2 + budget (j + 1) ≤ budget j) (j : ℕ) :
    (∑ p : t.Path, t.probability cost scale j p * cost (t.position p)) ≤
      t.minimum cost + budget j := by
  induction t generalizing j with
  | leaf i => simpa [pathFintype, probability, minimum, position] using hb j
  | fork l r il ir =>
    let x := l.minimum cost
    let y := r.minimum cost
    let p := choice ((x - y) / scale j)
    let q := choice ((y - x) / scale j)
    have hp : 0 < p := choice_pos _
    have hq : 0 < q := choice_pos _
    have hpq : p + q = 1 := by
      change choice ((x - y) / scale j) + choice ((y - x) / scale j) = 1
      rw [← neg_sub x y, neg_div]
      exact choice_add_neg _
    have hlocal := choice_mul_excess_le (x := x) (y := y) (hs j)
    change p * (x - min x y) + q * (y - min x y) ≤ scale j / 2 at hlocal
    change (∑ p : Sum l.Path r.Path,
      (Tree.fork l r).probability cost scale j p * cost ((Tree.fork l r).position p)) ≤
        min x y + budget j
    rw [Fintype.sum_sum_type]
    simp only [probability, position, mul_assoc, ← Finset.mul_sum]
    change p * (∑ a : l.Path, l.probability cost scale (j + 1) a * cost (l.position a)) +
      q * (∑ a : r.Path, r.probability cost scale (j + 1) a * cost (r.position a)) ≤ _
    calc
      _ ≤ p * (x + budget (j + 1)) + q * (y + budget (j + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left (il _) hp.le)
          (mul_le_mul_of_nonneg_left (ir _) hq.le)
      _ = p * (x - min x y) + q * (y - min x y) + min x y + budget (j + 1) := by
        calc
          _ = p * (x - min x y) + q * (y - min x y) +
              (p + q) * (min x y + budget (j + 1)) := by ring
          _ = _ := by rw [hpq, one_mul]; ring
      _ ≤ _ := by linarith [hstep j]

/-- The successive log probabilities telescope to the log of leaf mass. -/
noncomputable def logCharges (cost other scale : ℕ → ℝ) :
    (t : Tree) → ℕ → t.Path → List ℝ
  | .leaf _, _, _ => []
  | .fork l r, j, .inl p =>
    (Real.log (choice ((l.minimum cost - r.minimum cost) / scale j)) -
      Real.log (choice ((l.minimum other - r.minimum other) / scale j))) ::
      l.logCharges cost other scale (j + 1) p
  | .fork l r, j, .inr p =>
    (Real.log (choice ((r.minimum cost - l.minimum cost) / scale j)) -
      Real.log (choice ((r.minimum other - l.minimum other) / scale j))) ::
      r.logCharges cost other scale (j + 1) p

theorem sum_logCharges (t : Tree) (cost other scale : ℕ → ℝ) (j : ℕ) (p : t.Path) :
    (t.logCharges cost other scale j p).sum =
      Real.log (t.probability cost scale j p) - Real.log (t.probability other scale j p) := by
  induction t generalizing j with
  | leaf => simp [logCharges, probability]
  | fork l r il ir =>
    change Sum l.Path r.Path at p
    cases p with
    | inl p =>
      simp only [logCharges, probability, List.sum_cons, il,
        Real.log_mul (choice_pos _).ne' (probability_pos _ _ _ _ _).ne']
      ring
    | inr p =>
      simp only [logCharges, probability, List.sum_cons, ir,
        Real.log_mul (choice_pos _).ne' (probability_pos _ _ _ _ _).ne']
      ring

end Tree
end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Balanced.lean =====
section
/-! Consecutive balanced intervals for the folded threshold cycle. -/


namespace SteinkeZakynthinou.Tree

/-- A balanced tree on the positions `a, ..., a + k`. -/
def balanced (a : ℕ) : (k : ℕ) → Tree
  | 0 => .leaf a
  | k + 1 =>
    .fork (balanced a (k / 2)) (balanced (a + k / 2 + 1) (k - k / 2))
termination_by k => k
decreasing_by all_goals omega

/-- The left child has floor or ceiling half the length, as does the right. -/
theorem balanced_position_bounds (a k : ℕ) (p : (balanced a k).Path) :
    a ≤ (balanced a k).position p ∧ (balanced a k).position p ≤ a + k := by
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    cases k with
    | zero =>
      revert p
      rw [balanced]
      intro p
      simp [position]
    | succ k =>
      revert p
      rw [balanced]
      intro p
      cases p with
      | inl p =>
        have h := ih (k / 2) (by omega) a p
        simp only [position]
        omega
      | inr p =>
        have h := ih (k - k / 2) (by omega) (a + k / 2 + 1) p
        simp only [position]
        omega

theorem balanced_position_surj (a k i : ℕ) (ha : a ≤ i) (hi : i ≤ a + k) :
    ∃ p : (balanced a k).Path, (balanced a k).position p = i := by
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    cases k with
    | zero =>
      have h : i = a := by omega
      subst i
      rw [balanced]
      exact ⟨(), rfl⟩
    | succ k =>
      rw [balanced]
      by_cases h : i ≤ a + k / 2
      · obtain ⟨p, hp⟩ := ih (k / 2) (by omega) a ha h
        exact ⟨Sum.inl p, hp⟩
      · obtain ⟨p, hp⟩ := ih (k - k / 2) (by omega) (a + k / 2 + 1) (by omega) (by omega)
        exact ⟨Sum.inr p, hp⟩

theorem balanced_position_inj (a k : ℕ) :
    Function.Injective (balanced a k).position := by
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    cases k with
    | zero =>
      rw [balanced]
      intro p q _
      exact Subsingleton.elim p q
    | succ k =>
      rw [balanced]
      intro p q he
      cases p with
      | inl p =>
        cases q with
        | inl q => exact congrArg Sum.inl (ih (k / 2) (by omega) a he)
        | inr q =>
          have hl := balanced_position_bounds a (k / 2) p
          have hr := balanced_position_bounds (a + k / 2 + 1) (k - k / 2) q
          simp only [position] at he
          omega
      | inr p =>
        cases q with
        | inl q =>
          have hl := balanced_position_bounds a (k / 2) q
          have hr := balanced_position_bounds (a + k / 2 + 1) (k - k / 2) p
          simp only [position] at he
          omega
        | inr q => exact congrArg Sum.inr (ih (k - k / 2) (by omega) _ he)

/-- The abstract tree positions are precisely the consecutive interval. -/
noncomputable def balancedPositionEquiv (a k : ℕ) :
    (balanced a k).Path ≃ Fin (k + 1) :=
  Equiv.ofBijective (fun p =>
      ⟨(balanced a k).position p - a, by
        have h := balanced_position_bounds a k p
        omega⟩)
    ⟨by
        intro p q h
        apply balanced_position_inj a k
        have h' := congrArg Fin.val h
        have hp := (balanced_position_bounds a k p).1
        have hq := (balanced_position_bounds a k q).1
        change (balanced a k).position p - a = (balanced a k).position q - a at h'
        omega,
      by
        intro i
        obtain ⟨p, hp⟩ := balanced_position_surj a k (a + i) (by omega) (by omega)
        exact ⟨p, Fin.ext (by dsimp; omega)⟩⟩

/-- At each successive internal ancestor the length minus one is at most
half that of its parent. This is the bound used for depth charges. -/
def spans : (t : Tree) → t.Path → List Tree
  | .leaf _, _ => []
  | .fork l r, .inl p => .fork l r :: l.spans p
  | .fork l r, .inr p => .fork l r :: r.spans p

theorem spans_balanced (a k : ℕ) (p : (balanced a k).Path) (j : ℕ)
    (hj : j < ((balanced a k).spans p).length) :
    ∃ b ell, ((balanced a k).spans p)[j] = balanced b ell ∧
      0 < ell ∧ 2^j * ell ≤ k := by
  induction k using Nat.strong_induction_on generalizing a j with
  | h k ih =>
    cases k with
    | zero =>
      revert p
      rw [balanced]
      intro p hj
      simp [spans] at hj
    | succ k =>
      cases j with
      | zero =>
        revert p
        rw [balanced]
        intro p hj
        refine ⟨a, k + 1, ?_, by omega, by simp⟩
        rw [balanced]
        cases p <;> rfl
      | succ j =>
        revert p
        rw [balanced]
        intro p hj
        cases p with
        | inl p =>
          simp only [spans, List.length_cons, Nat.succ_lt_succ_iff] at hj
          obtain ⟨b, ell, he, hpos, hm⟩ := ih (k / 2) (by omega) a p j hj
          exact ⟨b, ell, he, hpos, by
            rw [pow_succ, mul_right_comm]
            omega⟩
        | inr p =>
          simp only [spans, List.length_cons, Nat.succ_lt_succ_iff] at hj
          obtain ⟨b, ell, he, hpos, hm⟩ := ih (k - k / 2) (by omega)
            (a + k / 2 + 1) p j hj
          exact ⟨b, ell, he, hpos, by
            rw [pow_succ, mul_right_comm]
            omega⟩

end SteinkeZakynthinou.Tree
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Statement.lean =====
section
/-!
The proper real-threshold case of Steinke and Zakynthinou, COLT 2020,
Conjecture 6 and §3. Information is measured in nats.
-/

open MeasureTheory

open scoped BigOperators

namespace SteinkeZakynthinou

abbrev Observation := ℝ × Bool
abbrev Sample (n : ℕ) := Fin n → Observation
abbrev Pool (n : ℕ) := Fin n → Bool → Observation
abbrev Selector (n : ℕ) := Fin n → Bool

def select {n : ℕ} (pool : Pool n) (s : Selector n) : Sample n :=
  fun i => pool i (s i)

noncomputable def totalLoss {n : ℕ} (z : Sample n) (t : ℝ) : ℝ :=
  ∑ i, if (decide (t ≤ (z i).1) : Bool) = (z i).2 then 0 else 1

noncomputable def empiricalLoss {n : ℕ} (z : Sample n) (t : ℝ) : ℝ :=
  totalLoss z t / n

/-- A finite-support randomized real-threshold learner. The indices of
its random outcomes form a fixed finite set. Several indices may produce
the same threshold, and every returned parameter is a finite real. -/
structure Learner (n : ℕ) where
  outcomes : ℕ
  threshold : Sample n → Fin outcomes → ℝ
  weight : Sample n → Fin outcomes → ℝ
  weight_nonneg : ∀ z i, 0 ≤ weight z i
  weight_sum : ∀ z, ∑ i, weight z i = 1
  measurable_threshold : ∀ i, Measurable (fun z => threshold z i)
  measurable_weight : ∀ i, Measurable (fun z => weight z i)

namespace Learner

variable {n : ℕ}

noncomputable def expectedLoss (a : Learner n) (z : Sample n) : ℝ :=
  ∑ i, a.weight z i * empiricalLoss z (a.threshold z i)

/-- The total mass at a parameter, combining all indices returning it. -/
noncomputable def mass (a : Learner n) (z : Sample n) (t : ℝ) : ℝ :=
  ∑ i, if a.threshold z i = t then a.weight z i else 0

noncomputable def selectorMean (f : Selector n → ℝ) : ℝ :=
  (∑ s, f s) / Fintype.card (Selector n)

/-- Mutual information at a fixed pool. The denominator is the output
mass averaged over all independent fair selections of the pool. The sum
over outcome indices equals the sum over distinct returned thresholds
because the likelihood ratio is constant across indices with the same
threshold. -/
noncomputable def poolInformation (a : Learner n) (pool : Pool n) : ℝ :=
  selectorMean fun s =>
    ∑ i,
      let z := select pool s
      let t := a.threshold z i
      a.weight z i * Real.log (a.mass z t / selectorMean (fun v => a.mass (select pool v) t))

/-- Original CMI, with all 2n pool entries independently drawn from D. -/
noncomputable def cmi (a : Learner n) (D : Measure Observation) : ℝ :=
  ∫ pool, a.poolInformation pool ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Bool => D)

end Learner

/-- One constant serves every positive sample size, every distribution,
and every fixed sample. The loss inequality is stated for every
comparator, equivalently for the infimum over real thresholds. -/
def ProperThresholdProblem : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∃ a : Learner n,
    (∀ D : Measure Observation, IsProbabilityMeasure D →
      Integrable a.poolInformation
        (Measure.pi fun _ : Fin n => Measure.pi fun _ : Bool => D) ∧ a.cmi D ≤ C) ∧
    ∀ (z : Sample n) (t : ℝ),
      a.expectedLoss z ≤ empiricalLoss z t + C / Real.sqrt n

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Rounding.lean =====
section
/-! Label-first tie handling and proper finite real thresholds. -/


open MeasureTheory
open scoped BigOperators

namespace SteinkeZakynthinou

abbrev Key := ℝ ×ₗ (Bool ×ₗ ℕ)

/-- Ties in the feature are ordered with positive labels first. Tags
distinguish observations having both the same feature and the same label. -/
def key (z : Observation) (tag : ℕ) : Key :=
  toLex (z.1, toLex (!z.2, tag))

noncomputable def virtualPredict {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (q : Option (Fin n)) (i : Fin n) : Bool :=
  match q with
  | none => false
  | some k => decide (key (z k) (tag k) ≤ key (z i) (tag i))

noncomputable def virtualLoss {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (q : Option (Fin n)) : ℝ :=
  ∑ i, if virtualPredict z tag q i = (z i).2 then 0 else 1

noncomputable def sampleMaximum {n : ℕ} (hn : 0 < n) (z : Sample n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => (z i).1)

theorem feature_le_sampleMaximum {n : ℕ} (hn : 0 < n) (z : Sample n) (i : Fin n) :
    (z i).1 ≤ sampleMaximum hn z :=
  Finset.le_sup' (f := fun i => (z i).1) (Finset.mem_univ i)

/-- The successor feature, with the all-zero threshold as a fallback. -/
noncomputable def upperEndpoint {n : ℕ} (hn : 0 < n) (z : Sample n) (w : ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i =>
    if w < (z i).1 then (z i).1 else sampleMaximum hn z + 1

theorem upperEndpoint_le_iff {n : ℕ} (hn : 0 < n) (z : Sample n) (w : ℝ) (i : Fin n) :
    upperEndpoint hn z w ≤ (z i).1 ↔ w < (z i).1 := by
  classical
  unfold upperEndpoint
  erw [Finset.inf'_le_iff]
  constructor
  · rintro ⟨j, _, hj⟩
    split at hj
    · rename_i h
      exact h.trans_le hj
    · linarith [feature_le_sampleMaximum hn z i]
  · intro hi
    exact ⟨i, Finset.mem_univ _, by simp [hi]⟩

noncomputable def properEndpoint {n : ℕ} (hn : 0 < n) (z : Sample n)
    (q : Option (Fin n)) : ℝ :=
  match q with
  | none => sampleMaximum hn z + 1
  | some i => if (z i).2 then (z i).1 else upperEndpoint hn z (z i).1

private theorem round_one {n : ℕ} (hn : 0 < n) (z : Sample n) (tag : Fin n → ℕ)
    (q : Option (Fin n)) (i : Fin n) :
    (if (decide (properEndpoint hn z q ≤ (z i).1) : Bool) = (z i).2 then 0 else 1 : ℝ) ≤
      if virtualPredict z tag q i = (z i).2 then 0 else 1 := by
  cases q with
  | none =>
    have h : ¬ sampleMaximum hn z + 1 ≤ (z i).1 := by
      linarith [feature_le_sampleMaximum hn z i]
    simp [properEndpoint, virtualPredict, h]
  | some k =>
    rcases lt_trichotomy (z k).1 (z i).1 with h | h | h
    · have hv : key (z k) (tag k) ≤ key (z i) (tag i) :=
        Prod.Lex.toLex_le_toLex.mpr (Or.inl h)
      have hl : (z k).1 ≤ (z i).1 := le_of_lt h
      cases hk : (z k).2 <;>
        simp [properEndpoint, virtualPredict, hv, hk, upperEndpoint_le_iff, h, hl]
    · cases hk : (z k).2 <;> cases hi : (z i).2
      · simp [properEndpoint, virtualPredict, hk, h, upperEndpoint_le_iff]
        split <;> norm_num
      · have hv : ¬ key (z k) (tag k) ≤ key (z i) (tag i) := by
          simp [key, Prod.Lex.toLex_le_toLex, h, hk, hi]
        simp [properEndpoint, virtualPredict, hk, h, hv, upperEndpoint_le_iff]
      · have hv : key (z k) (tag k) ≤ key (z i) (tag i) := by
          simp [key, Prod.Lex.toLex_le_toLex, h, hk, hi]
        simp [properEndpoint, virtualPredict, hk, h, hv]
      · simp [properEndpoint, virtualPredict, hk, h]
        split <;> norm_num
    · have hl : ¬ (z k).1 ≤ (z i).1 := not_le.mpr h
      have hlt : ¬ (z k).1 < (z i).1 := not_lt.mpr (le_of_lt h)
      have he : (z k).1 ≠ (z i).1 := Ne.symm (ne_of_lt h)
      have hv : ¬ key (z k) (tag k) ≤ key (z i) (tag i) := by
        simp [key, Prod.Lex.toLex_le_toLex, he, hlt]
      cases hk : (z k).2 <;>
        simp [properEndpoint, virtualPredict, hv, hk, upperEndpoint_le_iff, hl, hlt]

/-- Each rounded cut has no more errors than its virtual cut, even with
arbitrary ties and conflicting labels at the same feature value. -/
theorem totalLoss_properEndpoint_le {n : ℕ} (hn : 0 < n) (z : Sample n)
    (tag : Fin n → ℕ) (q : Option (Fin n)) :
    totalLoss z (properEndpoint hn z q) ≤ virtualLoss z tag q :=
  Finset.sum_le_sum fun i _ => round_one hn z tag q i

/-- Every finite real threshold has its exact prediction trace at a virtual cut. -/
theorem exists_virtualLoss_eq {n : ℕ} (z : Sample n) (tag : Fin n → ℕ) (t : ℝ) :
    ∃ q, virtualLoss z tag q = totalLoss z t := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i => t ≤ (z i).1
  by_cases hs : s.Nonempty
  · let f := fun i => key (z i) (tag i)
    obtain ⟨k, hk, hmin⟩ := (s.exists_min_image f hs)
    have htk : t ≤ (z k).1 := (Finset.mem_filter.mp hk).2
    refine ⟨some k, Finset.sum_congr rfl fun i _ => ?_⟩
    have he : f k ≤ f i ↔ t ≤ (z i).1 := by
      constructor
      · intro h
        exact htk.trans ((Prod.Lex.toLex_le_toLex'.mp h).1)
      · intro h
        exact hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [virtualPredict, he, f] at *
  · refine ⟨none, Finset.sum_congr rfl fun i _ => ?_⟩
    have hi : ¬ t ≤ (z i).1 := fun h => hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    simp [virtualPredict, hi]

private theorem measurable_sample_apply {n : ℕ} (i : Fin n) :
    Measurable (fun z : Sample n => z i) := measurable_pi_apply i

theorem measurable_sampleMaximum {n : ℕ} (hn : 0 < n) :
    Measurable (sampleMaximum hn) := by
  unfold sampleMaximum
  let f := fun (i : Fin n) (z : Sample n) => (z i).1
  have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  convert (Finset.measurable_sup' h (f := f) fun i _ =>
    measurable_fst.comp (measurable_sample_apply i)) using 1
  funext z
  exact (Finset.sup'_apply h f z).symm

theorem measurable_upperEndpoint {n : ℕ} (hn : 0 < n) {w : Sample n → ℝ}
    (hw : Measurable w) : Measurable (fun z => upperEndpoint hn z (w z)) := by
  unfold upperEndpoint
  let f := fun (i : Fin n) (z : Sample n) =>
    if w z < (z i).1 then (z i).1 else sampleMaximum hn z + 1
  have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hf (i : Fin n) : Measurable (f i) := by
    have hi : Measurable (fun z : Sample n => (z i).1) :=
      measurable_fst.comp (measurable_sample_apply i)
    exact Measurable.ite (measurableSet_lt hw hi) hi ((measurable_sampleMaximum hn).add_const 1)
  have he : (fun z => Finset.univ.inf' h (fun i => f i z)) = Finset.univ.inf' h f := by
    funext z
    exact (Finset.inf'_apply h f z).symm
  change Measurable (fun z => Finset.univ.inf' h (fun i => f i z))
  rw [he]
  exact Finset.measurable_sup' (α := ℝᵒᵈ) h (f := f) fun i _ => hf i

theorem measurable_properEndpoint {n : ℕ} (hn : 0 < n) (q : Option (Fin n)) :
    Measurable (fun z => properEndpoint hn z q) := by
  cases q with
  | none => exact (measurable_sampleMaximum hn).add_const 1
  | some i =>
    have h : Measurable (fun z : Sample n => (z i).1) := measurable_fst.comp (measurable_sample_apply i)
    apply Measurable.ite _ h (measurable_upperEndpoint hn h)
    have hb : Measurable (fun z : Sample n => (z i).2) :=
      measurable_snd.comp (measurable_sample_apply i)
    exact measurableSet_eq_fun hb measurable_const

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Rank.lean =====
section
/-! The order of a sample is a measurable function of its features and labels. -/


open MeasureTheory
open scoped BigOperators

namespace SteinkeZakynthinou

theorem key_injective {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (ht : Function.Injective tag) : Function.Injective (fun i => key (z i) (tag i)) := by
  intro i j h
  exact ht (congrArg (fun k : Key => (ofLex (ofLex k).2).2) h)

noncomputable def sorting {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (ht : Function.Injective tag) :
    {e : Fin n ≃ Fin n // StrictMono (fun r => key (z (e r)) (tag (e r)))} := by
  classical
  let f := fun i => key (z i) (tag i)
  let s := Finset.univ.image f
  have h : s.card = n := by
    dsimp [s]
    rw [Finset.card_image_of_injective _ (show Function.Injective f from key_injective z tag ht)]
    exact Fintype.card_fin n
  have hf : ∀ i, f i ∈ s := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
  let e : Fin n ≃ s := Equiv.ofBijective (fun i => ⟨f i, hf i⟩) ⟨
    fun _ _ hh => key_injective z tag ht (congrArg Subtype.val hh),
    fun x => by
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp x.2
      exact ⟨i, Subtype.ext he⟩⟩
  let o := s.orderIsoOfFin h
  refine ⟨o.toEquiv.trans e.symm, ?_⟩
  intro i j hij
  have he (r : Fin n) : f (e.symm (o r)) = (o r).val :=
    congrArg Subtype.val (e.apply_symm_apply (o r))
  change f (e.symm (o i)) < f (e.symm (o j))
  rw [he, he]
  exact o.lt_iff_lt.mpr hij

noncomputable def sortedRows {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (ht : Function.Injective tag) : Fin n ≃ Fin n :=
  (sorting z tag ht).val

theorem sortedRows_strictMono {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (ht : Function.Injective tag) :
    StrictMono (fun r => key (z (sortedRows z tag ht r)) (tag (sortedRows z tag ht r))) :=
  (sorting z tag ht).property

theorem sortedRows_eq_iff {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (ht : Function.Injective tag) (r i : Fin n) :
    sortedRows z tag ht r = i ↔
      (∑ j : Fin n, if key (z j) (tag j) < key (z i) (tag i) then 1 else 0 : ℕ) = r.val := by
  let e := sortedRows z tag ht
  have hmono := sortedRows_strictMono z tag ht
  have hcount :
      (∑ j : Fin n, if key (z j) (tag j) < key (z i) (tag i) then 1 else 0 : ℕ) =
        (e.symm i).val := by
    calc
      _ = ∑ j : Fin n, if j < e.symm i then 1 else 0 := by
        apply Fintype.sum_equiv e.symm
        intro j
        have hh := hmono.lt_iff_lt (a := e.symm j) (b := e.symm i)
        simp only [e, Equiv.apply_symm_apply] at hh
        simp only [hh, e]
      _ = _ := by
        have h := Finset.sum_boole (R := ℕ) (fun (j : Fin n) => j < e.symm i) Finset.univ
        rw [h]
        have he : (Finset.univ.filter fun j => j < e.symm i) = Finset.Iio (e.symm i) := by
          ext j
          simp
        rw [he, Fin.card_Iio]
        rfl
  rw [hcount, ← Fin.ext_iff]
  exact (eq_comm.trans e.eq_symm_apply).symm

theorem measurableSet_key_lt {n : ℕ} (tag : Fin n → ℕ) (i j : Fin n) :
    MeasurableSet {z : Sample n | key (z i) (tag i) < key (z j) (tag j)} := by
  have hi : Measurable (fun z : Sample n => z i) := measurable_pi_apply i
  have hj : Measurable (fun z : Sample n => z j) := measurable_pi_apply j
  have hnot (k : Fin n) : Measurable (fun z : Sample n => !(z k).2) := by
    exact (measurable_of_countable (fun b : Bool => !b)).comp
      (measurable_snd.comp (show Measurable (fun z : Sample n => z k) from measurable_pi_apply k))
  have hb : MeasurableSet {z : Sample n | (!(z i).2) < (!(z j).2)} :=
    ((hnot i).prodMk (hnot j)) ((Set.toFinite {b : Bool × Bool | b.1 < b.2}).measurableSet)
  have ht : MeasurableSet {z : Sample n | tag i < tag j} := by
    by_cases h : tag i < tag j <;> simp [h]
  simp only [key, Prod.Lex.toLex_lt_toLex]
  exact (measurableSet_lt (measurable_fst.comp hi) (measurable_fst.comp hj)).union
    ((measurableSet_eq_fun (measurable_fst.comp hi) (measurable_fst.comp hj)).inter
      (hb.union ((measurableSet_eq_fun (hnot i) (hnot j)).inter ht)))

theorem measurable_sortedRows {n : ℕ} (tag : Fin n → ℕ) (ht : Function.Injective tag)
    (r : Fin n) : Measurable (fun z : Sample n => sortedRows z tag ht r) := by
  apply measurable_to_countable'
  intro i
  have hsum : Measurable (fun z : Sample n =>
      ∑ j : Fin n, if key (z j) (tag j) < key (z i) (tag i) then (1 : ℕ) else 0) := by
    apply Finset.measurable_sum
    intro j _
    exact Measurable.ite (measurableSet_key_lt tag j i) measurable_const measurable_const
  convert measurableSet_eq_fun hsum (measurable_const (a := r.val)) using 1
  all_goals try (with_reducible_and_instances rfl)
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  exact sortedRows_eq_iff z tag ht r i

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Learner.lean =====
section
/-! The shifted folded-rank tree, and its guarantee on every ordered sample. -/


open MeasureTheory
open scoped BigOperators

namespace SteinkeZakynthinou

abbrev cycleSize (n : ℕ) := 2 * n + 1 + 1

theorem cycleSize_pos (n : ℕ) : 0 < cycleSize n := Nat.zero_lt_succ _

def sampleTree (n : ℕ) : Tree := Tree.balanced 0 (2 * n + 1)

abbrev Draw (n : ℕ) := Fin (cycleSize n) × (sampleTree n).Path

def foldRank (n : ℕ) (i : Fin (cycleSize n)) : Fin (n + 1) :=
  if h : i.val < n + 1 then ⟨i.val, h⟩ else ⟨cycleSize n - 1 - i.val, by
    have hi := i.isLt
    simp only [cycleSize] at *
    omega⟩

theorem foldRank_surjective (n : ℕ) : Function.Surjective (foldRank n) := by
  intro r
  let k : Fin (cycleSize n) := ⟨r.val, by have h := r.isLt; change r.val < 2 * n + 1 + 1; omega⟩
  refine ⟨k, ?_⟩
  apply Fin.ext
  simp [foldRank, k, r.isLt]

noncomputable def cutAt {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (ht : Function.Injective tag) (r : Fin (n + 1)) : Option (Fin n) :=
  (finSuccEquivLast r).map (sortedRows z tag ht)

theorem cutAt_surjective {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (ht : Function.Injective tag) : Function.Surjective (cutAt z tag ht) := by
  intro q
  refine ⟨finSuccEquivLast.symm (q.map (sortedRows z tag ht).symm), ?_⟩
  simp only [cutAt, Equiv.apply_symm_apply]
  cases q <;> simp

def shiftedRank (n : ℕ) (shift : Fin (cycleSize n)) (position : ℕ) : Fin (n + 1) :=
  foldRank n (⟨position % cycleSize n, Nat.mod_lt _ (cycleSize_pos n)⟩ + shift)

theorem shiftedRank_surjective (n : ℕ) (shift : Fin (cycleSize n)) :
    Function.Surjective (fun p : (sampleTree n).Path =>
      shiftedRank n shift ((sampleTree n).position p)) := by
  intro r
  obtain ⟨k, hk⟩ := foldRank_surjective n r
  let i := k - shift
  have hi := i.isLt
  obtain ⟨p, hp⟩ := Tree.balanced_position_surj 0 (2 * n + 1) i.val (Nat.zero_le _)
    (by change i.val < 2 * n + 1 + 1 at hi; omega)
  refine ⟨p, ?_⟩
  change shiftedRank n shift ((Tree.balanced 0 (2 * n + 1)).position p) = _
  rw [hp, ← hk]
  unfold shiftedRank
  have he : (⟨i.val % cycleSize n, Nat.mod_lt _ (cycleSize_pos n)⟩ : Fin (cycleSize n)) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [he, sub_add_cancel]

noncomputable def noiseScale (n j : ℕ) : ℝ :=
  256 * Real.sqrt n * (3 / 4 : ℝ) ^ j

theorem noiseScale_pos {n : ℕ} (hn : 0 < n) (j : ℕ) : 0 < noiseScale n j := by
  unfold noiseScale
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

theorem noiseScale_succ (n j : ℕ) : noiseScale n (j + 1) = 3 / 4 * noiseScale n j := by
  unfold noiseScale
  rw [pow_succ]
  ring

noncomputable def shiftedCost {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (ht : Function.Injective tag) (s : Fin (cycleSize n)) (i : ℕ) : ℝ :=
  virtualLoss z tag (cutAt z tag ht (shiftedRank n s i))

noncomputable def drawWeight {n : ℕ} (z : Sample n) (d : Draw n) : ℝ :=
  (sampleTree n).probability (shiftedCost z Fin.val Fin.val_injective d.1)
    (noiseScale n) 0 d.2 / cycleSize n

noncomputable def drawThreshold {n : ℕ} (hn : 0 < n) (z : Sample n) (d : Draw n) : ℝ :=
  properEndpoint hn z
    (cutAt z Fin.val Fin.val_injective (shiftedRank n d.1 ((sampleTree n).position d.2)))

theorem drawWeight_nonneg {n : ℕ} (z : Sample n) (d : Draw n) : 0 ≤ drawWeight z d :=
  div_nonneg ((sampleTree n).probability_pos _ _ _ _).le (by positivity)

theorem sum_drawWeight {n : ℕ} (z : Sample n) : ∑ d : Draw n, drawWeight z d = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [drawWeight, div_eq_mul_inv, ← Finset.sum_mul, Tree.sum_probability, one_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

private theorem shifted_expected_totalLoss {n : ℕ} (hn : 0 < n) (z : Sample n)
    (t : ℝ) (s : Fin (cycleSize n)) :
    (∑ p : (sampleTree n).Path,
      (sampleTree n).probability (shiftedCost z Fin.val Fin.val_injective s) (noiseScale n) 0 p *
        totalLoss z (drawThreshold hn z (s, p))) ≤ totalLoss z t + 512 * Real.sqrt n := by
  let c := shiftedCost z Fin.val Fin.val_injective s
  obtain ⟨q, hq⟩ := exists_virtualLoss_eq z Fin.val t
  obtain ⟨r, hr⟩ := cutAt_surjective z Fin.val Fin.val_injective q
  obtain ⟨p, hp⟩ := shiftedRank_surjective n s r
  have hmin : (sampleTree n).minimum c ≤ totalLoss z t := by
    have h := (sampleTree n).minimum_le c p
    simpa only [c, shiftedCost, hp, hr, hq] using h
  have hlocal := (sampleTree n).expected_cost_le c (noiseScale n) (fun j => 2 * noiseScale n j)
    (noiseScale_pos hn) (fun j => by have := noiseScale_pos hn j; positivity)
    (fun j => by rw [noiseScale_succ]; ring_nf; exact le_rfl) 0
  have hroot : 2 * noiseScale n 0 = 512 * Real.sqrt n := by simp [noiseScale]; ring
  calc
    _ ≤ ∑ p : (sampleTree n).Path,
        (sampleTree n).probability c (noiseScale n) 0 p * c ((sampleTree n).position p) :=
      Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (totalLoss_properEndpoint_le hn z Fin.val _)
          ((sampleTree n).probability_pos c _ 0 p).le
    _ ≤ _ := by linarith

theorem expected_drawLoss_le {n : ℕ} (hn : 0 < n) (z : Sample n) (t : ℝ) :
    (∑ d : Draw n, drawWeight z d * empiricalLoss z (drawThreshold hn z d)) ≤
      empiricalLoss z t + 512 / Real.sqrt n := by
  have hM : (0 : ℝ) < cycleSize n := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos.2 hnR
  have he := Real.sq_sqrt hnR.le
  have hdiv : (totalLoss z t + 512 * Real.sqrt n) / n =
      empiricalLoss z t + 512 / Real.sqrt n := by
    unfold empiricalLoss
    field_simp
    nlinarith
  rw [← hdiv]
  rw [Fintype.sum_prod_type]
  simp only [drawWeight, empiricalLoss]
  let b := (totalLoss z t + 512 * Real.sqrt n) / n / cycleSize n
  have hb : (∑ _ : Fin (cycleSize n), b) = (totalLoss z t + 512 * Real.sqrt n) / n := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, b]
    rw [mul_comm, div_mul_cancel₀ _ hM.ne']
  rw [← hb]
  apply Finset.sum_le_sum
  intro s _
  have h := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (shifted_expected_totalLoss hn z t s) hnR.le) hM.le
  unfold b
  convert h using 1
  all_goals try (with_reducible_and_instances rfl)
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

local instance {n : ℕ} : MeasurableSpace (Option (Fin n)) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private theorem measurable_cutAt {n : ℕ} (r : Fin (n + 1)) :
    Measurable (fun z : Sample n => cutAt z Fin.val Fin.val_injective r) := by
  unfold cutAt
  cases h : finSuccEquivLast r with
  | none => exact measurable_const
  | some i =>
    exact (measurable_of_countable Option.some).comp (measurable_sortedRows Fin.val Fin.val_injective i)

private theorem measurable_virtualLoss {n : ℕ} (q : Option (Fin n)) :
    Measurable (fun z : Sample n => virtualLoss z Fin.val q) := by
  unfold virtualLoss
  apply Finset.measurable_sum
  intro i _
  have hb : Measurable (fun z : Sample n => (z i).2) :=
    measurable_snd.comp (show Measurable (fun z : Sample n => z i) from measurable_pi_apply i)
  have hp : Measurable (fun z : Sample n => virtualPredict z Fin.val q i) := by
    cases q with
    | none => exact measurable_const
    | some k =>
      have hk : MeasurableSet {z : Sample n | key (z k) k.val ≤ key (z i) i.val} := by
        convert (measurableSet_key_lt Fin.val i k).compl using 1
        all_goals try (with_reducible_and_instances rfl)
        ext z
        change (key (z k) k.val ≤ key (z i) i.val) ↔ ¬ key (z i) i.val < key (z k) k.val
        exact not_lt.symm
      have hm : Measurable (fun z : Sample n =>
          if key (z k) k.val ≤ key (z i) i.val then true else false) :=
        Measurable.ite hk measurable_const measurable_const
      convert hm using 1
      all_goals try (with_reducible_and_instances rfl)
      funext z
      change decide (key (z k) k.val ≤ key (z i) i.val) = _
      by_cases h : key (z k) k.val ≤ key (z i) i.val <;> simp [h]
  exact Measurable.ite (measurableSet_eq_fun hp hb) measurable_const measurable_const

private theorem measurable_shiftedCost {n : ℕ} (s : Fin (cycleSize n)) (i : ℕ) :
    Measurable (fun z : Sample n => shiftedCost z Fin.val Fin.val_injective s i) :=
  (measurable_from_prod_countable_left
    (f := fun p : Sample n × Option (Fin n) => virtualLoss p.1 Fin.val p.2)
    (fun q => measurable_virtualLoss q)).comp
    (measurable_id.prodMk (measurable_cutAt (shiftedRank n s i)))

private theorem measurable_choice : Measurable choice := by
  change Measurable (fun d : ℝ => if 0 ≤ d then 1 / (2 * (1 + d)) else 1 - 1 / (2 * (1 - d)))
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop) (by fun_prop)

private theorem measurable_treeMinimum {α : Type*} [MeasurableSpace α]
    (c : α → ℕ → ℝ) (hc : ∀ i, Measurable (fun x => c x i)) (t : Tree) :
    Measurable (fun x => t.minimum (c x)) := by
  induction t with
  | leaf i => exact hc i
  | fork l r ihl ihr => exact ihl.min ihr

private theorem measurable_treeProbability {α : Type*} [MeasurableSpace α]
    (c : α → ℕ → ℝ) (hc : ∀ i, Measurable (fun x => c x i)) (scale : ℕ → ℝ)
    (t : Tree) (j : ℕ) (p : t.Path) :
    Measurable (fun x => t.probability (c x) scale j p) := by
  induction t generalizing j with
  | leaf => exact measurable_const
  | fork l r ihl ihr =>
    have hl := measurable_treeMinimum c hc l
    have hr := measurable_treeMinimum c hc r
    change Sum l.Path r.Path at p
    cases p with
    | inl p =>
      exact (measurable_choice.comp ((hl.sub hr).div_const _)).mul (ihl _ p)
    | inr p =>
      exact (measurable_choice.comp ((hr.sub hl).div_const _)).mul (ihr _ p)

theorem measurable_drawWeight {n : ℕ} (d : Draw n) :
    Measurable (fun z => drawWeight z d) :=
  (measurable_treeProbability (fun z => shiftedCost z Fin.val Fin.val_injective d.1)
    (measurable_shiftedCost d.1) _ _ _ _).div_const _

theorem measurable_drawThreshold {n : ℕ} (hn : 0 < n) (d : Draw n) :
    Measurable (fun z => drawThreshold hn z d) :=
  (measurable_from_prod_countable_left
    (f := fun p : Sample n × Option (Fin n) => properEndpoint hn p.1 p.2)
    (fun q => measurable_properEndpoint hn q)).comp
    (measurable_id.prodMk (measurable_cutAt (shiftedRank n d.1 ((sampleTree n).position d.2))))

/-- The actual proper randomized learner. Its random law uses only the
training sample, and every output is a finite real threshold. -/
noncomputable def shiftedTreeLearner {n : ℕ} (hn : 0 < n) : Learner n where
  outcomes := Fintype.card (Draw n)
  threshold z i := drawThreshold hn z ((Fintype.equivFin (Draw n)).symm i)
  weight z i := drawWeight z ((Fintype.equivFin (Draw n)).symm i)
  weight_nonneg z _i := drawWeight_nonneg z _
  weight_sum z := ((Fintype.equivFin (Draw n)).symm.sum_comp (drawWeight z)).trans
    (sum_drawWeight z)
  measurable_threshold _i := measurable_drawThreshold hn _
  measurable_weight _i := measurable_drawWeight _

theorem shiftedTreeLearner_expectedLoss_le {n : ℕ} (hn : 0 < n) (z : Sample n) (t : ℝ) :
    (shiftedTreeLearner hn).expectedLoss z ≤ empiricalLoss z t + 512 / Real.sqrt n := by
  let g := fun d : Draw n => drawWeight z d * empiricalLoss z (drawThreshold hn z d)
  change (∑ i, g ((Fintype.equivFin (Draw n)).symm i)) ≤ _
  rw [(Fintype.equivFin (Draw n)).symm.sum_comp g]
  exact expected_drawLoss_le hn z t

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Alignment.lean =====
section
/-! Rank alignment after deleting entries of a cyclic list. -/


namespace SteinkeZakynthinou

private theorem strictMono_fin_lower {m : ℕ} {f : Fin m → ℕ} (hf : StrictMono f)
    (i : Fin m) : i.val ≤ f i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < m := by omega
    have h := hf (show (⟨k, hk'⟩ : Fin m) < ⟨k + 1, hk⟩ by exact Nat.lt_succ_self _)
    have h' := ih hk'
    change k ≤ f ⟨k, hk'⟩ at h'
    change k + 1 ≤ f ⟨k + 1, hk⟩
    omega

theorem orderEmbedding_bounds {m k : ℕ} (f : Fin m ↪o Fin (m + k)) (i : Fin m) :
    i.val ≤ (f i).val ∧ (f i).val ≤ i.val + k := by
  refine ⟨strictMono_fin_lower (Fin.val_strictMono.comp f.strictMono) i, ?_⟩
  let g := fun j : Fin m => (f j.rev).rev.val
  have hg : StrictMono g := by
    intro a b hab
    exact Fin.val_strictMono (Fin.rev_lt_rev.mpr (f.strictMono (Fin.rev_lt_rev.mpr hab)))
  have h := strictMono_fin_lower hg i.rev
  simp only [g, Fin.rev_rev, Fin.val_rev] at h
  have hi := i.isLt
  have hf := (f i).isLt
  omega

/-- If two sorted sublists omit no common entries in their initial
segments, the initial segments agree. -/
theorem aligned_prefix_eq {α : Type*} [LinearOrder α] {m : ℕ}
    (f g : Fin m → α) (hf : StrictMono f) (hg : StrictMono g) (i : Fin m)
    (hfg : ∀ j ≤ i, f j ∈ Set.range g) (hgf : ∀ j ≤ i, g j ∈ Set.range f) :
    f i = g i := by
  classical
  wlog h : f i ≤ g i generalizing f g
  · exact (this g f hg hf hgf hfg (le_of_not_ge h)).symm
  by_contra hne
  have hlt : f i < g i := lt_of_le_of_ne h hne
  let k : Fin m → Fin m := fun j => if h : j ≤ i then Classical.choose (hfg j h) else i
  have hk {j : Fin m} (hj : j ≤ i) : g (k j) = f j := by
    simp only [k, dif_pos hj]
    exact Classical.choose_spec (hfg j hj)
  have hm : Set.MapsTo k ↑(Finset.Iic i) ↑(Finset.Iio i) := by
    intro j hj
    have hj' : j ≤ i := Finset.mem_Iic.mp hj
    refine Finset.mem_Iio.mpr (hg.lt_iff_lt.mp ?_)
    rw [hk hj']
    exact (hf.monotone hj').trans_lt hlt
  have hi : Set.InjOn k ↑(Finset.Iic i) := by
    intro j hj l hl he
    apply hf.injective
    rw [← hk (Finset.mem_Iic.mp hj), ← hk (Finset.mem_Iic.mp hl), he]
  have hc := Finset.card_le_card_of_injOn k hm hi
  rw [Fin.card_Iic, Fin.card_Iio] at hc
  omega

/-- The same alignment holds for terminal segments. -/
theorem aligned_suffix_eq {α : Type*} [LinearOrder α] {m : ℕ}
    (f g : Fin m → α) (hf : StrictMono f) (hg : StrictMono g) (i : Fin m)
    (hfg : ∀ j ≥ i, f j ∈ Set.range g) (hgf : ∀ j ≥ i, g j ∈ Set.range f) :
    f i = g i := by
  let f' : Fin m → αᵒᵈ := fun j => OrderDual.toDual (f j.rev)
  let g' : Fin m → αᵒᵈ := fun j => OrderDual.toDual (g j.rev)
  have hf' : StrictMono f' := by
    intro a b hab
    exact hf (Fin.rev_lt_rev.mpr hab)
  have hg' : StrictMono g' := by
    intro a b hab
    exact hg (Fin.rev_lt_rev.mpr hab)
  have he := @aligned_prefix_eq αᵒᵈ _ m f' g' hf' hg'
    i.rev (fun j hj => by
      obtain ⟨k, hk⟩ := hfg j.rev (by simpa using (Fin.rev_le_rev.mpr hj))
      exact ⟨k.rev, by simpa [g', f'] using hk⟩)
    (fun j hj => by
      obtain ⟨k, hk⟩ := hgf j.rev (by simpa using (Fin.rev_le_rev.mpr hj))
      exact ⟨k.rev, by simpa [g', f'] using hk⟩)
  simpa [f', g'] using he

theorem fin_val_sub {n : ℕ} (a b : Fin n) :
    (a - b).val = if b ≤ a then a.val - b.val else a.val + n - b.val := by
  change (n - b.val + a.val) % n = _
  have ha := a.isLt
  have hb := b.isLt
  split_ifs with h
  · change b.val ≤ a.val at h
    have he : n - b.val + a.val = (a.val - b.val) + n := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · change ¬ b.val ≤ a.val at h
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Subtract the anchor after embedding the rotated rank. This is the
order embedding between the lists when both start at that anchor. -/
def anchoredEmbedding {m M : ℕ} [NeZero m] [NeZero M] (f : Fin m ↪o Fin M)
    (anchor : Fin m) : Fin m ↪o Fin M :=
  OrderEmbedding.ofStrictMono (fun i => f (anchor + i) - f anchor) (by
    intro a b hab
    let x := anchor + a
    let y := anchor + b
    have hx := Fin.val_add_eq_ite anchor a
    have hy := Fin.val_add_eq_ite anchor b
    change x.val = _ at hx
    change y.val = _ at hy
    have ha := a.isLt
    have hb := b.isLt
    have hanc := anchor.isLt
    have hxy (h : x.val < y.val) : (f x).val < (f y).val := f.strictMono h
    have hxa (h : x.val < anchor.val) : (f x).val < (f anchor).val := f.strictMono h
    have hya (h : y.val < anchor.val) : (f y).val < (f anchor).val := f.strictMono h
    have hax (h : anchor.val ≤ x.val) : (f anchor).val ≤ (f x).val := f.monotone h
    have hay (h : anchor.val ≤ y.val) : (f anchor).val ≤ (f y).val := f.monotone h
    have hxM := (f x).isLt
    have hyM := (f y).isLt
    have hAM := (f anchor).isLt
    change a.val < b.val at hab
    change (f x - f anchor).val < (f y - f anchor).val
    rw [fin_val_sub, fin_val_sub]
    split_ifs at hx hy with h₀ h₁ h₂
    all_goals
      split_ifs with h₃ h₄ h₅
      all_goals
        try have := hxy (by omega)
        try have := hxa (by omega)
        try have := hya (by omega)
        try have := hax (by omega)
        try have := hay (by omega)
        omega)

theorem anchoredEmbedding_apply {m M : ℕ} [NeZero m] [NeZero M] (f : Fin m ↪o Fin M)
    (anchor i : Fin m) :
    anchoredEmbedding f anchor i = f (anchor + i) - f anchor := rfl

/-- Translating the same path interval in two deleted views aligns its
entries whenever both intervals contain only common entries. -/
theorem aligned_interval_eq {m : ℕ} [NeZero m] {α : Type*} [LinearOrder α]
    (f g : Fin m → α) (hf : StrictMono f) (hg : StrictMono g)
    (l p u : Fin m) (hl : l ≤ p) (hu : p ≤ u)
    (hfg : ∀ i, l ≤ i → i ≤ u → f (i - p) ∈ Set.range g)
    (hgf : ∀ i, l ≤ i → i ≤ u → g (i - p) ∈ Set.range f)
    (i : Fin m) (hli : l ≤ i) (hiu : i ≤ u) :
    f (i - p) = g (i - p) := by
  have window (j : Fin m) (hj : (p ≤ i ∧ j ≤ i - p) ∨ (i < p ∧ i - p ≤ j)) :
      l ≤ j + p ∧ j + p ≤ u := by
    have hpos := (j + p).isLt
    have hp := p.isLt
    have hi := i.isLt
    have hj' := j.isLt
    have hadd := Fin.val_add_eq_ite j p
    have hsub := fin_val_sub i p
    change l.val ≤ p.val at hl
    change p.val ≤ u.val at hu
    change l.val ≤ i.val at hli
    change i.val ≤ u.val at hiu
    change l.val ≤ (j + p).val ∧ (j + p).val ≤ u.val
    rcases hj with ⟨h, h₁⟩ | ⟨h, h₁⟩
    · rw [if_pos h] at hsub
      change p.val ≤ i.val at h
      change j.val ≤ (i - p).val at h₁
      rw [if_neg (by omega)] at hadd
      omega
    · rw [if_neg (not_le.mpr h)] at hsub
      change i.val < p.val at h
      change (i - p).val ≤ j.val at h₁
      rw [if_pos (by omega)] at hadd
      omega
  by_cases h : p ≤ i
  · apply aligned_prefix_eq f g hf hg
    · intro j hj
      have hwin := window j (Or.inl ⟨h, hj⟩)
      simpa only [add_sub_cancel_right] using hfg (j + p) hwin.1 hwin.2
    · intro j hj
      have hwin := window j (Or.inl ⟨h, hj⟩)
      simpa only [add_sub_cancel_right] using hgf (j + p) hwin.1 hwin.2
  · apply aligned_suffix_eq f g hf hg
    · intro j hj
      have hwin := window j (Or.inr ⟨lt_of_not_ge h, hj⟩)
      simpa only [add_sub_cancel_right] using hfg (j + p) hwin.1 hwin.2
    · intro j hj
      have hwin := window j (Or.inr ⟨lt_of_not_ge h, hj⟩)
      simpa only [add_sub_cancel_right] using hgf (j + p) hwin.1 hwin.2

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Fold.lean =====
section
/-! Position and orientation of canonical cuts in the folded cycle. -/


namespace SteinkeZakynthinou

def orientation (n : ℕ) (p : Fin (cycleSize n)) : Bool := decide (n + 1 ≤ p.val)

def unfoldRank (n : ℕ) (r : Fin (n + 1)) (b : Bool) : Fin (cycleSize n) :=
  if b then ⟨cycleSize n - 1 - r.val, by
    have h := cycleSize_pos n
    omega⟩ else ⟨r.val, by
    have h := r.isLt
    change r.val < 2 * n + 1 + 1
    omega⟩

theorem foldRank_unfoldRank (n : ℕ) (r : Fin (n + 1)) (b : Bool) :
    foldRank n (unfoldRank n r b) = r := by
  have hr := r.isLt
  apply Fin.ext
  cases b
  · simp [unfoldRank, foldRank, hr]
  · have h : ¬ cycleSize n - 1 - r.val < n + 1 := by simp only [cycleSize]; omega
    simp only [unfoldRank, ite_true, foldRank, dif_neg h]
    simp only [cycleSize]
    omega

theorem orientation_unfoldRank (n : ℕ) (r : Fin (n + 1)) (b : Bool) :
    orientation n (unfoldRank n r b) = b := by
  have hr := r.isLt
  cases b
  · simp [orientation, unfoldRank, not_le.mpr hr]
  · have h : n + 1 ≤ cycleSize n - 1 - r.val := by simp only [cycleSize]; omega
    change decide (n + 1 ≤ cycleSize n - 1 - r.val) = true
    exact decide_eq_true h

theorem unfoldRank_foldRank (n : ℕ) (p : Fin (cycleSize n)) :
    unfoldRank n (foldRank n p) (orientation n p) = p := by
  have hp := p.isLt
  apply Fin.ext
  unfold unfoldRank orientation foldRank
  by_cases h : p.val < n + 1
  · simp [h, not_le.mpr h]
  · have hp' : n + 1 ≤ p.val := Nat.le_of_not_lt h
    simp only [dif_neg h, hp', decide_true, ite_true, Fin.val_mk, cycleSize] at *
    omega

/-- An ordered inclusion of the original cuts induces an ordered
inclusion of the folded lists, preserving the orientation. -/
def foldedEmbedding {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) :
    Fin (cycleSize n) ↪o Fin (cycleSize m) :=
  OrderEmbedding.ofStrictMono (fun p => unfoldRank m (f (foldRank n p)) (orientation n p)) (by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    change a.val < b.val at hab
    by_cases hb' : b.val < n + 1
    · have ha' : a.val < n + 1 := hab.trans hb'
      have h := f.strictMono (show (⟨a.val, ha'⟩ : Fin (n + 1)) < ⟨b.val, hb'⟩ from hab)
      simpa [unfoldRank, foldRank, orientation, ha', hb', not_le.mpr ha', not_le.mpr hb'] using h
    · by_cases ha' : a.val < n + 1
      · have haM := (f (foldRank n a)).isLt
        have hbM := (f (foldRank n b)).isLt
        change (unfoldRank m (f (foldRank n a)) (orientation n a)).val <
          (unfoldRank m (f (foldRank n b)) (orientation n b)).val
        simp only [orientation, not_le.mpr ha', not_lt.mp hb', decide_false, decide_true,
          unfoldRank, Bool.false_eq_true, ite_false, ite_true, Fin.val_mk, cycleSize]
        omega
      · have hrev : (foldRank n b).val < (foldRank n a).val := by
          simp only [foldRank, dif_neg hb', dif_neg ha', Fin.val_mk]
          omega
        have h := f.strictMono hrev
        change (f (foldRank n b)).val < (f (foldRank n a)).val at h
        have haM := (f (foldRank n a)).isLt
        have hbM := (f (foldRank n b)).isLt
        change (unfoldRank m (f (foldRank n a)) (orientation n a)).val <
          (unfoldRank m (f (foldRank n b)) (orientation n b)).val
        simp only [orientation, not_lt.mp ha', not_lt.mp hb', decide_true, unfoldRank,
          ite_true, Fin.val_mk, cycleSize]
        omega)

theorem foldRank_foldedEmbedding {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1))
    (a : Fin (cycleSize n)) :
    foldRank m (foldedEmbedding f a) = f (foldRank n a) :=
  foldRank_unfoldRank _ _ _

theorem orientation_foldedEmbedding {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1))
    (a : Fin (cycleSize n)) :
    orientation m (foldedEmbedding f a) = orientation n a :=
  orientation_unfoldRank _ _ _

theorem mem_range_foldedEmbedding {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1))
    (a : Fin (cycleSize m)) :
    a ∈ Set.range (foldedEmbedding f) ↔ foldRank m a ∈ Set.range f := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨foldRank n b, foldRank_foldedEmbedding f b |>.symm⟩
  · rintro ⟨r, hr⟩
    use unfoldRank n r (orientation m a)
    unfold foldedEmbedding
    change unfoldRank m (f (foldRank n (unfoldRank n r (orientation m a))))
        (orientation n (unfoldRank n r (orientation m a))) = a
    rw [foldRank_unfoldRank, orientation_unfoldRank, hr, unfoldRank_foldRank]

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/RankLoss.lean =====
section
/-! Binary loss along the folded cycle and its single-observation changes. -/


open scoped BigOperators

namespace SteinkeZakynthinou

noncomputable def rankError {n : ℕ} (label : Bool) (i : Fin n) (r : Fin (n + 1)) : ℝ :=
  if (decide (r.val ≤ i.val) : Bool) = label then 0 else 1

noncomputable def rankLoss {n : ℕ} (label : Fin n → Bool) (r : Fin (n + 1)) : ℝ :=
  ∑ i, rankError (label i) i r

theorem virtualLoss_cutAt_eq_rankLoss {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (ht : Function.Injective tag) (r : Fin (n + 1)) :
    virtualLoss z tag (cutAt z tag ht r) =
      rankLoss (fun j => (z (sortedRows z tag ht j)).2) r := by
  let e := sortedRows z tag ht
  let f := fun k => key (z (e k)) (tag (e k))
  have hmono : StrictMono f := sortedRows_strictMono z tag ht
  unfold virtualLoss rankLoss
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  refine Fin.lastCases ?_ (fun j => ?_) r
  · have hi := i.isLt
    simp [cutAt, virtualPredict, rankError, Nat.not_le.mpr hi, e]
  · have he : key (z (e j)) (tag (e j)) ≤ key (z (e i)) (tag (e i)) ↔ j.val ≤ i.val :=
      hmono.le_iff_le
    simp [cutAt, virtualPredict, rankError, e, (show _ from he)]

theorem foldRank_next_close (n : ℕ) (j : Fin (cycleSize n)) :
    (foldRank n (j + 1)).val ≤ (foldRank n j).val + 1 ∧
      (foldRank n j).val ≤ (foldRank n (j + 1)).val + 1 := by
  unfold foldRank
  have hj := j.isLt
  have h1 : (1 : Fin (cycleSize n)).val = 1 := by
    change 1 % cycleSize n = 1
    exact Nat.mod_eq_of_lt (by change 1 < 2 * n + 1 + 1; omega)
  have hnext := Fin.val_add_eq_ite j (1 : Fin (cycleSize n))
  rw [h1] at hnext
  simp only [cycleSize] at hj hnext ⊢
  split_ifs at hnext ⊢
  all_goals
    simp only [cycleSize] at *
    omega

theorem rankError_eq_of_no_crossing {n : ℕ} (label : Bool)
    (i : Fin n) (r s : Fin (n + 1))
    (h₀ : r.val ≤ s.val + 1) (h₁ : s.val ≤ r.val + 1)
    (hr : r.val ≠ i.val) (hs : s.val ≠ i.val) :
    rankError label i r = rankError label i s := by
  have h : r.val ≤ i.val ↔ s.val ≤ i.val := by omega
  simp [rankError, h]

theorem abs_rankLoss_sub_le_of_close {n : ℕ} (label : Fin n → Bool)
    (r s : Fin (n + 1)) (h₀ : r.val ≤ s.val + 1) (h₁ : s.val ≤ r.val + 1) :
    |rankLoss label r - rankLoss label s| ≤ 1 := by
  wlog h : r.val ≤ s.val generalizing r s
  · rw [abs_sub_comm]
    exact this s r h₁ h₀ (by omega)
  by_cases hre : r = s
  · simp [hre]
  have hne : r.val ≠ s.val := fun he => hre (Fin.ext he)
  have h' : s.val = r.val + 1 := by omega
  have hs := s.isLt
  let i : Fin n := ⟨r.val, by omega⟩
  have hsingle (k : Fin n) (hk : k ≠ i) : rankError (label k) k r - rankError (label k) k s = 0 := by
    have hne' : k.val ≠ r.val := fun h => hk (Fin.ext h)
    have hiff : r.val ≤ k.val ↔ s.val ≤ k.val := by omega
    simp [rankError, hiff]
  unfold rankLoss
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · unfold rankError
    split_ifs <;> norm_num
  · intro k _ hk
    exact hsingle k hk
  · simp

/-- Consecutive positions on the cycle differ in total loss by at most one,
including the circular boundary and the two copies of the last cut. -/
theorem abs_foldRank_loss_next_le {n : ℕ} (label : Fin n → Bool)
    (j : Fin (cycleSize n)) :
    |rankLoss label (foldRank n (j + 1)) - rankLoss label (foldRank n j)| ≤ 1 :=
  abs_rankLoss_sub_le_of_close _ _ _ (foldRank_next_close _ _).1 (foldRank_next_close _ _).2

theorem foldRank_error_next_eq_of_no_crossing {n : ℕ} (label : Bool)
    (i : Fin n) (j : Fin (cycleSize n))
    (h₀ : (foldRank n j).val ≠ i.val) (h₁ : (foldRank n (j + 1)).val ≠ i.val) :
    rankError label i (foldRank n (j + 1)) = rankError label i (foldRank n j) :=
  rankError_eq_of_no_crossing _ _ _ _ (foldRank_next_close _ _).1
    (foldRank_next_close _ _).2 h₁ h₀

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Inclusion.lean =====
section
/-! How a selected sequence of tagged cuts sits inside a larger sample. -/


open scoped BigOperators

namespace SteinkeZakynthinou

noncomputable def orderedCutKey {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (ht : Function.Injective tag) (r : Fin (n + 1)) : WithTop Key :=
  match cutAt z tag ht r with
  | none => ⊤
  | some i => ↑(key (z i) (tag i))

theorem orderedCutKey_castSucc {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (ht : Function.Injective tag) (r : Fin n) :
    orderedCutKey z tag ht (Fin.castSucc r) =
      (key (z (sortedRows z tag ht r)) (tag (sortedRows z tag ht r)) : WithTop Key) := by
  simp [orderedCutKey, cutAt]

theorem orderedCutKey_last {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (ht : Function.Injective tag) :
    orderedCutKey z tag ht (Fin.last n) = ⊤ := by
  simp [orderedCutKey, cutAt]

theorem orderedCutKey_strictMono {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (ht : Function.Injective tag) :
    StrictMono (orderedCutKey z tag ht) := by
  intro a b hab
  refine Fin.lastCases ?_ (fun i => ?_) a hab
  · intro h
    exact False.elim ((not_lt.mpr (Fin.le_last b)) h)
  · clear hab a
    refine Fin.lastCases ?_ (fun j => ?_) b
    · intro _
      simp [orderedCutKey_castSucc, orderedCutKey_last]
    · intro h
      rw [orderedCutKey_castSucc, orderedCutKey_castSucc, WithTop.coe_lt_coe]
      exact sortedRows_strictMono z tag ht (Fin.castSucc_lt_castSucc_iff.mp h)

structure IncludedSample {n m : ℕ} (z : Sample n) (u : Sample m)
    (tag : Fin n → ℕ) (utag : Fin m → ℕ) where
  rows : Fin n ↪ Fin m
  obs_eq : ∀ i, u (rows i) = z i
  tag_eq : ∀ i, utag (rows i) = tag i

namespace IncludedSample

variable {n m : ℕ} {z : Sample n} {u : Sample m} {tag : Fin n → ℕ} {utag : Fin m → ℕ}

theorem key_eq (inc : IncludedSample z u tag utag) (i : Fin n) :
    key (u (inc.rows i)) (utag (inc.rows i)) = key (z i) (tag i) := by
  rw [inc.obs_eq i, inc.tag_eq i]

noncomputable def ordinal (inc : IncludedSample z u tag utag) (ht : Function.Injective tag)
    (hu : Function.Injective utag) (r : Fin (n + 1)) : Fin (m + 1) :=
  match cutAt z tag ht r with
  | none => Fin.last m
  | some i => Fin.castSucc ((sortedRows u utag hu).symm (inc.rows i))

theorem ordinal_castSucc (inc : IncludedSample z u tag utag) (ht : Function.Injective tag)
    (hu : Function.Injective utag) (r : Fin n) :
    inc.ordinal ht hu (Fin.castSucc r) =
      Fin.castSucc ((sortedRows u utag hu).symm (inc.rows (sortedRows z tag ht r))) := by
  simp [ordinal, cutAt]

theorem orderedCutKey_ordinal (inc : IncludedSample z u tag utag)
    (ht : Function.Injective tag) (hu : Function.Injective utag) (r : Fin (n + 1)) :
    orderedCutKey u utag hu (inc.ordinal ht hu r) = orderedCutKey z tag ht r := by
  refine Fin.lastCases ?_ (fun r => ?_) r
  · simp [ordinal, cutAt, orderedCutKey_last]
  · rw [ordinal_castSucc, orderedCutKey_castSucc, orderedCutKey_castSucc,
      Equiv.apply_symm_apply, inc.key_eq]

noncomputable def cutEmbedding (inc : IncludedSample z u tag utag)
    (ht : Function.Injective tag) (hu : Function.Injective utag) :
    Fin (n + 1) ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono (inc.ordinal ht hu) (by
    intro a b hab
    apply (orderedCutKey_strictMono u utag hu).lt_iff_lt.mp
    rw [inc.orderedCutKey_ordinal ht hu, inc.orderedCutKey_ordinal ht hu]
    exact orderedCutKey_strictMono z tag ht hab)

theorem cutEmbedding_last (inc : IncludedSample z u tag utag)
    (ht : Function.Injective tag) (hu : Function.Injective utag) :
    inc.cutEmbedding ht hu (Fin.last n) = Fin.last m := by
  change inc.ordinal ht hu (Fin.last n) = _
  simp [ordinal, cutAt]

theorem cutAt_cutEmbedding (inc : IncludedSample z u tag utag)
    (ht : Function.Injective tag) (hu : Function.Injective utag) (r : Fin (n + 1)) :
    cutAt u utag hu (inc.cutEmbedding ht hu r) = (cutAt z tag ht r).map inc.rows := by
  refine Fin.lastCases ?_ (fun k => ?_) r
  · rw [inc.cutEmbedding_last]
    simp [cutAt]
  · change cutAt u utag hu (inc.ordinal ht hu (Fin.castSucc k)) = _
    rw [inc.ordinal_castSucc]
    simp [cutAt]

theorem mem_range_cutEmbedding (inc : IncludedSample z u tag utag)
    (ht : Function.Injective tag) (hu : Function.Injective utag) (r : Fin (m + 1)) :
    r ∈ Set.range (inc.cutEmbedding ht hu) ↔
      ∀ i, cutAt u utag hu r = some i → i ∈ Set.range inc.rows := by
  refine Fin.lastCases ?_ (fun j => ?_) r
  · simp [cutAt, Set.mem_range]
    exact ⟨Fin.last n, inc.cutEmbedding_last ht hu⟩
  · simp only [cutAt, finSuccEquivLast_castSucc, Option.map_some, Option.some.injEq, forall_eq']
    constructor
    · rintro ⟨q, hq⟩
      refine Fin.lastCases ?_ (fun k => ?_) q hq
      · intro h
        rw [inc.cutEmbedding_last] at h
        exact False.elim (Fin.castSucc_ne_last j h.symm)
      · intro h
        change inc.ordinal ht hu (Fin.castSucc k) = _ at h
        rw [inc.ordinal_castSucc] at h
        use sortedRows z tag ht k
        simpa using congrArg (sortedRows u utag hu) (Fin.castSucc_injective _ h)
    · rintro ⟨i, hi⟩
      use Fin.castSucc ((sortedRows z tag ht).symm i)
      change inc.ordinal ht hu _ = _
      rw [inc.ordinal_castSucc, Equiv.apply_symm_apply, hi, Equiv.symm_apply_apply]

end IncludedSample

noncomputable def taggedError (cut : WithTop Key) (z : Observation) (tag : ℕ) : ℝ :=
  if (decide (cut ≤ (key z tag : WithTop Key)) : Bool) = z.2 then 0 else 1

theorem taggedError_mem_Icc (cut : WithTop Key) (z : Observation) (tag : ℕ) :
    taggedError cut z tag ∈ Set.Icc (0 : ℝ) 1 := by
  unfold taggedError
  split <;> norm_num

theorem virtualLoss_eq_sum_taggedError {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (ht : Function.Injective tag) (r : Fin (n + 1)) :
    virtualLoss z tag (cutAt z tag ht r) =
      ∑ i, taggedError (orderedCutKey z tag ht r) (z i) (tag i) := by
  unfold virtualLoss
  apply Finset.sum_congr rfl
  intro i _
  cases h : cutAt z tag ht r
  · simp [orderedCutKey, virtualPredict, taggedError, h]
  · simp [orderedCutKey, virtualPredict, taggedError, h]
    rfl

/-- Adding one row adds exactly the binary loss of that row at each shared cut. -/
theorem IncludedSample.loss_eq_union_sub {n : ℕ} {z : Sample n} {u : Sample (n + 1)}
    {tag : Fin n → ℕ} {utag : Fin (n + 1) → ℕ}
    (inc : IncludedSample z u tag utag) (ht : Function.Injective tag) (hu : Function.Injective utag)
    (i : Fin (n + 1)) (hi : i ∉ Set.range inc.rows) (r : Fin (n + 1)) :
    virtualLoss z tag (cutAt z tag ht r) =
      virtualLoss u utag (cutAt u utag hu (inc.cutEmbedding ht hu r)) -
        taggedError (orderedCutKey z tag ht r) (u i) (utag i) := by
  classical
  have hset : Finset.univ.map inc.rows = Finset.univ.erase i := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hj
      exact Finset.mem_erase.mpr ⟨fun he => hi ⟨k, hk.trans he⟩, Finset.mem_univ _⟩
    · simp
  rw [virtualLoss_eq_sum_taggedError, virtualLoss_eq_sum_taggedError]
  change _ = (∑ j, taggedError (orderedCutKey u utag hu (inc.ordinal ht hu r))
    (u j) (utag j)) - _
  rw [inc.orderedCutKey_ordinal ht hu]
  let f := fun j => taggedError (orderedCutKey z tag ht r) (u j) (utag j)
  have he : (∑ k, taggedError (orderedCutKey z tag ht r) (z k) (tag k)) =
      ∑ j ∈ Finset.univ.erase i, f j := by
    rw [← hset, Finset.sum_map]
    simp [f, inc.obs_eq, inc.tag_eq]
  rw [he, Finset.sum_erase_eq_sub (Finset.mem_univ i)]

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Adjacency.lean =====
section
/-! The two choices at a row embed in their common augmented sample. -/


open scoped BigOperators

namespace SteinkeZakynthinou

abbrev Slot (n : ℕ) := Fin n × Bool

def slotTag {n : ℕ} (x : Slot n) : ℕ := 2 * x.1.val + x.2.toNat

theorem slotTag_injective {n : ℕ} : Function.Injective (slotTag (n := n)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp only [slotTag, Bool.toNat_false, Bool.toNat_true, add_zero] at h
  · congr 1
    exact Fin.ext (by omega)
  · omega
  · omega
  · congr 1
    exact Fin.ext (by omega)

def selectedSlot {n : ℕ} (s : Selector n) (i : Fin n) : Slot n := (i, s i)

def selectedTag {n : ℕ} (s : Selector n) (i : Fin n) : ℕ := slotTag (selectedSlot s i)

theorem selectedTag_injective {n : ℕ} (s : Selector n) : Function.Injective (selectedTag s) :=
  fun _ _ h => congrArg Prod.fst (slotTag_injective h)

theorem selectedTag_lt_iff {n : ℕ} (s : Selector n) (i j : Fin n) :
    selectedTag s i < selectedTag s j ↔ i.val < j.val := by
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · cases h₁ : s i <;> cases h₂ : s j <;>
      simp only [selectedTag, selectedSlot, slotTag, h₁, h₂, Bool.toNat_false, Bool.toNat_true] <;>
      omega
  · have h : i = j := Fin.ext hij
    simp [h]
  · cases h₁ : s i <;> cases h₂ : s j <;>
      simp only [selectedTag, selectedSlot, slotTag, h₁, h₂, Bool.toNat_false, Bool.toNat_true] <;>
      omega

theorem sortedRows_selectedTag_eq {n : ℕ} (z : Sample n) (s : Selector n) :
    sortedRows z (selectedTag s) (selectedTag_injective s) = sortedRows z Fin.val Fin.val_injective := by
  apply Equiv.ext
  intro r
  have h := (sortedRows_eq_iff z Fin.val Fin.val_injective r _).mp rfl
  apply (sortedRows_eq_iff z (selectedTag s) (selectedTag_injective s) r _).mpr
  simpa only [key, Prod.Lex.toLex_lt_toLex, selectedTag_lt_iff] using h

theorem shiftedCost_selectedTag_eq {n : ℕ} (z : Sample n) (s : Selector n)
    (θ : Fin (cycleSize n)) :
    shiftedCost z (selectedTag s) (selectedTag_injective s) θ =
      shiftedCost z Fin.val Fin.val_injective θ := by
  funext j
  rw [shiftedCost, shiftedCost, virtualLoss_cutAt_eq_rankLoss, virtualLoss_cutAt_eq_rankLoss,
    sortedRows_selectedTag_eq]

def slotObservation {n : ℕ} (T : Pool n) (x : Slot n) : Observation := T x.1 x.2

def unionSlot {n : ℕ} (s : Selector n) (i : Fin n) : Fin (n + 1) → Slot n :=
  Fin.lastCases (i, true) (selectedSlot (Function.update s i false))

theorem unionSlot_castSucc {n : ℕ} (s : Selector n) (i j : Fin n) :
    unionSlot s i (Fin.castSucc j) = selectedSlot (Function.update s i false) j := by
  simp [unionSlot]

theorem unionSlot_last {n : ℕ} (s : Selector n) (i : Fin n) :
    unionSlot s i (Fin.last n) = (i, true) := by
  simp [unionSlot]

theorem unionSlot_injective {n : ℕ} (s : Selector n) (i : Fin n) :
    Function.Injective (unionSlot s i) := by
  intro a b h
  refine Fin.lastCases ?_ (fun j => ?_) a h
  · refine Fin.lastCases ?_ (fun k => ?_) b
    · intro _
      rfl
    · rw [unionSlot_castSucc, unionSlot_last, selectedSlot, Prod.mk.injEq]
      rintro ⟨rfl, hc⟩
      simp [Function.update] at hc
  · refine Fin.lastCases ?_ (fun k => ?_) b
    · rw [unionSlot_castSucc, unionSlot_last, selectedSlot, Prod.mk.injEq]
      rintro ⟨rfl, hc⟩
      simp [Function.update] at hc
    · rw [unionSlot_castSucc, unionSlot_castSucc, selectedSlot, selectedSlot, Prod.mk.injEq]
      intro h
      rw [h.1]

def replacementRow {n : ℕ} (i : Fin n) (b : Bool) (j : Fin n) : Fin (n + 1) :=
  if b ∧ j = i then Fin.last n else Fin.castSucc j

theorem replacementRow_injective {n : ℕ} (i : Fin n) (b : Bool) :
    Function.Injective (replacementRow i b) := by
  intro a c h
  cases b <;> by_cases ha : a = i <;> by_cases hc : c = i <;>
    simp_all [replacementRow, Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last _)]

theorem unionSlot_replacementRow {n : ℕ} (s : Selector n) (i : Fin n) (b : Bool) (j : Fin n) :
    unionSlot s i (replacementRow i b j) = selectedSlot (Function.update s i b) j := by
  cases b <;> by_cases h : j = i <;>
    simp [replacementRow, unionSlot_castSucc, unionSlot_last, selectedSlot, Function.update, h]

def omittedRow {n : ℕ} (i : Fin n) (b : Bool) : Fin (n + 1) :=
  if b then Fin.castSucc i else Fin.last n

theorem omittedRow_not_mem {n : ℕ} (i : Fin n) (b : Bool) :
    omittedRow i b ∉ Set.range (replacementRow i b) := by
  rintro ⟨j,hj⟩
  cases b <;> by_cases h : j = i <;>
    simp_all [omittedRow, replacementRow, Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last _)]

def unionSample {n : ℕ} (T : Pool n) (s : Selector n) (i : Fin n) : Sample (n + 1) :=
  slotObservation T ∘ unionSlot s i

def unionTag {n : ℕ} (s : Selector n) (i : Fin n) : Fin (n + 1) → ℕ :=
  slotTag ∘ unionSlot s i

theorem unionTag_injective {n : ℕ} (s : Selector n) (i : Fin n) :
    Function.Injective (unionTag s i) := slotTag_injective.comp (unionSlot_injective s i)

def branchInclusion {n : ℕ} (T : Pool n) (s : Selector n) (i : Fin n) (b : Bool) :
    IncludedSample (select T (Function.update s i b)) (unionSample T s i)
      (selectedTag (Function.update s i b)) (unionTag s i) where
  rows := ⟨replacementRow i b, replacementRow_injective i b⟩
  obs_eq j := congrArg (slotObservation T) (unionSlot_replacementRow s i b j)
  tag_eq j := congrArg slotTag (unionSlot_replacementRow s i b j)

theorem mem_range_other_of_ne {n : ℕ} (i j : Fin n) (h : j ≠ i) (b : Bool) :
    replacementRow i b j ∈ Set.range (replacementRow i (!b)) := by
  use j
  simp [replacementRow, h]

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Information.lean =====
section
/-! Finite relative entropy estimates used for the paired selector. -/


open scoped BigOperators

namespace SteinkeZakynthinou

noncomputable def relativeTerm (p q : ℝ) : ℝ :=
  q * InformationTheory.klFun (p / q)

theorem relativeTerm_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ relativeTerm p q :=
  mul_nonneg hq (InformationTheory.klFun_nonneg (div_nonneg hp hq))

theorem relativeTerm_eq {p q : ℝ} (h : q = 0 → p = 0) :
    relativeTerm p q = p * Real.log (p / q) + q - p := by
  by_cases hq : q = 0
  · simp [hq, h hq, relativeTerm]
  · rw [relativeTerm, InformationTheory.klFun_apply]
    field_simp

theorem relativeTerm_scale (a p q : ℝ) :
    relativeTerm (a * p) (a * q) = a * relativeTerm p q := by
  by_cases ha : a = 0
  · simp [ha, relativeTerm]
  · unfold relativeTerm
    rw [mul_div_mul_left _ _ ha, mul_assoc]

/-- Scalar log-sum inequality in homogeneous form, including zero masses. -/
theorem relativeTerm_add_le {p q r s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hpq : q = 0 → p = 0) (hrs : s = 0 → r = 0) :
    relativeTerm (p + r) (q + s) ≤ relativeTerm p q + relativeTerm r s := by
  rcases hq.eq_or_lt with hq | hq
  · simp [← hq, hpq hq.symm, relativeTerm]
  rcases hs.eq_or_lt with hs | hs
  · simp [← hs, hrs hs.symm, relativeTerm]
  have ht : 0 < q + s := add_pos hq hs
  have hab : q / (q + s) + s / (q + s) = 1 := by
    rw [← add_div, div_self ht.ne']
  have hv := InformationTheory.convexOn_klFun.2
    (show p / q ∈ Set.Ici (0 : ℝ) by exact div_nonneg hp hq.le)
    (show r / s ∈ Set.Ici (0 : ℝ) by exact div_nonneg hr hs.le)
    (div_nonneg hq.le ht.le) (div_nonneg hs.le ht.le) hab
  simp only [smul_eq_mul] at hv
  have he : q / (q + s) * (p / q) + s / (q + s) * (r / s) =
      (p + r) / (q + s) := by
    field_simp
  rw [he] at hv
  have hw := mul_le_mul_of_nonneg_left hv ht.le
  unfold relativeTerm
  convert hw using 1
  all_goals try (with_reducible_and_instances rfl)
  rw [mul_add]
  congr 1
  · rw [← mul_assoc, mul_comm (q + s) (q / (q+s)), div_mul_cancel₀ _ ht.ne']
  · rw [← mul_assoc, mul_comm (q + s) (s / (q+s)), div_mul_cancel₀ _ ht.ne']

theorem relativeTerm_sum_le {α : Type*} (u : Finset α) (p q : α → ℝ)
    (hp : ∀ i ∈ u, 0 ≤ p i) (hq : ∀ i ∈ u, 0 ≤ q i)
    (h : ∀ i ∈ u, q i = 0 → p i = 0) :
    relativeTerm (∑ i ∈ u, p i) (∑ i ∈ u, q i) ≤
      ∑ i ∈ u, relativeTerm (p i) (q i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [relativeTerm]
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hi := Finset.mem_insert_self a u
    have hu {i : α} (hi : i ∈ u) : i ∈ insert a u := Finset.mem_insert_of_mem hi
    have hqu : 0 ≤ ∑ i ∈ u, q i := Finset.sum_nonneg fun i hi => hq i (hu hi)
    have hpu : 0 ≤ ∑ i ∈ u, p i := Finset.sum_nonneg fun i hi => hp i (hu hi)
    have hz (he : ∑ i ∈ u, q i = 0) : ∑ i ∈ u, p i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact h i (hu hi) ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j hj => hq j (hu hj))).mp he i hi)
    exact (relativeTerm_add_le (hp a hi) (hq a hi) hpu hqu (h a hi) hz).trans
      (add_le_add_right (ih (fun i hi => hp i (hu hi)) (fun i hi => hq i (hu hi))
        (fun i hi => h i (hu hi))) _)

/-- A single output's contribution to the equal-mixture Jensen–Shannon divergence. -/
noncomputable def jsTerm (p q : ℝ) : ℝ :=
  (relativeTerm p ((p + q) / 2) + relativeTerm q ((p + q) / 2)) / 2

theorem jsTerm_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ jsTerm p q :=
  div_nonneg (add_nonneg (relativeTerm_nonneg hp (by positivity))
    (relativeTerm_nonneg hq (by positivity))) (by norm_num)

theorem jsTerm_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    jsTerm p q = (p * Real.log (p / ((p + q) / 2)) +
      q * Real.log (q / ((p + q) / 2))) / 2 := by
  rw [jsTerm, relativeTerm_eq (by intro h; linarith), relativeTerm_eq (by intro h; linarith)]
  ring

theorem jsTerm_zero_right {p : ℝ} (hp : 0 ≤ p) :
    jsTerm p 0 = p * Real.log 2 / 2 := by
  rcases hp.eq_or_lt with hp | hp
  · simp [← hp, jsTerm, relativeTerm]
  rw [jsTerm_eq hp.le le_rfl, add_zero, zero_mul, add_zero]
  have he : p / (p / 2) = 2 := by field_simp
  rw [he]

theorem jsTerm_comm (p q : ℝ) : jsTerm p q = jsTerm q p := by
  unfold jsTerm
  rw [add_comm p q, add_comm (relativeTerm p _)]

/-- The shared-support contribution is quadratic in the log likelihood ratio. -/
theorem jsTerm_le_log_sq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    jsTerm p q ≤ (p + q) * (Real.log p - Real.log q) ^ 2 / 2 := by
  let m := (p + q) / 2
  have hm : 0 < m := by dsimp [m]; positivity
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hm)) hp.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hm)) hq.le
  have halg : (p * (p / m - 1) + q * (q / m - 1)) / 2 = (p - q)^2 / (2 * (p + q)) := by
    dsimp [m]
    field_simp
    ring
  have h : |p - q| ≤ (p + q) * |Real.log p - Real.log q| := by
    clear h₁ h₂ halg hm m
    wlog hpq : q ≤ p
    · simpa only [abs_sub_comm, add_comm] using this hq hp (le_of_not_ge hpq)
    have hl : 0 ≤ Real.log p - Real.log q :=
      sub_nonneg.mpr (Real.log_le_log hq hpq)
    rw [abs_of_nonneg (sub_nonneg.mpr hpq), abs_of_nonneg hl]
    have hh := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at hh
    have hh' := mul_le_mul_of_nonneg_left hh hp.le
    rw [mul_sub p (q / p) 1, ← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne', mul_one] at hh'
    calc
      _ ≤ p * (Real.log p - Real.log q) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hl
  have hs : (p - q)^2 ≤ ((p + q) * |Real.log p - Real.log q|)^2 := by
    rw [← sq_abs (p - q)]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  rw [mul_pow, sq_abs] at hs
  calc
    _ ≤ (p * (p / m - 1) + q * (q / m - 1)) / 2 := by
      rw [jsTerm_eq hp.le hq.le]
      exact div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num)
    _ = _ := halg
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * (p + q))]
      convert hs using 1
      all_goals try (with_reducible_and_instances rfl)
      ring

end SteinkeZakynthinou

namespace SteinkeZakynthinou

noncomputable def entropyTerm (p : ℝ) : ℝ := p * Real.log p

theorem jsTerm_entropy {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    jsTerm p q = (entropyTerm p + entropyTerm q) / 2 - entropyTerm ((p + q) / 2) := by
  rcases (add_nonneg hp hq).eq_or_lt with he | he
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    simp [hp0, hq0, jsTerm, relativeTerm, entropyTerm]
  have hmid : 0 < (p + q) / 2 := by positivity
  have hlog (x : ℝ) :
      x * Real.log (x / ((p + q) / 2)) =
        entropyTerm x - x * Real.log ((p + q) / 2) := by
    by_cases hz : x = 0
    · simp [hz, entropyTerm]
    rw [entropyTerm, Real.log_div hz hmid.ne', mul_sub]
  rw [jsTerm_eq hp hq, hlog, hlog]
  unfold entropyTerm
  ring

theorem jsTerm_sum_le {α : Type*} (u : Finset α) (p q : α → ℝ)
    (hp : ∀ i ∈ u, 0 ≤ p i) (hq : ∀ i ∈ u, 0 ≤ q i) :
    jsTerm (∑ i ∈ u, p i) (∑ i ∈ u, q i) ≤ ∑ i ∈ u, jsTerm (p i) (q i) := by
  let m := fun i => (p i + q i) / 2
  have hm : ∀ i ∈ u, 0 ≤ m i := by intro i hi; dsimp [m]; linarith [hp i hi, hq i hi]
  have he : (∑ i ∈ u, p i + ∑ i ∈ u, q i) / 2 = ∑ i ∈ u, m i := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  have h₁ := relativeTerm_sum_le u p m hp hm (fun i hi h => by
    dsimp [m] at h; linarith [hp i hi, hq i hi])
  have h₂ := relativeTerm_sum_le u q m hq hm (fun i hi h => by
    dsimp [m] at h; linarith [hp i hi, hq i hi])
  unfold jsTerm
  rw [he]
  calc
    _ ≤ ((∑ i ∈ u, relativeTerm (p i) (m i)) + ∑ i ∈ u, relativeTerm (q i) (m i)) / 2 :=
      div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num : (0 : ℝ) ≤ 2)
    _ = _ := by rw [← Finset.sum_add_distrib, Finset.sum_div]

theorem jsTerm_scale (a p q : ℝ) :
    jsTerm (a * p) (a * q) = a * jsTerm p q := by
  unfold jsTerm
  rw [← mul_add, mul_div_assoc, relativeTerm_scale, relativeTerm_scale]
  ring

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Geometric.lean =====
section
/-! Summation of the depth charges in the likelihood comparison. -/


open scoped BigOperators

namespace SteinkeZakynthinou

private theorem sum_growth_le (j : ℕ) :
    (∑ i ∈ Finset.range (j + 1), (4 / 3 : ℝ)^i) ≤ 4 * (4 / 3 : ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ']
    linarith

/-- The square of the sum over active depths is charged to the sum of the
squares at those depths. Even sparse sets of active depths are allowed. -/
theorem sq_sum_growth_le (s : Finset ℕ) :
    (∑ j ∈ s, (4 / 3 : ℝ)^j)^2 ≤ 16 * ∑ j ∈ s, ((4 / 3 : ℝ)^j)^2 := by
  by_cases hs : s.Nonempty
  · let m := s.max' hs
    have hm : m ∈ s := Finset.max'_mem s hs
    have hsub : s ⊆ Finset.range (m + 1) := by
      intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s j hj))
    have hsum : (∑ j ∈ s, (4 / 3 : ℝ)^j) ≤ 4 * (4 / 3 : ℝ)^m :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)).trans
        (sum_growth_le m)
    have hsq := pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => by positivity) :
      0 ≤ ∑ j ∈ s, (4 / 3 : ℝ)^j) hsum 2
    rw [mul_pow] at hsq
    norm_num at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => sq_nonneg ((4 / 3 : ℝ)^j)) hm) (by norm_num))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem sum_growth_le_of_internalDepth {n : ℕ} (hn : 0 < n) (s : Finset ℕ)
    (h : ∀ j ∈ s, 2^j ≤ 4 * n) :
    (∑ j ∈ s, (4 / 3 : ℝ)^j) ≤ 8 * Real.sqrt n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hs : s.Nonempty
  · let m := s.max' hs
    have hm : m ∈ s := Finset.max'_mem s hs
    have hsub : s ⊆ Finset.range (m + 1) := by
      intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s j hj))
    have hsquare : ((4 / 3 : ℝ)^m)^2 ≤ (2 * Real.sqrt n)^2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, mul_pow, Real.sq_sqrt hnR.le]
      norm_num only [Nat.reducePow]
      calc
        _ ≤ (2 : ℝ)^m := pow_le_pow_left₀ (by positivity) (by norm_num) _
        _ ≤ _ := by exact_mod_cast h m hm
    have hm' : (4 / 3 : ℝ)^m ≤ 2 * Real.sqrt n := by
      nlinarith [Real.sqrt_nonneg (n : ℝ), pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) m]
    calc
      _ ≤ ∑ j ∈ Finset.range (m + 1), (4 / 3 : ℝ)^j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
      _ ≤ 4 * (4 / 3 : ℝ)^m := sum_growth_le m
      _ ≤ _ := by linarith
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    positivity

theorem sum_depth_decay_le (d : ℕ) :
    (∑ j ∈ Finset.range d, ((4 / 3 : ℝ)^j)^2 * (1 / 2 : ℝ)^j) ≤ 9 := by
  have he (j : ℕ) : ((4 / 3 : ℝ)^j)^2 * (1 / 2 : ℝ)^j = (8 / 9 : ℝ)^j := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
    norm_num
  simp only [he]
  have h (k : ℕ) : (∑ j ∈ Finset.range k, (8 / 9 : ℝ)^j) =
      9 * (1 - (8 / 9 : ℝ)^k) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have hn : 0 ≤ (8 / 9 : ℝ)^d := by positivity
  linarith

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/TreeStability.lean =====
section
/-! Likelihood comparison for aligned paths through a balanced tree. -/


open scoped BigOperators

namespace SteinkeZakynthinou.Tree

theorem minimum_eq_add_of_leaf_eq_add (t : Tree) (c d : ℕ → ℝ) (a : ℝ)
    (h : ∀ p : t.Path, c (t.position p) = d (t.position p) + a) :
    t.minimum c = t.minimum d + a := by
  obtain ⟨p, hp⟩ := t.exists_minimum c
  obtain ⟨q, hq⟩ := t.exists_minimum d
  have hp' := t.minimum_le d p
  have hq' := t.minimum_le c q
  linarith [h p, h q]

noncomputable def gap (c : ℕ → ℝ) : Tree → ℝ
  | leaf _ => 0
  | fork l r => l.minimum c - r.minimum c

theorem abs_gap_sub_le_of_leaf_le (t : Tree) (c d : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ p : t.Path, |c (t.position p) - d (t.position p)| ≤ a) :
    |t.gap c - t.gap d| ≤ 2 * a := by
  cases t with
  | leaf => simp [gap]; positivity
  | fork l r =>
    have h₀ := l.abs_minimum_sub_le (fun p => h (Sum.inl p))
    have h₁ := r.abs_minimum_sub_le (fun p => h (Sum.inr p))
    simp only [gap]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h₀).1, (abs_le.mp h₁).2],
      by linarith [(abs_le.mp h₀).2, (abs_le.mp h₁).1]⟩

theorem gap_eq_of_leaf_eq_add (t : Tree) (c d : ℕ → ℝ) (a : ℝ)
    (h : ∀ p : t.Path, c (t.position p) = d (t.position p) + a) :
    t.gap c = t.gap d := by
  cases t with
  | leaf => rfl
  | fork l r =>
    simp only [gap]
    rw [l.minimum_eq_add_of_leaf_eq_add c d a (fun p => h (Sum.inl p)),
      r.minimum_eq_add_of_leaf_eq_add c d a (fun p => h (Sum.inr p))]
    ring

theorem position_mem_span (t : Tree) (p : t.Path) (q : Tree) (hq : q ∈ t.spans p) :
    ∃ r : q.Path, q.position r = t.position p := by
  induction t with
  | leaf => simp [spans] at hq
  | fork l r ihl ihr =>
    change Sum l.Path r.Path at p
    cases p with
    | inl p =>
      simp only [spans, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨Sum.inl p, rfl⟩
      · exact ihl p hq
    | inr p =>
      simp only [spans, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨Sum.inr p, rfl⟩
      · exact ihr p hq

theorem span_position_mem (t : Tree) (p : t.Path) (q : Tree) (hq : q ∈ t.spans p)
    (r : q.Path) :
    ∃ s : t.Path, t.position s = q.position r := by
  induction t with
  | leaf => simp [spans] at hq
  | fork l r' ihl ihr =>
    change Sum l.Path r'.Path at p
    cases p with
    | inl p =>
      simp only [spans, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨r, rfl⟩
      · obtain ⟨s, hs⟩ := ihl p hq
        exact ⟨Sum.inl s, hs⟩
    | inr p =>
      simp only [spans, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨r, rfl⟩
      · obtain ⟨s, hs⟩ := ihr p hq
        exact ⟨Sum.inr s, hs⟩

theorem length_logCharges (t : Tree) (c d scale : ℕ → ℝ) (k : ℕ) (p : t.Path) :
    (t.logCharges c d scale k p).length = (t.spans p).length := by
  induction t generalizing k with
  | leaf => rfl
  | fork l r ihl ihr =>
    change Sum l.Path r.Path at p
    cases p with
    | inl p => simp [logCharges, spans, ihl]
    | inr p => simp [logCharges, spans, ihr]

theorem abs_logCharge_le (t : Tree) (c d scale : ℕ → ℝ) (hs : ∀ j, 0 < scale j)
    (k : ℕ) (p : t.Path) (j : ℕ) (hj : j < (t.spans p).length) :
    |(t.logCharges c d scale k p)[j]'(by rwa [length_logCharges])| ≤
      |((t.spans p)[j]).gap c - ((t.spans p)[j]).gap d| / scale (k + j) := by
  induction t generalizing k j with
  | leaf => simp [spans] at hj
  | fork l r ihl ihr =>
    change Sum l.Path r.Path at p
    cases p with
    | inl p =>
      cases j with
      | zero =>
        simp only [logCharges, spans, List.getElem_cons_zero, gap, Nat.add_zero]
        simpa only [← sub_div, abs_div, abs_of_pos (hs k)] using
          abs_log_choice_sub_le ((l.minimum c - r.minimum c) / scale k)
            ((l.minimum d - r.minimum d) / scale k)
      | succ j =>
        simp only [logCharges, spans, List.getElem_cons_succ]
        rw [show k + (j + 1) = k + 1 + j by omega]
        exact ihl (k + 1) p j (Nat.lt_of_succ_lt_succ hj)
    | inr p =>
      cases j with
      | zero =>
        simp only [logCharges, spans, List.getElem_cons_zero, gap, Nat.add_zero]
        convert abs_log_choice_sub_le ((r.minimum c - l.minimum c) / scale k)
          ((r.minimum d - l.minimum d) / scale k) using 1
        rw [← sub_div, abs_div, abs_of_pos (hs k)]
        congr 1
        rw [← abs_neg]
        congr 1
        ring
      | succ j =>
        simp only [logCharges, spans, List.getElem_cons_succ]
        rw [show k + (j + 1) = k + 1 + j by omega]
        exact ihr (k + 1) p j (Nat.lt_of_succ_lt_succ hj)

noncomputable def activeDepths (t : Tree) (p : t.Path) (active : Tree → Prop) : Finset ℕ := by
  classical
  exact (Finset.range (t.spans p).length).filter
    (fun j => ∃ h : j < (t.spans p).length, active (t.spans p)[j])

theorem mem_activeDepths {t : Tree} {p : t.Path} {active : Tree → Prop} {j : ℕ} :
    j ∈ t.activeDepths p active ↔ ∃ h : j < (t.spans p).length, active (t.spans p)[j] := by
  classical
  unfold activeDepths
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨h.choose, h⟩⟩

private theorem list_sum_range (xs : List ℝ) :
    xs.sum = ∑ j ∈ Finset.range xs.length, (xs[j]?).getD 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, ih]
    simp [add_comm]

theorem abs_log_probability_sub_le (t : Tree) (c d : ℕ → ℝ) {n : ℕ}
    (hn : 0 < n) (p : t.Path) (active : Tree → Prop)
    (h : ∀ j (hj : j < (t.spans p).length),
      |((t.spans p)[j]).gap c - ((t.spans p)[j]).gap d| ≤ 8)
    (hzero : ∀ j (hj : j < (t.spans p).length), ¬ active ((t.spans p)[j]) →
      ((t.spans p)[j]).gap c = ((t.spans p)[j]).gap d) :
    |Real.log (t.probability c (noiseScale n) 0 p) -
      Real.log (t.probability d (noiseScale n) 0 p)| ≤
      (∑ j ∈ t.activeDepths p active, (4 / 3 : ℝ)^j) / (32 * Real.sqrt n) := by
  classical
  let L := t.logCharges c d (noiseScale n) 0 p
  have hl : L.length = (t.spans p).length := length_logCharges _ _ _ _ _ _
  rw [← sum_logCharges]
  change |L.sum| ≤ _
  rw [list_sum_range, hl]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_div]
  unfold activeDepths
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j hj
  have hj' : j < (t.spans p).length := Finset.mem_range.mp hj
  rw [List.getElem?_eq_getElem (by rw [hl]; exact hj'), Option.getD_some]
  have hh := abs_logCharge_le t c d (noiseScale n) (noiseScale_pos hn) 0 p j hj'
  rw [Nat.zero_add] at hh
  by_cases ha : active (t.spans p)[j]
  · have hex : ∃ h : j < (t.spans p).length, active (t.spans p)[j] := ⟨hj', ha⟩
    rw [if_pos hex]
    have hsc (j : ℕ) : (8 : ℝ) / noiseScale n j = (4 / 3 : ℝ)^j / (32 * Real.sqrt n) := by
      unfold noiseScale
      have h : (4 / 3 : ℝ)^j = 1 / (3 / 4 : ℝ)^j := by
        rw [← one_div_pow]
        norm_num
      rw [h]
      rw [div_div]
      ring
    simpa only [Nat.zero_add, hsc] using
      hh.trans (div_le_div_of_nonneg_right (h j hj') (noiseScale_pos hn j).le)
  · have hex : ¬ ∃ h : j < (t.spans p).length, active (t.spans p)[j] := fun h => ha h.choose_spec
    rw [if_neg hex]
    simpa only [hzero j hj' ha, sub_self, abs_zero, zero_div] using hh

end SteinkeZakynthinou.Tree
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Locality.lean =====
section
/-! Uniform replacement sensitivity and exact cancellation on inactive intervals. -/


open scoped BigOperators

namespace SteinkeZakynthinou

def cycleIndex (n j : ℕ) : Fin (cycleSize n) :=
  ⟨j % cycleSize n, Nat.mod_lt _ (cycleSize_pos n)⟩

theorem cycleIndex_val (n : ℕ) (i : Fin (cycleSize n)) : cycleIndex n i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem cycleIndex_succ (n i : ℕ) : cycleIndex n (i + 1) = cycleIndex n i + 1 := by
  apply Fin.ext
  change (i + 1) % cycleSize n = (i % cycleSize n + 1 % cycleSize n) % cycleSize n
  exact Nat.add_mod _ _ _

theorem abs_cycle_sub_le {n : ℕ} (f : Fin (cycleSize n) → ℝ)
    (hf : ∀ i, |f (i + 1) - f i| ≤ 1) (a : Fin (cycleSize n)) {r s : ℕ} (h : r ≤ s) :
    |f (a + cycleIndex n s) - f (a + cycleIndex n r)| ≤ (s - r : ℕ) := by
  induction s, h using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    rw [cycleIndex_succ, ← add_assoc]
    apply (abs_sub_le _ (f (a + cycleIndex n s)) _).trans
    have he := hf (a + cycleIndex n s)
    have hsub : s + 1 - r = s - r + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one]
    linarith

theorem taggedError_eq_rankError {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (ht : Function.Injective tag) (r : Fin (n + 1)) (i : Fin n) :
    taggedError (orderedCutKey z tag ht r) (z i) (tag i) =
      rankError (z i).2 ((sortedRows z tag ht).symm i) r := by
  let e := sortedRows z tag ht
  have hmono := sortedRows_strictMono z tag ht
  refine Fin.lastCases ?_ (fun j => ?_) r
  · have he : ¬ n ≤ ((sortedRows z tag ht).symm i).val :=
      not_le.mpr ((sortedRows z tag ht).symm i).isLt
    simp [orderedCutKey_last, taggedError, rankError, he]
  · rw [orderedCutKey_castSucc]
    have he : key (z (e j)) (tag (e j)) ≤ key (z i) (tag i) ↔ j ≤ e.symm i := by
      have hc := hmono.le_iff_le (a := j) (b := e.symm i)
      simpa [e] using hc
    simp [taggedError, rankError, e, (show _ from he)]

theorem cutAt_some_iff_rank {n : ℕ} (z : Sample n) (tag : Fin n → ℕ)
    (ht : Function.Injective tag) (r : Fin (n + 1)) (i : Fin n) :
    cutAt z tag ht r = some i ↔ r.val = ((sortedRows z tag ht).symm i).val := by
  refine Fin.lastCases ?_ (fun j => ?_) r
  · simp [cutAt]
    exact (Fin.isLt _).ne'
  · rw [cutAt, finSuccEquivLast_castSucc, Option.map_some, Option.some.injEq]
    change sortedRows z tag ht j = i ↔ j.val = ((sortedRows z tag ht).symm i).val
    rw [← (sortedRows z tag ht).eq_symm_apply, Fin.ext_iff]

variable {n : ℕ} (T : Pool n) (s : Selector n) (i : Fin n)

abbrev branchSelector (b : Bool) : Selector n := Function.update s i b
abbrev branchSample (b : Bool) : Sample n := select T (branchSelector s i b)
abbrev branchTag (b : Bool) : Fin n → ℕ := selectedTag (branchSelector s i b)

noncomputable def branchCut (b : Bool) (a : Fin (cycleSize n)) : Option (Fin n) :=
  cutAt (branchSample T s i b) (branchTag s i b) (selectedTag_injective _)
    (foldRank n a)

noncomputable def branchFoldEmbedding (b : Bool) :
    Fin (cycleSize n) ↪o Fin (cycleSize (n + 1)) :=
  foldedEmbedding ((branchInclusion T s i b).cutEmbedding
    (selectedTag_injective _) (unionTag_injective s i))

noncomputable def branchCost (b : Bool) (a : Fin (cycleSize n)) : ℝ :=
  virtualLoss (branchSample T s i b) (branchTag s i b) (branchCut T s i b a)

noncomputable def unionCost (a : Fin (cycleSize (n + 1))) : ℝ :=
  virtualLoss (unionSample T s i) (unionTag s i)
    (cutAt (unionSample T s i) (unionTag s i) (unionTag_injective s i) (foldRank (n + 1) a))

noncomputable def branchError (b : Bool) (a : Fin (cycleSize n)) (j : Fin n) : ℝ :=
  taggedError
    (orderedCutKey (branchSample T s i b) (branchTag s i b) (selectedTag_injective _) (foldRank n a))
    (branchSample T s i b j) (branchTag s i b j)

private theorem fold_key_eq {b : Bool} (a : Fin (cycleSize n)) :
    orderedCutKey (unionSample T s i) (unionTag s i) (unionTag_injective s i)
      (foldRank (n + 1) (branchFoldEmbedding T s i b a)) =
    orderedCutKey (branchSample T s i b) (branchTag s i b) (selectedTag_injective _) (foldRank n a) := by
  unfold branchFoldEmbedding
  rw [foldRank_foldedEmbedding]
  exact (branchInclusion T s i b).orderedCutKey_ordinal _ _ _

private theorem abs_unionCost_next_le (a : Fin (cycleSize (n + 1))) :
    |unionCost T s i (a + 1) - unionCost T s i a| ≤ 1 := by
  unfold unionCost
  rw [virtualLoss_cutAt_eq_rankLoss, virtualLoss_cutAt_eq_rankLoss]
  exact abs_foldRank_loss_next_le _ _

private theorem branchCost_eq (b : Bool) (a : Fin (cycleSize n)) :
    branchCost T s i b a =
      unionCost T s i (branchFoldEmbedding T s i b a) -
      taggedError
        (orderedCutKey (branchSample T s i b) (branchTag s i b) (selectedTag_injective _) (foldRank n a))
        (unionSample T s i (omittedRow i b)) (unionTag s i (omittedRow i b)) := by
  unfold branchCost branchCut unionCost branchFoldEmbedding
  rw [foldRank_foldedEmbedding]
  exact (branchInclusion T s i b).loss_eq_union_sub
    (selectedTag_injective _) (unionTag_injective s i) _ (omittedRow_not_mem i b) _

theorem shiftedCut_eq_branchCut (b : Bool) (a p : Fin (cycleSize n)) (j : ℕ) :
    cutAt (branchSample T s i b) Fin.val Fin.val_injective (shiftedRank n (a - p) j) =
      branchCut T s i b (a + (cycleIndex n j - p)) := by
  have he : cycleIndex n j + (a - p) = a + (cycleIndex n j - p) := by abel
  unfold branchCut shiftedRank cutAt
  change (finSuccEquivLast (foldRank n (cycleIndex n j + (a - p)))).map _ = _
  rw [he, sortedRows_selectedTag_eq]

private theorem branchCost_shift (b : Bool) (a p : Fin (cycleSize n)) (j : ℕ) :
    shiftedCost (branchSample T s i b) Fin.val Fin.val_injective (a - p) j =
      branchCost T s i b (a + (cycleIndex n j - p)) := by
  rw [← shiftedCost_selectedTag_eq _ (branchSelector s i b)]
  unfold shiftedCost branchCost branchCut shiftedRank
  have he : cycleIndex n j + (a - p) = a + (cycleIndex n j - p) := by abel
  change virtualLoss _ _ (cutAt _ _ _ (foldRank n (cycleIndex n j + (a - p)))) = _
  rw [he]

theorem abs_cost_difference_le (a₀ a₁ p : Fin (cycleSize n))
    (ha : branchFoldEmbedding T s i false a₀ = branchFoldEmbedding T s i true a₁)
    (j : ℕ) :
    |shiftedCost (branchSample T s i false) Fin.val Fin.val_injective (a₀ - p) j -
      shiftedCost (branchSample T s i true) Fin.val Fin.val_injective (a₁ - p) j| ≤ 3 := by
  let e₀ := branchFoldEmbedding T s i false
  let e₁ := branchFoldEmbedding T s i true
  let r := cycleIndex n j - p
  let x₀ := e₀ (a₀ + r) - e₀ a₀
  let x₁ := e₁ (a₁ + r) - e₁ a₁
  have hm : cycleSize (n + 1) = cycleSize n + 2 := by simp only [cycleSize]; omega
  have h₀ := orderEmbedding_bounds ((anchoredEmbedding e₀ a₀).trans
    (Fin.castOrderIso hm).toOrderEmbedding) r
  have h₁ := orderEmbedding_bounds ((anchoredEmbedding e₁ a₁).trans
    (Fin.castOrderIso hm).toOrderEmbedding) r
  change r.val ≤ x₀.val ∧ x₀.val ≤ r.val + 2 at h₀
  change r.val ≤ x₁.val ∧ x₁.val ≤ r.val + 2 at h₁
  have hu : |unionCost T s i (e₀ a₀ + x₀) - unionCost T s i (e₀ a₀ + x₁)| ≤ 2 := by
    rcases le_total x₀.val x₁.val with h | h
    · rw [abs_sub_comm]
      have hb := abs_cycle_sub_le (unionCost T s i) (abs_unionCost_next_le T s i)
        (e₀ a₀) h
      rw [cycleIndex_val, cycleIndex_val] at hb
      exact hb.trans (by exact_mod_cast (show x₁.val - x₀.val ≤ 2 by omega))
    · have hb := abs_cycle_sub_le (unionCost T s i) (abs_unionCost_next_le T s i)
        (e₀ a₀) h
      rw [cycleIndex_val, cycleIndex_val] at hb
      exact hb.trans (by exact_mod_cast (show x₀.val - x₁.val ≤ 2 by omega))
  have he₀ : e₀ a₀ + x₀ = e₀ (a₀ + r) := by dsimp [x₀]; abel
  have he₁ : e₀ a₀ + x₁ = e₁ (a₁ + r) := by
    change e₀ a₀ = e₁ a₁ at ha
    rw [ha]
    dsimp [x₁]
    abel
  rw [he₀, he₁] at hu
  rw [branchCost_shift, branchCost_shift, branchCost_eq, branchCost_eq]
  have hleft := taggedError_mem_Icc
    (orderedCutKey (branchSample T s i false) (branchTag s i false) (selectedTag_injective _)
      (foldRank n (a₀ + r)))
    (unionSample T s i (omittedRow i false)) (unionTag s i (omittedRow i false))
  have hright := taggedError_mem_Icc
    (orderedCutKey (branchSample T s i true) (branchTag s i true) (selectedTag_injective _)
      (foldRank n (a₁ + r)))
    (unionSample T s i (omittedRow i true)) (unionTag s i (omittedRow i true))
  rw [Set.mem_Icc] at hleft hright
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hu).1, hleft.2, hright.1],
    by linarith [(abs_le.mp hu).2, hleft.1, hright.2]⟩

theorem branchFoldEmbedding_cutAt (b : Bool) (a : Fin (cycleSize n)) :
    cutAt (unionSample T s i) (unionTag s i) (unionTag_injective s i)
      (foldRank (n + 1) (branchFoldEmbedding T s i b a)) =
    (branchCut T s i b a).map (replacementRow i b) := by
  unfold branchFoldEmbedding
  rw [foldRank_foldedEmbedding]
  exact (branchInclusion T s i b).cutAt_cutEmbedding _ _ _

theorem branchFoldEmbedding_mem_common_of_ne (b : Bool) (a : Fin (cycleSize n))
    (h : branchCut T s i b a ≠ some i) :
    branchFoldEmbedding T s i b a ∈ Set.range (branchFoldEmbedding T s i (!b)) := by
  unfold branchFoldEmbedding
  rw [mem_range_foldedEmbedding, (branchInclusion T s i (!b)).mem_range_cutEmbedding]
  intro r hr
  conv at hr => lhs; change cutAt _ _ _ (foldRank (n + 1) (branchFoldEmbedding T s i b a))
  rw [branchFoldEmbedding_cutAt] at hr
  cases hq : branchCut T s i b a with
  | none => simp [hq] at hr
  | some j =>
    simp only [hq, Option.map_some, Option.some.injEq] at hr
    rw [← hr]
    exact mem_range_other_of_ne i j (fun hj => h (hj ▸ hq)) b

/-- The two branch views of a common interval have exactly the same cuts. -/
theorem inactive_align (a₀ a₁ p l u : Fin (cycleSize n)) (hl : l ≤ p) (hu : p ≤ u)
    (ha : branchFoldEmbedding T s i false a₀ = branchFoldEmbedding T s i true a₁)
    (h₀ : ∀ j, l ≤ j → j ≤ u → branchCut T s i false (a₀ + (j - p)) ≠ some i)
    (h₁ : ∀ j, l ≤ j → j ≤ u → branchCut T s i true (a₁ + (j - p)) ≠ some i)
    (j : Fin (cycleSize n)) (hj₀ : l ≤ j) (hj₁ : j ≤ u) :
    branchFoldEmbedding T s i false (a₀ + (j - p)) =
      branchFoldEmbedding T s i true (a₁ + (j - p)) := by
  let e₀ := branchFoldEmbedding T s i false
  let e₁ := branchFoldEmbedding T s i true
  let f := anchoredEmbedding e₀ a₀
  let g := anchoredEmbedding e₁ a₁
  have hg₀ (k : Fin (cycleSize n)) (hkl : l ≤ k) (hku : k ≤ u) :
      f (k - p) ∈ Set.range g := by
    obtain ⟨v, hv⟩ := branchFoldEmbedding_mem_common_of_ne T s i false _ (h₀ k hkl hku)
    use v - a₁
    change e₁ (a₁ + (v - a₁)) - e₁ a₁ = e₀ (a₀ + (k - p)) - e₀ a₀
    change e₁ v = e₀ (a₀ + (k - p)) at hv
    change e₀ a₀ = e₁ a₁ at ha
    rw [show a₁ + (v - a₁) = v by abel, ← ha, hv]
  have hg₁ (k : Fin (cycleSize n)) (hkl : l ≤ k) (hku : k ≤ u) :
      g (k - p) ∈ Set.range f := by
    obtain ⟨v, hv⟩ := branchFoldEmbedding_mem_common_of_ne T s i true _ (h₁ k hkl hku)
    use v - a₀
    change e₀ (a₀ + (v - a₀)) - e₀ a₀ = e₁ (a₁ + (k - p)) - e₁ a₁
    change e₀ v = e₁ (a₁ + (k - p)) at hv
    change e₀ a₀ = e₁ a₁ at ha
    rw [show a₀ + (v - a₀) = v by abel, ha, hv]
  have he := aligned_interval_eq f g f.strictMono g.strictMono l p u hl hu hg₀ hg₁ j hj₀ hj₁
  change e₀ (a₀ + (j - p)) - e₀ a₀ = e₁ (a₁ + (j - p)) - e₁ a₁ at he
  rw [ha] at he
  exact sub_left_injective he

private theorem branchError_next_eq_of_no_crossing (b : Bool) (a : Fin (cycleSize n))
    (h₀ : branchCut T s i b a ≠ some i) (h₁ : branchCut T s i b (a + 1) ≠ some i) :
    branchError T s i b (a + 1) i = branchError T s i b a i := by
  unfold branchError
  rw [taggedError_eq_rankError, taggedError_eq_rankError]
  apply foldRank_error_next_eq_of_no_crossing
  · exact fun h => h₀ ((cutAt_some_iff_rank _ _ _ _ _).mpr h)
  · exact fun h => h₁ ((cutAt_some_iff_rank _ _ _ _ _).mpr h)

private theorem branchError_constant_on_interval (b : Bool) (a p : Fin (cycleSize n))
    (l u : ℕ) (h : ∀ j, l ≤ j → j ≤ u →
      branchCut T s i b (a + (cycleIndex n j - p)) ≠ some i) :
    ∀ j, l ≤ j → j ≤ u →
      branchError T s i b (a + (cycleIndex n j - p)) i =
      branchError T s i b (a + (cycleIndex n l - p)) i := by
  intro j hlj hju
  induction j, hlj using Nat.le_induction with
  | base => rfl
  | succ j hlj ih =>
    rw [← ih (by omega)]
    have he : a + (cycleIndex n (j + 1) - p) = (a + (cycleIndex n j - p)) + 1 := by
      rw [cycleIndex_succ]
      abel
    rw [he]
    exact branchError_next_eq_of_no_crossing T s i b _ (h j hlj (by omega))
      (he ▸ h (j + 1) (by omega) hju)

theorem shiftedCost_eq_add_on_inactive (a₀ a₁ p l u : Fin (cycleSize n))
    (hl : l ≤ p) (hu : p ≤ u)
    (ha : branchFoldEmbedding T s i false a₀ = branchFoldEmbedding T s i true a₁)
    (h₀ : ∀ j, l ≤ j → j ≤ u → branchCut T s i false (a₀ + (j - p)) ≠ some i)
    (h₁ : ∀ j, l ≤ j → j ≤ u → branchCut T s i true (a₁ + (j - p)) ≠ some i) :
    ∃ c : ℝ, ∀ j : Fin (cycleSize n), l ≤ j → j ≤ u →
      shiftedCost (branchSample T s i false) Fin.val Fin.val_injective (a₀ - p) j.val =
        shiftedCost (branchSample T s i true) Fin.val Fin.val_injective (a₁ - p) j.val + c := by
  refine ⟨branchError T s i false (a₀ + (l - p)) i -
    branchError T s i true (a₁ + (l - p)) i, ?_⟩
  intro j hjl hju
  let x := a₀ + (j - p)
  let y := a₁ + (j - p)
  rw [branchCost_shift, branchCost_shift, cycleIndex_val, branchCost_eq, branchCost_eq]
  have hxy := inactive_align T s i a₀ a₁ p l u hl hu ha h₀ h₁ j hjl hju
  change branchFoldEmbedding T s i false x = branchFoldEmbedding T s i true y at hxy
  rw [hxy]
  have hkey := fold_key_eq T s i (b := false) x
  rw [hxy, fold_key_eq T s i y] at hkey
  have hc₀ : branchError T s i false x i = branchError T s i false (a₀ + (l - p)) i := by
    have hnat (k : ℕ) (hkl : l.val ≤ k) (hku : k ≤ u.val) :
        branchCut T s i false (a₀ + (cycleIndex n k - p)) ≠ some i := by
      let v : Fin (cycleSize n) := ⟨k, hku.trans_lt u.isLt⟩
      change branchCut T s i false (a₀ + (cycleIndex n v.val - p)) ≠ some i
      rw [cycleIndex_val]
      exact h₀ v hkl hku
    simpa only [cycleIndex_val, x] using branchError_constant_on_interval T s i false a₀ p
      l.val u.val hnat j.val hjl hju
  have hc₁ : branchError T s i true y i = branchError T s i true (a₁ + (l - p)) i := by
    have hnat (k : ℕ) (hkl : l.val ≤ k) (hku : k ≤ u.val) :
        branchCut T s i true (a₁ + (cycleIndex n k - p)) ≠ some i := by
      let v : Fin (cycleSize n) := ⟨k, hku.trans_lt u.isLt⟩
      change branchCut T s i true (a₁ + (cycleIndex n v.val - p)) ≠ some i
      rw [cycleIndex_val]
      exact h₁ v hkl hku
    simpa only [cycleIndex_val, y] using branchError_constant_on_interval T s i true a₁ p
      l.val u.val hnat j.val hjl hju
  have ho (b : Bool) : omittedRow i b = replacementRow i (!b) i := by
    cases b <;> simp [omittedRow, replacementRow]
  have ho₀ := (branchInclusion T s i true).obs_eq i
  have ht₀ := (branchInclusion T s i true).tag_eq i
  have ho₁ := (branchInclusion T s i false).obs_eq i
  have ht₁ := (branchInclusion T s i false).tag_eq i
  change unionSample T s i (replacementRow i true i) = branchSample T s i true i at ho₀
  change unionTag s i (replacementRow i true i) = branchTag s i true i at ht₀
  change unionSample T s i (replacementRow i false i) = branchSample T s i false i at ho₁
  change unionTag s i (replacementRow i false i) = branchTag s i false i at ht₁
  have he₀ : omittedRow i false = replacementRow i true i := ho false
  have he₁ : omittedRow i true = replacementRow i false i := ho true
  rw [he₀, he₁, ho₀, ht₀, ho₁, ht₁]
  have he : taggedError (orderedCutKey (branchSample T s i false) (branchTag s i false)
        (selectedTag_injective _) (foldRank n x)) (branchSample T s i true i)
        (branchTag s i true i) = branchError T s i true y i := by
    rw [← hkey]
    rfl
  have he' : taggedError (orderedCutKey (branchSample T s i true) (branchTag s i true)
        (selectedTag_injective _) (foldRank n y)) (branchSample T s i false i)
        (branchTag s i false i) = branchError T s i false x i := by
    rw [hkey]
    rfl
  rw [he, he', hc₀, hc₁]
  ring

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Tensor.lean =====
section
/-! Entropy tensorization for the independent fair selector bits. -/


open scoped BigOperators

namespace SteinkeZakynthinou

open Learner (selectorMean)

def prepend {n : ℕ} (b : Bool) (s : Selector n) : Selector (n + 1) :=
  Fin.cons (α := fun _ => Bool) b s

theorem selectorMean_add {n : ℕ} (f g : Selector n → ℝ) :
    selectorMean (fun s => f s + g s) = selectorMean f + selectorMean g := by
  simp [selectorMean, Finset.sum_add_distrib, add_div]

theorem selectorMean_div {n : ℕ} (f : Selector n → ℝ) (a : ℝ) :
    selectorMean (fun s => f s / a) = selectorMean f / a := by
  unfold selectorMean
  calc
    _ = (∑ s, f s) / a / Fintype.card (Selector n) := by
      rw [← Finset.sum_div]
    _ = _ := by rw [div_div, div_div, mul_comm a]

theorem selectorMean_nonneg {n : ℕ} {f : Selector n → ℝ} (h : ∀ s, 0 ≤ f s) :
    0 ≤ selectorMean f :=
  div_nonneg (Finset.sum_nonneg (fun s _ => h s)) (by positivity)

theorem selectorMean_succ {n : ℕ} (f : Selector (n + 1) → ℝ) :
    selectorMean f =
      (selectorMean (fun s => f (prepend false s)) +
        selectorMean (fun s => f (prepend true s))) / 2 := by
  let e : Selector (n + 1) ≃ Bool × Selector n := (Fin.consEquiv _).symm
  have h := Fintype.sum_equiv e f (fun b => f (prepend b.1 b.2)) (fun x => congrArg f (e.symm_apply_apply x).symm)
  unfold selectorMean
  rw [h, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_congr e, Fintype.card_prod]
  simp only [Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, ← add_div]
  rw [div_div, mul_comm 2, add_comm]

theorem jsTerm_selectorMean_le {n : ℕ} (f g : Selector n → ℝ)
    (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s) :
    jsTerm (selectorMean f) (selectorMean g) ≤ selectorMean (fun s => jsTerm (f s) (g s)) := by
  unfold selectorMean
  simp only [div_eq_inv_mul]
  rw [jsTerm_scale]
  exact mul_le_mul_of_nonneg_left
    (jsTerm_sum_le Finset.univ f g (fun _ _ => hf _) (fun _ _ => hg _)) (by positivity)

noncomputable def entropyGap {n : ℕ} (f : Selector n → ℝ) : ℝ :=
  selectorMean (fun s => entropyTerm (f s)) - entropyTerm (selectorMean f)

noncomputable def coordinateCharge {n : ℕ} (f : Selector n → ℝ) (i : Fin n) : ℝ :=
  selectorMean fun s => jsTerm (f (Function.update s i false)) (f (Function.update s i true))

theorem average_coordinate_sum {n : ℕ} (f : Fin n → Selector n → ℝ) :
    selectorMean (fun s => ∑ i, f i s) = ∑ i, selectorMean (f i) := by
  simp only [selectorMean, ← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem coordinateCharge_zero {n : ℕ} (f : Selector (n + 1) → ℝ)
    (h : ∀ s, 0 ≤ f s) :
    jsTerm (selectorMean (fun s => f (prepend false s)))
        (selectorMean (fun s => f (prepend true s))) ≤ coordinateCharge f 0 := by
  have h0 : ∀ (b c : Bool) (s : Selector n), Function.update (prepend b s) 0 c =
      prepend c s := by
    intro b c s
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [Function.update, prepend]
  rw [coordinateCharge, selectorMean_succ]
  simp only [h0, ← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact jsTerm_selectorMean_le _ _ (fun s => h _) (fun s => h _)

private theorem coordinateCharge_succ {n : ℕ} (f : Selector (n + 1) → ℝ) (i : Fin n) :
    coordinateCharge f i.succ =
      (coordinateCharge (fun s => f (prepend false s)) i +
        coordinateCharge (fun s => f (prepend true s)) i) / 2 := by
  have hs : ∀ (b c : Bool) (s : Selector n),
      Function.update (prepend b s) i.succ c = prepend b (Function.update s i c) := by
    intro b c s
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Function.update, prepend, Ne.symm (Fin.succ_ne_zero i)]
    · by_cases he : j = i <;> simp [Function.update, prepend, he]
  unfold coordinateCharge
  rw [selectorMean_succ]
  simp only [hs]

theorem entropyGap_le_coordinateCharges {n : ℕ} (f : Selector n → ℝ)
    (h : ∀ s, 0 ≤ f s) : entropyGap f ≤ ∑ i, coordinateCharge f i := by
  induction n with
  | zero => simp [entropyGap, selectorMean]
  | succ n ih =>
    let f₀ := fun s : Selector n => f (prepend false s)
    let f₁ := fun s : Selector n => f (prepend true s)
    have he : entropyGap f = (entropyGap f₀ + entropyGap f₁) / 2 +
        jsTerm (selectorMean f₀) (selectorMean f₁) := by
      unfold entropyGap
      rw [selectorMean_succ, selectorMean_succ (f := f)]
      rw [jsTerm_entropy (selectorMean_nonneg fun s => h _) (selectorMean_nonneg fun s => h _)]
      dsimp [f₀, f₁]
      ring
    rw [he, Fin.sum_univ_succ]
    have h₀ := ih f₀ (fun s => h _)
    have h₁ := ih f₁ (fun s => h _)
    have hj := coordinateCharge_zero f h
    simp only [coordinateCharge_succ]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    change (entropyGap f₀ + entropyGap f₁) / 2 + jsTerm (selectorMean f₀) (selectorMean f₁) ≤
      coordinateCharge f 0 + ((∑ i, coordinateCharge f₀ i) + ∑ i, coordinateCharge f₁ i) / 2
    change jsTerm (selectorMean f₀) (selectorMean f₁) ≤ coordinateCharge f 0 at hj
    linarith

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Channel.lean =====
section
/-! Finite output channels in the fair selector experiment. -/


open scoped BigOperators

namespace SteinkeZakynthinou

open Learner (selectorMean)

theorem selectorMean_const {n : ℕ} (x : ℝ) : selectorMean (n := n) (fun _ => x) = x := by
  have h : (Fintype.card (Selector n) : ℝ) ≠ 0 := by positivity
  simp only [selectorMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm _ x]
  exact mul_div_cancel_right₀ x h

theorem selectorMean_sum {n : ℕ} {α : Type*} (u : Finset α) (f : Selector n → α → ℝ) :
    selectorMean (fun s => ∑ a ∈ u, f s a) = ∑ a ∈ u, selectorMean (fun s => f s a) := by
  unfold selectorMean
  rw [← Finset.sum_div, Finset.sum_comm]

theorem selectorMean_mul_const {n : ℕ} (f : Selector n → ℝ) (x : ℝ) :
    selectorMean (fun s => f s * x) = selectorMean f * x := by
  unfold selectorMean
  rw [← Finset.sum_mul, mul_div_right_comm]

theorem selectorMean_sub {n : ℕ} (f g : Selector n → ℝ) :
    selectorMean (fun s => f s - g s) = selectorMean f - selectorMean g := by
  unfold selectorMean
  rw [Finset.sum_sub_distrib, sub_div]

theorem selectorMean_mono {n : ℕ} {f g : Selector n → ℝ} (h : ∀ s, f s ≤ g s) :
    selectorMean f ≤ selectorMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => h s) (by positivity)

theorem eq_zero_of_selectorMean_eq_zero {n : ℕ} {f : Selector n → ℝ}
    (hf : ∀ s, 0 ≤ f s) (h : selectorMean f = 0) (s : Selector n) : f s = 0 := by
  have hpos : (Fintype.card (Selector n) : ℝ) ≠ 0 := by positivity
  unfold selectorMean at h
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hf i)).mp
    ((div_eq_zero_iff.mp h).resolve_right hpos) s (Finset.mem_univ s)

private theorem relativeTerm_expand {p r : ℝ} (h : r = 0 → p = 0) :
    relativeTerm p r = entropyTerm p - p * Real.log r + r - p := by
  by_cases hp : p = 0
  · simp [hp, entropyTerm, relativeTerm, InformationTheory.klFun_zero]
  have hr : r ≠ 0 := fun he => hp (h he)
  rw [relativeTerm_eq h, entropyTerm, Real.log_div hp hr, mul_sub]

theorem mean_relativeTerm_eq {n : ℕ} (f : Selector n → ℝ) (r : ℝ)
    (h : ∀ s, r = 0 → f s = 0) :
    selectorMean (fun s => relativeTerm (f s) r) =
      entropyGap f + relativeTerm (selectorMean f) r := by
  have hr : r = 0 → selectorMean f = 0 := by
    intro he
    unfold selectorMean
    simp [fun s => h s he]
  rw [relativeTerm_expand hr, entropyGap]
  simp only [relativeTerm_expand (h _), selectorMean_add, selectorMean_sub, selectorMean_const,
    selectorMean_mul_const]
  ring

noncomputable def channelInfo {n : ℕ} {α : Type*} [Fintype α] (p : Selector n → α → ℝ) : ℝ :=
  ∑ a, entropyGap (fun s => p s a)

theorem channelInfo_eq {n : ℕ} {α : Type*} [Fintype α]
    (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a) :
    channelInfo p = selectorMean fun s =>
      ∑ a, relativeTerm (p s a) (selectorMean fun v => p v a) := by
  unfold channelInfo
  rw [selectorMean_sum]
  apply Finset.sum_congr rfl
  intro a _
  have he := mean_relativeTerm_eq (fun s => p s a) (selectorMean fun v => p v a)
    (fun s h => eq_zero_of_selectorMean_eq_zero (fun v => hp v a) h s)
  rw [he]
  have hz (x : ℝ) : relativeTerm x x = 0 := by
    by_cases h : x = 0
    · simp [h, relativeTerm]
    · simp [relativeTerm, div_self h, InformationTheory.klFun_one]
  rw [hz, add_zero]

theorem channelInfo_nonneg {n : ℕ} {α : Type*} [Fintype α]
    (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a) :
    0 ≤ channelInfo p := by
  rw [channelInfo_eq p hp]
  exact selectorMean_nonneg (fun s => Finset.sum_nonneg (fun a _ =>
    relativeTerm_nonneg (hp s a) (selectorMean_nonneg (fun v => hp v a))))

theorem channelInfo_le_reference {n : ℕ} {α : Type*} [Fintype α]
    (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a)
    (r : α → ℝ) (hr : ∀ a, 0 ≤ r a) (hs : ∀ s a, r a = 0 → p s a = 0) :
    channelInfo p ≤ selectorMean (fun s => ∑ a, relativeTerm (p s a) (r a)) := by
  unfold channelInfo
  rw [selectorMean_sum]
  exact Finset.sum_le_sum (fun a _ => by
    rw [mean_relativeTerm_eq _ _ (fun s => hs s a)]
    exact le_add_of_nonneg_right (relativeTerm_nonneg (selectorMean_nonneg (fun s => hp s a)) (hr a)))

theorem channelInfo_le_js {n : ℕ} {α : Type*} [Fintype α]
    (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a) :
    channelInfo p ≤ ∑ i : Fin n, selectorMean (fun s =>
      ∑ a, jsTerm (p (Function.update s i false) a) (p (Function.update s i true) a)) := by
  unfold channelInfo
  simp only [selectorMean_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun a _ =>
    entropyGap_le_coordinateCharges (fun s => p s a) (fun s => hp s a)

noncomputable def pushChannel {n : ℕ} {α β : Type*} [Fintype α] [DecidableEq β]
    (g : α → β) (p : Selector n → α → ℝ) (s : Selector n) (b : β) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => g a = b), p s a

/-- Conditional data processing, pointwise in the pool. -/
theorem channelInfo_push_le {n : ℕ} {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a) :
    channelInfo (pushChannel g p) ≤ channelInfo p := by
  have hh : ∀ s b, 0 ≤ pushChannel g p s b := fun s b =>
    Finset.sum_nonneg fun a _ => hp s a
  rw [channelInfo_eq p hp, channelInfo_eq _ hh]
  apply selectorMean_mono
  intro s
  unfold pushChannel
  simp only [selectorMean_sum]
  calc
    _ ≤ ∑ b, ∑ a ∈ Finset.univ.filter (fun a => g a = b),
          relativeTerm (p s a) (selectorMean (fun v => p v a)) :=
      Finset.sum_le_sum (fun b _ =>
        relativeTerm_sum_le _ _ _ (fun a _ => hp s a)
          (fun a _ => selectorMean_nonneg (fun v => hp v a))
          (fun a _ h => eq_zero_of_selectorMean_eq_zero (fun v => hp v a) h s))
    _ = _ := Finset.sum_fiberwise Finset.univ g _

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Auxiliary.lean =====
section
/-! Augmenting a sampled cut by its abstract terminal tree position. -/


open scoped BigOperators

namespace SteinkeZakynthinou

noncomputable def cutEquiv {n : ℕ} (z : Sample n) : Fin (n + 1) ≃ Option (Fin n) :=
  finSuccEquivLast.trans (Equiv.optionCongr (sortedRows z Fin.val Fin.val_injective))

theorem cutEquiv_apply {n : ℕ} (z : Sample n) (i : Fin (n + 1)) :
    cutEquiv z i = cutAt z Fin.val Fin.val_injective i := by
  cases h : finSuccEquivLast i <;> simp [cutEquiv, cutAt, h]

def foldEquiv (n : ℕ) : Fin (cycleSize n) ≃ Fin (n + 1) × Bool where
  toFun i := (foldRank n i, orientation n i)
  invFun r := unfoldRank n r.1 r.2
  left_inv := unfoldRank_foldRank n
  right_inv r := Prod.ext (foldRank_unfoldRank n r.1 r.2) (orientation_unfoldRank n r.1 r.2)

abbrev LocalCut (n : ℕ) := Option (Fin n) × Bool

noncomputable def localCutEquiv {n : ℕ} (z : Sample n) : Fin (cycleSize n) ≃ LocalCut n :=
  (foldEquiv n).trans (Equiv.prodCongr (cutEquiv z) (Equiv.refl Bool))

def drawPosition {n : ℕ} (d : Draw n) : Fin (cycleSize n) :=
  cycleIndex n ((sampleTree n).position d.2) + d.1

noncomputable def localDrawCode {n : ℕ} (z : Sample n) :
    Draw n ≃ LocalCut n × (sampleTree n).Path where
  toFun d := (localCutEquiv z (drawPosition d), d.2)
  invFun v := ((localCutEquiv z).symm v.1 - cycleIndex n ((sampleTree n).position v.2), v.2)
  left_inv d := by
    apply Prod.ext
    · simp [drawPosition]
    · rfl
  right_inv v := by
    apply Prod.ext
    · have h : cycleIndex n ((sampleTree n).position v.2) +
          ((localCutEquiv z).symm v.1 - cycleIndex n ((sampleTree n).position v.2)) =
          (localCutEquiv z).symm v.1 := by abel
      change localCutEquiv z (cycleIndex n ((sampleTree n).position v.2) +
        ((localCutEquiv z).symm v.1 - cycleIndex n ((sampleTree n).position v.2))) = v.1
      rw [h, Equiv.apply_symm_apply]
    · rfl

abbrev AuxCode (n : ℕ) := (Option (Slot n) × Bool) × (sampleTree n).Path

noncomputable def auxCode {n : ℕ} (z : Sample n) (s : Selector n) (d : Draw n) : AuxCode n :=
  let v := localDrawCode z d
  ((v.1.1.map (selectedSlot s), v.1.2), v.2)

theorem auxCode_injective {n : ℕ} (z : Sample n) (s : Selector n) :
    Function.Injective (auxCode z s) := by
  intro d e he
  apply (localDrawCode z).injective
  have hsel : Function.Injective (selectedSlot s) := fun _ _ h => congrArg Prod.fst h
  have ho : Function.Injective (Option.map (selectedSlot s)) := by
    intro x y h
    cases x <;> cases y <;> simp_all [hsel.eq_iff]
  exact Prod.ext
    (Prod.ext (ho (congrArg (fun x : AuxCode n => x.1.1) he))
      (congrArg (fun x : AuxCode n => x.1.2) he))
    (congrArg (fun x : AuxCode n => x.2) he)

noncomputable def auxMass {n : ℕ} (T : Pool n) (s : Selector n) (a : AuxCode n) : ℝ := by
  classical
  exact ∑ d : Draw n, if auxCode (select T s) s d = a then drawWeight (select T s) d else 0

theorem auxMass_nonneg {n : ℕ} (T : Pool n) (s : Selector n) (a : AuxCode n) :
    0 ≤ auxMass T s a := by
  unfold auxMass
  exact Finset.sum_nonneg fun d _ => by
    split
    · exact drawWeight_nonneg _ _
    · exact le_rfl

theorem auxMass_at_code {n : ℕ} (T : Pool n) (s : Selector n) (d : Draw n) :
    auxMass T s (auxCode (select T s) s d) = drawWeight (select T s) d := by
  classical
  unfold auxMass
  simp only [(auxCode_injective _ _).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem auxMass_eq_zero_of_not_mem_range {n : ℕ} (T : Pool n) (s : Selector n) (a : AuxCode n)
    (h : a ∉ Set.range (auxCode (select T s) s)) : auxMass T s a = 0 := by
  unfold auxMass
  exact Finset.sum_eq_zero fun d _ => if_neg (fun he => h ⟨d, he⟩)

theorem sum_auxMass {n : ℕ} (T : Pool n) (s : Selector n) : ∑ a, auxMass T s a = 1 := by
  classical
  unfold auxMass
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, sum_drawWeight]

theorem auxCode_at_draw {n : ℕ} (z : Sample n) (s : Selector n) (d : Draw n) :
    auxCode z s d =
      (((cutAt z Fin.val Fin.val_injective (foldRank n (drawPosition d))).map (selectedSlot s),
        orientation n (drawPosition d)), d.2) := by
  simp [auxCode, localDrawCode, localCutEquiv, foldEquiv, cutEquiv_apply]

theorem draw_shift_eq {n : ℕ} (d : Draw n) :
    d.1 = drawPosition d - cycleIndex n ((sampleTree n).position d.2) := by
  unfold drawPosition
  abel

theorem branchCut_drawPosition_eq {n : ℕ} (T : Pool n) (s : Selector n) (i : Fin n)
    (b : Bool) (d : Draw n) :
    branchCut T s i b (drawPosition d) =
      cutAt (branchSample T s i b) Fin.val Fin.val_injective (foldRank n (drawPosition d)) := by
  unfold branchCut cutAt
  rw [sortedRows_selectedTag_eq]

/-- A common code has the same oriented anchor in the augmented union. -/
theorem shared_code_anchor {n : ℕ} (T : Pool n) (s : Selector n) (i : Fin n) (d₀ d₁ : Draw n)
    (h : auxCode (branchSample T s i false) (branchSelector s i false) d₀ =
      auxCode (branchSample T s i true) (branchSelector s i true) d₁) :
    branchFoldEmbedding T s i false (drawPosition d₀) =
      branchFoldEmbedding T s i true (drawPosition d₁) := by
  have ho : orientation n (drawPosition d₀) = orientation n (drawPosition d₁) := by
    rw [auxCode_at_draw, auxCode_at_draw] at h
    exact congrArg (fun x : AuxCode n => x.1.2) h
  have hk : (branchCut T s i false (drawPosition d₀)).map (selectedSlot (branchSelector s i false)) =
      (branchCut T s i true (drawPosition d₁)).map (selectedSlot (branchSelector s i true)) := by
    rw [auxCode_at_draw, auxCode_at_draw] at h
    rw [branchCut_drawPosition_eq, branchCut_drawPosition_eq]
    exact congrArg (fun x : AuxCode n => x.1.1) h
  have he : (branchCut T s i false (drawPosition d₀)).map (replacementRow i false) =
      (branchCut T s i true (drawPosition d₁)).map (replacementRow i true) := by
    cases h₀ : branchCut T s i false (drawPosition d₀) with
    | none =>
      cases h₁ : branchCut T s i true (drawPosition d₁) <;> simp_all
    | some j =>
      cases h₁ : branchCut T s i true (drawPosition d₁) with
      | none => simp [h₀, h₁] at hk
      | some k =>
        simp only [h₀, h₁, Option.map_some, Option.some.injEq] at hk ⊢
        apply (unionSlot_injective s i)
        rw [unionSlot_replacementRow, unionSlot_replacementRow]
        exact hk
  apply (foldEquiv (n + 1)).injective
  apply Prod.ext
  · let u := unionSample T s i
    let tag := unionTag s i
    have hcut : Function.Injective (cutAt u tag (unionTag_injective s i)) := by
      exact ((finSuccEquivLast.trans (Equiv.optionCongr (sortedRows u tag (unionTag_injective s i))))).injective
    apply hcut
    rw [show cutAt u tag (unionTag_injective s i) ((foldEquiv (n + 1))
        (branchFoldEmbedding T s i false (drawPosition d₀))).1 =
        (branchCut T s i false (drawPosition d₀)).map (replacementRow i false) from
          branchFoldEmbedding_cutAt T s i false _]
    exact he.trans (branchFoldEmbedding_cutAt T s i true _).symm
  · change orientation (n + 1) (branchFoldEmbedding T s i false (drawPosition d₀)) =
      orientation (n + 1) (branchFoldEmbedding T s i true (drawPosition d₁))
    rw [branchFoldEmbedding, branchFoldEmbedding, orientation_foldedEmbedding,
      orientation_foldedEmbedding]
    exact ho

/-- Every code anchored off the changed row also occurs on the other sample. -/
theorem code_mem_other_of_ne {n : ℕ} (T : Pool n) (s : Selector n) (i : Fin n) (b : Bool)
    (d : Draw n)
    (h : (localDrawCode (branchSample T s i b) d).1.1 ≠ some i) :
    auxCode (branchSample T s i b) (branchSelector s i b) d ∈
      Set.range (auxCode (branchSample T s i (!b)) (branchSelector s i (!b))) := by
  let v := localDrawCode (branchSample T s i b) d
  let e := (localDrawCode (branchSample T s i (!b))).symm v
  use e
  simp only [auxCode, e, Equiv.apply_symm_apply]
  have hsame : v.1.1.map (selectedSlot (branchSelector s i (!b))) =
      v.1.1.map (selectedSlot (branchSelector s i b)) := by
    cases hv : v.1.1 with
    | none => rfl
    | some j =>
      have hj : j ≠ i := by
        intro hi
        apply h
        change v.1.1 = some i
        rw [hv, hi]
      simp [selectedSlot, branchSelector, Function.update, hj]
  exact Prod.ext (Prod.ext hsame rfl) rfl

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Pool.lean =====
section
/-! Measurability and averaging for the original paired iid supersample. -/


open MeasureTheory
open scoped BigOperators

namespace SteinkeZakynthinou

open Learner (selectorMean)

noncomputable def sampleMeasure (n : ℕ) (D : Measure Observation) : Measure (Sample n) :=
  Measure.pi fun _ : Fin n => D

noncomputable def poolMeasure (n : ℕ) (D : Measure Observation) : Measure (Pool n) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Bool => D

instance {n : ℕ} {D : Measure Observation} [IsProbabilityMeasure D] :
    IsProbabilityMeasure (sampleMeasure n D) := by
  unfold sampleMeasure
  infer_instance

instance {n : ℕ} {D : Measure Observation} [IsProbabilityMeasure D] :
    IsProbabilityMeasure (poolMeasure n D) := by
  unfold poolMeasure
  infer_instance

theorem measurable_select {n : ℕ} (s : Selector n) :
    Measurable (fun pool : Pool n => select pool s) :=
  measurable_pi_iff.mpr fun i =>
    (show Measurable (fun r : Bool → Observation => r (s i)) from measurable_pi_apply (s i)).comp
      (show Measurable (fun pool : Pool n => pool i) from measurable_pi_apply i)

theorem measurePreserving_select {n : ℕ} (D : Measure Observation) [IsProbabilityMeasure D]
    (s : Selector n) :
    MeasurePreserving (fun T => select T s) (poolMeasure n D) (sampleMeasure n D) :=
  measurePreserving_pi _ _ (fun i : Fin n => measurePreserving_eval (fun _ : Bool => D) (s i))

theorem integral_select {n : ℕ} (D : Measure Observation) [IsProbabilityMeasure D]
    (s : Selector n) {f : Sample n → ℝ} (hf : Measurable f) :
    (∫ T, f (select T s) ∂poolMeasure n D) = ∫ z, f z ∂sampleMeasure n D := by
  rw [← (measurePreserving_select D s).map_eq, integral_map (measurable_select s).aemeasurable
    hf.aestronglyMeasurable]

theorem measurable_selectorMean {n : ℕ} {X : Type*} [MeasurableSpace X]
    (f : X → Selector n → ℝ) (hf : ∀ s, Measurable (fun x => f x s)) :
    Measurable (fun x => selectorMean (f x)) := by
  unfold selectorMean
  exact (Finset.measurable_sum _ (fun s _ => hf s)).div_const _

namespace Learner

theorem measurable_mass {n : ℕ} (a : Learner n) {X : Type*} [MeasurableSpace X]
    {z : X → Sample n} {t : X → ℝ} (hz : Measurable z) (ht : Measurable t) :
    Measurable (fun x => a.mass (z x) (t x)) := by
  classical
  unfold mass
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite
    (measurableSet_eq_fun ((a.measurable_threshold i).comp hz) ht)
    ((a.measurable_weight i).comp hz) measurable_const

theorem measurable_poolInformation {n : ℕ} (a : Learner n) :
    Measurable a.poolInformation := by
  unfold poolInformation
  apply measurable_selectorMean
  intro s
  apply Finset.measurable_sum
  intro i _
  have hs := measurable_select s
  have ht := (a.measurable_threshold i).comp hs
  exact ((a.measurable_weight i).comp hs).mul
    (Real.measurable_log.comp ((a.measurable_mass hs ht).div
      (measurable_selectorMean _ (fun v => a.measurable_mass (measurable_select v) ht))))

theorem mass_nonneg {n : ℕ} (a : Learner n) (z : Sample n) (t : ℝ) : 0 ≤ a.mass z t := by
  unfold mass
  exact Finset.sum_nonneg fun i _ => by split; exact a.weight_nonneg z i; exact le_rfl

theorem mass_le_one {n : ℕ} (a : Learner n) (z : Sample n) (t : ℝ) : a.mass z t ≤ 1 := by
  rw [← a.weight_sum z]
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_rfl
  · exact a.weight_nonneg z i

theorem weight_le_mass {n : ℕ} (a : Learner n) (z : Sample n) (i : Fin a.outcomes) :
    a.weight z i ≤ a.mass z (a.threshold z i) := by
  classical
  unfold mass
  simpa using (Finset.single_le_sum (s := Finset.univ)
    (f := fun j => if a.threshold z j = a.threshold z i then a.weight z j else 0)
    (fun j _ => by split; exact a.weight_nonneg z j; exact le_rfl) (Finset.mem_univ i))

theorem abs_poolInformation_le {n : ℕ} (a : Learner n) (T : Pool n) :
    |a.poolInformation T| ≤ a.outcomes * (1 + Fintype.card (Selector n)) := by
  let N : ℝ := Fintype.card (Selector n)
  have hN : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast Fintype.card_pos (α := Selector n)
  unfold poolInformation selectorMean
  apply (abs_div _ _).trans_le
  rw [abs_of_pos hN]
  apply (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hN.le).trans
  calc
    _ ≤ (∑ _ : Selector n, (a.outcomes : ℝ) * (1 + N)) / N := by
      apply div_le_div_of_nonneg_right _ hN.le
      apply Finset.sum_le_sum
      intro s _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      have he : (∑ _ : Fin a.outcomes, (1 + N)) = a.outcomes * (1 + N) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← he]
      apply Finset.sum_le_sum
      intro i _
      let z := select T s
      let t := a.threshold z i
      let w := a.weight z i
      let p := a.mass z t
      let q := selectorMean (fun v => a.mass (select T v) t)
      change |w * Real.log (p / q)| ≤ 1 + N
      have hw := a.weight_nonneg z i
      rcases hw.eq_or_lt with hw | hw
      · rw [show w = 0 from hw.symm, zero_mul, abs_zero]
        positivity
      have hwp : w ≤ p := a.weight_le_mass z i
      have hp : 0 < p := hw.trans_le hwp
      have hp1 : p ≤ 1 := a.mass_le_one z t
      have hqp : p / N ≤ q := div_le_div_of_nonneg_right
        (Finset.single_le_sum (f := fun v => a.mass (select T v) t)
          (fun v _ => a.mass_nonneg (select T v) t) (Finset.mem_univ s)) hN.le
      have hq := (div_pos hp hN).trans_le hqp
      have hq1 : q ≤ 1 :=
        (selectorMean_mono (fun v => a.mass_le_one (select T v) t)).trans
          (le_of_eq (selectorMean_const 1))
      have hup : p / q ≤ N := by
        rw [div_le_iff₀ hq, mul_comm]
        exact (div_le_iff₀ hN).mp hqp
      have hlow : w ≤ p / q := hwp.trans (le_div_iff₀ hq |>.mpr (by nlinarith))
      have hlog := Real.log_le_log hw hlow
      have hlo := mul_le_mul_of_nonneg_left hlog hw.le
      have hneg := Real.abs_log_mul_self_lt w hw (hwp.trans hp1)
      have hh := (Real.log_le_log (div_pos hp hq) hup).trans (Real.log_le_self hN.le)
      have hu := mul_le_mul_of_nonneg_left hh hw.le
      exact abs_le.mpr ⟨by linarith [(abs_lt.mp hneg).1], by nlinarith⟩
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hN.ne']

theorem integrable_poolInformation {n : ℕ} (a : Learner n) (D : Measure Observation)
    [IsProbabilityMeasure D] : Integrable a.poolInformation (poolMeasure n D) :=
  Integrable.of_bound a.measurable_poolInformation.aestronglyMeasurable _
    (Filter.Eventually.of_forall (fun T => by
      rw [Real.norm_eq_abs]
      exact a.abs_poolInformation_le T))

end Learner
end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Charges.lean =====
section
/-! Measuring how much of a path can change when one selected row is replaced. -/


open MeasureTheory
open scoped BigOperators

namespace SteinkeZakynthinou

def windowHasRow {n : ℕ} (z : Sample n) (θ : Fin (cycleSize n)) (i : Fin n) (t : Tree) : Prop :=
  ∃ q : t.Path, cutAt z Fin.val Fin.val_injective (shiftedRank n θ (t.position q)) = some i

noncomputable instance {n : ℕ} (z : Sample n) (θ : Fin (cycleSize n)) (i : Fin n) (t : Tree) :
    Decidable (windowHasRow z θ i t) := Classical.propDecidable _

noncomputable def ownDepths {n : ℕ} (z : Sample n) (d : Draw n) (i : Fin n) : Finset ℕ :=
  (sampleTree n).activeDepths d.2 (windowHasRow z d.1 i)

noncomputable def drawCharge {n : ℕ} (z : Sample n) (d : Draw n) (i : Fin n) : ℝ := by
  classical
  exact drawWeight z d *
    ((if (localDrawCode z d).1.1 = some i then Real.log 2 / 2 else 0) +
      1 / (n : ℝ) * ∑ j ∈ ownDepths z d i, ((4 / 3 : ℝ) ^ j)^2)

noncomputable def ownCharge {n : ℕ} (z : Sample n) (i : Fin n) : ℝ :=
  ∑ d : Draw n, drawCharge z d i

theorem drawCharge_nonneg {n : ℕ} (z : Sample n) (d : Draw n) (i : Fin n) :
    0 ≤ drawCharge z d i := by
  unfold drawCharge
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact mul_nonneg (drawWeight_nonneg _ _) (add_nonneg (by split <;> positivity)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

theorem sampleTree_span_bounds {n : ℕ} (p : (sampleTree n).Path) (j : ℕ)
    (hj : j < ((sampleTree n).spans p).length) :
    ∃ b k, ((sampleTree n).spans p)[j] = Tree.balanced b k ∧
      0 < k ∧ 2^j * k ≤ 2 * n + 1 ∧ b + k < cycleSize n ∧
      b ≤ (sampleTree n).position p ∧ (sampleTree n).position p ≤ b + k := by
  obtain ⟨b,k,hbk,hk,hs⟩ := Tree.spans_balanced 0 (2 * n + 1) p j hj
  have hmem : Tree.balanced b k ∈ (sampleTree n).spans p := hbk ▸ List.getElem_mem hj
  obtain ⟨last, hl⟩ := Tree.balanced_position_surj b k (b+k) (Nat.le_add_right _ _) le_rfl
  obtain ⟨path, hpath⟩ := (sampleTree n).span_position_mem p _ hmem last
  have hmax : (sampleTree n).position path ≤ 2 * n + 1 :=
    (Tree.balanced_position_bounds 0 (2 * n + 1) path).2.trans (by omega)
  obtain ⟨r, hr⟩ := (sampleTree n).position_mem_span p _ hmem
  have hp := Tree.balanced_position_bounds b k r
  rw [hr] at hp
  rw [hl] at hpath
  exact ⟨b,k,hbk,hk,hs,(show b+k < 2*n+1+1 by omega),hp.1,hp.2⟩

theorem internal_power_two_le {n : ℕ} (hn : 0 < n) (p : (sampleTree n).Path)
    (j : ℕ) (hj : j < ((sampleTree n).spans p).length) : 2^j ≤ 4 * n := by
  obtain ⟨b,k,_,hk,h,_,_,_⟩ := sampleTree_span_bounds p j hj
  exact (Nat.le_mul_of_pos_right _ hk).trans (h.trans (by omega))

private theorem gap_eq_of_no_active_window {n : ℕ} (T : Pool n) (s : Selector n) (i : Fin n)
    (θ₀ θ₁ : Fin (cycleSize n)) (p : (sampleTree n).Path)
    (hcode : auxCode (branchSample T s i false) (branchSelector s i false) (θ₀,p) =
      auxCode (branchSample T s i true) (branchSelector s i true) (θ₁,p))
    (j : ℕ) (hj : j < ((sampleTree n).spans p).length)
    (h : ¬ (windowHasRow (branchSample T s i false) θ₀ i ((sampleTree n).spans p)[j] ∨
          windowHasRow (branchSample T s i true) θ₁ i ((sampleTree n).spans p)[j])) :
    (((sampleTree n).spans p)[j]).gap
      (shiftedCost (branchSample T s i false) Fin.val Fin.val_injective θ₀) =
    (((sampleTree n).spans p)[j]).gap
      (shiftedCost (branchSample T s i true) Fin.val Fin.val_injective θ₁) := by
  let path := (sampleTree n).position p
  let p' := cycleIndex n path
  let a₀ := drawPosition (θ₀,p)
  let a₁ := drawPosition (θ₁,p)
  have ha := shared_code_anchor T s i (θ₀,p) (θ₁,p) hcode
  have hθ₀ : θ₀ = a₀ - p' := draw_shift_eq (θ₀,p)
  have hθ₁ : θ₁ = a₁ - p' := draw_shift_eq (θ₁,p)
  obtain ⟨l,k,hw,_,_,hlu,hl,hu⟩ := sampleTree_span_bounds p j hj
  let l' : Fin (cycleSize n) := ⟨l, (Nat.le_add_right _ _).trans_lt hlu⟩
  let u' : Fin (cycleSize n) := ⟨l+k, hlu⟩
  have hpR : path < cycleSize n := lt_of_le_of_lt hu hlu
  have hp' : p'.val = path := Nat.mod_eq_of_lt hpR
  have hwin (b : Bool) (θ a : Fin (cycleSize n)) (hθ : θ = a - p')
      (hn : ¬ windowHasRow (branchSample T s i b) θ i ((sampleTree n).spans p)[j]) :
      ∀ r, l' ≤ r → r ≤ u' → branchCut T s i b (a + (r - p')) ≠ some i := by
    intro r hrl hru he
    obtain ⟨q,hq⟩ := Tree.balanced_position_surj l k r.val hrl hru
    apply hn
    rw [hw]
    use q
    rw [hq, hθ, shiftedCut_eq_branchCut, cycleIndex_val]
    exact he
  obtain ⟨c,hc⟩ := shiftedCost_eq_add_on_inactive T s i a₀ a₁ p' l' u'
    (by change l ≤ p'.val; rw [hp']; exact hl)
    (by change p'.val ≤ l+k; rw [hp']; exact hu) ha
    (hwin false θ₀ a₀ hθ₀ (fun hh => h (Or.inl hh)))
    (hwin true θ₁ a₁ hθ₁ (fun hh => h (Or.inr hh)))
  apply Tree.gap_eq_of_leaf_eq_add _ _ _ c
  rw [hw]
  intro q
  have hq := Tree.balanced_position_bounds l k q
  let r : Fin (cycleSize n) := ⟨_, hq.2.trans_lt hlu⟩
  exact hθ₀.symm ▸ hθ₁.symm ▸ hc r hq.1 hq.2

theorem shared_draw_log_le {n : ℕ} (hn : 0 < n) (T : Pool n) (s : Selector n) (i : Fin n)
    (θ₀ θ₁ : Fin (cycleSize n)) (p : (sampleTree n).Path)
    (h : auxCode (branchSample T s i false) (branchSelector s i false) (θ₀,p) =
      auxCode (branchSample T s i true) (branchSelector s i true) (θ₁,p)) :
    |Real.log (drawWeight (branchSample T s i false) (θ₀,p)) -
      Real.log (drawWeight (branchSample T s i true) (θ₁,p))| ≤
      (∑ j ∈ ownDepths (branchSample T s i false) (θ₀,p) i ∪
        ownDepths (branchSample T s i true) (θ₁,p) i, (4 / 3 : ℝ)^j) /
          (32 * Real.sqrt n) := by
  classical
  let z₀ := branchSample T s i false
  let z₁ := branchSample T s i true
  let c := shiftedCost z₀ Fin.val Fin.val_injective θ₀
  let d := shiftedCost z₁ Fin.val Fin.val_injective θ₁
  let active := fun q => windowHasRow z₀ θ₀ i q ∨ windowHasRow z₁ θ₁ i q
  have he : (sampleTree n).activeDepths p active =
      ownDepths z₀ (θ₀,p) i ∪ ownDepths z₁ (θ₁,p) i := by
    ext j
    simp only [Tree.mem_activeDepths, ownDepths, Finset.mem_union, active]
    exact exists_or
  rw [← he]
  have hh (j : ℕ) : |c j - d j| ≤ 3 := by
    have hh := abs_cost_difference_le T s i (drawPosition (θ₀,p)) (drawPosition (θ₁,p))
      (cycleIndex n ((sampleTree n).position p)) (shared_code_anchor T s i _ _ h) j
    rwa [← draw_shift_eq (θ₀,p), ← draw_shift_eq (θ₁,p)] at hh
  have hgap (j : ℕ) (hj : j < ((sampleTree n).spans p).length) :
      |(((sampleTree n).spans p)[j]).gap c - (((sampleTree n).spans p)[j]).gap d| ≤ 8 :=
    ((Tree.abs_gap_sub_le_of_leaf_le _ _ _ (by norm_num : (0 : ℝ) ≤ 3)
      (fun q => hh _))).trans (by norm_num)
  have hlog := (sampleTree n).abs_log_probability_sub_le c d hn p active hgap
    (fun j hj h₀ => gap_eq_of_no_active_window T s i θ₀ θ₁ p h j hj h₀)
  have hM : (cycleSize n : ℝ) ≠ 0 := by positivity
  unfold drawWeight
  rw [Real.log_div ((sampleTree n).probability_pos _ _ _ _).ne' hM,
    Real.log_div ((sampleTree n).probability_pos _ _ _ _).ne' hM]
  convert hlog using 1
  all_goals try (with_reducible_and_instances rfl)
  congr 1
  ring

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/AdjacentInformation.lean =====
section
/-! From the likelihood comparison to a pointwise neighboring-selector JS bound. -/


open scoped BigOperators

namespace SteinkeZakynthinou

private theorem drawWeight_pos {n : ℕ} (z : Sample n) (d : Draw n) :
    0 < drawWeight z d := div_pos (Tree.probability_pos _ _ _ _ _) (by positivity)

theorem log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
  linarith

theorem shared_draw_js_le {n : ℕ} (hn : 0 < n) (T : Pool n) (s : Selector n) (i : Fin n)
    (d₀ d₁ : Draw n)
    (h : auxCode (branchSample T s i false) (branchSelector s i false) d₀ =
      auxCode (branchSample T s i true) (branchSelector s i true) d₁) :
    jsTerm (drawWeight (branchSample T s i false) d₀) (drawWeight (branchSample T s i true) d₁) ≤
      drawCharge (branchSample T s i false) d₀ i + drawCharge (branchSample T s i true) d₁ i := by
  rcases d₀ with ⟨θ₀,p₀⟩
  rcases d₁ with ⟨θ₁,p₁⟩
  have hp : p₀ = p₁ := congrArg Prod.snd h
  subst p₁
  let z₀ := branchSample T s i false
  let z₁ := branchSample T s i true
  let p := drawWeight z₀ (θ₀,p₀)
  let q := drawWeight z₁ (θ₁,p₀)
  let l := ownDepths z₀ (θ₀,p₀) i
  let r := ownDepths z₁ (θ₁,p₀) i
  let e := fun j : ℕ => ((4 / 3 : ℝ)^j)^2
  let X := ∑ j ∈ l, e j
  let Y := ∑ j ∈ r, e j
  have hp := drawWeight_pos z₀ (θ₀,p₀)
  have hq := drawWeight_pos z₁ (θ₁,p₀)
  have hX : 0 ≤ X := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hY : 0 ≤ Y := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr hnR
  have hlog := shared_draw_log_le hn T s i θ₀ θ₁ p₀ h
  change |Real.log p - Real.log q| ≤ (∑ j ∈ l ∪ r, (4 / 3 : ℝ)^j) / _ at hlog
  have hg := sum_growth_le_of_internalDepth hn (l ∪ r) (fun j hj => by
    rw [Finset.mem_union] at hj
    have hdepth : j < ((sampleTree n).spans p₀).length := by
      rcases hj with h₀ | h₁
      · exact (Tree.mem_activeDepths.mp (show j ∈ (sampleTree n).activeDepths p₀
          (windowHasRow z₀ θ₀ i) from h₀)).choose
      · exact (Tree.mem_activeDepths.mp (show j ∈ (sampleTree n).activeDepths p₀
          (windowHasRow z₁ θ₁ i) from h₁)).choose
    exact internal_power_two_le hn p₀ j hdepth)
  have hquarter : |Real.log p - Real.log q| ≤ 1 / 4 :=
    hlog.trans ((div_le_iff₀ (by positivity)).mpr (by convert hg using 1 <;> first | ring | rfl))
  have htransport (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
      (h : Real.log u - Real.log v ≤ 1/4) : u ≤ 2 * v := by
    apply (Real.log_le_log_iff hu (by positivity)).mp
    rw [Real.log_mul (by norm_num) hv.ne']
    linarith [log_two_ge_half]
  have hpq : p ≤ 2 * q := htransport p q hp hq (abs_le.mp hquarter).2
  have hqp : q ≤ 2 * p := htransport q p hq hp (by linarith [(abs_le.mp hquarter).1])
  have hsq : (Real.log p - Real.log q)^2 ≤ (∑ j ∈ l ∪ r, e j) / (64 * n) := by
    have h₀ := pow_le_pow_left₀ (abs_nonneg _) hlog 2
    rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt hnR.le] at h₀
    refine h₀.trans ?_
    have h₁ := sq_sum_growth_le (l ∪ r)
    apply (div_le_iff₀ (by positivity)).mpr
    have he : (∑ j ∈ l ∪ r, e j) / (64 * (n : ℝ)) * (32^2 * n) =
        16 * ∑ j ∈ l ∪ r, e j := by field_simp; ring
    rw [he]
    exact h₁
  have hsum : (∑ j ∈ l ∪ r, e j) ≤ X + Y := by
    change (∑ j ∈ l ∪ r, e j) ≤ (∑ j ∈ l, e j) + ∑ j ∈ r, e j
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hrel : (p+q) * (X+Y) ≤ 3 * (p*X + q*Y) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hqp) hX, mul_nonneg (sub_nonneg.mpr hpq) hY]
  have hB : 0 ≤ p*X + q*Y := add_nonneg (mul_nonneg hp.le hX) (mul_nonneg hq.le hY)
  calc
    _ ≤ (p+q) * (Real.log p - Real.log q)^2 / 2 := jsTerm_le_log_sq hp hq
    _ ≤ (p+q) * ((X + Y) / (64 * n)) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hsq.trans (div_le_div_of_nonneg_right hsum (by positivity))) (by positivity)) (by norm_num)
    _ ≤ (p * X + q * Y) / n := by
      rw [← mul_div_assoc, div_div]
      apply (div_le_iff₀ (by positivity)).mpr
      have he : (p * X + q * Y) / n * (64 * n * 2) = 128 * (p*X + q*Y) := by field_simp; ring
      rw [he]
      linarith
    _ ≤ _ := by
      change _ ≤ p * (_ + 1 / (n : ℝ) * X) + q * (_ + 1 / (n : ℝ) * Y)
      have hl : 0 ≤ Real.log 2 / 2 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
      have h₀ : 0 ≤ (if (localDrawCode z₀ (θ₀,p₀)).1.1 = some i then Real.log 2 / 2 else 0) := by split <;> positivity
      have h₁ : 0 ≤ (if (localDrawCode z₁ (θ₁,p₀)).1.1 = some i then Real.log 2 / 2 else 0) := by split <;> positivity
      have he : (p * X + q * Y) / n = p * (1 / (n : ℝ) * X) + q * (1 / (n : ℝ) * Y) := by ring
      rw [he]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₀) hp.le)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₁) hq.le)

private noncomputable def chargeMass {n : ℕ} (T : Pool n) (s : Selector n)
    (i : Fin n) (a : AuxCode n) : ℝ := by
  classical
  exact ∑ d : Draw n, if auxCode (select T s) s d = a then drawCharge (select T s) d i else 0

private theorem chargeMass_at_code {n : ℕ} (T : Pool n) (s : Selector n)
    (i : Fin n) (d : Draw n) :
    chargeMass T s i (auxCode (select T s) s d) = drawCharge (select T s) d i := by
  classical
  unfold chargeMass
  simp only [(auxCode_injective _ _).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem chargeMass_nonneg {n : ℕ} (T : Pool n) (s : Selector n)
    (i : Fin n) (a : AuxCode n) : 0 ≤ chargeMass T s i a := by
  unfold chargeMass
  exact Finset.sum_nonneg fun d _ => by split; exact drawCharge_nonneg _ _ _; exact le_rfl

private theorem sum_chargeMass {n : ℕ} (T : Pool n) (s : Selector n) (i : Fin n) :
    (∑ a, chargeMass T s i a) = ownCharge (select T s) i := by
  classical
  unfold chargeMass ownCharge
  rw [Finset.sum_comm]
  simp

theorem sum_adjacent_js_le {n : ℕ} (hn : 0 < n) (T : Pool n) (s : Selector n) (i : Fin n) :
    (∑ a, jsTerm (auxMass T (Function.update s i false) a)
      (auxMass T (Function.update s i true) a)) ≤
      ownCharge (select T (Function.update s i false)) i +
      ownCharge (select T (Function.update s i true)) i := by
  classical
  let b₀ := Function.update s i false
  let b₁ := Function.update s i true
  rw [← sum_chargeMass T b₀ i, ← sum_chargeMass T b₁ i, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  change jsTerm (auxMass T b₀ a) (auxMass T b₁ a) ≤ chargeMass T b₀ i a + chargeMass T b₁ i a
  have hsingle (b : Bool) (d : Draw n)
      (h : auxCode (branchSample T s i b) (branchSelector s i b) d ∉
        Set.range (auxCode (branchSample T s i (!b)) (branchSelector s i (!b)))) :
      drawWeight (branchSample T s i b) d * Real.log 2 / 2 ≤ drawCharge (branchSample T s i b) d i := by
    have he : (localDrawCode (branchSample T s i b) d).1.1 = some i := by
      by_contra hn
      exact h (code_mem_other_of_ne T s i b d hn)
    unfold drawCharge
    rw [if_pos he, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (drawWeight_nonneg _ _)
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  by_cases h₀ : a ∈ Set.range (auxCode (select T b₀) b₀)
  · obtain ⟨d₀,ha₀⟩ := h₀
    by_cases h₁ : a ∈ Set.range (auxCode (select T b₁) b₁)
    · obtain ⟨d₁,ha₁⟩ := h₁
      rw [← ha₀, auxMass_at_code, chargeMass_at_code, ha₀, ← ha₁, auxMass_at_code, chargeMass_at_code]
      exact shared_draw_js_le hn T s i d₀ d₁ (ha₀.trans ha₁.symm)
    · rw [auxMass_eq_zero_of_not_mem_range T b₁ a h₁, ← ha₀, auxMass_at_code, chargeMass_at_code,
        jsTerm_zero_right (drawWeight_nonneg _ _)]
      exact (hsingle false d₀ (ha₀.symm ▸ h₁)).trans (le_add_of_nonneg_right (chargeMass_nonneg _ _ _ _))
  · rw [auxMass_eq_zero_of_not_mem_range T b₀ a h₀, jsTerm_comm]
    by_cases h₁ : a ∈ Set.range (auxCode (select T b₁) b₁)
    · obtain ⟨d₁,ha₁⟩ := h₁
      rw [← ha₁, auxMass_at_code, chargeMass_at_code, jsTerm_zero_right (drawWeight_nonneg _ _)]
      exact (hsingle true d₁ (ha₁.symm ▸ h₀)).trans (le_add_of_nonneg_left (chargeMass_nonneg _ _ _ _))
    · rw [auxMass_eq_zero_of_not_mem_range T b₁ a h₁, jsTerm_zero_right le_rfl]
      simp only [zero_mul, zero_div]
      exact add_nonneg (chargeMass_nonneg _ _ _ _) (chargeMass_nonneg _ _ _ _)

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Averaging.lean =====
section
/-! Summing each selected row's charge in the original iid pool. -/


open MeasureTheory SteinkeZakynthinou.Learner
open scoped BigOperators

namespace SteinkeZakynthinou

private theorem sum_depths_eq_sum_fin {n : ℕ} (z : Sample n) (d : Draw n) (i : Fin n)
    (f : ℕ → ℝ) :
    (∑ j ∈ ownDepths z d i, f j) =
      ∑ j : Fin ((sampleTree n).spans d.2).length,
        if windowHasRow z d.1 i ((sampleTree n).spans d.2)[j.val] then f j.val else 0 := by
  classical
  let J := Fin ((sampleTree n).spans d.2).length
  let u : Finset J := Finset.univ.filter (fun j =>
    windowHasRow z d.1 i ((sampleTree n).spans d.2)[j.val])
  have he : u.map Fin.valEmbedding = ownDepths z d i := by
    ext j
    simp only [u, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      ownDepths, Tree.mem_activeDepths]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨k.isLt,hk⟩
    · rintro ⟨hj,h⟩
      exact ⟨⟨j,hj⟩,h,rfl⟩
  rw [← he, Finset.sum_map]
  exact Finset.sum_filter _ _

private theorem measurableSet_cutAt_eq_some {n : ℕ} (r : Fin (n + 1)) (i : Fin n) :
    MeasurableSet {z : Sample n | cutAt z Fin.val Fin.val_injective r = some i} := by
  unfold cutAt
  cases h : finSuccEquivLast r with
  | none => simp
  | some k =>
    simpa only [Option.map_some, Option.some.injEq, Set.preimage, Set.mem_singleton_iff] using
      (measurable_sortedRows Fin.val Fin.val_injective k) (measurableSet_singleton i)

private theorem measurableSet_windowHasRow {n : ℕ} (θ : Fin (cycleSize n)) (i : Fin n) (t : Tree) :
    MeasurableSet {z : Sample n | windowHasRow z θ i t} := by
  have he : {z : Sample n | windowHasRow z θ i t} = ⋃ q : t.Path,
      {z : Sample n | cutAt z Fin.val Fin.val_injective (shiftedRank n θ (t.position q)) = some i} := by
    ext z
    simp [windowHasRow]
  rw [he]
  exact MeasurableSet.iUnion (fun _ => measurableSet_cutAt_eq_some _ _)

theorem measurable_drawCharge {n : ℕ} (d : Draw n) (i : Fin n) :
    Measurable (fun z : Sample n => drawCharge z d i) := by
  classical
  unfold drawCharge
  have he (z : Sample n) : (localDrawCode z d).1.1 =
      cutAt z Fin.val Fin.val_injective (foldRank n (drawPosition d)) := by
    simp [localDrawCode, localCutEquiv, foldEquiv, cutEquiv_apply]
  simp only [he, sum_depths_eq_sum_fin]
  apply (measurable_drawWeight d).mul
  refine (Measurable.ite (measurableSet_cutAt_eq_some _ _) measurable_const measurable_const).add
    (measurable_const.mul ?_)
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.ite (measurableSet_windowHasRow _ _ _) measurable_const measurable_const

theorem measurable_ownCharge {n : ℕ} (i : Fin n) : Measurable (fun z : Sample n => ownCharge z i) :=
  Finset.measurable_sum _ fun d _ => measurable_drawCharge d i

private theorem sum_window_indicator_le {n : ℕ} (z : Sample n) (θ : Fin (cycleSize n)) (t : Tree) :
    (∑ i : Fin n, if windowHasRow z θ i t then (1 : ℕ) else 0) ≤ Fintype.card t.Path := by
  classical
  let f := fun q : t.Path => cutAt z Fin.val Fin.val_injective (shiftedRank n θ (t.position q))
  have h₀ : (Finset.univ.filter (fun i => windowHasRow z θ i t)).card ≤
      (Finset.univ.image f).card := by
    apply Finset.card_le_card_of_injOn Option.some
    · intro i hi
      obtain ⟨q,hq⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,hq⟩
    · intro _ _ _ _ he
      exact Option.some.inj he
  rw [Finset.sum_boole]
  exact h₀.trans ((Finset.card_image_le).trans_eq Finset.card_univ)

private theorem sum_draw_depthCharge_le {n : ℕ} (hn : 0 < n) (z : Sample n) (d : Draw n) :
    (∑ i : Fin n, ∑ j ∈ ownDepths z d i, ((4 / 3 : ℝ)^j)^2) ≤ 72 * n := by
  classical
  let len := ((sampleTree n).spans d.2).length
  have hnR : (0 : ℝ) ≤ n := by positivity
  have hDepth (j : Fin len) :
      (∑ i : Fin n, if windowHasRow z d.1 i ((sampleTree n).spans d.2)[j.val]
        then ((4 / 3 : ℝ)^j.val)^2 else 0) ≤ 8 * n * (((4 / 3 : ℝ)^j.val)^2 * (1 / 2 : ℝ)^j.val) := by
    let t := ((sampleTree n).spans d.2)[j.val]
    let E := ((4 / 3 : ℝ)^j.val)^2
    have hc := sum_window_indicator_le z d.1 t
    have h1 : (∑ i : Fin n, if windowHasRow z d.1 i t then E else 0) =
        (∑ i : Fin n, ((if windowHasRow z d.1 i t then 1 else 0 : ℕ) : ℝ)) * E := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by split <;> simp_all
    change (∑ i : Fin n, if windowHasRow z d.1 i t then E else 0) ≤ _
    rw [h1, ← Nat.cast_sum]
    obtain ⟨l,k,ht,hk,hdepth,_,_,_⟩ := sampleTree_span_bounds d.2 j.val j.isLt
    have hcard : Fintype.card t.Path = k + 1 := by
      change t = Tree.balanced l k at ht
      rw [ht]
      exact (Fintype.card_congr (Tree.balancedPositionEquiv l k)).trans (Fintype.card_fin _)
    have hk' : (2 : ℕ)^j.val * (k + 1) ≤ 8*n := by
      have hh := internal_power_two_le hn d.2 j.val j.isLt
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hreal : (k + 1 : ℝ) ≤ 8 * n * (1 / 2 : ℝ)^j.val := by
      rw [one_div_pow, mul_one_div]
      apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast (by simpa [mul_comm] using hk')
    rw [hcard] at hc
    have hcast : ((∑ i : Fin n, if windowHasRow z d.1 i t then (1 : ℕ) else 0 : ℕ) : ℝ) ≤ k + 1 := by
      exact_mod_cast hc
    calc
      _ ≤ (k + 1 : ℝ) * E := mul_le_mul_of_nonneg_right hcast (by positivity)
      _ ≤ (8 * n * (1 / 2 : ℝ)^j.val) * E := mul_le_mul_of_nonneg_right hreal (by positivity)
      _ = _ := by dsimp [E]; ring
  simp only [sum_depths_eq_sum_fin]
  rw [Finset.sum_comm]
  have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hDepth j)
  apply h.trans
  rw [← Finset.mul_sum]
  have hdecay := sum_depth_decay_le len
  rw [← Fin.sum_univ_eq_sum_range] at hdecay
  have hfin := mul_le_mul_of_nonneg_left hdecay (by positivity : 0 ≤ 8 * (n : ℝ))
  convert hfin using 1
  all_goals try (with_reducible_and_instances rfl)
  ring

private theorem sum_anchor_indicator_le {n : ℕ} (q : Option (Fin n)) :
    (∑ i : Fin n, if q = some i then Real.log 2 / 2 else 0) ≤ 1 := by
  cases q with
  | none => simp
  | some j =>
    simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    linarith [Real.log_le_self (by norm_num : 0 ≤ (2 : ℝ))]

theorem sum_ownCharge_le {n : ℕ} (hn : 0 < n) (z : Sample n) :
    (∑ i : Fin n, ownCharge z i) ≤ 73 := by
  classical
  unfold ownCharge
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ d : Draw n, drawWeight z d * 73 := by
      apply Finset.sum_le_sum
      intro d _
      simp only [drawCharge, ← Finset.mul_sum, Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (drawWeight_nonneg _ _)
      have hd := sum_draw_depthCharge_le hn z d
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
      have hbound : 1 / (n : ℝ) * (∑ i : Fin n, ∑ j ∈ ownDepths z d i, ((4 / 3 : ℝ)^j)^2) ≤ 72 := by
        calc
          _ ≤ 1 / (n : ℝ) * (72 * n) := mul_le_mul_of_nonneg_left hd (by positivity)
          _ = _ := by field_simp
      linarith [sum_anchor_indicator_le (localDrawCode z d).1.1]
    _ = _ := by rw [← Finset.sum_mul, sum_drawWeight, one_mul]

theorem integrable_ownCharge {n : ℕ} (hn : 0 < n) (D : Measure Observation) [IsProbabilityMeasure D]
    (i : Fin n) : Integrable (fun z : Sample n => ownCharge z i) (sampleMeasure n D) := by
  apply Integrable.of_bound (measurable_ownCharge i).aestronglyMeasurable 73
  apply Filter.Eventually.of_forall
  intro z
  have hn₀ : ∀ j : Fin n, 0 ≤ ownCharge z j :=
    fun j => Finset.sum_nonneg (fun d _ => drawCharge_nonneg z d j)
  rw [Real.norm_eq_abs, abs_of_nonneg (hn₀ i)]
  exact (Finset.single_le_sum (fun j _ => hn₀ j) (Finset.mem_univ i)).trans (sum_ownCharge_le hn z)

noncomputable def poolCharge {n : ℕ} (T : Pool n) : ℝ :=
  ∑ i : Fin n, selectorMean (fun s => ownCharge (select T (Function.update s i false)) i +
    ownCharge (select T (Function.update s i true)) i)

theorem auxInfo_le_poolCharge {n : ℕ} (hn : 0 < n) (T : Pool n) :
    channelInfo (auxMass T) ≤ poolCharge T :=
  (channelInfo_le_js _ (auxMass_nonneg T)).trans
    (Finset.sum_le_sum fun i _ => selectorMean_mono (fun s => sum_adjacent_js_le hn T s i))

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/RankCode.lean =====
section
/-! Information cost of revealing the first selected entry of an ordered query. -/


open scoped BigOperators

namespace SteinkeZakynthinou

open Learner (selectorMean)

/-- A finite change-of-measure estimate for a nonnegative likelihood
over the fair selector and a strictly positive comparison weight. -/
theorem selectorMean_mul_log_le_gap {n : ℕ} (f w : Selector n → ℝ)
    (hf : ∀ s, 0 ≤ f s) (hw : ∀ s, 0 < w s) :
    selectorMean (fun s => f s * Real.log (w s)) ≤
      entropyGap f + selectorMean f * Real.log (selectorMean w) := by
  let a := selectorMean f
  let b := selectorMean w
  have ha : 0 ≤ a := selectorMean_nonneg hf
  have hb : 0 < b := by
    unfold b selectorMean
    exact div_pos (Finset.sum_pos (fun s _ => hw s) Finset.univ_nonempty) (by positivity)
  rcases ha.eq_or_lt with ha0 | ha
  · have hf0 (s : Selector n) : f s = 0 :=
      eq_zero_of_selectorMean_eq_zero hf ha0.symm s
    have he : selectorMean f = 0 := ha0.symm
    simp [entropyGap, hf0, he, selectorMean_const, entropyTerm]
  let r := fun s => (a / b) * w s
  have hr : ∀ s, 0 < r s := fun s => mul_pos (div_pos ha hb) (hw s)
  have hm : selectorMean r = a := by
    have he : r = fun s => w s * (a / b) := by
      funext s
      exact mul_comm _ _
    rw [he, selectorMean_mul_const]
    change b * (a / b) = a
    rw [mul_comm b, div_mul_cancel₀ _ hb.ne']
  have hde (s : Selector n) :
      relativeTerm (f s) (r s) =
        entropyTerm (f s) - f s * (Real.log a - Real.log b) - f s * Real.log (w s) +
          r s - f s := by
    rw [relativeTerm_eq (fun h => (hr s).ne' h |>.elim)]
    by_cases hz : f s = 0
    · simp [hz, entropyTerm]
    rw [entropyTerm, Real.log_div hz (hr s).ne']
    have hlog : Real.log (r s) = Real.log a - Real.log b + Real.log (w s) := by
      dsimp [r]
      rw [Real.log_mul (div_pos ha hb).ne' (hw s).ne', Real.log_div ha.ne' hb.ne']
    rw [hlog]
    ring
  have hnonneg : 0 ≤ selectorMean (fun s => relativeTerm (f s) (r s)) :=
    selectorMean_nonneg (fun s => relativeTerm_nonneg (hf s) (hr s).le)
  simp only [hde, selectorMean_add, selectorMean_sub, selectorMean_mul_const, hm] at hnonneg
  change 0 ≤ selectorMean (fun s => entropyTerm (f s)) -
    a * (Real.log a - Real.log b) - selectorMean (fun s => f s * Real.log (w s)) + a - a at hnonneg
  unfold entropyGap
  change _ ≤ selectorMean (fun s => entropyTerm (f s)) - a * Real.log a + a * Real.log b
  linarith

noncomputable def revealRank {n : ℕ} {α : Type*} {d : ℕ}
    (p : Selector n → α → ℝ) (k : Selector n → α → Fin d)
    (s : Selector n) (ak : α × Fin d) : ℝ :=
  if ak.2 = k s ak.1 then p s ak.1 else 0

/-- An adaptive rank has bounded information once its exponential moment
is controlled for an independent fair selector. -/
theorem channelInfo_revealRank_le {n d : ℕ} {α : Type*} [Fintype α]
    (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a) (hsum : ∀ s, ∑ a, p s a = 1)
    (k : Selector n → α → Fin d)
    (hmoment : ∀ a, selectorMean (fun s => (3 / 2 : ℝ) ^ (k s a).val) ≤ 4) :
    channelInfo (revealRank p k) ≤ 2 * channelInfo p + Real.log 4 + Real.log 3 := by
  classical
  let w := fun i : Fin d => (3 / 2 : ℝ) ^ i.val
  let q := fun a => selectorMean (fun s => p s a)
  let r := fun ai : α × Fin d => q ai.1 * (1 / (3 * w ai.2))
  have hw : ∀ i, 0 < w i := by intro i; unfold w; positivity
  have hq : ∀ a, 0 ≤ q a := fun a => selectorMean_nonneg (fun s => hp s a)
  have hr : ∀ ai, 0 ≤ r ai := fun ai =>
    mul_nonneg (hq ai.1) (by have h := hw ai.2; positivity)
  have hqp {s : Selector n} {a : α} (h : p s a ≠ 0) : q a ≠ 0 :=
    fun he => h (eq_zero_of_selectorMean_eq_zero (fun s => hp s a) he s)
  have hz : ∀ s ai, r ai = 0 → revealRank p k s ai = 0 := by
    intro s ai h
    have hqa : q ai.1 = 0 := (mul_eq_zero.mp h).resolve_right
      (by have h := hw ai.2; positivity)
    simp [revealRank, eq_zero_of_selectorMean_eq_zero (fun s => hp s ai.1) hqa s]
  have hnonneg : ∀ s ai, 0 ≤ revealRank p k s ai := by
    intro s ai
    unfold revealRank
    split
    · exact hp s _
    · exact le_rfl
  have hqsum : ∑ a, q a = 1 := by
    unfold q
    rw [← selectorMean_sum]
    simp [hsum, selectorMean_const]
  have hrank : (∑ i : Fin d, (1 / (3 * w i))) ≤ 1 := by
    have he (i : ℕ) : 1 / (3 * (3 / 2 : ℝ)^i) = (2 / 3 : ℝ)^i / 3 := by
      rw [one_div, mul_inv, ← inv_pow]
      norm_num
      ring
    simp only [w, he, Fin.sum_univ_eq_sum_range, ← Finset.sum_div]
    have hh (m : ℕ) : (∑ i ∈ Finset.range m, (2 / 3 : ℝ)^i) = 3 * (1 - (2 / 3 : ℝ)^m) := by
      induction m with
      | zero => norm_num
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    rw [hh]
    have hh0 : 0 ≤ (2 / 3 : ℝ)^d := by positivity
    linarith
  have hrsum : (∑ ai, r ai) ≤ 1 := by
    simp only [Fintype.sum_prod_type, r, ← Finset.mul_sum]
    rw [← Finset.sum_mul, hqsum, one_mul]
    exact hrank
  have hsum_log (s : Selector n) :
      (∑ ai, relativeTerm (revealRank p k s ai) (r ai)) ≤
      (∑ a, relativeTerm (p s a) (q a)) + (∑ a, p s a * Real.log (w (k s a))) + Real.log 3 := by
    have he (a : α) (i : Fin d) :
        relativeTerm (revealRank p k s (a, i)) (r (a, i)) =
          (if i = k s a then relativeTerm (p s a) (q a) - q a +
            p s a * (Real.log (w i) + Real.log 3) else 0) + r (a, i) := by
      by_cases hi : i = k s a
      · simp only [revealRank, hi, if_pos]
        by_cases hh : p s a = 0
        · simp [hh, relativeTerm, InformationTheory.klFun_zero]
        have hqa := hqp hh
        have hra : r (a, k s a) ≠ 0 :=
          mul_ne_zero hqa (by have h := hw (k s a); positivity)
        have hd : p s a / r (a, k s a) = (p s a / q a) * (3 * w (k s a)) := by
          dsimp [r]
          field_simp [hqa, (hw (k s a)).ne']
        rw [relativeTerm_eq (fun hz => (hra hz).elim),
          relativeTerm_eq (fun hz => (hqa hz).elim), hd,
          Real.log_mul (div_ne_zero hh hqa) (mul_ne_zero (by norm_num) (hw (k s a)).ne'),
          Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (hw (k s a)).ne']
        ring
      · simp [revealRank, hi, relativeTerm, InformationTheory.klFun_zero]
    rw [Fintype.sum_prod_type]
    simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      sub_add, mul_add]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hqsum, ← Finset.sum_mul, hsum s, one_mul]
    rw [← Fintype.sum_prod_type r]
    linarith
  have hmean (a : α) :
      selectorMean (fun s => p s a * Real.log (w (k s a))) ≤
        entropyGap (fun s => p s a) + q a * Real.log 4 := by
    have hpw (s : Selector n) : 0 < w (k s a) := hw _
    have hb : 0 < selectorMean (fun s => w (k s a)) := by
      unfold selectorMean
      exact div_pos (Finset.sum_pos (fun s _ => hpw s) Finset.univ_nonempty) (by positivity)
    exact (selectorMean_mul_log_le_gap _ _ (fun s => hp s a) hpw).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (Real.log_le_log hb (hmoment a)) (hq a)) _)
  calc
    _ ≤ selectorMean (fun s => ∑ ai, relativeTerm (revealRank p k s ai) (r ai)) :=
      channelInfo_le_reference _ hnonneg r hr hz
    _ ≤ selectorMean (fun s => (∑ a, relativeTerm (p s a) (q a)) +
        (∑ a, p s a * Real.log (w (k s a))) + Real.log 3) := selectorMean_mono hsum_log
    _ = channelInfo p + (∑ a, selectorMean (fun s => p s a * Real.log (w (k s a)))) +
        Real.log 3 := by
      rw [selectorMean_add, selectorMean_add, selectorMean_const, selectorMean_sum (f := fun s a =>
        p s a * Real.log (w (k s a))), channelInfo_eq p hp]
    _ ≤ _ := by
      have h := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hmean a)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hqsum, one_mul, ← channelInfo] at h
      linarith

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/SelectorAvoid.lean =====
section
/-! The fair selector skips the first k distinct pool entries with probability at most 2⁻ᵏ. -/


open SteinkeZakynthinou.Learner (selectorMean)
open scoped BigOperators

namespace SteinkeZakynthinou

def avoids {n : ℕ} (E : Finset (Slot n)) (s : Selector n) : Prop :=
  ∀ x ∈ E, s x.1 ≠ x.2

noncomputable instance {n : ℕ} (E : Finset (Slot n)) (s : Selector n) : Decidable (avoids E s) :=
  Classical.propDecidable _

private theorem bool_eq_of_ne_same (a b c : Bool) (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem selectorMean_avoids_le {n : ℕ} (E : Finset (Slot n)) :
    (selectorMean (fun s => if avoids E s then 1 else 0)) ≤ (1 / 2 : ℝ)^E.card := by
  classical
  by_cases h : ∃ s, avoids E s
  · obtain ⟨r,hr⟩ := h
    let A := {s : Selector n // avoids E s}
    have hinj : Function.Injective (fun x : E => x.val.1) := by
      intro a b hab
      change a.val.1 = b.val.1 at hab
      apply Subtype.ext
      exact Prod.ext hab (bool_eq_of_ne_same a.val.2 b.val.2 (r b.val.1)
        (fun h => hr a.val a.property (by rw [hab, h]))
        (fun h => hr b.val b.property h.symm))
    let write : A × (E → Bool) → Selector n := fun w i =>
      if h : ∃ x : E, x.val.1 = i then w.2 h.choose else w.1.val i
    have horigin (x : E) (w : A × (E → Bool)) : write w x.val.1 = w.2 x := by
      have he : ∃ y : E, y.val.1 = x.val.1 := ⟨x,rfl⟩
      unfold write
      rw [dif_pos he, hinj he.choose_spec]
    have hinj' : Function.Injective write := by
      intro w v h
      apply Prod.ext
      · apply Subtype.ext
        funext i
        by_cases he : ∃ x : E, x.val.1 = i
        · obtain ⟨x,hx⟩ := he
          rw [← hx]
          exact bool_eq_of_ne_same _ _ x.val.2 (w.1.property x.val x.property)
            (v.1.property x.val x.property)
        · have hi := congrFun h i
          change write w i = write v i at hi
          simpa only [write, dif_neg he] using hi
      · funext x
        have hi := congrFun h x.val.1
        rw [horigin, horigin] at hi
        exact hi
    have hc := Fintype.card_le_of_injective write hinj'
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hc
    have hcR : (Fintype.card A : ℝ) * (2 : ℝ)^E.card ≤ Fintype.card (Selector n) := by
      exact_mod_cast hc
    have hN : (0 : ℝ) < Fintype.card (Selector n) := by positivity
    unfold selectorMean
    rw [Finset.sum_boole, one_div_pow, div_le_div_iff₀ hN (by positivity), one_mul]
    change ((Finset.univ.filter (fun s => avoids E s)).card : ℝ) * _ ≤ _
    rw [← Fintype.card_subtype]
    exact hcR
  · have hh (s : Selector n) : ¬ avoids E s := fun hs => h ⟨s,hs⟩
    simp [hh, selectorMean_const]

def isSelected {n : ℕ} (s : Selector n) (x : Slot n) : Bool :=
  decide (s x.1 = x.2)

theorem first_rank_tail {n : ℕ} (l : List (Slot n)) (hl : l.Nodup) (k : ℕ) :
    selectorMean (fun s => if k ≤ l.findIdx (isSelected s) then 1 else 0) ≤ (1 / 2 : ℝ)^k := by
  classical
  by_cases hk : k ≤ l.length
  · let pre := l.take k
    let F := pre.toFinset
    have hF : F.card = k := by
      rw [List.toFinset_card_of_nodup (hl.take (i := k)), List.length_take, Nat.min_eq_left hk]
    conv_rhs => rw [← hF]
    apply (selectorMean_mono (g := fun s => if avoids F s then 1 else 0) ?_).trans
      (selectorMean_avoids_le F)
    intro s
    by_cases hs : k ≤ l.findIdx (isSelected s)
    · have hh : avoids F s := by
        intro x hx
        have hx' : x ∈ l.take k := List.mem_toFinset.mp hx
        obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hx'
        rw [List.getElem_take] at he
        have hj' : j < l.findIdx (isSelected s) := by
          have hc := List.length_take (l := l) (i := k)
          rw [Nat.min_eq_left hk] at hc
          exact lt_of_lt_of_le (hc ▸ hj) hs
        have hn := List.not_of_lt_findIdx hj'
        rw [he] at hn
        simpa [isSelected] using hn
      simp [hs, hh]
    · rw [if_neg hs]
      split <;> norm_num
  · have hh (s : Selector n) : ¬ k ≤ l.findIdx (isSelected s) := by
      exact fun h => hk (h.trans List.findIdx_le_length)
    simp [hh, selectorMean_const]

theorem first_rank_exp_moment {n d : ℕ} (l : List (Slot n)) (hl : l.Nodup) (hd : l.length < d) :
    selectorMean (fun s => (3 / 2 : ℝ)^l.findIdx (isSelected s)) ≤ 4 := by
  classical
  let k : Selector n → Fin d := fun s => ⟨l.findIdx (isSelected s),
    List.findIdx_le_length.trans_lt hd⟩
  have hf (s : Selector n) : (3 / 2 : ℝ)^l.findIdx (isSelected s) =
      ∑ j : Fin d, if k s = j then (3 / 2 : ℝ)^j.val else 0 := by
    simp [k]
  simp only [hf, selectorMean_sum]
  have hterm (j : Fin d) :
      selectorMean (fun s => if k s = j then (3 / 2 : ℝ)^j.val else 0) ≤ (3 / 4 : ℝ)^j.val := by
    have he : (fun s => if k s = j then (3 / 2 : ℝ)^j.val else 0) =
        (fun s => (if k s = j then (1 : ℝ) else 0) * (3 / 2 : ℝ)^j.val) := by
      funext s
      split <;> simp_all
    rw [he, selectorMean_mul_const, show (3 / 4 : ℝ) = (1 / 2) * (3 / 2) by norm_num, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (selectorMean_mono (g := fun s => if j.val ≤ l.findIdx (isSelected s) then 1 else 0) ?_).trans
      (first_rank_tail l hl j.val)
    intro s
    by_cases h : k s = j
    · have he := congrArg Fin.val h
      have hh : j.val ≤ l.findIdx (isSelected s) := le_of_eq he.symm
      simp [h, hh]
    · simp [h]
      split <;> norm_num
  apply (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j)).trans
  rw [Fin.sum_univ_eq_sum_range]
  have hgeom (m : ℕ) : (∑ j ∈ Finset.range m, (3 / 4 : ℝ)^j) = 4 * (1 - (3 / 4 : ℝ)^m) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hgeom]
  have hp : 0 ≤ (3 / 4 : ℝ)^d := by positivity
  linarith

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/Properization.lean =====
section
/-! Decoding a finite proper threshold from the auxiliary output and a rank. -/


open scoped BigOperators

namespace SteinkeZakynthinou

def slotFeature {n : ℕ} (T : Pool n) (x : Slot n) : ℝ := (slotObservation T x).1

def orderKey {n : ℕ} (T : Pool n) (descending : Bool) (x : Slot n) : ℝ ×ₗ ℕ :=
  toLex ((if descending then -slotFeature T x else slotFeature T x), slotTag x)

private theorem orderKey_injective {n : ℕ} (T : Pool n) (descending : Bool) :
    Function.Injective (orderKey T descending) :=
  fun _ _ h => slotTag_injective (congrArg (fun x : ℝ ×ₗ ℕ => (ofLex x).2) h)

def queryLE {n : ℕ} (T : Pool n) (descending : Bool) (x y : Slot n) : Prop :=
  orderKey T descending x ≤ orderKey T descending y

noncomputable instance {n : ℕ} (T : Pool n) (descending : Bool) : DecidableRel (queryLE T descending) :=
  fun _ _ => inferInstanceAs (Decidable (_ ≤ _))

instance {n : ℕ} (T : Pool n) (descending : Bool) : IsTrans (Slot n) (queryLE T descending) :=
  ⟨fun _ _ _ => le_trans⟩

instance {n : ℕ} (T : Pool n) (descending : Bool) : Std.Antisymm (queryLE T descending) :=
  ⟨fun _ _ h₁ h₂ => orderKey_injective T descending (le_antisymm h₁ h₂)⟩

instance {n : ℕ} (T : Pool n) (descending : Bool) : Std.Total (queryLE T descending) :=
  ⟨fun _ _ => le_total _ _⟩

theorem queryLE_feature {n : ℕ} (T : Pool n) (x y : Slot n) (d : Bool)
    (h : queryLE T d x y) : (if d then slotFeature T y ≤ slotFeature T x else slotFeature T x ≤ slotFeature T y) := by
  have hc := (Prod.Lex.toLex_le_toLex'.mp h).1
  cases d <;> simpa only [Bool.false_eq_true, Bool.true_eq, ite_true, ite_false, neg_le_neg_iff] using hc

noncomputable def querySlots {n : ℕ} (T : Pool n) (q : Option (Slot n)) : List (Slot n) := by
  classical
  exact match q with
  | none => Finset.univ.sort (queryLE T true)
  | some x =>
    if (slotObservation T x).2 then [] else
      (Finset.univ.filter (fun y => slotFeature T x < slotFeature T y)).sort (queryLE T false)

theorem querySlots_nodup {n : ℕ} (T : Pool n) (q : Option (Slot n)) :
    (querySlots T q).Nodup := by
  cases q with
  | none => simp [querySlots]
  | some x => simp only [querySlots]; split <;> simp

theorem querySlots_length {n : ℕ} (T : Pool n) (q : Option (Slot n)) :
    (querySlots T q).length ≤ 2 * n := by
  have hcard : Fintype.card (Slot n) = n * 2 := by simp [Slot]
  cases q with
  | none => simp [querySlots, hcard]; omega
  | some x =>
    simp only [querySlots]
    split
    · simp
    · rw [Finset.length_sort]
      have h := Finset.card_filter_le (s := (Finset.univ : Finset (Slot n)))
        (p := fun y => slotFeature T x < slotFeature T y)
      rw [Finset.card_univ, hcard] at h
      omega

noncomputable def properRank {n : ℕ} (T : Pool n) (s : Selector n) (a : AuxCode n) :
    Fin (2*n+1) :=
  ⟨(querySlots T a.1.1).findIdx (isSelected s),
    List.findIdx_le_length.trans_lt (Nat.lt_succ_of_le (querySlots_length T a.1.1))⟩

theorem properRank_moment {n : ℕ} (T : Pool n) (a : AuxCode n) :
    (Learner.selectorMean (fun s => (3 / 2 : ℝ)^(properRank T s a).val)) ≤ 4 :=
  first_rank_exp_moment (querySlots T a.1.1) (querySlots_nodup T a.1.1)
    (Nat.lt_succ_of_le (querySlots_length T a.1.1))

noncomputable def decodeThreshold {n : ℕ} (T : Pool n) (a : AuxCode n) (k : Fin (2*n+1)) : ℝ :=
  match a.1.1 with
  | none => ((querySlots T none)[k.val]?).elim 0 (fun x => slotFeature T x + 1)
  | some x => if (slotObservation T x).2 then slotFeature T x else
    ((querySlots T (some x))[k.val]?).elim (slotFeature T x + 1) (slotFeature T)

private theorem first_feature_le {n : ℕ} (T : Pool n) (s : Selector n) (l : List (Slot n))
    (d : Bool) (hsort : l.Pairwise (queryLE T d))
    (h : l.findIdx (isSelected s) < l.length) (v : Slot n) (hvL : v ∈ l)
    (hv : isSelected s v) :
    if d then slotFeature T v ≤ slotFeature T (l[l.findIdx (isSelected s)]'h)
    else slotFeature T (l[l.findIdx (isSelected s)]'h) ≤ slotFeature T v := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hvL
  have hk : l.findIdx (isSelected s) ≤ j := by
    by_contra! h'
    have he := List.not_of_lt_findIdx h'
    simp [he] at hv
  rcases hk.eq_or_lt with he | he
  · cases d <;> simp [he]
  · exact queryLE_feature T _ _ d (hsort.rel_getElem_of_lt h hj he)

private theorem selected_feature_eq {n : ℕ} (T : Pool n) (s : Selector n) {x : Slot n}
    (h : isSelected s x) : slotFeature T x = (select T s x.1).1 := by
  have he : s x.1 = x.2 := of_decide_eq_true h
  simp [slotFeature, slotObservation, select, he]

private theorem sampleMaximum_of_descending_first {n : ℕ} (hn : 0 < n) (T : Pool n)
    (s : Selector n) (l : List (Slot n)) (hsort : l.Pairwise (queryLE T true))
    (hm : ∀ x : Slot n, x ∈ l) (hk : l.findIdx (isSelected s) < l.length) :
    slotFeature T (l[l.findIdx (isSelected s)]'hk) = sampleMaximum hn (select T s) := by
  apply le_antisymm
  · rw [selected_feature_eq T s (List.findIdx_getElem (w := hk))]
    exact feature_le_sampleMaximum hn (select T s) _
  · unfold sampleMaximum
    apply Finset.sup'_le
    intro i _
    have h := first_feature_le T s l true hsort hk (selectedSlot s i) (hm _)
      (by simp [isSelected, selectedSlot])
    exact h

private theorem sampleMaximum_eq_of_all_le {n : ℕ} (hn : 0 < n) (z : Sample n) (i : Fin n)
    (h : ∀ j, (z j).1 ≤ (z i).1) : sampleMaximum hn z = (z i).1 := by
  apply le_antisymm _ (feature_le_sampleMaximum hn z i)
  exact Finset.sup'_le _ _ (fun j _ => h j)

private theorem decode_open_eq {n : ℕ} (hn : 0 < n) (T : Pool n) (s : Selector n) (i : Fin n)
    (a : AuxCode n) (ha : a.1.1 = some (selectedSlot s i)) (hlabel : (select T s i).2 = false) :
    decodeThreshold T a (properRank T s a) =
      upperEndpoint hn (select T s) (select T s i).1 := by
  classical
  let z := select T s
  let x := selectedSlot s i
  let w := slotFeature T x
  let l := querySlots T (some x)
  let j := l.findIdx (isSelected s)
  have hl : (slotObservation T x).2 = false := hlabel
  have hmem (y : Slot n) : y ∈ l ↔ w < slotFeature T y := by
    simp [l, querySlots, hl, w]
  have hsort : l.Pairwise (queryLE T false) := by simp [l, querySlots, hl]
  change decodeThreshold T a (properRank T s a) = upperEndpoint hn z w
  unfold decodeThreshold
  rw [ha]
  change (if (slotObservation T x).2 then w else
    l[(properRank T s a).val]?.elim (w+1) (slotFeature T)) = _
  rw [show (properRank T s a).val = j by simp [properRank, ha, j, l, x]]
  simp only [hl, Bool.false_eq_true, ite_false]
  by_cases hj : j < l.length
  · let y := l[j]
    have hy : isSelected s y := List.findIdx_getElem (w := hj)
    have hw := (hmem y).mp (List.getElem_mem hj)
    rw [List.getElem?_eq_getElem hj, Option.elim_some]
    change slotFeature T y = upperEndpoint hn z w
    apply le_antisymm
    · unfold upperEndpoint
      apply Finset.le_inf'
      intro r _
      split
      · rename_i hr
        have hr' := (hmem (selectedSlot s r)).mpr hr
        exact first_feature_le T s l false hsort hj (selectedSlot s r) hr' (by simp [isSelected, selectedSlot])
      · rw [selected_feature_eq T s hy]
        linarith [feature_le_sampleMaximum hn z y.1]
    · unfold upperEndpoint
      apply (Finset.inf'_le (f := fun r =>
        if w < (z r).1 then (z r).1 else sampleMaximum hn z + 1) (Finset.mem_univ y.1)).trans
      rw [← selected_feature_eq T s hy, if_pos hw]
  · rw [List.getElem?_eq_none (by omega : l.length ≤ j), Option.elim_none]
    have hall (r : Fin n) : (z r).1 ≤ w := by
      by_contra! hr
      have he : ∃ y ∈ l, isSelected s y := ⟨selectedSlot s r, (hmem _).mpr hr, by simp [isSelected, selectedSlot]⟩
      exact hj (List.findIdx_lt_length_of_exists he)
    have hw : sampleMaximum hn z = w := sampleMaximum_eq_of_all_le hn z i hall
    unfold upperEndpoint
    simp only [fun r : Fin n => not_lt_of_ge (hall r), ite_false, hw]
    exact (Finset.inf'_const _ _).symm

/-- The code exactly reproduces the actual threshold returned on the training sample. -/
theorem decodeThreshold_draw {n : ℕ} (hn : 0 < n) (T : Pool n) (s : Selector n) (d : Draw n) :
    let a := auxCode (select T s) s d
    decodeThreshold T a (properRank T s a) = drawThreshold hn (select T s) d := by
  classical
  let q := cutAt (select T s) Fin.val Fin.val_injective (foldRank n (drawPosition d))
  let a := auxCode (select T s) s d
  have ha : a.1.1 = q.map (selectedSlot s) :=
    congrArg (fun x : AuxCode n => x.1.1) (auxCode_at_draw (select T s) s d)
  change decodeThreshold T a (properRank T s a) = properEndpoint hn (select T s) q
  cases hq : q with
  | none =>
    have han : a.1.1 = none := by simp [ha, hq]
    let l := querySlots T none
    have hm (x : Slot n) : x ∈ l := by simp [l, querySlots]
    have hsort : l.Pairwise (queryLE T true) := by simp [l, querySlots]
    have hk : l.findIdx (isSelected s) < l.length :=
      List.findIdx_lt_length_of_exists ⟨selectedSlot s ⟨0,hn⟩, hm _, by simp [isSelected, selectedSlot]⟩
    unfold decodeThreshold
    rw [han]
    have hj : (properRank T s a).val = l.findIdx (isSelected s) := by simp [properRank, han, l]
    rw [hj, List.getElem?_eq_getElem hk, Option.elim_some, properEndpoint,
      sampleMaximum_of_descending_first hn T s l hsort hm hk]
  | some i =>
    have has : a.1.1 = some (selectedSlot s i) := by simp [ha, hq]
    cases hi : (select T s i).2
    · rw [decode_open_eq hn T s i a has hi]
      simp [properEndpoint, hi]
    · unfold decodeThreshold
      rw [has]
      have hl : (slotObservation T (selectedSlot s i)).2 = true := hi
      simp [properEndpoint, hl, hi]
      rfl

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/DecodedChannel.lean =====
section
/-! From auxiliary finite codes back to the learner's actual real output. -/


open SteinkeZakynthinou.Learner
open scoped BigOperators

namespace SteinkeZakynthinou

theorem channelInfo_eq_mean_log {n : ℕ} {α : Type*} [Fintype α]
    (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a) :
    channelInfo p = selectorMean (fun s => ∑ a,
      p s a * Real.log (p s a / selectorMean (fun v => p v a))) := by
  unfold channelInfo
  rw [selectorMean_sum]
  apply Finset.sum_congr rfl
  intro a _
  let f := fun s => p s a
  let m := selectorMean f
  have he (s : Selector n) : f s * Real.log (f s / m) =
      entropyTerm (f s) - f s * Real.log m := by
    by_cases hf : f s = 0
    · simp [hf, entropyTerm]
    have hm : m ≠ 0 := fun h => hf (eq_zero_of_selectorMean_eq_zero (fun s => hp s a) h s)
    rw [Real.log_div hf hm, mul_sub, entropyTerm]
  change entropyGap f = selectorMean (fun s => f s * Real.log (f s / m))
  simp only [he, selectorMean_sub, selectorMean_mul_const, entropyGap, entropyTerm, m]

noncomputable def weightedCode {n : ℕ} {α ι : Type*} [Fintype ι] [DecidableEq α]
    (f : Selector n → ι → α) (w : Selector n → ι → ℝ) (s : Selector n) (a : α) : ℝ :=
  ∑ i, if f s i = a then w s i else 0

theorem weightedCode_nonneg {n : ℕ} {α ι : Type*} [Fintype ι] [DecidableEq α]
    (f : Selector n → ι → α) (w : Selector n → ι → ℝ) (hw : ∀ s i, 0 ≤ w s i)
    (s : Selector n) (a : α) : 0 ≤ weightedCode f w s a :=
  Finset.sum_nonneg fun i _ => by split; exact hw s i; exact le_rfl

theorem push_weightedCode {n : ℕ} {α β ι : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] [DecidableEq β] (g : α → β)
    (f : Selector n → ι → α) (w : Selector n → ι → ℝ) :
    pushChannel g (weightedCode f w) = weightedCode (fun s i => g (f s i)) w := by
  funext s b
  unfold pushChannel weightedCode
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]

theorem learner_poolInformation_eq_code {n : ℕ} (a : Learner n) (T : Pool n)
    {α : Type*} [Fintype α] [DecidableEq α] (g : α → ℝ) (hg : Function.Injective g)
    (code : Selector n → Fin a.outcomes → α)
    (hc : ∀ s i, a.threshold (select T s) i = g (code s i)) :
    a.poolInformation T = channelInfo (weightedCode code (fun s i => a.weight (select T s) i)) := by
  classical
  let w := fun s i => a.weight (select T s) i
  let p := weightedCode code w
  have he (s : Selector n) (x : α) : a.mass (select T s) (g x) = p s x := by
    unfold mass p weightedCode w
    simp only [hc, hg.eq_iff]
  rw [channelInfo_eq_mean_log p (weightedCode_nonneg code w (fun s i => a.weight_nonneg _ _))]
  unfold poolInformation
  simp only [hc, he]
  congr 1
  funext s
  let r := fun x => Real.log (p s x / selectorMean (fun v => p v x))
  change (∑ i, w s i * r (code s i)) = ∑ x, p s x * r x
  rw [← Finset.sum_fiberwise Finset.univ (code s) (fun i => w s i * r (code s i))]
  apply Finset.sum_congr rfl
  intro x _
  have hh (i : Fin a.outcomes) (hi : i ∈ Finset.univ.filter (fun j => code s j = x)) :
      w s i * r (code s i) = w s i * r x := by rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl hh, ← Finset.sum_mul]
  unfold p weightedCode
  rw [Finset.sum_filter]

private theorem revealRank_auxMass_eq_code {n : ℕ} (T : Pool n) :
    revealRank (auxMass T) (properRank T) =
      weightedCode (fun (s : Selector n) (d : Draw n) =>
        let a := auxCode (select T s) s d
        (a, properRank T s a)) (fun s d => drawWeight (select T s) d) := by
  classical
  funext s x
  rcases x with ⟨a,i⟩
  unfold revealRank weightedCode auxMass
  by_cases h : i = properRank T s a
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : auxCode (select T s) s d = a
    · simp [hd, h]
    · simp [hd]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro d _
    by_cases hd : auxCode (select T s) s d = a <;> simp [hd, Ne.symm h]

/-- The proper learner's information is bounded by that of the augmented
tree draw and the selector's first surviving queried rank. -/
theorem learner_poolInformation_le_aux {n : ℕ} (hn : 0 < n) (T : Pool n) :
    (shiftedTreeLearner hn).poolInformation T ≤
      2 * channelInfo (auxMass T) + Real.log 4 + Real.log 3 := by
  classical
  let A := AuxCode n × Fin (2*n+1)
  let g := fun x : A => decodeThreshold T x.1 x.2
  let V := Finset.univ.image g
  let enc := fun x : A => (⟨g x, Finset.mem_image_of_mem g (Finset.mem_univ x)⟩ : V)
  let e := (Fintype.equivFin (Draw n)).symm
  let f := fun (s : Selector n) (d : Draw n) =>
    let a := auxCode (select T s) s d
    (a, properRank T s a)
  let w := fun (s : Selector n) (d : Draw n) => drawWeight (select T s) d
  let c := fun (s : Selector n) (j : Fin (shiftedTreeLearner hn).outcomes) => enc (f s (e j))
  have hc (s : Selector n) (j : Fin (shiftedTreeLearner hn).outcomes) :
      (shiftedTreeLearner hn).threshold (select T s) j = (c s j).val := by
    exact (decodeThreshold_draw hn T s (e j)).symm
  rw [learner_poolInformation_eq_code (shiftedTreeLearner hn) T (α := V) Subtype.val
    Subtype.val_injective c hc]
  have he : weightedCode c (fun s j => (shiftedTreeLearner hn).weight (select T s) j) =
      pushChannel enc (revealRank (auxMass T) (properRank T)) := by
    rw [revealRank_auxMass_eq_code, push_weightedCode]
    funext s v
    let h := fun d : Draw n => if enc (f s d) = v then w s d else 0
    change (∑ j, h (e j)) = ∑ d, h d
    exact e.sum_comp h
  rw [he]
  have hrn (s : Selector n) (x : A) : 0 ≤ revealRank (auxMass T) (properRank T) s x := by
    unfold revealRank
    split
    · exact auxMass_nonneg T s x.1
    · exact le_rfl
  exact (channelInfo_push_le enc _ hrn).trans
    (channelInfo_revealRank_le (auxMass T) (auxMass_nonneg T) (sum_auxMass T) (properRank T)
      (properRank_moment T))

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/OutputKernel.lean =====
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace SteinkeZakynthinou

/-- The empirical loss is jointly Borel in the sample and the threshold. -/
theorem measurable_empiricalLoss {n : ℕ} :
    Measurable (fun p : Sample n × ℝ => empiricalLoss p.1 p.2) := by
  unfold empiricalLoss totalLoss
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  have hi : Measurable (fun p : Sample n × ℝ => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hle : MeasurableSet {p : Sample n × ℝ | p.2 ≤ (p.1 i).1} :=
    measurableSet_le measurable_snd (measurable_fst.comp hi)
  have hpred : Measurable (fun p : Sample n × ℝ => decide (p.2 ≤ (p.1 i).1)) := by
    have h : Measurable (fun p : Sample n × ℝ => if p.2 ≤ (p.1 i).1 then true else false) :=
      Measurable.ite hle measurable_const measurable_const
    convert h using 1
    all_goals try (with_reducible_and_instances rfl)
    funext p
    by_cases hp : p.2 ≤ (p.1 i).1 <;> simp [hp]
  exact Measurable.ite (measurableSet_eq_fun hpred (measurable_snd.comp hi))
    measurable_const measurable_const

namespace Learner

variable {n : ℕ} (a : Learner n)

/-- The finite probability law of the learner's outcome index. -/
noncomputable def outcomePMF (z : Sample n) : PMF (Fin a.outcomes) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (a.weight z i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => a.weight_nonneg z i), a.weight_sum z,
      ENNReal.ofReal_one])

/-- The law of the returned real threshold, combining indices that return the same value. -/
noncomputable def outputPMF (z : Sample n) : PMF ℝ :=
  (a.outcomePMF z).map (a.threshold z)

theorem outputPMF_apply (z : Sample n) (t : ℝ) :
    a.outputPMF z t = ENNReal.ofReal (a.mass z t) := by
  classical
  have h (i : Fin a.outcomes) : 0 ≤ if a.threshold z i = t then a.weight z i else 0 := by
    split_ifs
    · exact a.weight_nonneg z i
    · exact le_rfl
  rw [outputPMF, PMF.map_apply, tsum_fintype, mass, ENNReal.ofReal_sum_of_nonneg (fun i _ => h i)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ht : a.threshold z i = t
  · rw [if_pos ht.symm, if_pos ht]
    rfl
  · rw [if_neg (Ne.symm ht), if_neg ht, ENNReal.ofReal_zero]

theorem outputPMF_support_finite (z : Sample n) : (a.outputPMF z).support.Finite := by
  rw [outputPMF, PMF.support_map]
  exact (Set.toFinite _).image _

open scoped Classical in
theorem outputPMF_toMeasure_apply (z : Sample n) (B : Set ℝ) (hB : MeasurableSet B) :
    (a.outputPMF z).toMeasure B = ∑ i,
      if a.threshold z i ∈ B then ENNReal.ofReal (a.weight z i) else 0 := by
  classical
  rw [outputPMF, PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) hB, outcomePMF,
    PMF.toMeasure_ofFintype_apply _ _ ((measurable_of_countable (a.threshold z)) hB), tsum_fintype]
  rfl

theorem measurable_outputPMF_toMeasure :
    Measurable (fun z => (a.outputPMF z).toMeasure) := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp_rw [a.outputPMF_toMeasure_apply _ B hB]
  exact Finset.measurable_sum _ fun i _ => Measurable.ite (a.measurable_threshold i hB)
    (ENNReal.measurable_ofReal.comp (a.measurable_weight i)) measurable_const

/-- The finite randomized learner as a Borel Markov kernel. -/
noncomputable def outputKernel : Kernel (Sample n) ℝ where
  toFun z := (a.outputPMF z).toMeasure
  measurable' := a.measurable_outputPMF_toMeasure

instance : IsMarkovKernel a.outputKernel where
  isProbabilityMeasure z := inferInstanceAs (IsProbabilityMeasure (a.outputPMF z).toMeasure)

theorem outputKernel_apply (z : Sample n) :
    a.outputKernel z = (a.outputPMF z).toMeasure := rfl

theorem outputKernel_apply_singleton (z : Sample n) (t : ℝ) :
    a.outputKernel z {t} = ENNReal.ofReal (a.mass z t) := by
  rw [outputKernel_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    outputPMF_apply]

theorem integrable_empiricalLoss_outputKernel (z : Sample n) :
    Integrable (empiricalLoss z) (a.outputKernel z) := by
  have ht : Measurable (a.threshold z) := measurable_of_countable _
  have hl : Measurable (empiricalLoss z) := measurable_empiricalLoss.comp measurable_prodMk_left
  rw [outputKernel_apply, outputPMF, ← PMF.toMeasure_map _ _ ht]
  exact (integrable_map_measure hl.aestronglyMeasurable ht.aemeasurable).2 .of_finite

theorem integral_empiricalLoss_outputKernel (z : Sample n) :
    (∫ t, empiricalLoss z t ∂a.outputKernel z) = a.expectedLoss z := by
  have ht : Measurable (a.threshold z) := measurable_of_countable _
  have hl : Measurable (empiricalLoss z) := measurable_empiricalLoss.comp measurable_prodMk_left
  rw [outputKernel_apply, outputPMF, ← PMF.toMeasure_map _ _ ht, integral_map ht.aemeasurable
    hl.aestronglyMeasurable, PMF.integral_eq_sum, expectedLoss]
  simp only [outcomePMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (a.weight_nonneg z _),
    smul_eq_mul]

end Learner
end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/AgnosticVC/Traces.lean =====
section
/-! Realized traces of an arbitrary hypothesis class on sampled positions.
The positions may repeat the same feature. All representatives use one well-order. -/


namespace AgnosticVC

/-- The global order used to choose every trace representative for a hypothesis class. -/
class TraceOrder (H : Type*) where
  rel : H → H → Prop
  isWellOrder : IsWellOrder H rel

attribute [instance] TraceOrder.isWellOrder

/-- The default order, used when a caller supplies no chosen order. -/
noncomputable instance (priority := low) TraceOrder.standard (H : Type*) : TraceOrder H :=
  ⟨WellOrderingRel, WellOrderingRel.isWellOrder⟩

variable {H X I K : Type*} [Fintype I]

/-- The one-positions of a prediction trace. -/
noncomputable def sampleTrace (predict : H → X → Bool) (x : I → X) (h : H) : Finset I :=
  Finset.univ.filter (fun i => predict h (x i) = true)

@[simp] theorem mem_sampleTrace (predict : H → X → Bool) (x : I → X) (h : H) (i : I) :
    i ∈ sampleTrace predict x h ↔ predict h (x i) = true := by simp [sampleTrace]

/-- The family is finite regardless of the cardinality of the hypothesis class. -/
noncomputable def sampleFamily (predict : H → X → Bool) (x : I → X) : Finset (Finset I) := by
  classical
  exact Finset.univ.filter (fun v => ∃ h, sampleTrace predict x h = v)

theorem mem_sampleFamily {predict : H → X → Bool} {x : I → X} {v : Finset I} :
    v ∈ sampleFamily predict x ↔ ∃ h, sampleTrace predict x h = v := by
  classical
  simp [sampleFamily]

theorem sampleTrace_mem (predict : H → X → Bool) (x : I → X) (h : H) :
    sampleTrace predict x h ∈ sampleFamily predict x := mem_sampleFamily.mpr ⟨h, rfl⟩

/-- Usual upper bound on the VC dimension on the feature space itself. -/
def HasVCDimensionAtMost (predict : H → X → Bool) (d : ℕ) : Prop :=
  ∀ S : Finset X,
    (∀ t : Finset X, t ⊆ S → ∃ h, ∀ x ∈ S, predict h x = true ↔ x ∈ t) →
    S.card ≤ d

private theorem realizes_on [DecidableEq I] {predict : H → X → Bool} {x : I → X}
    {s : Finset I} (hs : (sampleFamily predict x).Shatters s) {t : Finset I} (ht : t ⊆ s) :
    ∃ h, ∀ i ∈ s, predict h (x i) = true ↔ i ∈ t := by
  obtain ⟨v, hv, hst⟩ := hs ht
  obtain ⟨h, rfl⟩ := mem_sampleFamily.mp hv
  refine ⟨h, fun i hi => ?_⟩
  rw [← hst, Finset.mem_inter, mem_sampleTrace, and_iff_right hi]

/-- A shattered set of sampled positions injects into the feature space. -/
theorem injOn_shattered_positions [DecidableEq I] {predict : H → X → Bool} {x : I → X}
    {s : Finset I} (hs : (sampleFamily predict x).Shatters s) : Set.InjOn x s := by
  intro i hi j hj hx
  obtain ⟨h, hh⟩ := realizes_on hs (Finset.singleton_subset_iff.mpr hi)
  have hp := (hh i hi).2 (Finset.mem_singleton_self i)
  rw [hx] at hp
  exact (Finset.mem_singleton.mp ((hh j hj).1 hp)).symm

theorem sampleFamily_vcDim_le [DecidableEq I] {predict : H → X → Bool}
    {d : ℕ} (hd : HasVCDimensionAtMost predict d) (x : I → X) :
    (sampleFamily predict x).vcDim ≤ d := by
  classical
  apply Finset.sup_le
  intro s hs
  have hsh := Finset.mem_shatterer.mp hs
  rw [← Finset.card_image_of_injOn (injOn_shattered_positions hsh)]
  apply hd
  intro t _
  let u := s.filter (fun i => x i ∈ t)
  obtain ⟨h, hh⟩ := realizes_on hsh (Finset.filter_subset _ s : u ⊆ s)
  refine ⟨h, ?_⟩
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  simpa [u, hi] using hh i hi

variable [TraceOrder H]

/-- First actual hypothesis (in the fixed global well-order) realizing a trace. -/
noncomputable def canonicalRep (predict : H → X → Bool) (x : I → X)
    (v : {v // v ∈ sampleFamily predict x}) : H :=
  (TraceOrder.isWellOrder (H := H)).wf.min
    {h | sampleTrace predict x h = v.val} (mem_sampleFamily.mp v.property)

theorem canonicalRep_trace (predict : H → X → Bool) (x : I → X)
    (v : {v // v ∈ sampleFamily predict x}) :
    sampleTrace predict x (canonicalRep predict x v) = v.val :=
  (TraceOrder.isWellOrder (H := H)).wf.min_mem
    {h | sampleTrace predict x h = v.val} (mem_sampleFamily.mp v.property)

theorem canonicalRep_injective (predict : H → X → Bool) (x : I → X) :
    Function.Injective (canonicalRep predict x) := by
  intro v w hvw
  apply Subtype.ext
  rw [← canonicalRep_trace predict x v, ← canonicalRep_trace predict x w, hvw]

omit [TraceOrder H] in
private theorem restrict_trace_eq [Fintype K] {predict : H → X → Bool} {x : I → X}
    {a b : H} (hab : sampleTrace predict x a = sampleTrace predict x b) (e : K → I) :
    sampleTrace predict (x ∘ e) a = sampleTrace predict (x ∘ e) b := by
  ext j
  simpa only [mem_sampleTrace, Function.comp_apply] using
    (show e j ∈ sampleTrace predict x a ↔ e j ∈ sampleTrace predict x b from hab ▸ Iff.rfl)

/-- Each canonical hypothesis on any sub-block also represents its full-block trace.
In particular dropping an example can only remove existing output names. -/
theorem canonicalRep_refinement [Fintype K] (predict : H → X → Bool) (x : I → X)
    (e : K → I) (v : {v // v ∈ sampleFamily predict (x ∘ e)}) :
    let h := canonicalRep predict (x ∘ e) v
    canonicalRep predict x ⟨sampleTrace predict x h, sampleTrace_mem predict x h⟩ = h := by
  let h := canonicalRep predict (x ∘ e) v
  change canonicalRep predict x ⟨sampleTrace predict x h, _⟩ = h
  apply (TraceOrder.isWellOrder (H := H)).wf.min_eq_of_forall_not_lt
    (s := {a | sampleTrace predict x a = sampleTrace predict x h}) (m := h) rfl
  intro a ha
  apply (TraceOrder.isWellOrder (H := H)).wf.not_lt_min
    {a | sampleTrace predict (x ∘ e) a = v.val}
  exact (restrict_trace_eq ha e).trans (canonicalRep_trace predict (x ∘ e) v)

end AgnosticVC
end

-- ===== from lean/Conjectures/AgnosticVC/VC.lean =====
section
namespace AgnosticVC

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- The traces of a set family on the indicated coordinates. -/
def traceRestriction (F : Finset (Finset α)) (coords : Finset α) : Finset (Finset α) :=
  F.image (coords ∩ ·)

lemma traceRestriction_vcDim_le (F : Finset (Finset α)) (coords : Finset α) :
    (traceRestriction F coords).vcDim ≤ F.vcDim := by
  rw [vcDim, Finset.sup_le_iff]
  intro s hs
  have hsh := Finset.mem_shatterer.mp hs
  obtain ⟨r, hr, hsr⟩ := hsh.exists_superset
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
  have hsc : s ⊆ coords := hsr.trans Finset.inter_subset_left
  apply Finset.Shatters.card_le_vcDim
  intro t ht
  obtain ⟨r, hr, hrt⟩ := hsh ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
  exact ⟨u, hu, by rwa [← Finset.inter_assoc, Finset.inter_eq_left.mpr hsc] at hrt⟩

/-- Lower endpoints of the edges that differ only in coordinate `i`. -/
def oneInclusionEdges (F : Finset (Finset α)) (i : α) : Finset (Finset α) :=
  F.nonMemberSubfamily i ∩ F.memberSubfamily i

@[simp] lemma mem_oneInclusionEdges {F : Finset (Finset α)} {i : α} {s : Finset α} :
    s ∈ oneInclusionEdges F i ↔ s ∈ F ∧ i ∉ s ∧ insert i s ∈ F := by
  simp only [oneInclusionEdges, Finset.mem_inter, Finset.mem_nonMemberSubfamily,
    Finset.mem_memberSubfamily]
  tauto

lemma oneInclusionEdges_mono {F G : Finset (Finset α)} (h : F ⊆ G) (i : α) :
    oneInclusionEdges F i ⊆ oneInclusionEdges G i := by
  intro s hs
  rcases mem_oneInclusionEdges.mp hs with ⟨hs, hi, his⟩
  exact mem_oneInclusionEdges.mpr ⟨h hs, hi, h his⟩

private lemma oneInclusionEdges_inter (F G : Finset (Finset α)) (i : α) :
    oneInclusionEdges (F ∩ G) i = oneInclusionEdges F i ∩ oneInclusionEdges G i := by
  ext s
  simp only [mem_oneInclusionEdges, Finset.mem_inter]
  tauto

private lemma oneInclusionEdges_split (F : Finset (Finset α)) {i j : α} (hji : j ≠ i) :
    (oneInclusionEdges F j).card =
      (oneInclusionEdges (F.nonMemberSubfamily i) j).card +
      (oneInclusionEdges (F.memberSubfamily i) j).card := by
  have h0 : (oneInclusionEdges F j).nonMemberSubfamily i =
      oneInclusionEdges (F.nonMemberSubfamily i) j := by
    ext s
    simp only [Finset.mem_nonMemberSubfamily, mem_oneInclusionEdges,
      Finset.mem_insert, hji.symm, false_or]
    tauto
  have h1 : (oneInclusionEdges F j).memberSubfamily i =
      oneInclusionEdges (F.memberSubfamily i) j := by
    ext s
    simp only [Finset.mem_memberSubfamily, mem_oneInclusionEdges,
      Finset.mem_insert, hji, hji.symm, false_or]
    rw [Finset.insert_comm j i s]
    tauto
  rw [← h0, ← h1, Nat.add_comm, Finset.card_memberSubfamily_add_card_nonMemberSubfamily]

private lemma shatters_insert_of_layers (F : Finset (Finset α)) {i : α} {s : Finset α}
    (hs : (oneInclusionEdges F i).Shatters s) :
    i ∉ s ∧ F.Shatters (insert i s) := by
  obtain ⟨r, hr, hsr⟩ := hs.exists_superset
  have hi : i ∉ s := fun his => (mem_oneInclusionEdges.mp hr).2.1 (hsr his)
  refine ⟨hi, ?_⟩
  intro t ht
  obtain ⟨r, hr, hrt⟩ := hs (Finset.subset_insert_iff.mp ht)
  obtain ⟨hr, hir, hri⟩ := mem_oneInclusionEdges.mp hr
  by_cases hit : i ∈ t
  · exact ⟨insert i r, hri, by rw [← Finset.insert_inter_distrib, hrt, Finset.insert_erase hit]⟩
  · exact ⟨r, hr, by rw [Finset.insert_inter_of_notMem hir, hrt, Finset.erase_eq_self.mpr hit]⟩

/-- The unit-distance graph of a finite trace family has at most `d * |F|` edges. -/
theorem card_oneInclusionEdges_le (F : Finset (Finset α)) (coords : Finset α) (d : ℕ)
    (hF : ∀ s ∈ F, s ⊆ coords) (hd : F.vcDim ≤ d) :
    ∑ i ∈ coords, (oneInclusionEdges F i).card ≤ d * F.card := by
  induction coords using Finset.induction generalizing F d with
  | empty => simp
  | @insert i coords hi ih =>
    let F₀ := F.nonMemberSubfamily i
    let F₁ := F.memberSubfamily i
    let G := F₀ ∪ F₁
    let H := oneInclusionEdges F i
    have hH : H = F₀ ∩ F₁ := rfl
    have hcoords : ∀ s ∈ G, s ⊆ coords := by
      intro s hs
      rcases Finset.mem_union.mp hs with hs | hs
      · obtain ⟨hs, hsi⟩ := Finset.mem_nonMemberSubfamily.mp hs
        exact (Finset.subset_insert_iff_of_notMem hsi).mp (hF s hs)
      · obtain ⟨hs, hsi⟩ := Finset.mem_memberSubfamily.mp hs
        exact (Finset.insert_subset_insert_iff hsi).mp (hF _ hs)
    have hG : G.vcDim ≤ d := by
      have heq : G = traceRestriction F coords := by
        rw [show G = F₀ ∪ F₁ from rfl, Finset.union_comm,
          Finset.memberSubfamily_union_nonMemberSubfamily, traceRestriction]
        apply Finset.image_congr
        intro s hs
        ext j
        specialize hF s hs
        simp only [Finset.mem_erase, Finset.mem_inter]
        constructor
        · rintro ⟨hji, hjs⟩
          exact ⟨(Finset.mem_insert.mp (hF hjs)).resolve_left hji, hjs⟩
        · rintro ⟨hj, hjs⟩
          exact ⟨fun h => hi (h ▸ hj), hjs⟩
      exact heq ▸ (traceRestriction_vcDim_le F coords).trans hd
    have hdimH : ∀ s ∈ H.shatterer, s.card + 1 ≤ d := by
      intro s hs
      obtain ⟨his, hsh⟩ := shatters_insert_of_layers F (Finset.mem_shatterer.mp hs)
      simpa [Finset.card_insert_of_notMem his] using hsh.card_le_vcDim.trans hd
    have hcard : G.card + H.card = F.card := by
      rw [hH, Finset.card_union_add_card_inter, Nat.add_comm,
        Finset.card_memberSubfamily_add_card_nonMemberSubfamily]
    have hGbound := ih G d hcoords hG
    have hHbound : (∑ j ∈ coords, (oneInclusionEdges H j).card) + H.card ≤ d * H.card := by
      by_cases hne : H.Nonempty
      · have hdpos := hdimH ∅ (Finset.mem_shatterer.mpr (Finset.shatters_empty.mpr hne))
        have hdim : H.vcDim ≤ d - 1 := by
          rw [Finset.vcDim, Finset.sup_le_iff]
          intro s hs
          have := hdimH s hs
          omega
        have h := ih H (d - 1) (fun s hs => hcoords s (Finset.mem_union_left _
          (Finset.mem_inter.mp (hH ▸ hs)).1)) hdim
        have heq : d - 1 + 1 = d := by simp at hdpos; omega
        calc
          _ ≤ (d - 1) * H.card + H.card := Nat.add_le_add_right h _
          _ = d * H.card := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, heq]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp [oneInclusionEdges, Finset.nonMemberSubfamily]
    have hcompare : ∀ j ∈ coords, (oneInclusionEdges F j).card ≤
        (oneInclusionEdges G j).card + (oneInclusionEdges H j).card := by
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      rw [oneInclusionEdges_split F hji, hH, oneInclusionEdges_inter,
        ← Finset.card_union_add_card_inter]
      apply Nat.add_le_add_right
      exact Finset.card_le_card (Finset.union_subset
        (oneInclusionEdges_mono Finset.subset_union_left j)
        (oneInclusionEdges_mono Finset.subset_union_right j))
    rw [Finset.sum_insert hi]
    have hsum := Finset.sum_le_sum hcompare
    rw [Finset.sum_add_distrib] at hsum
    change H.card + _ ≤ _
    rw [← hcard, Nat.mul_add]
    omega

/-- The unit-distance edges weighted by their smaller endpoint masses. -/
theorem weighted_oneInclusionEdges_le (F : Finset (Finset α)) (coords : Finset α) (d : ℕ)
    (p : Finset α → ℝ) (hF : ∀ s ∈ F, s ⊆ coords) (hd : F.vcDim ≤ d)
    (hp : ∀ s ∈ F, 0 ≤ p s) :
    (∑ i ∈ coords, ∑ s ∈ oneInclusionEdges F i, min (p s) (p (insert i s))) ≤
      (d : ℝ) * ∑ s ∈ F, p s := by
  induction F using Finset.strongInductionOn generalizing p with
  | _ F ih =>
    by_cases hne : F.Nonempty
    · obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image F p hne
      let q : Finset α → ℝ := fun s => p s - p u
      have hq : ∀ s ∈ F, 0 ≤ q s := fun s hs => sub_nonneg.mpr (hmin s hs)
      have hqu : q u = 0 := sub_self _
      have hsubset : F.erase u ⊆ F := Finset.erase_subset _ _
      have him := ih (F.erase u) (Finset.erase_ssubset hu) q
        (fun s hs => hF s (hsubset hs)) ((Finset.vcDim_mono hsubset).trans hd)
        (fun s hs => hq s (hsubset hs))
      have hedge : ∀ i, (∑ s ∈ oneInclusionEdges (F.erase u) i,
          min (q s) (q (insert i s))) = ∑ s ∈ oneInclusionEdges F i,
          min (q s) (q (insert i s)) := by
        intro i
        refine Finset.sum_subset (oneInclusionEdges_mono hsubset i) ?_
        intro s hs hs'
        obtain ⟨hs, hi, his⟩ := mem_oneInclusionEdges.mp hs
        have heq : s = u ∨ insert i s = u := by
          simp only [mem_oneInclusionEdges, Finset.mem_erase, hs, hi, his, not_false_eq_true,
            and_true, true_and, not_and, not_not] at hs'
          tauto
        rcases heq with heq | heq
        · rw [heq, hqu, min_eq_left (hq _ (heq ▸ his))]
        · rw [heq, hqu, min_eq_right (hq _ hs)]
      simp_rw [hedge] at him
      have hmass : ∑ s ∈ F.erase u, q s = (∑ s ∈ F, p s) - (F.card : ℝ) * p u := by
        calc
          _ = ∑ s ∈ F, q s := by rw [← Finset.sum_erase_add _ _ hu, hqu, add_zero]
          _ = _ := by simp [q, Finset.sum_sub_distrib, nsmul_eq_mul]
      rw [hmass] at him
      have hsplit : ∀ i s, min (p s) (p (insert i s)) =
          p u + min (q s) (q (insert i s)) := by
        intro i s
        unfold q
        by_cases hle : p s ≤ p (insert i s)
        · rw [min_eq_left hle, min_eq_left (sub_le_sub_right hle _)]
          ring
        · have hge := le_of_not_ge hle
          rw [min_eq_right hge, min_eq_right (sub_le_sub_right hge _)]
          ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.sum_mul]
      have hc : (∑ i ∈ coords, ((oneInclusionEdges F i).card : ℝ)) ≤
          (d : ℝ) * (F.card : ℝ) := by
        exact_mod_cast card_oneInclusionEdges_le F coords d hF hd
      have hscale := mul_le_mul_of_nonneg_right hc (hp u hu)
      linarith only [hscale, him]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp [oneInclusionEdges, Finset.nonMemberSubfamily]

end AgnosticVC
end

-- ===== from lean/Conjectures/AgnosticVC/Optimizer.lean =====
section
open scoped BigOperators Pointwise Topology

namespace AgnosticVC

variable {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]

/-- A probability mass function on a finite type. -/
def IsLaw (p : α → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

noncomputable def atom (a : α) : α → ℝ := by
  classical
  exact fun x => if x = a then 1 else 0

theorem isLaw_atom (a : α) : IsLaw (atom a) := by
  classical
  exact ⟨fun x => by rw [atom]; split <;> norm_num, by simp [atom]⟩

theorem IsLaw.le_one {p : α → ℝ} (hp : IsLaw p) (a : α) : p a ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun x _ => hp.1 x) (Finset.mem_univ a)

theorem isCompact_laws : IsCompact {p : α → ℝ | IsLaw p} := by
  have he : {p : α → ℝ | IsLaw p} =
      (Set.univ.pi fun _ : α => Set.Icc (0 : ℝ) 1) ∩ {p | ∑ a, p a = 1} := by
    ext p
    constructor
    · intro hp
      exact ⟨fun a _ => ⟨hp.1 a, hp.le_one a⟩, hp.2⟩
    · rintro ⟨hp, hs⟩
      exact ⟨fun a => (hp a (Set.mem_univ _)).1, hs⟩
  rw [he]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

/-- The mass of each fiber of a map. The definition also applies to signed weights. -/
noncomputable def marginal (r : α → β) (p : α → ℝ) (b : β) : ℝ := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a => r a = b), p a

omit [Fintype β] in
theorem marginal_nonneg (r : α → β) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (b : β) :
    0 ≤ marginal r p b := Finset.sum_nonneg fun a _ => hp a

omit [Fintype β] in
theorem marginal_pos (r : α → β) {p : α → ℝ} (hp : ∀ a, 0 < p a) (a : α) :
    0 < marginal r p (r a) := by
  classical
  exact lt_of_lt_of_le (hp a) (Finset.single_le_sum (fun x _ => (hp x).le) (by simp))

theorem marginal_sum (r : α → β) (p : α → ℝ) : ∑ b, marginal r p b = ∑ a, p a := by
  classical
  exact Finset.sum_fiberwise Finset.univ r p

theorem IsLaw.marginal {p : α → ℝ} (hp : IsLaw p) (r : α → β) : IsLaw (marginal r p) :=
  ⟨marginal_nonneg r hp.1, (marginal_sum r p).trans hp.2⟩

omit [Fintype β] in
@[simp] theorem marginal_atom (r : α → β) (a : α) : marginal r (atom a) = atom (r a) := by
  classical
  funext b
  simp [marginal, atom, eq_comm]

omit [Fintype β] in
@[fun_prop] theorem continuous_marginal_apply (r : α → β) (b : β) :
    Continuous (fun p : α → ℝ => marginal r p b) := by
  classical
  unfold marginal
  exact continuous_finsetSum _ fun a _ => continuous_apply a

/-- The linear loss of a probability law. -/
noncomputable def expected (p f : α → ℝ) : ℝ := ∑ a, p a * f a

@[simp] theorem expected_atom (a : α) (f : α → ℝ) : expected (atom a) f = f a := by
  classical
  simp [expected, atom, ite_mul, Finset.sum_ite_eq']

/-- Negative Shannon entropy, with the value zero at a zero mass. -/
noncomputable def negEntropy (p : α → ℝ) : ℝ := ∑ a, p a * Real.log (p a)

@[simp] theorem negEntropy_atom (a : α) : negEntropy (atom a) = 0 := by
  classical
  simp [negEntropy, atom, apply_ite (fun x : ℝ => x * Real.log x)]

@[fun_prop] theorem continuous_negEntropy : Continuous (negEntropy : (α → ℝ) → ℝ) := by
  unfold negEntropy
  exact continuous_finsetSum _ fun a _ => Real.continuous_mul_log.comp (continuous_apply a)

theorem negEntropy_nonpos {p : α → ℝ} (hp : IsLaw p) : negEntropy p ≤ 0 :=
  Finset.sum_nonpos fun a _ => Real.mul_log_nonpos (hp.1 a) (hp.le_one a)

/-- The scalar Bregman remainder of `x log x` is nonnegative on the half line. -/
theorem mul_log_support {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    y * Real.log y + (Real.log y + 1) * (x - y) ≤ x * Real.log x := by
  have hc := Real.self_sub_one_le_mul_log (div_nonneg hx hy.le)
  by_cases h : x = 0
  · simp [h]; linarith
  rw [Real.log_div h hy.ne'] at hc
  have hm := mul_le_mul_of_nonneg_left hc hy.le
  field_simp [hy.ne'] at hm
  nlinarith

theorem negEntropy_lower {p : α → ℝ} (hp : IsLaw p) :
    -Real.log (Fintype.card α : ℝ) ≤ negEntropy p := by
  classical
  have hn : Nonempty α := by
    by_contra! h
    have hz := hp.2
    simp at hz
  let k : ℝ := Fintype.card α
  have hk : 0 < k := by dsimp [k]; exact_mod_cast Fintype.card_pos
  have hb := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_log_support (hp.1 a) (inv_pos.mpr hk)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp.2] at hb
  change k⁻¹ * (k * Real.log k⁻¹) + (Real.log k⁻¹ + 1) * (1 - k * k⁻¹) ≤ negEntropy p at hb
  rw [← mul_assoc, inv_mul_cancel₀ hk.ne', mul_inv_cancel₀ hk.ne', one_mul, sub_self,
    mul_zero, add_zero, Real.log_inv] at hb
  exact hb

variable {γ : κ → Type*} [∀ j, Fintype (γ j)]

/-- Loss with a full-entropy term and any finite collection of weighted restriction entropies. -/
noncomputable def objective (loss : α → ℝ) (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) (p : α → ℝ) : ℝ :=
  expected p loss + τ * negEntropy p +
    ∑ j, coeff j * negEntropy (marginal (restriction j) p)

@[fun_prop] theorem continuous_objective (loss : α → ℝ) (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) : Continuous (objective loss τ coeff restriction) := by
  unfold objective expected
  fun_prop

@[simp] theorem objective_atom (loss : α → ℝ) (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) (a : α) : objective loss τ coeff restriction (atom a) = loss a := by
  simp [objective]

/-- Every finite nonempty trace family has an entropy-regularized minimizer. -/
theorem exists_minimizer [Nonempty α] (loss : α → ℝ) (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) :
    ∃ p, IsLaw p ∧ ∀ q, IsLaw q → objective loss τ coeff restriction p ≤
      objective loss τ coeff restriction q := by
  classical
  obtain ⟨p, hp, hmin⟩ := (isCompact_laws (α := α)).exists_isMinOn
    ⟨atom (Classical.choice inferInstance), isLaw_atom _⟩
    (continuous_objective loss τ coeff restriction).continuousOn
  exact ⟨p, hp, fun q hq => hmin hq⟩

/-- Against every point-mass comparator, the increase in weighted loss is at most the entropy
penalty evaluated at the minimizer. -/
theorem expected_le_comparator {loss : α → ℝ} {τ : ℝ} {coeff : κ → ℝ}
    {restriction : ∀ j, α → γ j} {p : α → ℝ}
    (hmin : ∀ q, IsLaw q → objective loss τ coeff restriction p ≤
      objective loss τ coeff restriction q) (a : α) :
    expected p loss ≤ loss a - τ * negEntropy p -
      ∑ j, coeff j * negEntropy (marginal (restriction j) p) := by
  have h := hmin (atom a) (isLaw_atom a)
  rw [objective_atom, objective] at h
  linarith

/-- The objective comparison for empirical loss, with an arbitrary uniform bound on the
weighted-to-unweighted discrepancy. -/
theorem empirical_le_comparator {loss empirical : α → ℝ} {τ slack : ℝ} {coeff : κ → ℝ}
    {restriction : ∀ j, α → γ j} {p : α → ℝ}
    (hp : IsLaw p) (hτ : 0 ≤ τ) (hc : ∀ j, 0 ≤ coeff j)
    (hmin : ∀ q, IsLaw q → objective loss τ coeff restriction p ≤
      objective loss τ coeff restriction q)
    (hdiff : ∀ a, |loss a - empirical a| ≤ slack) (a : α) :
    expected p empirical ≤ empirical a + τ * Real.log (Fintype.card α) +
      (∑ j, coeff j * Real.log (Fintype.card (γ j))) + 2 * slack := by
  have hdiff' (x : α) := abs_le.mp (hdiff x)
  have hdis : expected p empirical ≤ expected p loss + slack := by
    have h := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (show empirical x ≤ loss x + slack by linarith [(hdiff' x).1])
        (hp.1 x)
    simpa only [expected, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul] using h
  have hfull := mul_le_mul_of_nonneg_left (negEntropy_lower hp) hτ
  have hparts := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (negEntropy_lower (hp.marginal (restriction j))) (hc j)
  simp only [mul_neg, Finset.sum_neg_distrib] at hparts hfull
  linarith [expected_le_comparator hmin a, (hdiff' a).2]

end AgnosticVC
end

-- ===== from lean/Conjectures/AgnosticVC/OptimizerInterior.lean =====
section
open scoped BigOperators

namespace AgnosticVC

variable {α β κ : Type*} [Fintype α] [Fintype κ]
variable {γ : κ → Type*} [∀ j, Fintype (γ j)]

/-- A convex combination of two probability laws, evaluated coordinatewise. -/
def mix (t : ℝ) (p q : α → ℝ) (a : α) : ℝ := (1 - t) * p a + t * q a

theorem isLaw_mix {t : ℝ} {p q : α → ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hp : IsLaw p) (hq : IsLaw q) : IsLaw (mix t p q) := by
  refine ⟨fun a => add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) (hp.1 a))
    (mul_nonneg ht₀ (hq.1 a)), ?_⟩
  simp [mix, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2]

theorem marginal_mix (r : α → β) (t : ℝ) (p q : α → ℝ) :
    marginal r (mix t p q) = mix t (marginal r p) (marginal r q) := by
  classical
  funext b
  simp [marginal, mix, Finset.sum_add_distrib, Finset.mul_sum]

theorem expected_mix (t : ℝ) (p q loss : α → ℝ) :
    expected (mix t p q) loss = (1 - t) * expected p loss + t * expected q loss := by
  simp [expected, mix, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem negEntropy_mix_le {t : ℝ} {p q : α → ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) :
    negEntropy (mix t p q) ≤ (1 - t) * negEntropy p + t * negEntropy q := by
  unfold negEntropy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ =>
    Real.convexOn_mul_log.2 (hp a) (hq a) (sub_nonneg.mpr ht₁) ht₀ (by ring)

theorem negEntropy_mix_lt {t : ℝ} {p q : α → ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (hne : p ≠ q) :
    negEntropy (mix t p q) < (1 - t) * negEntropy p + t * negEntropy q := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
  unfold negEntropy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun x _ =>
    Real.convexOn_mul_log.2 (hp x) (hq x) (sub_nonneg.mpr ht₁.le) ht₀.le (by ring))
    ⟨a, Finset.mem_univ _, Real.strictConvexOn_mul_log.2 (hp a) (hq a) ha
      (sub_pos.mpr ht₁) ht₀ (by ring)⟩

private theorem objective_marginals_mix_le {t : ℝ} {p q : α → ℝ}
    {coeff : κ → ℝ} {restriction : ∀ j, α → γ j} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hp : IsLaw p) (hq : IsLaw q) (hc : ∀ j, 0 ≤ coeff j) :
    ∑ j, coeff j * negEntropy (marginal (restriction j) (mix t p q)) ≤
      (1 - t) * (∑ j, coeff j * negEntropy (marginal (restriction j) p)) +
      t * (∑ j, coeff j * negEntropy (marginal (restriction j) q)) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [marginal_mix]
  have h := mul_le_mul_of_nonneg_left (negEntropy_mix_le ht₀ ht₁
    (hp.marginal (restriction j)).1 (hq.marginal (restriction j)).1) (hc j)
  linarith only [h]

/-- Positive weight on full entropy makes the minimizing law unique. -/
theorem minimizer_unique {loss : α → ℝ} {τ : ℝ} {coeff : κ → ℝ}
    {restriction : ∀ j, α → γ j} {p q : α → ℝ} (hτ : 0 < τ) (hc : ∀ j, 0 ≤ coeff j)
    (hp : IsLaw p) (hq : IsLaw q)
    (hminp : ∀ r, IsLaw r → objective loss τ coeff restriction p ≤ objective loss τ coeff restriction r)
    (hminq : ∀ r, IsLaw r → objective loss τ coeff restriction q ≤ objective loss τ coeff restriction r) :
    p = q := by
  by_contra hne
  have hm := hminp (mix (1 / 2) p q) (isLaw_mix (by norm_num) (by norm_num) hp hq)
  have he := le_antisymm (hminp q hq) (hminq p hp)
  have h₁ := mul_lt_mul_of_pos_left
    (negEntropy_mix_lt (t := 1 / 2) (by norm_num) (by norm_num) hp.1 hq.1 hne) hτ
  have h₂ := objective_marginals_mix_le (restriction := restriction) (coeff := coeff)
    (t := 1 / 2) (by norm_num) (by norm_num) hp hq hc
  unfold objective at hm he
  rw [expected_mix] at hm
  linarith

private theorem negEntropy_mix_atom_of_zero {p : α → ℝ} (hp : IsLaw p)
    {a : α} (ha : p a = 0) {t : ℝ} (ht : t < 1) :
    negEntropy (mix t p (atom a)) =
      (1 - t) * negEntropy p + (1 - t) * Real.log (1 - t) + t * Real.log t := by
  classical
  have hs (x : α) : mix t p (atom a) x * Real.log (mix t p (atom a) x) =
      (1 - t) * (p x * Real.log (p x)) + (1 - t) * p x * Real.log (1 - t) +
        atom a x * (t * Real.log t) := by
    by_cases hx : x = a
    · simp [hx, ha, atom, mix]
    · simp only [atom, hx, ite_false, mul_zero, add_zero, zero_mul, mix]
      by_cases hz : p x = 0
      · simp [hz]
      · rw [Real.log_mul (sub_pos.mpr ht).ne' hz]
        ring
  unfold negEntropy
  simp only [hs, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hp.2,
    (isLaw_atom a).2, mul_one, one_mul]

/-- Positive full-entropy weight rules out zero mass at every candidate. -/
theorem minimizer_pos {loss : α → ℝ} {τ : ℝ} {coeff : κ → ℝ}
    {restriction : ∀ j, α → γ j} {p : α → ℝ} (hτ : 0 < τ) (hc : ∀ j, 0 ≤ coeff j)
    (hp : IsLaw p)
    (hmin : ∀ q, IsLaw q → objective loss τ coeff restriction p ≤
      objective loss τ coeff restriction q) (a : α) : 0 < p a := by
  by_contra! h
  have ha : p a = 0 := le_antisymm h (hp.1 a)
  let f := objective loss τ coeff restriction p
  let t := Real.exp (min (-1) ((f - loss a) / τ - 1))
  have ht₀ : 0 < t := Real.exp_pos _
  have ht₁ : t < 1 := Real.exp_lt_one_iff.mpr ((min_le_left _ _).trans_lt (by norm_num))
  have hlog : Real.log t ≤ (f - loss a) / τ - 1 := by
    unfold t
    rw [Real.log_exp]
    exact min_le_right _ _
  have hm := hmin _ (isLaw_mix ht₀.le ht₁.le hp (isLaw_atom a))
  have hparts := objective_marginals_mix_le (restriction := restriction) (coeff := coeff)
    ht₀.le ht₁.le hp (isLaw_atom a) hc
  simp only [marginal_atom, negEntropy_atom, mul_zero, Finset.sum_const_zero, add_zero] at hparts
  have hs : τ * Real.log t ≤ f - loss a - τ := by
    have hh := mul_le_mul_of_nonneg_left hlog hτ.le
    rw [mul_sub, mul_one] at hh
    have he : τ * ((f - loss a) / τ) = f - loss a := by field_simp
    rwa [he] at hh
  have hg := mul_le_mul_of_nonneg_left hs ht₀.le
  have hr : τ * ((1 - t) * Real.log (1 - t)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hτ.le (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ht₁.le) (Real.log_nonpos (sub_nonneg.mpr ht₁.le) (by linarith)))
  have hpos : 0 < t * τ := mul_pos ht₀ hτ
  unfold objective at hm
  rw [expected_mix, expected_atom, negEntropy_mix_atom_of_zero hp ha ht₁] at hm
  unfold f objective at hg
  nlinarith only [hm, hg, hr, hpos, hparts]

/-- The unique optimizer, defined by compactness. -/
noncomputable def optimizer [Nonempty α] (loss : α → ℝ) (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) : α → ℝ :=
  (exists_minimizer loss τ coeff restriction).choose

theorem optimizer_isLaw [Nonempty α] (loss : α → ℝ) (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) : IsLaw (optimizer loss τ coeff restriction) :=
  (exists_minimizer loss τ coeff restriction).choose_spec.1

theorem optimizer_min [Nonempty α] (loss : α → ℝ) (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) (q : α → ℝ) (hq : IsLaw q) :
    objective loss τ coeff restriction (optimizer loss τ coeff restriction) ≤
      objective loss τ coeff restriction q :=
  (exists_minimizer loss τ coeff restriction).choose_spec.2 q hq

theorem optimizer_pos [Nonempty α] (loss : α → ℝ) {τ : ℝ} {coeff : κ → ℝ}
    (restriction : ∀ j, α → γ j) (hτ : 0 < τ) (hc : ∀ j, 0 ≤ coeff j) (a : α) :
    0 < optimizer loss τ coeff restriction a :=
  minimizer_pos hτ hc (optimizer_isLaw loss τ coeff restriction)
    (optimizer_min loss τ coeff restriction) a

end AgnosticVC
end

-- ===== from lean/Conjectures/AgnosticVC/LearnerContinuity.lean =====
section
/-! Measurability of the optimizer for a full vector of random loss weights. -/


namespace AgnosticVC

variable {α κ : Type*} [Fintype α] [Nonempty α] [Fintype κ]
variable {γ : κ → Type*} [∀ j, Fintype (γ j)]

/-- At fixed positive full temperature and nonnegative restriction coefficients, the
entire optimizing probability vector is continuous in all losses simultaneously. -/
theorem continuous_optimizer {τ : ℝ} {coeff : κ → ℝ} (hτ : 0 < τ) (hc : ∀ j, 0 ≤ coeff j)
    (restriction : ∀ j, α → γ j) :
    Continuous (fun loss : α → ℝ => optimizer loss τ coeff restriction) := by
  let P := {p : α → ℝ // IsLaw p}
  let : CompactSpace P := isCompact_iff_compactSpace.mp isCompact_laws
  let f : (α → ℝ) → P := fun L => ⟨optimizer L τ coeff restriction, optimizer_isLaw ..⟩
  have joint : Continuous fun z : (α → ℝ) × P =>
      objective z.1 τ coeff restriction z.2.val := by
    have hp : Continuous (fun z : (α → ℝ) × P => (z.2.val : α → ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have l (i : α) : Continuous fun z : (α → ℝ) × P => z.1 i :=
      (continuous_apply i).comp continuous_fst
    have w (i : α) : Continuous fun z : (α → ℝ) × P => z.2.val i :=
      (continuous_apply i).comp hp
    unfold objective expected
    exact ((continuous_finsetSum _ fun i _ => (w i).mul (l i)).add
      (continuous_const.mul (continuous_negEntropy.comp hp))).add
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_negEntropy.comp
        (continuous_pi fun b => (continuous_marginal_apply (restriction j) b).comp hp)))
  have right (r : P) : Continuous fun z : (α → ℝ) × P =>
      objective z.1 τ coeff restriction r.val := by
    unfold objective expected
    fun_prop
  have graph : f.graph = ⋂ r : P, {z | objective z.1 τ coeff restriction z.2.val ≤
                                         objective z.1 τ coeff restriction r.val} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    change (f z.1 = z.2) ↔ _
    constructor
    · intro h r
      rw [← h]
      exact optimizer_min _ _ _ _ _ r.property
    · intro h
      apply Subtype.ext
      exact minimizer_unique hτ hc (optimizer_isLaw ..) z.2.property
        (optimizer_min z.1 τ coeff restriction) (fun r hr => h ⟨r,hr⟩)
  have cf : Continuous f := continuous_of_isClosed_graph (graph ▸
    isClosed_iInter (fun r => isClosed_le joint (right r)))
  exact continuous_subtype_val.comp cf

end AgnosticVC
end

-- ===== from lean/Conjectures/AgnosticVC/Learner.lean =====
section
/-! The distribution-independent proper learner on a labeled sample. The weights
are continuous independent uniform random variables. The sum and integral give
the actual law on the finite set of realized traces. -/


open MeasureTheory
open scoped BigOperators

namespace AgnosticVC

/-- Parameters are chosen at the training size and kept fixed for block deletions. -/
structure Schedule where
  levels : ℕ
  size : Fin levels → ℕ
  coeff : Fin levels → ℝ
  temperature : ℝ

/-- The largest j with d * 16^j ≤ n when 1 ≤ d ≤ n. -/
def depth (n d : ℕ) := Nat.log 16 (n / d)

noncomputable def temperatureAt (n d j : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) / d) / (21 / 20 : ℝ) ^ j

noncomputable def schedule (n d : ℕ) : Schedule where
  levels := depth n d + 1
  size j := d * 4 ^ j.val
  coeff j := temperatureAt n d j.val - temperatureAt n d (j.val+1)
  temperature := temperatureAt n d (depth n d + 1)

theorem schedule_temperature_pos {n d : ℕ} (hd : 0 < d) (hn : 0 < n) :
    0 < (schedule n d).temperature := by
  change 0 < Real.sqrt ((n : ℝ) / d) / (21 / 20 : ℝ) ^ _
  positivity

theorem schedule_coeff_nonneg (n d : ℕ) (j : Fin (schedule n d).levels) :
    0 ≤ (schedule n d).coeff j := by
  change 0 ≤ temperatureAt n d j.val - temperatureAt n d (j.val+1)
  unfold temperatureAt
  rw [sub_nonneg, pow_succ]
  apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
  exact le_mul_of_one_le_right (by positivity) (by norm_num)

abbrev SampleSubset (I : Type*) [Fintype I] (σ : Schedule) :=
  (j : Fin σ.levels) × {M : Finset I // M.card = σ.size j}

/-- Averaging each restriction entropy uniformly among sets of its size. -/
noncomputable def restrictionCoeff {I : Type*} [Fintype I] (σ : Schedule)
    (k : SampleSubset I σ) : ℝ :=
  σ.coeff k.1 / (Fintype.card {M : Finset I // M.card = σ.size k.1} : ℝ)

variable {I H X : Type*} [Fintype I] [DecidableEq I]

abbrev TraceSpace (predict : H → X → Bool) (x : I → X) := ↥(sampleFamily predict x)

instance traceSpace_nonempty [Nonempty H] (predict : H → X → Bool) (x : I → X) :
    Nonempty (TraceSpace predict x) :=
  Nonempty.map (fun h : H => ⟨sampleTrace predict x h, sampleTrace_mem predict x h⟩) inferInstance

/-- Project to the realized traces on the restriction. This finite codomain preserves the
VC trace count used in the entropy comparison. -/
noncomputable def restrictTrace (predict : H → X → Bool) (x : I → X) (σ : Schedule)
    (k : SampleSubset I σ) (v : TraceSpace predict x) :
    ↥(traceRestriction (sampleFamily predict x) k.2.val) :=
  ⟨k.2.val ∩ v.val, Finset.mem_image.mpr ⟨v.val, v.property, rfl⟩⟩

noncomputable def mistakeCount (y : I → Bool) (w : I → ℝ) (v : Finset I) : ℝ :=
  ∑ i, if decide (i ∈ v) = y i then 0 else w i

variable [Nonempty H]

noncomputable def traceLaw (σ : Schedule) (predict : H → X → Bool) (x : I → X)
    (y : I → Bool) (w : I → ℝ) : TraceSpace predict x → ℝ :=
  optimizer (fun v => mistakeCount y w v.val) σ.temperature
    (restrictionCoeff σ) (restrictTrace predict x σ)

theorem traceLaw_isLaw (σ : Schedule) (predict : H → X → Bool) (x : I → X)
    (y : I → Bool) (w : I → ℝ) : IsLaw (traceLaw σ predict x y w) :=
  optimizer_isLaw _ _ _ _

theorem continuous_traceLaw {σ : Schedule} (hτ : 0 < σ.temperature)
    (ha : ∀ j, 0 ≤ σ.coeff j) (predict : H → X → Bool) (x : I → X) (y : I → Bool) :
    Continuous (traceLaw σ predict x y) := by
  apply (continuous_optimizer hτ (fun k => div_nonneg (ha k.1) (Nat.cast_nonneg _))
    (restrictTrace predict x σ)).comp
  apply continuous_pi
  intro v
  unfold mistakeCount
  apply continuous_finsetSum
  intro i _
  split <;> fun_prop

/-- Uniform draws in [0,1] scaled to training weights in [0,2]. -/
noncomputable def weightDraw {I : Type*} (u : I → unitInterval) : I → ℝ :=
  fun i => 2 * (u i : ℝ)

noncomputable def weightMeasure (I : Type*) [Fintype I] : Measure (I → unitInterval) :=
  Measure.pi (fun _ : I => (volume : Measure unitInterval))

instance {I : Type*} [Fintype I] : IsProbabilityMeasure (weightMeasure I) := by
  unfold weightMeasure
  infer_instance

noncomputable def learnedTraceMass (σ : Schedule) (predict : H → X → Bool) (x : I → X)
    (y : I → Bool) (v : TraceSpace predict x) : ℝ :=
  ∫ u, traceLaw σ predict x y (weightDraw u) v ∂weightMeasure I

theorem integrable_traceLaw {σ : Schedule} (hτ : 0 < σ.temperature) (ha : ∀ j, 0 ≤ σ.coeff j)
    (predict : H → X → Bool) (x : I → X) (y : I → Bool) (v : TraceSpace predict x) :
    Integrable (fun u => traceLaw σ predict x y (weightDraw u) v) (weightMeasure I) := by
  have cw : Continuous (weightDraw (I := I)) := by unfold weightDraw; fun_prop
  have cf := ((continuous_apply v).comp (continuous_traceLaw hτ ha predict x y)).comp cw
  apply Integrable.of_bound cf.aestronglyMeasurable 1
  filter_upwards with u
  exact (Real.norm_of_nonneg ((traceLaw_isLaw σ predict x y _).1 v)).le.trans
    ((traceLaw_isLaw σ predict x y _).le_one v)

theorem learnedTraceMass_isLaw {σ : Schedule} (hτ : 0 < σ.temperature) (ha : ∀ j, 0 ≤ σ.coeff j)
    (predict : H → X → Bool) (x : I → X) (y : I → Bool) :
    IsLaw (learnedTraceMass σ predict x y) := by
  refine ⟨fun v => integral_nonneg (fun u => (traceLaw_isLaw σ predict x y _).1 v), ?_⟩
  unfold learnedTraceMass
  rw [← integral_finsetSum _ (fun v _ => integrable_traceLaw hτ ha predict x y v)]
  simp only [(traceLaw_isLaw σ predict x y _).2]
  simp

/-- Push the trace optimizer through a choice of named output for each trace. -/
noncomputable def traceReadoutLearner {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (z : Fin n → X × Bool)
    (represent : TraceSpace predict (fun i => (z i).1) → H) : PMF H := by
  classical
  let x := fun i => (z i).1
  let y := fun i => (z i).2
  let w := learnedTraceMass (schedule n d) predict x y
  have hw : IsLaw w := learnedTraceMass_isLaw
    (schedule_temperature_pos hd (hd.trans_le hn)) (schedule_coeff_nonneg n d) predict x y
  have hnorm : ∑ v, ENNReal.ofReal (w v) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hw.1 v), hw.2, ENNReal.ofReal_one]
  exact (PMF.ofFintype (fun v => ENNReal.ofReal (w v)) hnorm).map represent

/-- The distribution on actual hypotheses, using the globally ordered representatives. -/
noncomputable def properLearner [TraceOrder H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (z : Fin n → X × Bool) : PMF H :=
  traceReadoutLearner hd hn predict z (canonicalRep predict (fun i => (z i).1))

end AgnosticVC
end

-- ===== from lean/Conjectures/AgnosticVC/Information.lean =====
section
/-! The selector-information inequality for the agnostic VC learner, in nats. -/


open scoped BigOperators

namespace AgnosticVC

open SteinkeZakynthinou
open SteinkeZakynthinou.Learner (selectorMean)

/-- Squared Hellinger distance without the factor of one half. -/
noncomputable def hellingerSq {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2

theorem hellingerSq_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) :
    0 ≤ hellingerSq p q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hellingerSq_triangle {α : Type*} [Fintype α] (p q r : α → ℝ) :
    hellingerSq p q ≤ 2 * (hellingerSq p r + hellingerSq q r) := by
  unfold hellingerSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by
    nlinarith [sq_nonneg (Real.sqrt (p a) + Real.sqrt (q a) - 2 * Real.sqrt (r a))]

private theorem weighted_log_le {p m : ℝ} (hp : 0 ≤ p) (hm : 0 < m) :
    p * Real.log (p / m) ≤ p * (p / m - 1) := by
  rcases hp.eq_or_lt with h | h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h hm)) h.le

/-- The pointwise inequality also covers outputs present on only one side of a deletion. -/
theorem jsTerm_le_sqrt_sub_sq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    jsTerm p q ≤ (Real.sqrt p - Real.sqrt q)^2 := by
  by_cases h : p + q = 0
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    simp [hp0, hq0, jsTerm_zero_right]
  have hs : 0 < p + q := lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm h)
  have hm : 0 < (p + q) / 2 := by positivity
  have hsquares : (Real.sqrt p + Real.sqrt q)^2 ≤ 2 * (p+q) := by
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq, sq_nonneg (Real.sqrt p - Real.sqrt q)]
  have hdiff : p - q = (Real.sqrt p - Real.sqrt q) * (Real.sqrt p + Real.sqrt q) := by
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]
  rw [jsTerm_eq hp hq]
  calc
    _ ≤ (p * (p / ((p+q)/2) - 1) + q * (q / ((p+q)/2) - 1)) / 2 :=
      div_le_div_of_nonneg_right (add_le_add (weighted_log_le hp hm) (weighted_log_le hq hm))
        (by norm_num)
    _ = (p - q)^2 / (2*(p+q)) := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity), hdiff, mul_pow]
      exact mul_le_mul_of_nonneg_left hsquares (sq_nonneg _)

/-- Information in the output channel is controlled by deleting either member
of each row from a common law. Output names are indexed identically in all laws. -/
theorem channelInfo_le_deletionCharges {n : ℕ} {α : Type*} [Fintype α]
    (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a)
    (full : Fin n → Selector n → α → ℝ) :
    channelInfo p ≤ ∑ i : Fin n, selectorMean (fun s =>
      2 * (hellingerSq (p (Function.update s i false)) (full i s) +
        hellingerSq (p (Function.update s i true)) (full i s))) := by
  refine (channelInfo_le_js p hp).trans (Finset.sum_le_sum fun i _ =>
    selectorMean_mono fun s => ?_)
  exact (Finset.sum_le_sum fun a _ => jsTerm_le_sqrt_sub_sq (hp _ a) (hp _ a)).trans
    (hellingerSq_triangle _ _ (full i s))

private theorem selectorMean_update_add {n : ℕ} (f : Selector n → ℝ) (i : Fin n) :
    selectorMean (fun s => f (Function.update s i false) + f (Function.update s i true)) =
      2 * selectorMean f := by
  let flip (s : Selector n) : Selector n := Function.update s i (!(s i))
  have hf : Function.Involutive flip := by
    intro s
    funext j
    by_cases h : j = i
    · subst j
      simp [flip]
    · simp [flip, Function.update_of_ne h]
  let e : Selector n ≃ Selector n := ⟨flip, flip, hf, hf⟩
  have hmean : selectorMean (fun s => f (flip s)) = selectorMean f := by
    unfold selectorMean
    rw [Fintype.sum_equiv e (fun s => f (flip s)) f (fun _ => rfl)]
  have hsum (s : Selector n) : f (Function.update s i false) + f (Function.update s i true) =
      f s + f (flip s) := by
    cases h : s i with
    | false => simp [flip, h, show Function.update s i false = s by simp [h]]
    | true => simp [flip, h, show Function.update s i true = s by simp [h], add_comm]
  simp_rw [hsum]
  rw [selectorMean_add, hmean, two_mul]

/-- Compare both choices in each row with the law on the same deleted sample. Averaging
over the fair bit then charges the two comparisons to the respective selected samples. -/
theorem channelInfo_le_commonDeletion {n : ℕ} {α : Type*} [Fintype α]
    (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a)
    (deleted : Fin n → Selector n → α → ℝ) (charge : Fin n → Selector n → ℝ)
    (B : ℝ) (hbudget : ∀ s, ∑ i, charge i s ≤ B)
    (hcharge : ∀ i s b, hellingerSq (p (Function.update s i b)) (deleted i s) ≤
      charge i (Function.update s i b)) : channelInfo p ≤ 4 * B := by
  calc
    _ ≤ ∑ i : Fin n, selectorMean (fun s => 2 *
        (charge i (Function.update s i false) + charge i (Function.update s i true))) :=
      (channelInfo_le_deletionCharges p hp deleted).trans
        (Finset.sum_le_sum fun i _ => selectorMean_mono fun s => by
          linarith only [hcharge i s false, hcharge i s true])
    _ = 4 * selectorMean (fun s => ∑ i, charge i s) := by
      rw [average_coordinate_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [show ∀ a : ℝ, 2 * a = a * 2 by intro; ring,
        selectorMean_mul_const, selectorMean_update_add]
      ring
    _ ≤ 4 * B := by
      rw [← selectorMean_const (n := n) B]
      exact mul_le_mul_of_nonneg_left (selectorMean_mono hbudget) (by norm_num)

/-- A coarse bound for the case where dimension equals the sample size. -/
theorem channelInfo_le_two_mul_size {n : ℕ} {α : Type*} [Fintype α]
    (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a) (hm : ∀ s, ∑ a, p s a = 1) :
    channelInfo p ≤ 2 * n := by
  refine (channelInfo_le_js p hp).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ => by
      rw [← selectorMean_const (n := n) (2 : ℝ)]
      apply selectorMean_mono
      intro s
      let u := Function.update s i false
      let v := Function.update s i true
      calc
        _ ≤ ∑ a, (Real.sqrt (p u a) - Real.sqrt (p v a))^2 :=
          Finset.sum_le_sum fun a _ => jsTerm_le_sqrt_sub_sq (hp u a) (hp v a)
        _ ≤ ∑ a, (p u a + p v a) := Finset.sum_le_sum fun a _ => by
          nlinarith only [Real.sq_sqrt (hp u a), Real.sq_sqrt (hp v a),
            mul_nonneg (Real.sqrt_nonneg (p u a)) (Real.sqrt_nonneg (p v a))]
        _ = 2 := by rw [Finset.sum_add_distrib, hm, hm]; norm_num
    _ = _ := by simp [mul_comm]

end AgnosticVC
end

-- ===== from lean/Conjectures/AgnosticVC/Output.lean =====
section
/-! Encode complete hypothesis names by a common finite alphabet on each supersample. -/


open scoped BigOperators

namespace AgnosticVC

variable {I K H X : Type*} [Fintype I] [Fintype K] [TraceOrder H]

/-- Embed a realized sub-block trace into the full block by the predictions of
its canonical representative on *all* positions. -/
noncomputable def extendTrace (predict : H → X → Bool) (x : I → X) (e : K → I)
    (v : TraceSpace predict (x ∘ e)) : TraceSpace predict x :=
  ⟨sampleTrace predict x (canonicalRep predict (x ∘ e) v), sampleTrace_mem ..⟩

theorem canonicalRep_extendTrace (predict : H → X → Bool) (x : I → X) (e : K → I)
    (v : TraceSpace predict (x ∘ e)) :
    canonicalRep predict x (extendTrace predict x e v) = canonicalRep predict (x ∘ e) v :=
  canonicalRep_refinement predict x e v

theorem extendTrace_injective (predict : H → X → Bool) (x : I → X) (e : K → I) :
    Function.Injective (extendTrace predict x e) := by
  intro v w he
  apply canonicalRep_injective predict (x ∘ e)
  simpa only [canonicalRep_extendTrace] using congrArg (canonicalRep predict x) he

/-- The exact PMF on returned hypothesis names evaluated at a full-block representative. -/
theorem properLearner_mass [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (x : I → X) (e : Fin n → I) (y : Fin n → Bool)
    (v : TraceSpace predict x) :
    (properLearner hd hn predict (fun i => (x (e i), y i)) (canonicalRep predict x v)).toReal =
      marginal (extendTrace predict x e) (learnedTraceMass (schedule n d) predict (x ∘ e) y) v := by
  classical
  let p := learnedTraceMass (schedule n d) predict (x ∘ e) y
  have hp : IsLaw p := learnedTraceMass_isLaw
    (schedule_temperature_pos hd (hd.trans_le hn)) (schedule_coeff_nonneg n d) predict _ _
  have he (w : TraceSpace predict (x ∘ e)) :
      canonicalRep predict x v = canonicalRep predict (x ∘ e) w ↔ extendTrace predict x e w = v := by
    rw [← canonicalRep_extendTrace predict x e w, (canonicalRep_injective predict x).eq_iff, eq_comm]
  unfold properLearner traceReadoutLearner
  rw [PMF.map_apply, tsum_fintype]
  change (∑ w, if canonicalRep predict x v = canonicalRep predict (x ∘ e) w
    then ENNReal.ofReal (p w) else 0).toReal = marginal _ p v
  simp_rw [he]
  rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg (fun w _ => hp.1 w),
      ENNReal.toReal_ofReal (Finset.sum_nonneg (fun w _ => hp.1 w))]
  simp only [marginal, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : extendTrace predict x e a = v <;> simp [ha]

/-- The carrier for the fixed-pool information sum contains every possible output name. -/
theorem properLearner_supported [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (x : I → X) (e : Fin n → I) (y : Fin n → Bool) {h : H}
    (hh : h ∈ (properLearner hd hn predict (fun i => (x (e i), y i))).support) :
    ∃ v : TraceSpace predict x, canonicalRep predict x v = h := by
  classical
  unfold properLearner traceReadoutLearner at hh
  obtain ⟨v, _, hv⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
  exact ⟨extendTrace predict x e v, (canonicalRep_extendTrace predict x e v).trans hv⟩

abbrev Pool (n : ℕ) (X : Type*) := (Fin n × Bool) → X × Bool

/-- At a fixed pool, every output hypothesis is encoded by its complete prediction
trace there. Global coherence of the representative makes this encoding injective. -/
noncomputable def outputChannel [Nonempty H] {n d : ℕ} (_hd : 0 < d) (_hn : d ≤ n)
    (predict : H → X → Bool) (z : Pool n X) (s : Fin n → Bool) :
    TraceSpace predict (fun i => (z i).1) → ℝ :=
  marginal (extendTrace predict (fun i => (z i).1) (fun i => (i,s i)))
    (learnedTraceMass (schedule n d) predict (fun i => (z (i,s i)).1) (fun i => (z (i,s i)).2))

theorem outputChannel_isLaw [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (z : Pool n X) (s : Fin n → Bool) :
    IsLaw (outputChannel hd hn predict z s) := by
  exact (learnedTraceMass_isLaw (schedule_temperature_pos hd (hd.trans_le hn))
    (schedule_coeff_nonneg n d) predict _ _).marginal _

/-- Mutual information of the full returned hypothesis and the fair selector
conditioned on this pool. The carrier consists of distinct actual output names. -/
noncomputable def poolInformation [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (z : Pool n X) : ℝ :=
  SteinkeZakynthinou.channelInfo (outputChannel hd hn predict z)

theorem poolInformation_eq_original [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (z : Pool n X) :
    poolInformation hd hn predict z =
      SteinkeZakynthinou.Learner.selectorMean fun s =>
        ∑ v : TraceSpace predict (fun i => (z i).1),
          let mass (s' : Fin n → Bool) := (properLearner hd hn predict
            (fun i => z (i,s' i)) (canonicalRep predict (fun i => (z i).1) v)).toReal
          SteinkeZakynthinou.relativeTerm (mass s) (SteinkeZakynthinou.Learner.selectorMean mass) := by
  rw [poolInformation, SteinkeZakynthinou.channelInfo_eq _ (fun s => (outputChannel_isLaw hd hn predict z s).1)]
  have he (s : Fin n → Bool) (v : TraceSpace predict (fun i => (z i).1)) :
      (properLearner hd hn predict (fun i => z (i,s i))
        (canonicalRep predict (fun i => (z i).1) v)).toReal = outputChannel hd hn predict z s v :=
    properLearner_mass hd hn predict (fun i => (z i).1) (fun i => (i,s i)) (fun i => (z (i,s i)).2) v
  simp only [he]

end AgnosticVC
end

-- ===== from lean/Conjectures/AgnosticVC/OriginalInformation.lean =====
section
/-! The actual joint PMF and the product of its marginals at a fixed pool. -/


open scoped BigOperators ENNReal

namespace AgnosticVC

open SteinkeZakynthinou
open SteinkeZakynthinou.Learner (selectorMean)

variable {H X : Type*} {n d : ℕ}

/-- Uniform on all selector vectors, equivalently the law of independent fair bits. -/
noncomputable def fairSelectorLaw (n : ℕ) : PMF (Selector n) :=
  PMF.ofFintype (fun _ => (Fintype.card (Selector n) : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply ENNReal.mul_inv_cancel <;> simp)

@[simp] theorem fairSelectorLaw_apply (s : Selector n) :
    fairSelectorLaw n s = (Fintype.card (Selector n) : ℝ≥0∞)⁻¹ := rfl

/-- Every selector vector has the same probability `2⁻ⁿ`. -/
theorem fairSelectorLaw_apply_pow (s : Selector n) : fairSelectorLaw n s = ((2 : ℝ≥0∞)^n)⁻¹ := by
  rw [fairSelectorLaw_apply]
  simp [Selector]

/-- Draw the fair selector and the actual output hypothesis of the specified learner. -/
noncomputable def originalPoolJoint (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) : PMF (Selector n × H) :=
  (fairSelectorLaw n).bind fun s =>
    (A (fun i => z (i, s i))).map (Prod.mk s)

@[simp] theorem originalPoolJoint_apply (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) (s : Selector n) (h : H) :
    originalPoolJoint A z (s, h) =
      fairSelectorLaw n s * A (fun i => z (i, s i)) h := by
  classical
  rw [originalPoolJoint, PMF.bind_apply, tsum_eq_single s]
  · simp
  · intro t ht
    simp [Ne.symm ht]

/-- The first marginal of the actual joint law is the prescribed fair selector. -/
theorem originalPoolJoint_map_fst (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) :
    (originalPoolJoint A z).map Prod.fst = fairSelectorLaw n := by
  simp only [originalPoolJoint, PMF.map_bind, PMF.map_comp]
  have he (s : Selector n) : (Prod.fst ∘ Prod.mk s : H → Selector n) = Function.const H s := rfl
  simp only [he, PMF.map_const, PMF.bind_pure]

/-- The actual marginal law of the returned hypothesis, averaging over all selectors. -/
noncomputable def originalPoolOutput (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) : PMF H :=
  (originalPoolJoint A z).map Prod.snd

theorem originalPoolOutput_eq_bind (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) :
    originalPoolOutput A z = (fairSelectorLaw n).bind fun s => A (fun i => z (i, s i)) := by
  simp only [originalPoolOutput, originalPoolJoint, PMF.map_bind, PMF.map_comp]
  have he (s : Selector n) : (Prod.snd ∘ Prod.mk s : H → H) = id := rfl
  simp only [he, PMF.map_id]

theorem originalPoolOutput_apply_real (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) (h : H) :
    (originalPoolOutput A z h).toReal =
      selectorMean (fun s => (A (fun i => z (i, s i)) h).toReal) := by
  rw [originalPoolOutput_eq_bind, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul, fairSelectorLaw_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, selectorMean, div_eq_inv_mul]
  · intro s _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- Independent sampling from the two true marginals of the original joint law. -/
noncomputable def originalPoolMarginalProduct (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) : PMF (Selector n × H) :=
  ((originalPoolJoint A z).map Prod.fst).bind fun s => (originalPoolOutput A z).map (Prod.mk s)

@[simp] theorem originalPoolMarginalProduct_apply (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) (s : Selector n) (h : H) :
    originalPoolMarginalProduct A z (s,h) =
      fairSelectorLaw n s * originalPoolOutput A z h := by
  classical
  rw [originalPoolMarginalProduct, originalPoolJoint_map_fst, PMF.bind_apply, tsum_eq_single s]
  · simp
  · intro t ht
    simp [Ne.symm ht]

/-- Every positive joint mass has positive mass under the product of its actual marginals. -/
theorem originalPoolJoint_support_subset (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) :
    (originalPoolJoint A z).support ⊆ (originalPoolMarginalProduct A z).support := by
  rintro ⟨s,h⟩ hs
  rw [PMF.mem_support_iff, originalPoolJoint_apply, mul_ne_zero_iff] at hs
  rw [PMF.mem_support_iff, originalPoolMarginalProduct_apply, mul_ne_zero_iff]
  refine ⟨hs.1, ?_⟩
  have hm := (PMF.mem_support_map_iff Prod.snd (originalPoolJoint A z) h).2
    ⟨(s,h), by rwa [PMF.mem_support_iff, originalPoolJoint_apply, mul_ne_zero_iff], rfl⟩
  exact (PMF.mem_support_iff _ _).mp hm

/-- Every atom of the actual joint PMF uses the name of a full-pool representative. -/
theorem originalPoolJoint_supported [Nonempty H] [TraceOrder H] (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (z : Pool n X) {sh : Selector n × H}
    (hs : sh ∈ (originalPoolJoint (properLearner hd hn predict) z).support) :
    ∃ v : TraceSpace predict (fun i => (z i).1), canonicalRep predict (fun i => (z i).1) v = sh.2 := by
  rw [PMF.mem_support_iff] at hs
  rcases sh with ⟨s,h⟩
  rw [originalPoolJoint_apply, mul_ne_zero_iff] at hs
  exact properLearner_supported hd hn predict (fun i => (z i).1) (fun i => (i,s i))
    (fun i => (z (i,s i)).2) ((PMF.mem_support_iff _ _).mpr hs.2)

/-- Mutual information as the exact discrete KL mass formula for the actual joint PMF and its
marginal product. The support inclusion above makes every nonzero summand finite. -/
noncomputable def originalPoolInformation (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) : ℝ :=
  ∑' sh : Selector n × H, (originalPoolJoint A z sh).toReal *
    Real.log ((originalPoolJoint A z sh).toReal / (originalPoolMarginalProduct A z sh).toReal)

private theorem channelInfo_eq_log_ratio {A : Type*} [Fintype A] (p : Selector n → A → ℝ)
    (hp : ∀ s a, 0 ≤ p s a) :
    channelInfo p = selectorMean (fun s => ∑ a, p s a * Real.log (p s a / selectorMean (fun t => p t a))) := by
  unfold channelInfo
  rw [selectorMean_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  let q := selectorMean (fun s => p s a)
  have he (s : Selector n) : p s a * Real.log (p s a / q) = p s a * Real.log (p s a) - p s a * Real.log q := by
    by_cases h : p s a = 0
    · simp [h]
    have hq : q ≠ 0 := fun hq => h (eq_zero_of_selectorMean_eq_zero (fun t => hp t a) hq s)
    rw [Real.log_div h hq, mul_sub]
  change entropyGap (fun s => p s a) = selectorMean (fun s => p s a * Real.log (p s a / q))
  simp only [he, selectorMean_sub, selectorMean_mul_const, entropyGap, entropyTerm, q]

/-- Any common finite alphabet containing the names returned on a fixed pool
computes the exact mutual information of the whole output. -/
theorem originalPoolInformation_eq_channelInfo_of_embedding
    {V : Type*} [Fintype V] (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) (rep : V ↪ H)
    (p : Selector n → V → ℝ) (hp : ∀ s v, 0 ≤ p s v)
    (hmass : ∀ (s : Selector n) v, (A (fun i => z (i,s i)) (rep v)).toReal = p s v)
    (hsupport : ∀ (s : Selector n) h, A (fun i => z (i,s i)) h ≠ 0 → ∃ v, rep v = h) :
    originalPoolInformation A z = channelInfo p := by
  symm
  classical
  let em : Selector n × V → Selector n × H := fun x => (x.1, rep x.2)
  let J := originalPoolJoint (A) z
  let Q := originalPoolMarginalProduct (A) z
  let f := fun sh : Selector n × H => (J sh).toReal * Real.log ((J sh).toReal / (Q sh).toReal)
  have he : Function.Injective em := by
    intro v w h
    have h₁ := congrArg (fun a : Selector n × H => a.1) h
    have h₂ := congrArg (fun a : Selector n × H => a.2) h
    exact Prod.ext h₁ (rep.injective h₂)
  have hf (sh : Selector n × H) (h : sh ∉ Finset.univ.image em) : f sh = 0 := by
    have hzero : J sh = 0 := by
      by_contra hnz
      have hs : A (fun i => z (i,sh.1 i)) sh.2 ≠ 0 := by
        rcases sh with ⟨s,g⟩
        change originalPoolJoint A z (s,g) ≠ 0 at hnz
        rw [originalPoolJoint_apply, mul_ne_zero_iff] at hnz
        exact hnz.2
      obtain ⟨v, hv⟩ := hsupport sh.1 sh.2 hs
      exact h (Finset.mem_image.mpr ⟨(sh.1,v), Finset.mem_univ _, Prod.ext rfl hv⟩)
    simp [f, hzero]
  let w : ℝ := (Fintype.card (Selector n) : ℝ)⁻¹
  have hw : w ≠ 0 := by unfold w; positivity
  have hR (s : Selector n) (v : V) : (J (em (s,v))).toReal = w * p s v := by
    change (originalPoolJoint (A) z (s,rep v)).toReal = _
    rw [originalPoolJoint_apply, ENNReal.toReal_mul, fairSelectorLaw_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, hmass]
  have hQ (s : Selector n) (v : V) : (Q (em (s,v))).toReal = w * selectorMean (fun t => p t v) := by
    change (originalPoolMarginalProduct (A) z (s,rep v)).toReal = _
    simp only [originalPoolMarginalProduct_apply, ENNReal.toReal_mul, fairSelectorLaw_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, originalPoolOutput_apply_real, hmass, w]
  have hlog (s : Selector n) (v : V) : f (em (s,v)) = w * (p s v * Real.log (p s v / selectorMean fun t => p t v)) := by
    unfold f
    rw [hR, hQ, mul_div_mul_left _ _ hw, mul_assoc]
  change channelInfo p = ∑' sh, f sh
  rw [tsum_eq_sum (s := Finset.univ.image em) hf, Finset.sum_image (fun _ _ _ _ h => he h),
    Fintype.sum_prod_type, channelInfo_eq_log_ratio p hp]
  simp only [hlog, ← Finset.mul_sum, selectorMean, div_eq_inv_mul, w]

/-- The finite channel calculation is the discrete KL divergence of the actual hypothesis
and fair selector from the product of their actual marginal laws. -/
theorem originalPoolInformation_eq_poolInformation [Nonempty H] [TraceOrder H] (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (z : Pool n X) :
    originalPoolInformation (properLearner hd hn predict) z = poolInformation hd hn predict z := by
  let x : Fin n × Bool → X := fun i => (z i).1
  let rep : TraceSpace predict x ↪ H := ⟨canonicalRep predict x, canonicalRep_injective predict x⟩
  apply originalPoolInformation_eq_channelInfo_of_embedding (properLearner hd hn predict) z rep
    (outputChannel hd hn predict z) (fun s v => (outputChannel_isLaw hd hn predict z s).1 v)
  · intro s v
    exact properLearner_mass hd hn predict x (fun i => (i,s i)) (fun i => (z (i,s i)).2) v
  · intro s h hs
    exact properLearner_supported hd hn predict x (fun i => (i,s i)) (fun i => (z (i,s i)).2)
      ((PMF.mem_support_iff _ _).mpr hs)

end AgnosticVC
end

-- ===== from lean/Conjectures/AgnosticVC/OriginalKL.lean =====
section
/-! The measure-theoretic KL interpretation of the original fixed-pool information. -/


open scoped ENNReal

namespace AgnosticVC

open MeasureTheory
private theorem pmf_klDiv_of_finite_support {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (p q : PMF A) (hf : p.support.Finite)
    (hsub : p.support ⊆ q.support) :
    InformationTheory.klDiv p.toMeasure q.toMeasure ≠ ⊤ ∧
    (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal =
      ∑' a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  have h_ac : p.toMeasure ≪ q.toMeasure := by
    apply Measure.AbsolutelyContinuous.mk
    intro s hs hq
    exact (p.toMeasure_apply_eq_zero_iff hs).mpr
      (((q.toMeasure_apply_eq_zero_iff hs).mp hq).mono_left hsub)
  have hi : Integrable (llr p.toMeasure q.toMeasure) p.toMeasure := by
    have h := IntegrableOn.of_finite (μ := p.toMeasure) (f := llr p.toMeasure q.toMeasure) hf
    simpa only [IntegrableOn, PMF.restrict_toMeasure_support] using h
  refine ⟨InformationTheory.klDiv_ne_top h_ac hi, ?_⟩
  rw [InformationTheory.toReal_klDiv_of_measure_eq h_ac (by simp), PMF.integral_eq_tsum _ _ hi]
  apply tsum_congr
  intro a
  by_cases hp : p a = 0
  · simp [hp]
  have hq := (q.mem_support_iff a).mp (hsub ((p.mem_support_iff a).mpr hp))
  have hs := congrArg (fun m : Measure A => m {a}) (Measure.withDensity_rnDeriv_eq _ _ h_ac)
  change (q.toMeasure.withDensity (p.toMeasure.rnDeriv q.toMeasure)) {a} = p.toMeasure {a} at hs
  rw [withDensity_apply _ (measurableSet_singleton a), lintegral_singleton,
    p.toMeasure_apply_singleton a (measurableSet_singleton a),
    q.toMeasure_apply_singleton a (measurableSet_singleton a)] at hs
  have ht := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_mul] at ht
  have he : (p.toMeasure.rnDeriv q.toMeasure a).toReal = (p a).toReal / (q a).toReal :=
    (eq_div_iff (ENNReal.toReal_pos hq (q.apply_ne_top a)).ne').mpr ht
  rw [smul_eq_mul, llr, he]

open SteinkeZakynthinou

variable {H X : Type*} [MeasurableSpace H] [MeasurableSingletonClass H] {n d : ℕ}

private theorem pmf_bind_prod_toMeasure {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (p : PMF A) (q : PMF B) :
    (p.bind fun a => q.map (Prod.mk a)).toMeasure = p.toMeasure.prod q.toMeasure := by
  classical
  symm
  apply Measure.prod_eq
  intro S T hS hT
  rw [PMF.toMeasure_bind_apply _ _ _ (hS.prod hT)]
  have hmap (a : A) : (q.map (Prod.mk a)).toMeasure (S ×ˢ T) =
      if a ∈ S then q.toMeasure T else 0 := by
    rw [PMF.toMeasure_map_apply _ _ _ measurable_prodMk_left (hS.prod hT)]
    by_cases ha : a ∈ S
    · have he : Prod.mk a ⁻¹' (S ×ˢ T) = T := by ext b; simp [ha]
      simp [ha, he]
    · have he : Prod.mk a ⁻¹' (S ×ˢ T) = ∅ := by ext b; simp [ha]
      simp [ha, he]
  simp_rw [hmap]
  rw [PMF.toMeasure_apply p hS, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ S <;> simp [ha]

/-- The PMF construction of the marginal product gives the product of the actual
measure marginals on the prescribed measurable output space. -/
theorem originalPoolMarginalProduct_toMeasure_eq_prod {H X : Type*} [MeasurableSpace H]
    {n : ℕ} (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) :
    (originalPoolMarginalProduct A z).toMeasure =
      ((originalPoolJoint A z).toMeasure.map Prod.fst).prod ((originalPoolJoint A z).toMeasure.map Prod.snd) := by
  rw [PMF.toMeasure_map Prod.fst _ measurable_fst, PMF.toMeasure_map Prod.snd _ measurable_snd]
  exact pmf_bind_prod_toMeasure _ _

/-- For a finite-support joint law the discrete information formula agrees with Mathlib KL. -/
theorem originalPoolInformation_eq_klDiv_of_finite_support
    (A : (Fin n → X × Bool) → PMF H) (z : Pool n X)
    (hf : (originalPoolJoint A z).support.Finite) :
    let J := originalPoolJoint A z
    let Q := originalPoolMarginalProduct A z
    InformationTheory.klDiv J.toMeasure Q.toMeasure ≠ ⊤ ∧
      (InformationTheory.klDiv J.toMeasure Q.toMeasure).toReal = originalPoolInformation A z :=
  pmf_klDiv_of_finite_support _ _ hf (originalPoolJoint_support_subset A z)

/-- At a fixed pool the actual joint law has finite Mathlib KL divergence from the genuine
marginal product, and its real value is the finite channel information. -/
theorem poolInformation_eq_klDiv [Nonempty H] [TraceOrder H] (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (z : Pool n X) :
    let J := originalPoolJoint (properLearner hd hn predict) z
    let Q := originalPoolMarginalProduct (properLearner hd hn predict) z
    InformationTheory.klDiv J.toMeasure Q.toMeasure ≠ ⊤ ∧
      (InformationTheory.klDiv J.toMeasure Q.toMeasure).toReal = poolInformation hd hn predict z := by
  intro J Q
  let V := TraceSpace predict (fun i => (z i).1)
  let emb : Selector n × V → Selector n × H := fun x => (x.1, canonicalRep predict (fun i => (z i).1) x.2)
  have hf : J.support.Finite := (Set.finite_range emb).subset (by
    intro sh hsh
    obtain ⟨v, hv⟩ := originalPoolJoint_supported hd hn predict z hsh
    exact ⟨(sh.1,v), Prod.ext rfl hv⟩)
  have h := originalPoolInformation_eq_klDiv_of_finite_support (properLearner hd hn predict) z hf
  refine ⟨h.1, h.2.trans ?_⟩
  exact originalPoolInformation_eq_poolInformation hd hn predict z

end AgnosticVC
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/JointKL.lean =====
section
/-! The finite threshold likelihood formula is the KL divergence for the selector
and returned real parameter, with the product of their actual marginals. -/


namespace SteinkeZakynthinou.Learner

open MeasureTheory AgnosticVC
open scoped BigOperators ENNReal

variable {n : ℕ} (a : Learner n)

/-- At a given pool, draw the fair selector and run the learner on its chosen sample. -/
noncomputable def poolJoint (T : SteinkeZakynthinou.Pool n) : PMF (Selector n × ℝ) :=
  originalPoolJoint a.outputPMF (fun p => T p.1 p.2)

/-- KL conditional on this pool, measured against the product of the two actual marginals. -/
noncomputable def poolKL (T : SteinkeZakynthinou.Pool n) : ℝ≥0∞ :=
  let μ := (a.poolJoint T).toMeasure
  InformationTheory.klDiv μ ((μ.map Prod.fst).prod (μ.map Prod.snd))

/-- Reindexing by distinct real outputs combines probabilities of coincident outcomes. -/
private theorem sum_mass_mul (z : Sample n) (V : Finset ℝ)
    (hv : ∀ i, a.threshold z i ∈ V) (f : ℝ → ℝ) :
    ∑ t ∈ V, a.mass z t * f t = ∑ i, a.weight z i * f (a.threshold z i) := by
  classical
  unfold mass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_mul, zero_mul]
  exact Finset.sum_eq_single_of_mem (a.threshold z i) (hv i)
    (fun t _ h => by simp [Ne.symm h]) |>.trans (by simp)

theorem poolKL_eq_poolInformation (T : SteinkeZakynthinou.Pool n) :
    a.poolKL T ≠ ⊤ ∧ (a.poolKL T).toReal = a.poolInformation T := by
  classical
  let z : AgnosticVC.Pool n ℝ := fun p => T p.1 p.2
  let V : Finset ℝ := Finset.univ.image
    (fun si : Selector n × Fin a.outcomes => a.threshold (select T si.1) si.2)
  have hV (s : Selector n) (i : Fin a.outcomes) : a.threshold (select T s) i ∈ V :=
    Finset.mem_image.mpr ⟨(s,i), Finset.mem_univ _, rfl⟩
  let J := originalPoolJoint a.outputPMF z
  let Q := originalPoolMarginalProduct a.outputPMF z
  have hm (s : Selector n) (t : ℝ) :
      (a.outputPMF (select T s) t).toReal = a.mass (select T s) t := by
    rw [outputPMF_apply, ENNReal.toReal_ofReal (a.mass_nonneg _ _)]
  have h0 (sh : Selector n × ℝ) (ht : sh.2 ∉ V) : J sh = 0 := by
    rcases sh with ⟨s,t⟩
    have hz : a.mass (select T s) t = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hne : a.threshold (select T s) i ≠ t := fun he => ht (he ▸ hV s i)
      simp [hne]
    change originalPoolJoint a.outputPMF z (s,t) = 0
    rw [originalPoolJoint_apply]
    change _ * a.outputPMF (select T s) t = 0
    simp [a.outputPMF_apply, hz]
  have hs : J.support.Finite := (((Finset.univ : Finset (Selector n)) ×ˢ V)).finite_toSet.subset (by
    intro sh hsh
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and]
    by_contra h
    exact (PMF.mem_support_iff _ _).mp hsh (h0 sh h))
  have hkl := originalPoolInformation_eq_klDiv_of_finite_support a.outputPMF z hs
  have he : a.poolKL T = InformationTheory.klDiv J.toMeasure Q.toMeasure := by
    rw [originalPoolMarginalProduct_toMeasure_eq_prod]
    rfl
  rw [he]
  refine ⟨hkl.1, hkl.2.trans ?_⟩
  let w : ℝ := (Fintype.card (Selector n) : ℝ)⁻¹
  have hw : w ≠ 0 := by dsimp [w]; positivity
  have hJ (s : Selector n) (t : ℝ) : (J (s,t)).toReal = w * a.mass (select T s) t := by
    simp only [J, originalPoolJoint_apply, ENNReal.toReal_mul, fairSelectorLaw_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    exact congrArg (fun x => w*x) (hm s t)
  have hQ (s : Selector n) (t : ℝ) :
      (Q (s,t)).toReal = w * selectorMean (fun v => a.mass (select T v) t) := by
    simp only [Q, originalPoolMarginalProduct_apply, ENNReal.toReal_mul, fairSelectorLaw_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, originalPoolOutput_apply_real]
    congr 1
    exact congrArg selectorMean (funext fun v => hm v t)
  change (∑' sh : Selector n × ℝ, (J sh).toReal * Real.log ((J sh).toReal / (Q sh).toReal)) = _
  rw [tsum_eq_sum (s := ((Finset.univ : Finset (Selector n)) ×ˢ V)) (fun sh hs => by
    have ht : sh.2 ∉ V := by simpa using hs
    simp [h0 sh ht]), Finset.sum_product]
  simp_rw [hJ, hQ, mul_div_mul_left _ _ hw, mul_assoc, ← Finset.mul_sum]
  unfold poolInformation selectorMean
  rw [div_eq_inv_mul]
  apply congrArg (fun x => w*x)
  exact Finset.sum_congr rfl fun s _ => a.sum_mass_mul _ _ (hV s) _

/-- Integrating the true conditional KL over an iid pool gives exactly the learner's
finite information formula. Finiteness is proved before converting from extended reals. -/
theorem lintegral_poolKL_eq_cmi (D : Measure Observation) [IsProbabilityMeasure D] :
    (∫⁻ T, a.poolKL T ∂poolMeasure n D) = ENNReal.ofReal (a.cmi D) := by
  have he (T : SteinkeZakynthinou.Pool n) : ENNReal.ofReal (a.poolInformation T) = a.poolKL T := by
    rw [← (a.poolKL_eq_poolInformation T).2, ENNReal.ofReal_toReal (a.poolKL_eq_poolInformation T).1]
  change _ = ENNReal.ofReal (∫ T, a.poolInformation T ∂poolMeasure n D)
  rw [ofReal_integral_eq_lintegral_ofReal (a.integrable_poolInformation D) (ae_of_all _ fun T =>
    (a.poolKL_eq_poolInformation T).2 ▸ ENNReal.toReal_nonneg)]
  exact lintegral_congr fun T => (he T).symm

end SteinkeZakynthinou.Learner
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/ConditionalKernel.lean =====
section
/-! The actual fair selector and real output form a conditional Markov law given the pool. -/


namespace SteinkeZakynthinou.Learner

open MeasureTheory ProbabilityTheory AgnosticVC
open scoped ENNReal

variable {n : ℕ} (a : Learner n)

/-- Given the pool and selector, run the learner on the selected training sample. -/
noncomputable def selectedOutputKernel : Kernel (SteinkeZakynthinou.Pool n × Selector n) ℝ :=
  a.outputKernel.comap (fun p => select p.1 p.2)
    (measurable_from_prod_countable_left measurable_select)

instance : IsMarkovKernel a.selectedOutputKernel := by
  unfold selectedOutputKernel
  infer_instance

theorem selectedOutputKernel_apply (T : SteinkeZakynthinou.Pool n) (s : Selector n) :
    a.selectedOutputKernel (T, s) = a.outputKernel (select T s) := rfl

/-- Given the pool, first draw a fair selector and then draw the real learner output. -/
noncomputable def poolJointKernel : Kernel (SteinkeZakynthinou.Pool n) (Selector n × ℝ) :=
  Kernel.const _ (fairSelectorLaw n).toMeasure ⊗ₖ a.selectedOutputKernel

instance : IsMarkovKernel a.poolJointKernel := by
  unfold poolJointKernel
  infer_instance

/-- The conditional kernel agrees with the finite law used in the KL computation. -/
theorem poolJointKernel_apply (T : SteinkeZakynthinou.Pool n) :
    a.poolJointKernel T = (a.poolJoint T).toMeasure := by
  ext B hB
  rw [poolJointKernel, Kernel.compProd_apply hB, Kernel.const_apply, lintegral_fintype]
  simp_rw [selectedOutputKernel_apply, outputKernel_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [poolJoint, originalPoolJoint, PMF.toMeasure_bind_apply _ _ _ hB, tsum_fintype]
  simp_rw [PMF.toMeasure_map_apply _ _ _ measurable_prodMk_left hB]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem measurable_poolJoint_toMeasure :
    Measurable (fun T => (a.poolJoint T).toMeasure) := by
  simpa only [← a.poolJointKernel_apply] using a.poolJointKernel.measurable

/-- Each selector rectangle has probability `2⁻ⁿ` times the selected sample's output law. -/
theorem poolJointKernel_apply_selector_rectangle (T : SteinkeZakynthinou.Pool n)
    (s : Selector n) (B : Set ℝ) (hB : MeasurableSet B) :
    a.poolJointKernel T ({s} ×ˢ B) = ((2 : ℝ≥0∞) ^ n)⁻¹ * a.outputKernel (select T s) B := by
  rw [poolJointKernel, Kernel.compProd_apply_prod (measurableSet_singleton s) hB,
    Kernel.const_apply, lintegral_singleton, selectedOutputKernel_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), fairSelectorLaw_apply_pow,
    mul_comm]

/-- The complete experiment draws an iid pool and then the selector and threshold. -/
noncomputable def poolSelectorOutputLaw (D : Measure Observation) :
    Measure (SteinkeZakynthinou.Pool n × (Selector n × ℝ)) :=
  poolMeasure n D ⊗ₘ a.poolJointKernel

instance (D : Measure Observation) [IsProbabilityMeasure D] :
    IsProbabilityMeasure (a.poolSelectorOutputLaw D) := by
  unfold poolSelectorOutputLaw
  infer_instance

theorem poolSelectorOutputLaw_fst (D : Measure Observation) [IsProbabilityMeasure D] :
    (a.poolSelectorOutputLaw D).fst = poolMeasure n D :=
  Measure.fst_compProd _ _

/-- Drawing the selector independently of the pool and then drawing the output
gives the same joint law after reassociating the paired coordinates. -/
theorem poolSelectorOutputLaw_assoc (D : Measure Observation) [IsProbabilityMeasure D] :
    (a.poolSelectorOutputLaw D).map MeasurableEquiv.prodAssoc.symm =
      ((poolMeasure n D).prod (fairSelectorLaw n).toMeasure) ⊗ₘ a.selectedOutputKernel := by
  rw [poolSelectorOutputLaw, poolJointKernel, Measure.compProd_assoc, Measure.compProd_const]

/-- The selector and pool marginal is the product of the two independent draws. -/
theorem poolSelectorOutputLaw_map_pool_selector (D : Measure Observation) [IsProbabilityMeasure D] :
    (a.poolSelectorOutputLaw D).map (fun p => (p.1, p.2.1)) =
      (poolMeasure n D).prod (fairSelectorLaw n).toMeasure := by
  have hmap : Measurable (MeasurableEquiv.prodAssoc.symm :
      SteinkeZakynthinou.Pool n × (Selector n × ℝ) → (SteinkeZakynthinou.Pool n × Selector n) × ℝ) :=
    MeasurableEquiv.measurable _
  calc
    _ = ((a.poolSelectorOutputLaw D).map MeasurableEquiv.prodAssoc.symm).fst := by
      rw [Measure.fst, Measure.map_map measurable_fst hmap]
      rfl
    _ = _ := by rw [poolSelectorOutputLaw_assoc, Measure.fst_compProd]

end SteinkeZakynthinou.Learner
end

-- ===== from lean/Conjectures/SteinkeZakynthinou/SourceClass.lean =====
section
/-! The threshold class of Steinke and Zakynthinou's framework paper, §4.4.
The extra always-zero classifier is a comparator. Finite real outputs already recover
all finite-sample losses of this class. -/


open MeasureTheory
open scoped BigOperators

namespace SteinkeZakynthinou

/-- The finite cutoff `t` predicts `true` at and above `t`. -/
noncomputable def realThresholdPrediction (t x : ℝ) : Bool := decide (t ≤ x)

/-- The literal source class `ℝ ∪ {∞}`. The value `none` represents `∞`. -/
noncomputable def sourceThresholdPrediction (t : Option ℝ) (x : ℝ) : Bool :=
  t.elim false (fun a => realThresholdPrediction a x)

@[simp] theorem sourceThresholdPrediction_none (x : ℝ) :
    sourceThresholdPrediction none x = false := rfl

@[simp] theorem sourceThresholdPrediction_some (t x : ℝ) :
    sourceThresholdPrediction (some t) x = realThresholdPrediction t x := rfl

/-- Empirical loss against any comparator in the source class. -/
noncomputable def sourceEmpiricalLoss {n : ℕ} (z : Sample n) (t : Option ℝ) : ℝ :=
  (∑ i, if sourceThresholdPrediction t (z i).1 = (z i).2 then (0 : ℝ) else 1) / n

@[simp] theorem sourceEmpiricalLoss_some {n : ℕ} (z : Sample n) (t : ℝ) :
    sourceEmpiricalLoss z (some t) = empiricalLoss z t := rfl

/-- A finite cutoff strictly above all observed features behaves like `∞` on the sample. -/
theorem exists_finite_threshold_same_sample_predictions {n : ℕ} (z : Sample n) (t : Option ℝ) :
    ∃ u : ℝ, ∀ i, sourceThresholdPrediction t (z i).1 = realThresholdPrediction u (z i).1 := by
  cases t with
  | some t => exact ⟨t, fun _ => rfl⟩
  | none =>
    obtain ⟨M, hM⟩ := (Set.finite_range (fun i => (z i).1)).bddAbove
    refine ⟨M + 1, fun i => ?_⟩
    have hle : (z i).1 ≤ M := hM ⟨i, rfl⟩
    have hlt : (z i).1 < M + 1 := hle.trans_lt (lt_add_of_pos_right M zero_lt_one)
    simp [realThresholdPrediction, hlt.not_ge]

/-- Every source comparator has exactly the loss of some finite real cutoff on the sample. -/
theorem exists_finite_threshold_same_source_loss {n : ℕ} (z : Sample n) (t : Option ℝ) :
    ∃ u : ℝ, sourceEmpiricalLoss z t = empiricalLoss z u := by
  obtain ⟨u, hu⟩ := exists_finite_threshold_same_sample_predictions z t
  refine ⟨u, ?_⟩
  rw [← sourceEmpiricalLoss_some]
  unfold sourceEmpiricalLoss
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [hu i, sourceThresholdPrediction_some]

theorem sourceEmpiricalLoss_range_eq {n : ℕ} (z : Sample n) :
    Set.range (sourceEmpiricalLoss z) = Set.range (empiricalLoss z) := by
  ext a
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := exists_finite_threshold_same_source_loss z t
    exact ⟨u, hu.symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨some u, sourceEmpiricalLoss_some z u⟩

/-- Including the always-zero function does not change the empirical infimum. -/
theorem sourceEmpiricalLoss_iInf_eq {n : ℕ} (z : Sample n) :
    (⨅ t : Option ℝ, sourceEmpiricalLoss z t) = ⨅ u : ℝ, empiricalLoss z u :=
  congrArg sInf (sourceEmpiricalLoss_range_eq z)

/-- Finite-threshold comparisons imply the exact bound against the source-class infimum. -/
theorem Learner.expectedLoss_le_sourceInfimum {n : ℕ} (a : Learner n) (z : Sample n) (δ : ℝ)
    (h : ∀ u : ℝ, a.expectedLoss z ≤ empiricalLoss z u + δ) :
    a.expectedLoss z ≤ (⨅ t : Option ℝ, sourceEmpiricalLoss z t) + δ := by
  rw [sourceEmpiricalLoss_iInf_eq]
  apply sub_le_iff_le_add.mp
  apply le_ciInf
  exact fun u => sub_le_iff_le_add.mpr (h u)

/-- Finite-threshold predictions restricted to the rational inputs. -/
noncomputable def thresholdRationalEvaluations (t : ℝ) (r : ℚ) : Bool :=
  realThresholdPrediction t r

/-- Rational density makes the real cutoff identifiable from its rational predictions. -/
theorem thresholdRationalEvaluations_injective : Function.Injective thresholdRationalEvaluations := by
  have hne {a b : ℝ} (hab : a < b) : thresholdRationalEvaluations a ≠ thresholdRationalEvaluations b := by
    obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
    intro h
    have hr := congrFun h r
    simp [thresholdRationalEvaluations, realThresholdPrediction, har.le, hrb.not_ge] at hr
  intro a b h
  exact le_antisymm (le_of_not_gt fun hba => hne hba h.symm) (le_of_not_gt fun hab => hne hab h)

/-- Two finite real parameters represent the same function only when they are equal. -/
theorem realThresholdPrediction_injective : Function.Injective realThresholdPrediction := by
  intro a b h
  exact thresholdRationalEvaluations_injective (funext fun r => congrFun h (r : ℝ))

/-- The finite cutoffs and the always-zero classifier are all distinct as functions. -/
theorem sourceThresholdPrediction_injective : Function.Injective sourceThresholdPrediction := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => simpa [realThresholdPrediction] using congrFun h b
  | some a =>
    cases b with
    | none => simpa [realThresholdPrediction] using congrFun h a
    | some b => exact congrArg some (realThresholdPrediction_injective h)

/-- Each rational evaluation is Borel in the cutoff, so their countable tuple is Borel. -/
theorem measurable_thresholdRationalEvaluations : Measurable thresholdRationalEvaluations := by
  apply Measurable.of_eval
  intro r
  apply measurable_to_bool
  change MeasurableSet {t : ℝ | decide (t ≤ (r : ℝ)) = true}
  simp only [decide_eq_true_eq]
  change MeasurableSet (Set.Iic (r : ℝ))
  exact measurableSet_Iic

/-- On the finite real parameters used by the learner, rational predictions give a Borel
embedding and admit a measurable inverse on the realized code space. -/
theorem thresholdRationalEvaluations_measurableEmbedding :
    MeasurableEmbedding thresholdRationalEvaluations :=
  measurable_thresholdRationalEvaluations.measurableEmbedding thresholdRationalEvaluations_injective

theorem measurable_thresholdRationalRecovery :
    Measurable (Set.rangeSplitting thresholdRationalEvaluations) :=
  thresholdRationalEvaluations_measurableEmbedding.measurable_rangeSplitting

@[simp] theorem thresholdRationalRecovery_apply (t : ℝ) :
    Set.rangeSplitting thresholdRationalEvaluations (Set.rangeFactorization thresholdRationalEvaluations t) = t :=
  thresholdRationalEvaluations_injective (Set.apply_rangeSplitting _ _)

end SteinkeZakynthinou
end

-- ===== from lean/Conjectures/SteinkeZakynthinou.lean =====
section
/-!
The proper agnostic real-threshold case of Steinke and Zakynthinou,
COLT 2020, Conjecture 6 and §3.
-/


open MeasureTheory SteinkeZakynthinou.Learner
open scoped BigOperators

namespace SteinkeZakynthinou

private theorem integrable_selectorMean {n : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : Selector n → X → ℝ) (hf : ∀ s, Integrable (f s) μ) :
    Integrable (fun x => selectorMean (fun s => f s x)) μ := by
  unfold selectorMean
  exact (integrable_finsetSum _ (fun s _ => hf s)).div_const _

private theorem integral_selectorMean {n : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : Selector n → X → ℝ) (hf : ∀ s, Integrable (f s) μ) :
    (∫ x, selectorMean (fun s => f s x) ∂μ) = selectorMean (fun s => ∫ x, f s x ∂μ) := by
  unfold selectorMean
  rw [integral_div, integral_finsetSum _ (fun s _ => hf s)]

private theorem integrable_chargeAfterSelect {n : ℕ} (hn : 0 < n) (D : Measure Observation)
    [IsProbabilityMeasure D] (i : Fin n) (s : Selector n) :
    Integrable (fun T => ownCharge (select T s) i) (poolMeasure n D) :=
  (measurePreserving_select D s).integrable_comp_of_integrable (integrable_ownCharge hn D i)

theorem integrable_poolCharge {n : ℕ} (hn : 0 < n) (D : Measure Observation)
    [IsProbabilityMeasure D] : Integrable poolCharge (poolMeasure n D) := by
  unfold poolCharge
  apply integrable_finsetSum
  intro i _
  exact integrable_selectorMean _ (fun s =>
    (integrable_chargeAfterSelect hn D i (Function.update s i false)).add
      (integrable_chargeAfterSelect hn D i (Function.update s i true)))

theorem integral_poolCharge_le {n : ℕ} (hn : 0 < n) (D : Measure Observation)
    [IsProbabilityMeasure D] :
    (∫ T, poolCharge T ∂poolMeasure n D) ≤ 146 := by
  let Q := fun (i : Fin n) (b : Bool) (s : Selector n) (T : Pool n) =>
    ownCharge (select T (Function.update s i b)) i
  have hQ (i : Fin n) (b : Bool) (s : Selector n) :
      Integrable (Q i b s) (poolMeasure n D) :=
    integrable_chargeAfterSelect hn D i (Function.update s i b)
  have hi (i : Fin n) :
      (∫ T, selectorMean (fun s => Q i false s T + Q i true s T) ∂poolMeasure n D) =
      2 * ∫ z, ownCharge z i ∂sampleMeasure n D := by
    rw [integral_selectorMean (fun s T => Q i false s T + Q i true s T)
      (fun s => (hQ i false s).add (hQ i true s))]
    have he (s : Selector n) : (∫ T, Q i false s T + Q i true s T ∂poolMeasure n D) =
        2 * ∫ z, ownCharge z i ∂sampleMeasure n D := by
      rw [integral_add (f := fun T => Q i false s T) (g := fun T => Q i true s T)
        (hQ i false s) (hQ i true s)]
      dsimp [Q]
      rw [integral_select D _ (measurable_ownCharge i), integral_select D _ (measurable_ownCharge i), two_mul]
    simp only [he, selectorMean_const]
  change (∫ T, ∑ i, selectorMean (fun s => Q i false s T + Q i true s T) ∂poolMeasure n D) ≤ _
  rw [integral_finsetSum (f := fun i T => selectorMean (fun s => Q i false s T + Q i true s T))
    Finset.univ (fun i _ => integrable_selectorMean (fun s T => Q i false s T + Q i true s T)
      (fun s => (hQ i false s).add (hQ i true s)))]
  change (∑ i, ∫ T, selectorMean (fun s => Q i false s T + Q i true s T) ∂poolMeasure n D) ≤ _
  rw [Finset.sum_congr rfl (fun i _ => hi i), ← Finset.mul_sum,
    ← integral_finsetSum _ (fun i _ => integrable_ownCharge hn D i)]
  have hh := integral_mono
    (integrable_finsetSum Finset.univ (fun i _ => integrable_ownCharge hn D i))
    (integrable_const (73 : ℝ)) (sum_ownCharge_le hn)
  rw [integral_const] at hh
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hh
  linarith

theorem shiftedTreeLearner_cmi_le {n : ℕ} (hn : 0 < n) (D : Measure Observation)
    [IsProbabilityMeasure D] : (shiftedTreeLearner hn).cmi D ≤ 300 := by
  let a := shiftedTreeLearner hn
  have h (T : Pool n) : a.poolInformation T ≤ 2 * poolCharge T + (Real.log 4 + Real.log 3) := by
    have h₀ := learner_poolInformation_le_aux hn T
    have h₁ := auxInfo_le_poolCharge hn T
    change a.poolInformation T ≤ _ at h₀
    linarith
  have hh := integral_mono (a.integrable_poolInformation D)
    (((integrable_poolCharge hn D).const_mul 2).add (integrable_const (Real.log 4 + Real.log 3))) h
  change a.cmi D ≤ _
  apply hh.trans
  change (∫ T, 2 * poolCharge T + (Real.log 4 + Real.log 3) ∂poolMeasure n D) ≤ _
  rw [integral_add (f := fun T => 2 * poolCharge T) (g := fun _ => Real.log 4 + Real.log 3)
    ((integrable_poolCharge hn D).const_mul 2) (integrable_const _), integral_const_mul, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  linarith [integral_poolCharge_le hn D, Real.log_le_self (by norm_num : (0 : ℝ) ≤ 4),
    Real.log_le_self (by norm_num : (0 : ℝ) ≤ 3)]

theorem shiftedTreeLearner_cmi_bits_le {n : ℕ} (hn : 0 < n) (D : Measure Observation)
    [IsProbabilityMeasure D] : (shiftedTreeLearner hn).cmi D / Real.log 2 ≤ 600 := by
  have h : 0 < Real.log 2 := by linarith [log_two_ge_half]
  apply (div_le_iff₀ h).mpr
  linarith [shiftedTreeLearner_cmi_le hn D, log_two_ge_half]

theorem shiftedTreeLearner_expectedLoss_le_inf {n : ℕ} (hn : 0 < n) (z : Sample n) :
    (shiftedTreeLearner hn).expectedLoss z ≤
      sInf (Set.range (empiricalLoss z)) + 512 / Real.sqrt n := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨t, rfl⟩
  linarith [shiftedTreeLearner_expectedLoss_le hn z t]

/-- A measurable proper learner satisfies the source samplewise accuracy
and original iid-pool CMI bounds with one universal constant. -/
theorem properThresholdTheorem : ProperThresholdProblem := by
  refine ⟨1024, by norm_num, fun n hn => ⟨shiftedTreeLearner hn, ?_, ?_⟩⟩
  · intro D hD
    let _ : IsProbabilityMeasure D := hD
    exact ⟨(shiftedTreeLearner hn).integrable_poolInformation D,
      (shiftedTreeLearner_cmi_le hn D).trans (by norm_num)⟩
  · intro z t
    apply (shiftedTreeLearner_expectedLoss_le hn z t).trans
    exact add_le_add_right (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) _

/-- The source bounds with the infimum over finite real thresholds and
information measured in bits. -/
theorem properThresholdTheorem_bits :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∃ a : Learner n,
      (∀ D : Measure Observation, IsProbabilityMeasure D →
        Integrable a.poolInformation (poolMeasure n D) ∧ a.cmi D / Real.log 2 ≤ C) ∧
      ∀ z : Sample n, a.expectedLoss z ≤ sInf (Set.range (empiricalLoss z)) + C / Real.sqrt n := by
  refine ⟨1024, by norm_num, fun n hn => ⟨shiftedTreeLearner hn, ?_, ?_⟩⟩
  · intro D hD
    let _ : IsProbabilityMeasure D := hD
    exact ⟨(shiftedTreeLearner hn).integrable_poolInformation D,
      (shiftedTreeLearner_cmi_bits_le hn D).trans (by norm_num)⟩
  · intro z
    apply (shiftedTreeLearner_expectedLoss_le_inf hn z).trans
    exact add_le_add_right (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) _

/-- The original agnostic threshold bounds, with Mathlib KL of the selector and the
returned real cutoff, and with the constant-zero threshold in the comparator class. -/
theorem properThresholdTheorem_source {n : ℕ} (hn : 0 < n) :
    let a := shiftedTreeLearner hn
    (∀ (D : Measure Observation) [IsProbabilityMeasure D],
      (∫⁻ T, a.poolKL T ∂poolMeasure n D) ≤ 300) ∧
    ∀ z : Sample n, (∫ t, empiricalLoss z t ∂a.outputKernel z) ≤
      (⨅ t : Option ℝ, sourceEmpiricalLoss z t) + 512 / Real.sqrt n := by
  intro a
  constructor
  · intro D _
    rw [a.lintegral_poolKL_eq_cmi]
    exact (ENNReal.ofReal_le_ofReal (shiftedTreeLearner_cmi_le hn D)).trans_eq (by norm_num)
  · intro z
    rw [a.integral_empiricalLoss_outputKernel]
    exact a.expectedLoss_le_sourceInfimum z _ (shiftedTreeLearner_expectedLoss_le hn z)

end SteinkeZakynthinou
end

open Prove2MeAgnosticThresholdLearning

open scoped BigOperators

/-! Bridge (new for this port): with `A` the repository learner's output kernel, the platform's
`jointLaw`, `selectorLaw`, `poolLaw`, `conditionalInformation`, `expectedLoss` and `empiricalLoss`
are the repository's `poolJoint`, fair selector law, `poolMeasure`, integrated `poolKL`,
output-kernel loss and `sourceEmpiricalLoss`. -/
namespace AgBridge

open MeasureTheory ProbabilityTheory

theorem selectorLaw_singleton {n : ℕ} (s : Prove2MeAgnosticThresholdLearning.Selector n) :
    Prove2MeAgnosticThresholdLearning.selectorLaw n {s} =
      AgnosticVC.fairSelectorLaw n s := by
  unfold Prove2MeAgnosticThresholdLearning.selectorLaw
  rw [Measure.smul_apply, Measure.count_singleton, AgnosticVC.fairSelectorLaw_apply, smul_eq_mul,
    mul_one]

theorem jointLaw_eq {n : ℕ} (a : SteinkeZakynthinou.Learner n)
    (T : Prove2MeAgnosticThresholdLearning.Pool n) :
    Prove2MeAgnosticThresholdLearning.jointLaw a.outputKernel T = (a.poolJoint T).toMeasure := by
  ext B hB
  unfold Prove2MeAgnosticThresholdLearning.jointLaw SteinkeZakynthinou.Learner.poolJoint
    AgnosticVC.originalPoolJoint
  rw [Measure.finsetSum_apply, PMF.toMeasure_bind_apply _ _ _ hB, tsum_fintype]
  apply Finset.sum_congr rfl
  intro s _
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_prodMk_left hB,
    PMF.toMeasure_map_apply (hf := measurable_prodMk_left) (hs := hB), selectorLaw_singleton]
  rfl

theorem fst_eq {n : ℕ} (a : SteinkeZakynthinou.Learner n)
    (T : Prove2MeAgnosticThresholdLearning.Pool n) :
    (Prove2MeAgnosticThresholdLearning.jointLaw a.outputKernel T).map Prod.fst =
      Prove2MeAgnosticThresholdLearning.selectorLaw n := by
  rw [jointLaw_eq, PMF.toMeasure_map (hf := measurable_fst)]
  have hp : (a.poolJoint T).map Prod.fst = AgnosticVC.fairSelectorLaw n := by
    unfold SteinkeZakynthinou.Learner.poolJoint AgnosticVC.originalPoolJoint
    rw [PMF.map_bind]
    have : (fun s : Prove2MeAgnosticThresholdLearning.Selector n =>
        PMF.map Prod.fst (PMF.map (Prod.mk s)
          (a.outputPMF (fun i => (fun p => T p.1 p.2) (i, s i))))) = fun s => PMF.pure s := by
      funext s
      rw [PMF.map_comp]
      exact PMF.map_const _ s
    rw [this, PMF.bind_pure]
  rw [hp]
  apply Measure.ext_of_singleton
  intro s
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s), selectorLaw_singleton]

theorem empiricalLoss_eq {n : ℕ} (z : Prove2MeAgnosticThresholdLearning.Sample n) :
    Prove2MeAgnosticThresholdLearning.empiricalLoss z =
      SteinkeZakynthinou.sourceEmpiricalLoss z := by
  funext t
  unfold Prove2MeAgnosticThresholdLearning.empiricalLoss SteinkeZakynthinou.sourceEmpiricalLoss
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases t <;> rfl

end AgBridge

open Prove2MeAgnosticThresholdLearning

theorem solution (n : ℕ) (hn : 0 < n) :
    ∃ A : ProbabilityTheory.Kernel (Sample n) ℝ,
      ProbabilityTheory.IsMarkovKernel A ∧
      (∀ D : MeasureTheory.Measure Observation, MeasureTheory.IsProbabilityMeasure D →
        conditionalInformation A D ≤ 300) ∧
      ∀ z : Sample n, expectedLoss A z ≤
        sInf (Set.range (empiricalLoss z)) + 512 / Real.sqrt n := by
  obtain ⟨h1, h2⟩ := SteinkeZakynthinou.properThresholdTheorem_source hn
  refine ⟨(SteinkeZakynthinou.shiftedTreeLearner hn).outputKernel, inferInstance, ?_, ?_⟩
  · intro D hD
    have h := @h1 D hD
    have hfun : (fun T => InformationTheory.klDiv
        (jointLaw (SteinkeZakynthinou.shiftedTreeLearner hn).outputKernel T)
        ((selectorLaw n).prod
          ((jointLaw (SteinkeZakynthinou.shiftedTreeLearner hn).outputKernel T).map Prod.snd))) =
        fun T => (SteinkeZakynthinou.shiftedTreeLearner hn).poolKL T := by
      funext T
      simp only [SteinkeZakynthinou.Learner.poolKL]
      rw [← AgBridge.fst_eq _ T, AgBridge.jointLaw_eq]
    unfold conditionalInformation
    rw [hfun]
    exact h
  · intro z
    have h := h2 z
    unfold expectedLoss
    rw [AgBridge.empiricalLoss_eq]
    exact h
