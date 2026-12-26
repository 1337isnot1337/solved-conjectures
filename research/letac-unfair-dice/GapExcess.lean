import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Steps in the gap excess argument for a die with one lighter label

We check the integer obstruction after subtracting two totals, the triangular
matrix argument after deleting its first row and last column, and the induction
on sums of gap excesses. GapSetup, GapMatrix and GapAdvance derive these
hypotheses from normalized convolution. GapConclusion combines them.
-/

namespace LetacGapExcess

open Finset

private lemma small_integer {x : ℝ} (hl : -1 < x) (hu : x < 1)
    (hint : ∃ z : ℤ, x = z) : x = 0 := by
  obtain ⟨z, rfl⟩ := hint
  have h₁ : (-1 : ℤ) < z := by exact_mod_cast hl
  have h₂ : z < 1 := by exact_mod_cast hu
  rw [show z = 0 by omega, Int.cast_zero]

/-- The telescoped difference is integral. If the boundary term is fractional,
the translated input is zero and the lighter weight would have to be one half. -/
theorem integer_step {a x b : ℝ} (ha : 0 < a) (ha' : a < 1) (hh : 2 * a ≠ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hb : b = 0 ∨ b = 1 ∨ (b = 1 - a ∧ x = 0))
    (h : ∃ z : ℤ, a * (1 - x) - b = z) : x = 1 := by
  obtain ⟨z, hz⟩ := h
  have h₀ : 0 ≤ a * (1 - x) := mul_nonneg ha.le (sub_nonneg.mpr hx')
  have h₁ : a * (1 - x) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right ha.le (by linarith)) ha'
  have h₂ : a * (1 - x) = 0 := by
    apply small_integer (by linarith) h₁
    rcases hb with rfl | rfl | ⟨rfl, rfl⟩
    · exact ⟨z, by simpa using hz⟩
    · exact ⟨z + 1, by rw [Int.cast_add, Int.cast_one]; linarith⟩
    · have hh' := small_integer (x := 2 * a - 1) (by linarith) (by linarith)
        ⟨z, by linarith⟩
      exact (hh (by linarith)).elim
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left ha.ne')).symm

/-- Subtracting the equations one gap apart cancels the entire initial run
except at its two boundaries. The weights outside the support can be zero. -/
theorem telescope (b : ℤ → ℝ) (t j r : ℤ) (p : ℕ) :
    (∑ k ∈ range (p + 1), b (t + (j + r) - k * r)) -
    (∑ k ∈ range (p + 1), b (t + j - k * r)) =
    b (t + (j + r)) - b (t + (j + r) - ((p : ℤ) + 1) * r) := by
  rw [← sum_sub_distrib]
  let f (k : ℕ) := b (t + (j + r) - k * r)
  calc
    _ = ∑ k ∈ range (p + 1), (f k - f (k + 1)) := by
      apply sum_congr rfl
      intro k _
      dsimp only [f]
      rw [Nat.cast_add, Nat.cast_one, show t + (j + r) - ((k : ℤ) + 1) * r =
        t + j - k * r by ring]
    _ = _ := by rw [sum_range_sub']; simp [f]

/-- Reindex the matrix after removing its diagonal, empty first row and empty
last column. Equal margins and triangularity force a diagonal matrix. -/
theorem triangular {m : ℕ} {a : ℝ} {M : ℕ → ℕ → ℝ}
    (hn : ∀ i j, 0 ≤ M i j)
    (htri : ∀ i j, i < j → M i j = 0)
    (hrow : ∀ i < m, ∑ j ∈ range m, M i j = a)
    (hcol : ∀ j < m, ∑ i ∈ range m, M i j = a) :
    ∀ j < m, ∀ i < m, M i j = if i = j then a else 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj i hi
    have hj' : j ∈ range m := mem_range.mpr hj
    have hd : M j j = a := by
      have eq : ∑ k ∈ range m, M j k = M j j := by
        apply sum_eq_single_of_mem j hj'
        intro k _ hne
        rcases lt_or_gt_of_ne hne with hk | hk
        · simpa [Ne.symm hne] using ih k hk (hk.trans hj) j hj
        · exact htri j k hk
      exact eq.symm.trans (hrow j hj)
    split
    · subst i
      exact hd
    · rename_i hij
      have hzero : ∑ k ∈ (range m).erase j, M k j = 0 := by
        have heq := add_sum_erase (range m) (fun k => M k j) hj'
        rw [hcol j hj, hd] at heq
        exact add_left_cancel (heq.trans (add_zero a).symm)
      exact (sum_eq_zero_iff_of_nonneg (fun k _ => hn k j)).mp hzero i
        (mem_erase.mpr ⟨hij, mem_range.mpr hi⟩)

/-- Nonnegative sums of elements of the excess set, including the empty sum. -/
def Generated (D : Set ℕ) (n : ℕ) : Prop :=
  ∃ l : List ℕ, (∀ e ∈ l, e ∈ D) ∧ l.sum = n

/-- The induction step for passing to units by adding one positive excess. -/
def Step (D : Set ℕ) (B : ℕ → Prop) (j : ℕ) : Prop :=
  ∀ w e : ℕ, e ∈ D → 0 < e → w + e = j → B w → B j

variable {D : Set ℕ} {B : ℕ → Prop} {L p r : ℕ}

/-- Add a sum of excesses to any unit, keeping the final index below the cutoff. -/
theorem propagate (hs : ∀ j < L, Step D B j) {w n : ℕ} (hw : B w)
    (hg : Generated D n) (h : w + n < L) : B (w + n) := by
  obtain ⟨l, hl, rfl⟩ := hg
  induction l with
  | nil => simpa using hw
  | cons e l ih =>
    rw [List.sum_cons, add_comm e, ← add_assoc] at h ⊢
    have hb := ih (fun x hx => hl x (List.mem_cons_of_mem e hx)) (by omega)
    by_cases he : e = 0
    · simpa [he] using hb
    exact hs _ h _ e (hl e (List.mem_cons_self ..)) (by omega) rfl hb

/-- A positive sum of k gaps is k times the least gap plus a sum of
excesses. The steps strictly below j already exclude a unit there. -/
theorem no_predecessor {j : ℕ} (hj : j < (p + 1) * r)
    (hs : ∀ i < j, Step D B i)
    (hsep : ∀ i k : ℕ, 0 < k → k ≤ p → i + k * r = j → ¬ B i)
    {i k z : ℕ} (hk : 0 < k) (hz : Generated D z)
    (heq : i + z + k * r = j) : ¬ B i := by
  have hr : 0 < r := Nat.pos_of_ne_zero (by intro h; simp [h] at hj)
  have hk' : k ≤ p := by
    by_contra! h
    have := Nat.mul_le_mul_right r (show p + 1 ≤ k from h)
    omega
  have hkr := Nat.mul_pos hk hr
  exact fun hi => hsep (i + z) k hk hk' heq (propagate hs hi hz (by omega))

/-- A strong induction principle for the two assertions in the proof.
At a unit, the matrix argument requires exclusions below it. A new step only
needs the matrix conclusions at earlier units. -/
theorem induction_steps {A : ℕ → Prop}
    (hstep : ∀ j < (p + 1) * r, (∀ w < j, B w → A w) → Step D B j)
    (hsep : ∀ j < (p + 1) * r, B j →
      ∀ i k : ℕ, 0 < k → k ≤ p → i + k * r = j → ¬ B i)
    (hmatrix : ∀ j < (p + 1) * r, B j →
      (∀ i k z : ℕ, 0 < k → Generated D z → i + z + k * r = j → ¬ B i) → A j) :
    ∀ j < (p + 1) * r, Step D B j ∧ (B j → A j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hprev : ∀ w < j, Step D B w ∧ (B w → A w) :=
      fun w hw => ih w hw (hw.trans hj)
    refine ⟨hstep j hj (fun w hw => (hprev w hw).2), fun hb => hmatrix j hj hb ?_⟩
    intro i k z hk hz heq
    exact no_predecessor hj (fun w hw => (hprev w hw).1) (hsep j hj hb) hk hz heq

/-- Two first-die labels in a short interval cannot be congruent modulo
an excess, as their difference would be a unit position on the partner. -/
theorem short_interval (hb : B 0) (hs : ∀ j < L, Step D B j)
    {x y e : ℕ} (he : e ∈ D) (hxy : x < y) (hspan : y - x < L)
    (hfull : ¬ B (y - x)) : x % e ≠ y % e := by
  intro hmod
  have hsum : (y / e - x / e) * e = y - x := by
    rw [Nat.sub_mul, Nat.mul_comm (y / e) e, Nat.mul_comm (x / e) e]
    have := Nat.mod_add_div x e
    have := Nat.mod_add_div y e
    omega
  have hg : Generated D (y - x) := by
    refine ⟨List.replicate (y / e - x / e) e, ?_, List.sum_replicate_nat.trans hsum⟩
    intro z hz
    rw [(List.mem_replicate.mp hz).2]
    exact he
  exact hfull (by simpa using propagate hs hb hg (by simpa using hspan))

/-- Two forced units cannot be separated by a positive multiple of r up
to p r. Apply this to a common multiple of r and a positive gap excess. -/
theorem gap_bound (hr : 0 < r) (hb : B 0)
    (hs : ∀ j < (p + 1) * r, Step D B j)
    (hsep : ∀ k : ℕ, 0 < k → k ≤ p → ¬ B (k * r))
    {e : ℕ} (he : e ∈ D) (he' : 0 < e) : p < e / Nat.gcd e r := by
  let c := Nat.gcd e r
  have hc : 0 < c := Nat.gcd_pos_of_pos_left r he'
  have hce : e / c * c = e := Nat.div_mul_cancel (Nat.gcd_dvd_left e r)
  have hcr : r / c * c = r := Nat.div_mul_cancel (Nat.gcd_dvd_right e r)
  have hprod : r / c * e = e / c * r := by
    calc
      _ = r / c * (e / c * c) := by rw [hce]
      _ = e / c * (r / c * c) := by ring
      _ = _ := by rw [hcr]
  by_contra! h
  change e / c ≤ p at h
  have hk := Nat.div_pos (Nat.le_of_dvd he' (Nat.gcd_dvd_left e r)) hc
  apply hsep (e / c) hk h
  have gen : Generated D (e / c * r) := by
    refine ⟨List.replicate (r / c) e, ?_, List.sum_replicate_nat.trans hprod⟩
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact he
  have hlt := Nat.mul_lt_mul_of_pos_right (show e / c < p + 1 by omega) hr
  simpa using propagate hs hb gen (by simpa using hlt)

end LetacGapExcess
