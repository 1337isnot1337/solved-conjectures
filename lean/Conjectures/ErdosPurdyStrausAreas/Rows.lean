import Conjectures.ErdosPurdyStrausAreas.Affine
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Int.Cast.Lemmas

/-!
# The sets attaining the ratio

`rows k X` is the set of the points `(i, 0)`, `i = 0, ..., k`, together with the points
`(x, 1)`, `x ∈ X`. If any two elements of `X` differ by at least `1` and at most `k`, the
area ratio is exactly `k` (for `k ≥ 1` and `X` nonempty).
-/

namespace ErdosPurdyStrausAreas

/-- Two parallel rows: `(0,0), ..., (k,0)` and the points `(x,1)` with `x ∈ X`. -/
noncomputable def rows (k : ℕ) (X : Finset ℝ) : Finset Pt :=
  (Finset.range (k + 1)).image (fun i : ℕ => ((i : ℝ), (0 : ℝ))) ∪
    X.image (fun x => (x, (1 : ℝ)))

/-- Distinct elements of `X` differ by at least `1` and at most `k`. -/
def RowGaps (k : ℕ) (X : Finset ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x < y → 1 ≤ y - x ∧ y - x ≤ k

lemma mem_rows {k : ℕ} {X : Finset ℝ} {p : Pt} :
    p ∈ rows k X ↔ (∃ i : ℕ, i ≤ k ∧ p = ((i : ℝ), 0)) ∨ ∃ x ∈ X, p = (x, 1) := by
  simp only [rows, Finset.mem_union, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩

lemma card_rows (k : ℕ) (X : Finset ℝ) : (rows k X).card = k + 1 + X.card := by
  unfold rows
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective, Finset.card_range]
  · intro a b h; exact (Prod.ext_iff.1 h).1
  · intro a b h; exact Nat.cast_injective (R := ℝ) (Prod.ext_iff.1 h).1
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image]
    rintro p ⟨i, _, rfl⟩ ⟨x, _, h⟩
    exact one_ne_zero (Prod.ext_iff.1 h).2

/-- The absolute difference of two indices `≤ k` is `0` or between `1` and `k`. -/
lemma index_gap {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    |(j : ℝ) - i| ≤ k ∧ ((j : ℝ) - i ≠ 0 → 1 ≤ |(j : ℝ) - i|) := by
  have hi' : (i : ℝ) ≤ k := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h1 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun h => ?_⟩
  have h2 : ((j : ℤ) - i) ≠ 0 := fun hz => h (by exact_mod_cast hz)
  exact_mod_cast Int.one_le_abs h2

lemma row_gap {k : ℕ} {X : Finset ℝ} (hX : RowGaps k X) {x y : ℝ} (hx : x ∈ X) (hy : y ∈ X) :
    |y - x| ≤ k ∧ (y - x ≠ 0 → 1 ≤ |y - x|) := by
  rcases lt_trichotomy x y with h | h | h
  · have := hX x hx y hy h
    rw [abs_of_pos (sub_pos.2 h)]
    exact ⟨this.2, fun _ => this.1⟩
  · subst h; simp
  · have := hX y hy x hx h
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 h)]
    exact ⟨this.2, fun _ => this.1⟩

/-- Two parallel rows with admissible gaps have area ratio exactly `k`. -/
theorem rows_hasAreaRatio {k : ℕ} {X : Finset ℝ} (hk : 1 ≤ k) (hne : X.Nonempty)
    (hX : RowGaps k X) : HasAreaRatio (rows k X) k := by
  obtain ⟨x, hx⟩ := hne
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ rows k X := mem_rows.2 (Or.inl ⟨0, by omega, by simp⟩)
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈ rows k X := mem_rows.2 (Or.inl ⟨1, hk, by simp⟩)
  have hkk : ((k : ℝ), (0 : ℝ)) ∈ rows k X := mem_rows.2 (Or.inl ⟨k, le_rfl, rfl⟩)
  have hxm : (x, (1 : ℝ)) ∈ rows k X := mem_rows.2 (Or.inr ⟨x, hx, rfl⟩)
  have key : ∀ a ∈ rows k X, ∀ b ∈ rows k X, ∀ c ∈ rows k X,
      |det2 a b c| ≤ k ∧ (det2 a b c ≠ 0 → 1 ≤ |det2 a b c|) := by
    intro a ha b hb c hc
    have fin : ∀ d w : ℝ, |d| ≤ k ∧ (d ≠ 0 → 1 ≤ |d|) → |w| = |d| →
        |w| ≤ k ∧ (w ≠ 0 → 1 ≤ |w|) := by
      intro d w h e
      rw [e]
      exact ⟨h.1, fun hw => h.2 (fun hd => hw (abs_eq_zero.1 (by rw [e, hd, abs_zero])))⟩
    have zero : ∀ w : ℝ, w = 0 → |w| ≤ k ∧ (w ≠ 0 → 1 ≤ |w|) := by
      rintro w rfl
      simp
    rcases mem_rows.1 ha with ⟨i, hi, rfl⟩ | ⟨p, hp, rfl⟩ <;>
    rcases mem_rows.1 hb with ⟨j, hj, rfl⟩ | ⟨q, hq, rfl⟩ <;>
    rcases mem_rows.1 hc with ⟨l, hl, rfl⟩ | ⟨s, hs, rfl⟩
    · exact zero _ (by simp [det2])
    · exact fin _ _ (index_gap hi hj) (by simp [det2])
    · refine fin _ _ (index_gap hi hl) ?_
      rw [← abs_neg]; congr 1; simp [det2]
    · refine fin _ _ (row_gap hX hq hs) ?_
      rw [← abs_neg]; congr 1; simp [det2]
    · refine fin _ _ (index_gap hj hl) ?_
      congr 1; simp [det2]
    · refine fin _ _ (row_gap hX hp hs) ?_
      congr 1; simp [det2]
    · refine fin _ _ (row_gap hX hp hq) ?_
      rw [← abs_neg]; congr 1; simp [det2]
    · exact zero _ (by simp [det2])
  refine hasAreaRatio_of_dets (u := 1) one_pos hk0
    ⟨_, h0, _, h1, _, hxm, by simp [det2]⟩ (fun a ha b hb c hc => (key a ha b hb c hc).2)
    (fun a ha b hb c hc => by rw [mul_one]; exact (key a ha b hb c hc).1)
    ⟨_, h0, _, hkk, _, hxm, by simp [det2]⟩

/-- Unit spacing on the second row. -/
noncomputable def unitRow (m : ℕ) : Finset ℝ := (Finset.range m).image (fun i : ℕ => (i : ℝ))

lemma card_unitRow (m : ℕ) : (unitRow m).card = m := by
  rw [unitRow, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

lemma rowGaps_unitRow {m k : ℕ} (h : m ≤ k + 1) : RowGaps k (unitRow m) := by
  intro x hx y hy hxy
  simp only [unitRow, Finset.mem_image, Finset.mem_range] at hx hy
  obtain ⟨i, hi, rfl⟩ := hx
  obtain ⟨j, hj, rfl⟩ := hy
  have hij : i < j := by exact_mod_cast hxy
  have := index_gap (k := k) (i := i) (j := j) (by omega) (by omega)
  rw [abs_of_pos (sub_pos.2 hxy)] at this
  exact ⟨this.2 (sub_pos.2 hxy).ne', this.1⟩

/-- For every `n ≥ 3` some `n` points have area ratio `⌊(n-1)/2⌋`. -/
theorem exists_card_hasAreaRatio {n : ℕ} (hn : 3 ≤ n) :
    ∃ S : Finset Pt, S.card = n ∧ HasAreaRatio S (((n - 1) / 2 : ℕ) : ℝ) := by
  refine ⟨rows ((n - 1) / 2) (unitRow (n - (n - 1) / 2 - 1)), ?_, ?_⟩
  · rw [card_rows, card_unitRow]; omega
  · refine rows_hasAreaRatio (by omega) ?_ (rowGaps_unitRow (by omega))
    rw [← Finset.card_pos, card_unitRow]; omega

end ErdosPurdyStrausAreas
