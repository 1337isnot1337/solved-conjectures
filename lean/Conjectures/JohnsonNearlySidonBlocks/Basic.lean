import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.NAry
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Johnson's nearly Sidon block question: basic definitions

`iterSum A k` is the `k`-fold sumset `A + ⋯ + A` (with `iterSum A 0 = {0}`),
`signedSumset A r s` is `rA - sA`, `blockCount S d = #{x ∈ S : x - d ∉ S}`, and
`RunsAtLeast S ℓ` says that every maximal run of consecutive integers in `S`
has length at least `ℓ`.
-/

namespace JohnsonNearlySidonBlocks

open Finset

/-- The `k`-fold sumset `A + ⋯ + A`, with `iterSum A 0 = {0}`. -/
def iterSum (A : Finset ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | k + 1 => image₂ (· + ·) (iterSum A k) A

/-- The signed sumset `rA - sA`: sums of `r` elements of `A` minus sums of `s` elements of
`A`, repetitions allowed. -/
def signedSumset (A : Finset ℤ) (r s : ℕ) : Finset ℤ :=
  image₂ (· - ·) (iterSum A r) (iterSum A s)

/-- The block count `b_d(S) = #{x ∈ S : x - d ∉ S}`. For `d = 1` it is the number of maximal
intervals of consecutive integers in `S`. -/
def blockCount (S : Finset ℤ) (d : ℤ) : ℕ := (S.filter (fun x => x - d ∉ S)).card

/-- Every element of `S` lies in a run of at least `ℓ` consecutive integers contained in `S`;
equivalently every maximal unit-step block of `S` has length at least `ℓ`. -/
def RunsAtLeast (S : Finset ℤ) (ℓ : ℝ) : Prop :=
  ∀ x ∈ S, ∃ a k : ℤ, ℓ ≤ (k : ℝ) ∧ a ≤ x ∧ x < a + k ∧ ∀ y, a ≤ y → y < a + k → y ∈ S

/-- The sign of the `i`-th summand in a signed sum with `r` plus signs. -/
def sgn (r : ℕ) {h : ℕ} (i : Fin h) : ℤ := if (i : ℕ) < r then 1 else -1

lemma sgn_sq (r : ℕ) {h : ℕ} (i : Fin h) : sgn r i * sgn r i = 1 := by
  unfold sgn; split_ifs <;> norm_num

lemma sgn_cases (r : ℕ) {h : ℕ} (i : Fin h) : sgn r i = 1 ∨ sgn r i = -1 := by
  unfold sgn; split_ifs <;> simp

lemma abs_sgn (r : ℕ) {h : ℕ} (i : Fin h) : |sgn r i| = 1 := by
  rcases sgn_cases r i with h | h <;> simp [h]

lemma mem_iterSum {A : Finset ℤ} {k : ℕ} {x : ℤ} :
    x ∈ iterSum A k ↔ ∃ g : Fin k → ℤ, (∀ i, g i ∈ A) ∧ ∑ i, g i = x := by
  induction k generalizing x with
  | zero =>
    simp only [iterSum, mem_singleton, Finset.univ_eq_empty, sum_empty]
    constructor
    · intro hx; exact ⟨fun i => i.elim0, fun i => i.elim0, hx.symm⟩
    · rintro ⟨g, -, hg⟩; exact hg.symm
  | succ k ih =>
    simp only [iterSum, mem_image₂]
    constructor
    · rintro ⟨y, hy, a, ha, rfl⟩
      obtain ⟨g, hgA, rfl⟩ := ih.1 hy
      refine ⟨Fin.snoc g a, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using ha
        · simpa using hgA j
      · simp [Fin.sum_univ_castSucc]
    · rintro ⟨g, hgA, rfl⟩
      refine ⟨∑ i : Fin k, g (Fin.castSucc i), ih.2 ⟨_, fun i => hgA _, rfl⟩, g (Fin.last k),
        hgA _, ?_⟩
      simp [Fin.sum_univ_castSucc]

lemma sum_sgn_split (r s : ℕ) (g : Fin (r + s) → ℤ) :
    ∑ i, sgn r i * g i = ∑ i : Fin r, g (Fin.castAdd s i) - ∑ j : Fin s, g (Fin.natAdd r j) := by
  rw [Fin.sum_univ_add]
  simp [sgn, sub_eq_add_neg, Finset.sum_neg_distrib]

lemma mem_signedSumset {A : Finset ℤ} {r s : ℕ} {x : ℤ} :
    x ∈ signedSumset A r s ↔ ∃ g : Fin (r + s) → ℤ, (∀ i, g i ∈ A) ∧ ∑ i, sgn r i * g i = x := by
  simp only [signedSumset, mem_image₂, mem_iterSum]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨Fin.append a b, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using ha j
      · simpa using hb j
    · rw [sum_sgn_split]; simp
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, ⟨_, fun i => hg _, rfl⟩, _, ⟨_, fun i => hg _, rfl⟩, (sum_sgn_split r s g).symm⟩

lemma mem_signedSumset' {A : Finset ℤ} {r s h : ℕ} (hrs : r + s = h) {x : ℤ} :
    x ∈ signedSumset A r s ↔ ∃ g : Fin h → ℤ, (∀ i, g i ∈ A) ∧ ∑ i, sgn r i * g i = x := by
  subst hrs; exact mem_signedSumset

/-- `|A + ⋯ + A| ≤ (n + k - 1 choose k)`: a `k`-fold sum is determined by a multiset. -/
lemma card_iterSum_le (A : Finset ℤ) (k : ℕ) :
    (iterSum A k).card ≤ (A.card + k - 1).choose k := by
  classical
  let α := {x // x ∈ A}
  have hsub : iterSum A k ⊆ (Finset.univ : Finset (Sym α k)).image
      (fun m : Sym α k => ((m : Multiset α).map Subtype.val).sum) := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := mem_iterSum.1 hx
    refine mem_image.2 ⟨(⟨(Finset.univ : Finset (Fin k)).val.map (fun i => (⟨g i, hg i⟩ : α)),
      by simp⟩ : Sym α k), mem_univ _, ?_⟩
    simp [Finset.sum_eq_multiset_sum]
    rfl
  calc (iterSum A k).card ≤ _ := card_le_card hsub
    _ ≤ (Finset.univ : Finset (Sym α k)).card := card_image_le
    _ = (A.card + k - 1).choose k := by
      rw [card_univ, Sym.card_sym_eq_choose]; simp [α]

lemma card_iterSum_le_pow (A : Finset ℤ) (k : ℕ) : (iterSum A k).card ≤ A.card ^ k := by
  induction k with
  | zero => simp [iterSum]
  | succ k ih =>
    simp only [iterSum, pow_succ]
    exact (card_image₂_le _ _ _).trans (Nat.mul_le_mul_right _ ih)

lemma card_signedSumset_le_pow (A : Finset ℤ) (r s : ℕ) :
    (signedSumset A r s).card ≤ A.card ^ (r + s) := by
  unfold signedSumset
  rw [pow_add]
  exact (card_image₂_le _ _ _).trans (Nat.mul_le_mul (card_iterSum_le_pow _ _)
    (card_iterSum_le_pow _ _))

lemma card_signedSumset_le_choose (A : Finset ℤ) (r s : ℕ) :
    (signedSumset A r s).card ≤ (A.card + r - 1).choose r * (A.card + s - 1).choose s := by
  unfold signedSumset
  exact (card_image₂_le _ _ _).trans (Nat.mul_le_mul (card_iterSum_le_choose' A r)
    (card_iterSum_le_choose' A s))
where card_iterSum_le_choose' := card_iterSum_le

/-! ## Unions of intervals -/

/-- A finite union of intervals `[φ d, φ d + w]` has at most `#D` blocks at step one. -/
lemma blockCount_biUnion_le (D : Finset ℤ) (φ : ℤ → ℤ) (w : ℤ) :
    blockCount (D.biUnion fun d => Icc (φ d) (φ d + w)) 1 ≤ D.card := by
  classical
  unfold blockCount
  refine (card_le_card ?_).trans (card_image_le (s := D) (f := φ))
  intro x hx
  simp only [mem_filter, mem_biUnion, mem_Icc] at hx
  obtain ⟨⟨d, hd, h1, h2⟩, hn⟩ := hx
  refine mem_image.2 ⟨d, hd, ?_⟩
  by_contra hne
  exact hn ⟨d, hd, by omega, by omega⟩

lemma runsAtLeast_biUnion (D : Finset ℤ) (φ : ℤ → ℤ) (w : ℤ) :
    RunsAtLeast (D.biUnion fun d => Icc (φ d) (φ d + w)) ((w + 1 : ℤ) : ℝ) := by
  intro x hx
  simp only [mem_biUnion, mem_Icc] at hx
  obtain ⟨d, hd, h1, h2⟩ := hx
  refine ⟨φ d, w + 1, le_rfl, h1, by omega, fun y hy1 hy2 => ?_⟩
  simp only [mem_biUnion, mem_Icc]
  exact ⟨d, hd, hy1, by omega⟩

lemma card_biUnion_Ico (D : Finset ℤ) (L c : ℤ) (hL : 0 < L) :
    ((D.biUnion fun d => Ico (L * d + c) (L * d + c + L)).card : ℤ) = L * D.card := by
  classical
  have hdisj : (D : Set ℤ).PairwiseDisjoint fun d => Ico (L * d + c) (L * d + c + L) := by
    intro d hd d' hd' hne
    rw [Function.onFun, disjoint_left]
    intro x hx hx'
    simp only [mem_Ico] at hx hx'
    apply hne
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have : L * d + L ≤ L * d' := by nlinarith
      omega
    · have : L * d' + L ≤ L * d := by nlinarith
      omega
  rw [card_biUnion hdisj]
  simp only [Int.card_Ico, show ∀ d : ℤ, L * d + c + L - (L * d + c) = L from fun d => by ring,
    sum_const, smul_eq_mul]
  push_cast
  rw [Int.toNat_of_nonneg hL.le, mul_comm]

end JohnsonNearlySidonBlocks
