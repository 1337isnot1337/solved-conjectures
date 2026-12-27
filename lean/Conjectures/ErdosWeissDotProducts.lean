import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Rearranged dot products: two questions of Erdős and Weiss

P. Erdős and G. Weiss, *Dot product rearrangements* (1983), Question 1 and the Note before it.
Main statements:

* `question_one_negative`, `note_negative`: both answers are negative;
* `full_ray_with_unique_all_lengths_realization`, `bounded_cycles_gap`: the construction with a
  unique permutation at `D + 1`;
* `three_cycle_construction`, `three_cycle_involution_values`: swaps and one three-cycle;
* `young_example`: Robert Young's pair.

Sequences are indexed from `0` (the written proof indexes from `1`).  For `σ : Equiv.Perm ℕ`
the value `cost a x σ` is `∑ a i * x (σ i)` in `ℝ≥0∞`; `D = cost a x 1`.
-/

open Filter Finset
open scoped NNReal ENNReal Topology

namespace ErdosWeissDotProducts

/-! ## Definitions -/

/-- Positive sequences, `a` strictly increasing to infinity, `x` strictly decreasing to `0`. -/
def IsStrictPair (a x : ℕ → ℝ≥0) : Prop :=
  (∀ i, 0 < a i ∧ 0 < x i) ∧
  StrictMono a ∧ Tendsto a atTop atTop ∧
  StrictAnti x ∧ Tendsto x atTop (𝓝 0)

/-- The rearranged dot product. -/
noncomputable def cost (a x : ℕ → ℝ≥0) (σ : Equiv.Perm ℕ) : ℝ≥0∞ :=
  ∑' i : ℕ, ((a i * x (σ i) : ℝ≥0) : ℝ≥0∞)

/-- Condition (2) of Erdős and Weiss. -/
def HasDivergentNullProducts (a x : ℕ → ℝ≥0) : Prop :=
  ∃ n m : ℕ → ℕ, StrictMono n ∧ StrictMono m ∧
    Tendsto (fun k => a (n k) * x (m k)) atTop (𝓝 0) ∧
    (∑' k : ℕ, ((a (n k) * x (m k) : ℝ≥0) : ℝ≥0∞)) = ⊤

/-- `x m = ∑_{i ≥ m} b i`. -/
noncomputable def tail (b : ℕ → ℝ≥0) (m : ℕ) : ℝ≥0 := ∑' i, b (i + m)

/-- `H_i`: the rows paired with the first `i + 1` columns, minus the first `i + 1` rows.
Here `τ` sends a column to its row. -/
noncomputable def head (a : ℕ → ℝ≥0) (τ : Equiv.Perm ℕ) (i : ℕ) : ℝ≥0 :=
  ∑ m ∈ range (i + 1), a (τ m) - ∑ m ∈ range (i + 1), a m

/-- The excess `∑ b i * H_i`. -/
noncomputable def excess (a b : ℕ → ℝ≥0) (τ : Equiv.Perm ℕ) : ℝ≥0∞ :=
  ∑' i, ((b i * head a τ i : ℝ≥0) : ℝ≥0∞)

/-! ## The cost of crossing a cut -/

lemma sum_range_card_le {a : ℕ → ℝ≥0} (ha : Monotone a) (S : Finset ℕ) :
    ∑ m ∈ range S.card, a m ≤ ∑ m ∈ S, a m := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m s hm ih =>
    have hms : m ∉ s := fun h => lt_irrefl m (hm m h)
    have hc : s.card ≤ m := by
      have : s ⊆ range m := fun y hy => mem_range.2 (hm y hy)
      simpa using card_le_card this
    rw [card_insert_of_notMem hms, sum_range_succ, sum_insert hms, add_comm (a m)]
    exact add_le_add ih (ha hc)

lemma card_image_range (τ : Equiv.Perm ℕ) (n : ℕ) : ((range n).image τ).card = n := by
  rw [card_image_of_injective _ τ.injective, card_range]

lemma sum_image_range (a : ℕ → ℝ≥0) (τ : Equiv.Perm ℕ) (n : ℕ) :
    ∑ m ∈ (range n).image τ, a m = ∑ m ∈ range n, a (τ m) :=
  sum_image fun _ _ _ _ h => τ.injective h

lemma sum_le_sum_perm {a : ℕ → ℝ≥0} (ha : Monotone a) (τ : Equiv.Perm ℕ) (n : ℕ) :
    ∑ m ∈ range n, a m ≤ ∑ m ∈ range n, a (τ m) := by
  have := sum_range_card_le ha ((range n).image τ)
  rwa [card_image_range, sum_image_range] at this

lemma sum_add_head {a : ℕ → ℝ≥0} (ha : Monotone a) (τ : Equiv.Perm ℕ) (i : ℕ) :
    ∑ m ∈ range (i + 1), a m + head a τ i = ∑ m ∈ range (i + 1), a (τ m) :=
  add_tsub_cancel_of_le (sum_le_sum_perm ha τ _)

/-- A column `m ≤ i` paired with the row `τ m` costs at least `a (τ m) - a i` at cut `i`. -/
lemma le_head {a : ℕ → ℝ≥0} (ha : Monotone a) (τ : Equiv.Perm ℕ) {i m : ℕ}
    (hm : m ≤ i) : a (τ m) - a i ≤ head a τ i := by
  set S := (range (i + 1)).image τ with hS
  have hmem : τ m ∈ S := mem_image_of_mem _ (mem_range.2 (by omega))
  have hcard : (S.erase (τ m)).card = i := by
    rw [card_erase_of_mem hmem, hS, card_image_range]; omega
  have h1 := sum_range_card_le ha (S.erase (τ m))
  rw [hcard] at h1
  have h2 : ∑ k ∈ range i, a k + a (τ m) ≤ ∑ k ∈ range (i + 1), a (τ k) := by
    rw [← sum_image_range a τ (i + 1), ← hS, ← sum_erase_add _ _ hmem]
    exact add_le_add h1 le_rfl
  rw [← sum_add_head ha τ i, sum_range_succ, add_assoc] at h2
  exact tsub_le_iff_left.2 (le_of_add_le_add_left h2)

lemma head_eq_zero {a : ℕ → ℝ≥0} {τ : Equiv.Perm ℕ} {i : ℕ} (h : ∀ m ≤ i, τ m ≤ i) :
    head a τ i = 0 := by
  have : (range (i + 1)).image τ = range (i + 1) := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_image_range, card_range])
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hy
    have := h m (by simpa [Nat.lt_succ_iff] using hm)
    exact mem_range.2 (by omega)
  rw [head, ← sum_image_range, this, tsub_self]

lemma le_excess (a b : ℕ → ℝ≥0) (τ : Equiv.Perm ℕ) (i : ℕ) :
    ((b i * head a τ i : ℝ≥0) : ℝ≥0∞) ≤ excess a b τ :=
  ENNReal.le_tsum (f := fun i => ((b i * head a τ i : ℝ≥0) : ℝ≥0∞)) i

/-- Crossing cut `i` costs at least `b i * (a (i+1) - a i)`. -/
lemma cross_le {a : ℕ → ℝ≥0} (ha : Monotone a) (b : ℕ → ℝ≥0) (τ : Equiv.Perm ℕ) {i m : ℕ}
    (hm : m ≤ i) (hj : i < τ m) :
    ((b i * (a (i + 1) - a i) : ℝ≥0) : ℝ≥0∞) ≤ excess a b τ := by
  refine le_trans ?_ (le_excess a b τ i)
  refine ENNReal.coe_le_coe.2 (mul_le_mul_right ?_ _)
  exact le_trans (tsub_le_tsub_right (ha hj) _) (le_head ha τ hm)

/-- A column `i` paired with a row `≥ i + 2` costs at least `b i * (a (i+2) - a i)`. -/
lemma jump_le {a : ℕ → ℝ≥0} (ha : Monotone a) (b : ℕ → ℝ≥0) (τ : Equiv.Perm ℕ) {i : ℕ}
    (hj : i + 2 ≤ τ i) : ((b i * (a (i + 2) - a i) : ℝ≥0) : ℝ≥0∞) ≤ excess a b τ := by
  refine le_trans ?_ (le_excess a b τ i)
  refine ENNReal.coe_le_coe.2 (mul_le_mul_right ?_ _)
  exact le_trans (tsub_le_tsub_right (ha hj) _) (le_head ha τ le_rfl)

/-! ## The decomposition `C(σ) = D + excess` -/

lemma coe_tail {b : ℕ → ℝ≥0} (hb : Summable b) (m : ℕ) :
    ((tail b m : ℝ≥0) : ℝ≥0∞) = ∑' i, if m ≤ i then (b i : ℝ≥0∞) else 0 := by
  rw [tail, ENNReal.coe_tsum (NNReal.summable_nat_add b hb m),
    ]
  conv_rhs => rw [← Summable.sum_add_tsum_nat_add' (k := m) ENNReal.summable]
  rw [sum_eq_zero (fun i hi => ite_eq_right (by simpa using hi)), zero_add]
  exact tsum_congr fun i => (ite_eq_left (by omega)).symm

lemma tsum_perm_tail {a b : ℕ → ℝ≥0} (hb : Summable b) (τ : Equiv.Perm ℕ) :
    ∑' m, ((a (τ m) * tail b m : ℝ≥0) : ℝ≥0∞)
      = ∑' i, ((b i * ∑ m ∈ range (i + 1), a (τ m) : ℝ≥0) : ℝ≥0∞) := by
  simp_rw [ENNReal.coe_mul, coe_tail hb, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun i => ?_
  rw [tsum_eq_sum (s := range (i + 1)), ENNReal.ofNNReal_finsetSum, Finset.mul_sum]
  · refine sum_congr rfl fun m hm => ?_
    rw [ite_eq_left (by simpa [Nat.lt_succ_iff] using hm), mul_comm]
  · intro m hm
    rw [ite_eq_right (by simpa [Nat.lt_succ_iff] using hm), mul_zero]

/-- `C(σ) = D + ∑ b i H_i`, with `H` computed from `σ⁻¹`. -/
theorem cost_eq_add_excess {a b : ℕ → ℝ≥0} (ha : Monotone a) (hb : Summable b)
    (σ : Equiv.Perm ℕ) :
    cost a (tail b) σ = cost a (tail b) 1 + excess a b σ.symm := by
  have key : ∀ σ : Equiv.Perm ℕ, cost a (tail b) σ
      = ∑' i, ((b i * ∑ m ∈ range (i + 1), a (σ.symm m) : ℝ≥0) : ℝ≥0∞) := by
    intro σ
    rw [← tsum_perm_tail hb σ.symm, cost,
      ← Equiv.tsum_eq σ.symm (fun i => ((a i * tail b (σ i) : ℝ≥0) : ℝ≥0∞))]
    simp
  rw [key σ, key 1, excess, ← ENNReal.tsum_add]
  refine tsum_congr fun i => ?_
  rw [← ENNReal.coe_add, ← mul_add, ← sum_add_head ha σ.symm i]
  rfl

/-! ## Disjoint swaps -/

/-- For any involution the excesses of its two-cycles add:
a swap of `i < j` costs `(a j - a i) * (x i - x j)`. -/
theorem cost_involutive {a x : ℕ → ℝ≥0} (ha : Monotone a) (hx : Antitone x)
    (σ : Equiv.Perm ℕ) (hσ : Function.Involutive σ) :
    cost a x σ = cost a x 1
      + ∑' i, if i < σ i then (((a (σ i) - a i) * (x i - x (σ i)) : ℝ≥0) : ℝ≥0∞) else 0 := by
  have split : ∀ f : ℕ → ℝ≥0∞, ∑' i, f i
      = ∑' i, ((if i < σ i then f i + f (σ i) else 0) + if σ i = i then f i else 0) := by
    intro f
    have h3 : ∑' i, (if σ i < i then f i else 0) = ∑' i, (if i < σ i then f (σ i) else 0) := by
      rw [← Equiv.tsum_eq σ (fun i => if σ i < i then f i else 0)]
      simp only [hσ _]
    calc ∑' i, f i = ∑' i, ((if i < σ i then f i else 0) + (if σ i < i then f i else 0)
          + if σ i = i then f i else 0) := by
          refine tsum_congr fun i => ?_
          rcases lt_trichotomy i (σ i) with h | h | h
          · simp [h, h.not_gt, h.ne']
          · simp [← h]
          · simp [h, h.not_gt, h.ne]
      _ = _ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_add, h3, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
          refine tsum_congr fun i => ?_
          split_ifs <;> simp
  rw [cost, cost, split, split (fun i => ((a i * x ((1 : Equiv.Perm ℕ) i) : ℝ≥0) : ℝ≥0∞)),
    ← ENNReal.tsum_add]
  refine tsum_congr fun i => ?_
  by_cases h : i < σ i
  · simp only [h, ite_true, h.ne', ite_false, add_zero, hσ i, Equiv.Perm.one_apply]
    have h1 := ha h.le
    have h2 := hx h.le
    norm_cast
    rw [← NNReal.coe_inj]
    push_cast [NNReal.coe_sub h1, NNReal.coe_sub h2]
    ring
  · by_cases h' : σ i = i
    · simp [h']
    · simp [h, h']

theorem cost_swap {a x : ℕ → ℝ≥0} (ha : Monotone a) (hx : Antitone x) {i j : ℕ} (hij : i < j) :
    cost a x (Equiv.swap i j) = cost a x 1 + (((a j - a i) * (x i - x j) : ℝ≥0) : ℝ≥0∞) := by
  rw [cost_involutive ha hx _ (fun k => Equiv.swap_apply_self i j k)]
  congr 1
  rw [tsum_eq_single i]
  · simp [hij]
  · intro k hk
    by_cases h : k = j
    · subst h; simp [hij.not_gt]
    · simp [Equiv.swap_apply_of_ne_of_ne hk h]

/-! ## Permutations acting on consecutive blocks -/

section Blocks
variable (L : ℕ → ℕ)

/-- First point of block `k`. -/
def start (k : ℕ) : ℕ := ∑ j ∈ range k, L j

lemma start_succ (k : ℕ) : start L (k + 1) = start L k + L k := sum_range_succ _ _

lemma start_mono : Monotone (start L) :=
  monotone_nat_of_le_succ fun k => by rw [start_succ]; omega

variable (hL : ∀ k, 0 < L k)
include hL

lemma le_start (k : ℕ) : k ≤ start L k := by
  induction k with
  | zero => simp
  | succ k ih => rw [start_succ]; have := hL k; omega

lemma block_bij : Function.Bijective (fun p : Σ k, Fin (L k) => start L p.1 + p.2.val) := by
  constructor
  · rintro ⟨k, t⟩ ⟨k', t'⟩ h
    simp only at h
    have key : ∀ k k' : ℕ, ∀ t : Fin (L k), ∀ t' : Fin (L k'),
        k < k' → start L k + t.val < start L k' + t'.val := by
      intro k k' t t' hk
      have h1 := start_mono L (Nat.succ_le_of_lt hk)
      rw [Nat.succ_eq_add_one, start_succ] at h1
      have := t.isLt
      omega
    rcases lt_trichotomy k k' with hk | rfl | hk
    · exact absurd h (key k k' t t' hk).ne
    · have : t = t' := Fin.ext (by omega)
      rw [this]
    · exact absurd h (key k' k t' t hk).ne'
  · intro n
    have hex : ∃ k, n < start L (k + 1) := ⟨n, by have := le_start L hL (n + 1); omega⟩
    have h1 := Nat.find_spec hex
    have h2 : start L (Nat.find hex) ≤ n := by
      rcases h : Nat.find hex with _ | m
      · simp [start]
      · have := Nat.find_min hex (show m < Nat.find hex by omega)
        omega
    rw [start_succ] at h1
    exact ⟨⟨Nat.find hex, ⟨n - start L (Nat.find hex), by omega⟩⟩, by simp; omega⟩

/-- `ℕ` cut into consecutive blocks of lengths `L`. -/
noncomputable def blockEquiv : (Σ k, Fin (L k)) ≃ ℕ := Equiv.ofBijective _ (block_bij L hL)

lemma blockEquiv_apply (p : Σ k, Fin (L k)) : blockEquiv L hL p = start L p.1 + p.2.val := rfl

/-- The permutation acting by `p k` inside block `k`. -/
noncomputable def glue (p : ∀ k, Equiv.Perm (Fin (L k))) : Equiv.Perm ℕ :=
  (blockEquiv L hL).permCongr (Equiv.sigmaCongrRight p)

lemma glue_apply (p : ∀ k, Equiv.Perm (Fin (L k))) (k : ℕ) (t : Fin (L k)) :
    glue L hL p (start L k + t.val) = start L k + (p k t).val := by
  have : start L k + t.val = blockEquiv L hL ⟨k, t⟩ := rfl
  rw [this, glue, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

lemma glue_preserves (p : ∀ k, Equiv.Perm (Fin (L k))) (k : ℕ) :
    ∀ m < start L k, glue L hL p m < start L k := by
  intro m hm
  obtain ⟨⟨j, t⟩, rfl⟩ := (blockEquiv L hL).surjective m
  rw [blockEquiv_apply] at hm ⊢
  have hj : j < k := by
    by_contra h
    have := start_mono L (not_lt.1 h)
    simp only at hm; omega
  rw [glue_apply]
  show start L j + (p j t).val < start L k
  have h1 := start_mono L (Nat.succ_le_of_lt hj)
  rw [Nat.succ_eq_add_one, start_succ] at h1
  have := (p j t).isLt
  omega

lemma glue_involutive (p : ∀ k, Equiv.Perm (Fin (L k))) (k : ℕ) (hp : ∀ t, p k (p k t) = t)
    (t : Fin (L k)) : glue L hL p (glue L hL p (start L k + t.val)) = start L k + t.val := by
  rw [glue_apply, glue_apply, hp]

lemma tsum_blocks (f : ℕ → ℝ≥0∞) :
    ∑' n, f n = ∑' k, ∑ t : Fin (L k), f (start L k + t.val) := by
  rw [← Equiv.tsum_eq (blockEquiv L hL) f, ENNReal.tsum_sigma']
  exact tsum_congr fun k => tsum_fintype _

end Blocks

/-- `H` inside a block that starts at a preserved cut. -/
lemma head_block {a : ℕ → ℝ≥0} (τ : Equiv.Perm ℕ) (s t : ℕ)
    (hs : ∀ m < s, τ m < s) :
    head a τ (s + t)
      = ∑ u ∈ range (t + 1), a (τ (s + u)) - ∑ u ∈ range (t + 1), a (s + u) := by
  have h0 : ∑ m ∈ range s, a (τ m) = ∑ m ∈ range s, a m := by
    have : (range s).image τ = range s := by
      refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_image_range, card_range])
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hy
      exact mem_range.2 (hs m (mem_range.1 hm))
    rw [← sum_image_range, this]
  rw [head, add_assoc, sum_range_add (fun m => a (τ m)) s (t + 1), sum_range_add a s (t + 1), h0,
    add_tsub_add_eq_tsub_left]

/-- For an involution moving every point by at most one step up, cut `i` contributes
`b i * (a (i+1) - a i)` if it swaps `i` and `i+1`, and nothing otherwise. -/
lemma adjacent_involution_term (a b : ℕ → ℝ≥0) (τ : Equiv.Perm ℕ) (hτ : Function.Involutive τ)
    (hadj : ∀ i, τ i ≤ i + 1) (i : ℕ) :
    b i * head a τ i = if τ i = i + 1 then b i * (a (i + 1) - a i) else 0 := by
  have hlow : ∀ m < i, τ m ≤ i := fun m hm => le_trans (hadj m) hm
  split_ifs with h
  · have hback : τ (i + 1) = i := by rw [← h, hτ]
    have hpres : ∀ m < i, τ m < i := by
      intro m hm
      rcases eq_or_lt_of_le (hlow m hm) with h' | h'
      · have : τ i = m := by rw [← h', hτ]
        omega
      · exact h'
    have hh := head_block (a := a) τ i 0 hpres
    simp only [add_zero, zero_add, sum_range_one] at hh
    rw [hh, h]
  · rw [head_eq_zero, mul_zero]
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hm
    · have := hadj m
      omega
    · exact hlow m hm

/-- The excess contributed by a block starting at `s` on which `τ (s + u) = s + f u`. -/
noncomputable def blockExcess (a b : ℕ → ℝ≥0) (s l : ℕ) (f : ℕ → ℕ) : ℝ≥0 :=
  ∑ t ∈ range l, b (s + t) *
    (∑ u ∈ range (t + 1), a (s + f u) - ∑ u ∈ range (t + 1), a (s + u))

lemma excess_glue (a b : ℕ → ℝ≥0) (L : ℕ → ℕ)
    (hL : ∀ k, 0 < L k) (p : ∀ k, Equiv.Perm (Fin (L k))) (f : ℕ → ℕ → ℕ)
    (hf : ∀ k (t : Fin (L k)), (p k t).val = f k t.val) :
    excess a b (glue L hL p)
      = ∑' k, ((blockExcess a b (start L k) (L k) (f k) : ℝ≥0) : ℝ≥0∞) := by
  rw [excess, tsum_blocks L hL]
  refine tsum_congr fun k => ?_
  rw [blockExcess, ENNReal.ofNNReal_finsetSum, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun t _ => ?_
  rw [head_block _ _ _ (glue_preserves L hL p k)]
  congr 2
  congr 1
  refine sum_congr rfl fun u hu => ?_
  have hu' : u < L k := lt_of_lt_of_le (mem_range.1 hu) t.isLt
  rw [glue_apply L hL p k ⟨u, hu'⟩, hf]

/-- Rotate the first `K + 1` points: `u ↦ u + 1` for `u < K`, and `K ↦ 0`. -/
def rot (K u : ℕ) : ℕ := if u < K then u + 1 else if u = K then 0 else u

lemma sum_rot (g : ℕ → ℝ≥0) (K t : ℕ) (h : t < K) :
    ∑ u ∈ range (t + 1), g (rot K u) + g 0 = ∑ u ∈ range (t + 1), g u + g (t + 1) := by
  have : ∑ u ∈ range (t + 1), g (rot K u) = ∑ u ∈ range (t + 1), g (u + 1) :=
    sum_congr rfl fun u hu => by
      have : u < K := by have := mem_range.1 hu; omega
      rw [rot, ite_eq_left this]
  rw [this, ← sum_range_succ' g, sum_range_succ]

lemma sum_rot_ge (g : ℕ → ℝ≥0) (K t : ℕ) (h : K ≤ t) :
    ∑ u ∈ range (t + 1), g (rot K u) = ∑ u ∈ range (t + 1), g u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show K + d + 1 = (K + 1) + d by omega, sum_range_add (fun u => g (rot K u)) (K + 1) d,
    sum_range_add g (K + 1) d]
  congr 1
  · rw [sum_range_succ, sum_range_succ' g]
    congr 1
    · exact sum_congr rfl fun u hu => by rw [rot, ite_eq_left (mem_range.1 hu)]
    · simp [rot]
  · refine sum_congr rfl fun u _ => ?_
    rw [rot, ite_eq_right (by omega), ite_eq_right (by omega)]

lemma blockExcess_rot {a b : ℕ → ℝ≥0} (ha : Monotone a) (s l K : ℕ) (hK : K < l) :
    blockExcess a b s l (rot K) = ∑ t ∈ range K, b (s + t) * (a (s + t + 1) - a s) := by
  rw [blockExcess, ← sum_subset (range_subset_range.2 hK.le)]
  · refine sum_congr rfl fun t ht => ?_
    have ht' := mem_range.1 ht
    have h1 := sum_rot (fun u => a (s + u)) K t ht'
    simp only [add_zero] at h1
    have h2 : a s ≤ a (s + t + 1) := ha (by omega)
    congr 1
    have h3 : ∑ u ∈ range (t + 1), a (s + rot K u)
        = ∑ u ∈ range (t + 1), a (s + u) + (a (s + t + 1) - a s) := by
      apply add_right_cancel (b := a s)
      rw [h1, add_assoc, tsub_add_cancel_of_le h2, add_assoc]
    rw [h3, add_tsub_cancel_left]
  · intro t _ ht
    rw [sum_rot_ge (fun u => a (s + u)) K t (by simpa using ht), tsub_self, mul_zero]

lemma blockExcess_id (a b : ℕ → ℝ≥0) (s l : ℕ) : blockExcess a b s l id = 0 :=
  sum_eq_zero fun t _ => by simp

lemma rot_zero : rot 0 = id := by
  funext u
  rcases u with _ | u <;> simp [rot]

/-- `rot K` as a permutation of `Fin l` for `K < l`. -/
noncomputable def rotPerm (l K : ℕ) (hK : K < l) : Equiv.Perm (Fin l) :=
  Equiv.ofBijective (fun t => ⟨rot K t.val, by
      have := t.isLt
      unfold rot; split_ifs <;> omega⟩)
    (Finite.injective_iff_bijective.1 fun t u h => by
      have h' : rot K t.val = rot K u.val := congrArg Fin.val h
      apply Fin.ext
      unfold rot at h'
      split_ifs at h' <;> omega)

lemma rotPerm_val (l K : ℕ) (hK : K < l) (t : Fin l) : (rotPerm l K hK t).val = rot K t.val := rfl

/-! ## Greedy digit expansions -/

lemma digits (c : ℕ → ℝ≥0) (μ : ℕ → ℕ) (hpos : ∀ n, 0 < c n)
    (hc : ∀ n, c n = (μ n + 1) * c (n + 1)) (hlim : Tendsto c atTop (𝓝 0))
    (t : ℝ≥0) (ht : t ≤ c 0) :
    ∃ k : ℕ → ℕ, (∀ n, k n ≤ μ n) ∧ ∑' n, (((k n : ℝ≥0) * c (n + 1) : ℝ≥0) : ℝ≥0∞) = t := by
  let dig : ℕ → ℝ≥0 → ℕ := fun n r => min ⌊r / c (n + 1)⌋₊ (μ n)
  let r : ℕ → ℝ≥0 := fun n => Nat.rec t (fun n r => r - (dig n r : ℝ≥0) * c (n + 1)) n
  have hr : ∀ n, r (n + 1) = r n - (dig n (r n) : ℝ≥0) * c (n + 1) := fun n => rfl
  have hle : ∀ n, (dig n (r n) : ℝ≥0) * c (n + 1) ≤ r n := by
    intro n
    have h1 : (dig n (r n) : ℝ≥0) ≤ r n / c (n + 1) :=
      le_trans (Nat.cast_le.2 (min_le_left _ _)) (Nat.floor_le zero_le)
    exact (le_div_iff₀ (hpos _)).1 h1
  have hinv : ∀ n, r n ≤ c n := by
    intro n
    induction n with
    | zero => exact ht
    | succ n ih =>
      rw [hr, tsub_le_iff_left]
      by_cases h : ⌊r n / c (n + 1)⌋₊ ≤ μ n
      · have h1 : r n / c (n + 1) < ⌊r n / c (n + 1)⌋₊ + 1 := Nat.lt_floor_add_one _
        rw [div_lt_iff₀ (hpos _), add_mul, one_mul] at h1
        have : dig n (r n) = ⌊r n / c (n + 1)⌋₊ := min_eq_left h
        rw [this]; exact h1.le
      · have : dig n (r n) = μ n := min_eq_right (by omega)
        rw [this]
        calc r n ≤ c n := ih
          _ = _ := by rw [hc n]; ring
  have hsum : ∀ N, ∑ n ∈ range N, (dig n (r n) : ℝ≥0) * c (n + 1) + r N = t := by
    intro N
    induction N with
    | zero => simp [r]
    | succ N ih => rw [sum_range_succ, add_assoc, hr, add_tsub_cancel_of_le (hle N), ih]
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hinv
  have hs : HasSum (fun n => (dig n (r n) : ℝ≥0) * c (n + 1)) t := by
    rw [NNReal.hasSum_iff_tendsto_nat]
    have h1 : Tendsto (fun N => t - r N) atTop (𝓝 (t - 0)) := tendsto_const_nhds.sub hr0
    rw [tsub_zero] at h1
    refine h1.congr fun N => ?_
    rw [← hsum N, add_tsub_cancel_right]
  exact ⟨fun n => dig n (r n), fun n => min_le_right _ _,
    (ENNReal.hasSum_coe.2 hs).tsum_eq⟩

/-! ## The common row sequence `a` -/

/-- `d i = 2^((i+1)^2)`. -/
def dN (i : ℕ) : ℕ := 2 ^ ((i + 1) ^ 2)

/-- `a 0 = 1`, `a (i+1) = a i + d i`. -/
def aN (i : ℕ) : ℕ := 1 + ∑ j ∈ range i, dN j

/-- The row sequence of both constructions. -/
noncomputable def A (i : ℕ) : ℝ≥0 := aN i

/-- The successive gaps of `A`. -/
noncomputable def G (i : ℕ) : ℝ≥0 := dN i

lemma aN_succ (i : ℕ) : aN (i + 1) = aN i + dN i := by
  simp [aN, sum_range_succ, add_assoc]

lemma A_succ (i : ℕ) : A (i + 1) = A i + G i := by simp [A, G, aN_succ]

lemma A_sub (i : ℕ) : A (i + 1) - A i = G i := by rw [A_succ, add_tsub_cancel_left]

lemma G_pos (i : ℕ) : 0 < G i := by
  have : 0 < dN i := pow_pos two_pos _
  unfold G; exact_mod_cast this

lemma dN_succ (i : ℕ) : dN (i + 1) = dN i * 2 ^ (2 * i + 3) := by
  rw [dN, dN, ← pow_add]; ring_nf

lemma G_succ (i : ℕ) : G (i + 1) = G i * 2 ^ (2 * i + 3) := by
  simp [G, dN_succ]

lemma eight_dN (i : ℕ) : 8 * dN i ≤ dN (i + 1) := by
  rw [dN_succ, mul_comm]
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 3 ≤ 2 * i + 3))

lemma aN_le_dN (i : ℕ) : aN i ≤ dN i := by
  induction i with
  | zero => simp [aN, dN]
  | succ i ih => have := eight_dN i; rw [aN_succ]; omega

lemma A_le_G (i : ℕ) : A i ≤ G i := by
  unfold A G; exact_mod_cast aN_le_dN i

lemma A_strictMono : StrictMono A :=
  strictMono_nat_of_lt_succ fun i => by rw [A_succ]; exact lt_add_of_pos_right _ (G_pos i)

lemma A_mono : Monotone A := A_strictMono.monotone

lemma one_le_A (i : ℕ) : 1 ≤ A i := by
  unfold A aN; exact_mod_cast Nat.le_add_right 1 _

lemma le_A (i : ℕ) : (i : ℝ≥0) ≤ A i := by
  unfold A
  have : i ≤ aN i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have : 0 < dN i := pow_pos two_pos _
      rw [aN_succ]; omega
  exact_mod_cast this

lemma A_tendsto : Tendsto A atTop atTop :=
  tendsto_atTop_mono le_A tendsto_natCast_atTop_atTop

/-- The ratios `a (i+2) / a (i+1)` are unbounded. -/
theorem A_ratio_tendsto : Tendsto (fun i => A (i + 1) / A i) atTop atTop := by
  refine (tendsto_add_atTop_iff_nat 1).1
    (tendsto_atTop_mono (fun i => ?_) tendsto_natCast_atTop_atTop)
  have h0 : 0 < A (i + 1) := lt_of_lt_of_le one_pos (one_le_A _)
  rw [le_div_iff₀ h0]
  have h1 : A (i + 1) ≤ 2 * G i := by
    rw [A_succ, two_mul]; exact add_le_add (A_le_G i) le_rfl
  have h2 : (i : ℝ≥0) * 2 ≤ 2 ^ (2 * i + 3) := by
    have : i * 2 ≤ 2 ^ (2 * i + 3) := by
      have h := Nat.lt_two_pow_self (n := 2 * i + 3)
      omega
    exact_mod_cast this
  calc (i : ℝ≥0) * A (i + 1) ≤ i * (2 * G i) := mul_le_mul_right h1 _
    _ = G i * (i * 2) := by ring
    _ ≤ G (i + 1) := by rw [G_succ]; exact mul_le_mul_right h2 _
    _ ≤ A (i + 1 + 1) := by rw [A_succ (i + 1)]; exact le_add_self

/-! ## Column sequences with prescribed cut weights -/

/-- `b i = w i / d i`. -/
noncomputable def B (w : ℕ → ℝ≥0) (i : ℕ) : ℝ≥0 := w i / G i

/-- `x m = ∑_{i ≥ m} w i / d i`. -/
noncomputable def X (w : ℕ → ℝ≥0) : ℕ → ℝ≥0 := tail (B w)

lemma B_mul_G (w : ℕ → ℝ≥0) (i : ℕ) : B w i * G i = w i := div_mul_cancel₀ _ (G_pos i).ne'

lemma G_grow (m i : ℕ) : G m * 8 ^ i ≤ G (i + m) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : 8 * G (i + m) ≤ G (i + m + 1) := by
      unfold G; exact_mod_cast eight_dN (i + m)
    calc G m * 8 ^ (i + 1) = 8 * (G m * 8 ^ i) := by ring
      _ ≤ 8 * G (i + m) := mul_le_mul_right ih _
      _ ≤ G (i + 1 + m) := by rwa [show i + 1 + m = i + m + 1 by omega]

lemma B_le {w : ℕ → ℝ≥0} (hw : ∀ i, w i ≤ 3) (m i : ℕ) :
    B w (i + m) ≤ 3 / G m * (1 / 2) ^ i := by
  have h8 : G m * 2 ^ i ≤ G (i + m) :=
    le_trans (mul_le_mul_right (pow_le_pow_left₀ zero_le (by norm_num) _) _) (G_grow m i)
  have h := G_pos m
  calc B w (i + m) ≤ 3 / (G m * 2 ^ i) := by
        unfold B
        exact div_le_div₀ zero_le (hw _) (mul_pos h (by positivity)) h8
    _ = _ := by rw [one_div, inv_pow]; field_simp

lemma summable_half : Summable (fun i => (1 / 2 : ℝ≥0) ^ i) :=
  NNReal.summable_geometric (by rw [one_div]; exact inv_lt_one_of_one_lt₀ (by norm_num))

lemma tsum_half : ∑' i, (1 / 2 : ℝ≥0) ^ i = 2 := by
  rw [← NNReal.coe_inj, NNReal.coe_tsum]
  push_cast
  exact tsum_geometric_two

lemma summable_B {w : ℕ → ℝ≥0} (hw : ∀ i, w i ≤ 3) : Summable (B w) :=
  NNReal.summable_of_le (fun i => by simpa using B_le hw 0 i) (summable_half.mul_left _)

lemma X_le {w : ℕ → ℝ≥0} (hw : ∀ i, w i ≤ 3) (m : ℕ) : X w m ≤ 6 / G m := by
  have h1 : X w m ≤ ∑' i, 3 / G m * (1 / 2 : ℝ≥0) ^ i :=
    Summable.tsum_le_tsum (B_le hw m) (NNReal.summable_nat_add _ (summable_B hw) m)
      (summable_half.mul_left _)
  rw [tsum_mul_left, tsum_half] at h1
  refine h1.trans_eq ?_
  ring

lemma tail_eq {b : ℕ → ℝ≥0} (hb : Summable b) (m : ℕ) : tail b m = b m + tail b (m + 1) := by
  have h : Summable (fun i => b (i + 1 + m)) :=
    (NNReal.summable_nat_add b hb (m + 1)).congr fun i => by rw [add_right_comm, add_assoc]
  rw [tail, tsum_eq_zero_add' (f := fun i => b (i + m)) h, zero_add, tail]
  congr 1
  exact tsum_congr fun i => by rw [add_right_comm, add_assoc]

lemma X_eq {w : ℕ → ℝ≥0} (hw : ∀ i, w i ≤ 3) (m : ℕ) : X w m = B w m + X w (m + 1) :=
  tail_eq (summable_B hw) m

lemma isStrictPair {w : ℕ → ℝ≥0} (hw0 : ∀ i, 0 < w i) (hw : ∀ i, w i ≤ 3) :
    IsStrictPair A (X w) := by
  have hB : ∀ i, 0 < B w i := fun i => div_pos (hw0 i) (G_pos i)
  have hanti : StrictAnti (X w) := strictAnti_nat_of_succ_lt fun m => by
    rw [X_eq hw m]; exact lt_add_of_pos_left _ (hB m)
  refine ⟨fun i => ⟨lt_of_lt_of_le one_pos (one_le_A i), ?_⟩, A_strictMono, A_tendsto, hanti,
    NNReal.tendsto_sum_nat_add _⟩
  rw [X_eq hw i]; exact add_pos_of_pos_of_nonneg (hB i) zero_le

lemma AX_le {w : ℕ → ℝ≥0} (hw : ∀ i, w i ≤ 3) (m : ℕ) : A m * X w m ≤ 6 * (1 / 2) ^ m := by
  have hA : A m * 2 ^ m ≤ G m := by
    rcases m with _ | m
    · simpa using A_le_G 0
    · have h1 : A (m + 1) ≤ 2 * G m := by
        rw [A_succ, two_mul]; exact add_le_add (A_le_G m) le_rfl
      calc A (m + 1) * 2 ^ (m + 1) ≤ 2 * G m * 2 ^ (m + 1) := mul_le_mul_left h1 _
        _ = G m * 2 ^ (m + 2) := by ring
        _ ≤ G m * 2 ^ (2 * m + 3) :=
          mul_le_mul_right (pow_le_pow_right₀ (by norm_num) (by omega)) _
        _ = G (m + 1) := (G_succ m).symm
  calc A m * X w m ≤ A m * (6 / G m) := mul_le_mul_right (X_le hw m) _
    _ ≤ 6 * (1 / 2) ^ m := by
      have h := G_pos m
      rw [one_div, inv_pow, ← mul_div_assoc, ← div_eq_mul_inv,
        div_le_div_iff₀ h (by positivity)]
      calc A m * 6 * 2 ^ m = 6 * (A m * 2 ^ m) := by ring
        _ ≤ 6 * G m := mul_le_mul_right hA _

lemma cost_one_lt_top {w : ℕ → ℝ≥0} (hw : ∀ i, w i ≤ 3) : cost A (X w) 1 < ⊤ := by
  have : Summable (fun m => A m * X w m) :=
    NNReal.summable_of_le (AX_le hw) (summable_half.mul_left _)
  exact (ENNReal.tsum_coe_ne_top_iff_summable.2 this).lt_top

lemma cost_X {w : ℕ → ℝ≥0} (hw : ∀ i, w i ≤ 3) (σ : Equiv.Perm ℕ) :
    cost A (X w) σ = cost A (X w) 1 + excess A (B w) σ.symm :=
  cost_eq_add_excess A_mono (summable_B hw) σ

/-! ## Condition (2) fails -/

/-- If `d (i+1) * b i ≥ 1` for all `i`, the products below `1` with at most one per column
have sum at most `2 D + W`, where `W` is the sum of the weights below `1`. -/
theorem sum_small_products_le {w : ℕ → ℝ≥0} (hw : ∀ i, w i ≤ 3)
    (hbig : ∀ i, 1 ≤ G (i + 1) * B w i) (row : ℕ → ℕ) :
    ∑' i, (if A (row i) * X w i < 1 then ((A (row i) * X w i : ℝ≥0) : ℝ≥0∞) else 0)
      ≤ 2 * cost A (X w) 1 + ∑' i, if w i < 1 then (w i : ℝ≥0∞) else 0 := by
  set g : ℕ → ℝ≥0∞ := fun i => ((A i * X w i : ℝ≥0) : ℝ≥0∞) with hg
  have hD : cost A (X w) 1 = ∑' i, g i := rfl
  have key : ∀ i, (if A (row i) * X w i < 1 then ((A (row i) * X w i : ℝ≥0) : ℝ≥0∞) else 0)
      ≤ g i + ((if w i < 1 then (w i : ℝ≥0∞) else 0) + g (i + 1)) := by
    intro i
    split_ifs with h1 h2
    · simp only [hg]
      norm_cast
      rcases le_or_gt (row i) i with h | h
      · exact le_add_right (mul_le_mul_left (A_mono h) _)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h
      · rw [← h, Nat.succ_eq_add_one, A_succ, add_mul, X_eq hw i, mul_add (G i),
          mul_comm (G i) (B w i), B_mul_G, ← X_eq hw i]
        refine add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_left ?_ _))
        rw [← A_succ]; rw [A_succ]; exact le_add_self
      · exfalso
        refine absurd h1 (not_lt.2 (le_trans (hbig i) ?_))
        refine mul_le_mul' ?_ (by rw [X_eq hw i]; exact le_self_add)
        calc G (i + 1) ≤ A (i + 2) := by rw [A_succ (i + 1)]; exact le_add_self
          _ ≤ A (row i) := A_mono (by omega)
    · simp only [hg]
      norm_cast
      rw [zero_add]
      rcases le_or_gt (row i) i with h | h
      · exact le_add_right (mul_le_mul_left (A_mono h) _)
      · exfalso
        refine absurd h1 (not_lt.2 ?_)
        calc (1 : ℝ≥0) ≤ G i * B w i := by rw [mul_comm, B_mul_G]; exact not_lt.1 h2
          _ ≤ A (row i) * X w i := by
            refine mul_le_mul' ?_ (by rw [X_eq hw i]; exact le_self_add)
            calc G i ≤ A (i + 1) := by rw [A_succ]; exact le_add_self
              _ ≤ A (row i) := A_mono h
    all_goals exact zero_le
  refine le_trans (ENNReal.tsum_le_tsum key) ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ← hD, two_mul, add_assoc,
    add_comm (∑' i, if w i < 1 then (w i : ℝ≥0∞) else 0)]
  refine add_le_add le_rfl (add_le_add ?_ le_rfl)
  exact hD ▸ ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1) g

/-- Products tending to `0` with distinct column indices have finite sum,
whatever the row indices are. -/
theorem sum_null_products_ne_top {w : ℕ → ℝ≥0} (hw : ∀ i, w i ≤ 3)
    (hbig : ∀ i, 1 ≤ G (i + 1) * B w i)
    (hW : (∑' i, if w i < 1 then (w i : ℝ≥0∞) else 0) ≠ ⊤)
    (n m : ℕ → ℕ) (hm : Function.Injective m)
    (hlim : Tendsto (fun k => A (n k) * X w (m k)) atTop (𝓝 0)) :
    (∑' k, ((A (n k) * X w (m k) : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.eventually_lt_const one_pos)
  rw [← Summable.sum_add_tsum_nat_add' (k := K) ENNReal.summable]
  refine ENNReal.add_ne_top.2 ⟨(ENNReal.sum_lt_top.2 fun _ _ => ENNReal.coe_lt_top).ne, ?_⟩
  set row : ℕ → ℕ := fun i => n (Function.invFun m i) with hrow
  have hinv : ∀ k, row (m k) = n k := fun k => by
    rw [hrow]; simp only [Function.leftInverse_invFun hm k]
  have hbound := sum_small_products_le hw hbig row
  refine ne_top_of_le_ne_top ?_ (le_trans ?_ hbound)
  · exact ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (by simp) (cost_one_lt_top hw).ne, hW⟩
  · have hinj : Function.Injective (fun k => m (k + K)) :=
      fun a b h => add_left_injective K (hm h)
    refine le_trans (le_of_eq (tsum_congr fun k => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj _)
    rw [hinv, ite_eq_left (hK _ (by omega))]

lemma not_hasDivergentNullProducts {w : ℕ → ℝ≥0} (hw : ∀ i, w i ≤ 3)
    (hbig : ∀ i, 1 ≤ G (i + 1) * B w i)
    (hW : (∑' i, if w i < 1 then (w i : ℝ≥0∞) else 0) ≠ ⊤) :
    ¬ HasDivergentNullProducts A (X w) := by
  rintro ⟨n, m, -, hm, hlim, hdiv⟩
  exact sum_null_products_ne_top hw hbig hW n m hm.injective hlim hdiv

/-! ## Finite cycles -/

lemma minimalPeriod_pos_of_preserves (τ : Equiv.Perm ℕ) (n i : ℕ) (hi : i < n)
    (h : ∀ m < n, τ m < n) : 0 < Function.minimalPeriod τ i := by
  have hmem : ∀ k, (τ^[k]) i < n := by
    intro k
    induction k with
    | zero => exact hi
    | succ k ih => rw [Function.iterate_succ_apply']; exact h _ ih
  obtain ⟨k, -, l, -, hkl, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (n + 1)) (t := range n) (by simp) (f := fun k => (τ^[k]) i)
    (fun k _ => mem_range.2 (hmem k))
  have key : ∀ k l, k < l → (τ^[k]) i = (τ^[l]) i → 0 < Function.minimalPeriod τ i := by
    intro k l hkl heq
    refine Function.IsPeriodicPt.minimalPeriod_pos (n := l - k) (by omega) ?_
    have : (τ^[k]) ((τ^[l - k]) i) = (τ^[k]) i := by
      rw [← Function.iterate_add_apply, show k + (l - k) = l by omega, heq]
    exact τ.injective.iterate k this
  rcases lt_or_gt_of_ne hkl with h' | h'
  · exact key _ _ h' heq
  · exact key _ _ h' heq.symm

lemma minimalPeriod_symm (σ : Equiv.Perm ℕ) (i : ℕ) :
    Function.minimalPeriod σ.symm i = Function.minimalPeriod σ i := by
  refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  have h1 : Function.LeftInverse (σ.symm^[n]) (σ^[n]) :=
    Function.LeftInverse.iterate σ.symm_apply_apply n
  have h2 : Function.LeftInverse (σ^[n]) (σ.symm^[n]) :=
    Function.LeftInverse.iterate σ.apply_symm_apply n
  constructor
  · intro h
    have := h2 i
    rw [show (σ.symm^[n]) i = i from h] at this
    exact this
  · intro h
    have := h1 i
    rw [show (σ^[n]) i = i from h] at this
    exact this

/-- If weights `≥ 1` occur arbitrarily far out, every permutation of finite cost has only
finite cycles. -/
lemma finite_cycles_of_cost_lt_top {w : ℕ → ℝ≥0} (hw : ∀ i, w i ≤ 3)
    (hinf : ∀ N, ∃ i, N ≤ i ∧ 1 ≤ w i) (σ : Equiv.Perm ℕ) (hσ : cost A (X w) σ < ⊤) (i : ℕ) :
    0 < Function.minimalPeriod σ i := by
  rw [← minimalPeriod_symm]
  set τ := σ.symm
  have hE : excess A (B w) τ ≠ ⊤ := by
    rw [cost_X hw] at hσ
    exact (ENNReal.add_lt_top.1 hσ).2.ne
  have hfin := ENNReal.finite_const_le_of_tsum_ne_top
    (a := fun i => ((B w i * head A τ i : ℝ≥0) : ℝ≥0∞)) hE (ε := 1) one_ne_zero
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨j, hj, hwj⟩ := hinf (max (M + 1) (i + 1))
  have hpres : ∀ m < j + 1, τ m < j + 1 := by
    intro m hm
    by_contra h
    have h1 : G j ≤ head A τ j := by
      rw [← A_sub]
      exact le_trans (tsub_le_tsub_right (A_mono (by omega : j + 1 ≤ τ m)) _)
        (le_head A_mono τ (by omega))
    have h2 : (1 : ℝ≥0∞) ≤ ((B w j * head A τ j : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
      calc (1 : ℝ≥0) ≤ B w j * G j := by rwa [B_mul_G]
        _ ≤ _ := mul_le_mul_right h1 _
    have := hM h2
    omega
  exact minimalPeriod_pos_of_preserves τ (j + 1) i (by omega) hpres

/-! ## Construction I: swaps and one three-cycle -/

/-- Weights of the first construction. -/
noncomputable def w3 (i : ℕ) : ℝ≥0 :=
  if i < 2 then 1 else if i % 4 = 3 then 3 / 2 * (1 / 2) ^ (i / 4 + 1) else 3

/-- The column sequence of the first construction. -/
noncomputable abbrev x3 : ℕ → ℝ≥0 := X w3

lemma w3_pos (i : ℕ) : 0 < w3 i := by unfold w3; split_ifs <;> positivity

lemma w3_mod {i : ℕ} (h : i % 4 = 3) : w3 i = 3 / 2 * (1 / 2) ^ (i / 4 + 1) := by
  rw [w3, ite_eq_right (by omega), ite_eq_left h]

lemma w3_mod_lt_one {i : ℕ} (h : i % 4 = 3) : w3 i < 1 := by
  rw [w3_mod h]
  calc (3 / 2 * (1 / 2) ^ (i / 4 + 1) : ℝ≥0) ≤ 3 / 2 * (1 / 2) ^ 1 := by
        refine mul_le_mul_right (pow_le_pow_of_le_one zero_le ?_ (by omega)) _
        rw [one_div]; exact inv_le_one_of_one_le₀ one_le_two
    _ < 1 := by rw [← NNReal.coe_lt_coe]; push_cast; norm_num

lemma w3_le (i : ℕ) : w3 i ≤ 3 := by
  by_cases h : i % 4 = 3
  · exact (w3_mod_lt_one h).le.trans (by norm_num)
  · unfold w3; split_ifs <;> norm_num

lemma w3_three {i : ℕ} (h2 : 2 ≤ i) (h : i % 4 ≠ 3) : w3 i = 3 := by
  rw [w3, ite_eq_right (by omega), ite_eq_right h]

lemma w3_big (i : ℕ) : 8 ≤ G (i + 1) * B w3 i := by
  have h : G (i + 1) * B w3 i = 2 ^ (2 * i + 3) * w3 i := by
    rw [G_succ, mul_right_comm, mul_comm (G i), B_mul_G, mul_comm]
  rw [h]
  by_cases hm : i % 4 = 3
  · obtain ⟨k, rfl⟩ : ∃ k, i = 4 * k + 3 := ⟨i / 4, by omega⟩
    rw [w3_mod hm, show (4 * k + 3) / 4 = k by omega, one_div, inv_pow, mul_left_comm,
      ← div_eq_mul_inv]
    have h1 : (2 : ℝ≥0) ^ (2 * (4 * k + 3) + 3) = 2 ^ (k + 1) * 2 ^ (7 * k + 8) := by
      rw [← pow_add]; ring_nf
    rw [h1, mul_div_cancel_left₀ _ (by positivity)]
    have h2 : (2 : ℝ≥0) ^ 8 ≤ 2 ^ (7 * k + 8) := pow_le_pow_right₀ one_le_two (by omega)
    calc (8 : ℝ≥0) ≤ 3 / 2 * 2 ^ 8 := by
          rw [← NNReal.coe_le_coe]; push_cast; norm_num
      _ ≤ _ := mul_le_mul_right h2 _
  · have h3 : (2 : ℝ≥0) ^ 3 ≤ 2 ^ (2 * i + 3) := pow_le_pow_right₀ one_le_two (by omega)
    have h4 : (1 : ℝ≥0) ≤ w3 i := by unfold w3; split_ifs <;> norm_num
    calc (8 : ℝ≥0) = 2 ^ 3 * 1 := by norm_num
      _ ≤ _ := mul_le_mul' h3 h4

/-- The weights below `1` are `3/2 * 2^(-k)`, `k ≥ 1`, with total `3/2`. -/
lemma tsum_w3_small : (∑' i, if w3 i < 1 then (w3 i : ℝ≥0∞) else 0) ≤ 3 / 2 := by
  have h1 : ∀ i, (if w3 i < 1 then (w3 i : ℝ≥0∞) else 0)
      = if i % 4 = 3 then (w3 i : ℝ≥0∞) else 0 := by
    intro i
    by_cases h : i % 4 = 3
    · rw [ite_eq_left h, ite_eq_left (w3_mod_lt_one h)]
    · rw [ite_eq_right h, ite_eq_right (not_lt.2 ?_)]
      unfold w3; split_ifs <;> norm_num
  have hinj : Function.Injective (fun k : ℕ => 4 * k + 3) := fun a b h => by simpa using h
  rw [tsum_congr h1, ← hinj.tsum_eq]
  · have h2 : ∀ k : ℕ, (if (4 * k + 3) % 4 = 3 then (w3 (4 * k + 3) : ℝ≥0∞) else 0)
        = ((3 / 4 * (1 / 2) ^ k : ℝ≥0) : ℝ≥0∞) := by
      intro k
      rw [ite_eq_left (by omega), w3_mod (by omega), show (4 * k + 3) / 4 = k by omega]
      congr 1
      rw [← NNReal.coe_inj]; push_cast; ring
    rw [tsum_congr h2, ← ENNReal.coe_tsum (summable_half.mul_left _), tsum_mul_left, tsum_half]
    have : (3 / 4 * 2 : ℝ≥0) = 3 / 2 := by
      rw [← NNReal.coe_inj]; push_cast; norm_num
    rw [this, ENNReal.coe_div two_ne_zero]
    simp
  · intro i hi
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
    exact ⟨i / 4, by dsimp only; omega⟩

/-- Blocks `{0,1,2}`, `{3,4}`, `{5,6}`, … -/
def L3 (k : ℕ) : ℕ := if k = 0 then 3 else 2

lemma L3_pos (k : ℕ) : 0 < L3 k := by unfold L3; split <;> norm_num

lemma start_L3 (j : ℕ) : start L3 (j + 1) = 2 * j + 3 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [start_succ, ih, L3, ite_eq_right (by omega)]; omega

/-- First block acts by `f0`; block `j + 1` swaps its two points iff `j ∈ S`. -/
noncomputable def perm3 (S : ℕ → Prop) [DecidablePred S] (p0 : Equiv.Perm (Fin 3)) :
    Equiv.Perm ℕ :=
  glue L3 L3_pos fun k => match k with
    | 0 => p0
    | j + 1 => if S j then rotPerm (L3 (j + 1)) 1 (by simp [L3]) else 1

lemma excess_perm3 (S : ℕ → Prop) [DecidablePred S] (p0 : Equiv.Perm (Fin 3)) (f0 : ℕ → ℕ)
    (hp : ∀ t : Fin 3, (p0 t).val = f0 t.val) :
    excess A (B w3) (perm3 S p0) = (blockExcess A (B w3) 0 3 f0 : ℝ≥0∞)
      + ∑' j, if S j then (w3 (2 * j + 3) : ℝ≥0∞) else 0 := by
  rw [perm3, excess_glue A (B w3) L3 L3_pos _
    (fun k => match k with
      | 0 => f0
      | j + 1 => if S j then rot 1 else id)]
  · rw [tsum_eq_zero_add' ENNReal.summable]
    congr 1
    refine tsum_congr fun j => ?_
    have h2 : L3 (j + 1) = 2 := ite_eq_right (by omega)
    rw [h2, start_L3]
    change ((blockExcess A (B w3) (2 * j + 3) 2 (if S j then rot 1 else id) : ℝ≥0) : ℝ≥0∞) = _
    split_ifs with h
    · rw [blockExcess_rot A_mono _ _ _ one_lt_two, sum_range_one, add_zero, A_sub, B_mul_G]
    · rw [blockExcess_id, ENNReal.coe_zero]
  · intro k t
    cases k with
    | zero => exact hp t
    | succ j =>
      by_cases h : S j <;> simp only [h, ite_true, ite_false] <;> rfl

lemma perm3_involutive (S : ℕ → Prop) [DecidablePred S] (p0 : Equiv.Perm (Fin 3))
    (i : ℕ) (hi : (i < 3 → ∀ t, p0 (p0 t) = t)) : perm3 S p0 (perm3 S p0 i) = i := by
  obtain ⟨⟨k, t⟩, rfl⟩ := (blockEquiv L3 L3_pos).surjective i
  rw [blockEquiv_apply] at hi ⊢
  refine glue_involutive L3 L3_pos _ k (fun u => ?_) t
  cases k with
  | zero =>
    refine hi ?_ u
    have : start L3 0 = 0 := rfl
    have h3 : L3 0 = 3 := rfl
    have := t.isLt
    dsimp only
    omega
  | succ j =>
    dsimp only
    split_ifs with h
    · apply Fin.ext
      have hu : u.val < 2 := lt_of_lt_of_eq u.isLt (ite_eq_right (Nat.succ_ne_zero j))
      rw [rotPerm_val, rotPerm_val]
      unfold rot; split_ifs <;> omega
    · rfl

/-- The adjacent swap inside the first block. -/
noncomputable def swap3 : Equiv.Perm (Fin 3) := rotPerm 3 1 (by norm_num)

/-- The three-cycle `0 ↦ 1 ↦ 2 ↦ 0`. -/
noncomputable def cyc3 : Equiv.Perm (Fin 3) := rotPerm 3 2 (by norm_num)

lemma G_zero : G 0 = 2 := by simp [G, dN]

lemma G_one : G 1 = 16 := by norm_num [G, dN]

lemma blockExcess_swap3 : blockExcess A (B w3) 0 3 (rot 1) = 1 := by
  rw [blockExcess_rot A_mono _ _ _ (by norm_num), sum_range_one, add_zero, A_sub, B_mul_G]
  simp [w3]

lemma blockExcess_cyc3 : blockExcess A (B w3) 0 3 (rot 2) = 17 / 8 := by
  have h2 : A 2 - A 0 = 18 := by
    have h : A 2 = 18 + A 0 := by
      rw [A_succ 1, A_succ 0, G_zero, G_one]; ring
    rw [h, add_tsub_cancel_right]
  rw [blockExcess_rot A_mono _ _ _ (by norm_num), sum_range_succ, sum_range_one]
  simp only [zero_add]
  rw [A_sub, B_mul_G, h2]
  simp only [B, w3, G_one, ite_eq_left (by norm_num : (0 : ℕ) < 2),
    ite_eq_left (by norm_num : (1 : ℕ) < 2)]
  rw [← NNReal.coe_inj]; push_cast; norm_num

/-- Binary expansion of the excesses carried by the cuts `3, 7, 11, …`. -/
lemma binary (r : ℝ≥0) (hr : r ≤ 3 / 2) :
    ∃ S : ℕ → Prop, ∃ _ : DecidablePred S, (∀ j, S j → j % 2 = 0) ∧
      ∑' j, (if S j then (w3 (2 * j + 3) : ℝ≥0∞) else 0) = r := by
  obtain ⟨k, hk, hsum⟩ := digits (fun n => 3 / 2 * (1 / 2) ^ n) (fun _ => 1)
    (fun n => by positivity)
    (fun n => by rw [← NNReal.coe_inj]; push_cast; ring)
    (by
      have := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := 1 / 2) (by rw [one_div]; exact inv_lt_one_of_one_lt₀ one_lt_two)).const_mul (3 / 2)
      simpa using this) r (by simpa using hr)
  refine ⟨fun j => j % 2 = 0 ∧ k (j / 2) = 1, inferInstance, fun j h => h.1, ?_⟩
  have hinj : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by simpa using h
  rw [← hinj.tsum_eq]
  · rw [← hsum]
    refine tsum_congr fun n => ?_
    have h1 : k n = 0 ∨ k n = 1 := by have := hk n; omega
    have h2 : w3 (2 * (2 * n) + 3) = 3 / 2 * (1 / 2) ^ (n + 1) := by
      rw [w3_mod (by omega), show (2 * (2 * n) + 3) / 4 = n by omega]
    rcases h1 with h1 | h1 <;> simp [h1, h2]
  · intro j hj
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
    exact ⟨j / 2, by dsimp only; omega⟩

lemma tsum_odd_block (q : ℕ → Prop) [DecidablePred q] :
    ∑' j, (if j % 2 = 1 ∧ q (j / 2) then (w3 (2 * j + 3) : ℝ≥0∞) else 0)
      = ∑' n, if q n then 3 else 0 := by
  have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b h => by simpa using h
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun n => ?_
    have h1 : (2 * n + 1) % 2 = 1 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    have h3 : w3 (2 * (2 * n + 1) + 3) = 3 := w3_three (by omega) (by omega)
    simp [h1, h2, h3]
  · intro j hj
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
    exact ⟨j / 2, by dsimp only; omega⟩

lemma tsum_three_lt (q : ℕ) : ∑' n, (if n < q then (3 : ℝ≥0∞) else 0) = 3 * q := by
  rw [tsum_eq_sum (s := range q)]
  · rw [sum_congr rfl (fun n hn => ite_eq_left (mem_range.1 hn))]
    simp [mul_comm]
  · intro n hn; exact ite_eq_right (by simpa using hn)

/-- Binary choices plus `q` further swaps plus any choice on the first block. -/
lemma excess_perm3_split (p0 : Equiv.Perm (Fin 3)) (f0 : ℕ → ℕ)
    (hp : ∀ t : Fin 3, (p0 t).val = f0 t.val) (S : ℕ → Prop) [DecidablePred S]
    (hS : ∀ j, S j → j % 2 = 0) (q : ℕ → Prop) [DecidablePred q] :
    excess A (B w3) (perm3 (fun j => S j ∨ (j % 2 = 1 ∧ q (j / 2))) p0)
      = (blockExcess A (B w3) 0 3 f0 : ℝ≥0∞)
        + (∑' j, if S j then (w3 (2 * j + 3) : ℝ≥0∞) else 0) + ∑' n, if q n then 3 else 0 := by
  rw [excess_perm3 _ _ f0 hp, add_assoc, ← tsum_odd_block q, ← ENNReal.tsum_add]
  congr 1
  refine tsum_congr fun j => ?_
  by_cases h : S j
  · have := hS j h
    simp [h, this]
  · simp [h]

/-- The permutations used for the ray: an involution, or the three-cycle on `{0,1,2}`
together with disjoint swaps beyond it. -/
def SwapsAndOneThreeCycle (τ : Equiv.Perm ℕ) : Prop :=
  Function.Involutive τ ∨
    (τ 0 = 1 ∧ τ 1 = 2 ∧ τ 2 = 0 ∧ ∀ i, 3 ≤ i → τ (τ i) = i)

lemma involutive_perm3 (S : ℕ → Prop) [DecidablePred S] (p0 : Equiv.Perm (Fin 3))
    (h : ∀ t, p0 (p0 t) = t) : Function.Involutive (perm3 S p0) :=
  fun i => perm3_involutive S p0 i fun _ => h

lemma id_val (t : Fin 3) : ((1 : Equiv.Perm (Fin 3)) t).val = id t.val := rfl

lemma swap3_val (t : Fin 3) : (swap3 t).val = rot 1 t.val := rfl

lemma cyc3_val (t : Fin 3) : (cyc3 t).val = rot 2 t.val := rfl

lemma swap3_invol : ∀ t, swap3 (swap3 t) = t := by
  intro t
  apply Fin.ext
  show rot 1 (rot 1 t.val) = t.val
  unfold rot; split_ifs <;> omega

lemma perm3_low (S : ℕ → Prop) [DecidablePred S] (p0 : Equiv.Perm (Fin 3)) (t : Fin 3) :
    perm3 S p0 t.val = (p0 t).val := by
  have h := glue_apply L3 L3_pos (fun k => match k with
    | 0 => p0
    | j + 1 => if S j then rotPerm (L3 (j + 1)) 1 (by simp [L3]) else 1) 0 t
  have h0 : start L3 0 = 0 := rfl
  have e : start L3 0 + t.val = t.val := Nat.zero_add _
  rw [e] at h
  exact h.trans (Nat.zero_add _)

/-- Excesses in `[0, 5/2]` are attained by involutions. -/
lemma involution_low (t : ℝ≥0) (ht : t ≤ 5 / 2) :
    ∃ τ : Equiv.Perm ℕ, Function.Involutive τ ∧ excess A (B w3) τ = t := by
  by_cases h : t ≤ 3 / 2
  · obtain ⟨S, _, -, hsum⟩ := binary t h
    refine ⟨perm3 S 1, involutive_perm3 _ _ (fun _ => rfl), ?_⟩
    rw [excess_perm3 _ _ id id_val, blockExcess_id, ENNReal.coe_zero, zero_add, hsum]
  · have h1 : (1 : ℝ≥0) ≤ t := le_trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
      (not_le.1 h).le
    have h2 : t - 1 ≤ 3 / 2 := by
      rw [tsub_le_iff_left]
      exact ht.trans_eq (by rw [← NNReal.coe_inj]; push_cast; norm_num)
    obtain ⟨S, _, -, hsum⟩ := binary _ h2
    refine ⟨perm3 S swap3, involutive_perm3 _ _ swap3_invol, ?_⟩
    rw [excess_perm3 _ _ _ swap3_val, blockExcess_swap3, hsum, ← ENNReal.coe_add,
      add_tsub_cancel_of_le h1]

lemma ray3 (e : ℝ≥0∞) : ∃ τ, SwapsAndOneThreeCycle τ ∧ excess A (B w3) τ = e := by
  induction e using ENNReal.recTopCoe with
  | top =>
    refine ⟨perm3 (fun j => j % 2 = 1) 1, Or.inl (involutive_perm3 _ _ fun _ => rfl), ?_⟩
    rw [excess_perm3 _ _ id id_val, blockExcess_id, ENNReal.coe_zero, zero_add, eq_top_iff]
    have h := tsum_odd_block (fun _ => True)
    simp only [and_true, ite_true] at h
    rw [h, ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)]
  | coe t =>
    set q := ⌊t / 3⌋₊ with hq
    have h3 : (0 : ℝ≥0) < 3 := by norm_num
    have hq1 : (3 : ℝ≥0) * q ≤ t := by
      have := Nat.floor_le (a := t / 3) zero_le
      rw [← hq, le_div_iff₀ h3, mul_comm] at this
      exact this
    have hq2 : t < 3 * q + 3 := by
      have := Nat.lt_floor_add_one (t / 3)
      rw [← hq, div_lt_iff₀ h3] at this
      calc t < (q + 1) * 3 := this
        _ = _ := by ring
    obtain ⟨r, hr⟩ : ∃ r, t = 3 * q + r := ⟨t - 3 * q, (add_tsub_cancel_of_le hq1).symm⟩
    have hr3 : r < 3 := by rw [hr] at hq2; exact lt_of_add_lt_add_left hq2
    have main : ∀ (p0 : Equiv.Perm (Fin 3)) (f0 : ℕ → ℕ), (∀ t : Fin 3, (p0 t).val = f0 t.val) →
        ∀ c s : ℝ≥0, blockExcess A (B w3) 0 3 f0 = c → r = c + s → s ≤ 3 / 2 →
        ∃ S : ℕ → Prop, ∃ _ : DecidablePred S, excess A (B w3) (perm3 S p0) = t := by
      intro p0 f0 hp c s hc hrs hs
      obtain ⟨S, _, hS, hsum⟩ := binary s hs
      refine ⟨fun j => S j ∨ (j % 2 = 1 ∧ j / 2 < q), inferInstance, ?_⟩
      rw [excess_perm3_split p0 f0 hp S hS (fun n => n < q), hc, hsum, tsum_three_lt, hr, hrs]
      push_cast
      ring
    have num : ∀ u v : ℝ≥0, (u : ℝ) = v → u = v := fun _ _ h => NNReal.coe_injective h
    by_cases h1 : r ≤ 3 / 2
    · obtain ⟨S, _, h⟩ := main 1 id id_val 0 r (blockExcess_id _ _ _ _) (zero_add r).symm h1
      exact ⟨_, Or.inl (involutive_perm3 _ _ fun _ => rfl), h⟩
    have h1' : (3 / 2 : ℝ) < r := by
      have := NNReal.coe_lt_coe.2 (not_le.1 h1); push_cast at this; exact this
    have hr3' : (r : ℝ) < 3 := by exact_mod_cast hr3
    by_cases h2 : r ≤ 5 / 2
    · have h2' : (r : ℝ) ≤ 5 / 2 := by
        have := NNReal.coe_le_coe.2 h2; push_cast at this; exact this
      have hle : (1 : ℝ≥0) ≤ r := by rw [← NNReal.coe_le_coe]; push_cast; linarith
      obtain ⟨S, _, h⟩ := main swap3 _ swap3_val 1 (r - 1) blockExcess_swap3
        (add_tsub_cancel_of_le hle).symm (by
          rw [← NNReal.coe_le_coe, NNReal.coe_sub hle]; push_cast; linarith)
      exact ⟨_, Or.inl (involutive_perm3 _ _ swap3_invol), h⟩
    · have h2' : (5 / 2 : ℝ) < r := by
        have := NNReal.coe_lt_coe.2 (not_le.1 h2); push_cast at this; exact this
      have hle : (17 / 8 : ℝ≥0) ≤ r := by rw [← NNReal.coe_le_coe]; push_cast; linarith
      obtain ⟨S, _, h⟩ := main cyc3 _ cyc3_val (17 / 8) (r - 17 / 8) blockExcess_cyc3
        (add_tsub_cancel_of_le hle).symm (by
          rw [← NNReal.coe_le_coe, NNReal.coe_sub hle]; push_cast; linarith)
      refine ⟨_, Or.inr ⟨perm3_low S cyc3 0, perm3_low S cyc3 1, perm3_low S cyc3 2,
        fun i hi => perm3_involutive _ _ i fun h => absurd h (by omega)⟩, h⟩

/-- An involution of excess below `3` has excess at most `5/2`. -/
lemma involution_bound (τ : Equiv.Perm ℕ) (hτ : Function.Involutive τ)
    (h3 : excess A (B w3) τ < 3) : excess A (B w3) τ ≤ 5 / 2 := by
  have hadj : ∀ i, τ i ≤ i + 1 := by
    intro i
    by_contra h
    have h2 : (8 : ℝ≥0) ≤ B w3 i * (A (i + 2) - A i) := by
      have h3 : G (i + 1) ≤ A (i + 2) - A i := by
        rw [A_succ (i + 1), A_succ i, add_assoc, add_tsub_cancel_left]
        exact le_add_self
      calc (8 : ℝ≥0) ≤ G (i + 1) * B w3 i := w3_big i
        _ ≤ (A (i + 2) - A i) * B w3 i := mul_le_mul_left h3 _
        _ = _ := mul_comm _ _
    have h1 := le_trans (ENNReal.coe_le_coe.2 h2) (jump_le A_mono (B w3) τ (i := i) (by omega))
    have h4 : (3 : ℝ≥0∞) ≤ ((8 : ℝ≥0) : ℝ≥0∞) := by
      rw [show (3 : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) by simp, ENNReal.coe_le_coe]
      norm_num
    exact absurd (lt_of_le_of_lt h1 h3) (not_lt.2 h4)
  have hcross : ∀ i, τ i = i + 1 → (w3 i : ℝ≥0∞) ≤ excess A (B w3) τ := by
    intro i hi
    have h := cross_le A_mono (B w3) τ (i := i) (m := i) le_rfl (by omega)
    rwa [A_sub, B_mul_G] at h
  have hterm : ∀ i, B w3 i * head A τ i = if τ i = i + 1 then w3 i else 0 := by
    intro i
    rw [adjacent_involution_term A (B w3) τ hτ hadj, A_sub, B_mul_G]
  have hsmall : ∀ i, τ i = i + 1 → i < 2 ∨ i % 4 = 3 := by
    intro i hi
    by_contra h
    push Not at h
    have h1 := hcross i hi
    rw [w3_three h.1 h.2] at h1
    exact absurd (lt_of_le_of_lt h1 h3) (lt_irrefl _)
  have hE : excess A (B w3) τ = ∑' i, if τ i = i + 1 then (w3 i : ℝ≥0∞) else 0 := by
    refine tsum_congr fun i => ?_
    rw [hterm]; split_ifs <;> simp
  have h01 : ¬ (τ 0 = 1 ∧ τ 1 = 2) := by
    rintro ⟨h0, h1⟩
    have := hτ 0
    rw [h0, h1] at this
    omega
  rw [hE]
  have key : ∀ i, (if τ i = i + 1 then (w3 i : ℝ≥0∞) else 0)
      ≤ (if i < 2 ∧ τ i = i + 1 then 1 else 0) + if w3 i < 1 then (w3 i : ℝ≥0∞) else 0 := by
    intro i
    by_cases h : τ i = i + 1
    · rcases hsmall i h with h' | h'
      · have : w3 i = 1 := ite_eq_left h'
        simp [h, h', this]
      · simp [h, w3_mod_lt_one h']
    · simp [h]
  refine le_trans (ENNReal.tsum_le_tsum key) ?_
  rw [ENNReal.tsum_add]
  have h1 : ∑' i, (if i < 2 ∧ τ i = i + 1 then (1 : ℝ≥0∞) else 0) ≤ 1 := by
    rw [tsum_eq_sum (s := range 2), sum_range_succ, sum_range_one]
    · by_cases h0 : τ 0 = 1
      · have h1 : τ 1 ≠ 2 := fun h => h01 ⟨h0, h⟩
        simp [h0, h1]
      · simp [h0]
        split_ifs <;> simp
    · intro i hi
      exact ite_eq_right fun h => hi (mem_range.2 h.1)
  refine le_trans (add_le_add h1 tsum_w3_small) (le_of_eq ?_)
  have h : (1 : ℝ≥0) + 3 / 2 = 5 / 2 := by rw [← NNReal.coe_inj]; push_cast; norm_num
  have h' := congrArg (fun u : ℝ≥0 => (u : ℝ≥0∞)) h
  simpa [ENNReal.coe_add, ENNReal.coe_div] using h'

lemma cost_swap23 : cost A x3 (Equiv.swap 2 3) = cost A x3 1 + 3 := by
  have hp := isStrictPair w3_pos w3_le
  rw [cost_swap A_mono hp.2.2.2.1.antitone (by norm_num : 2 < 3), A_sub]
  have h : x3 2 - x3 3 = B w3 2 := by
    change X w3 2 - X w3 3 = _
    rw [X_eq w3_le 2, add_tsub_cancel_right]
  rw [h, mul_comm, B_mul_G, w3_three le_rfl (by omega)]
  norm_num

/-- The sums given by involutions, up to `D + 3`. -/
theorem three_cycle_involution_values (v : ℝ≥0∞) :
    ((∃ σ : Equiv.Perm ℕ, Function.Involutive σ ∧ cost A x3 σ = v) ∧ v ≤ cost A x3 1 + 3) ↔
      (cost A x3 1 ≤ v ∧ v ≤ cost A x3 1 + 5 / 2) ∨ v = cost A x3 1 + 3 := by
  set D := cost A x3 1 with hD
  have hDtop : D ≠ ⊤ := (cost_one_lt_top w3_le).ne
  have h52 : (5 / 2 : ℝ≥0∞) = ((5 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div two_ne_zero]; simp
  have h523 : (5 / 2 : ℝ≥0∞) ≤ 3 := by
    rw [h52, show (3 : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) by simp, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe]
    push_cast; norm_num
  have hsymm : ∀ σ : Equiv.Perm ℕ, Function.Involutive σ → σ.symm = σ := fun σ h =>
    Equiv.ext fun i => (Equiv.symm_apply_eq σ).2 (h i).symm
  constructor
  · rintro ⟨⟨σ, hσ, rfl⟩, h3⟩
    rcases eq_or_lt_of_le h3 with h3 | h3
    · exact Or.inr h3
    refine Or.inl ?_
    rw [show cost A x3 σ = D + excess A (B w3) σ.symm from cost_X w3_le σ, hsymm σ hσ] at h3 ⊢
    exact ⟨le_self_add, add_le_add le_rfl
      (involution_bound σ hσ ((ENNReal.add_lt_add_iff_left hDtop).1 h3))⟩
  · rintro (⟨h1, h2⟩ | rfl)
    · obtain ⟨e, rfl⟩ := exists_add_of_le h1
      have he := (ENNReal.add_le_add_iff_left hDtop).1 h2
      refine ⟨?_, add_le_add le_rfl (he.trans h523)⟩
      rw [h52] at he
      have hetop : e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top he
      lift e to ℝ≥0 using hetop
      obtain ⟨τ, hτ, hE⟩ := involution_low e (ENNReal.coe_le_coe.1 he)
      refine ⟨τ, hτ, ?_⟩
      rw [show cost A x3 τ = D + excess A (B w3) τ.symm from cost_X w3_le τ, hsymm τ hτ, hE]
    · refine ⟨⟨Equiv.swap 2 3, fun i => Equiv.swap_apply_self 2 3 i, ?_⟩, le_rfl⟩
      exact cost_swap23

lemma w3_inf (N : ℕ) : ∃ i, N ≤ i ∧ 1 ≤ w3 i :=
  ⟨4 * N + 4, by omega, by rw [w3_three (by omega) (by omega)]; norm_num⟩

/-- **Construction I.** A full ray, condition (2) fails, at most one three-cycle in addition
to disjoint swaps suffices for every value, but involutions miss `(D + 5/2, D + 3)`. -/
theorem three_cycle_construction :
    IsStrictPair A x3 ∧ cost A x3 1 < ⊤ ∧ ¬ HasDivergentNullProducts A x3 ∧
    (∀ σ : Equiv.Perm ℕ, cost A x3 1 ≤ cost A x3 σ) ∧
    (∀ t : ℝ≥0∞, cost A x3 1 ≤ t → ∃ σ : Equiv.Perm ℕ, SwapsAndOneThreeCycle σ.symm ∧
      cost A x3 σ = t ∧ ∀ i, 0 < Function.minimalPeriod σ i) ∧
    (∀ σ : Equiv.Perm ℕ, Function.Involutive σ →
      cost A x3 σ ∉ Set.Ioo (cost A x3 1 + 5 / 2) (cost A x3 1 + 3)) := by
  have hp := isStrictPair w3_pos w3_le
  refine ⟨hp, cost_one_lt_top w3_le,
    not_hasDivergentNullProducts w3_le (fun i => le_trans (by norm_num) (w3_big i))
      (ne_top_of_le_ne_top (ENNReal.div_ne_top (by simp) (by simp)) tsum_w3_small),
    fun σ => ?_, fun t ht => ?_, fun σ hσ h => ?_⟩
  · rw [show cost A x3 σ = _ from cost_X w3_le σ]; exact le_self_add
  · obtain ⟨e, rfl⟩ := exists_add_of_le ht
    obtain ⟨τ, hτ, hE⟩ := ray3 e
    have hc : cost A x3 τ.symm = cost A x3 1 + e := by
      rw [show cost A x3 τ.symm = _ from cost_X w3_le τ.symm, Equiv.symm_symm, hE]
    refine ⟨τ.symm, by rwa [Equiv.symm_symm], hc, fun i => ?_⟩
    by_cases htop : e = ⊤
    · have hτ3 : ∀ i, (τ^[2]) i = i ∨ (τ^[3]) i = i := by
        intro i
        rcases hτ with h | ⟨h0, h1, h2, h⟩
        · exact Or.inl (h i)
        rcases i with _ | _ | _ | i
        · exact Or.inr (by simp [h0, h1, h2])
        · exact Or.inr (by simp [h0, h1, h2])
        · exact Or.inr (by simp [h0, h1, h2])
        · exact Or.inl (h _ (by omega))
      rw [minimalPeriod_symm]
      rcases hτ3 i with h | h
      · exact Function.IsPeriodicPt.minimalPeriod_pos (n := 2) (by norm_num) h
      · exact Function.IsPeriodicPt.minimalPeriod_pos (n := 3) (by norm_num) h
    · exact finite_cycles_of_cost_lt_top w3_le w3_inf _
        (hc ▸ ENNReal.add_lt_top.2 ⟨cost_one_lt_top w3_le, Ne.lt_top htop⟩) i
  · have h3 : cost A x3 σ ≤ cost A x3 1 + 3 := h.2.le
    rcases (three_cycle_involution_values _).1 ⟨⟨σ, hσ, rfl⟩, h3⟩ with h' | h'
    · exact absurd h.1 (not_lt.2 h'.2)
    · exact absurd h.2 (by rw [h']; exact lt_irrefl _)

/-- The rotation with binary excess `5/8` gives `D + 11/4`, which no involution gives. -/
theorem three_cycle_eleven_quarters :
    (∃ σ : Equiv.Perm ℕ, cost A x3 σ = cost A x3 1 + 11 / 4) ∧
      ∀ σ : Equiv.Perm ℕ, Function.Involutive σ → cost A x3 σ ≠ cost A x3 1 + 11 / 4 := by
  have h114 : (11 / 4 : ℝ≥0∞) = ((11 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; simp
  have h52 : (5 / 2 : ℝ≥0∞) = ((5 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div two_ne_zero]; simp
  refine ⟨?_, fun σ hσ h => ?_⟩
  · obtain ⟨σ, -, h, -⟩ := three_cycle_construction.2.2.2.2.1 (cost A x3 1 + 11 / 4) le_self_add
    exact ⟨σ, h⟩
  · refine three_cycle_construction.2.2.2.2.2 σ hσ ?_
    rw [h]
    have hD := (cost_one_lt_top w3_le).ne
    refine ⟨(ENNReal.add_lt_add_iff_left hD).2 ?_, (ENNReal.add_lt_add_iff_left hD).2 ?_⟩
    · rw [h52, h114, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]; push_cast; norm_num
    · rw [h114, show (3 : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) by simp, ENNReal.coe_lt_coe,
        ← NNReal.coe_lt_coe]
      push_cast; norm_num

/-- Orientation check: the two three-cycles on the first block cost `17/8` and `10`. -/
theorem three_cycle_orientations :
    blockExcess A (B w3) 0 3 (rot 2) = 17 / 8 ∧
      blockExcess A (B w3) 0 3 (fun u => if u = 0 then 2 else if u < 3 then u - 1 else u) = 10 := by
  refine ⟨blockExcess_cyc3, ?_⟩
  have a0 : A 0 = 1 := by simp [A, aN]
  have a1 : A 1 = 3 := by rw [A_succ 0, a0, G_zero]; norm_num
  have a2 : A 2 = 19 := by rw [A_succ 1, a1, G_one]; norm_num
  have h1 : (19 : ℝ≥0) - 1 = 18 := tsub_eq_of_eq_add (by norm_num)
  have h2 : (19 + 1 : ℝ≥0) - (1 + 3) = 16 := tsub_eq_of_eq_add (by norm_num)
  have h3 : (19 + 1 + 3 : ℝ≥0) - (1 + 3 + 19) = 0 := tsub_eq_zero_of_le (by norm_num)
  have h4 : (20 : ℝ≥0) - 4 = 16 := tsub_eq_of_eq_add (by norm_num)
  norm_num [blockExcess, sum_range_succ, a0, a1, a2, h1, h2, h3, h4, B, w3, G_zero, G_one]

/-! ## Construction II: cycles of every finite length -/

/-- Blocks `B_2, P_2, B_3, P_3, …`: block `2k` has `k+2` points, block `2k+1` has two. -/
def L4 (j : ℕ) : ℕ := if j % 2 = 0 then j / 2 + 2 else 2

lemma L4_pos (j : ℕ) : 0 < L4 j := by unfold L4; split <;> omega

lemma L4_even (k : ℕ) : L4 (2 * k) = k + 2 := by
  rw [L4, ite_eq_left (by omega)]; omega

lemma L4_odd (k : ℕ) : L4 (2 * k + 1) = 2 := by rw [L4, ite_eq_right (by omega)]

/-- First point of `B_{k+2}`. -/
def sB (k : ℕ) : ℕ := start L4 (2 * k)

/-- First point of `P_{k+2}`. -/
def sP (k : ℕ) : ℕ := start L4 (2 * k + 1)

lemma sP_eq (k : ℕ) : sP k = sB k + (k + 2) := by rw [sP, start_succ, L4_even]; rfl

lemma sB_succ (k : ℕ) : sB (k + 1) = sB k + (k + 4) := by
  rw [sB, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, start_succ, L4_odd, ← sP, sP_eq]
  omega

lemma sB_lower (k : ℕ) : k * (k + 7) ≤ 2 * sB k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sB_succ]; nlinarith

/-- Position of `n`: block number and offset. -/
noncomputable def pos (n : ℕ) : Σ j, Fin (L4 j) := (blockEquiv L4 L4_pos).symm n

/-- Weights of the second construction. -/
noncomputable def w4 (n : ℕ) : ℝ≥0 :=
  if (pos n).2.val + 1 < L4 (pos n).1 then
    if (pos n).1 % 2 = 0 then
      G n / (Nat.factorial ((pos n).1 / 2 + 2) * (A (n + 1) - A (start L4 (pos n).1)))
    else 1 + 1 / (((pos n).1 / 2 : ℕ) + 2)
  else 2

/-- The column sequence of the second construction. -/
noncomputable abbrev x4 : ℕ → ℝ≥0 := X w4

lemma pos_apply (j t : ℕ) (ht : t < L4 j) : pos (start L4 j + t) = ⟨j, ⟨t, ht⟩⟩ := by
  rw [pos, Equiv.symm_apply_eq]; rfl

lemma w4_B {k t : ℕ} (ht : t < k + 1) :
    w4 (sB k + t) = G (sB k + t) / (Nat.factorial (k + 2) * (A (sB k + t + 1) - A (sB k))) := by
  have hL := L4_even k
  rw [w4, sB, pos_apply (2 * k) t (by omega)]
  simp only [hL]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), show 2 * k / 2 = k by omega]

lemma w4_P (k : ℕ) : w4 (sP k) = 1 + 1 / ((k : ℝ≥0) + 2) := by
  have hL := L4_odd k
  have h := pos_apply (2 * k + 1) 0 (by omega)
  rw [add_zero] at h
  rw [w4, sP, h]
  simp only [hL]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]

/-- Inside `B_n` the weights lie in `[1/(2 n!), 1/n!]`. -/
lemma w4_B_bounds {k t : ℕ} (ht : t < k + 1) :
    1 / (2 * (Nat.factorial (k + 2) : ℝ≥0)) ≤ w4 (sB k + t) ∧
      w4 (sB k + t) ≤ 1 / (Nat.factorial (k + 2) : ℝ≥0) := by
  set i := sB k + t with hi
  set F : ℝ≥0 := (Nat.factorial (k + 2) : ℝ≥0) with hF
  have hF0 : 0 < F := by rw [hF]; exact_mod_cast Nat.factorial_pos _
  have hlow : G i ≤ A (i + 1) - A (sB k) := by
    rw [← A_sub]
    exact tsub_le_tsub_left (A_mono (by omega)) _
  have hup : A (i + 1) - A (sB k) ≤ 2 * G i :=
    le_trans tsub_le_self (by rw [A_succ, two_mul]; exact add_le_add (A_le_G i) le_rfl)
  have hpos : 0 < A (i + 1) - A (sB k) := lt_of_lt_of_le (G_pos i) hlow
  rw [w4_B ht, ← hi, ← hF]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (mul_pos hF0 hpos), one_mul]
    calc F * (A (i + 1) - A (sB k)) ≤ F * (2 * G i) := mul_le_mul_right hup _
      _ = _ := by ring
  · rw [div_le_div_iff₀ (mul_pos hF0 hpos) hF0, one_mul, mul_comm]
    exact mul_le_mul_right hlow _

lemma factorial_le_pow (k : ℕ) : Nat.factorial (k + 2) ≤ 2 ^ (2 * sB k + 1) := by
  have h : ∀ n, Nat.factorial n ≤ 2 ^ (n * (n - 1) / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
        have : (n + 1) * (n + 1 - 1) = n * (n - 1) + n * 2 := by
          rcases n with _ | n
          · rfl
          · simp only [Nat.add_sub_cancel]; ring
        rw [this, Nat.add_mul_div_right _ _ two_pos]
      rw [e, pow_add, Nat.factorial_succ, mul_comm]
      exact Nat.mul_le_mul ih (Nat.lt_two_pow_self)
  refine le_trans (h _) (Nat.pow_le_pow_right two_pos ?_)
  have h1 := sB_lower k
  have h2 : (k + 2) * (k + 2 - 1) / 2 ≤ (k + 2) * (k + 1) / 2 := le_rfl
  have h3 : (k + 2) * (k + 1) ≤ 2 * (2 * sB k + 1) := by nlinarith
  omega

lemma w4_cases (n : ℕ) :
    (∃ k t, t < k + 1 ∧ n = sB k + t) ∨ (1 < w4 n ∧ w4 n ≤ 2) := by
  obtain ⟨⟨j, t⟩, rfl⟩ := (blockEquiv L4 L4_pos).surjective n
  rw [blockEquiv_apply]
  have hp : pos (start L4 j + t.val) = ⟨j, t⟩ := pos_apply j t.val t.isLt
  by_cases hj : j % 2 = 0 ∧ t.val + 1 < L4 j
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
    have := L4_even k
    exact Or.inl ⟨k, t.val, by omega, rfl⟩
  · refine Or.inr ?_
    rw [w4, hp]
    simp only
    split_ifs with h1 h2
    · exact absurd ⟨h2, h1⟩ hj
    · have h3 : (0 : ℝ≥0) < 1 / (((j / 2 : ℕ) : ℝ≥0) + 2) := by positivity
      have h4 : (1 : ℝ≥0) / (((j / 2 : ℕ) : ℝ≥0) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact le_trans one_le_two le_add_self
      refine ⟨lt_add_of_pos_right _ h3, ?_⟩
      exact (add_le_add le_rfl h4).trans_eq one_add_one_eq_two
    · norm_num

lemma w4_pos (n : ℕ) : 0 < w4 n := by
  rcases w4_cases n with ⟨k, t, ht, rfl⟩ | h
  · refine lt_of_lt_of_le ?_ (w4_B_bounds ht).1
    have : (0 : ℝ≥0) < Nat.factorial (k + 2) := by exact_mod_cast Nat.factorial_pos _
    positivity
  · exact lt_trans one_pos h.1

lemma w4_le (n : ℕ) : w4 n ≤ 3 := by
  rcases w4_cases n with ⟨k, t, ht, rfl⟩ | h
  · refine le_trans (w4_B_bounds ht).2 (le_trans ?_ (by norm_num : (1 : ℝ≥0) ≤ 3))
    have : (1 : ℝ≥0) ≤ Nat.factorial (k + 2) := by exact_mod_cast Nat.factorial_pos _
    exact div_le_one_of_le₀ this zero_le
  · exact le_trans h.2 (by norm_num)

lemma w4_big (n : ℕ) : 2 ≤ G (n + 1) * B w4 n := by
  have h : G (n + 1) * B w4 n = 2 ^ (2 * n + 3) * w4 n := by
    rw [G_succ, mul_right_comm, mul_comm (G n), B_mul_G, mul_comm]
  rw [h]
  rcases w4_cases n with ⟨k, t, ht, rfl⟩ | h
  · set F : ℝ≥0 := (Nat.factorial (k + 2) : ℝ≥0) with hF
    have hF0 : 0 < F := by rw [hF]; exact_mod_cast Nat.factorial_pos _
    have h1 : F ≤ 2 ^ (2 * sB k + 1) := by rw [hF]; exact_mod_cast factorial_le_pow k
    have h2 : 4 * F ≤ 2 ^ (2 * (sB k + t) + 3) := by
      calc 4 * F ≤ 4 * 2 ^ (2 * sB k + 1) := mul_le_mul_right h1 _
        _ = 2 ^ (2 * sB k + 3) := by rw [pow_succ, pow_succ, pow_succ]; ring
        _ ≤ _ := pow_le_pow_right₀ one_le_two (by omega)
    calc (2 : ℝ≥0) = 4 * F * (1 / (2 * F)) := by
          have := hF0.ne'
          field_simp
          norm_num
      _ ≤ _ := mul_le_mul' h2 (w4_B_bounds ht).1
  · have h3 : (2 : ℝ≥0) ≤ 2 ^ (2 * n + 3) := by
      calc (2 : ℝ≥0) = 2 ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ one_le_two (by omega)
    calc (2 : ℝ≥0) = 2 * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul' h3 h.1.le

/-- `c n = 1/(n+1)!`. -/
noncomputable def cf (n : ℕ) : ℝ≥0 := (Nat.factorial (n + 1) : ℝ≥0)⁻¹

lemma cf_pos (n : ℕ) : 0 < cf n := by
  unfold cf
  have : (0 : ℝ≥0) < Nat.factorial (n + 1) := by exact_mod_cast Nat.factorial_pos _
  positivity

lemma cf_step (n : ℕ) : cf n = (((n + 1 : ℕ) : ℝ≥0) + 1) * cf (n + 1) := by
  have h : (Nat.factorial (n + 1) : ℝ≥0) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : ((n : ℝ≥0) + 1 + 1) ≠ 0 := by positivity
  rw [cf, cf, Nat.factorial_succ (n + 1)]
  push_cast
  field_simp

lemma cf_tendsto : Tendsto cf atTop (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop)
  have : n ≤ Nat.factorial (n + 1) := le_trans (Nat.le_succ n) (Nat.self_le_factorial _)
  exact_mod_cast this

/-- `∑_{n ≥ 2} (n-1)/n! = 1`. -/
lemma tsum_factorial : ∑' k, ((((k + 1 : ℕ) : ℝ≥0) * cf (k + 1) : ℝ≥0) : ℝ≥0∞) = 1 := by
  have hs : HasSum (fun k => ((k + 1 : ℕ) : ℝ≥0) * cf (k + 1)) 1 := by
    rw [NNReal.hasSum_iff_tendsto_nat]
    have tel : ∀ N, ∑ k ∈ range N, ((k + 1 : ℕ) : ℝ≥0) * cf (k + 1) + cf N = 1 := by
      intro N
      induction N with
      | zero => simp [cf]
      | succ N ih =>
        rw [sum_range_succ, add_assoc]
        have : ((N + 1 : ℕ) : ℝ≥0) * cf (N + 1) + cf (N + 1) = cf N := by
          rw [cf_step N, add_mul, one_mul]
        rw [this, ih]
    have h1 : Tendsto (fun N => 1 - cf N) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub cf_tendsto
    rw [tsub_zero] at h1
    exact h1.congr fun N => by rw [← tel N, add_tsub_cancel_right]
  exact_mod_cast (ENNReal.hasSum_coe.2 hs).tsum_eq

/-- Terms supported on the interior cuts of the blocks `B_n`. -/
lemma tsum_interior (f : ℕ → ℝ≥0∞) (h : ∀ n, (¬ ∃ k t, t < k + 1 ∧ n = sB k + t) → f n = 0) :
    ∑' n, f n = ∑' k, ∑ t ∈ range (k + 1), f (sB k + t) := by
  have hinj : Function.Injective
      (fun p : Σ k : ℕ, Fin (k + 1) => sB p.1 + p.2.val) := by
    rintro ⟨k, t⟩ ⟨k', t'⟩ he
    have h1 : t.val < L4 (2 * k) := by rw [L4_even]; omega
    have h2 : t'.val < L4 (2 * k') := by rw [L4_even]; omega
    have h3 := (block_bij L4 L4_pos).1
      (a₁ := ⟨2 * k, ⟨t.val, h1⟩⟩) (a₂ := ⟨2 * k', ⟨t'.val, h2⟩⟩) he
    have hk : k = k' := by
      have := congrArg Sigma.fst h3
      simp only at this; omega
    subst hk
    have : t = t' := Fin.ext (by
      have := congrArg (fun p : Σ j, Fin (L4 j) => p.2.val) h3
      exact this)
    rw [this]
  rw [← hinj.tsum_eq, ENNReal.tsum_sigma']
  · refine tsum_congr fun k => ?_
    rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  · intro n hn
    by_contra hc
    refine hn (h n ?_)
    rintro ⟨k, t, ht, rfl⟩
    exact hc ⟨⟨k, ⟨t, ht⟩⟩, rfl⟩

lemma tsum_w4_small : (∑' n, if w4 n < 1 then (w4 n : ℝ≥0∞) else 0) ≤ 1 := by
  rw [tsum_interior, ← tsum_factorial]
  · refine ENNReal.tsum_le_tsum fun k => ?_
    have h1 : ((((k + 1 : ℕ) : ℝ≥0) * cf (k + 1) : ℝ≥0) : ℝ≥0∞)
        = ∑ _t ∈ range (k + 1), (cf (k + 1) : ℝ≥0∞) := by
      simp
    rw [h1]
    refine sum_le_sum fun t ht => ?_
    split_ifs
    · refine ENNReal.coe_le_coe.2 ?_
      rw [cf, ← one_div]
      exact (w4_B_bounds (mem_range.1 ht)).2
    · exact zero_le
  · intro n hn
    rcases w4_cases n with h | h
    · exact absurd h hn
    · exact ite_eq_right (not_lt.2 h.1.le)

/-- Rotate the first `K k + 1` points of `B_{k+2}`; swap the pair `P_{k+2}` iff `S k`. -/
noncomputable def perm4 (K : ℕ → ℕ) (hK : ∀ k, K k ≤ k + 1) (S : ℕ → Prop) [DecidablePred S] :
    Equiv.Perm ℕ :=
  glue L4 L4_pos fun j =>
    if h : j % 2 = 0 then rotPerm (L4 j) (K (j / 2)) (by
      have := hK (j / 2)
      have : L4 j = j / 2 + 2 := ite_eq_left h
      omega)
    else if S (j / 2) then rotPerm (L4 j) 1 (by
      have : L4 j = 2 := ite_eq_right h
      omega)
    else 1

lemma perm4_B (K : ℕ → ℕ) (hK : ∀ k, K k ≤ k + 1) (S : ℕ → Prop) [DecidablePred S]
    (k t : ℕ) (ht : t < k + 2) : perm4 K hK S (sB k + t) = sB k + rot (K k) t := by
  have h1 : t < L4 (2 * k) := by rw [L4_even]; exact ht
  have h := glue_apply L4 L4_pos (fun j =>
    if h : j % 2 = 0 then rotPerm (L4 j) (K (j / 2)) (by
      have := hK (j / 2)
      have : L4 j = j / 2 + 2 := ite_eq_left h
      omega)
    else if S (j / 2) then rotPerm (L4 j) 1 (by
      have : L4 j = 2 := ite_eq_right h
      omega)
    else 1) (2 * k) ⟨t, h1⟩
  have h2 : (2 * k) % 2 = 0 := by omega
  simp only [dite_eq_left h2, rotPerm_val] at h
  rw [show 2 * k / 2 = k by omega] at h
  exact h

lemma perm4_P (K : ℕ → ℕ) (hK : ∀ k, K k ≤ k + 1) (k t : ℕ) (ht : t < 2) :
    perm4 K hK (fun _ => False) (sP k + t) = sP k + t := by
  have h1 : t < L4 (2 * k + 1) := by rw [L4_odd]; exact ht
  have h2 : ¬ (2 * k + 1) % 2 = 0 := by omega
  have h := glue_apply L4 L4_pos (fun j =>
    if h : j % 2 = 0 then rotPerm (L4 j) (K (j / 2)) (by
      have := hK (j / 2)
      have : L4 j = j / 2 + 2 := ite_eq_left h
      omega)
    else if (fun _ => False) (j / 2) then rotPerm (L4 j) 1 (by
      have : L4 j = 2 := ite_eq_right h
      omega)
    else 1) (2 * k + 1) ⟨t, h1⟩
  simp only [dite_eq_right h2, ite_false, Equiv.Perm.one_apply] at h
  exact h

lemma excess_perm4 (K : ℕ → ℕ) (hK : ∀ k, K k ≤ k + 1) (S : ℕ → Prop) [DecidablePred S] :
    excess A (B w4) (perm4 K hK S)
      = (∑' k, ((((K k : ℕ) : ℝ≥0) * cf (k + 1) : ℝ≥0) : ℝ≥0∞))
        + ∑' k, if S k then ((1 + 1 / ((k : ℝ≥0) + 2) : ℝ≥0) : ℝ≥0∞) else 0 := by
  rw [perm4, excess_glue A (B w4) L4 L4_pos _
    (fun j => if j % 2 = 0 then rot (K (j / 2)) else if S (j / 2) then rot 1 else id)]
  · rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable]
    congr 1
    · refine tsum_congr fun k => ?_
      have h2 : (2 * k) % 2 = 0 := by omega
      rw [ite_eq_left h2, show 2 * k / 2 = k by omega, L4_even, ← sB,
        blockExcess_rot A_mono _ _ _ (by have := hK k; omega)]
      congr 1
      have h3 : ∀ t ∈ range (K k),
          B w4 (sB k + t) * (A (sB k + t + 1) - A (sB k)) = cf (k + 1) := by
        intro t ht
        have ht' : t < k + 1 := lt_of_lt_of_le (mem_range.1 ht) (hK k)
        have hpos : 0 < A (sB k + t + 1) - A (sB k) :=
          tsub_pos_of_lt (A_strictMono (by omega))
        have hF : (Nat.factorial (k + 2) : ℝ≥0) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        rw [B, w4_B ht', cf]
        have h1 := (G_pos (sB k + t)).ne'
        have h4 := hpos.ne'
        field_simp
      rw [sum_congr rfl h3, sum_const, card_range, nsmul_eq_mul]
    · refine tsum_congr fun k => ?_
      have h2 : ¬ (2 * k + 1) % 2 = 0 := by omega
      rw [ite_eq_right h2, show (2 * k + 1) / 2 = k by omega, L4_odd, ← sP]
      split_ifs
      · rw [blockExcess_rot A_mono _ _ _ one_lt_two, sum_range_one, add_zero, A_sub, B_mul_G, w4_P]
      · rw [blockExcess_id, ENNReal.coe_zero]
  · intro j t
    by_cases h : j % 2 = 0
    · simp only [dite_eq_left h, ite_eq_left h, rotPerm_val]
    · simp only [dite_eq_right h, ite_eq_right h]
      split_ifs <;> rfl

/-- Every excess in `[0,1]` comes from the blocks `B_n` alone. -/
lemma digits4 (r : ℝ≥0) (hr : r ≤ 1) : ∃ K : ℕ → ℕ, (∀ k, K k ≤ k + 1) ∧
    ∑' k, ((((K k : ℕ) : ℝ≥0) * cf (k + 1) : ℝ≥0) : ℝ≥0∞) = r :=
  digits cf (fun n => n + 1) cf_pos cf_step cf_tendsto r (by simpa [cf] using hr)

lemma ray4 (e : ℝ≥0∞) : ∃ K, ∃ hK : ∀ k, K k ≤ k + 1, ∃ S : ℕ → Prop, ∃ _ : DecidablePred S,
    excess A (B w4) (perm4 K hK S) = e := by
  induction e using ENNReal.recTopCoe with
  | top =>
    refine ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ => True, inferInstance, ?_⟩
    rw [excess_perm4, eq_top_iff]
    refine le_trans ?_ le_add_self
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (one_ne_zero (α := ℝ≥0∞))]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [ite_eq_left trivial]
    exact_mod_cast le_self_add
  | coe t =>
    have main : ∀ (S : ℕ → Prop) [DecidablePred S] (σ r : ℝ≥0),
        (∑' k, if S k then ((1 + 1 / ((k : ℝ≥0) + 2) : ℝ≥0) : ℝ≥0∞) else 0) = σ →
        r ≤ 1 → r + σ = t →
        ∃ K, ∃ hK : ∀ k, K k ≤ k + 1, excess A (B w4) (perm4 K hK S) = t := by
      intro S _ σ r hσ hr ht
      obtain ⟨K, hK, hsum⟩ := digits4 r hr
      exact ⟨K, hK, by rw [excess_perm4, hsum, hσ, ← ENNReal.coe_add, ht]⟩
    by_cases h1 : t ≤ 1
    · obtain ⟨K, hK, h⟩ := main (fun _ => False) 0 t (by simp) h1 (add_zero t)
      exact ⟨K, hK, _, inferInstance, h⟩
    · have h1' : 1 < t := not_le.1 h1
      set q := ⌈t⌉₊ - 1 with hq
      have hc : 1 < ⌈t⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h1')
      have hqt : (q : ℝ≥0) < t := Nat.lt_ceil.1 (by omega)
      have htq : t ≤ q + 1 := by
        have : (q : ℝ≥0) + 1 = ⌈t⌉₊ := by exact_mod_cast (by omega : q + 1 = ⌈t⌉₊)
        rw [this]; exact Nat.le_ceil t
      obtain ⟨δ, hδ⟩ : ∃ δ, t = q + δ := ⟨t - q, (add_tsub_cancel_of_le hqt.le).symm⟩
      have hδ0 : 0 < δ := by
        rw [hδ] at hqt; exact pos_of_lt_add_right hqt
      have hδ1 : δ ≤ 1 := by rw [hδ] at htq; exact le_of_add_le_add_left htq
      set N := ⌈(q : ℝ≥0) / δ⌉₊ with hN
      have hNq : (q : ℝ≥0) ≤ N * δ := by
        have := Nat.le_ceil ((q : ℝ≥0) / δ)
        rwa [← hN, div_le_iff₀ hδ0] at this
      set S : ℕ → Prop := fun k => N ≤ k ∧ k < N + q with hS
      set σ : ℝ≥0 := ∑ k ∈ Ico N (N + q), (1 + 1 / ((k : ℝ≥0) + 2)) with hσ
      have hsum : (∑' k, if S k then ((1 + 1 / ((k : ℝ≥0) + 2) : ℝ≥0) : ℝ≥0∞) else 0) = σ := by
        rw [tsum_eq_sum (s := Ico N (N + q)), hσ, ENNReal.ofNNReal_finsetSum]
        · exact sum_congr rfl fun k hk => ite_eq_left (mem_Ico.1 hk)
        · intro k hk
          exact ite_eq_right fun h => hk (mem_Ico.2 h)
      have hlow : (q : ℝ≥0) ≤ σ := by
        have h : ∑ _k ∈ Ico N (N + q), (1 : ℝ≥0) ≤ σ := sum_le_sum fun k _ => le_self_add
        simpa using h
      have hup : σ ≤ t := by
        have h : σ ≤ ∑ _k ∈ Ico N (N + q), (1 + 1 / ((N : ℝ≥0) + 2)) := by
          refine sum_le_sum fun k hk => add_le_add le_rfl ?_
          exact div_le_div₀ zero_le le_rfl (by positivity)
            (add_le_add (Nat.cast_le.2 (mem_Ico.1 hk).1) le_rfl)
        rw [sum_const, Nat.card_Ico, show N + q - N = q by omega, nsmul_eq_mul, mul_add,
          mul_one, mul_one_div] at h
        refine h.trans (hδ ▸ add_le_add le_rfl ?_)
        rw [div_le_iff₀ (by positivity)]
        calc (q : ℝ≥0) ≤ N * δ := hNq
          _ ≤ δ * (N + 2) := by rw [mul_comm]; exact mul_le_mul_right le_self_add _
      have hr : t - σ ≤ 1 := by
        refine le_trans (tsub_le_tsub_left hlow t) ?_
        rw [hδ, add_tsub_cancel_left]; exact hδ1
      obtain ⟨K, hK, h⟩ := main S σ (t - σ) hsum hr (tsub_add_cancel_of_le hup)
      exact ⟨K, hK, _, inferInstance, h⟩

/-! ### Permutations of excess at most one -/

/-- Excess at most `1` preserves every cut of weight above `1`. -/
lemma preserved4 {τ : Equiv.Perm ℕ} (h : excess A (B w4) τ ≤ 1) {i : ℕ} (hi : 1 < w4 i) :
    ∀ m ≤ i, τ m ≤ i := by
  intro m hm
  by_contra hc
  have h1 := cross_le A_mono (B w4) τ hm (not_le.1 hc)
  rw [A_sub, B_mul_G] at h1
  exact absurd (le_trans h1 h) (not_le.2 (by exact_mod_cast hi))

lemma adjacent4 {τ : Equiv.Perm ℕ} (h : excess A (B w4) τ ≤ 1) (i : ℕ) : τ i ≤ i + 1 := by
  by_contra hc
  have h1 := jump_le A_mono (B w4) τ (i := i) (by omega)
  have h2 : (2 : ℝ≥0) ≤ B w4 i * (A (i + 2) - A i) := by
    have h3 : G (i + 1) ≤ A (i + 2) - A i := by
      rw [A_succ (i + 1), A_succ i, add_assoc, add_tsub_cancel_left]
      exact le_add_self
    calc (2 : ℝ≥0) ≤ G (i + 1) * B w4 i := w4_big i
      _ ≤ (A (i + 2) - A i) * B w4 i := mul_le_mul_left h3 _
      _ = _ := mul_comm _ _
  have h4 := le_trans (ENNReal.coe_le_coe.2 h2) (le_trans h1 h)
  exact absurd h4 (not_le.2 (by exact_mod_cast one_lt_two))

lemma preserved_start {τ : Equiv.Perm ℕ} (h : excess A (B w4) τ ≤ 1) (k : ℕ) :
    ∀ m < sB k, τ m < sB k := by
  rcases k with _ | k
  · intro m hm; simp [sB, start] at hm
  intro m hm
  have e : sB (k + 1) = sP k + 1 + 1 := by rw [sB_succ, sP_eq]; omega
  have hw : 1 < w4 (sP k + 1) := by
    have h1 : sP k + 1 = start L4 (2 * k + 1) + 1 := rfl
    have h2 : 1 < L4 (2 * k + 1) := by rw [L4_odd]; omega
    have hL := L4_odd k
    have : w4 (sP k + 1) = 2 := by
      rw [w4, h1, pos_apply _ _ h2]
      simp only [hL]
      rw [ite_eq_right (by omega)]
    rw [this]; exact one_lt_two
  have := preserved4 h hw m (by omega)
  omega

/-- The excess of such a permutation lives on the interior cuts of the blocks `B_n`. -/
lemma head4_zero {τ : Equiv.Perm ℕ} (h : excess A (B w4) τ ≤ 1) {n : ℕ}
    (hn : ¬ ∃ k t, t < k + 1 ∧ n = sB k + t) : head A τ n = 0 := by
  rcases w4_cases n with h' | h'
  · exact absurd h' hn
  · exact head_eq_zero (preserved4 h h'.1)

/-- On an interior cut `i` of `B_n`, `b i * H_i ≤ 1/n!`. -/
lemma term4_le {τ : Equiv.Perm ℕ} (h : excess A (B w4) τ ≤ 1) {k t : ℕ} (ht : t < k + 1) :
    B w4 (sB k + t) * head A τ (sB k + t) ≤ cf (k + 1) ∧
      (B w4 (sB k + t) * head A τ (sB k + t) = cf (k + 1) →
        ∀ u ≤ t, τ (sB k + u) ≠ sB k) := by
  set s := sB k with hs
  have hpres := preserved_start h k
  rw [← hs] at hpres
  set S := (range (t + 1)).image (fun u => τ (s + u)) with hS
  set T := (range (t + 2)).image (fun u => s + u) with hT
  have hinj : Function.Injective (fun u => τ (s + u)) :=
    fun a b hab => add_right_injective s (τ.injective hab)
  have hST : S ⊆ T := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
    have hu' := mem_range.1 hu
    have h1 : s ≤ τ (s + u) := by
      by_contra hc
      have himg : (range s).image τ = range s := by
        refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_image_range, card_range])
        obtain ⟨m, hm, rfl⟩ := mem_image.1 hy
        exact mem_range.2 (hpres m (mem_range.1 hm))
      have : τ (s + u) ∈ (range s).image τ := by rw [himg]; exact mem_range.2 (not_le.1 hc)
      obtain ⟨m, hm, hmu⟩ := mem_image.1 this
      have := τ.injective hmu
      have := mem_range.1 hm
      omega
    have h2 := adjacent4 h (s + u)
    exact mem_image.2 ⟨τ (s + u) - s, mem_range.2 (by omega), by omega⟩
  have hSsum : ∑ y ∈ S, A y = ∑ u ∈ range (t + 1), A (τ (s + u)) :=
    sum_image fun _ _ _ _ e => hinj e
  have hTsum : ∑ y ∈ T, A y = ∑ u ∈ range (t + 1), A (s + u) + A (s + t + 1) := by
    rw [hT, sum_image fun _ _ _ _ e => add_right_injective s e, sum_range_succ]
    rfl
  have hhead : head A τ (s + t) = ∑ y ∈ S, A y - ∑ u ∈ range (t + 1), A (s + u) := by
    rw [hSsum, head_block (a := A) τ s t hpres]
  have hsub : A s ≤ A (s + t + 1) := A_mono (by omega)
  have hbound : ∀ z ∈ T, z ∉ S → head A τ (s + t) + A z ≤ A (s + t + 1) := by
    intro z hz hzS
    have h1 : ∑ y ∈ S, A y + A z ≤ ∑ y ∈ T, A y := by
      rw [add_comm, ← sum_insert hzS]
      exact sum_le_sum_of_subset (insert_subset hz hST)
    have h2 : ∑ u ∈ range (t + 1), A (s + u) ≤ ∑ y ∈ S, A y := by
      have h3 := sum_add_head A_mono τ (s + t)
      have h4 := head_block (a := A) τ s t hpres
      rw [← hSsum] at h4
      have h5 : ∑ u ∈ range (t + 1), A (s + u) ≤ ∑ u ∈ range (t + 1), A (τ (s + u)) := by
        have h6 : ∑ m ∈ range s, A (τ m) = ∑ m ∈ range s, A m := by
          have himg : (range s).image τ = range s := by
            refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_image_range, card_range])
            obtain ⟨m, hm, rfl⟩ := mem_image.1 hy
            exact mem_range.2 (hpres m (mem_range.1 hm))
          rw [← sum_image_range, himg]
        have h7 := sum_le_sum_perm A_mono τ (s + (t + 1))
        rw [sum_range_add A s (t + 1), sum_range_add (fun m => A (τ m)) s (t + 1), h6] at h7
        exact le_of_add_le_add_left h7
      rwa [hSsum]
    rw [hTsum, ← add_tsub_cancel_of_le h2, ← hhead, add_assoc] at h1
    exact le_of_add_le_add_left h1
  have hcard : S.card < T.card := by
    rw [hS, hT, card_image_of_injective _ hinj,
      card_image_of_injective _ (add_right_injective s), card_range, card_range]
    omega
  have hsT : s ∈ T := mem_image.2 ⟨0, mem_range.2 (by omega), rfl⟩
  have hle : head A τ (s + t) ≤ A (s + t + 1) - A s := by
    obtain ⟨z, hz, hzS⟩ := exists_mem_notMem_of_card_lt_card hcard
    refine le_tsub_of_add_le_right (le_trans (add_le_add le_rfl (A_mono ?_)) (hbound z hz hzS))
    obtain ⟨u, -, rfl⟩ := mem_image.1 hz
    exact Nat.le_add_right _ _
  have hfull : B w4 (s + t) * (A (s + t + 1) - A s) = cf (k + 1) := by
    have hpos : 0 < A (s + t + 1) - A s := tsub_pos_of_lt (A_strictMono (by omega))
    have hF : (Nat.factorial (k + 2) : ℝ≥0) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hw := w4_B ht
    rw [← hs] at hw
    rw [B, hw, cf]
    have h1 := (G_pos (s + t)).ne'
    have h4 := hpos.ne'
    field_simp
  refine ⟨hfull ▸ mul_le_mul_right hle _, fun heq u hu hτ => ?_⟩
  have hBpos : 0 < B w4 (s + t) := div_pos (w4_pos _) (G_pos _)
  have heq' : head A τ (s + t) = A (s + t + 1) - A s :=
    mul_left_cancel₀ hBpos.ne' (heq.trans hfull.symm)
  -- if `s` is attained then some larger element of `T` is missed
  have hsS : s ∈ S := mem_image.2 ⟨u, mem_range.2 (by omega), hτ⟩
  obtain ⟨z, hz, hzS⟩ := exists_mem_notMem_of_card_lt_card hcard
  have h1 := hbound z hz hzS
  have h2 : A s < A z := by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hz
    refine A_strictMono (lt_of_le_of_ne (Nat.le_add_right _ _) fun e => hzS (e ▸ hsS))
  have h3 := lt_of_lt_of_le (add_lt_add_of_le_of_lt (le_refl (head A τ (s + t))) h2) h1
  rw [heq', tsub_add_cancel_of_le hsub] at h3
  exact lt_irrefl _ h3

lemma excess4_eq {τ : Equiv.Perm ℕ} (h : excess A (B w4) τ ≤ 1) :
    excess A (B w4) τ = ∑' k, ∑ t ∈ range (k + 1),
      ((B w4 (sB k + t) * head A τ (sB k + t) : ℝ≥0) : ℝ≥0∞) :=
  tsum_interior _ fun n hn => by rw [head4_zero h hn, mul_zero, ENNReal.coe_zero]

lemma tsum_sum_cf :
    ∑' k, ∑ _t ∈ range (k + 1), (cf (k + 1) : ℝ≥0∞) = 1 := by
  rw [← tsum_factorial]
  refine tsum_congr fun k => ?_
  simp

/-- A crossed cut of `B_n` next to adjacency forces `τ i = i + 1`. -/
lemma crossed4 {τ : Equiv.Perm ℕ} (h : excess A (B w4) τ ≤ 1) {i : ℕ} (hh : head A τ i ≠ 0) :
    τ i = i + 1 := by
  by_contra hc
  refine hh (head_eq_zero fun m hm => ?_)
  have h1 := adjacent4 h m
  rcases eq_or_lt_of_le hm with rfl | hm
  · omega
  · omega

/-- Excess exactly `1` forces the full rotation on every `B_n`. -/
lemma rotation4 {τ : Equiv.Perm ℕ} (h : excess A (B w4) τ = 1) (k t : ℕ) (ht : t < k + 2) :
    τ (sB k + t) = sB k + rot (k + 1) t := by
  have hle := h.le
  have hterm : ∀ k' t', t' < k' + 1 →
      B w4 (sB k' + t') * head A τ (sB k' + t') = cf (k' + 1) := by
    intro k' t' ht'
    by_contra hc
    have hlt : ∑' k, ∑ t ∈ range (k + 1),
        ((B w4 (sB k + t) * head A τ (sB k + t) : ℝ≥0) : ℝ≥0∞)
        < ∑' k, ∑ _t ∈ range (k + 1), (cf (k + 1) : ℝ≥0∞) := by
      refine ENNReal.tsum_lt_tsum (i := k') ?_ (fun k => ?_) ?_
      · rw [← excess4_eq hle, h]; exact ENNReal.one_ne_top
      · exact sum_le_sum fun t ht => ENNReal.coe_le_coe.2 (term4_le hle (mem_range.1 ht)).1
      · rw [← ENNReal.ofNNReal_finsetSum, ← ENNReal.ofNNReal_finsetSum, ENNReal.coe_lt_coe]
        exact sum_lt_sum (fun t ht => (term4_le hle (mem_range.1 ht)).1)
          ⟨t', mem_range.2 ht', lt_of_le_of_ne (term4_le hle ht').1 hc⟩
    rw [← excess4_eq hle, h, tsum_sum_cf] at hlt
    exact lt_irrefl _ hlt
  have hstep : ∀ u < k + 1, τ (sB k + u) = sB k + u + 1 := by
    intro u hu
    refine crossed4 hle fun h0 => ?_
    have := hterm k u hu
    rw [h0, mul_zero] at this
    exact (cf_pos _).ne this
  rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht' | rfl
  · rw [hstep t ht', rot, ite_eq_left ht']
    omega
  · have hlast : rot (k + 1) (k + 1) = 0 := by simp [rot]
    rw [hlast, add_zero]
    have hno := (term4_le hle (Nat.lt_succ_self k)).2 (hterm k k (Nat.lt_succ_self k))
    have hnext := preserved_start hle (k + 1)
    have hP : ∀ m, sB k + (k + 2) ≤ m → τ m ≠ sB k := by
      intro m hm e
      have h1 : ∀ m ≤ sB k + (k + 1), τ m ≤ sB k + (k + 1) := by
        intro m hm'
        refine preserved4 hle ?_ m hm'
        have h2 : k + 1 < L4 (2 * k) := by rw [L4_even]; omega
        have hL := L4_even k
        have : w4 (sB k + (k + 1)) = 2 := by
          rw [w4, sB, pos_apply _ _ h2]
          simp only [hL]
          rw [ite_eq_right (by omega)]
        rw [this]; exact one_lt_two
      have himg : (range (sB k + (k + 2))).image τ = range (sB k + (k + 2)) := by
        refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_image_range, card_range])
        obtain ⟨m, hm, rfl⟩ := mem_image.1 hy
        have h3 := mem_range.1 hm
        have := h1 m (by omega)
        exact mem_range.2 (by omega)
      have : sB k ∈ (range (sB k + (k + 2))).image τ := by
        rw [himg]; exact mem_range.2 (by omega)
      obtain ⟨m', hm', e'⟩ := mem_image.1 this
      have := τ.injective (e.trans e'.symm)
      have := mem_range.1 hm'
      omega
    -- the preimage of `sB k` can only be the last point of the block
    obtain ⟨m, hm⟩ := τ.surjective (sB k)
    have h1 : ¬ m < sB k := fun hc => by
      have := preserved_start hle k m hc
      omega
    have h2 : ¬ sB k + (k + 2) ≤ m := fun hc => hP m hc hm
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h1)
    have h3 : ¬ u ≤ k := fun hc => hno u hc hm
    have : u = k + 1 := by omega
    rw [← this]; exact hm

/-! ### The value `D + 1` and bounds on cycle lengths -/

lemma w4_last (j : ℕ) : w4 (start L4 j + (L4 j - 1)) = 2 := by
  have h := L4_pos j
  rw [w4, pos_apply j _ (by omega)]
  simp only
  rw [ite_eq_right (by omega)]

lemma fixed_of_cuts {τ : Equiv.Perm ℕ} {n : ℕ} (h0 : ∀ m < n, τ m < n) (h1 : ∀ m ≤ n, τ m ≤ n) :
    τ n = n := by
  refine le_antisymm (h1 n le_rfl) (not_lt.1 fun hc => ?_)
  have himg : (range n).image τ = range n := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_image_range, card_range])
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hy
    exact mem_range.2 (h0 m (mem_range.1 hm))
  have : τ n ∈ (range n).image τ := by rw [himg]; exact mem_range.2 hc
  obtain ⟨m, hm, e⟩ := mem_image.1 this
  exact (mem_range.1 hm).ne (τ.injective e)

/-- Excess at most `1` fixes every point of every `P_n`. -/
lemma fixed_P {τ : Equiv.Perm ℕ} (h : excess A (B w4) τ ≤ 1) (k t : ℕ) (ht : t < 2) :
    τ (sP k + t) = sP k + t := by
  have hlast : 1 < w4 (sB k + (k + 1)) := by
    have := w4_last (2 * k)
    rw [L4_even] at this
    rw [sB, show k + 1 = k + 2 - 1 by omega, this]
    exact one_lt_two
  have hmid : 1 < w4 (sP k) := by
    rw [w4_P]; exact lt_add_of_pos_right _ (by positivity)
  have hend : 1 < w4 (sP k + 1) := by
    have := w4_last (2 * k + 1)
    rw [L4_odd] at this
    rw [sP, this]
    exact one_lt_two
  have e : sP k = sB k + (k + 1) + 1 := by rw [sP_eq]; omega
  have below : ∀ n, 1 < w4 n → ∀ m < n + 1, τ m < n + 1 := fun n hn m hm =>
    Nat.lt_succ_of_le (preserved4 h hn m (Nat.le_of_lt_succ hm))
  rcases t with _ | _ | t
  · refine fixed_of_cuts (fun m hm => ?_) (preserved4 h hmid)
    rw [add_zero] at hm ⊢
    rw [e] at hm ⊢
    exact below _ hlast m hm
  · exact fixed_of_cuts (below _ hmid) (preserved4 h hend)
  · omega

/-- The full rotation on every `B_n`. -/
noncomputable def full : Equiv.Perm ℕ := perm4 (fun k => k + 1) (fun _ => le_rfl) (fun _ => False)

lemma excess_full : excess A (B w4) full = 1 := by
  rw [full, excess_perm4, tsum_factorial]
  simp

lemma cases4 (n : ℕ) : (∃ k t, t < k + 2 ∧ n = sB k + t) ∨ (∃ k t, t < 2 ∧ n = sP k + t) := by
  obtain ⟨⟨j, t⟩, rfl⟩ := (blockEquiv L4 L4_pos).surjective n
  rw [blockEquiv_apply]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · exact Or.inl ⟨k, t.val, lt_of_lt_of_eq t.isLt (L4_even k), rfl⟩
  · exact Or.inr ⟨k, t.val, lt_of_lt_of_eq t.isLt (L4_odd k), rfl⟩

/-- Only one permutation has excess exactly `1`. -/
lemma eq_full {τ : Equiv.Perm ℕ} (h : excess A (B w4) τ = 1) : τ = full := by
  refine Equiv.ext fun n => ?_
  rcases cases4 n with ⟨k, t, ht, rfl⟩ | ⟨k, t, ht, rfl⟩
  · rw [rotation4 h k t ht, full, perm4_B _ _ _ k t ht]
  · rw [fixed_P h.le k t ht, full, perm4_P _ _ k t ht]

lemma full_B (k t : ℕ) (ht : t < k + 2) : full (sB k + t) = sB k + rot (k + 1) t :=
  perm4_B _ _ _ k t ht

lemma full_iterate (k m : ℕ) (hm : m < k + 2) : (full^[m]) (sB k) = sB k + m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega), full_B k m (by omega), rot,
      ite_eq_left (by omega)]

lemma full_period (k t : ℕ) (ht : t < k + 2) :
    Function.minimalPeriod full (sB k + t) = k + 2 := by
  have h0 : Function.minimalPeriod full (sB k) = k + 2 := by
    have hper : Function.IsPeriodicPt full (k + 2) (sB k) := by
      show (full^[k + 2]) (sB k) = sB k
      rw [Function.iterate_succ_apply', full_iterate k (k + 1) (by omega),
        full_B k (k + 1) (by omega)]
      simp [rot]
    refine le_antisymm (hper.minimalPeriod_le (by omega)) (not_lt.1 fun hc => ?_)
    have hpos := hper.minimalPeriod_pos (by omega)
    have h1 := Function.iterate_minimalPeriod (f := full) (x := sB k)
    rw [full_iterate k _ hc] at h1
    omega
  have hmem : sB k ∈ Function.periodicPts full :=
    Function.minimalPeriod_pos_iff_mem_periodicPts.1 (by omega)
  rw [← full_iterate k t ht, Function.minimalPeriod_apply_iterate hmem, h0]

lemma full_fixed (k t : ℕ) (ht : t < 2) : full (sP k + t) = sP k + t := perm4_P _ _ k t ht

lemma full_period_P (k t : ℕ) (ht : t < 2) : Function.minimalPeriod full (sP k + t) = 1 :=
  Function.minimalPeriod_eq_one_iff_isFixedPt.2 (full_fixed k t ht)

lemma perm4_finite_cycles (K : ℕ → ℕ) (hK : ∀ k, K k ≤ k + 1) (S : ℕ → Prop) [DecidablePred S]
    (i : ℕ) : 0 < Function.minimalPeriod (perm4 K hK S).symm i := by
  rw [minimalPeriod_symm]
  refine minimalPeriod_pos_of_preserves _ (start L4 (i + 1)) i
    (by have := le_start L4 L4_pos (i + 1); omega) ?_
  exact glue_preserves L4 L4_pos _ (i + 1)

/-- `Δ_r = ∑_{n ≥ 2} (⌈n/r⌉ - 1)/n!`, with `n = k + 2`. -/
noncomputable def Δ (r : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, (((((k + 2) ⌈/⌉ r - 1 : ℕ) : ℝ≥0) * cf (k + 1) : ℝ≥0) : ℝ≥0∞)

lemma ceil_eq {r : ℕ} (hr : 1 ≤ r) (k : ℕ) : (k + 2) ⌈/⌉ r - 1 = (k + 1) / r := by
  rw [Nat.ceilDiv_eq_add_pred_div, show k + 2 + r - 1 = k + 1 + r by omega,
    Nat.add_div_right _ (by omega : 0 < r), Nat.add_sub_cancel]

lemma le_Δ {r : ℕ} (hr : 1 ≤ r) : (Nat.factorial (r + 1) : ℝ≥0∞)⁻¹ ≤ Δ r := by
  have h := ENNReal.le_tsum
    (f := fun k => (((((k + 2) ⌈/⌉ r - 1 : ℕ) : ℝ≥0) * cf (k + 1) : ℝ≥0) : ℝ≥0∞)) (r - 1)
  refine le_trans (le_of_eq ?_) h
  rw [ceil_eq hr, show r - 1 + 1 = r by omega, Nat.div_self (by omega : 0 < r), Nat.cast_one,
    one_mul, cf, ENNReal.coe_inv (by exact_mod_cast Nat.factorial_ne_zero _), ENNReal.coe_natCast]

/-- With cycles of length at most `r`, each `B_n` loses at least `⌈n/r⌉ - 1` cuts. -/
lemma excess_add_Δ_le {τ : Equiv.Perm ℕ} (h : excess A (B w4) τ ≤ 1) {r : ℕ} (hr : 1 ≤ r)
    (hc : ∀ i, Function.minimalPeriod τ i ∈ Set.Icc 1 r) : excess A (B w4) τ + Δ r ≤ 1 := by
  have lost : ∀ k j, j < (k + 1) / r → ∃ t, t < k + 1 ∧ t / r = j ∧ head A τ (sB k + t) = 0 := by
    intro k j hj
    have hjr : (j + 1) * r ≤ k + 1 :=
      le_trans (Nat.mul_le_mul_right _ hj) (Nat.div_mul_le_self _ _)
    rw [add_mul, one_mul] at hjr
    by_contra hcon
    push Not at hcon
    have hstep : ∀ u < r, τ (sB k + (j * r + u)) = sB k + (j * r + u) + 1 := by
      intro u hu
      refine crossed4 h (hcon _ (by omega) ?_)
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < r), Nat.div_eq_of_lt hu,
        zero_add]
    have hit : ∀ m ≤ r, (τ^[m]) (sB k + j * r) = sB k + j * r + m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih (by omega), add_assoc (sB k), hstep m (by omega)]
        omega
    have hp := hc (sB k + j * r)
    have h1 := Function.iterate_minimalPeriod (f := τ) (x := sB k + j * r)
    rw [hit _ hp.2] at h1
    have := hp.1
    omega
  have block : ∀ k, ∑ t ∈ range (k + 1),
        ((B w4 (sB k + t) * head A τ (sB k + t) : ℝ≥0) : ℝ≥0∞)
        + (((((k + 2) ⌈/⌉ r - 1 : ℕ) : ℝ≥0) * cf (k + 1) : ℝ≥0) : ℝ≥0∞)
      ≤ ∑ _t ∈ range (k + 1), (cf (k + 1) : ℝ≥0∞) := by
    intro k
    choose! f hf using lost k
    have hinj : Set.InjOn f (range ((k + 1) / r)) := by
      intro x hx y hy hxy
      rw [← (hf x (mem_range.1 hx)).2.1, ← (hf y (mem_range.1 hy)).2.1, hxy]
    set J := (range ((k + 1) / r)).image f with hJ
    have hJsub : J ⊆ range (k + 1) := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      exact mem_range.2 (hf j (mem_range.1 hj)).1
    have hJcard : J.card = (k + 1) / r := by rw [hJ, card_image_of_injOn hinj, card_range]
    rw [← ENNReal.ofNNReal_finsetSum, ← ENNReal.ofNNReal_finsetSum, ← ENNReal.coe_add,
      ENNReal.coe_le_coe, ceil_eq hr]
    have h2 : (((k + 1) / r : ℕ) : ℝ≥0) * cf (k + 1)
        = ∑ t ∈ range (k + 1), if t ∈ J then cf (k + 1) else 0 := by
      rw [sum_ite_mem, inter_eq_right.2 hJsub, sum_const, hJcard, nsmul_eq_mul]
    rw [h2, ← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    split_ifs with hm
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hm
      rw [(hf j (mem_range.1 hj)).2.2, mul_zero, zero_add]
    · rw [add_zero]
      exact (term4_le h (mem_range.1 ht)).1
  rw [excess4_eq h, Δ, ← ENNReal.tsum_add, ← tsum_sum_cf]
  exact ENNReal.tsum_le_tsum block

/-- **Construction II.** A full ray with finite cycles, condition (2) fails, a unique
permutation at `D + 1`, and gaps below `D + 1` under any bound on cycle lengths. -/
theorem full_ray_with_unique_all_lengths_realization :
    ∃ a x : ℕ → ℝ≥0,
      let D := cost a x (Equiv.refl ℕ)
      IsStrictPair a x ∧ D < ⊤ ∧
      ¬ HasDivergentNullProducts a x ∧
      (∀ σ : Equiv.Perm ℕ, D ≤ cost a x σ) ∧
      (∀ t : ℝ≥0∞, D ≤ t → ∃ σ : Equiv.Perm ℕ, cost a x σ = t ∧
        ∀ i : ℕ, 0 < Function.minimalPeriod σ i) ∧
      (∃ τ : Equiv.Perm ℕ, cost a x τ = D + 1 ∧
        (∀ σ : Equiv.Perm ℕ, cost a x σ = D + 1 → σ = τ) ∧
        Set.Infinite {i : ℕ | τ i = i} ∧
        ∀ n : ℕ, 2 ≤ n → ∃ i : ℕ, Function.minimalPeriod τ i = n ∧
          ∀ j : ℕ, Function.minimalPeriod τ j = n → Equiv.Perm.SameCycle τ i j) ∧
      ∀ r : ℕ, 1 ≤ r → ∀ σ : Equiv.Perm ℕ,
        (∀ i : ℕ, Function.minimalPeriod σ i ∈ Set.Icc 1 r) →
        cost a x σ ≤ D + 1 →
        cost a x σ + (Nat.factorial (r + 1) : ℝ≥0∞)⁻¹ ≤ D + 1 := by
  refine ⟨A, x4, ?_⟩
  intro D
  have hDdef : D = cost A x4 1 := rfl
  have hDtop : D ≠ ⊤ := (cost_one_lt_top w4_le).ne
  have hc : ∀ σ : Equiv.Perm ℕ, cost A x4 σ = D + excess A (B w4) σ.symm := cost_X w4_le
  have hfull : cost A x4 full.symm = D + 1 := by rw [hc, Equiv.symm_symm, excess_full]
  refine ⟨isStrictPair w4_pos w4_le, cost_one_lt_top w4_le,
    not_hasDivergentNullProducts w4_le (fun i => le_trans one_le_two (w4_big i))
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsum_w4_small),
    fun σ => by rw [hc]; exact le_self_add, fun t ht => ?_,
    ⟨full.symm, hfull, fun σ hσ => ?_, ?_, fun n hn => ?_⟩, fun r hr σ hcyc hle => ?_⟩
  · obtain ⟨e, rfl⟩ := exists_add_of_le ht
    obtain ⟨K, hK, S, _, hE⟩ := ray4 e
    exact ⟨(perm4 K hK S).symm, by rw [hc, Equiv.symm_symm, hE], perm4_finite_cycles K hK S⟩
  · rw [hc] at hσ
    have := eq_full ((ENNReal.add_right_inj hDtop).1 hσ)
    rw [← Equiv.symm_symm σ, this]
  · refine Set.infinite_of_injective_forall_mem (f := sP)
      (StrictMono.injective (strictMono_nat_of_lt_succ fun k => ?_)) (fun k => ?_)
    · rw [sP_eq, sP_eq, sB_succ]; omega
    · have h := full_fixed k 0 two_pos
      rw [add_zero] at h
      exact (Equiv.symm_apply_eq _).2 h.symm
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    refine ⟨sB k, ?_, fun j hj => ?_⟩
    · rw [minimalPeriod_symm]
      exact full_period k 0 (by omega)
    · rw [minimalPeriod_symm] at hj
      rcases cases4 j with ⟨k', t, ht, rfl⟩ | ⟨k', t, ht, rfl⟩
      · rw [full_period k' t ht] at hj
        obtain rfl : k' = k := by omega
        refine Equiv.Perm.sameCycle_inv.2 ⟨(t : ℤ), ?_⟩
        rw [zpow_natCast, Equiv.Perm.coe_pow, full_iterate k' t ht]
      · rw [full_period_P k' t ht] at hj
        omega
  · rw [hc] at hle ⊢
    have hE := (ENNReal.add_le_add_iff_left hDtop).1 hle
    rw [add_assoc]
    refine add_le_add le_rfl (le_trans (add_le_add le_rfl (le_Δ hr)) (excess_add_Δ_le hE hr ?_))
    intro i
    rw [minimalPeriod_symm]
    exact hcyc i

/-- Permutations with all cycle lengths at most `r` miss `(D + 1 - Δ_r, D + 1]`,
and `Δ_r ≥ 1/(r+1)!`. -/
theorem bounded_cycles_gap (r : ℕ) (hr : 1 ≤ r) :
    (Nat.factorial (r + 1) : ℝ≥0∞)⁻¹ ≤ Δ r ∧
    ∀ σ : Equiv.Perm ℕ, (∀ i, Function.minimalPeriod σ i ∈ Set.Icc 1 r) →
      cost A x4 σ ∉ Set.Ioc (cost A x4 1 + 1 - Δ r) (cost A x4 1 + 1) := by
  refine ⟨le_Δ hr, fun σ hcyc h => ?_⟩
  have hDtop := (cost_one_lt_top w4_le).ne
  have hc : cost A x4 σ = cost A x4 1 + excess A (B w4) σ.symm := cost_X w4_le σ
  have h2 := h.2
  rw [hc] at h2
  have h3 := excess_add_Δ_le ((ENNReal.add_le_add_iff_left hDtop).1 h2) hr
    (fun i => by rw [minimalPeriod_symm]; exact hcyc i)
  refine absurd h.1 (not_lt.2 (ENNReal.le_sub_of_add_le_right
    (ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_add_self h3)) ?_))
  rw [hc, add_assoc]
  exact add_le_add le_rfl h3

/-- The pair of `P_n` costs `1 + 1/n`, strictly above `1` and tending to `1`. -/
theorem pair_weights :
    (∀ k, w4 (sP k) = 1 + 1 / ((k : ℝ≥0) + 2) ∧ 1 < w4 (sP k)) ∧
      Tendsto (fun k => w4 (sP k)) atTop (𝓝 1) := by
  refine ⟨fun k => ⟨w4_P k, by rw [w4_P]; exact lt_add_of_pos_right _ (by positivity)⟩, ?_⟩
  have h : Tendsto (fun k : ℕ => 1 / ((k : ℝ≥0) + 2)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun _ => le_self_add) tendsto_natCast_atTop_atTop)
  simp only [w4_P]
  simpa using h.const_add 1

lemma w4_inf (N : ℕ) : ∃ i, N ≤ i ∧ 1 ≤ w4 i := by
  refine ⟨sP N, ?_, (pair_weights.1 N).2.le⟩
  have := le_start L4 L4_pos (2 * N + 1)
  unfold sP
  omega

/-- In both constructions a permutation of finite cost has only finite cycles. -/
theorem finite_cost_finite_cycles (σ : Equiv.Perm ℕ) (i : ℕ) :
    (cost A x3 σ < ⊤ → 0 < Function.minimalPeriod σ i) ∧
      (cost A x4 σ < ⊤ → 0 < Function.minimalPeriod σ i) :=
  ⟨fun h => finite_cycles_of_cost_lt_top w3_le w3_inf σ h i,
    fun h => finite_cycles_of_cost_lt_top w4_le w4_inf σ h i⟩

/-- In both constructions a sequence of products tending to `0` with distinct column indices
has finite sum, with no restriction on the row indices. -/
theorem distinct_columns_finite_sum (n m : ℕ → ℕ) (hm : Function.Injective m) :
    (Tendsto (fun k => A (n k) * x3 (m k)) atTop (𝓝 0) →
        (∑' k, ((A (n k) * x3 (m k) : ℝ≥0) : ℝ≥0∞)) ≠ ⊤) ∧
      (Tendsto (fun k => A (n k) * x4 (m k)) atTop (𝓝 0) →
        (∑' k, ((A (n k) * x4 (m k) : ℝ≥0) : ℝ≥0∞)) ≠ ⊤) :=
  ⟨sum_null_products_ne_top w3_le (fun i => le_trans (by norm_num) (w3_big i))
      (ne_top_of_le_ne_top (ENNReal.div_ne_top (by simp) (by simp)) tsum_w3_small) n m hm,
    sum_null_products_ne_top w4_le (fun i => le_trans one_le_two (w4_big i))
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsum_w4_small) n m hm⟩

/-- Products below `1`, at most one per column, have sum at most `2D + 3/2`, resp. `2D + 1`. -/
theorem small_products (row : ℕ → ℕ) :
    ∑' i, (if A (row i) * x3 i < 1 then ((A (row i) * x3 i : ℝ≥0) : ℝ≥0∞) else 0)
        ≤ 2 * cost A x3 1 + 3 / 2 ∧
      ∑' i, (if A (row i) * x4 i < 1 then ((A (row i) * x4 i : ℝ≥0) : ℝ≥0∞) else 0)
        ≤ 2 * cost A x4 1 + 1 :=
  ⟨le_trans (sum_small_products_le w3_le (fun i => le_trans (by norm_num) (w3_big i)) row)
      (add_le_add le_rfl tsum_w3_small),
    le_trans (sum_small_products_le w4_le (fun i => le_trans one_le_two (w4_big i)) row)
      (add_le_add le_rfl tsum_w4_small)⟩

/-! ## Robert Young's pair -/

/-- `a i = 2^(2^(i+1))`. -/
noncomputable def aY (i : ℕ) : ℝ≥0 := 2 ^ (2 ^ (i + 1))

/-- `x i = 1 / a (i+1)`. -/
noncomputable def xY (i : ℕ) : ℝ≥0 := (aY (i + 1))⁻¹

/-- The gaps of `x`. -/
noncomputable def bY (i : ℕ) : ℝ≥0 := xY i - xY (i + 1)

/-- The weight of cut `i`. -/
noncomputable def wY (i : ℕ) : ℝ≥0 := bY i * (aY (i + 1) - aY i)

lemma aY_succ (i : ℕ) : aY (i + 1) = aY i ^ 2 := by
  rw [aY, aY, ← pow_mul, ← pow_succ]

lemma four_le_aY (i : ℕ) : 4 ≤ aY i := by
  have h : 2 ^ 1 ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right two_pos (by omega)
  calc (4 : ℝ≥0) = 2 ^ 2 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ one_le_two h

lemma aY_pos (i : ℕ) : 0 < aY i := lt_of_lt_of_le (by norm_num) (four_le_aY i)

lemma aY_strictMono : StrictMono aY :=
  strictMono_nat_of_lt_succ fun i => by
    have h1 : 1 < aY i := lt_of_lt_of_le (by norm_num) (four_le_aY i)
    rw [aY_succ]
    calc aY i = aY i ^ 1 := (pow_one _).symm
      _ < aY i ^ 2 := pow_lt_pow_right₀ h1 one_lt_two

lemma le_aY (i : ℕ) : (i : ℝ≥0) ≤ aY i := by
  have h : i ≤ 2 ^ (2 ^ (i + 1)) := by
    have h1 := Nat.lt_two_pow_self (n := i + 1)
    have h2 := Nat.lt_two_pow_self (n := 2 ^ (i + 1))
    omega
  unfold aY
  exact_mod_cast h

lemma aY_tendsto : Tendsto aY atTop atTop := tendsto_atTop_mono le_aY tendsto_natCast_atTop_atTop

lemma xY_strictAnti : StrictAnti xY :=
  strictAnti_nat_of_succ_lt fun i => inv_strictAnti₀ (aY_pos _) (aY_strictMono (by omega))

lemma xY_tendsto : Tendsto xY atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (aY_tendsto.comp (tendsto_add_atTop_nat 1))

lemma xY_le (i : ℕ) : xY i ≤ (1 / 2) ^ i := by
  rw [xY, one_div, inv_pow]
  refine inv_anti₀ (by positivity) ?_
  have h : i ≤ 2 ^ (i + 1 + 1) := by
    have := Nat.lt_two_pow_self (n := i + 1 + 1); omega
  exact pow_le_pow_right₀ one_le_two h

lemma summable_bY : Summable bY :=
  NNReal.summable_of_le (fun i => le_trans tsub_le_self (xY_le i)) summable_half

lemma tail_bY : tail bY = xY := by
  funext m
  have h : HasSum (fun i => bY (i + m)) (xY m) := by
    rw [NNReal.hasSum_iff_tendsto_nat]
    have tel : ∀ N, ∑ i ∈ range N, bY (i + m) + xY (N + m) = xY m := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, add_assoc, show N + 1 + m = N + m + 1 by omega, bY,
          tsub_add_cancel_of_le (xY_strictAnti.antitone (Nat.le_succ _)), ih]
    have h1 : Tendsto (fun N => xY m - xY (N + m)) atTop (𝓝 (xY m - 0)) :=
      tendsto_const_nhds.sub (xY_tendsto.comp (tendsto_add_atTop_nat m))
    rw [tsub_zero] at h1
    exact h1.congr fun N => by rw [← tel N, add_tsub_cancel_right]
  exact h.tsum_eq

lemma young_cost (σ : Equiv.Perm ℕ) : cost aY xY σ = cost aY xY 1 + excess aY bY σ.symm := by
  rw [← tail_bY]
  exact cost_eq_add_excess aY_strictMono.monotone summable_bY σ

lemma young_D : cost aY xY 1 < ⊤ := by
  have h : ∀ i, aY i * xY i ≤ (1 / 2) ^ i := by
    intro i
    have e : aY i * xY i = (aY i)⁻¹ := by
      have := (aY_pos i).ne'
      rw [xY, aY_succ]; field_simp
    rw [e, one_div, inv_pow]
    refine inv_anti₀ (by positivity) ?_
    have h : i ≤ 2 ^ (i + 1) := by have := Nat.lt_two_pow_self (n := i + 1); omega
    exact pow_le_pow_right₀ one_le_two h
  exact (ENNReal.tsum_coe_ne_top_iff_summable.2
    (NNReal.summable_of_le h summable_half)).lt_top

lemma coe_bY (i : ℕ) : (bY i : ℝ) = ((aY i : ℝ) ^ 2)⁻¹ - ((aY i : ℝ) ^ 4)⁻¹ := by
  rw [bY, NNReal.coe_sub (xY_strictAnti.antitone (Nat.le_succ i)), xY, xY, aY_succ (i + 1),
    aY_succ i]
  push_cast
  ring

/-- `w i = (1 - 1/a i)(1 - 1/a (i+1))`. -/
lemma coe_wY (i : ℕ) : (wY i : ℝ) = (1 - (aY i : ℝ)⁻¹) * (1 - (aY (i + 1) : ℝ)⁻¹) := by
  have h : (aY i : ℝ) ≠ 0 := by exact_mod_cast (aY_pos i).ne'
  rw [wY, NNReal.coe_mul, NNReal.coe_sub (aY_strictMono.monotone (Nat.le_succ i)), coe_bY,
    aY_succ]
  push_cast
  field_simp

lemma aY_zero : aY 0 = 4 := by norm_num [aY]
lemma aY_one : aY 1 = 16 := by norm_num [aY]
lemma aY_two : aY 2 = 256 := by norm_num [aY]
lemma aY_three : aY 3 = 65536 := by norm_num [aY]

lemma wY_zero : (wY 0 : ℝ) = 45 / 64 := by
  rw [coe_wY, zero_add, aY_zero, aY_one]; push_cast; norm_num

lemma wY_two : (wY 2 : ℝ) = (1 - 1 / 256) * (1 - 1 / 65536) := by
  rw [coe_wY, show 2 + 1 = 3 from rfl, aY_two, aY_three]; push_cast; norm_num

lemma wY_strictMono : StrictMono wY :=
  strictMono_nat_of_lt_succ fun i => by
    have h : ∀ i, (0 : ℝ) < 1 - (aY i : ℝ)⁻¹ := fun i => by
      have h4 : (4 : ℝ) ≤ aY i := by exact_mod_cast four_le_aY i
      have := inv_anti₀ (by norm_num) h4
      linarith
    have m : ∀ i, 1 - (aY i : ℝ)⁻¹ < 1 - (aY (i + 1) : ℝ)⁻¹ := fun i => by
      have h1 : (aY i : ℝ) < aY (i + 1) := by exact_mod_cast aY_strictMono (Nat.lt_succ_self i)
      have h2 : (0 : ℝ) < aY i := by exact_mod_cast aY_pos i
      have := inv_strictAnti₀ h2 h1
      linarith
    rw [← NNReal.coe_lt_coe, coe_wY, coe_wY]
    exact mul_lt_mul'' (m i) (m (i + 1)) (h i).le (h (i + 1)).le

lemma wY_lt_one (i : ℕ) : wY i < 1 := by
  have h : ∀ i, (0 : ℝ) < (aY i : ℝ)⁻¹ ∧ (aY i : ℝ)⁻¹ < 1 := fun i => by
    have h4 : (4 : ℝ) ≤ aY i := by exact_mod_cast four_le_aY i
    have := inv_anti₀ (by norm_num) h4
    exact ⟨inv_pos.2 (by linarith), by linarith⟩
  rw [← NNReal.coe_lt_coe, coe_wY, NNReal.coe_one]
  have := (h i)
  have := (h (i + 1))
  nlinarith

lemma wY_tendsto : Tendsto wY atTop (𝓝 1) := by
  have h : Tendsto (fun i => (aY i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp aY_tendsto
  have h' := NNReal.tendsto_coe.2 h
  have h'' := h'.comp (tendsto_add_atTop_nat 1)
  rw [← NNReal.tendsto_coe]
  have := (h'.const_sub 1).mul (h''.const_sub 1)
  simp only [NNReal.coe_zero, sub_zero, mul_one] at this
  refine this.congr fun i => ?_
  rw [coe_wY]; simp

/-- A swap of `i` with a point at least two steps away costs more than `2`. -/
lemma young_jump (i : ℕ) :
    ((bY i * (aY (i + 2) - aY i) : ℝ≥0) : ℝ)
        = ((aY i : ℝ) ^ 2 - 1) * (1 - ((aY i : ℝ) ^ 3)⁻¹) ∧
      2 < bY i * (aY (i + 2) - aY i) := by
  have h0 : (aY i : ℝ) ≠ 0 := by exact_mod_cast (aY_pos i).ne'
  have e : ((bY i * (aY (i + 2) - aY i) : ℝ≥0) : ℝ)
      = ((aY i : ℝ) ^ 2 - 1) * (1 - ((aY i : ℝ) ^ 3)⁻¹) := by
    rw [NNReal.coe_mul, NNReal.coe_sub (aY_strictMono.monotone (by omega)), coe_bY,
      aY_succ (i + 1), aY_succ i]
    push_cast
    field_simp
  refine ⟨e, ?_⟩
  rw [← NNReal.coe_lt_coe, e, NNReal.coe_ofNat]
  have h4 : (4 : ℝ) ≤ aY i := by exact_mod_cast four_le_aY i
  have h1 : ((aY i : ℝ) ^ 3)⁻¹ ≤ (4 ^ 3 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) h4 3)
  have h2 : (15 : ℝ) ≤ (aY i : ℝ) ^ 2 - 1 := by nlinarith
  nlinarith

/-- The excess of the three-cycle `0 ↦ 1 ↦ 2 ↦ 0` (column to row). -/
noncomputable def T : ℝ≥0 := wY 0 + (aY 2 - aY 0) * bY 1

/-- The three-cycle of the comparison. -/
def cycY : Equiv.Perm ℕ := Equiv.swap 0 2 * Equiv.swap 0 1

lemma excess_cycY : excess aY bY cycY = T := by
  have h0 : cycY 0 = 1 := by decide
  have h1 : cycY 1 = 2 := by decide
  have h2 : cycY 2 = 0 := by decide
  have hfix : ∀ m, 3 ≤ m → cycY m = m := by
    intro m hm
    rw [cycY, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by omega : m ≠ 0) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega : m ≠ 0) (by omega)]
  have hz : ∀ i, i ∉ range 2 → ((bY i * head aY cycY i : ℝ≥0) : ℝ≥0∞) = 0 := by
    intro i hi
    have hi' : 2 ≤ i := by simp only [mem_range] at hi; omega
    rw [head_eq_zero, mul_zero, ENNReal.coe_zero]
    intro m hm
    rcases m with _ | _ | _ | m
    · rw [h0]; omega
    · show cycY 1 ≤ i; rw [h1]; omega
    · show cycY 2 ≤ i; rw [h2]; omega
    · rw [hfix _ (by omega)]; exact hm
  rw [excess, tsum_eq_sum hz, ← ENNReal.ofNNReal_finsetSum, sum_range_succ, sum_range_one]
  congr 1
  have e0 : head aY cycY 0 = aY 1 - aY 0 := by simp [head, h0]
  have e1 : head aY cycY 1 = aY 2 - aY 0 := by
    simp only [head, sum_range_succ, sum_range_zero, zero_add, h0, h1]
    rw [add_comm (aY 0), add_tsub_add_eq_tsub_left]
  rw [e0, e1, T, wY, mul_comm (bY 1)]

lemma T_bounds : 1 < T ∧ T < wY 0 + wY 2 ∧ wY 0 + wY 2 < 2 := by
  have h2 : ((aY 2 - aY 0 : ℝ≥0) : ℝ) = 252 := by
    rw [NNReal.coe_sub (aY_strictMono.monotone (by omega)), aY_two, aY_zero]; push_cast; norm_num
  have hb : (bY 1 : ℝ) = 1 / 256 - 1 / 65536 := by
    rw [coe_bY, aY_one]; push_cast; norm_num
  have hT : (T : ℝ) = 45 / 64 + 252 * (1 / 256 - 1 / 65536) := by
    rw [T, NNReal.coe_add, NNReal.coe_mul, h2, hb, wY_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, hT, NNReal.coe_one]; norm_num
  · rw [← NNReal.coe_lt_coe, NNReal.coe_add, hT, wY_zero, wY_two]; norm_num
  · rw [← NNReal.coe_lt_coe, NNReal.coe_add, wY_zero, wY_two, NNReal.coe_ofNat]; norm_num

/-- Every non-identity permutation costs at least `D + w 0`. -/
lemma young_gap (σ : Equiv.Perm ℕ) (hσ : σ ≠ 1) :
    cost aY xY 1 + (wY 0 : ℝ≥0∞) ≤ cost aY xY σ := by
  rw [young_cost σ]
  refine add_le_add le_rfl ?_
  have : ∃ i m, m ≤ i ∧ i < σ.symm m := by
    by_contra h
    push Not at h
    refine hσ (Equiv.ext fun n => ?_)
    have : σ.symm n = n :=
      fixed_of_cuts (fun m hm => by
        have := h (n - 1) m (by omega); omega) (h n)
    exact ((Equiv.symm_apply_eq σ).1 this).symm
  obtain ⟨i, m, hm, hi⟩ := this
  refine le_trans ?_ (cross_le aY_strictMono.monotone bY σ.symm hm hi)
  exact ENNReal.coe_le_coe.2 (wY_strictMono.monotone (Nat.zero_le i))

lemma young_no_involution (σ : Equiv.Perm ℕ) (hσ : Function.Involutive σ) :
    cost aY xY σ ≠ cost aY xY 1 + T := by
  intro h
  have hsymm : σ.symm = σ :=
    Equiv.ext fun i => (Equiv.symm_apply_eq σ).2 (hσ i).symm
  rw [young_cost, hsymm] at h
  have hE : excess aY bY σ = T := (ENNReal.add_right_inj young_D.ne).1 h
  have hadj : ∀ i, σ i ≤ i + 1 := by
    intro i
    by_contra hc
    have h1 := jump_le aY_strictMono.monotone bY σ (i := i) (by omega)
    rw [hE, ENNReal.coe_le_coe] at h1
    have h2 : T < 2 := lt_trans T_bounds.2.1 T_bounds.2.2
    exact absurd (lt_of_lt_of_le (young_jump i).2 h1) (not_lt.2 h2.le)
  have hterm : ∀ i, bY i * head aY σ i = if σ i = i + 1 then wY i else 0 :=
    adjacent_involution_term aY bY σ hσ hadj
  by_cases htwo : ∃ i j, i < j ∧ σ i = i + 1 ∧ σ j = j + 1
  · obtain ⟨i, j, hij, hi, hj⟩ := htwo
    have hj2 : i + 2 ≤ j := by
      by_contra hc
      have e : j = i + 1 := by omega
      have h1 := hσ i
      rw [hi, ← e, hj] at h1
      omega
    have h1 : ∑ k ∈ ({i, j} : Finset ℕ), ((bY k * head aY σ k : ℝ≥0) : ℝ≥0∞)
        ≤ excess aY bY σ := ENNReal.sum_le_tsum _
    rw [sum_pair hij.ne, hterm, hterm, ite_eq_left hi, ite_eq_left hj, hE, ← ENNReal.coe_add,
      ENNReal.coe_le_coe] at h1
    refine absurd (lt_of_lt_of_le T_bounds.2.1 (le_trans (add_le_add
      (wY_strictMono.monotone (Nat.zero_le i)) (wY_strictMono.monotone ?_)) h1)) (lt_irrefl _)
    omega
  · have h1 : excess aY bY σ ≤ 1 := by
      by_cases hone : ∃ i, σ i = i + 1
      · obtain ⟨i, hi⟩ := hone
        rw [excess, tsum_eq_single i]
        · rw [hterm, ite_eq_left hi]
          exact_mod_cast (wY_lt_one i).le
        · intro k hk
          rw [hterm, ite_eq_right, ENNReal.coe_zero]
          intro hk'
          rcases lt_or_gt_of_ne hk with h | h
          · exact htwo ⟨k, i, h, hk', hi⟩
          · exact htwo ⟨i, k, h, hi, hk'⟩
      · push Not at hone
        have : excess aY bY σ = 0 :=
          ENNReal.tsum_eq_zero.2 fun k => by rw [hterm, ite_eq_right (hone k), ENNReal.coe_zero]
        rw [this]; exact zero_le
    rw [hE] at h1
    exact absurd T_bounds.1 (not_lt.2 (by exact_mod_cast h1))

lemma young_finite_support (σ : Equiv.Perm ℕ) (hσ : cost aY xY σ < ⊤) :
    ∃ N, ∀ n, N ≤ n → σ.symm n = n := by
  set τ := σ.symm with hτ
  have hc : ∑' m, ((aY (τ m) * xY m : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := by
    have e : ∑' m, ((aY (τ m) * xY m : ℝ≥0) : ℝ≥0∞) = cost aY xY σ := by
      rw [cost, ← Equiv.tsum_eq τ (fun i => ((aY i * xY (σ i) : ℝ≥0) : ℝ≥0∞))]
      simp [hτ]
    rw [e]; exact hσ.ne
  have hfin := ENNReal.finite_const_le_of_tsum_ne_top hc (ε := 1) one_ne_zero
  have hsub : {m | m < τ m} ⊆ {m | (1 : ℝ≥0∞) ≤ ((aY (τ m) * xY m : ℝ≥0) : ℝ≥0∞)} := by
    intro m hm
    have h1 : (1 : ℝ≥0) ≤ aY (τ m) * xY m := by
      rw [xY, ← div_eq_mul_inv, one_le_div (aY_pos _)]
      exact aY_strictMono.monotone hm
    exact_mod_cast h1
  obtain ⟨M, hM⟩ := ((hfin.subset hsub).image τ).bddAbove
  refine ⟨M + 2, fun n hn => ?_⟩
  have inv : ∀ k, M + 1 ≤ k → ∀ m < k, τ m < k := by
    intro k hk m hm
    by_cases h : m < τ m
    · have := hM (Set.mem_image_of_mem τ h)
      omega
    · omega
  refine fixed_of_cuts (inv n (by omega)) fun m hm => ?_
  have := inv (n + 1) (by omega) m (by omega)
  omega

lemma young_countable : {v : ℝ≥0∞ | (∃ σ, cost aY xY σ = v) ∧ v < ⊤}.Countable := by
  have h : {τ : Equiv.Perm ℕ | ∃ N, ∀ n, N ≤ n → τ n = n}.Countable := by
    rw [Set.ofPred_exists]
    refine Set.countable_iUnion fun N => ?_
    refine Set.MapsTo.countable_of_injOn (f := fun τ : Equiv.Perm ℕ => fun i : Fin N => τ i.val)
      (Set.mapsTo_univ _ _) (fun τ hτ τ' hτ' e => Equiv.ext fun n => ?_) Set.countable_univ
    by_cases hn : n < N
    · exact congrFun e ⟨n, hn⟩
    · rw [hτ n (not_lt.1 hn), hτ' n (not_lt.1 hn)]
  refine (h.image fun τ => cost aY xY τ.symm).mono ?_
  rintro v ⟨⟨σ, rfl⟩, hv⟩
  exact ⟨σ.symm, young_finite_support σ hv, by simp⟩

/-- **Young's pair.** The cut weights increase from `45/64` to `1`, the sums miss
`(D, D + 45/64)`, there are only countably many finite sums, and a three-cycle gives a sum
that no involution gives. -/
theorem young_example :
    IsStrictPair aY xY ∧ cost aY xY 1 < ⊤ ∧
    (StrictMono wY ∧ wY 0 = 45 / 64 ∧ Tendsto wY atTop (𝓝 1)) ∧
    (∀ σ : Equiv.Perm ℕ, σ ≠ 1 → cost aY xY 1 + 45 / 64 ≤ cost aY xY σ) ∧
    cost aY xY (Equiv.swap 0 1) = cost aY xY 1 + 45 / 64 ∧
    Set.range (cost aY xY) ≠ Set.Ici (cost aY xY 1) ∧
    {v : ℝ≥0∞ | v ∈ Set.range (cost aY xY) ∧ v < ⊤}.Countable ∧
    (1 < T ∧ T < wY 0 + wY 2 ∧ wY 0 + wY 2 < 2) ∧
    (∃ σ : Equiv.Perm ℕ, cost aY xY σ = cost aY xY 1 + T) ∧
    (∀ σ : Equiv.Perm ℕ, Function.Involutive σ → cost aY xY σ ≠ cost aY xY 1 + T) := by
  have hw0 : wY 0 = 45 / 64 := by
    rw [← NNReal.coe_inj, wY_zero]; push_cast; rfl
  have hw0' : (wY 0 : ℝ≥0∞) = 45 / 64 := by
    rw [hw0, ENNReal.coe_div (by norm_num)]; simp
  have hD := young_D.ne
  refine ⟨⟨fun i => ⟨aY_pos i, inv_pos.2 (aY_pos _)⟩, aY_strictMono, aY_tendsto, xY_strictAnti,
    xY_tendsto⟩, young_D, ⟨wY_strictMono, hw0, wY_tendsto⟩, fun σ hσ => hw0' ▸ young_gap σ hσ,
    ?_, fun hray => ?_, young_countable, T_bounds,
    ⟨cycY.symm, by rw [young_cost, Equiv.symm_symm, excess_cycY]⟩, young_no_involution⟩
  · rw [cost_swap aY_strictMono.monotone xY_strictAnti.antitone Nat.zero_lt_one, ← hw0',
      wY, bY, zero_add, mul_comm]
  · have hpos : (wY 0 : ℝ≥0∞) / 2 ≠ 0 := by
      refine (ENNReal.div_pos ?_ (by simp)).ne'
      rw [Ne, ENNReal.coe_eq_zero, hw0]; norm_num
    have hmem : cost aY xY 1 + (wY 0 : ℝ≥0∞) / 2 ∈ Set.Ici (cost aY xY 1) :=
      Set.mem_Ici.2 le_self_add
    rw [← hray] at hmem
    obtain ⟨σ, hσ⟩ := hmem
    by_cases h1 : σ = 1
    · subst h1
      exact (ENNReal.lt_add_right hD hpos).ne hσ
    · have h2 := young_gap σ h1
      rw [hσ, ENNReal.add_le_add_iff_left hD] at h2
      refine absurd h2 (not_le.2 (ENNReal.half_lt_self ?_ ENNReal.coe_ne_top))
      rw [Ne, ENNReal.coe_eq_zero, hw0]; norm_num

/-! ## The two questions -/

/-- **Question 1 has a negative answer**: the sums fill `[D, ∞]` but condition (2) fails.
The row sequence consists of integers. -/
theorem question_one_negative :
    ∃ (a : ℕ → ℕ) (x : ℕ → ℝ≥0), IsStrictPair (fun i => a i) x ∧
      cost (fun i => a i) x 1 < ⊤ ∧
      Set.range (cost (fun i => a i) x) = Set.Ici (cost (fun i => a i) x 1) ∧
      ¬ HasDivergentNullProducts (fun i => a i) x := by
  refine ⟨aN, x3, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := three_cycle_construction
  refine ⟨h1, h2, Set.Subset.antisymm ?_ fun t ht => ?_, h3⟩
  · rintro _ ⟨σ, rfl⟩; exact h4 σ
  · obtain ⟨σ, -, h, -⟩ := h5 t ht; exact ⟨σ, h⟩

/-- **The Note has a negative answer on a full ray**, for both constructions: the sums fill
`[D, ∞]` but involutions do not give all of them. -/
theorem note_negative :
    ∀ x ∈ ({x3, x4} : Set (ℕ → ℝ≥0)),
      Set.range (cost A x) = Set.Ici (cost A x 1) ∧
      cost A x '' {σ | Function.Involutive σ} ≠ Set.range (cost A x) := by
  rintro x (rfl | rfl)
  · obtain ⟨-, -, -, h4, h5, -⟩ := three_cycle_construction
    refine ⟨Set.Subset.antisymm (by rintro _ ⟨σ, rfl⟩; exact h4 σ) fun t ht => ?_, fun h => ?_⟩
    · obtain ⟨σ, -, h, -⟩ := h5 t ht; exact ⟨σ, h⟩
    · obtain ⟨⟨σ, hσ⟩, hn⟩ := three_cycle_eleven_quarters
      have : cost A x3 σ ∈ Set.range (cost A x3) := ⟨σ, rfl⟩
      rw [← h] at this
      obtain ⟨σ', hσ', e⟩ := this
      exact hn σ' hσ' (e.trans hσ)
  · have hD := (cost_one_lt_top w4_le).ne
    have hc : ∀ σ : Equiv.Perm ℕ, cost A x4 σ = cost A x4 1 + excess A (B w4) σ.symm :=
      cost_X w4_le
    refine ⟨Set.Subset.antisymm (by rintro _ ⟨σ, rfl⟩; exact Set.mem_Ici.2 (hc σ ▸ le_self_add))
      fun t ht => ?_, fun h => ?_⟩
    · obtain ⟨e, rfl⟩ := exists_add_of_le (Set.mem_Ici.1 ht)
      obtain ⟨K, hK, S, _, hE⟩ := ray4 e
      exact ⟨(perm4 K hK S).symm, by rw [hc, Equiv.symm_symm, hE]⟩
    · have : cost A x4 1 + 1 ∈ Set.range (cost A x4) :=
        ⟨full.symm, by rw [hc, Equiv.symm_symm, excess_full]⟩
      rw [← h] at this
      obtain ⟨σ, hσ, e⟩ := this
      have hsymm : σ.symm = σ := Equiv.ext fun i => (Equiv.symm_apply_eq σ).2 (hσ i).symm
      rw [hc, hsymm] at e
      have hfull := eq_full ((ENNReal.add_right_inj hD).1 e)
      have h2 := hσ (sB 1)
      rw [hfull] at h2
      have h3 := full_iterate 1 2 (by omega)
      change full (full (sB 1)) = sB 1 + 2 at h3
      omega

-- a_m ≤ 1 + 8/7 d_{m-1}
lemma gap_A (i : ℕ) : (7 : ℝ≥0) * A (i+1) ≤ 7 + 8 * G i := by
  induction i with
  | zero =>
    have a0 : A 0 = 1 := by simp [A, aN]
    rw [A_succ, a0, G_zero]; norm_num
  | succ i ih =>
    have h8 : 8 * G i ≤ G (i+1) := by
      rw [G, G]; exact_mod_cast eight_dN i
    rw [A_succ (i+1), mul_add]
    calc 7 * A (i+1) + 7 * G (i+1) ≤ (7 + 8 * G i) + 7 * G (i+1) := add_le_add ih le_rfl
      _ ≤ (7 + G (i+1)) + 7 * G (i+1) := add_le_add (add_le_add le_rfl h8) le_rfl
      _ = _ := by ring

-- x_m ≤ 24/(7 d_m)
lemma gap_X {w : ℕ → ℝ≥0} (hw : ∀ i, w i ≤ 3) (m : ℕ) : X w m ≤ 24 / (7 * G m) := by
  have h : ∀ i, B w (i+m) ≤ 3 / G m * (1/8)^i := by
    intro i
    rw [B, div_pow, one_pow, div_mul_div_comm, mul_one]
    exact div_le_div₀ (zero_le) (hw _) (mul_pos (G_pos m) (by positivity)) (G_grow m i)
  have hs : Summable (fun i => (1/8 : ℝ≥0)^i) := NNReal.summable_geometric (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
  have ht : ∑' i, (1/8 : ℝ≥0)^i = 8/7 := by
    rw [← NNReal.coe_inj, NNReal.coe_tsum]; push_cast
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  refine le_trans (Summable.tsum_le_tsum h (NNReal.summable_nat_add _ (summable_B hw) m) (hs.mul_left _)) ?_
  rw [tsum_mul_left, ht]
  apply le_of_eq; rw [← NNReal.coe_inj]; push_cast; ring

-- W = 3/2 exactly
lemma gap_W : (∑' i, if w3 i < 1 then (w3 i : ℝ≥0∞) else 0) = 3 / 2 := by
  refine le_antisymm tsum_w3_small ?_
  have hinj : Function.Injective (fun k : ℕ => 4*k+3) := fun a b h => by simp only at h; omega
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hinj _)
  have h : ∀ k : ℕ, (if w3 (4*k+3) < 1 then (w3 (4*k+3) : ℝ≥0∞) else 0) = ((3/4 * (1/2)^k : ℝ≥0) : ℝ≥0∞) := by
    intro k
    have hm : (4*k+3) % 4 = 3 := by omega
    rw [ite_eq_left (w3_mod_lt_one hm), w3_mod hm, show (4*k+3)/4 = k by omega, pow_succ]
    congr 1; rw [← NNReal.coe_inj]; push_cast; ring
  rw [tsum_congr h, ← ENNReal.coe_tsum (summable_half.mul_left _), tsum_mul_left, tsum_half]
  have e : (3/4 * 2 : ℝ≥0) = 3/2 := by rw [← NNReal.coe_inj]; push_cast; norm_num
  rw [e, ENNReal.coe_div two_ne_zero]; simp

-- s_n ≥ n(n-1)/2  (paper s_n = sB (n-2) + 1)
lemma gap_s (k : ℕ) : (k+2) * (k+1) ≤ 2 * (sB k + 1) := by
  rcases k with _|k
  · simp
  · have := sB_lower (k+1); nlinarith

-- general §2 identity for every strict pair
lemma gap_sec2 {a x : ℕ → ℝ≥0} (h : IsStrictPair a x) (σ : Equiv.Perm ℕ) :
    cost a x σ = cost a x 1 + excess a (fun i => x i - x (i+1)) σ.symm := by
  obtain ⟨-, ha, -, hx, hx0⟩ := h
  have hs : ∀ m, HasSum (fun i => x (i+m) - x (i+m+1)) (x m) := by
    intro m
    rw [NNReal.hasSum_iff_tendsto_nat]
    have tel : ∀ N, ∑ i ∈ range N, (x (i+m) - x (i+m+1)) + x (N + m) = x m := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, add_assoc, show N + 1 + m = N + m + 1 by omega,
          tsub_add_cancel_of_le (hx.antitone (Nat.le_succ _)), ih]
    have h1 : Tendsto (fun N => x m - x (N + m)) atTop (𝓝 (x m - 0)) :=
      tendsto_const_nhds.sub (hx0.comp (tendsto_add_atTop_nat m))
    rw [tsub_zero] at h1
    exact h1.congr fun N => by rw [← tel N, add_tsub_cancel_right]
  have ht : tail (fun i => x i - x (i+1)) = x := funext fun m => (hs m).tsum_eq
  have hsum : Summable (fun i => x i - x (i+1)) := by simpa using (hs 0).summable
  have := cost_eq_add_excess ha.monotone hsum σ
  rwa [ht] at this

-- §4: between preserved cuts a permutation of excess ≤ 1 is a single cycle
lemma gap_interval {τ : Equiv.Perm ℕ} (h : excess A (B w4) τ ≤ 1) (u v : ℕ)
    (hu : ∀ m < u, τ m < u) (huv : u ≤ v) (hv : ∀ m ≤ v, τ m ≤ v)
    (hcross : ∀ i, u ≤ i → i < v → ¬ ∀ m ≤ i, τ m ≤ i) :
    (∀ i, u ≤ i → i < v → τ i = i + 1) ∧ τ v = u := by
  have h1 : ∀ i, u ≤ i → i < v → τ i = i + 1 := by
    intro i hi hiv
    refine crossed4 h (fun h0 => hcross i hi hiv ?_)
    intro m hm
    by_contra hc
    have hle := le_head A_mono τ hm
    rw [h0] at hle
    have := A_strictMono (not_le.1 hc)
    exact absurd (tsub_eq_zero_iff_le.1 (le_antisymm hle zero_le)) (not_le.2 this)
  refine ⟨h1, ?_⟩
  obtain ⟨m, hm⟩ := τ.surjective u
  have hmu : u ≤ m := by
    by_contra hc
    have := hu m (by omega); omega
  have hmv : m ≤ v := by
    by_contra hc
    have himg : (range (v+1)).image τ = range (v+1) := by
      refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_image_range, card_range])
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hy
      have := hv n (by simpa [Nat.lt_succ_iff] using hn)
      exact mem_range.2 (by omega)
    have : u ∈ (range (v+1)).image τ := by rw [himg]; exact mem_range.2 (by omega)
    obtain ⟨n, hn, e⟩ := mem_image.1 this
    have := τ.injective (e.trans hm.symm)
    have := mem_range.1 hn; omega
  rcases eq_or_lt_of_le hmv with rfl | hlt
  · exact hm
  · have := h1 m hmu hlt; omega

-- a_m ≤ 2 d_{m-1}, block differences ≤ 8/7 d_i, a_m x_m ≤ 48/7 2^{1-2m}
lemma gap_A2 (i : ℕ) : A (i+1) ≤ 2 * G i := by
  rw [A_succ, two_mul]; exact add_le_add (A_le_G i) le_rfl
lemma gap_87 (s i : ℕ) : (7:ℝ≥0) * (A (i+1) - A s) ≤ 8 * G i := by
  rw [mul_tsub]
  refine tsub_le_iff_left.2 (le_trans (gap_A i) (add_le_add ?_ le_rfl))
  calc (7:ℝ≥0) = 7 * 1 := by ring
    _ ≤ 7 * A s := mul_le_mul_right (one_le_A s) _
lemma gap_AX {w : ℕ → ℝ≥0} (hw : ∀ i, w i ≤ 3) (i : ℕ) :
    A (i+1) * X w (i+1) ≤ 48/7 * (1/2)^(2*(i+1)+1) := by
  refine le_trans (mul_le_mul' (gap_A2 i) (gap_X hw (i+1))) (le_of_eq ?_)
  have e : G (i+1) = G i * 2^(2*(i+1)+1) := by rw [G_succ, show 2*(i+1)+1 = 2*i+3 by ring]
  have h0 := (G_pos i).ne'
  rw [e, div_pow, one_pow]; field_simp; ring

lemma review_ratio (i : ℕ) : G (i+1) / (2 * G i) ≤ A (i+2) / A (i+1) := by
  have h0 : (0:ℝ≥0) < A (i+1) := lt_of_lt_of_le one_pos (one_le_A _)
  rw [div_le_div_iff₀ (mul_pos two_pos (G_pos i)) h0]
  have h1 : A (i+1) ≤ 2 * G i := by rw [A_succ, two_mul]; exact add_le_add (A_le_G i) le_rfl
  have h2 : G (i+1) ≤ A (i+2) := by rw [A_succ (i+1)]; exact le_add_self
  exact mul_le_mul' h2 h1
lemma review_T : (T:ℝ) = 45/64 + (1-4/256)*(1-1/256) := by
  have h2 : ((aY 2 - aY 0 : ℝ≥0) : ℝ) = 252 := by
    rw [NNReal.coe_sub (aY_strictMono.monotone (by omega)), aY_two, aY_zero]; push_cast; norm_num
  rw [T, NNReal.coe_add, NNReal.coe_mul, h2, coe_bY, aY_one, wY_zero]; push_cast; norm_num

end ErdosWeissDotProducts
