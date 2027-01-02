import Conjectures.ChromaticTuranSecondLayer.Edge
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# The blocks in the written description

The path block with one edge is the pentagon, and the path block with two edges is the three-part
block given by a list of seven removed edges. The number of blocks of every kind is computed.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset

/-- The graph on the cells of a block with `c` exceptional vertices. -/
abbrev blockGraph (c : ℕ) : SimpleGraph {x // x ∈ cells c} := cellGraph.comap Subtype.val

/-- The positions of the cells of the pentagon around the cycle. -/
def pentagonCell : Fin 5 → Cell :=
  ![Sum.inl (0, {0}), Sum.inl (1, {0}), Sum.inl (0, ∅), Sum.inr 0, Sum.inl (1, ∅)]

lemma iso_of_cells {c m : ℕ} {H : SimpleGraph (Fin m)} (f : Fin m → Cell)
    (h1 : ∀ i, f i ∈ cells c) (h2 : ∀ x ∈ cells c, ∃ i, f i = x) (h3 : Function.Injective f)
    (h4 : ∀ i j, H.Adj i j ↔ cellAdj (f i) (f j)) : Nonempty (blockGraph c ≃g H) := by
  let e : Fin m ≃ {x // x ∈ cells c} := Equiv.ofBijective (fun i => ⟨f i, h1 i⟩)
    ⟨fun i j h => h3 (congrArg Subtype.val h), fun x => by
      obtain ⟨i, hi⟩ := h2 x.1 x.2; exact ⟨i, Subtype.ext hi⟩⟩
  exact ⟨(⟨e, fun {i j} => (h4 i j).symm⟩ : H ≃g blockGraph c).symm⟩

/-- **The block with one exceptional vertex is a pentagon.** -/
theorem pentagon_block : Nonempty (blockGraph 1 ≃g SimpleGraph.cycleGraph 5) :=
  iso_of_cells pentagonCell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The part, `1`, `2` or `3`, of each of the eleven vertices of the written three-part block, in
the order `o₁, b₁, o₂, a₂, b₂, c₂, o₃, a₃, b₃, x, y`, where `o` denotes ordinary vertices. The
vertices `x` and `y` are outside the parts. -/
def triPart : Fin 11 → ℕ := ![1, 1, 2, 2, 2, 2, 3, 3, 3, 0, 0]

/-- The seven removed edges of the written three-part block. -/
def triRemoved : Finset (Fin 11 × Fin 11) :=
  {(3, 7), (3, 8), (4, 7), (4, 8), (1, 4), (1, 5), (1, 8)}

/-- The edges at `x` and `y` of the written three-part block. -/
def triExtra : Finset (Fin 11 × Fin 11) :=
  {(0, 9), (1, 9), (3, 9), (4, 9), (7, 9), (8, 9), (6, 10), (8, 10), (1, 10), (4, 10), (5, 10), (9, 10)}

/-- The three-part block as written: all edges between the parts except the seven removed ones, and
two adjacent vertices with prescribed neighbors. -/
def triBlock : SimpleGraph (Fin 11) := SimpleGraph.fromRel fun i j =>
  (i.val < 9 ∧ j.val < 9 ∧ triPart i < triPart j ∧ (i, j) ∉ triRemoved) ∨ (i, j) ∈ triExtra

instance : DecidableRel triBlock.Adj := fun i j => by
  unfold triBlock; rw [SimpleGraph.fromRel_adj]; infer_instance

/-- The cells of the vertices of the written three-part block. -/
def triCell : Fin 11 → Cell :=
  ![Sum.inl (0, {0}), Sum.inl (0, ∅), Sum.inl (1, {0, 1}), Sum.inl (1, {0}), Sum.inl (1, ∅),
    Sum.inl (1, {1}), Sum.inl (2, {1}), Sum.inl (2, {0}), Sum.inl (2, ∅), Sum.inr 1, Sum.inr 0]

/-- **The block with two exceptional vertices is the written three-part block.** -/
theorem three_part_block : Nonempty (blockGraph 2 ≃g triBlock) :=
  iso_of_cells triCell (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

section Degrees

open scoped Classical in
/-- The linear cost in terms of the degree sum of the distinguished clique: minimizing the cost over
the cliques of a graph maximizes the degree sum. -/
theorem costL_add_degrees {V : Type*} [Fintype V] {r : ℕ} {G : SimpleGraph V}
    (hG : G.CliqueFree (r + 1)) {c : Fin r → V} (hc : IsFrame G c) :
    costL G c + ∑ i, G.degree (c i) = (r - 1) * Fintype.card V := by
  obtain ⟨F, rfl⟩ := exists_frame hG hc
  have h1 : ∑ i, G.degree (F.c i) = ∑ v, kdeg G F.c v := by
    simp only [kdeg, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_filter]
    congr 1
    ext v; simp [G.adj_comm]
  rw [h1, costL, ← sum_add_distrib, sum_congr rfl fun v _ => show _ = r - 1 from ?_, sum_const,
    card_univ, smul_eq_mul, mul_comm]
  refine Nat.sub_add_cancel ?_
  by_cases hv : v ∈ F.exc
  · have := F.kdeg_exc hv; omega
  · exact (F.kdeg_regular hv).le

end Degrees

section Counts

variable {r k : ℕ}

/-- The number of blocks with `c` exceptional vertices. -/
def blockCount (r k c : ℕ) : ℕ := #(univ.filter fun b => len r k b = c)

lemma blockCount_eqs (h : 4 * k ≤ 3 * r) (hr : 0 < r) :
    blockCount r k 0 + blockCount r k 1 + blockCount r k 2 + blockCount r k 3 = r - k ∧
    blockCount r k 1 + 2 * blockCount r k 2 + 3 * blockCount r k 3 = k ∧
    ∀ c, c ≠ k / (r - k) → c ≠ k / (r - k) + 1 → blockCount r k c = 0 := by
  have hf : ∀ f : ℕ → ℕ, ∑ b, f (len r k b) = ∑ c ∈ range 4, blockCount r k c * f c := by
    intro f
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := range 4) (g := len r k)
      fun b _ => mem_range.2 (by have := len_le h b; omega)]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2], sum_const, smul_eq_mul, blockCount]
  refine ⟨?_, ?_, fun c h1 h2 => ?_⟩
  · have h1 := hf fun _ => 1
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, sum_range_succ,
      range_zero, sum_empty, zero_add] at h1
    exact h1.symm
  · have h1 := hf id
    simp only [id, len_sum (show k < r by omega), sum_range_succ, range_zero, sum_empty, mul_zero,
      zero_add, mul_one] at h1
    omega
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun b _ h3 => ?_)
    rcases len_cases b with h4 | h4 <;> omega

/-- The numbers of blocks for `3 * k ≤ 2 * r`, with `a = 2 * k - r` in truncated subtraction. -/
theorem blockCount_small (h : 3 * k ≤ 2 * r) (hr : 0 < r) :
    blockCount r k 2 = 2 * k - r ∧ blockCount r k 1 = k - 2 * (2 * k - r) ∧
    blockCount r k 0 + 2 * k = r + (2 * k - r) ∧ blockCount r k 3 = 0 := by
  obtain ⟨h1, h2, h3⟩ := blockCount_eqs (r := r) (k := k) (by omega) hr
  have h4 := Nat.div_add_mod k (r - k)
  have h5 := Nat.mod_lt k (show 0 < r - k by omega)
  have h6 : k / (r - k) ≤ 2 := Nat.div_le_of_le_mul (by omega)
  obtain ⟨q, hq⟩ : ∃ q, q = k / (r - k) := ⟨_, rfl⟩
  rw [← hq] at h3 h4 h6
  interval_cases q
  · have a2 := h3 2 (by omega) (by omega); have a3 := h3 3 (by omega) (by omega); omega
  · have a2 := h3 0 (by omega) (by omega); have a3 := h3 3 (by omega) (by omega); omega
  · have a2 := h3 0 (by omega) (by omega); have a3 := h3 1 (by omega) (by omega); omega

/-- The numbers of blocks for `2 * r ≤ 3 * k` and `4 * k ≤ 3 * r`. -/
theorem blockCount_large (h : 4 * k ≤ 3 * r) (h0 : 2 * r ≤ 3 * k) (hr : 0 < r) :
    blockCount r k 2 = 3 * r - 4 * k ∧ blockCount r k 3 = 3 * k - 2 * r ∧
    blockCount r k 0 = 0 ∧ blockCount r k 1 = 0 := by
  obtain ⟨h1, h2, h3⟩ := blockCount_eqs (r := r) (k := k) h hr
  have h6 : 2 ≤ k / (r - k) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have a2 := h3 0 (by omega) (by omega)
  have a3 := h3 1 (by omega) (by omega)
  omega

end Counts

section Values

/-- The edge value in the range `3 * k ≤ 2 * r`. -/
theorem edgeValue_small {r k : ℕ} (h : 3 * k ≤ 2 * r) (n : ℕ) : edgeValue r k n
    = SimpleGraph.turanNumber (n + k) r - k * n + k - k.choose 2 - 2 * max 0 (2 * k - r : ℤ) := by
  unfold edgeValue excess; omega

/-- The edge value for two extra colors and at least four parts. -/
theorem edgeValue_two {r : ℕ} (h : 4 ≤ r) (n : ℕ) :
    edgeValue r 2 n = SimpleGraph.turanNumber (n + 2) r - 2 * n + 1 := by
  rw [edgeValue_small (by omega)]; simp; omega

/-- The edge value for two extra colors and three parts. -/
theorem edgeValue_three_two (n : ℕ) :
    edgeValue 3 2 n = SimpleGraph.turanNumber (n + 2) 3 - 2 * n - 1 := by
  rw [edgeValue_small (by omega)]; simp; omega

/-- The edge value for three extra colors and four parts. -/
theorem edgeValue_four_three (n : ℕ) :
    edgeValue 4 3 n = SimpleGraph.turanNumber (n + 3) 4 - 3 * n - 8 := by
  have h : Nat.choose 3 2 = 3 := by decide
  unfold edgeValue excess; rw [h]; push_cast; omega

end Values

end ChromaticTuranSecondLayer
