import Conjectures.ChromaticTuranSecondLayer.Joins
import Conjectures.ChromaticTuranSecondLayer.Count

/-!
# Nonadjacent pairs in a join of path blocks
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset

/-- The parts of a block. -/
def parts (c : ℕ) : Finset (Fin 4) := univ.filter fun i => i.val ≤ c

/-- The exceptional vertices of a block. -/
def excs (c : ℕ) : Finset (Fin 3) := univ.filter fun e => e.val < c

/-- The number of marked vertices in a part. -/
def mk (c : ℕ) (i : Fin 4) : ℕ := #((marks c).filter fun y => y.1 = i)

/-- The number of exceptional vertices that miss a part. -/
def dg (c : ℕ) (i : Fin 4) : ℕ := #(ends c i)

lemma mem_parts {c : ℕ} {i : Fin 4} : i ∈ parts c ↔ i.val ≤ c := by simp [parts]

lemma mem_excs {c : ℕ} {e : Fin 3} : e ∈ excs c ↔ e.val < c := by simp [excs]

lemma marks_ord {c : ℕ} (hc : c ≤ 3) {y : Fin 4 × Finset (Fin 3)} (hy : y ∈ marks c) :
    y.1 ∈ parts c ∧ y.2 ≠ ends c y.1 := by
  have h1 : ∀ c ≤ 3, ∀ y ∈ marks c, y.1 ∈ parts c ∧ y.2 ≠ ends c y.1 := by
    intro c hc; interval_cases c <;> decide
  exact h1 c hc y hy

lemma sum_cells {M : Type*} [AddCommMonoid M] {c : ℕ} (hc : c ≤ 3) (f : Cell → M) :
    ∑ x ∈ cells c, f x = ∑ i ∈ parts c, f (ordCell c i) + ∑ y ∈ marks c, f (Sum.inl y)
      + ∑ e ∈ excs c, f (Sum.inr e) := by
  have h1 : Set.InjOn (ordCell c) (parts c : Set (Fin 4)) := fun i _ j _ h => by
    simp only [ordCell, Sum.inl.injEq, Prod.mk.injEq] at h; exact h.1
  have h2 : cells c = (parts c).image (ordCell c) ∪ (marks c).image Sum.inl
    ∪ (excs c).image Sum.inr := rfl
  rw [h2, sum_union, sum_union, sum_image (show Set.InjOn (ordCell c) _ from h1),
    sum_image Sum.inl_injective.injOn, sum_image Sum.inr_injective.injOn]
  · rw [disjoint_left]
    intro x hx hy
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    obtain ⟨y, hy, h⟩ := mem_image.1 hy
    simp only [ordCell, Sum.inl.injEq] at h
    subst h
    exact (marks_ord hc hy).2 rfl
  · rw [disjoint_left]
    intro x hx hy
    obtain ⟨e, -, rfl⟩ := mem_image.1 hy
    simp [ordCell] at hx

/-- The weight with value `α i` on the ordinary type of part `i`, `β` on marked types and `γ` on
exceptional vertices. -/
def cellWt {A : Type*} (c : ℕ) (α : Fin 4 → A) (β γ : A) : Cell → A
  | Sum.inl y => if y.2 = ends c y.1 then α y.1 else β
  | Sum.inr _ => γ

/-- Twice the number of missing cross pairs in a block. -/
def blockMiss (c : ℕ) : ℤ := 4 * (c : ℤ) ^ 2 - 4 * c + ∑ i ∈ parts c, (dg c i : ℤ) ^ 2

/-- The number of marks adjacent to an exceptional vertex that misses their part, less those
missing another one. -/
def blockGain (c : ℕ) : ℤ := if c = 0 then 0 else 4 * c - 2

section Facts

variable {c : ℕ}

lemma ord_ord {i j : Fin 4} (hi : i ∈ parts c) (hj : j ∈ parts c) :
    cellAdj (ordCell c i) (ordCell c j) ↔ i ≠ j := by
  refine ⟨fun h h' => ?_, ordCell_adj (mem_parts.1 hi) (mem_parts.1 hj)⟩
  subst h'
  exact cellGraph.irrefl (show cellGraph.Adj (ordCell c i) (ordCell c i) from h)

lemma ord_mark (hc : c ≤ 3) {i : Fin 4} (hi : i ∈ parts c) {y : Fin 4 × Finset (Fin 3)}
    (hy : y ∈ marks c) : (cellAdj (ordCell c i) (Sum.inl y) ↔ i ≠ y.1) ∧
      (cellAdj (Sum.inl y) (ordCell c i) ↔ i ≠ y.1) := by
  have h1 : ∀ c ≤ 3, ∀ i ∈ parts c, ∀ y ∈ marks c,
      (cellAdj (ordCell c i) (Sum.inl y) ↔ i ≠ y.1) ∧
      (cellAdj (Sum.inl y) (ordCell c i) ↔ i ≠ y.1) := by
    intro c hc; interval_cases c <;> decide +kernel
  exact h1 c hc i hi y hy

lemma miss_marks (hc : c ≤ 3) :
    (∑ y ∈ marks c, ∑ z ∈ marks c, if cellAdj (Sum.inl y) (Sum.inl z) then (0 : ℤ) else 1)
      = blockMiss c + ∑ i ∈ parts c, (mk c i : ℤ) ^ 2 := by
  interval_cases c <;> decide +kernel

lemma miss_exc (hc : c ≤ 3) :
    (∑ y ∈ marks c, ∑ e ∈ excs c, if e ∈ y.2 then (1 : ℤ) else 0)
      = ∑ i ∈ parts c, (mk c i : ℤ) * dg c i - blockGain c := by
  interval_cases c <;> decide +kernel

lemma card_excs (hc : c ≤ 3) : #(excs c) = c := by interval_cases c <;> rfl

lemma ends_filter (i : Fin 4) : (excs c).filter (fun e => e ∈ ends c i) = ends c i := by
  ext e; simp only [mem_filter, mem_excs, ends, mem_univ, true_and]; tauto

end Facts

/-- **The weighted count of nonadjacent pairs in a block.** -/
theorem block_nonadj {c : ℕ} (hc : c ≤ 3) (α : Fin 4 → ℝ) (β γ : ℝ) :
    (∑ x ∈ cells c, ∑ y ∈ cells c,
      if cellAdj x y then (0 : ℝ) else cellWt c α β γ x * cellWt c α β γ y)
      = ∑ i ∈ parts c, (α i + β * mk c i) ^ 2 + β ^ 2 * blockMiss c
        + 2 * β * γ * (- blockGain c) + 2 * γ * ∑ i ∈ parts c, (α i + β * mk c i) * dg c i
        + γ ^ 2 * c := by
  have w1 : ∀ i, cellWt c α β γ (ordCell c i) = α i := fun i => by simp [cellWt, ordCell]
  have w2 : ∀ y ∈ marks c, cellWt c α β γ (Sum.inl y) = β := fun y hy => by
    simp [cellWt, (marks_ord hc hy).2]
  have w3 : ∀ e, cellWt c α β γ (Sum.inr e) = γ := fun e => rfl
  have a1 : ∀ i ∈ parts c, (∑ j ∈ parts c, if cellAdj (ordCell c i) (ordCell c j) then (0 : ℝ) else
      cellWt c α β γ (ordCell c i) * cellWt c α β γ (ordCell c j)) = α i ^ 2 := by
    intro i hi
    rw [sum_eq_single_of_mem i hi fun j hj hne => by rw [ite_eq_left ((ord_ord hi hj).2 hne.symm)],
      ite_eq_right fun h => (ord_ord hi hi).1 h rfl, w1]; ring
  have a2 : ∀ i ∈ parts c, (∑ y ∈ marks c, if cellAdj (ordCell c i) (Sum.inl y) then (0 : ℝ) else
      cellWt c α β γ (ordCell c i) * cellWt c α β γ (Sum.inl y)) = α i * β * mk c i := by
    intro i hi
    rw [mk, ← nsmul_eq_mul', ← sum_const, sum_filter]
    refine sum_congr rfl fun y hy => ?_
    rw [w1, w2 y hy]
    by_cases h : y.1 = i
    · rw [ite_eq_right fun h' => ((ord_mark hc hi hy).1.1 h') h.symm, ite_eq_left h]
    · rw [ite_eq_left ((ord_mark hc hi hy).1.2 (Ne.symm h)), ite_eq_right h]
  have a3 : ∀ i ∈ parts c, (∑ e ∈ excs c, if cellAdj (ordCell c i) (Sum.inr e) then (0 : ℝ) else
      cellWt c α β γ (ordCell c i) * cellWt c α β γ (Sum.inr e)) = α i * γ * dg c i := by
    intro i hi
    rw [dg, ← ends_filter, ← nsmul_eq_mul', ← sum_const, sum_filter]
    refine sum_congr rfl fun e he => ?_
    rw [w1, w3]
    by_cases h : e ∈ ends c i
    · rw [ite_eq_right (show ¬ cellAdj (ordCell c i) (Sum.inr e) from fun h' => h' h), ite_eq_left h]
    · rw [ite_eq_left (show cellAdj (ordCell c i) (Sum.inr e) from h), ite_eq_right h]
  have b1 : (∑ y ∈ marks c, ∑ i ∈ parts c, if cellAdj (Sum.inl y) (ordCell c i) then (0 : ℝ) else
      cellWt c α β γ (Sum.inl y) * cellWt c α β γ (ordCell c i))
      = ∑ i ∈ parts c, α i * β * mk c i := by
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← a2 i hi]
    refine sum_congr rfl fun y hy => ?_
    have h1 := ord_mark hc hi hy
    by_cases h : i ≠ y.1
    · rw [ite_eq_left (h1.1.2 h), ite_eq_left (h1.2.2 h)]
    · rw [ite_eq_right fun h' => h (h1.1.1 h'), ite_eq_right fun h' => h (h1.2.1 h'), mul_comm]
  have b2 : (∑ y ∈ marks c, ∑ z ∈ marks c, if cellAdj (Sum.inl y) (Sum.inl z) then (0 : ℝ) else
      cellWt c α β γ (Sum.inl y) * cellWt c α β γ (Sum.inl z))
      = β ^ 2 * (blockMiss c + ∑ i ∈ parts c, (mk c i : ℝ) ^ 2) := by
    have h1 := congrArg (Int.cast : ℤ → ℝ) (miss_marks hc)
    push_cast at h1
    rw [← h1, mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [w2 y hy, w2 z hz]; split_ifs <;> ring
  have b3 : (∑ y ∈ marks c, ∑ e ∈ excs c, if cellAdj (Sum.inl y) (Sum.inr e) then (0 : ℝ) else
      cellWt c α β γ (Sum.inl y) * cellWt c α β γ (Sum.inr e))
      = β * γ * (∑ i ∈ parts c, (mk c i : ℝ) * dg c i - blockGain c) := by
    have h1 := congrArg (Int.cast : ℤ → ℝ) (miss_exc hc)
    push_cast at h1
    rw [← h1, mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [w2 y hy, w3]
    by_cases h : e ∈ y.2
    · rw [ite_eq_right (show ¬ cellAdj (Sum.inl y) (Sum.inr e) from fun h' => h' h), ite_eq_left h]; ring
    · rw [ite_eq_left (show cellAdj (Sum.inl y) (Sum.inr e) from h), ite_eq_right h]; ring
  have c1 : (∑ e ∈ excs c, ∑ i ∈ parts c, if cellAdj (Sum.inr e) (ordCell c i) then (0 : ℝ) else
      cellWt c α β γ (Sum.inr e) * cellWt c α β γ (ordCell c i))
      = ∑ i ∈ parts c, α i * γ * dg c i := by
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← a3 i hi]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_comm (cellWt c α β γ (Sum.inr e))]; rfl
  have c2 : (∑ e ∈ excs c, ∑ y ∈ marks c, if cellAdj (Sum.inr e) (Sum.inl y) then (0 : ℝ) else
      cellWt c α β γ (Sum.inr e) * cellWt c α β γ (Sum.inl y))
      = β * γ * (∑ i ∈ parts c, (mk c i : ℝ) * dg c i - blockGain c) := by
    rw [sum_comm, ← b3]
    refine sum_congr rfl fun y _ => sum_congr rfl fun e _ => ?_
    rw [mul_comm (cellWt c α β γ (Sum.inr e))]; rfl
  have c3 : (∑ e ∈ excs c, ∑ e' ∈ excs c, if cellAdj (Sum.inr e) (Sum.inr e') then (0 : ℝ) else
      cellWt c α β γ (Sum.inr e) * cellWt c α β γ (Sum.inr e')) = γ ^ 2 * c := by
    have h1 : ∀ e ∈ excs c, (∑ e' ∈ excs c, if cellAdj (Sum.inr e) (Sum.inr e') then (0 : ℝ) else
        cellWt c α β γ (Sum.inr e) * cellWt c α β γ (Sum.inr e')) = γ ^ 2 := by
      intro e he
      rw [sum_eq_single_of_mem e he fun e' _ hne =>
        ite_eq_left (show cellAdj (Sum.inr e) (Sum.inr e') from hne.symm),
        ite_eq_right (show ¬ cellAdj (Sum.inr e) (Sum.inr e) from fun h => h rfl), w3]; ring
    rw [sum_congr rfl h1, sum_const, card_excs hc, nsmul_eq_mul]; ring
  rw [sum_cells hc]
  simp only [sum_cells hc, sum_add_distrib]
  rw [sum_congr rfl a1, sum_congr rfl a2, sum_congr rfl a3, b1, b2, b3, c1, c2, c3]
  have d1 : ∑ i ∈ parts c, (α i + β * mk c i) ^ 2 = ∑ i ∈ parts c, α i ^ 2
      + 2 * ∑ i ∈ parts c, α i * β * mk c i + β ^ 2 * ∑ i ∈ parts c, (mk c i : ℝ) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have d2 : 2 * γ * ∑ i ∈ parts c, (α i + β * mk c i) * dg c i
      = 2 * ∑ i ∈ parts c, α i * γ * dg c i
        + 2 * (β * γ) * ∑ i ∈ parts c, (mk c i : ℝ) * dg c i := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [d1, d2]; ring

section Join

variable {ι : Type*} [Fintype ι] {c : ι → ℕ}

lemma sum_joinCell {M : Type*} [AddCommMonoid M] (f : ι → Cell → M) :
    ∑ x : JoinCell c, f x.1 x.2.1 = ∑ b, ∑ x ∈ cells (c b), f b x := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun b _ => sum_coe_sort (cells (c b)) fun x => f b x

open scoped Classical in
lemma nonadj_blow {C : Type*} [Fintype C] (H : SimpleGraph C) (w : C → ℕ) (f : C → ℝ) :
    nonadj (blow H w) (fun a => f a.1) = nonadj H fun c => w c * f c := by
  rw [nonadj, nonadj, Fintype.sum_sigma]
  refine sum_congr rfl fun a _ => ?_
  simp only [blow_adj, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

lemma nonadj_join (f : ι → Cell → ℝ) : nonadj (joinGraph c) (fun x => f x.1 x.2.1)
    = ∑ b, ∑ x ∈ cells (c b), ∑ y ∈ cells (c b), if cellAdj x y then (0 : ℝ) else f b x * f b y := by
  classical
  rw [nonadj, ← sum_joinCell fun b x => ∑ y ∈ cells (c b), if cellAdj x y then (0 : ℝ) else f b x * f b y]
  refine sum_congr rfl fun x _ => ?_
  have h1 : ∀ y : JoinCell c, (if (joinGraph c).Adj x y then (0 : ℝ) else f x.1 x.2.1 * f y.1 y.2.1)
      = if x.1 = y.1 then (if cellAdj x.2.1 y.2.1 then 0 else f x.1 x.2.1 * f y.1 y.2.1) else 0 := by
    intro y
    by_cases h2 : x.1 = y.1 <;> by_cases h3 : cellAdj x.2.1 y.2.1 <;> simp [joinGraph, h2, h3]
  refine (sum_congr rfl fun y _ => (by convert h1 y)).trans ?_
  rw [sum_joinCell fun b y => if x.1 = b then (if cellAdj x.2.1 y then 0 else f x.1 x.2.1 * f b y) else 0,
    sum_eq_single_of_mem x.1 (mem_univ _) fun b _ hne => by simp [hne.symm]]
  simp

/-- The size of part `i` of block `b` after adding the marked vertices. -/
def fullSize (c : ι → ℕ) (n : ι → Fin 4 → ℕ) (b : ι) (i : Fin 4) : ℕ := n b i + mk (c b) i

/-- **The weighted count of nonadjacent pairs in a blown-up join of path blocks.** -/
theorem nonadj_blow_join (hc : ∀ b, c b ≤ 3) (n : ι → Fin 4 → ℕ) (β γ : ℝ) :
    nonadj (blow (joinGraph c) (joinWeight c n)) (fun a => cellWt 0 (fun _ => β) β γ a.1.2.1)
      = β ^ 2 * (∑ b, ∑ i ∈ parts (c b), (fullSize c n b i : ℝ) ^ 2 + ∑ b, (blockMiss (c b) : ℝ))
        + 2 * β * γ * (∑ b, ∑ i ∈ parts (c b), (fullSize c n b i : ℝ) * dg (c b) i
          - ∑ b, (blockGain (c b) : ℝ)) + γ ^ 2 * ∑ b, (c b : ℝ) := by
  rw [nonadj_blow (joinGraph c) (joinWeight c n) fun x => cellWt 0 (fun _ => β) β γ x.2.1]
  have h1 : (fun x : JoinCell c => (joinWeight c n x : ℝ) * cellWt 0 (fun _ => β) β γ x.2.1)
      = fun x => cellWt (c x.1) (fun i => β * n x.1 i) β γ x.2.1 := by
    funext ⟨b, x, hx⟩
    rcases x with y | e
    · simp only [joinWeight, cellWt, ite_self]
      split_ifs <;> simp [mul_comm]
    · simp [joinWeight, cellWt]
  rw [h1, nonadj_join fun b x => cellWt (c b) (fun i => β * n b i) β γ x]
  rw [sum_congr rfl fun b _ => block_nonadj (hc b) _ β γ]
  simp only [sum_add_distrib, ← mul_sum, sum_neg_distrib]
  have h2 : ∀ b i, β * (n b i : ℝ) + β * mk (c b) i = β * fullSize c n b i := fun b i => by
    simp only [fullSize]; push_cast; ring
  simp only [h2, mul_pow, mul_assoc, ← mul_sum]
  ring

/-- The number of vertices of a blown-up join of path blocks. -/
lemma card_blow_join (hc : ∀ b, c b ≤ 3) (n : ι → Fin 4 → ℕ) :
    Fintype.card (Σ x, Fin (joinWeight c n x))
      = ∑ b, ∑ i ∈ parts (c b), fullSize c n b i + ∑ b, c b := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h1 : (fun x : JoinCell c => joinWeight c n x) = fun x => cellWt (c x.1) (n x.1) 1 1 x.2.1 := by
    funext ⟨b, x, hx⟩
    rcases x with y | e <;> simp [joinWeight, cellWt]
  rw [show ∑ x, joinWeight c n x = ∑ x : JoinCell c, cellWt (c x.1) (n x.1) 1 1 x.2.1 from
    congrArg (fun f => ∑ x, f x) h1, sum_joinCell fun b x => cellWt (c b) (n b) 1 1 x,
    ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_cells (hc b)]
  have h2 : ∑ y ∈ marks (c b), cellWt (c b) (n b) 1 1 (Sum.inl y) = ∑ i ∈ parts (c b), mk (c b) i := by
    rw [sum_congr rfl fun y hy => show cellWt (c b) (n b) 1 1 (Sum.inl y) = 1 by
      simp [cellWt, (marks_ord (hc b) hy).2], ← card_eq_sum_ones]
    exact card_eq_sum_card_fiberwise fun y hy => (marks_ord (hc b) hy).1
  rw [h2]
  simp [cellWt, ordCell, fullSize, sum_add_distrib, card_excs (hc b)]

end Join

end ChromaticTuranSecondLayer
