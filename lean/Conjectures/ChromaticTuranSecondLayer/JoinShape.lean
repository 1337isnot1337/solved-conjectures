import Conjectures.ChromaticTuranSecondLayer.Shape
import Conjectures.ChromaticTuranSecondLayer.JoinCount

/-!
# The cell description of a join of path blocks
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset

section Facts

variable {c : ℕ}

lemma exc_two (hc : c ≤ 3) {e : Fin 3} (he : e ∈ excs c) :
    #((parts c).filter fun i => e ∈ ends c i) = 2 := by
  have h1 : ∀ c ≤ 3, ∀ e ∈ excs c, #((parts c).filter fun i => e ∈ ends c i) = 2 := by
    intro c hc; interval_cases c <;> decide
  exact h1 c hc e he

/-- Every regular cell misses one ordinary cell and every exceptional cell misses two. -/
lemma cell_two (hc : c ≤ 3) {x : Cell} (hx : x ∈ cells c) :
    (∑ i ∈ parts c, if cellAdj x (ordCell c i) then (0 : ℝ) else 1)
      = if x.isRight then 2 else 1 := by
  have h2 : x ∈ (parts c).image (ordCell c) ∪ (marks c).image Sum.inl ∪ (excs c).image Sum.inr := hx
  rcases mem_union.1 h2 with h2 | h2
  · rcases mem_union.1 h2 with h2 | h2
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 h2
      rw [sum_eq_single_of_mem j hj fun i hi hne => ite_eq_left ((ord_ord hj hi).2 hne.symm),
        ite_eq_right fun h => (ord_ord hj hj).1 h rfl]
      simp [ordCell]
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h2
      have h3 := (marks_ord hc hy).1
      rw [sum_eq_single_of_mem y.1 h3 fun i hi hne => ite_eq_left ((ord_mark hc hi hy).2.2 hne),
        ite_eq_right fun h => (ord_mark hc h3 hy).2.1 h rfl]
      simp
  · obtain ⟨e, he, rfl⟩ := mem_image.1 h2
    have h3 : ∀ i, (if cellAdj (Sum.inr e) (ordCell c i) then (0 : ℝ) else 1)
        = if e ∈ ends c i then 1 else 0 := fun i => by
      by_cases h : e ∈ ends c i
      · rw [ite_eq_right (show ¬ cellAdj (Sum.inr e) (ordCell c i) from fun h' => h' h), ite_eq_left h]
      · rw [ite_eq_left (show cellAdj (Sum.inr e) (ordCell c i) from h), ite_eq_right h]
    rw [sum_congr rfl fun i _ => h3 i, sum_boole, exc_two hc he]; simp

/-- The cells nonadjacent to an ordinary cell. -/
lemma cell_row (hc : c ≤ 3) {i : Fin 4} (hi : i ∈ parts c) (α : Fin 4 → ℝ) (β γ : ℝ) :
    (∑ x ∈ cells c, if cellAdj (ordCell c i) x then (0 : ℝ) else cellWt c α β γ x)
      = α i + β * mk c i + γ * dg c i := by
  have w1 : ∀ i, cellWt c α β γ (ordCell c i) = α i := fun i => by simp [cellWt, ordCell]
  have w2 : ∀ y ∈ marks c, cellWt c α β γ (Sum.inl y) = β := fun y hy => by
    simp [cellWt, (marks_ord hc hy).2]
  rw [sum_cells hc, sum_eq_single_of_mem i hi fun j hj hne => ite_eq_left ((ord_ord hi hj).2 hne.symm),
    ite_eq_right fun h => (ord_ord hi hi).1 h rfl, w1]
  congr 1
  · congr 1
    rw [mk, ← nsmul_eq_mul', ← sum_const, sum_filter]
    refine sum_congr rfl fun y hy => ?_
    rw [w2 y hy]
    by_cases h : y.1 = i
    · rw [ite_eq_right fun h' => ((ord_mark hc hi hy).1.1 h') h.symm, ite_eq_left h]
    · rw [ite_eq_left ((ord_mark hc hi hy).1.2 (Ne.symm h)), ite_eq_right h]
  · rw [dg, ← ends_filter, ← nsmul_eq_mul', ← sum_const, sum_filter]
    refine sum_congr rfl fun e he => ?_
    by_cases h : e ∈ ends c i
    · rw [ite_eq_right (show ¬ cellAdj (ordCell c i) (Sum.inr e) from fun h' => h' h), ite_eq_left h]
      rfl
    · rw [ite_eq_left (show cellAdj (ordCell c i) (Sum.inr e) from h), ite_eq_right h]

end Facts

section Join

variable {ι : Type*} [Fintype ι] {c : ι → ℕ}

/-- The parts of a join. -/
abbrev PartIdx (c : ι → ℕ) := Σ b, {i // i ∈ parts (c b)}

/-- The ordinary cells of a join. -/
def joinOrd (c : ι → ℕ) (x : PartIdx c) : JoinCell c :=
  ⟨x.1, ordCell (c x.1) x.2.1, ordCell_mem (mem_parts.1 x.2.2)⟩

/-- The exceptional cells of a join. -/
def joinExc (c : ι → ℕ) : Finset (JoinCell c) := univ.filter fun x => x.2.1.isRight

lemma sum_partIdx {M : Type*} [AddCommMonoid M] (f : ι → Fin 4 → M) :
    ∑ x : PartIdx c, f x.1 x.2.1 = ∑ b, ∑ i ∈ parts (c b), f b i := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun b _ => sum_coe_sort (parts (c b)) fun x => f b x

lemma joinWeight_cast (n : ι → Fin 4 → ℕ) (x : JoinCell c) :
    (joinWeight c n x : ℝ) = cellWt (c x.1) (fun i => (n x.1 i : ℝ)) 1 1 x.2.1 := by
  obtain ⟨b, x, hx⟩ := x
  rcases x with y | e
  · simp only [joinWeight, cellWt]; split_ifs <;> simp
  · simp [joinWeight, cellWt]

open scoped Classical in
lemma val_join (b β : ℝ) (x : JoinCell c) :
    val (joinExc c) b β x = cellWt 0 (fun _ => b) b β x.2.1 := by
  obtain ⟨b', x, hx⟩ := x
  rcases x with y | e <;> simp [val, joinExc, cellWt]

lemma weight_val (n : ι → Fin 4 → ℕ) (b β : ℝ) (x : JoinCell c) :
    joinWeight c n x * val (joinExc c) b β x
      = cellWt (c x.1) (fun i => b * n x.1 i) b β x.2.1 := by
  rw [val_join, joinWeight_cast]
  obtain ⟨b', x, hx⟩ := x
  rcases x with y | e
  · simp only [cellWt, ite_self]; split_ifs <;> ring
  · simp [cellWt]

/-- **The cell description of a join.** -/
theorem join_shape (hc : ∀ b, c b ≤ 3) (n : ι → Fin 4 → ℕ) :
    Shape (joinGraph c) (joinOrd c) (joinWeight c n) (joinExc c) (∑ b, c b)
      (fun x => fullSize c n x.1 x.2.1) (fun x => dg (c x.1) x.2.1)
      (∑ b, blockMiss (c b)) (∑ b, blockGain (c b)) := by
  classical
  have hnb : ∀ x y : JoinCell c, nb (joinGraph c) x y
      = if x.1 = y.1 then (if cellAdj x.2.1 y.2.1 then (0 : ℝ) else 1) else 0 := by
    intro x y
    by_cases h2 : x.1 = y.1 <;> by_cases h3 : cellAdj x.2.1 y.2.1 <;>
      simp [nb, joinGraph, h2, h3]
  have hnb' : ∀ (x : PartIdx c) (y : JoinCell c), nb (joinGraph c) (joinOrd c x) y
      = if x.1 = y.1 then (if cellAdj (ordCell (c x.1) x.2.1) y.2.1 then (0 : ℝ) else 1) else 0 := by
    intro x y
    by_cases h2 : x.1 = y.1 <;> by_cases h3 : cellAdj (ordCell (c x.1) x.2.1) y.2.1 <;>
      simp [nb, joinGraph, joinOrd, h2, h3]
  have hfull : ∀ b' (i : Fin 4) (b : ℝ), b * (n b' i : ℝ) + b * mk (c b') i = b * fullSize c n b' i :=
    fun b' i b => by simp only [fullSize]; push_cast; ring
  refine ⟨fun x => ?_, fun x y => ?_, fun b β => ?_, fun x b β => ?_, fun b β => ?_⟩
  · simp only [hnb, joinOrd]
    rw [sum_partIdx fun b i => if x.1 = b then (if cellAdj x.2.1 (ordCell (c b) i) then (0 : ℝ) else 1)
      else 0, sum_eq_single_of_mem x.1 (mem_univ _) fun b _ hne => by simp [hne.symm]]
    simp only [ite_true]
    rw [cell_two (hc _) x.2.2]
    simp [joinExc]
  · rw [hnb]
    obtain ⟨b, i, hi⟩ := x
    obtain ⟨b', j, hj⟩ := y
    by_cases h2 : b = b'
    · subst h2
      refine (ite_eq_left (rfl : b = b)).trans ?_
      by_cases h3 : i = j
      · subst h3
        exact (ite_eq_right (show ¬ cellAdj (ordCell (c b) i) (ordCell (c b) i) from
          fun h => (ord_ord hi hi).1 h rfl)).trans (ite_eq_left rfl).symm
      · refine (ite_eq_left (show cellAdj (ordCell (c b) i) (ordCell (c b) j) from
          (ord_ord hi hj).2 h3)).trans (ite_eq_right ?_).symm
        intro h; simp only [Sigma.mk.injEq, heq_eq_eq, Subtype.mk.injEq, true_and] at h; exact h3 h
    · exact (ite_eq_right (show ¬ b = b' from h2)).trans
        (ite_eq_right fun h => h2 (congrArg Sigma.fst h)).symm
  · rw [← nonadj_blow (joinGraph c) (joinWeight c n) (val (joinExc c) b β)]
    have h1 := nonadj_blow_join hc n b β
    have h2 : (fun a : Σ x, Fin (joinWeight c n x) => val (joinExc c) b β a.1)
        = fun a => cellWt 0 (fun _ => b) b β a.1.2.1 := by funext a; exact val_join b β a.1
    rw [h2, h1, sum_partIdx fun b i => (fullSize c n b i : ℝ) ^ 2,
      sum_partIdx fun b i => (fullSize c n b i : ℝ) * dg (c b) i]
    push_cast; ring
  · simp only [weight_val, hnb']
    have h1 : ∀ y : JoinCell c, (if x.1 = y.1 then
        (if cellAdj (ordCell (c x.1) x.2.1) y.2.1 then (0 : ℝ) else 1) else 0)
          * cellWt (c y.1) (fun i => b * n y.1 i) b β y.2.1
        = if x.1 = y.1 then (if cellAdj (ordCell (c x.1) x.2.1) y.2.1 then (0 : ℝ) else
          cellWt (c y.1) (fun i => b * n y.1 i) b β y.2.1) else 0 := fun y => by
      split_ifs <;> simp
    rw [sum_congr rfl fun y _ => h1 y, sum_joinCell fun b' y => if x.1 = b' then
      (if cellAdj (ordCell (c x.1) x.2.1) y then (0 : ℝ) else
        cellWt (c b') (fun i => b * n b' i) b β y) else 0,
      sum_eq_single_of_mem x.1 (mem_univ _) fun b' _ hne => by simp [hne.symm]]
    simp only [ite_true]
    rw [cell_row (hc _) x.2.2, hfull]
  · simp only [weight_val]
    rw [sum_joinCell fun b' y => cellWt (c b') (fun i => b * n b' i) b β y,
      sum_partIdx fun b i => (fullSize c n b i : ℝ), mul_sum]
    push_cast
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b' _ => ?_
    rw [sum_cells (hc b'), mul_sum]
    have h2 : ∑ y ∈ marks (c b'), cellWt (c b') (fun i => b * (n b' i : ℝ)) b β (Sum.inl y)
        = ∑ i ∈ parts (c b'), b * (mk (c b') i : ℝ) := by
      rw [sum_congr rfl fun y hy => show cellWt (c b') (fun i => b * (n b' i : ℝ)) b β (Sum.inl y) = b by
        simp [cellWt, (marks_ord (hc b') hy).2], sum_const, nsmul_eq_mul, ← mul_sum, mul_comm]
      congr 1
      exact_mod_cast card_eq_sum_card_fiberwise fun y hy => (marks_ord (hc b') hy).1
    rw [h2, ← sum_congr rfl fun i _ => hfull b' i b, sum_add_distrib]
    simp [cellWt, ordCell, card_excs (hc b')]
    ring

end Join

end ChromaticTuranSecondLayer
