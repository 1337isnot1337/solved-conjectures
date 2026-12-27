import SuffixSmallerChain
import StarMaxima

/-!
# An entropy bound for the maximum obstructing relation

An order with the prescribed safe suffixes defeats every test in the
definition of an obstructing relation. The support witness may depend
on both the split and the coordinate tested.
-/

namespace Stars.Smaller
open Finset

/-- Loss threshold at split i, in natural logarithms. -/
noncomputable def deficit (r n : ℕ) (d : ℕ → ℕ) (i : ℕ) : ℝ :=
  Real.log n - Real.log (blockProduct d i r)

/-- Moving the starting point to the right removes factors of at least one. -/
theorem product_mono {r : ℕ} {d : ℕ → ℕ} (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (s t : ℕ) (lo : 1 ≤ s) (st : s ≤ t) (tr : t ≤ r) :
    blockProduct d t r ≤ blockProduct d s r :=
  (Nat.le_mul_of_pos_left _ (blockProduct_pos pos lo tr)).trans_eq
    (prod_Ico_consecutive d st tr)

private theorem steps_of_infix {P : ℕ → ℕ → Prop} (l : List ℕ)
    (h : ∀ i j, List.IsInfix [i,j] l → P i j) : l.IsChain P := by
  induction l with
  | nil => exact .nil
  | cons i rest ih =>
    cases rest with
    | nil => exact .singleton _
    | cons j tail =>
      exact .cons_cons (h i j ⟨[], tail, rfl⟩)
        (ih fun a b adj => h a b (List.infix_cons adj))

/-- Any common lower bound for the initial loss and all adjacent rates
is a lower bound for the total loss. For a single split there are no
adjacent requirements. -/
theorem obstruction_loss {V A : Type*} [DecidableEq V] [Fintype V]
    [DecidableEq A] [Fintype A] (R : Finset (V → A)) (ne : R.Nonempty)
    (r n : ℕ) (d : ℕ → ℕ) (a : ℕ) (tail : List ℕ)
    (hr : Fintype.card V = r) (size : Fintype.card A ≤ n)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (sorted : (a :: tail).Pairwise (· < ·))
    (active : ∀ k, k ∈ a :: tail ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : blockProduct d a r ≤ n) (L : ℝ)
    (first : L ≤ ↑(min (a+1) (r-a)) * deficit r n d a)
    (steps : ∀ i j, List.IsInfix [i,j] (a :: tail) →
      L ≤ rate (r-i) (j-i) (deficit r n d i) (deficit r n d j))
    (obs : Obstructing R d) : L ≤ r * Real.log n - Real.log R.card := by
  by_contra! low
  let level (i : ℕ) : ℕ × ℝ := (r-i, Real.log (blockProduct d i r))
  have ha := (active a).mp (by simp)
  have chain : ((a :: tail).map level).IsChain (Step (entropy R) (Real.log n) univ) := by
    rw [List.isChain_map]
    apply steps_of_infix
    intro i j adj
    have ij : i < j := by simpa using sorted.sublist adj.sublist
    have mem : i ∈ a :: tail := adj.subset (by simp)
    have hi := (active i).mp mem
    have hj := (active j).mp (adj.subset (by simp))
    have ai : a ≤ i := by
      rcases List.mem_cons.mp mem with rfl | inTail
      · exact le_rfl
      exact ((List.pairwise_cons.mp sorted).1 i inTail).le
    have iq := (product_mono pos a i ha.1 ai hi.2.1.le).trans small
    have ji := product_mono pos i j hi.1 ij.le hj.2.1.le
    unfold Step
    simp only [level, card_univ, hr, entropy_full, show r-i-(r-j) = j-i by omega]
    refine ⟨by omega, by omega,
      Real.log_le_log (Nat.cast_pos.mpr (blockProduct_pos pos hi.1 le_rfl)) (Nat.cast_le.mpr iq),
      Real.log_le_log (Nat.cast_pos.mpr (blockProduct_pos pos hj.1 le_rfl)) (Nat.cast_le.mpr ji),
      sub_lt_comm.mp (low.trans_le (steps i j adj))⟩
  have large := low.trans_le first
  unfold deficit at large
  obtain ⟨l, nd, enum, good⟩ :=
    suffix_chain (entropy_polymatroid_le R ne n size) univ (level a) (tail.map level)
      (by simp [level, hr])
      (by
        simp only [level, card_univ, hr, entropy_full, Nat.sub_sub_self ha.2.1.le]
        linarith only [large]) chain
  obtain ⟨i, j, lo, ij, jr, split, y, entry, limit⟩ := obs l nd enum
  rw [hr] at jr
  have hi := (active i).mpr ⟨lo, ij.trans_le jr, split⟩
  have later : y ∈ l.drop i := by
    apply List.mem_of_getElem? (i := j-1-i)
    rw [List.getElem?_drop, show i + (j-1-i) = j-1 by omega, entry]
  have high := (good (level i) (List.mem_map_of_mem (f := level) hi)).2.2
  simp only [level, card_univ, hr, Nat.sub_sub_self (ij.le.trans jr)] at high
  obtain ⟨x, hx, many⟩ := support_of_entropy R ne _ y _ (high y later)
  have le : blockProduct d i j ≤ blockProduct d i r :=
    (Nat.le_mul_of_pos_right _ (blockProduct_pos pos (lo.trans ij.le) le_rfl)).trans_eq
      (prod_Ico_consecutive d ij.le jr)
  exact many.not_ge ((limit x hx).trans le)

variable {r n a b : ℕ} {d : ℕ → ℕ}

/-- Exponential upper bound for any nonempty list of active levels. -/
theorem relation_upper (tail : List ℕ) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (sorted : (a :: tail).Pairwise (· < ·))
    (active : ∀ k, k ∈ a :: tail ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : blockProduct d a r ≤ n) (L : ℝ)
    (first : L ≤ ↑(min (a+1) (r-a)) * deficit r n d a)
    (steps : ∀ i j, List.IsInfix [i,j] (a :: tail) →
      L ≤ rate (r-i) (j-i) (deficit r n d i) (deficit r n d j)) :
    (relationMaximum r n d : ℝ) ≤ (n : ℝ) ^ r * Real.exp (-L) := by
  obtain ⟨lo, hi, split⟩ := (active a).mp (by simp)
  have hn := (blockProduct_pos pos lo le_rfl).trans_le small
  obtain ⟨R, obs, eq⟩ :=
    (relationMaximum_isGreatest r n d ⟨a, mem_Ico.mpr ⟨lo, hi⟩, split⟩).1
  rw [← eq]
  rcases R.eq_empty_or_nonempty with empty | ne
  · rw [empty, card_empty, Nat.cast_zero]
    exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le
  have loss := obstruction_loss R ne r n d a tail (Fintype.card_fin r)
    (Fintype.card_fin n).le pos sorted active small L first steps obs
  have h := Real.exp_le_exp.mpr (le_sub_comm.mp loss)
  rwa [Real.exp_log (Nat.cast_pos.mpr (card_pos.mpr ne)), sub_eq_add_neg,
    Real.exp_add, Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hn)] at h

/-- Explicit minimum for exactly two splitting levels. -/
theorem two_upper (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : blockProduct d a r ≤ n) :
    (relationMaximum r n d : ℝ) ≤ (n : ℝ) ^ r * Real.exp
      (-min (↑(min (a+1) (r-a)) * deficit r n d a)
        (rate (r-a) (b-a) (deficit r n d a) (deficit r n d b))) := by
  apply relation_upper [b] pos (by simp [ab]) active small _ (min_le_left _ _)
  intro i j adj
  obtain ⟨rfl, rfl⟩ : i = a ∧ j = b := by simpa using adj.eq_of_length rfl
  exact min_le_right _ _

end Stars.Smaller
