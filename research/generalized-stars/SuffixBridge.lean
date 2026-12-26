import SuffixChain
import SuffixSupport
import SuffixSubmodular

/-! # The entropy polymatroid of a finite relation -/

namespace Stars
open Finset

variable {V A : Type*} [DecidableEq A]

/-- Refining a coordinate projection can only shrink its fibers. -/
theorem entropy_mono (R : Finset (V → A)) {S T : Finset V} (sub : S ⊆ T) :
    entropy R S ≤ entropy R T := by
  unfold entropy
  apply sub_le_sub_left
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x hx
  refine Real.log_le_log (mass_pos R T hx) (Nat.cast_le.mpr (card_le_card ?_))
  intro y hy
  obtain ⟨yr, eq⟩ := mem_fiber.mp hy
  exact mem_fiber.mpr ⟨yr, eq.mono sub⟩

/-- The full projection separates the tuples. -/
theorem entropy_full [Fintype V] (R : Finset (V → A)) :
    entropy R univ = Real.log R.card := by
  have zero : (∑ x ∈ R, Real.log (mass R univ x)) = 0 := by
    apply sum_eq_zero
    intro x hx
    have eq : fiber R univ x = {x} := by
      ext y
      rw [mem_fiber, mem_singleton]
      constructor
      · exact fun h => funext (fun i => (h.2 i (mem_univ _)).symm)
      rintro rfl
      exact ⟨hx, Agree.refl _ _⟩
    simp [mass, eq]
  simp [entropy, zero]

variable [DecidableEq V]

/-- When conditional entropy exceeds log b, some occurring prefix has more
than b extensions in coordinate i. The witness is a tuple with that prefix. -/
theorem support_of_entropy (R : Finset (V → A)) (ne : R.Nonempty)
    (S : Finset V) (i : V) (b : ℕ)
    (large : Real.log b < entropy R (insert i S) - entropy R S) :
    ∃ x ∈ R, b < ((fiber R S x).image (fun y => y i)).card := by
  by_contra fail
  apply large.not_ge
  exact entropy_support R ne S i b (fun x hx => le_of_not_gt (fun gt => fail ⟨x, hx, gt⟩))

variable [Fintype A]

/-- The four entropy inequalities needed for suffix selection. -/
theorem entropy_polymatroid_le (R : Finset (V → A)) (ne : R.Nonempty)
    (n : ℕ) (size : Fintype.card A ≤ n) : Polymatroid (entropy R) (Real.log n) :=
  ⟨entropy_empty R ne, fun _ _ sub => entropy_mono R sub, entropy_submod R ne,
    fun i => entropy_single_le R ne i n size⟩

theorem entropy_polymatroid (R : Finset (V → A)) (ne : R.Nonempty) :
    Polymatroid (entropy R) (Real.log (Fintype.card A)) :=
  entropy_polymatroid_le R ne _ le_rfl

/-- A pair (m, Q) records a suffix size and its support threshold. For two
successive pairs q and t, compare the two logarithmic terms with log M. -/
def RelationStep (r n M : ℕ) (q t : ℕ × ℕ) : Prop :=
  0 < t.1 ∧ t.1 < q.1 ∧ 0 < t.2 ∧ t.2 ≤ q.2 ∧ q.2 ≤ n ∧
    max (((r : ℝ) - q.1) * Real.log n + q.1 * Real.log q.2)
      (((r : ℝ) - 1) * Real.log n + Real.log q.2 -
        ((q.1 : ℝ) - 1) * (Real.log q.2 - Real.log t.2) / ↑(q.1 - t.1)) < Real.log M

/-- For one order of the coordinates, every requested suffix size m and
every coordinate i in that suffix have a witness to more than Q values at i
after the prefix of length r - m. Witnesses may vary with the size and i. -/
theorem relation_order [Fintype V] (R : Finset (V → A)) (ne : R.Nonempty)
    (n : ℕ) (size : Fintype.card A ≤ n) (q : ℕ × ℕ) (tail : List (ℕ × ℕ))
    (hm : q.1 ≤ Fintype.card V)
    (large : let p := min (Fintype.card V - q.1 + 1) q.1
             ((Fintype.card V : ℝ) - p) * Real.log n + p * Real.log q.2 < Real.log R.card)
    (steps : (q :: tail).IsChain (RelationStep (Fintype.card V) n R.card)) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = univ ∧ ∀ v ∈ q :: tail,
      (l.drop (Fintype.card V - v.1)).length = v.1 ∧
      ∀ i ∈ l.drop (Fintype.card V - v.1), ∃ x ∈ R,
        v.2 < ((fiber R (l.take (Fintype.card V - v.1)).toFinset x).image (fun y => y i)).card := by
  let level (v : ℕ × ℕ) : ℕ × ℝ := (v.1, Real.log v.2)
  have chain : ((q :: tail).map level).IsChain (Step (entropy R) (Real.log n) univ) := by
    rw [List.isChain_map]
    refine steps.imp ?_
    intro a b step
    obtain ⟨pos, lt, bp, ba, an, bound⟩ := step
    have ap := bp.trans_le ba
    unfold Step
    rw [card_univ, entropy_full]
    exact ⟨pos, lt, Real.log_le_log (Nat.cast_pos.mpr ap) (Nat.cast_le.mpr an),
      Real.log_le_log (Nat.cast_pos.mpr bp) (Nat.cast_le.mpr ba), bound⟩
  obtain ⟨l, nd, all, good⟩ := suffix_chain (entropy_polymatroid_le R ne n size) univ
    (level q) (tail.map level) (by simpa [level] using hm)
    (by simpa [level, entropy_full] using large) chain
  refine ⟨l, nd, all, ?_⟩
  intro v hv
  have entry := good (level v) (List.mem_map_of_mem (f := level) hv)
  rw [card_univ] at entry
  obtain ⟨len, _, high⟩ := entry
  exact ⟨len, fun i hi => support_of_entropy R ne _ i v.2 (high i hi)⟩

end Stars
