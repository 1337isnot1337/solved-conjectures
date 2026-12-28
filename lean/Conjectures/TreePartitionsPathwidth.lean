import Conjectures.TreePartitionsPathwidth.Exact
import Conjectures.TreePartitionsPathwidth.Small
import Mathlib.Logic.Function.Iterate

/-!
# The width of tree-partitions of graphs with given pathwidth

All graphs are finite and simple. `pathwidth G` is the pathwidth, `IsTreePartition G T f` says that
the fibres of `f` are the bags of a `T`-partition of `G` for a tree `T`, `WidthLE f w` says that every
bag has at most `w` vertices, and `treePartitionWidth G` is the least width over all finite trees.
The numbers `t 0 = 1`, `t 1 = 2`, `t 2 = 4`, `t 3 = 8`, `t (s + 1) = 2 ^ (t s / 2)` for `s ≥ 3` are those
of the written proof.

* `upper_bound` (Theorem 1): a graph with pathwidth at most `k` and maximum degree at most `d`, where
  `d ≥ 1`, has a `T`-partition of width at most `74 * (d + b) * (k + 1)` for a tree `T` of pathwidth at
  most `(1 + log₂ (k + 2) / t b) * (k + 1)`. Here `b ≥ 0` is arbitrary.
* `lower_bound` (Theorem 2): there is a constant `c > 0` such that for all `k, d ≥ 3` some graph with
  pathwidth at most `k` and maximum degree at most `d` has tree-partition-width at least `c * k * d`.
* `lower_bound_exact`: the same with `c = 1 / 96`, pathwidth exactly `k` and maximum degree exactly `d`.
* `treePartitionWidth_eq_one`, `treePartitionWidth_le_two`: the tree-partition-width is one for
  graphs with pathwidth at most one, and at most two for graphs with maximum degree at most two.
* `open_problem`: the answer to the question of Wood.
* `width_bound_optimal`: every width bound `f k d`, for any bound `g k` on the pathwidth of the tree,
  is at least `k * d / 96` for all `k, d ≥ 3`.
* `upper_bound_wood`: with the bound `2 * k + 1` of Wood for the tree, the width
  `74 * (d + ell k) * (k + 1)` is possible, and `ell_le`, `logStar_le` compare `ell` with the iterated
  logarithm.
-/

namespace TreePartitionsPathwidth

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

lemma degree_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    [DecidablePred fun u => G.Adj v u] : G.degree v = (univ.filter fun u => G.Adj v u).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp

/-- **Theorem 1.** Every graph with pathwidth at most `k` and maximum degree at most `d` has a
`T`-partition of width at most `74 * (d + b) * (k + 1)` for some tree `T` with pathwidth at most
`(1 + log₂ (k + 2) / t b) * (k + 1)`. -/
theorem upper_bound (G : SimpleGraph V) [DecidableRel G.Adj] (k d b : ℕ) (hd : 1 ≤ d)
    (hk : pathwidth G ≤ k) (hdeg : G.maxDegree ≤ d) :
    ∃ (q : ℕ) (T : SimpleGraph (Fin q)) (f : V → Fin q), IsTreePartition G T f ∧
      (pathwidth T : ℝ) ≤ (1 + Real.logb 2 (k + 2) / t b) * (k + 1) ∧
      WidthLE f (74 * (d + b) * (k + 1)) := by
  obtain ⟨q, T, f, h1, h2, h3⟩ := upper_aux (G := G) (d := d)
    (fun v => by rw [← degree_eq_card]; exact (G.degree_le_maxDegree v).trans hdeg) hd b
    (pathwidth_le_iff.1 hk)
  exact ⟨q, T, f, h1, h2, fun x => (h3 x).trans (Nat.mul_le_mul_right _ (by omega))⟩

/-- **Theorem 2.** There is a constant `c > 0` such that for all `k, d ≥ 3` there is a graph with
pathwidth at most `k`, maximum degree at most `d` and tree-partition-width at least `c * k * d`. -/
theorem lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ k d : ℕ, 3 ≤ k → 3 ≤ d →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), pathwidth G ≤ k ∧ G.maxDegree ≤ d ∧
      c * k * d ≤ treePartitionWidth G := by
  refine ⟨1 / 96, by norm_num, fun k d hk hd => ?_⟩
  obtain ⟨n, G, h1, h2, h3⟩ := lower_aux hk hd
  refine ⟨n, G, pathwidth_le_iff.2 h1, G.maxDegree_le_of_forall_degree_le d fun v =>
    (degree_eq_card G v).trans_le (h2 v), ?_⟩
  obtain ⟨q, T, f, h4, h5⟩ := exists_treePartition G
  have h6 : ((k * d : ℕ) : ℝ) ≤ ((96 * treePartitionWidth G : ℕ) : ℝ) :=
    Nat.cast_le.2 (h3 _ T f _ h4 h5)
  push_cast at h6
  linarith

/-- The lower bound with pathwidth exactly `k` and maximum degree exactly `d`. -/
theorem lower_bound_exact {k d : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), pathwidth G = k ∧ G.maxDegree = d ∧
      (1 / 96 : ℝ) * k * d ≤ treePartitionWidth G := by
  obtain ⟨n, G, h1, h2, ⟨v, h3⟩, h4⟩ := lower_exact_aux hk hd
  refine ⟨n, G, h1, le_antisymm (G.maxDegree_le_of_forall_degree_le d fun v =>
    (degree_eq_card G v).trans_le (h2 v)) ?_, ?_⟩
  · exact ((degree_eq_card G v).trans h3).symm.trans_le (G.degree_le_maxDegree v)
  · have h6 : ((k * d : ℕ) : ℝ) ≤ ((96 * treePartitionWidth G : ℕ) : ℝ) := Nat.cast_le.2 h4
    push_cast at h6
    linarith

/-- Graphs (with at least one vertex) of pathwidth at most one have tree-partition-width one. -/
theorem treePartitionWidth_eq_one [Nonempty V] (G : SimpleGraph V) (h : pathwidth G ≤ 1) :
    treePartitionWidth G = 1 :=
  le_antisymm (treePartitionWidth_le_one_aux (pathwidth_le_iff.1 h)) (one_le_treePartitionWidth G)

/-- Graphs of maximum degree at most two have tree-partition-width at most two. So the assumption
`d ≥ 3` in the lower bound is necessary. -/
theorem treePartitionWidth_le_two (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.maxDegree ≤ 2) :
    treePartitionWidth G ≤ 2 :=
  treePartitionWidth_le_two_aux fun v => by
    rw [← degree_eq_card]; exact (G.degree_le_maxDegree v).trans h

/-- `f` and `g` are bounds as in the open problem: every graph `G` with pathwidth `k` and maximum
degree `d` has a `T`-partition of width at most `f k d` for some tree `T` of pathwidth at most `g k`. -/
def AreBounds (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ∃ (q : ℕ) (T : SimpleGraph (Fin q)) (φ : Fin n → Fin q) (w : ℕ), IsTreePartition G T φ ∧
      (pathwidth T : ℝ) ≤ g (pathwidth G) ∧ WidthLE φ w ∧ (w : ℝ) ≤ f (pathwidth G) G.maxDegree

/-- A graph without edges has a `T`-partition of width one, where `T` is a star. -/
lemma exists_treePartition_of_no_edges {n : ℕ} (G : SimpleGraph (Fin n)) (hG : ∀ u v, ¬ G.Adj u v) :
    ∃ (q : ℕ) (T : SimpleGraph (Fin q)) (f : Fin n → Fin q),
      IsTreePartition G T f ∧ PathwidthLE T 1 ∧ WidthLE f 1 := by
  have h : Filled G univ ∅ 1 1 := by
    refine ⟨Option (Fin n), inferInstance, none, fun _ => none, fun v => v.elim 0 fun _ => 1,
      fun v => v.elim 0 fun i => i, fun v => v.elim n fun i => i, some, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | i) hi
      · exact absurd rfl hi
      · simp
    · rintro (_ | i) <;> simp
    · rintro (_ | i) hi
      · exact absurd rfl hi
      · simp
    · intro p
      refine (card_le_card_of_injOn (t := range 2)
        (fun v : Option (Fin n) => if v = none then 0 else 1) ?_ ?_).trans (card_range 2).le
      · intro v _
        simp only [coe_range, Set.mem_Iio]
        split_ifs <;> decide
      · rintro (_ | i) hi (_ | j) hj hij
        · rfl
        · simp at hij
        · simp at hij
        · simp only [coe_filter, Option.elim_some, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
          rw [Fin.ext (by omega : (i : ℕ) = j)]
    · intro x
      rw [card_le_one]
      intro a ha b hb
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact Option.some_injective _ (ha.trans hb.symm)
    · exact fun u _ v _ huv => absurd huv (hG u v)
    · simp
  exact h.exists_treePartition

lemma one_le_logb (k : ℕ) : 1 ≤ Real.logb 2 ((k : ℝ) + 2) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- **Answer to the open problem.** The functions `f k d = 74 * d * (k + 1)` for `d ≥ 1`, `f k 0 = 1`
and `g k = (k + 1) * (1 + log₂ (k + 2))` are such bounds, and `f k d` is `o(k ^ 2 * d)` as `k → ∞`,
uniformly in `d ≥ 1`. -/
theorem open_problem : ∃ (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ), AreBounds f g ∧
    (∀ k d, 1 ≤ d → f k d = 74 * d * (k + 1)) ∧ (∀ k, f k 0 = 1) ∧
    (∀ k, g k = (k + 1) * (1 + Real.logb 2 (k + 2))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ d ≥ 1, f k d ≤ ε * (k ^ 2 * d) := by
  refine ⟨fun k d => if d = 0 then 1 else 74 * d * (k + 1),
    fun k => (k + 1) * (1 + Real.logb 2 (k + 2)), ?_, fun k d hd => ?_, fun _ => rfl, fun _ => rfl, ?_⟩
  · intro n G
    by_cases hd : G.maxDegree = 0
    · obtain ⟨q, T, φ, h1, h2, h3⟩ := exists_treePartition_of_no_edges G fun u v huv => by
        have h1 := G.degree_le_maxDegree u
        have h2 := (G.degree_pos_iff_exists_adj u).2 ⟨v, huv⟩
        omega
      refine ⟨q, T, φ, 1, h1, ?_, h3, by simp [hd]⟩
      have h4 : (pathwidth T : ℝ) ≤ 1 := by exact_mod_cast pathwidth_le_iff.2 h2
      have h5 := one_le_logb (pathwidth G)
      have h6 : (0 : ℝ) ≤ pathwidth G := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨q, T, φ, h1, h2, h3⟩ := upper_bound G (pathwidth G) G.maxDegree 0
        (Nat.one_le_iff_ne_zero.2 hd) le_rfl le_rfl
      refine ⟨q, T, φ, _, h1, h2.trans (le_of_eq ?_), h3, ?_⟩
      · rw [show t 0 = 1 from rfl, Nat.cast_one, div_one, mul_comm]
      · simp only [hd, ite_false]
        push_cast
        linarith
  · simp only [Nat.one_le_iff_ne_zero.1 hd, ite_false]
  · intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (148 / ε)
    refine ⟨K + 1, fun k hk d hd => ?_⟩
    simp only [Nat.one_le_iff_ne_zero.1 hd, ite_false]
    have h1 : (K : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have h2 : 148 < ε * k := by
      rw [div_lt_iff₀ hε] at hK
      nlinarith
    have h3 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have h4 : 74 * ((k : ℝ) + 1) ≤ ε * k ^ 2 := by nlinarith
    have h5 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith

/-- For all `k, d ≥ 3`, no width bound can be smaller than `k * d / 96`, whatever `g` is. -/
theorem width_bound_optimal {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (h : AreBounds f g) {k d : ℕ} (hk : 3 ≤ k)
    (hd : 3 ≤ d) : (1 / 96 : ℝ) * k * d ≤ f k d := by
  obtain ⟨n, G, h1, h2, h3⟩ := lower_bound_exact hk hd
  obtain ⟨q, T, φ, w, g1, -, g2, g3⟩ := h n G
  rw [h1, h2] at g3
  have : (treePartitionWidth G : ℝ) ≤ w := by exact_mod_cast treePartitionWidth_le g1 g2
  linarith

section LogStar

lemma exists_ell (k : ℕ) : ∃ b, 2 * Real.logb 2 (k + 2) ≤ t b := by
  obtain ⟨b, hb⟩ := exists_nat_gt (2 * Real.logb 2 (k + 2))
  have h1 : b ≤ t b := Nat.lt_two_pow_self.le.trans (le_t b)
  exact ⟨b, hb.le.trans (by exact_mod_cast h1)⟩

/-- `ell k` is the least `b` with `t b ≥ 2 * log₂ (k + 2)`. -/
noncomputable def ell (k : ℕ) : ℕ := Nat.find (exists_ell k)

/-- With the choice `b = ell k`, the tree has pathwidth at most `3 / 2 * (k + 1) ≤ 2 * k + 1`, and the
width is at most `74 * (d + ell k) * (k + 1)`. -/
theorem upper_bound_wood (G : SimpleGraph V) [DecidableRel G.Adj] (k d : ℕ) (hk1 : 1 ≤ k) (hd : 1 ≤ d)
    (hk : pathwidth G ≤ k) (hdeg : G.maxDegree ≤ d) :
    ∃ (q : ℕ) (T : SimpleGraph (Fin q)) (f : V → Fin q), IsTreePartition G T f ∧
      (pathwidth T : ℝ) ≤ 3 / 2 * (k + 1) ∧ pathwidth T ≤ 2 * k + 1 ∧
      WidthLE f (74 * (d + ell k) * (k + 1)) := by
  obtain ⟨q, T, f, h1, h2, h3⟩ := upper_bound G k d (ell k) hd hk hdeg
  have h4 : 2 * Real.logb 2 (k + 2) ≤ t (ell k) := Nat.find_spec (exists_ell k)
  have h5 : (0 : ℝ) < t (ell k) := by exact_mod_cast t_pos _
  have h6 : Real.logb 2 (k + 2) / t (ell k) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h5 two_pos]
    linarith
  have h7 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h8 : (pathwidth T : ℝ) ≤ 3 / 2 * (k + 1) := h2.trans (by nlinarith)
  refine ⟨q, T, f, h1, h8, ?_, h3⟩
  have h9 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have h10 : (pathwidth T : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast h10

/-- If `d ≥ ell k`, the width is at most `148 * d * (k + 1)`, and the tree has pathwidth at most
`2 * k + 1`. -/
theorem upper_bound_wood_of_ell_le (G : SimpleGraph V) [DecidableRel G.Adj] (k d : ℕ) (hk1 : 1 ≤ k)
    (hd : 1 ≤ d) (hdk : ell k ≤ d) (hk : pathwidth G ≤ k) (hdeg : G.maxDegree ≤ d) :
    ∃ (q : ℕ) (T : SimpleGraph (Fin q)) (f : V → Fin q), IsTreePartition G T f ∧
      pathwidth T ≤ 2 * k + 1 ∧ WidthLE f (148 * d * (k + 1)) := by
  obtain ⟨q, T, f, h1, -, h2, h3⟩ := upper_bound_wood G k d hk1 hd hk hdeg
  exact ⟨q, T, f, h1, h2, fun x => (h3 x).trans (Nat.mul_le_mul_right _ (by omega))⟩

/-- The tower `1, 2, 4, 16, 65536, ...` of twos. -/
def tower : ℕ → ℕ
  | 0 => 1
  | s + 1 => 2 ^ tower s

lemma iterate_logb_le_one {s : ℕ} : ∀ {x : ℝ}, x ≤ tower s → ∃ s' ≤ s, (Real.logb 2)^[s'] x ≤ 1 := by
  induction s with
  | zero => intro x hx; exact ⟨0, le_rfl, by simpa [tower] using hx⟩
  | succ s ih =>
    intro x hx
    by_cases h1 : x ≤ 1
    · exact ⟨0, Nat.zero_le _, by simpa using h1⟩
    · have h2 : Real.logb 2 x ≤ tower s := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_natCast]
        simpa [tower] using hx
      obtain ⟨s', h3, h4⟩ := ih h2
      exact ⟨s' + 1, by omega, by rwa [Function.iterate_succ_apply]⟩

lemma le_tower_of_iterate {s : ℕ} : ∀ {x : ℝ}, (Real.logb 2)^[s] x ≤ 1 → x ≤ tower s := by
  induction s with
  | zero => intro x hx; simpa [tower] using hx
  | succ s ih =>
    intro x hx
    rw [Function.iterate_succ_apply] at hx
    by_cases h1 : 0 < x
    · have h2 := ih hx
      rw [Real.logb_le_iff_le_rpow (by norm_num) h1, Real.rpow_natCast] at h2
      simpa [tower] using h2
    · exact (not_lt.1 h1).trans (Nat.cast_nonneg _)

lemma lt_tower (s : ℕ) : s < tower s := by
  induction s with
  | zero => decide
  | succ s ih => exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) Nat.lt_two_pow_self

lemma exists_iterate_logb_le_one (x : ℝ) : ∃ s, (Real.logb 2)^[s] x ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  obtain ⟨s, -, hs⟩ := iterate_logb_le_one (s := n) (x := x)
    (hn.le.trans (by exact_mod_cast (lt_tower n).le))
  exact ⟨s, hs⟩

/-- The iterated logarithm to the base two: the number of times that the logarithm has to be applied
until the result is at most one. -/
noncomputable def logStar (x : ℝ) : ℕ := Nat.find (exists_iterate_logb_le_one x)

lemma t_le_tower (s : ℕ) : t s ≤ tower s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rcases Nat.lt_or_ge s 3 with h | h
    · interval_cases s <;> decide
    · rw [t_succ h]
      exact Nat.pow_le_pow_right two_pos ((Nat.div_le_self _ _).trans ih)

lemma tower_le_t (s : ℕ) : 2 * tower s + 4 ≤ t (s + 3) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show s + 1 + 3 = s + 3 + 1 by ring, t_succ (by omega)]
    have h1 : 2 ^ (tower s + 2) ≤ 2 ^ (t (s + 3) / 2) := Nat.pow_le_pow_right two_pos (by omega)
    have h2 : 2 ≤ tower (s + 1) := by
      have := Nat.pow_le_pow_right two_pos (lt_tower s |> Nat.succ_le_of_lt |> (Nat.succ_le_succ
        (Nat.zero_le s)).trans)
      simpa [tower] using this
    rw [pow_add] at h1
    change 2 * tower (s + 1) + 4 ≤ _
    have h3 : tower (s + 1) = 2 ^ tower s := rfl
    omega

/-- `ell k ≤ log* k + 3`. -/
theorem ell_le (k : ℕ) : ell k ≤ logStar k + 3 := by
  refine Nat.find_min' _ ?_
  have h1 : (k : ℝ) ≤ tower (logStar k) := le_tower_of_iterate (Nat.find_spec (exists_iterate_logb_le_one k))
  have h2 : (2 * tower (logStar k) + 4 : ℝ) ≤ t (logStar k + 3) := by exact_mod_cast tower_le_t _
  have h3 : Real.logb 2 (k + 2) ≤ k + 2 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    have h4 : ((k + 2 : ℕ) : ℝ) ≤ ((2 ^ (k + 2) : ℕ) : ℝ) := Nat.cast_le.2 Nat.lt_two_pow_self.le
    have h5 : (2 : ℝ) ^ ((k : ℝ) + 2) = ((2 ^ (k + 2) : ℕ) : ℝ) := by
      push_cast
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    rw [h5]
    push_cast at h4 ⊢
    exact h4
  linarith

/-- `log* k ≤ ell k + 1`. Together with `ell_le` this is `ell k = log* k + O(1)`. -/
theorem logStar_le (k : ℕ) : logStar k ≤ ell k + 1 := by
  have h1 : 2 * Real.logb 2 (k + 2) ≤ t (ell k) := Nat.find_spec (exists_ell k)
  have h2 : (t (ell k) : ℝ) ≤ tower (ell k) := by exact_mod_cast t_le_tower _
  have h3 := one_le_logb k
  have h4 : Real.logb 2 (k + 2) ≤ tower (ell k) := by linarith
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast] at h4
  have h5 : (k : ℝ) ≤ tower (ell k + 1) := by
    simp only [tower, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  obtain ⟨s', h6, h7⟩ := iterate_logb_le_one h5
  exact (Nat.find_min' (exists_iterate_logb_le_one k) h7).trans h6

end LogStar

/-- The complete graph with `n + 1` vertices has pathwidth `n`. -/
theorem pathwidth_top (n : ℕ) : pathwidth (⊤ : SimpleGraph (Fin (n + 1))) = n := by
  refine le_antisymm (pathwidth_le_iff.2 ⟨0, fun _ => univ, ⟨by simp, by simp, by simp⟩, by simp⟩) ?_
  obtain ⟨lo, hi, -, h1, h2, h3⟩ :=
    (pathwidth_le_iff (G := (⊤ : SimpleGraph (Fin (n + 1))))).1 le_rfl |>.exists_intervals
  obtain ⟨v, -, hv⟩ := exists_max_image univ lo ⟨(0 : Fin (n + 1)), mem_univ _⟩
  have h4 := h3 (lo v)
  rw [filter_eq_self.2, card_univ, Fintype.card_fin] at h4
  · omega
  · intro u _
    refine ⟨hv u (mem_univ _), ?_⟩
    by_cases h : v = u
    · rw [h]; exact h1 u
    · exact h2 v u h

/-- In `treePartitionWidth` only finite trees are used. A `T`-partition for an arbitrary, possibly
infinite, tree `T` does not have smaller width. -/
theorem treePartitionWidth_le_of_isTreePartition {X : Type*} {G : SimpleGraph V} {T : SimpleGraph X}
    {f : V → X} {W : ℕ} (h : IsTreePartition G T f) (hW : WidthLE f W) :
    treePartitionWidth G ≤ W := by
  obtain ⟨r⟩ := h.isTree.connected.nonempty
  choose w _ using fun x => h.isTree.connected.exists_isPath r x
  let S : Set X := {x | x = r ∨ ∃ v, x ∈ (w (f v)).support}
  have hS : S.Finite := by
    have : S = {r} ∪ ⋃ v, {x | x ∈ (w (f v)).support} := by ext x; simp [S]
    rw [this]
    exact (Set.finite_singleton r).union (Set.finite_iUnion fun v => List.finite_toSet _)
  have : Fintype S := hS.fintype
  have hr : r ∈ S := Or.inl rfl
  have hconn : (T.induce S).Connected := by
    refine SimpleGraph.induce_connected_of_patches r hr fun {x} hx => ?_
    rcases hx with rfl | ⟨v, hx⟩
    · exact ⟨{x}, by simpa using hr, rfl, rfl, SimpleGraph.Reachable.refl _⟩
    · exact ⟨{y | y ∈ (w (f v)).support}, fun y hy => Or.inr ⟨v, hy⟩,
        (w (f v)).start_mem_support, hx, (w (f v)).connected_induce_support.preconnected _ _⟩
  refine treePartitionWidth_le (T := T.induce S)
    (f := fun v => ⟨f v, Or.inr ⟨v, (w (f v)).end_mem_support⟩⟩)
    ⟨⟨hconn, h.isTree.isAcyclic.induce S⟩, fun u v huv => ?_⟩ fun x => ?_
  · exact (h.edge u v huv).imp Subtype.ext id
  · refine le_trans (card_le_card fun v hv => ?_) (hW x)
    simpa [Subtype.ext_iff] using hv

/-- With the bound `2 * k + 1` for the pathwidth of the tree, the width `O(k * (d + log* k))` is
possible, with explicit constants. -/
theorem upper_bound_wood_logStar (G : SimpleGraph V) [DecidableRel G.Adj] (k d : ℕ) (hk1 : 1 ≤ k)
    (hd : 1 ≤ d) (hk : pathwidth G ≤ k) (hdeg : G.maxDegree ≤ d) :
    ∃ (q : ℕ) (T : SimpleGraph (Fin q)) (f : V → Fin q), IsTreePartition G T f ∧
      pathwidth T ≤ 2 * k + 1 ∧ WidthLE f (74 * (d + logStar k + 3) * (k + 1)) := by
  obtain ⟨q, T, f, h1, -, h2, h3⟩ := upper_bound_wood G k d hk1 hd hk hdeg
  have := ell_le k
  exact ⟨q, T, f, h1, h2, fun x => (h3 x).trans (Nat.mul_le_mul_right _ (by omega))⟩

/-- The assumption `d ≥ 3` in `lower_bound` is necessary: there is no such constant for `d = 2`. -/
theorem no_lower_bound_two : ¬ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 3 ≤ k →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), pathwidth G ≤ k ∧ G.maxDegree ≤ 2 ∧
      c * k * 2 ≤ treePartitionWidth G := by
  rintro ⟨c, hc, h⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / c)
  obtain ⟨n, G, -, h1, h2⟩ := h (K + 3) (by omega)
  have h3 : (treePartitionWidth G : ℝ) ≤ 2 := by exact_mod_cast treePartitionWidth_le_two G h1
  rw [div_lt_iff₀ hc] at hK
  push_cast at h2
  nlinarith

end TreePartitionsPathwidth
