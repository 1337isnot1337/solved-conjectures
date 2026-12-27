import Mathlib.Tactic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic

/-!
# Uniform families without weak Δ-systems of three sets

Formalization of the written result `results/erdos-szemeredi-weak-delta-systems`.

* `G n k` is the largest number of `k`-subsets of an `n`-set with no weak Δ-triple.
* `B n k` is the largest number of leaves of a binary tree with nested cores (`CoreTree.Valid`).

Main results: `treeMax_le_weakMax` (`B ≤ G`), `logb_treeMax_le` (`log₂ B ≤ √(2k log₂ n)`),
`two_pow_le_treeMax` (the finite construction), `tendsto_logb_treeMax` (the sharp constant
`√2` for `B`), `pow_lt_weakMax_floor` (the question of Erdős and Szemerédi), and
`fourCycle_admissible` / `fourCycle_no_tree` (the model is restrictive).
-/

namespace ErdosWeakDeltaSystems

open Finset Filter
open scoped Topology

/-- Three distinct sets whose three pairwise intersections have the same size. -/
def IsWeakDeltaTriple {n : ℕ} (A B C : Finset (Fin n)) : Prop :=
  A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
    (A ∩ B).card = (A ∩ C).card ∧ (A ∩ C).card = (B ∩ C).card

/-- A `k`-uniform family without a weak Δ-triple. -/
def IsAdmissible {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ F, A.card = k) ∧
    ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ¬ IsWeakDeltaTriple A B C

/-- A finite rooted binary tree with a set at each leaf and a core at each internal node. -/
inductive CoreTree (n : ℕ) where
  | leaf (A : Finset (Fin n))
  | node (C : Finset (Fin n)) (l r : CoreTree n)

namespace CoreTree

variable {n : ℕ}

/-- The core of the root; at a leaf it is the leaf set. -/
def core : CoreTree n → Finset (Fin n)
  | leaf A => A
  | node C _ _ => C

/-- The family of leaf sets. -/
def leaves : CoreTree n → Finset (Finset (Fin n))
  | leaf A => {A}
  | node _ l r => l.leaves ∪ r.leaves

/-- Leaves have size `k`, cores are nested, and every intersection across a split is smaller
than both child cores. -/
def Valid (k : ℕ) : CoreTree n → Prop
  | leaf A => A.card = k
  | node C l r => C ⊆ l.core ∧ C ⊆ r.core ∧
      (∀ x ∈ l.leaves, ∀ y ∈ r.leaves, (x ∩ y).card < min l.core.card r.core.card) ∧
      Valid k l ∧ Valid k r

variable {k : ℕ}

lemma core_subset : ∀ {T : CoreTree n}, T.Valid k → ∀ x ∈ T.leaves, T.core ⊆ x
  | leaf A, _, x, hx => by
      rw [leaves, mem_singleton] at hx; subst hx; exact Subset.rfl
  | node C l r, h, x, hx => by
      obtain ⟨h1, h2, _, hl, hr⟩ := h
      rcases mem_union.1 hx with hx | hx
      · exact h1.trans (core_subset hl x hx)
      · exact h2.trans (core_subset hr x hx)

lemma card_leaf : ∀ {T : CoreTree n}, T.Valid k → ∀ x ∈ T.leaves, x.card = k
  | leaf A, h, x, hx => by
      rw [leaves, mem_singleton] at hx; subst hx; exact h
  | node C l r, h, x, hx => by
      obtain ⟨_, _, _, hl, hr⟩ := h
      rcases mem_union.1 hx with hx | hx
      · exact card_leaf hl x hx
      · exact card_leaf hr x hx

lemma leaves_nonempty : ∀ T : CoreTree n, T.leaves.Nonempty
  | leaf _ => singleton_nonempty _
  | node _ l _ => (leaves_nonempty l).mono subset_union_left

lemma disjoint_leaves {C : Finset (Fin n)} {l r : CoreTree n} (h : (node C l r).Valid k) :
    Disjoint l.leaves r.leaves := by
  obtain ⟨_, _, hx, hl, _⟩ := h
  rw [disjoint_left]
  intro x hxl hxr
  have h1 := hx x hxl x hxr
  rw [inter_self] at h1
  have h2 := card_le_card (core_subset hl x hxl)
  omega

lemma card_leaves_node {C : Finset (Fin n)} {l r : CoreTree n} (h : (node C l r).Valid k) :
    (node C l r).leaves.card = l.leaves.card + r.leaves.card :=
  card_union_of_disjoint (disjoint_leaves h)

/-- The weight of a split is positive. -/
lemma core_card_lt {C : Finset (Fin n)} {l r : CoreTree n} (h : (node C l r).Valid k) :
    C.card < min l.core.card r.core.card := by
  obtain ⟨h1, h2, hx, hl, hr⟩ := h
  obtain ⟨x, hxl⟩ := leaves_nonempty l
  obtain ⟨y, hyr⟩ := leaves_nonempty r
  refine lt_of_le_of_lt (card_le_card ?_) (hx x hxl y hyr)
  exact subset_inter (h1.trans (core_subset hl x hxl)) (h2.trans (core_subset hr y hyr))

lemma core_card_le {T : CoreTree n} (h : T.Valid k) : T.core.card ≤ k := by
  obtain ⟨x, hx⟩ := leaves_nonempty T
  exact (card_le_card (core_subset h x hx)).trans (card_leaf h x hx).le

/-- A tree with nested cores has no weak Δ-triple among its leaves. -/
lemma not_weak : ∀ {T : CoreTree n}, T.Valid k →
    ∀ A ∈ T.leaves, ∀ B ∈ T.leaves, ∀ C ∈ T.leaves, ¬ IsWeakDeltaTriple A B C
  | leaf X, _, A, hA, B, hB, C, _, hw => by
      rw [leaves, mem_singleton] at hA hB
      exact hw.1 (hA.trans hB.symm)
  | node D l r, h, A, hA, B, hB, C, hC, hw => by
      obtain ⟨_, _, hx, hl, hr⟩ := h
      obtain ⟨hab, hac, hbc, e1, e2⟩ := hw
      have same : ∀ {S : CoreTree n}, S.Valid k → ∀ x ∈ S.leaves, ∀ y ∈ S.leaves,
          S.core.card ≤ (x ∩ y).card := fun hS x hx' y hy' =>
        card_le_card (subset_inter (core_subset hS x hx') (core_subset hS y hy'))
      have m1 := min_le_left l.core.card r.core.card
      have m2 := min_le_right l.core.card r.core.card
      have cr : ∀ x ∈ r.leaves, ∀ y ∈ l.leaves,
          (x ∩ y).card < min l.core.card r.core.card := by
        intro x hx' y hy'; rw [inter_comm]; exact hx y hy' x hx'
      rcases mem_union.1 hA with a | a <;> rcases mem_union.1 hB with b | b <;>
        rcases mem_union.1 hC with c | c
      · exact not_weak hl A a B b C c ⟨hab, hac, hbc, e1, e2⟩
      · have := same hl A a B b; have := hx A a C c; omega
      · have := same hl A a C c; have := hx A a B b; omega
      · have := same hr B b C c; have := hx A a B b; omega
      · have := same hl B b C c; have := cr A a B b; omega
      · have := same hr A a C c; have := cr A a B b; omega
      · have := same hr A a B b; have := cr A a C c; omega
      · exact not_weak hr A a B b C c ⟨hab, hac, hbc, e1, e2⟩

lemma isAdmissible_leaves {T : CoreTree n} (h : T.Valid k) : IsAdmissible k T.leaves :=
  ⟨card_leaf h, not_weak h⟩

/-! ### The upper bound -/

/-- The sum of `log (leaves below v / leaves below the child)` over the splits on the path to
`x`, each step multiplied by `φ` of the weight of the split. -/
noncomputable def pathSum (φ : ℕ → ℝ) : CoreTree n → Finset (Fin n) → ℝ
  | leaf _, _ => 0
  | node C l r, x =>
      let w := min l.core.card r.core.card - C.card
      if x ∈ l.leaves then
        φ w * Real.log (((node C l r).leaves.card : ℝ) / l.leaves.card) + pathSum φ l x
      else
        φ w * Real.log (((node C l r).leaves.card : ℝ) / r.leaves.card) + pathSum φ r x

lemma sum_pathSum_node (φ : ℕ → ℝ) {C : Finset (Fin n)} {l r : CoreTree n}
    (h : (node C l r).Valid k) :
    ∑ x ∈ (node C l r).leaves, pathSum φ (node C l r) x =
      φ (min l.core.card r.core.card - C.card) *
        ((l.leaves.card : ℝ) * Real.log (((node C l r).leaves.card : ℝ) / l.leaves.card) +
          (r.leaves.card : ℝ) * Real.log (((node C l r).leaves.card : ℝ) / r.leaves.card)) +
      ((∑ x ∈ l.leaves, pathSum φ l x) + ∑ x ∈ r.leaves, pathSum φ r x) := by
  have hd := disjoint_leaves h
  conv_lhs => arg 1; rw [leaves]
  rw [sum_union hd]
  have e1 : ∀ x ∈ l.leaves, pathSum φ (node C l r) x =
      φ (min l.core.card r.core.card - C.card) *
        Real.log (((node C l r).leaves.card : ℝ) / l.leaves.card) + pathSum φ l x := by
    intro x hx; simp only [pathSum, ite_eq_left hx]
  have e2 : ∀ x ∈ r.leaves, pathSum φ (node C l r) x =
      φ (min l.core.card r.core.card - C.card) *
        Real.log (((node C l r).leaves.card : ℝ) / r.leaves.card) + pathSum φ r x := by
    intro x hx
    simp only [pathSum, ite_eq_right (disjoint_right.1 hd hx)]
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_add_distrib, sum_add_distrib, sum_const,
    sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- The entropy of a binary split is at most one bit. -/
lemma split_entropy_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log ((a + b) / a) + b * Real.log ((a + b) / b) ≤ (a + b) * Real.log 2 := by
  have key : ∀ c : ℝ, 0 < c → c * Real.log ((a + b) / c) ≤ (a + b) / 2 - c + c * Real.log 2 := by
    intro c hc
    have h := Real.log_le_sub_one_of_pos (x := (a + b) / (2 * c)) (by positivity)
    have e : Real.log ((a + b) / c) = Real.log ((a + b) / (2 * c)) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      congr 1; field_simp
    rw [e]
    have h' := mul_le_mul_of_nonneg_left h hc.le
    have : c * ((a + b) / (2 * c) - 1) = (a + b) / 2 - c := by field_simp
    nlinarith
  have := key a ha
  have := key b hb
  linarith

/-- Summed over the leaves, the weights of the splits on the path, each times the logarithm of
the branching ratio, are at most `log 2 · |leaves| · (k - |core|)`. -/
lemma sum_weighted_le : ∀ {T : CoreTree n}, T.Valid k →
    ∑ x ∈ T.leaves, pathSum (fun w => (w : ℝ)) T x ≤
      Real.log 2 * T.leaves.card * ((k : ℝ) - T.core.card)
  | leaf A, h => by
      have : A.card = k := h
      simp [pathSum, leaves, core, this]
  | node C l r, h => by
      have hw := core_card_lt h
      have hl : l.Valid k := h.2.2.2.1
      have hr : r.Valid k := h.2.2.2.2
      have il := sum_weighted_le hl
      have ir := sum_weighted_le hr
      set w := min l.core.card r.core.card - C.card with hwdef
      have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have al : (0 : ℝ) < l.leaves.card := by exact_mod_cast (leaves_nonempty l).card_pos
      have ar : (0 : ℝ) < r.leaves.card := by exact_mod_cast (leaves_nonempty r).card_pos
      have hn : ((node C l r).leaves.card : ℝ) = l.leaves.card + r.leaves.card := by
        exact_mod_cast card_leaves_node h
      have cl : (w : ℝ) + C.card ≤ l.core.card := by
        exact_mod_cast (show w + C.card ≤ l.core.card by omega)
      have cr : (w : ℝ) + C.card ≤ r.core.card := by
        exact_mod_cast (show w + C.card ≤ r.core.card by omega)
      rw [sum_pathSum_node _ h, ← hwdef, hn]
      have e := mul_le_mul_of_nonneg_left (split_entropy_le al ar) (Nat.cast_nonneg (α := ℝ) w)
      have pl : Real.log 2 * l.leaves.card * ((k : ℝ) - l.core.card + w) ≤
          Real.log 2 * l.leaves.card * ((k : ℝ) - C.card) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h2 al.le)
      have pr : Real.log 2 * r.leaves.card * ((k : ℝ) - r.core.card + w) ≤
          Real.log 2 * r.leaves.card * ((k : ℝ) - C.card) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h2 ar.le)
      simp only [core]
      nlinarith

/-- `Y` meets the complement of every core on the path to `x` in at least
`min t (k - |core|)` points. -/
def Good (k t : ℕ) : CoreTree n → Finset (Fin n) → Finset (Fin n) → Prop
  | leaf A, _, Y => min t (k - A.card) ≤ (Y \ A).card
  | node C l r, x, Y => min t (k - C.card) ≤ (Y \ C).card ∧
      (x ∈ l.leaves → Good k t l x Y) ∧ (x ∈ r.leaves → Good k t r x Y)

lemma exists_good (t : ℕ) : ∀ {T : CoreTree n}, T.Valid k → ∀ x ∈ T.leaves,
    ∃ Y : Finset (Fin n), Y ⊆ x \ T.core ∧ Y.card = min t (k - T.core.card) ∧ Good k t T x Y
  | leaf A, h, x, hx => by
      have hA : A.card = k := h
      refine ⟨∅, empty_subset _, ?_, ?_⟩ <;> simp [core, Good, hA]
  | node C l r, h, x, hx => by
      have step : ∀ S : CoreTree n, S.Valid k → C ⊆ S.core → x ∈ S.leaves →
          (∃ Y : Finset (Fin n), Y ⊆ x \ S.core ∧ Y.card = min t (k - S.core.card) ∧
            Good k t S x Y) →
          ∃ Y : Finset (Fin n), Y ⊆ x \ C ∧ Y.card = min t (k - C.card) ∧
            ∃ Y₀ ⊆ Y, Good k t S x Y₀ := by
        intro S hS hCS hxS ⟨Y₀, h1, h2, h3⟩
        have hsub : Y₀ ⊆ x \ C := h1.trans (sdiff_subset_sdiff Subset.rfl hCS)
        have hc := card_sdiff_of_subset (hCS.trans (core_subset hS x hxS))
        rw [card_leaf hS x hxS] at hc
        have := card_le_card hCS
        obtain ⟨Y, a, b, c⟩ := exists_subsuperset_card_eq (s := Y₀) (t := x \ C)
          (n := min t (k - C.card)) hsub (by omega) (by omega)
        exact ⟨Y, b, c, Y₀, a, h3⟩
      have mono : ∀ (S : CoreTree n) (Y₀ Y : Finset (Fin n)), Y₀ ⊆ Y →
          Good k t S x Y₀ → Good k t S x Y := by
        intro S Y₀ Y hY
        induction S with
        | leaf A => exact fun g => le_trans g (card_le_card (sdiff_subset_sdiff hY Subset.rfl))
        | node D a b iha ihb =>
          exact fun g => ⟨g.1.trans (card_le_card (sdiff_subset_sdiff hY Subset.rfl)),
            fun m => iha (g.2.1 m), fun m => ihb (g.2.2 m)⟩
      have hd := disjoint_leaves h
      have self : ∀ Y : Finset (Fin n), Y ⊆ x \ C → Y.card = min t (k - C.card) →
          min t (k - C.card) ≤ (Y \ C).card := by
        intro Y hY hc
        rw [sdiff_eq_self_of_disjoint (disjoint_of_subset_left hY sdiff_disjoint), hc]
      obtain ⟨hCl, hCr, _, hl, hr⟩ := h
      rcases mem_union.1 hx with hxl | hxr
      · obtain ⟨Y, a, b, Y₀, c, g⟩ := step l hl hCl hxl (exists_good t hl x hxl)
        exact ⟨Y, a, b, self Y a b, fun _ => mono l Y₀ Y c g,
          fun m => absurd m (disjoint_left.1 hd hxl)⟩
      · obtain ⟨Y, a, b, Y₀, c, g⟩ := step r hr hCr hxr (exists_good t hr x hxr)
        exact ⟨Y, a, b, self Y a b, fun m => absurd hxr (disjoint_left.1 hd m),
          fun _ => mono r Y₀ Y c g⟩

/-- Leaves with a common tail have total conditional weight at most one. -/
lemma sum_exp_le (t : ℕ) (Y : Finset (Fin n)) : ∀ {T : CoreTree n}, T.Valid k →
    ∀ S ⊆ T.leaves, (∀ x ∈ S, Y ⊆ x ∧ Good k t T x Y) →
      ∑ x ∈ S, Real.exp (-pathSum (fun w => if t < w then 1 else 0) T x) ≤ 1
  | leaf A, _, S, hS, _ => by
      have : S.card ≤ 1 := card_le_card hS
      simpa [pathSum] using this
  | node C l r, h, S, hS, hY => by
      have hw := core_card_lt h
      have hd := disjoint_leaves h
      have hn := card_leaves_node h
      obtain ⟨hCl, hCr, hcross, hl, hr⟩ := h
      set φ : ℕ → ℝ := fun w => if t < w then 1 else 0 with hφ
      set w := min l.core.card r.core.card - C.card with hwdef
      set Sl := S.filter (· ∈ l.leaves) with hSl
      set Sr := S.filter (· ∈ r.leaves) with hSr
      have hSu : S = Sl ∪ Sr := by
        ext x
        simp only [hSl, hSr, mem_union, mem_filter]
        constructor
        · intro hx
          rcases mem_union.1 (hS hx) with a | a
          · exact Or.inl ⟨hx, a⟩
          · exact Or.inr ⟨hx, a⟩
        · rintro (a | a) <;> exact a.1
      have hdS : Disjoint Sl Sr := by
        rw [disjoint_left]
        intro x a b
        exact disjoint_left.1 hd (mem_filter.1 a).2 (mem_filter.1 b).2
      have il := sum_exp_le t Y hl Sl (fun x hx => (mem_filter.1 hx).2) (fun x hx => by
        have m := mem_filter.1 hx
        exact ⟨(hY x m.1).1, (hY x m.1).2.2.1 m.2⟩)
      have ir := sum_exp_le t Y hr Sr (fun x hx => (mem_filter.1 hx).2) (fun x hx => by
        have m := mem_filter.1 hx
        exact ⟨(hY x m.1).1, (hY x m.1).2.2.2 m.2⟩)
      rw [← hφ] at il ir
      set c : ℕ → ℝ := fun a =>
        Real.exp (-(φ w * Real.log (((node C l r).leaves.card : ℝ) / a))) with hc
      have el : ∑ x ∈ Sl, Real.exp (-pathSum φ (node C l r) x) =
          c l.leaves.card * ∑ x ∈ Sl, Real.exp (-pathSum φ l x) := by
        rw [mul_sum]
        refine sum_congr rfl fun x hx => ?_
        simp only [hc, pathSum, ite_eq_left (mem_filter.1 hx).2]
        rw [← Real.exp_add, ← hwdef, neg_add]
      have er : ∑ x ∈ Sr, Real.exp (-pathSum φ (node C l r) x) =
          c r.leaves.card * ∑ x ∈ Sr, Real.exp (-pathSum φ r x) := by
        rw [mul_sum]
        refine sum_congr rfl fun x hx => ?_
        simp only [hc, pathSum, ite_eq_right (disjoint_right.1 hd (mem_filter.1 hx).2)]
        rw [← Real.exp_add, ← hwdef, neg_add]
      rw [hSu, sum_union hdS, el, er]
      by_cases htw : t < w
      · have hcv : ∀ a : ℕ, 0 < a → c a = a / (node C l r).leaves.card := by
          intro a ha
          have hN : (0 : ℝ) < (node C l r).leaves.card := by
            exact_mod_cast (leaves_nonempty (node C l r)).card_pos
          have ha' : (0 : ℝ) < a := by exact_mod_cast ha
          simp only [hc, hφ, ite_eq_left htw, one_mul]
          rw [Real.exp_neg, Real.exp_log (div_pos hN ha'), inv_div]
        rw [hcv _ (leaves_nonempty l).card_pos, hcv _ (leaves_nonempty r).card_pos]
        have hN : (0 : ℝ) < (node C l r).leaves.card := by
          exact_mod_cast (leaves_nonempty (node C l r)).card_pos
        calc (l.leaves.card : ℝ) / (node C l r).leaves.card * ∑ x ∈ Sl, Real.exp (-pathSum φ l x)
              + (r.leaves.card : ℝ) / (node C l r).leaves.card *
                ∑ x ∈ Sr, Real.exp (-pathSum φ r x)
            ≤ (l.leaves.card : ℝ) / (node C l r).leaves.card * 1
              + (r.leaves.card : ℝ) / (node C l r).leaves.card * 1 := by
              exact add_le_add
                (mul_le_mul_of_nonneg_left il (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
                (mul_le_mul_of_nonneg_left ir (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          _ = 1 := by
              rw [mul_one, mul_one, ← add_div, div_eq_one_iff_eq hN.ne']
              exact_mod_cast hn.symm
      · have hc1 : ∀ a, c a = 1 := by
          intro a
          simp only [hc, hφ, ite_eq_right htw, zero_mul, neg_zero, Real.exp_zero]
        rw [hc1, hc1, one_mul, one_mul]
        have : Sl = ∅ ∨ Sr = ∅ := by
          by_contra hne
          rw [not_or, ← Ne, ← Ne, ← nonempty_iff_ne_empty, ← nonempty_iff_ne_empty] at hne
          obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hne
          have mx := mem_filter.1 hx
          have my := mem_filter.1 hy
          have hxy := hcross x mx.2 y my.2
          have hYC : min t (k - C.card) ≤ (Y \ C).card := (hY x mx.1).2.1
          have hsub : C ∪ Y ⊆ x ∩ y := union_subset
            (subset_inter (hCl.trans (core_subset hl x mx.2))
              (hCr.trans (core_subset hr y my.2)))
            (subset_inter (hY x mx.1).1 (hY y my.1).1)
          have h1 := card_le_card hsub
          rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff] at h1
          have h2 := core_card_le hl
          omega
        rcases this with e | e <;> rw [e, sum_empty]
        · rw [zero_add]; exact ir
        · rw [add_zero]; exact il

/-- `|F| (log |F| - t log n) ≤ Σ` of the path sums over splits of weight more than `t`. -/
lemma entropy_step {T : CoreTree n} (h : T.Valid k) (hn : 1 ≤ n) (t : ℕ) :
    (T.leaves.card : ℝ) * (Real.log T.leaves.card - t * Real.log n) ≤
      ∑ x ∈ T.leaves, pathSum (fun w => if t < w then 1 else 0) T x := by
  classical
  set g := fun x => pathSum (fun w => if t < w then 1 else 0) T x with hg
  have htail : ∀ x, ∃ Y : Finset (Fin n), x ∈ T.leaves →
      Y ⊆ x ∧ Y.card = min t (k - T.core.card) ∧ Good k t T x Y := by
    intro x
    by_cases hx : x ∈ T.leaves
    · obtain ⟨Y, a, b, c⟩ := exists_good t h x hx
      exact ⟨Y, fun _ => ⟨a.trans sdiff_subset, b, c⟩⟩
    · exact ⟨∅, fun hx' => absurd hx' hx⟩
  choose Y hY using htail
  set s := min t (k - T.core.card) with hs
  have hsum : ∑ x ∈ T.leaves, Real.exp (-g x) ≤ (n : ℝ) ^ t := by
    have hmaps : ∀ x ∈ T.leaves, Y x ∈ (univ : Finset (Fin n)).powersetCard s := fun x hx =>
      mem_powersetCard.2 ⟨subset_univ _, (hY x hx).2.1⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine le_trans (sum_le_sum (g := fun _ => (1 : ℝ)) fun y _ => ?_) ?_
    · refine sum_exp_le t y h _ (filter_subset _ _) fun x hx => ?_
      obtain ⟨hx1, rfl⟩ := mem_filter.1 hx
      exact ⟨(hY x hx1).1, (hY x hx1).2.2⟩
    · rw [sum_const, nsmul_eq_mul, mul_one, card_powersetCard, card_univ, Fintype.card_fin]
      calc ((n.choose s : ℕ) : ℝ) ≤ (n : ℝ) ^ s := by exact_mod_cast Nat.choose_le_pow n s
        _ ≤ (n : ℝ) ^ t := pow_le_pow_right₀ (by exact_mod_cast hn) (min_le_left _ _)
  set M : ℝ := (T.leaves.card : ℝ) with hM
  have hM0 : 0 < M := by rw [hM]; exact_mod_cast (leaves_nonempty T).card_pos
  have jensen := convexOn_exp.map_sum_le (t := T.leaves) (w := fun _ => M⁻¹)
    (p := fun x => -g x) (fun _ _ => inv_nonneg.2 hM0.le)
    (by rw [sum_const, nsmul_eq_mul, ← hM, mul_inv_cancel₀ hM0.ne']) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum, sum_neg_distrib] at jensen
  have h1 : Real.exp (M⁻¹ * -∑ x ∈ T.leaves, g x) ≤ M⁻¹ * (n : ℝ) ^ t :=
    jensen.trans (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hM0.le))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp, Real.log_mul (inv_ne_zero hM0.ne') (pow_ne_zero _ hn0.ne'), Real.log_inv,
    Real.log_pow] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hM0.le
  rw [← mul_assoc, mul_inv_cancel₀ hM0.ne', one_mul] at h3
  nlinarith

end CoreTree

/-- `D² / (2N) ≤ Σ_{t<k} (D - tN)₊` when `0 ≤ D ≤ kN`. -/
lemma sq_le_sum_pos_part {N : ℝ} (hN : 0 < N) :
    ∀ (k : ℕ) (D : ℝ), 0 ≤ D → D ≤ k * N → D ^ 2 ≤ 2 * N * ∑ t ∈ range k, max (D - t * N) 0
  | 0, D, h0, h1 => by
      have : D = 0 := le_antisymm (by simpa using h1) h0
      simp [this]
  | k + 1, D, h0, h1 => by
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, sub_zero, max_eq_left h0]
      have e : ∀ t ∈ range k, max (D - ((t + 1 : ℕ) : ℝ) * N) 0 = max ((D - N) - t * N) 0 := by
        intro t _; push_cast; ring_nf
      rw [sum_congr rfl e]
      have hs : 0 ≤ ∑ t ∈ range k, max ((D - N) - t * N) 0 :=
        sum_nonneg fun _ _ => le_max_right _ _
      rcases le_total D N with hD | hD
      · nlinarith
      · have ih := sq_le_sum_pos_part hN k (D - N) (by linarith) (by push_cast at h1; linarith)
        nlinarith

namespace CoreTree

variable {n k : ℕ}

/-- The entropy bound for one tree. -/
theorem logb_card_leaves_le {T : CoreTree n} (h : T.Valid k) (hn : 2 ≤ n) :
    Real.logb 2 T.leaves.card ≤ Real.sqrt (2 * k * Real.logb 2 n) := by
  set M : ℝ := (T.leaves.card : ℝ) with hM
  set D := Real.log M with hD
  set N := Real.log (n : ℝ) with hNdef
  have hM1 : 1 ≤ M := by rw [hM]; exact_mod_cast (leaves_nonempty T).card_pos
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  have hD0 : 0 ≤ D := Real.log_nonneg hM1
  have hN : 0 < N := Real.log_pos (by exact_mod_cast hn)
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcard : T.leaves.card ≤ n ^ k := by
    have : T.leaves ⊆ (univ : Finset (Fin n)).powersetCard k := fun x hx =>
      mem_powersetCard.2 ⟨subset_univ _, card_leaf h x hx⟩
    refine (card_le_card this).trans ?_
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow n k
  have hDk : D ≤ k * N := by
    have : M ≤ (n : ℝ) ^ k := by rw [hM]; exact_mod_cast hcard
    have := Real.log_le_log hM0 this
    rwa [Real.log_pow] at this
  have main : ∑ t ∈ range k, M * max (D - t * N) 0 ≤
      ∑ x ∈ T.leaves, pathSum (fun w => (w : ℝ)) T x := by
    have nonneg : ∀ (φ : ℕ → ℝ), (∀ w, 0 ≤ φ w) → ∀ (S : CoreTree n), S.Valid k →
        ∀ x, 0 ≤ pathSum φ S x := by
      intro φ hφ S
      induction S with
      | leaf A => intro _ x; simp [pathSum]
      | node C l r ihl ihr =>
        intro hS x
        have hn' := card_leaves_node hS
        have lg : ∀ a : ℕ, 0 < a → a ≤ (node C l r).leaves.card →
            0 ≤ Real.log (((node C l r).leaves.card : ℝ) / a) := by
          intro a ha hle
          refine Real.log_nonneg ?_
          rw [one_le_div (by exact_mod_cast ha)]
          exact_mod_cast hle
        simp only [pathSum]
        split_ifs
        · exact add_nonneg (mul_nonneg (hφ _)
            (lg _ (leaves_nonempty l).card_pos (by omega))) (ihl hS.2.2.2.1 x)
        · exact add_nonneg (mul_nonneg (hφ _)
            (lg _ (leaves_nonempty r).card_pos (by omega))) (ihr hS.2.2.2.2 x)
    have swap : ∀ (S : CoreTree n), S.Valid k → ∀ x,
        ∑ t ∈ range k, pathSum (fun w => if t < w then 1 else 0) S x ≤
          pathSum (fun w => (w : ℝ)) S x := by
      intro S
      induction S with
      | leaf A => intro _ x; simp [pathSum]
      | node C l r ihl ihr =>
        intro hS x
        have hn' := card_leaves_node hS
        have count : ∀ w : ℕ, ∑ t ∈ range k, (if t < w then (1 : ℝ) else 0) ≤ w := by
          intro w
          rw [sum_boole]
          have : (range k).filter (· < w) ⊆ range w := fun t ht => by
            simp only [mem_filter, mem_range] at ht ⊢; exact ht.2
          exact_mod_cast (card_le_card this).trans (card_range w).le
        have lg : ∀ a : ℕ, 0 < a → a ≤ (node C l r).leaves.card →
            0 ≤ Real.log (((node C l r).leaves.card : ℝ) / a) := by
          intro a ha hle
          refine Real.log_nonneg ?_
          rw [one_le_div (by exact_mod_cast ha)]
          exact_mod_cast hle
        simp only [pathSum]
        split_ifs with hx
        all_goals rw [sum_add_distrib, ← sum_mul]
        · exact add_le_add (mul_le_mul_of_nonneg_right (count _)
            (lg _ (leaves_nonempty l).card_pos (by omega))) (ihl hS.2.2.2.1 x)
        · exact add_le_add (mul_le_mul_of_nonneg_right (count _)
            (lg _ (leaves_nonempty r).card_pos (by omega))) (ihr hS.2.2.2.2 x)
    calc ∑ t ∈ range k, M * max (D - t * N) 0
        ≤ ∑ t ∈ range k, ∑ x ∈ T.leaves, pathSum (fun w => if t < w then 1 else 0) T x := by
          refine sum_le_sum fun t _ => ?_
          rw [mul_max_of_nonneg _ _ hM0.le, mul_zero]
          refine max_le (entropy_step h (by omega) t) (sum_nonneg fun x _ => ?_)
          exact nonneg _ (fun w => by split_ifs <;> norm_num) T h x
      _ = ∑ x ∈ T.leaves, ∑ t ∈ range k, pathSum (fun w => if t < w then 1 else 0) T x :=
          sum_comm
      _ ≤ _ := sum_le_sum fun x _ => swap T h x
  have upper : ∑ t ∈ range k, max (D - t * N) 0 ≤ Real.log 2 * k := by
    have h1 := main.trans (sum_weighted_le h)
    rw [← mul_sum, ← hM] at h1
    have h3 : Real.log 2 * M * ((k : ℝ) - T.core.card) ≤ M * (Real.log 2 * k) := by
      have : (0 : ℝ) ≤ T.core.card := Nat.cast_nonneg _
      nlinarith [mul_nonneg (mul_nonneg h2.le hM0.le) this]
    exact le_of_mul_le_mul_left (h1.trans h3) hM0
  have key : D ^ 2 ≤ 2 * N * (Real.log 2 * k) :=
    (sq_le_sum_pos_part hN k D hD0 hDk).trans
      (mul_le_mul_of_nonneg_left upper (by linarith))
  refine Real.le_sqrt_of_sq_le ?_
  have e1 : Real.logb 2 M = D / Real.log 2 := rfl
  have e2 : Real.logb 2 (n : ℝ) = N / Real.log 2 := rfl
  rw [e1, e2, div_pow, div_le_iff₀ (by positivity)]
  calc D ^ 2 ≤ 2 * N * (Real.log 2 * k) := key
    _ = 2 * k * (N / Real.log 2) * Real.log 2 ^ 2 := by field_simp

end CoreTree

open CoreTree

/-! ### The two maxima -/

open Classical in
/-- `G(n, k, 3)`: the largest admissible family. -/
noncomputable def weakMax (n k : ℕ) : ℕ :=
  ((univ : Finset (Finset (Finset (Fin n)))).filter (IsAdmissible k)).sup card

open Classical in
/-- `B(n, k)`: the largest family of leaf sets of a tree with nested cores. -/
noncomputable def treeMax (n k : ℕ) : ℕ :=
  ((univ : Finset (Finset (Finset (Fin n)))).filter
    (fun F => ∃ T : CoreTree n, T.Valid k ∧ T.leaves = F)).sup card

lemma card_le_weakMax {n k : ℕ} {F : Finset (Finset (Fin n))} (h : IsAdmissible k F) :
    F.card ≤ weakMax n k := by
  classical
  exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, h⟩)

lemma card_le_treeMax {n k : ℕ} {T : CoreTree n} (h : T.Valid k) :
    T.leaves.card ≤ treeMax n k := by
  classical
  exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, T, h, rfl⟩)

/-- The maximum `weakMax` is attained. -/
lemma exists_weakMax (n k : ℕ) :
    ∃ F : Finset (Finset (Fin n)), IsAdmissible k F ∧ F.card = weakMax n k := by
  classical
  have hne : ((univ : Finset (Finset (Finset (Fin n)))).filter (IsAdmissible k)).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ _, by simp [IsAdmissible]⟩⟩
  obtain ⟨F, hF, e⟩ := exists_mem_eq_sup _ hne card
  exact ⟨F, (mem_filter.1 hF).2, e.symm⟩

/-- A nonzero `treeMax` is attained by a tree. -/
lemma exists_treeMax {n k : ℕ} (h : 0 < treeMax n k) :
    ∃ T : CoreTree n, T.Valid k ∧ T.leaves.card = treeMax n k := by
  classical
  have hne : ((univ : Finset (Finset (Finset (Fin n)))).filter
      (fun F => ∃ T : CoreTree n, T.Valid k ∧ T.leaves = F)).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro e
    rw [treeMax, e, sup_empty] at h
    exact lt_irrefl _ h
  obtain ⟨F, hF, e⟩ := exists_mem_eq_sup _ hne card
  obtain ⟨T, hT, rfl⟩ := (mem_filter.1 hF).2
  exact ⟨T, hT, e.symm⟩

/-- `B(n, k) ≤ G(n, k, 3)`. -/
theorem treeMax_le_weakMax (n k : ℕ) : treeMax n k ≤ weakMax n k := by
  classical
  refine Finset.sup_le fun F hF => ?_
  obtain ⟨T, hT, rfl⟩ := (mem_filter.1 hF).2
  exact card_le_weakMax (isAdmissible_leaves hT)

/-- `log₂ B(n, k) ≤ √(2 k log₂ n)` for `n ≥ 2`. -/
theorem logb_treeMax_le {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Real.logb 2 (treeMax n k) ≤ Real.sqrt (2 * k * Real.logb 2 n) := by
  rcases Nat.eq_zero_or_pos (treeMax n k) with h | h
  · rw [h, Nat.cast_zero, Real.logb_zero]; exact Real.sqrt_nonneg _
  · obtain ⟨T, hT, e⟩ := exists_treeMax h
    rw [← e]; exact logb_card_leaves_le hT hn

/-! ### The construction -/

section Construction

variable (b d : ℕ) (m : ℕ → ℕ)

/-- A slot: a level and an index among the `m level` alphabets of that level. -/
abbrev Slot := Σ i : Fin d, Fin (m i)

/-- One alphabet, `𝔽₂^b`. -/
abbrev Alpha := Fin b → ZMod 2

/-- The point of the slot `s` chosen by the word `x`, for the matrices `M`. -/
def point (M : Slot d m → Fin d → Alpha b) (x : ℕ → ZMod 2) (s : Slot d m) : Alpha b :=
  ∑ c ∈ Iic s.1, x c • M s c

/-- Counting matrices: a nonzero difference in a column makes the agreement probability `1/q`. -/
lemma card_column {d b : ℕ} (z : Fin d → ZMod 2) (i l : Fin d) (hil : i ≤ l) (hz : z i = 1) :
    (univ.filter fun t : Fin d → Alpha b => ∑ c ∈ Iic l, z c • t c = 0).card * 2 ^ b =
      Fintype.card (Fin d → Alpha b) := by
  set φ : (Fin d → Alpha b) → Alpha b := fun t => ∑ c ∈ Iic l, z c • t c with hφ
  have hadd : ∀ s t, φ (s + t) = φ s + φ t := by
    intro s t; simp [hφ, smul_add, sum_add_distrib]
  have hsingle : ∀ v, φ (Pi.single i v) = v := by
    intro v
    simp only [hφ]
    rw [sum_eq_single i]
    · simp [hz]
    · intro c _ hc; simp [Pi.single_eq_of_ne hc]
    · intro h; exact absurd (mem_Iic.2 hil) h
  have hsub : ∀ s v, φ (s - Pi.single i v) = φ s - v := by
    intro s v
    have := hadd (s - Pi.single i v) (Pi.single i v)
    rw [sub_add_cancel, hsingle] at this
    rw [this, add_sub_cancel_right]
  have e : {t // φ t = 0} × Alpha b ≃ (Fin d → Alpha b) :=
    { toFun := fun p => p.1.1 + Pi.single i p.2
      invFun := fun u => (⟨u - Pi.single i (φ u), by rw [hsub, sub_self]⟩, φ u)
      left_inv := by
        rintro ⟨⟨t, ht⟩, v⟩
        have h : φ (t + Pi.single i v) = v := by rw [hadd, ht, hsingle, zero_add]
        refine Prod.ext (Subtype.ext ?_) h
        simp [h]
      right_inv := fun u => by simp }
  have := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_subtype] at this
  simpa [hφ, Alpha] using this

lemma card_agree {b d : ℕ} {m : ℕ → ℕ} (z : Fin d → ZMod 2) (i : Fin d) (hz : z i = 1)
    (J : Finset (Slot d m)) (hJ : ∀ s ∈ J, i ≤ s.1) :
    (univ.filter fun M : Slot d m → Fin d → Alpha b =>
        ∀ s ∈ J, ∑ c ∈ Iic s.1, z c • M s c = 0).card * (2 ^ b) ^ J.card =
      Fintype.card (Slot d m → Fin d → Alpha b) := by
  set A : Slot d m → Finset (Fin d → Alpha b) := fun s =>
    if s ∈ J then univ.filter (fun t => ∑ c ∈ Iic s.1, z c • t c = 0) else univ with hA
  have e : (univ.filter fun M : Slot d m → Fin d → Alpha b =>
      ∀ s ∈ J, ∑ c ∈ Iic s.1, z c • M s c = 0) = Fintype.piFinset A := by
    ext M
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, hA]
    constructor
    · intro h s
      split_ifs with hs
      · exact mem_filter.2 ⟨mem_univ _, h s hs⟩
      · exact mem_univ _
    · intro h s hs
      have := h s
      rw [ite_eq_left hs] at this
      exact (mem_filter.1 this).2
  have hprod : (2 ^ b) ^ J.card = ∏ s : Slot d m, if s ∈ J then 2 ^ b else 1 := by
    rw [prod_ite_mem, univ_inter, prod_const]
  rw [e, Fintype.card_piFinset, hprod, ← prod_mul_distrib]
  rw [Fintype.card_fun (α := Slot d m), ← card_univ (α := Slot d m), ← prod_const]
  refine prod_congr rfl fun s _ => ?_
  simp only [hA]
  split_ifs with hs
  · exact card_column z i s.1 (hJ s hs) hz
  · rw [mul_one, card_univ]

lemma card_first (i : Fin d) :
    (univ.filter fun z : Fin d → ZMod 2 => z i = 1 ∧ ∀ c < i, z c = 0).card ≤
      2 ^ (d - 1 - (i : ℕ)) := by
  have : (univ.filter fun z : Fin d → ZMod 2 => z i = 1 ∧ ∀ c < i, z c = 0).card ≤
      Fintype.card (Ioi i → ZMod 2) := by
    refine card_le_card_of_injOn (fun z c => z c.1) (fun _ _ => mem_univ _) ?_
    intro z hz w hw h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz hw
    funext c
    rcases lt_trichotomy c i with hc | hc | hc
    · rw [hz.2 c hc, hw.2 c hc]
    · rw [hc, hz.1, hw.1]
    · exact congrFun h ⟨c, mem_Ioi.2 hc⟩
  rwa [Fintype.card_fun, Fintype.card_coe, Fin.card_Ioi, ZMod.card] at this

lemma card_slot_filter (P : Fin d → Prop) [DecidablePred P] :
    (univ.filter fun s : Slot d m => P s.1).card = ∑ i ∈ univ.filter P, m i := by
  have : (univ.filter fun s : Slot d m => P s.1) = (univ.filter P).sigma fun _ => univ := by
    ext s; simp
  rw [this, card_sigma]
  simp

lemma card_slot_lt (h : ℕ) (hh : h ≤ d) :
    (univ.filter fun s : Slot d m => (s.1 : ℕ) < h).card = ∑ i ∈ range h, m i := by
  rw [card_slot_filter d m (fun i => (i : ℕ) < h), sum_filter,
    Fin.sum_univ_eq_sum_range (fun i => if i < h then m i else 0), ← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  omega

/-- The union bound: some choice of matrices has no difference with `m i` agreements. -/
lemma exists_good_matrices {b d : ℕ} {m : ℕ → ℕ} (hd : 0 < d) (S : ℕ)
    (hS : Fintype.card (Slot d m) ≤ S)
    (hterm : ∀ i : Fin d,
      (2 : ℝ) ^ (d - 1 - (i : ℕ)) * ((S : ℝ) / 2 ^ b) ^ m i ≤ 1 / (2 * d)) :
    ∃ M : Slot d m → Fin d → Alpha b, ∀ (z : Fin d → ZMod 2) (i : Fin d), z i = 1 →
      (∀ c < i, z c = 0) → ∀ J : Finset (Slot d m), J.card = m i → (∀ s ∈ J, i ≤ s.1) →
        ¬ ∀ s ∈ J, ∑ c ∈ Iic s.1, z c • M s c = 0 := by
  classical
  by_contra hcon
  set Ω := Fintype.card (Slot d m → Fin d → Alpha b) with hΩ
  have hΩ0 : (0 : ℝ) < Ω := by exact_mod_cast Fintype.card_pos
  set E : Fin d → (Fin d → ZMod 2) → Finset (Slot d m → Fin d → Alpha b) := fun i z =>
    ((univ.filter fun s : Slot d m => i ≤ s.1).powersetCard (m i)).biUnion fun J =>
      univ.filter fun M => ∀ s ∈ J, ∑ c ∈ Iic s.1, z c • M s c = 0 with hE
  set Z : Fin d → Finset (Fin d → ZMod 2) := fun i =>
    univ.filter fun z => z i = 1 ∧ ∀ c < i, z c = 0 with hZ
  have cover : (univ : Finset (Slot d m → Fin d → Alpha b)) ⊆
      univ.biUnion fun i => (Z i).biUnion (E i) := by
    intro M _
    by_contra hM
    refine hcon ⟨M, fun z i hz hz0 J hJ hJi hall => hM ?_⟩
    refine mem_biUnion.2 ⟨i, mem_univ _, mem_biUnion.2 ⟨z, mem_filter.2 ⟨mem_univ _, hz, hz0⟩, ?_⟩⟩
    refine mem_biUnion.2 ⟨J, mem_powersetCard.2 ⟨fun s hs => ?_, hJ⟩,
      mem_filter.2 ⟨mem_univ _, hall⟩⟩
    exact mem_filter.2 ⟨mem_univ _, hJi s hs⟩
  have bound : ∀ i : Fin d, ∀ z ∈ Z i, ((E i z).card : ℝ) ≤ Ω * ((S : ℝ) / 2 ^ b) ^ m i := by
    intro i z hz
    have hz' := (mem_filter.1 hz).2
    have h1 : ((E i z).card : ℝ) ≤
        ∑ _J ∈ (univ.filter fun s : Slot d m => i ≤ s.1).powersetCard (m i),
          (Ω : ℝ) / (2 ^ b) ^ m i := by
      refine le_trans (Nat.cast_le.2 card_biUnion_le) ?_
      rw [Nat.cast_sum]
      refine sum_le_sum fun J hJ => le_of_eq ?_
      obtain ⟨hJ1, hJ2⟩ := mem_powersetCard.1 hJ
      have := card_agree (b := b) z i hz'.1 J (fun s hs => (mem_filter.1 (hJ1 hs)).2)
      rw [hJ2, ← hΩ] at this
      rw [eq_div_iff (by positivity)]
      exact_mod_cast this
    rw [sum_const, nsmul_eq_mul, card_powersetCard] at h1
    refine h1.trans ?_
    have h2 : (((univ.filter fun s : Slot d m => i ≤ s.1).card.choose (m i) : ℕ) : ℝ) ≤
        (S : ℝ) ^ m i := by
      have : (univ.filter fun s : Slot d m => i ≤ s.1).card ≤ S :=
        (card_le_univ _).trans hS
      exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left this _)
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
    rw [div_pow]; ring
  have total : (Ω : ℝ) ≤ ∑ i : Fin d, (Ω : ℝ) / (2 * d) := by
    have h0 : Ω ≤ ∑ i : Fin d, ∑ z ∈ Z i, (E i z).card := by
      rw [hΩ, ← card_univ]
      exact (card_le_card cover).trans (card_biUnion_le.trans
        (sum_le_sum fun i _ => card_biUnion_le))
    refine (Nat.cast_le.2 h0).trans ?_
    push_cast
    refine sum_le_sum fun i _ => ?_
    refine (sum_le_sum (bound i)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc : ((Z i).card : ℝ) ≤ 2 ^ (d - 1 - (i : ℕ)) := by exact_mod_cast card_first d i
    calc ((Z i).card : ℝ) * (Ω * ((S : ℝ) / 2 ^ b) ^ m i)
        ≤ 2 ^ (d - 1 - (i : ℕ)) * (Ω * ((S : ℝ) / 2 ^ b) ^ m i) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = Ω * (2 ^ (d - 1 - (i : ℕ)) * ((S : ℝ) / 2 ^ b) ^ m i) := by ring
      _ ≤ Ω * (1 / (2 * d)) := mul_le_mul_of_nonneg_left (hterm i) hΩ0.le
      _ = Ω / (2 * d) := by ring
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  have : (d : ℝ) * ((Ω : ℝ) / (2 * d)) = Ω / 2 := by
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  linarith

end Construction

/-- The complete binary tree on the words of length `d`, below the prefix of length `h` of `x`. -/
def build {n : ℕ} (cores : ℕ → (ℕ → ZMod 2) → Finset (Fin n)) :
    ℕ → ℕ → (ℕ → ZMod 2) → CoreTree n
  | h, 0, x => .leaf (cores h x)
  | h, r + 1, x => .node (cores h x) (build cores (h + 1) r (Function.update x h 0))
      (build cores (h + 1) r (Function.update x h 1))

lemma core_build {n : ℕ} (cores : ℕ → (ℕ → ZMod 2) → Finset (Fin n)) (h r : ℕ)
    (x : ℕ → ZMod 2) : (build cores h r x).core = cores h x := by
  cases r <;> rfl

lemma mem_leaves_build {n : ℕ} (cores : ℕ → (ℕ → ZMod 2) → Finset (Fin n)) :
    ∀ (r h : ℕ) (x : ℕ → ZMod 2) (A), A ∈ (build cores h r x).leaves →
      ∃ y : ℕ → ZMod 2, (∀ c < h, y c = x c) ∧ A = cores (h + r) y
  | 0, h, x, A, hA => by
      rw [build, CoreTree.leaves, mem_singleton] at hA
      exact ⟨x, fun _ _ => rfl, hA⟩
  | r + 1, h, x, A, hA => by
      have key : ∀ v : ZMod 2, A ∈ (build cores (h + 1) r (Function.update x h v)).leaves →
          ∃ y : ℕ → ZMod 2, (∀ c < h, y c = x c) ∧ A = cores (h + (r + 1)) y := by
        intro v hv
        obtain ⟨y, hy, e⟩ := mem_leaves_build cores r (h + 1) _ A hv
        refine ⟨y, fun c hc => ?_, by rw [e, add_right_comm, add_assoc]⟩
        rw [hy c (by omega), Function.update_of_ne (by omega)]
      rcases mem_union.1 hA with hA | hA
      · exact key 0 hA
      · exact key 1 hA

/-- A tree with `2^d` leaves, from alphabets `𝔽₂^b` and `m i` slots at level `i`. -/
theorem exists_tree {n k b d : ℕ} {m : ℕ → ℕ} (hd : 0 < d)
    (hM : ∑ i ∈ range d, m i ≤ k)
    (hn : (∑ i ∈ range d, m i) * 2 ^ b + (k - ∑ i ∈ range d, m i) ≤ n)
    (hterm : ∀ i < d, (2 : ℝ) ^ (d - 1 - i) * ((k : ℝ) / 2 ^ b) ^ m i ≤ 1 / (2 * d)) :
    ∃ T : CoreTree n, T.Valid k ∧ T.leaves.card = 2 ^ d := by
  classical
  set K := ∑ i ∈ range d, m i with hK
  have hslots : Fintype.card (Slot d m) = K := by
    have h1 := card_slot_lt d m d le_rfl
    rw [filter_true_of_mem (fun s _ => s.1.2), card_univ] at h1
    exact h1
  obtain ⟨M, hgood⟩ := exists_good_matrices (b := b) (m := m) hd k (hslots ▸ hM)
    (fun i => hterm i i.2)
  have hcard : Fintype.card ((Slot d m × Alpha b) ⊕ Fin (k - K)) ≤ Fintype.card (Fin n) := by
    have : Fintype.card (Alpha b) = 2 ^ b := by simp [Alpha]
    rw [Fintype.card_sum, Fintype.card_prod, hslots, this, Fintype.card_fin, Fintype.card_fin]
    exact hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  -- the slot points of the word `x` on a set of slots, together with the common points
  set F : (ℕ → ZMod 2) → Finset (Slot d m) → Finset ((Slot d m × Alpha b) ⊕ Fin (k - K)) :=
    fun x J => (J.image fun s => Sum.inl (s, point b d m M x s)) ∪ univ.image Sum.inr with hF
  set cores : ℕ → (ℕ → ZMod 2) → Finset (Fin n) := fun h x =>
    (F x (univ.filter fun s : Slot d m => (s.1 : ℕ) < h)).map e with hcores
  have cardF : ∀ x J, (F x J).card = J.card + (k - K) := by
    intro x J
    simp only [hF]
    rw [card_union_of_disjoint, card_image_of_injective, card_image_of_injective,
      card_univ, Fintype.card_fin]
    · exact Sum.inr_injective
    · intro s t h; exact (Prod.ext_iff.1 (Sum.inl_injective h)).1
    · rw [disjoint_left]
      intro a ha hb
      obtain ⟨_, _, rfl⟩ := mem_image.1 ha
      obtain ⟨_, _, h⟩ := mem_image.1 hb
      exact Sum.inr_ne_inl h
  have cardc : ∀ h ≤ d, ∀ x, (cores h x).card = ∑ i ∈ range h, m i + (k - K) := by
    intro h hh x
    simp only [hcores]
    rw [card_map, cardF, card_slot_lt d m h hh]
  have nested : ∀ h x (v : ZMod 2), cores h x ⊆ cores (h + 1) (Function.update x h v) := by
    intro h x v
    simp only [hcores]
    rw [map_subset_map]
    refine union_subset_union_left fun a ha => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ha
    have hs' := (mem_filter.1 hs).2
    refine mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ _, by omega⟩, ?_⟩
    have : point b d m M (Function.update x h v) s = point b d m M x s := by
      refine sum_congr rfl fun c hc => ?_
      have : (c : ℕ) ≤ s.1 := Fin.le_def.1 (mem_Iic.1 hc)
      rw [Function.update_of_ne (by omega)]
    rw [this]
  have valid : ∀ r h x, h + r = d → (build cores h r x).Valid k ∧
      (build cores h r x).leaves.card = 2 ^ r := by
    intro r
    induction r with
    | zero =>
      intro h x hh
      have hh' : h = d := by omega
      refine ⟨?_, by simp [build, CoreTree.leaves]⟩
      show (cores h x).card = k
      rw [cardc h (by omega), hh', ← hK]; omega
    | succ r ih =>
      intro h x hh
      have hhd : h < d := by omega
      have il := ih (h + 1) (Function.update x h 0) (by omega)
      have ir := ih (h + 1) (Function.update x h 1) (by omega)
      have hv : (build cores h (r + 1) x).Valid k := by
        refine ⟨?_, ?_, ?_, il.1, ir.1⟩
        · rw [core_build]; exact nested h x 0
        · rw [core_build]; exact nested h x 1
        intro A hA B hB
        obtain ⟨y, hy, rfl⟩ := mem_leaves_build cores _ _ _ _ hA
        obtain ⟨w, hw, rfl⟩ := mem_leaves_build cores _ _ _ _ hB
        rw [core_build, core_build, cardc (h + 1) (by omega), cardc (h + 1) (by omega),
          min_self, sum_range_succ, show h + 1 + r = d by omega]
        set i : Fin d := ⟨h, hhd⟩ with hi
        set z : Fin d → ZMod 2 := fun c => y c - w c with hz
        have hzi : z i = 1 := by
          have h1 := hy h (by omega)
          have h2 := hw h (by omega)
          rw [Function.update_self] at h1 h2
          simp only [hz, hi, h1, h2]
          decide
        have hz0 : ∀ c < i, z c = 0 := by
          intro c hc
          have hc' : (c : ℕ) < h := hc
          have h1 := hy c (by omega)
          have h2 := hw c (by omega)
          rw [Function.update_of_ne (by omega)] at h1 h2
          simp only [hz, h1, h2, sub_self]
        set J := univ.filter fun s : Slot d m => i ≤ s.1 ∧ point b d m M y s = point b d m M w s
          with hJ
        have hJm : J.card < m h := by
          by_contra hge
          obtain ⟨J', hJ', hc⟩ := exists_subset_card_eq (not_lt.1 hge)
          refine hgood z i hzi hz0 J' hc (fun s hs => (mem_filter.1 (hJ' hs)).2.1)
            fun s hs => ?_
          have := (mem_filter.1 (hJ' hs)).2.2
          simp only [hz, sub_smul, sum_sub_distrib]
          exact sub_eq_zero.2 this
        have hsub : cores d y ∩ cores d w ⊆
            (F y ((univ.filter fun s : Slot d m => (s.1 : ℕ) < h) ∪ J)).map e := by
          intro a ha
          rw [mem_inter] at ha
          simp only [hcores, Finset.mem_map] at ha
          obtain ⟨⟨u, hu, rfl⟩, ⟨u', hu', he⟩⟩ := ha
          have := e.injective he; subst this
          refine mem_map_of_mem _ ?_
          rcases mem_union.1 hu with hu1 | hu1
          · obtain ⟨s, _, rfl⟩ := mem_image.1 hu1
            refine mem_union_left _ (mem_image.2 ⟨s, ?_, rfl⟩)
            by_cases hsh : (s.1 : ℕ) < h
            · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hsh⟩)
            refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩)
            · show h ≤ (s.1 : ℕ)
              omega
            rcases mem_union.1 hu' with h' | h'
            · obtain ⟨t, _, ht⟩ := mem_image.1 h'
              obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Sum.inl_injective ht)
              simp only at h1 h2
              subst h1
              exact h2.symm
            · obtain ⟨t, _, ht⟩ := mem_image.1 h'
              exact absurd ht Sum.inr_ne_inl
          · exact mem_union_right _ hu1
        have h1 := card_le_card hsub
        rw [card_map, cardF] at h1
        have h2 := card_union_le (univ.filter fun s : Slot d m => (s.1 : ℕ) < h) J
        rw [card_slot_lt d m h hhd.le] at h2
        omega
      refine ⟨hv, ?_⟩
      have := card_leaves_node hv
      rw [show (build cores h (r + 1) x).leaves.card = _ from this, il.2, ir.2]
      ring
  exact ⟨build cores 0 d 0, (valid d 0 0 (by omega)).1, (valid d 0 0 (by omega)).2⟩

/-- **The finite lower bound.** With `b = ⌊log₂ (n/k)⌋`, `L = b - log₂ k` and
`d = ⌊√(2kL) - b - 1⌋`: if `L > 0` and `d ≥ 1` then `2^d ≤ B(n, k)`. -/
theorem two_pow_le_treeMax {n k b d : ℕ} {L : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hb : b = Nat.log 2 (n / k)) (hL : L = b - Real.logb 2 k)
    (hddef : d = ⌊Real.sqrt (2 * k * L) - b - 1⌋₊) (hL0 : 0 < L) (hd : 1 ≤ d) :
    2 ^ d ≤ treeMax n k := by
  set m : ℕ → ℕ := fun i => ⌈(((d : ℝ) - i) + Real.logb 2 d) / L⌉₊ with hm
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hlogd : 0 ≤ Real.logb 2 d := Real.logb_nonneg one_lt_two (by exact_mod_cast hd)
  have hlogk : 0 ≤ Real.logb 2 k := Real.logb_nonneg one_lt_two (by exact_mod_cast hk)
  have hdle : (d : ℝ) ≤ Real.sqrt (2 * k * L) - b - 1 := by
    rw [hddef]
    refine Nat.floor_le ?_
    by_contra h
    rw [hddef, Nat.floor_of_nonpos (by linarith)] at hd
    omega
  have hsq : Real.sqrt (2 * k * L) ^ 2 = 2 * k * L := Real.sq_sqrt (by positivity)
  have hdk : (d : ℝ) ≤ k := by
    have h1 : Real.sqrt (2 * k * L) ≤ k + L / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg ((k : ℝ) - L / 2)]
    have : L ≤ b := by rw [hL]; linarith
    linarith
  have hlogdk : Real.logb 2 d ≤ b - L := by
    have := Real.logb_le_logb_of_le one_lt_two hd0 hdk
    rw [hL]; linarith
  have hgauss : ∀ j : ℕ, ∑ i ∈ range j, 2 * ((d : ℝ) - i + Real.logb 2 d) =
      2 * j * d - j * (j - 1) + 2 * j * Real.logb 2 d := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ, ih]; push_cast; ring
  have hMle : ∑ i ∈ range d, m i ≤ k := by
    have h1 : 2 * L * ((∑ i ∈ range d, m i : ℕ) : ℝ) ≤
        ∑ i ∈ range d, (2 * ((d : ℝ) - i + Real.logb 2 d) + 2 * L) := by
      rw [Nat.cast_sum, mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hi' : (i : ℝ) < d := by exact_mod_cast mem_range.1 hi
      have h2 : (m i : ℝ) < ((d : ℝ) - i + Real.logb 2 d) / L + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (by linarith) hL0.le)
      have h3 := mul_le_mul_of_nonneg_left h2.le (show (0 : ℝ) ≤ 2 * L by positivity)
      have h4 : 2 * L * (((d : ℝ) - i + Real.logb 2 d) / L + 1) =
          2 * ((d : ℝ) - i + Real.logb 2 d) + 2 * L := by field_simp
      linarith
    rw [sum_add_distrib, hgauss, sum_const, card_range, nsmul_eq_mul] at h1
    have h5 : (d + b + 1 : ℝ) ^ 2 ≤ 2 * k * L := by
      rw [← hsq]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h6 := mul_le_mul_of_nonneg_left hlogdk (show (0 : ℝ) ≤ 2 * d by positivity)
    have h7 : 2 * L * ((∑ i ∈ range d, m i : ℕ) : ℝ) ≤ 2 * L * k := by
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast le_of_mul_le_mul_left h7 (by positivity)
  have hq : 2 ^ b * k ≤ n := by
    have hnk : n / k ≠ 0 := (Nat.div_pos hkn hk).ne'
    have := Nat.pow_log_le_self 2 hnk
    rw [← hb] at this
    exact (Nat.mul_le_mul_right k this).trans (Nat.div_mul_le_self n k)
  have hground : (∑ i ∈ range d, m i) * 2 ^ b + (k - ∑ i ∈ range d, m i) ≤ n := by
    refine le_trans ?_ hq
    set K := ∑ i ∈ range d, m i
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have h2 : (k - K) ≤ (k - K) * 2 ^ b := Nat.le_mul_of_pos_right _ h1
    calc K * 2 ^ b + (k - K) ≤ K * 2 ^ b + (k - K) * 2 ^ b := by omega
      _ = 2 ^ b * k := by rw [← add_mul, Nat.add_sub_cancel' hMle, mul_comm]
  have hterm : ∀ i < d, (2 : ℝ) ^ (d - 1 - i) * ((k : ℝ) / 2 ^ b) ^ m i ≤ 1 / (2 * d) := by
    intro i hi
    have e1 : (k : ℝ) / 2 ^ b = (2 : ℝ) ^ (-L) := by
      rw [hL, neg_sub, Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) hk0,
        Real.rpow_natCast]
    have e2 : (1 : ℝ) / (2 * d) = (2 : ℝ) ^ (-(1 + Real.logb 2 d)) := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_add two_pos, Real.rpow_one,
        Real.rpow_logb two_pos (by norm_num) hd0, one_div]
    have e3 : ((d - 1 - i : ℕ) : ℝ) = (d : ℝ) - 1 - i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hd, Nat.cast_one]
    rw [e1, e2, ← Real.rpow_natCast (2 : ℝ) (d - 1 - i), ← Real.rpow_mul_natCast two_pos.le,
      ← Real.rpow_add two_pos, e3]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h1 : ((d : ℝ) - i + Real.logb 2 d) / L ≤ m i := Nat.le_ceil _
    rw [div_le_iff₀ hL0] at h1
    nlinarith
  obtain ⟨T, hT, hc⟩ := exists_tree (n := n) (k := k) (b := b) (m := m) hd hMle hground hterm
  exact hc ▸ card_le_treeMax hT

/-! ### Asymptotics -/

lemma tendsto_logb_nat : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
  (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop

section Asymptotics

variable (k : ℕ → ℕ)
  (hlarge : Tendsto (fun n : ℕ => (k n : ℝ) / Real.logb 2 (n : ℝ)) atTop atTop)
  (hsmall : Tendsto (fun n : ℕ => Real.logb 2 (k n : ℝ) / Real.logb 2 (n : ℝ)) atTop (𝓝 0))
include hlarge hsmall

/-- **The sharp constant for trees.** `log₂ B(n, k n) / √(k n · log₂ n) → √2` when
`k n / log₂ n → ∞` and `log₂ (k n) = o(log₂ n)`. -/
theorem tendsto_logb_treeMax :
    Tendsto (fun n : ℕ => Real.logb 2 (treeMax n (k n)) /
      Real.sqrt (k n * Real.logb 2 n)) atTop (𝓝 (Real.sqrt 2)) := by
  set N : ℕ → ℝ := fun n => Real.logb 2 n with hN
  have hNt : Tendsto N atTop atTop := tendsto_logb_nat
  have hNi : Tendsto (fun n => (N n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hNt
  have hkt : Tendsto (fun n => (k n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hlarge
    filter_upwards [hNt.eventually_ge_atTop 1] with n hn
    exact div_le_self (Nat.cast_nonneg _) hn
  have hNk : Tendsto (fun n => N n / k n) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp hlarge
    refine this.congr fun n => ?_
    simp [hN, inv_div]
  -- the lower comparison function
  set f : ℕ → ℝ := fun n =>
    Real.sqrt (2 * (1 - 2 * (Real.logb 2 (k n) / N n) - (N n)⁻¹)) -
      Real.sqrt (N n / k n) - 2 * (Real.sqrt (k n * N n))⁻¹ with hf
  have hflim : Tendsto f atTop (𝓝 (Real.sqrt 2)) := by
    have h1 : Tendsto (fun n => 2 * (1 - 2 * (Real.logb 2 (k n) / N n) - (N n)⁻¹)) atTop
        (𝓝 (2 * (1 - 2 * 0 - 0))) :=
      ((tendsto_const_nhds.sub (hsmall.const_mul 2)).sub hNi).const_mul 2
    have h2 : Tendsto (fun n => (Real.sqrt (k n * N n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (hkt.atTop_mul_atTop₀ hNt))
    have := (h1.sqrt.sub hNk.sqrt).sub (h2.const_mul 2)
    simpa [hf] using this
  have e1 : ∀ᶠ n in atTop, 1 ≤ N n := hNt.eventually_ge_atTop 1
  have e2 : ∀ᶠ n in atTop, 1 ≤ (k n : ℝ) := hkt.eventually_ge_atTop 1
  have e3 : ∀ᶠ n in atTop, Real.logb 2 (k n) / N n < 1 / 8 :=
    hsmall.eventually_lt_const (by norm_num)
  have e4 : ∀ᶠ n in atTop, N n / k n < 1 / 8 := hNk.eventually_lt_const (by norm_num)
  have e5 : ∀ᶠ n in atTop, 8 ≤ N n := hNt.eventually_ge_atTop 8
  have e6 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  have e7 : ∀ᶠ n in atTop, 1 / 2 < f n := by
    refine hflim.eventually_const_lt ?_
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) / 2 < 1) (Real.one_le_sqrt.2 one_le_two)
  have main : ∀ᶠ n in atTop, f n ≤ Real.logb 2 (treeMax n (k n)) /
        Real.sqrt (k n * N n) ∧
      Real.logb 2 (treeMax n (k n)) / Real.sqrt (k n * N n) ≤ Real.sqrt 2 := by
    filter_upwards [e1, e2, e3, e4, e5, e6, e7] with n h1 h2 h3 h4 h5 h6 h7
    have hk1 : 1 ≤ k n := by exact_mod_cast h2
    have hk0 : (0 : ℝ) < k n := by linarith
    have hN0 : 0 < N n := by linarith
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hS : 0 < Real.sqrt (k n * N n) := Real.sqrt_pos.2 (mul_pos hk0 hN0)
    set lk := Real.logb 2 (k n) with hlk
    have hlk0 : 0 ≤ lk := Real.logb_nonneg one_lt_two h2
    have hlk8 : lk < N n / 8 := by
      rw [div_lt_iff₀ hN0] at h3; linarith
    have hkn : k n ≤ n := by
      have : lk ≤ Real.logb 2 n := by
        show lk ≤ N n
        linarith
      rw [hlk, Real.logb_le_logb one_lt_two hk0 hn0] at this
      exact_mod_cast this
    set b := Nat.log 2 (n / k n) with hb
    have hnk : n / k n ≠ 0 := (Nat.div_pos hkn hk1).ne'
    have hbl : N n - lk - 1 ≤ b := by
      have h8 : n / k n < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self one_lt_two _
      have h9 : n < 2 ^ (b + 1) * k n := (Nat.div_lt_iff_lt_mul hk1).1 h8
      have h10 : (n : ℝ) ≤ 2 ^ (b + 1) * k n := by exact_mod_cast h9.le
      have h11 := Real.logb_le_logb_of_le one_lt_two hn0 h10
      rw [Real.logb_mul (by positivity) hk0.ne', Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, ← hlk, mul_one] at h11
      push_cast at h11
      show Real.logb 2 n - lk - 1 ≤ b
      linarith
    have hbu : (b : ℝ) ≤ N n := by
      have h8 : 2 ^ b ≤ n := (Nat.pow_log_le_self 2 hnk).trans (Nat.div_le_self _ _)
      have h9 : (2 : ℝ) ^ b ≤ n := by exact_mod_cast h8
      have h10 := Real.logb_le_logb_of_le one_lt_two (by positivity) h9
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h10
    set L : ℝ := b - lk with hL
    have hLl : N n * (1 - 2 * (lk / N n) - (N n)⁻¹) ≤ L := by
      have : N n * (1 - 2 * (lk / N n) - (N n)⁻¹) = N n - 2 * lk - 1 := by field_simp
      rw [this, hL]; linarith
    have hL0 : 0 < L := by rw [hL]; linarith
    set d := ⌊Real.sqrt (2 * k n * L) - b - 1⌋₊ with hd
    -- `f n` is below the normalized value of `√(2kL) - b - 2`
    have hfle : f n * Real.sqrt (k n * N n) ≤ Real.sqrt (2 * k n * L) - b - 2 := by
      have s1 : Real.sqrt (2 * (1 - 2 * (lk / N n) - (N n)⁻¹)) * Real.sqrt (k n * N n) ≤
          Real.sqrt (2 * k n * L) := by
        rw [← Real.sqrt_mul' _ (mul_nonneg hk0.le hN0.le)]
        refine Real.sqrt_le_sqrt ?_
        have := mul_le_mul_of_nonneg_left hLl (show (0 : ℝ) ≤ 2 * k n by positivity)
        linarith
      have s2 : Real.sqrt (N n / k n) * Real.sqrt (k n * N n) = N n := by
        rw [← Real.sqrt_mul' _ (mul_nonneg hk0.le hN0.le)]
        have : N n / k n * (k n * N n) = N n ^ 2 := by field_simp
        rw [this, Real.sqrt_sq hN0.le]
      have s3 : 2 * (Real.sqrt (k n * N n))⁻¹ * Real.sqrt (k n * N n) = 2 := by
        rw [mul_assoc, inv_mul_cancel₀ hS.ne', mul_one]
      have : f n * Real.sqrt (k n * N n) =
          Real.sqrt (2 * (1 - 2 * (lk / N n) - (N n)⁻¹)) * Real.sqrt (k n * N n) - N n - 2 := by
        rw [hf]
        simp only [← hlk]
        rw [sub_mul, sub_mul, s2, s3]
      rw [this]
      linarith
    have hsqrtge : 2 * N n ≤ Real.sqrt (k n * N n) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_lt_iff₀ hk0] at h4
      nlinarith
    have hpos : 0 ≤ Real.sqrt (2 * k n * L) - b - 2 := by
      have := mul_le_mul h7.le hsqrtge (by positivity) (le_of_lt (lt_trans (by norm_num) h7))
      linarith
    have hd1 : 1 ≤ d := Nat.le_floor (by push_cast; linarith)
    have hB : 2 ^ d ≤ treeMax n (k n) :=
      two_pow_le_treeMax hk1 hkn hb hL hd hL0 hd1
    have hdB : (d : ℝ) ≤ Real.logb 2 (treeMax n (k n)) := by
      have h8 : (2 : ℝ) ^ d ≤ (treeMax n (k n) : ℝ) := by exact_mod_cast hB
      have h9 := Real.logb_le_logb_of_le one_lt_two (by positivity) h8
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h9
    have hdl : Real.sqrt (2 * k n * L) - b - 2 ≤ d := by
      have := Nat.lt_floor_add_one (Real.sqrt (2 * k n * L) - b - 1)
      rw [← hd] at this
      linarith
    constructor
    · rw [le_div_iff₀ hS]; linarith
    · rw [div_le_iff₀ hS, ← Real.sqrt_mul zero_le_two, ← mul_assoc]
      exact logb_treeMax_le h6 (k n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hflim tendsto_const_nhds
    (main.mono fun _ h => h.1) (main.mono fun _ h => h.2)

/-- `log₂ B(n, k n) ≥ (√2 - ε) √(k n · log₂ n)` for all large `n`, and `B` is positive. -/
theorem eventually_lower_treeMax (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < treeMax n (k n) ∧
      (Real.sqrt 2 - ε) * Real.sqrt (k n * Real.logb 2 n) ≤ Real.logb 2 (treeMax n (k n)) := by
  have h := tendsto_logb_treeMax k hlarge hsmall
  have h1 : (0 : ℝ) < Real.sqrt 2 := by positivity
  filter_upwards [h.eventually_const_lt (show Real.sqrt 2 - ε < Real.sqrt 2 by linarith),
    h.eventually_const_lt h1] with n a c
  have hS : 0 < Real.sqrt (k n * Real.logb 2 n) := by
    refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun e => ?_
    rw [← e, div_zero] at c
    exact lt_irrefl _ c
  refine ⟨?_, ((lt_div_iff₀ hS).1 a).le⟩
  by_contra h0
  rw [Nat.le_zero.1 (not_lt.1 h0), Nat.cast_zero, Real.logb_zero, zero_div] at c
  exact lt_irrefl _ c

/-- The same lower bound for `G(n, k n, 3)`. -/
theorem eventually_lower_weakMax (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (Real.sqrt 2 - ε) * Real.sqrt (k n * Real.logb 2 n) ≤ Real.logb 2 (weakMax n (k n)) := by
  filter_upwards [eventually_lower_treeMax k hlarge hsmall ε hε] with n h
  refine h.2.trans (Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast h.1) ?_)
  exact_mod_cast treeMax_le_weakMax n (k n)

/-- `log₂ G(n, k n, 3) / log₂ n → ∞`. -/
theorem tendsto_logb_weakMax_div :
    Tendsto (fun n : ℕ => Real.logb 2 (weakMax n (k n)) / Real.logb 2 n) atTop atTop := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 one_le_two
  have hs : Tendsto (fun n : ℕ => (1 / 2) * Real.sqrt ((k n : ℝ) / Real.logb 2 n)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hlarge).const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hs
  filter_upwards [eventually_lower_weakMax k hlarge hsmall (1 / 2) (by norm_num),
    tendsto_logb_nat.eventually_gt_atTop 0] with n h hN
  rw [le_div_iff₀ hN]
  refine le_trans ?_ h
  have e : Real.sqrt ((k n : ℝ) / Real.logb 2 n) * Real.logb 2 n =
      Real.sqrt (k n * Real.logb 2 n) := by
    have : (k n : ℝ) * Real.logb 2 n = (k n : ℝ) / Real.logb 2 n * Real.logb 2 n ^ 2 := by
      field_simp
    rw [this, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hN.le]
  rw [mul_assoc, e]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end Asymptotics

/-! ### Powers of the logarithm -/

/-- A function within one of `(log_β n)^r`, with `r > 1`, satisfies both growth hypotheses. -/
lemma growth_of_near_pow {β r : ℝ} (hβ : 1 < β) (hr : 1 < r) (k : ℕ → ℕ)
    (hk : ∀ᶠ n : ℕ in atTop,
      (Real.logb β n) ^ r - 1 ≤ k n ∧ (k n : ℝ) ≤ (Real.logb β n) ^ r + 1) :
    Tendsto (fun n : ℕ => (k n : ℝ) / Real.logb 2 (n : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ => Real.logb 2 (k n : ℝ) / Real.logb 2 (n : ℝ)) atTop (𝓝 0) := by
  set N : ℕ → ℝ := fun n => Real.logb 2 n with hN
  have hNt : Tendsto N atTop atTop := tendsto_logb_nat
  set c : ℝ := Real.logb β 2 with hc
  have hc0 : 0 < c := Real.logb_pos hβ one_lt_two
  have hconv : ∀ n : ℕ, Real.logb β n = c * N n := by
    intro n
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have h3 : Real.log β ≠ 0 := (Real.log_pos hβ).ne'
    simp only [hc, hN, Real.logb]
    field_simp
  have hcr : 0 < c ^ r := Real.rpow_pos_of_pos hc0 r
  have hlow : Tendsto (fun n => c ^ r * N n ^ (r - 1) - (N n)⁻¹) atTop atTop := by
    have h1 : Tendsto (fun n => c ^ r * N n ^ (r - 1)) atTop atTop :=
      ((tendsto_rpow_atTop (by linarith)).comp hNt).const_mul_atTop hcr
    have h2 : Tendsto (fun n => -(N n)⁻¹) atTop (𝓝 (-0)) :=
      (tendsto_inv_atTop_zero.comp hNt).neg
    exact h1.atTop_add h2
  have h1 : Tendsto (fun n : ℕ => (k n : ℝ) / N n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hlow
    filter_upwards [hk, hNt.eventually_gt_atTop 0] with n h hn
    rw [le_div_iff₀ hn]
    have e : (c ^ r * N n ^ (r - 1) - (N n)⁻¹) * N n = (c * N n) ^ r - 1 := by
      rw [sub_mul, inv_mul_cancel₀ hn.ne', Real.mul_rpow hc0.le hn.le, mul_assoc,
        ← Real.rpow_add_one hn.ne', sub_add_cancel]
    rw [e, ← hconv]
    exact h.1
  refine ⟨h1, ?_⟩
  -- `log k ≤ r log N + O(1)`
  have hlogN : Tendsto (fun n => Real.logb 2 (N n) / N n) atTop (𝓝 0) := by
    have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h' := (h.comp hNt).div_const (Real.log 2)
    rw [zero_div] at h'
    refine h'.congr fun n => ?_
    simp only [Function.comp, id, Real.logb]
    ring
  set C : ℝ := Real.logb 2 (c ^ r + 1) with hC
  have hup : Tendsto (fun n => C * (N n)⁻¹ + r * (Real.logb 2 (N n) / N n)) atTop (𝓝 0) := by
    have := ((tendsto_inv_atTop_zero.comp hNt).const_mul C).add (hlogN.const_mul r)
    simpa using this
  have hk1 : ∀ᶠ n in atTop, 1 ≤ (k n : ℝ) := by
    filter_upwards [h1.eventually_ge_atTop 1, hNt.eventually_ge_atTop 1] with n a b
    rw [le_div_iff₀ (by linarith)] at a
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hk1, hNt.eventually_gt_atTop 0] with n a b
    exact div_nonneg (Real.logb_nonneg one_lt_two a) b.le
  · filter_upwards [hk, hk1, hNt.eventually_ge_atTop 1] with n h a b
    have hn0 : 0 < N n := by linarith
    have hpow : 1 ≤ N n ^ r := Real.one_le_rpow b (by linarith)
    have hle : (k n : ℝ) ≤ (c ^ r + 1) * N n ^ r := by
      refine h.2.trans ?_
      rw [hconv, Real.mul_rpow hc0.le hn0.le]
      linarith
    have h2 := Real.logb_le_logb_of_le one_lt_two (by linarith) hle
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos hn0, ← hC] at h2
    have e : C * (N n)⁻¹ + r * (Real.logb 2 (N n) / N n) =
        (C + r * Real.logb 2 (N n)) / N n := by ring
    rw [e]
    exact div_le_div_of_nonneg_right h2 hn0.le

lemma near_floor_pow {β r : ℝ} (hβ : 1 < β) :
    ∀ᶠ n : ℕ in atTop,
      (Real.logb β n) ^ r - 1 ≤ (⌊(Real.logb β n) ^ r⌋₊ : ℝ) ∧
        (⌊(Real.logb β n) ^ r⌋₊ : ℝ) ≤ (Real.logb β n) ^ r + 1 := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0 : 0 ≤ (Real.logb β n) ^ r :=
    Real.rpow_nonneg (Real.logb_nonneg hβ (by exact_mod_cast hn)) r
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one ((Real.logb β n) ^ r)
  constructor <;> linarith

lemma near_ceil_pow {β r : ℝ} (hβ : 1 < β) :
    ∀ᶠ n : ℕ in atTop,
      (Real.logb β n) ^ r - 1 ≤ (⌈(Real.logb β n) ^ r⌉₊ : ℝ) ∧
        (⌈(Real.logb β n) ^ r⌉₊ : ℝ) ≤ (Real.logb β n) ^ r + 1 := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0 : 0 ≤ (Real.logb β n) ^ r :=
    Real.rpow_nonneg (Real.logb_nonneg hβ (by exact_mod_cast hn)) r
  have h1 := Nat.le_ceil ((Real.logb β n) ^ r)
  have h2 := Nat.ceil_lt_add_one h0
  constructor <;> linarith

/-- Under the two growth hypotheses, `G(n, k n, 3)` beats every fixed power of `n`. -/
theorem eventually_pow_lt_weakMax (k : ℕ → ℕ)
    (hlarge : Tendsto (fun n : ℕ => (k n : ℝ) / Real.logb 2 (n : ℝ)) atTop atTop)
    (hsmall : Tendsto (fun n : ℕ => Real.logb 2 (k n : ℝ) / Real.logb 2 (n : ℝ)) atTop (𝓝 0))
    (C : ℝ) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ C < weakMax n (k n) := by
  filter_upwards [(tendsto_logb_weakMax_div k hlarge hsmall).eventually_gt_atTop (max C 0),
    tendsto_logb_nat.eventually_gt_atTop 0, eventually_ge_atTop 1] with n h hN hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hN] at h
  have hC : C * Real.logb 2 n < Real.logb 2 (weakMax n (k n)) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hN.le) h
  have hW : (0 : ℝ) < weakMax n (k n) := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun e => ?_
    rw [← e, Real.logb_zero] at h
    exact absurd h (not_lt.2 (mul_nonneg (le_max_right _ _) hN.le))
  rw [← Real.logb_rpow_eq_mul_logb_of_pos hn0] at hC
  exact (Real.logb_lt_logb_iff one_lt_two (Real.rpow_pos_of_pos hn0 _) hW).1 hC

/-- **The question of Erdős and Szemerédi.** For `β > 1`, `r > 1` and every `C`,
`G(n, ⌊(log_β n)^r⌋, 3) > n^C` for all large `n`. -/
theorem pow_lt_weakMax_floor {β r : ℝ} (hβ : 1 < β) (hr : 1 < r) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ C < weakMax n ⌊(Real.logb β n) ^ r⌋₊ := by
  have h := growth_of_near_pow hβ hr _ (near_floor_pow (r := r) hβ)
  exact eventually_pow_lt_weakMax _ h.1 h.2 C

/-- The same with the ceiling. -/
theorem pow_lt_weakMax_ceil {β r : ℝ} (hβ : 1 < β) (hr : 1 < r) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ C < weakMax n ⌈(Real.logb β n) ^ r⌉₊ := by
  have h := growth_of_near_pow hβ hr _ (near_ceil_pow (r := r) hβ)
  exact eventually_pow_lt_weakMax _ h.1 h.2 C

/-- The comparison with `c n^r`: for every constant `c`, eventually `G > c n^r`. -/
theorem const_mul_pow_lt_weakMax_floor {β r : ℝ} (hβ : 1 < β) (hr : 1 < r) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ r < weakMax n ⌊(Real.logb β n) ^ r⌋₊ := by
  filter_upwards [pow_lt_weakMax_floor hβ hr (r + 1),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop c, eventually_ge_atTop 1] with n h hc hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine lt_of_le_of_lt ?_ h
  rw [Real.rpow_add_one hn0.ne', mul_comm ((n : ℝ) ^ r)]
  exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hn0.le _)

/-- `B(n, ⌊(log₂ n)²⌋) ≥ 2^((√2 - o(1)) (log₂ n)^(3/2))`. -/
theorem eventually_lower_treeMax_sq (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (Real.sqrt 2 - ε) * (Real.logb 2 n * Real.sqrt (Real.logb 2 n)) ≤
      Real.logb 2 (treeMax n ⌊(Real.logb 2 n) ^ (2 : ℝ)⌋₊) := by
  set k : ℕ → ℕ := fun n => ⌊(Real.logb 2 n) ^ (2 : ℝ)⌋₊ with hk
  have h := growth_of_near_pow one_lt_two one_lt_two k (near_floor_pow (r := 2) one_lt_two)
  have h1 := tendsto_logb_treeMax k h.1 h.2
  have h2 : Tendsto (fun n : ℕ => Real.sqrt ((k n : ℝ) / Real.logb 2 n ^ 2)) atTop
      (𝓝 (Real.sqrt 1)) := by
    have := (tendsto_nat_floor_div_atTop (R := ℝ)).comp
      ((tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_logb_nat)
    refine (this.congr fun n => ?_).sqrt
    simp only [Function.comp, hk, Real.rpow_two]
  have h3 := h1.mul h2
  rw [Real.sqrt_one, mul_one] at h3
  filter_upwards [h3.eventually_const_lt (show Real.sqrt 2 - ε < Real.sqrt 2 by linarith),
    tendsto_logb_nat.eventually_ge_atTop 2] with n a hN
  set N := Real.logb 2 n with hNdef
  have hN0 : 0 < N := by linarith
  have hk0 : (0 : ℝ) < k n := by
    have : 1 ≤ k n := by
      refine Nat.le_floor ?_
      rw [Real.rpow_two, ← hNdef, Nat.cast_one]
      nlinarith
    exact_mod_cast this
  have e : Real.sqrt ((k n : ℝ) / N ^ 2) * (N * Real.sqrt N) = Real.sqrt (k n * N) := by
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hN0.le, Real.sqrt_mul hk0.le]
    field_simp
  have hS : 0 < Real.sqrt (k n * N) := Real.sqrt_pos.2 (mul_pos hk0 hN0)
  have hP : 0 < N * Real.sqrt N := mul_pos hN0 (Real.sqrt_pos.2 hN0)
  have h4 := mul_le_mul_of_nonneg_right a.le hP.le
  rw [mul_assoc, e, div_mul_cancel₀ _ hS.ne'] at h4
  exact h4

/-! ### The restriction matters: the four-cycle -/

/-- The four edges of a four-cycle. -/
def fourCycle : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {2, 3}, {3, 0}}

instance {n : ℕ} (A B C : Finset (Fin n)) : Decidable (IsWeakDeltaTriple A B C) := by
  unfold IsWeakDeltaTriple; infer_instance

/-- The four-cycle has no weak Δ-triple. -/
theorem fourCycle_admissible : IsAdmissible 2 fourCycle := by
  unfold IsAdmissible fourCycle
  decide +kernel

lemma fourCycle_split : ∀ S ∈ fourCycle.powerset, ∀ P Q : Finset (Fin 4),
    S.Nonempty → (fourCycle \ S).Nonempty → (∀ x ∈ S, P ⊆ x) → (∀ y ∈ fourCycle \ S, Q ⊆ y) →
      ¬ ∀ x ∈ S, ∀ y ∈ fourCycle \ S, (x ∩ y).card < min P.card Q.card := by
  unfold fourCycle
  decide +kernel

/-- No tree with nested cores has the four-cycle as its leaf family. -/
theorem fourCycle_no_tree (T : CoreTree 4) (hT : T.Valid 2) : T.leaves ≠ fourCycle := by
  intro h
  cases T with
  | leaf A =>
    have : fourCycle.card = 4 := by decide
    rw [← h, leaves, card_singleton] at this
    omega
  | node C l r =>
    have hd := disjoint_leaves hT
    obtain ⟨_, _, hx, hl, hr⟩ := hT
    rw [leaves] at h
    have hr' : fourCycle \ l.leaves = r.leaves := by
      rw [← h, union_sdiff_cancel_left hd]
    refine fourCycle_split l.leaves (mem_powerset.2 (h ▸ subset_union_left)) l.core r.core
      (leaves_nonempty l) (hr' ▸ leaves_nonempty r) (core_subset hl) (hr' ▸ core_subset hr) ?_
    rw [hr']
    exact hx

/-- A triangle is a weak `Δ`-triple but not a sunflower. -/
theorem triangle_weak_not_sunflower :
    IsWeakDeltaTriple ({0,1} : Finset (Fin 3)) {1,2} {2,0} ∧
      ¬ (({0,1} : Finset (Fin 3)) ∩ {1,2} = {0,1} ∩ {2,0}) := by
  decide +kernel

/-- An admissible family contains no three-member sunflower. -/
theorem IsAdmissible.no_sunflower {n k : ℕ} {F : Finset (Finset (Fin n))} (h : IsAdmissible k F)
    {A B C : Finset (Fin n)} (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) : ¬ (A ∩ B = A ∩ C ∧ A ∩ C = B ∩ C) :=
  fun e => h.2 A hA B hB C hC ⟨hab, hac, hbc, congrArg _ e.1, congrArg _ e.2⟩

/-- The squared-logarithm bound with its explicit constant, for all weak `Δ`-free families. -/
theorem eventually_lower_weakMax_sq (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (Real.sqrt 2 - ε) * (Real.logb 2 n * Real.sqrt (Real.logb 2 n)) ≤
      Real.logb 2 (weakMax n ⌊(Real.logb 2 n) ^ (2 : ℝ)⌋₊) := by
  have h := growth_of_near_pow one_lt_two one_lt_two _ (near_floor_pow (r := 2) one_lt_two)
  filter_upwards [eventually_lower_treeMax_sq ε hε,
    eventually_lower_treeMax _ h.1 h.2 1 one_pos] with n a c
  refine a.trans (Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast c.1) ?_)
  exact_mod_cast treeMax_le_weakMax _ _

end ErdosWeakDeltaSystems
