import Conjectures.BlowupThresholdAccumulationPoints.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Step 2 of the upper bound: many disjoint objects have a common part

The written proof chooses one random vertex in each part. Here the average is taken in each part
separately, which gives the same count without a product of probability spaces.
-/

namespace BlowupThresholdAccumulationPoints

open SimpleGraph Finset

/-- If a set-valued function on `X` has average size at most `a`, then some value of size at most
`a + δ` is taken on a positive proportion of `X`. -/
lemma popular {V : Type*} {K : ℕ} (X : Finset V) (g : V → Finset (Fin K))
    {a δ c : ℝ} (hX : 0 < #X) (ha : a ≤ K) (hδ : δ ≤ 1) (hc : 0 ≤ c)
    (hcδ : 2 ^ K * c * (K + 1) < δ) (hsum : ∑ x ∈ X, (#(g x) : ℝ) ≤ a * #X) :
    ∃ τ : Finset (Fin K), (#τ : ℝ) ≤ a + δ ∧ c * #X ≤ #{x ∈ X | g x = τ} := by
  classical
  by_contra hcon
  push Not at hcon
  have hX' : (0 : ℝ) < #X := by exact_mod_cast hX
  have hδ0 : 0 < δ := lt_of_le_of_lt (by positivity) hcδ
  have ha0 : 0 ≤ a := by
    have : (0 : ℝ) ≤ a * #X := le_trans (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hsum
    exact nonneg_of_mul_nonneg_left this hX'
  let A : Finset V := {x ∈ X | (#(g x) : ℝ) ≤ a + δ}
  have hA : (#A : ℝ) ≤ 2 ^ K * (c * #X) := by
    have h1 : #A = ∑ τ : Finset (Fin K), #{x ∈ A | g x = τ} :=
      Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    have h2 : ∀ τ : Finset (Fin K), (#{x ∈ A | g x = τ} : ℝ) ≤ c * #X := by
      intro τ
      by_cases hτ : (#τ : ℝ) ≤ a + δ
      · refine le_trans ?_ (hcon τ hτ).le
        exact_mod_cast Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      · have : ({x ∈ A | g x = τ} : Finset V) = ∅ := by
          refine Finset.filter_eq_empty_iff.2 fun x hx h => hτ ?_
          rw [← h]; exact (Finset.mem_filter.1 hx).2
        rw [this]; simp; positivity
    rw [h1]
    push_cast
    refine (Finset.sum_le_sum fun τ _ => h2 τ).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hlow : ((#X : ℝ) - #A) * (a + δ) ≤ ∑ x ∈ X, (#(g x) : ℝ) := by
    have h1 : ∑ x ∈ X \ A, (#(g x) : ℝ) ≤ ∑ x ∈ X, (#(g x) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => Nat.cast_nonneg _
    have h2 : (#(X \ A) : ℝ) * (a + δ) ≤ ∑ x ∈ X \ A, (#(g x) : ℝ) := by
      rw [← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun x hx => ?_
      have := (Finset.mem_sdiff.1 hx)
      by_contra h
      exact this.2 (Finset.mem_filter.2 ⟨this.1, (not_le.1 h).le⟩)
    have h3 : (#(X \ A) : ℝ) = #X - #A := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
        Nat.cast_sub (Finset.card_le_card (Finset.filter_subset _ _))]
    rw [h3] at h2
    linarith
  have h1 : (#A : ℝ) * (a + δ) ≤ 2 ^ K * (c * #X) * (K + 1) :=
    mul_le_mul hA (by linarith) (by linarith) (by positivity)
  have h2 : 2 ^ K * (c * #X) * (K + 1) < δ * #X := by
    have := mul_lt_mul_of_pos_right hcδ hX'
    linarith
  nlinarith

/-- The count in Step 2: if `m` sets of indices have total size at most the number
`K = mκ+1` of all indices, then for some `r` at least `κ+1` indices lie in none of the sets
except possibly the `r`-th. -/
lemma exists_common_part {m κ K : ℕ} (hm : 2 ≤ m) (hK : K = m * κ + 1)
    (τ : Fin m → Finset (Fin K)) (hτ : ∑ j, #(τ j) ≤ K) :
    ∃ r, κ + 1 ≤ #{i : Fin K | ∀ j, j ≠ r → i ∉ τ j} := by
  classical
  by_contra hcon
  push Not at hcon
  let D : Fin K → Finset (Fin m) := fun i => {j | i ∈ τ j}
  have h1 : ∑ i, #(D i) = ∑ j, #(τ j) := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (univ : Finset (Fin K))) (t := (univ : Finset (Fin m))) (fun i j => i ∈ τ j)
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, D] using this
  have h2 : ∑ i : Fin K, #{r : Fin m | ∀ j, j ≠ r → i ∉ τ j} ≤ m * κ := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (univ : Finset (Fin K))) (t := (univ : Finset (Fin m)))
      (fun i r => ∀ j, j ≠ r → i ∉ τ j)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
    rw [this]
    refine (Finset.sum_le_card_nsmul _ _ κ fun r _ => Nat.le_of_lt_succ (hcon r)).trans ?_
    simp
  have h3 : ∀ i : Fin K, 2 ≤ #{r : Fin m | ∀ j, j ≠ r → i ∉ τ j} + #(D i) := by
    intro i
    rcases Nat.lt_or_ge 1 #(D i) with h | h
    · omega
    · rcases Nat.eq_zero_or_pos #(D i) with h0 | h0
      · have hD : ∀ j, i ∉ τ j := fun j hj => by
          have : j ∈ D i := by simp [D, hj]
          rw [Finset.card_eq_zero.1 h0] at this
          simp at this
        have : ({r : Fin m | ∀ j, j ≠ r → i ∉ τ j} : Finset (Fin m)) = univ := by
          simp [hD]
        rw [this]; simp; omega
      · obtain ⟨r, hr⟩ := Finset.card_eq_one.1 (le_antisymm h h0)
        have : r ∈ ({r : Fin m | ∀ j, j ≠ r → i ∉ τ j} : Finset (Fin m)) := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj hi => hj ?_⟩
          have : j ∈ D i := by simp [D, hi]
          rw [hr] at this
          simpa using this
        have := Finset.card_pos.2 ⟨r, this⟩
        omega
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin K))) => h3 i
  rw [Finset.sum_add_distrib, h1] at h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h4
  omega

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}

/-- The neighbours of `v` in part `j`. -/
def nb (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin m) (j : Fin m) (v : V) : Finset V :=
  {x | c x = j ∧ G.Adj v x}

/-- The vertices in other parts that are not adjacent to `v`. -/
def miss (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin m) (v : V) : Finset V :=
  {x | c x ≠ c v ∧ ¬ G.Adj v x}

/-- An object: a vertex of `T` (written as a constant pair) or an edge inside a part between two
vertices outside `T`. -/
def IsObj (G : SimpleGraph V) (c : V → Fin m) (T : Finset V) (o : Bool → V) : Prop :=
  (o false = o true ∧ o true ∈ T) ∨
    (G.Adj (o false) (o true) ∧ c (o false) = c (o true) ∧ o false ∉ T ∧ o true ∉ T)

/-- The properties of the partition from Step 1 that are used in Step 2. The partition is given by
the map `c` to its `m` parts, `T` is the set of vertices with many neighbours in their own part,
and `n` is the number of vertices. -/
structure Setup (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin m) (T : Finset V)
    (β ξ n : ℝ) : Prop where
  pos : 0 < n
  β_pos : 0 < β
  ξ_pos : 0 < ξ
  deg : ∀ v, ((m - 1 : ℝ) / m - β) * n ≤ G.degree v
  size_lo : ∀ j, (1 / m - β) * n ≤ #{x | c x = j}
  size_hi : ∀ j, (#{x | c x = j} : ℝ) ≤ (1 / m + β) * n
  mem_T : ∀ v ∈ T, ∀ j, β * n ≤ #(nb G c j v)
  not_mem_T : ∀ v, v ∉ T → (#(miss G c v) : ℝ) ≤ 3 * β * n
  good : (#{v | v ∈ T ∨ ξ * n < #(miss G c v)} : ℝ) ≤ ξ * n

variable {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Fin m} {T : Finset V} {β ξ n : ℝ}

/-- The vertices of part `j` that do not extend the object `o`: all of them if `o` is an edge
inside part `j`, and otherwise the vertices that are not adjacent to both ends. -/
def bad (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin m) (T : Finset V) (o : Bool → V)
    (j : Fin m) : Finset V :=
  {x | c x = j ∧ ((o false ∉ T ∧ c (o false) = j) ∨ ¬ G.Adj (o false) x ∨ ¬ G.Adj (o true) x)}

omit [DecidableEq V] in
lemma sum_nb (v : V) : ∑ j, #(nb G c j v) = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    Finset.card_eq_sum_card_fiberwise (f := c) (t := univ)
      fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  ext x
  simp [nb, and_comm]

/-- The proportions of the parts that do not extend an object add up to little more than `1`. -/
lemma Setup.sum_bad (h : Setup G c T β ξ n) (hm : 2 ≤ m) (hβ : 2 * m * β ≤ 1) {o : Bool → V}
    (ho : IsObj G c T o) :
    ∑ j, (#(bad G c T o j) : ℝ) / #{x | c x = j} ≤ 1 + 12 * m ^ 2 * β := by
  have hn := h.pos
  have hβ0 := h.β_pos
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlo : ∀ j, n / (2 * m) ≤ #{x | c x = j} := by
    intro j
    refine le_trans ?_ (h.size_lo j)
    have : β ≤ 1 / (2 * m) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : (1 : ℝ) / m = 1 / (2 * m) + 1 / (2 * m) := by field_simp; norm_num
    calc n / (2 * m) = 1 / (2 * m) * n := by ring
      _ ≤ (1 / m - β) * n := mul_le_mul_of_nonneg_right (by linarith) hn.le
  have hpos : ∀ j, (0 : ℝ) < #{x | c x = j} := fun j => lt_of_lt_of_le (by positivity) (hlo j)
  rcases ho with ⟨he, hT⟩ | ⟨-, hc, h0, h1⟩
  · -- a vertex of `T`
    set s : ℝ := (1 / m + β) * n with hs
    have hs0 : 0 < s := by positivity
    have h1 : ∀ j, (#(bad G c T o j) : ℝ) / #{x | c x = j} ≤ 1 - #(nb G c j (o true)) / s := by
      intro j
      have h2 : #(bad G c T o j) + #(nb G c j (o true)) = #{x | c x = j} := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext x
          simp only [bad, nb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, he,
            hT, not_true, false_and, false_or, or_self]
          tauto
        · rw [Finset.disjoint_left]
          intro x hx hx'
          simp only [bad, nb, Finset.mem_filter, Finset.mem_univ, true_and, he,
            hT, not_true, false_and, false_or, or_self] at hx hx'
          exact hx.2 hx'.2
      have h3 : (#(bad G c T o j) : ℝ) = #{x | c x = j} - #(nb G c j (o true)) := by
        rw [← h2]; push_cast; ring
      rw [h3, sub_div, div_self (hpos j).ne']
      have := div_le_div_of_nonneg_left (Nat.cast_nonneg #(nb G c j (o true)) : (0 : ℝ) ≤ _)
        (hpos j) (h.size_hi j)
      linarith
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Nat.cast_sum, sum_nb]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h4 : (m - 1 - m ^ 2 * β : ℝ) ≤ G.degree (o true) / s := by
      rw [le_div_iff₀ hs0]
      refine le_trans ?_ (h.deg _)
      rw [hs, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hn.le
      have e : (m - 1 : ℝ) / m - β - (m - 1 - m ^ 2 * β) * (1 / m + β) = m ^ 2 * β * β := by
        field_simp; ring
      have : 0 ≤ (m : ℝ) ^ 2 * β * β := by positivity
      linarith
    have : 0 ≤ (m : ℝ) ^ 2 * β := by positivity
    linarith
  · -- an edge
    have h2 : ∀ j, (#(bad G c T o j) : ℝ) / #{x | c x = j} ≤
        (if j = c (o false) then 1 else 0) + 12 * m * β := by
      intro j
      split_ifs with hj
      · have : (#(bad G c T o j) : ℝ) / #{x | c x = j} ≤ 1 := by
          rw [div_le_one (hpos j)]
          exact_mod_cast Finset.card_le_card fun x hx => by
            simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx.1
        have h3 : 0 ≤ 12 * m * β := by positivity
        linarith
      · rw [zero_add, div_le_iff₀ (hpos j)]
        have h3 : bad G c T o j ⊆ miss G c (o false) ∪ miss G c (o true) := by
          intro x hx
          simp only [bad, miss, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and] at hx ⊢
          obtain ⟨rfl, ⟨-, h4⟩ | h4 | h4⟩ := hx
          · exact (hj h4.symm).elim
          · exact Or.inl ⟨hj, h4⟩
          · exact Or.inr ⟨hc ▸ hj, h4⟩
        have h4 : (#(bad G c T o j) : ℝ) ≤ #(miss G c (o false)) + #(miss G c (o true)) := by
          exact_mod_cast (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
        have h5 := h.not_mem_T _ h0
        have h6 := h.not_mem_T _ h1
        have h7 : 6 * β * n = 12 * m * β * (n / (2 * m)) := by field_simp; norm_num
        have h8 : 12 * m * β * (n / (2 * m)) ≤ 12 * m * β * #{x | c x = j} :=
          mul_le_mul_of_nonneg_left (hlo j) (by positivity)
        linarith
    refine (Finset.sum_le_sum fun j _ => h2 j).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring

/-- The constant `c` of the written proof (up to a factor). -/
noncomputable def c0 (m K : ℕ) : ℝ := 1 / (8 * m * (K + 1) * 2 ^ K)

lemma c0_pos {K : ℕ} (hm : 2 ≤ m) : 0 < c0 m K := by
  have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  unfold c0; positivity

/-- For `K = mκ+1` objects there are a part `r` and a set `S` of `κ+1` of the objects such that
every part `j` contains a set `W j` of linear size, and for `j ≠ r` every vertex of `W j` extends
all objects of `S`. The sets `W j` are not empty, so the edges in `S` lie inside part `r`. -/
theorem Setup.common_sets (h : Setup G c T β ξ n) (hm : 2 ≤ m) {κ K : ℕ} (hK : K = m * κ + 1)
    (hβ : 48 * m ^ 2 * K * β ≤ 1) (o : Fin K → Bool → V) (ho : ∀ i, IsObj G c T (o i)) :
    ∃ (r : Fin m) (S : Finset (Fin K)) (W : Fin m → Finset V), #S = κ + 1 ∧
      (∀ j, c0 m K / (2 * m) * n ≤ #(W j)) ∧ (∀ j, ∀ x ∈ W j, c x = j) ∧
      ∀ i ∈ S, ∀ j, j ≠ r → ∀ x ∈ W j, x ∉ bad G c T (o i) j := by
  have hn := h.pos
  have hβ0 := h.β_pos
  have hm0 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hβ1 : 2 * m * β ≤ 1 := by
    refine le_trans ?_ hβ
    refine mul_le_mul_of_nonneg_right ?_ hβ0.le
    nlinarith [mul_le_mul hm0 hK1 (by norm_num) (by linarith)]
  have hlo : ∀ j, n / (2 * m) ≤ #{x | c x = j} := by
    intro j
    refine le_trans ?_ (h.size_lo j)
    have : β ≤ 1 / (2 * m) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : (1 : ℝ) / m = 1 / (2 * m) + 1 / (2 * m) := by field_simp; norm_num
    calc n / (2 * m) = 1 / (2 * m) * n := by ring
      _ ≤ (1 / m - β) * n := mul_le_mul_of_nonneg_right (by linarith) hn.le
  have hpos : ∀ j, (0 : ℝ) < #{x | c x = j} := fun j => lt_of_lt_of_le (by positivity) (hlo j)
  let g : Fin m → V → Finset (Fin K) := fun j x => {i | x ∈ bad G c T (o i) j}
  let a : Fin m → ℝ := fun j => ∑ i, (#(bad G c T (o i) j) : ℝ) / #{x | c x = j}
  have hsub : ∀ i j, bad G c T (o i) j ⊆ ({x | c x = j} : Finset V) := fun i j x hx => by
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1
  have hg : ∀ j, ∑ x ∈ ({x | c x = j} : Finset V), #(g j x) = ∑ i, #(bad G c T (o i) j) := by
    intro j
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := ({x | c x = j} : Finset V)) (t := (univ : Finset (Fin K)))
      (fun x i => x ∈ bad G c T (o i) j)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    ext x
    rw [Finset.mem_filter]
    exact ⟨fun hx => hx.2, fun hx => ⟨hsub i j hx, hx⟩⟩
  have hpop : ∀ j, ∃ τ : Finset (Fin K), (#τ : ℝ) ≤ a j + 1 / (4 * m) ∧
      c0 m K * #{x | c x = j} ≤ #{x ∈ ({x | c x = j} : Finset V) | g j x = τ} := by
    intro j
    refine popular _ (g j) (by exact_mod_cast hpos j) ?_ ?_ (c0_pos hm).le ?_ (le_of_eq ?_)
    · refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
      rw [div_le_one (hpos j)]
      exact_mod_cast Finset.card_le_card (hsub i j)
    · rw [div_le_one (by positivity)]; linarith
    · have e : 2 ^ K * c0 m K * (K + 1) = 1 / (8 * m) := by unfold c0; field_simp
      rw [e]
      exact div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
    · rw [← Nat.cast_sum, hg]
      simp only [a]
      rw [← Finset.sum_div, div_mul_cancel₀ _ (hpos j).ne', Nat.cast_sum]
  choose τ hτ1 hτ2 using hpop
  have hτsum : ∑ j, #(τ j) ≤ K := by
    have h1 : (∑ j, #(τ j) : ℝ) ≤ K * (1 + 12 * m ^ 2 * β) + 1 / 4 := by
      refine (Finset.sum_le_sum fun j _ => hτ1 j).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      refine add_le_add ?_ (le_of_eq ?_)
      · refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h.sum_bad hm hβ1 (ho i)).trans ?_
        simp
      · simp; field_simp
    have h2 : (∑ j, #(τ j) : ℝ) < K + 1 := by nlinarith
    have h3 : ∑ j, #(τ j) < K + 1 := by exact_mod_cast h2
    omega
  obtain ⟨r, hr⟩ := exists_common_part hm hK τ hτsum
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hr
  refine ⟨r, S, fun j => {x ∈ ({x | c x = j} : Finset V) | g j x = τ j}, hSc, fun j => ?_,
    fun j x hx => ?_, fun i hi j hj x hx hb => ?_⟩
  · refine le_trans ?_ (hτ2 j)
    calc c0 m K / (2 * m) * n = c0 m K * (n / (2 * m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlo j) (c0_pos hm).le
  · exact (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2
  · have h1 := (Finset.mem_filter.1 hx).2
    have h2 := (Finset.mem_filter.1 (hS hi)).2 j hj
    rw [← h1] at h2
    exact h2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)

end BlowupThresholdAccumulationPoints
