import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Graphs with a narrow non-main spectrum

Let `A` be the adjacency matrix of a graph on `n ≥ 3` vertices and let `K` be the orthogonal
complement of the walk vectors `A ^ k *ᵥ 1`. Suppose a second graph has the same walk vectors,
and suppose both adjacency matrices move each `z ∈ K` to within `r ‖z‖` of `c z`, where
`(n - 1) r ^ 2 < n`. Then the two graphs are isomorphic.

This is the switching part of a partial result on the Kelly–Ulam reconstruction conjecture: for
two graphs with the same vertex deck, the equality of the walk vectors and of the spectra on `K`
follows from published reconstruction theorems, which are not formalized here.
-/

namespace NonMainSpectralWidth

open Finset Matrix SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of walks of length `k` starting at each vertex. -/
def walks (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : V → ℝ :=
  (G.adjMatrix ℝ) ^ k *ᵥ 1

/-- On the orthogonal complement of the walk vectors of `G₀`, the adjacency matrix of `G` is
within `r` of the scalar `c`. -/
def Window (G₀ G : SimpleGraph V) [DecidableRel G₀.Adj] [DecidableRel G.Adj] (c r : ℝ) : Prop :=
  ∀ z : V → ℝ, (∀ k, walks G₀ k ⬝ᵥ z = 0) →
    ∑ i, ((G.adjMatrix ℝ *ᵥ z) i - c * z i) ^ 2 ≤ r ^ 2 * ∑ i, z i ^ 2

/-- The entry of the difference of the adjacency matrices. -/
def diff (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (i j : V) : ℝ :=
  H.adjMatrix ℝ i j - G.adjMatrix ℝ i j

section

variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {c r : ℝ}

omit [Fintype V] [DecidableEq V] in
lemma diff_comm (i j : V) : diff G H i j = diff G H j i := by
  simp only [diff, adjMatrix_apply, G.adj_comm, H.adj_comm]

omit [Fintype V] [DecidableEq V] in
lemma diff_values (i j : V) : diff G H i j = -1 ∨ diff G H i j = 0 ∨ diff G H i j = 1 := by
  simp only [diff, adjMatrix_apply]
  split_ifs <;> norm_num

/-- The difference annihilates every walk vector. -/
lemma diff_walks (hw : ∀ k, walks H k = walks G k) (k : ℕ) (i : V) :
    ∑ j, diff G H i j * walks G k j = 0 := by
  have h : H.adjMatrix ℝ *ᵥ walks G k = G.adjMatrix ℝ *ᵥ walks G k := by
    have step : ∀ (F : SimpleGraph V) [DecidableRel F.Adj],
        F.adjMatrix ℝ *ᵥ walks F k = walks F (k + 1) := by
      intro F _
      simp only [walks, mulVec_mulVec, ← pow_succ']
    rw [step G, ← hw k, step H, hw]
  have := congrFun h i
  simp only [mulVec, dotProduct] at this
  simp only [diff, sub_mul, sum_sub_distrib]
  exact sub_eq_zero.mpr this

/-- Each column of the difference has squared length below four. -/
lemma column_lt (hn : 3 ≤ Fintype.card V) (hr : ((Fintype.card V : ℝ) - 1) * r ^ 2 < Fintype.card V)
    (hw : ∀ k, walks H k = walks G k) (hG : Window G G c r) (hH : Window G H c r) (i : V) :
    ∑ j, diff G H j i ^ 2 < 4 := by
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn3 : (3 : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn
  -- split the basis vector along the walk space
  set M : Submodule ℝ (EuclideanSpace ℝ V) :=
    Submodule.span ℝ (Set.range fun k => WithLp.toLp 2 (walks G k)) with hM
  set e : EuclideanSpace ℝ V := EuclideanSpace.single i (1 : ℝ) with he
  set m := M.starProjection e with hm
  set z : EuclideanSpace ℝ V := e - m with hz
  have hzM : z ∈ Mᗮ := M.sub_starProjection_mem_orthogonal e
  have hmM : m ∈ M := M.starProjection_apply_mem e
  have hzw : ∀ k, walks G k ⬝ᵥ z.ofLp = 0 := by
    intro k
    have h := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self k)) hzM
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct_comm] using h
  -- the difference does not see the component in the walk space
  have hker : ∀ v ∈ M, ∀ a, ∑ j, diff G H a j * v.ofLp j = 0 := by
    intro v hv a
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, rfl⟩ := hv
      exact diff_walks hw k a
    | zero => simp
    | add u v _ _ hu hv => simp [mul_add, sum_add_distrib, hu, hv]
    | smul t v _ hv => simp [mul_left_comm, ← mul_sum, hv]
  have hDz : ∀ a, diff G H a i = (H.adjMatrix ℝ *ᵥ z.ofLp) a - (G.adjMatrix ℝ *ᵥ z.ofLp) a := by
    intro a
    have h1 : diff G H a i = ∑ j, diff G H a j * e.ofLp j := by
      simp [he]
    have h2 : ∑ j, diff G H a j * e.ofLp j = ∑ j, diff G H a j * z.ofLp j := by
      have : ∀ j, e.ofLp j = z.ofLp j + m.ofLp j := fun j => by simp [hz]
      simp only [this, mul_add, sum_add_distrib, hker m hmM a, add_zero]
    rw [h1, h2]
    simp only [diff, sub_mul, sum_sub_distrib, mulVec, dotProduct]
  -- the component orthogonal to the walk space is short
  have hz2 : n * ∑ a, z.ofLp a ^ 2 ≤ n - 1 := by
    have hsum1 : ∑ a, z.ofLp a = 0 := by
      have := hzw 0
      simpa [walks, dotProduct] using this
    have hm1 : ∑ a, m.ofLp a = 1 := by
      have : ∀ a, m.ofLp a = e.ofLp a - z.ofLp a := fun a => by simp [hz]
      simp only [this, sum_sub_distrib, hsum1, sub_zero]
      simp [he]
    have hcs : (∑ a, m.ofLp a) ^ 2 ≤ n * ∑ a, m.ofLp a ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun a => m.ofLp a)
      simpa [hndef] using this
    have horth : ∑ a, m.ofLp a * z.ofLp a = 0 := by
      have h := Submodule.inner_right_of_mem_orthogonal hmM hzM
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa [dotProduct, mul_comm] using h
    have hpyth : ∑ a, e.ofLp a ^ 2 = ∑ a, z.ofLp a ^ 2 + ∑ a, m.ofLp a ^ 2 := by
      have : ∀ a, e.ofLp a ^ 2 =
          z.ofLp a ^ 2 + m.ofLp a ^ 2 + 2 * (m.ofLp a * z.ofLp a) := fun a => by
        have : e.ofLp a = z.ofLp a + m.ofLp a := by simp [hz]
        rw [this]; ring
      simp only [this, sum_add_distrib, ← mul_sum, horth, mul_zero, add_zero]
    have he1 : ∑ a, e.ofLp a ^ 2 = 1 := by
      simp [he, ite_pow]
    rw [hm1] at hcs
    nlinarith [hpyth, he1, hcs, hn3]
  have hbound : ∑ a, diff G H a i ^ 2 ≤ 4 * r ^ 2 * ∑ a, z.ofLp a ^ 2 := by
    have h1 := hG z.ofLp hzw
    have h2 := hH z.ofLp hzw
    have : ∀ a, diff G H a i ^ 2 ≤ 2 * ((H.adjMatrix ℝ *ᵥ z.ofLp) a - c * z.ofLp a) ^ 2 +
        2 * ((G.adjMatrix ℝ *ᵥ z.ofLp) a - c * z.ofLp a) ^ 2 := by
      intro a
      rw [hDz a]
      nlinarith [sq_nonneg (((H.adjMatrix ℝ *ᵥ z.ofLp) a - c * z.ofLp a) +
        ((G.adjMatrix ℝ *ᵥ z.ofLp) a - c * z.ofLp a))]
    refine (sum_le_sum fun a _ => this a).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith
  refine hbound.trans_lt ?_
  have hS : 0 ≤ ∑ a, z.ofLp a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : r ^ 2 * (n * ∑ a, z.ofLp a ^ 2) ≤ r ^ 2 * (n - 1) :=
    mul_le_mul_of_nonneg_left hz2 (sq_nonneg r)
  have h2 : n * (r ^ 2 * ∑ a, z.ofLp a ^ 2) < n * 1 := by
    rw [mul_one, mul_left_comm]
    exact h1.trans_lt (by rwa [mul_comm])
  have h3 := lt_of_mul_lt_mul_left h2 (by linarith)
  linarith

/-- A column of the difference has at most one entry of each sign, and they come together. -/
lemma column_shape (hn : 3 ≤ Fintype.card V)
    (hr : ((Fintype.card V : ℝ) - 1) * r ^ 2 < Fintype.card V)
    (hw : ∀ k, walks H k = walks G k) (hG : Window G G c r) (hH : Window G H c r) (i : V)
    (t : ℝ) (ht : t = 1 ∨ t = -1) (j : V) (hj : diff G H j i = t) :
    (∀ k, diff G H k i = t → k = j) ∧ ∃ k, diff G H k i = -t := by
  have hlt := column_lt hn hr hw hG hH i
  have h0 : ∑ a, diff G H a i = 0 := by
    have := diff_walks hw 0 i
    simp only [walks, pow_zero, one_mulVec, Pi.one_apply, mul_one] at this
    simpa only [diff_comm] using this
  have ht2 : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
  have hex : ∃ k, diff G H k i = -t := by
    by_contra h
    push Not at h
    have hpos : ∀ a, 0 ≤ t * diff G H a i := by
      intro a
      have := h a
      rcases ht with rfl | rfl <;> rcases diff_values (G := G) (H := H) a i with h' | h' | h' <;>
        rw [h'] at this ⊢ <;> revert this <;> norm_num
    have := single_le_sum (fun a _ => hpos a) (mem_univ j)
    rw [← mul_sum, h0, mul_zero, hj, ← sq, ht2] at this
    linarith
  refine ⟨fun k hk => ?_, hex⟩
  by_contra hkj
  obtain ⟨l, hl⟩ := hex
  -- a second entry of the same sign forces two of the opposite sign
  have htwo : ∃ l', l' ≠ l ∧ diff G H l' i = -t := by
    by_contra h
    push Not at h
    have hpt : ∀ a, (if a = j then (1 : ℝ) else 0) + (if a = k then 1 else 0) +
        (if a = l then -1 else 0) ≤ t * diff G H a i := by
      intro a
      have hne : t ≠ -t := by rcases ht with rfl | rfl <;> norm_num
      rcases eq_or_ne a l with rfl | hal
      · have h1 : a ≠ j := fun h' => hne (hj.symm.trans (h' ▸ hl))
        have h2 : a ≠ k := fun h' => hne (hk.symm.trans (h' ▸ hl))
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl, hl, mul_neg, ← sq, ht2]
        norm_num
      rw [ite_eq_right hal, add_zero]
      rcases eq_or_ne a j with rfl | haj
      · rw [ite_eq_left rfl, ite_eq_right (Ne.symm hkj), hj, ← sq, ht2, add_zero]
      rcases eq_or_ne a k with rfl | hak
      · rw [ite_eq_right haj, ite_eq_left rfl, hk, ← sq, ht2, zero_add]
      rw [ite_eq_right haj, ite_eq_right hak, add_zero]
      have := h a hal
      rcases ht with rfl | rfl <;> rcases diff_values (G := G) (H := H) a i with h' | h' | h' <;>
        rw [h'] at this ⊢ <;> revert this <;> norm_num
    have := sum_le_sum fun a (_ : a ∈ univ) => hpt a
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum, h0, mul_zero] at this
    linarith
  obtain ⟨l', hl', hl't⟩ := htwo
  have hfour : ∑ a ∈ ({j, k, l, l'} : Finset V), diff G H a i ^ 2 = 4 := by
    have hne : t ≠ -t := by rcases ht with rfl | rfl <;> norm_num
    have hjl : j ≠ l := fun h => hne (hj.symm.trans (h ▸ hl))
    have hjl' : j ≠ l' := fun h => hne (hj.symm.trans (h ▸ hl't))
    have hkl : k ≠ l := fun h => hne (hk.symm.trans (h ▸ hl))
    have hkl' : k ≠ l' := fun h => hne (hk.symm.trans (h ▸ hl't))
    rw [sum_insert (by simp [Ne.symm hkj, hjl, hjl']), sum_insert (by simp [hkl, hkl']),
      sum_pair (Ne.symm hl'), hj, hk, hl, hl't, neg_sq, ht2]
    norm_num
  have := sum_le_sum_of_subset_of_nonneg (subset_univ ({j, k, l, l'} : Finset V))
    (fun a _ _ => sq_nonneg (diff G H a i))
  linarith

/-- A checkerboard on two pairs of vertices with equal walk counts has no other difference
between the two rows: exchanging them only changes the checkerboard. -/
lemma switch (hn : 3 ≤ Fintype.card V)
    (hr : ((Fintype.card V : ℝ) - 1) * r ^ 2 < Fintype.card V)
    (G₀ F : SimpleGraph V) [DecidableRel G₀.Adj] [DecidableRel F.Adj] (hF : Window G₀ F c r)
    {u v x y : V} (huv : u ≠ v) (hxy : x ≠ y) (hxv : x ≠ v) (hyu : y ≠ u)
    (hux : F.Adj u x) (hvy : F.Adj v y) (huy : ¬ F.Adj u y) (hvx : ¬ F.Adj v x)
    (hwuv : ∀ k, walks G₀ k u = walks G₀ k v)
    (w : V) (hwu : w ≠ u) (hwv : w ≠ v) (hwx : w ≠ x) (hwy : w ≠ y) :
    F.Adj w u ↔ F.Adj w v := by
  by_contra hcon
  set s : V → ℝ := Pi.single u 1 - Pi.single v 1 with hs
  have hsK : ∀ k, walks G₀ k ⬝ᵥ s = 0 := fun k => by
    simp [hs, dotProduct_sub, hwuv k]
  have hbound := hF s hsK
  have hss : ∑ i, s i ^ 2 = 2 := by
    have : ∀ i, s i ^ 2 = (if i = u then 1 else 0) + (if i = v then 1 else 0) := by
      intro i
      simp only [hs, Pi.sub_apply, Pi.single_apply]
      rcases eq_or_ne i u with rfl | h1
      · simp [huv]
      rcases eq_or_ne i v with rfl | h2
      · simp [h1]
      simp [h1, h2]
    simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    norm_num
  set q : V → ℝ := fun i => (F.adjMatrix ℝ *ᵥ s) i - c * s i with hq
  have hAs : ∀ i, (F.adjMatrix ℝ *ᵥ s) i = F.adjMatrix ℝ i u - F.adjMatrix ℝ i v := fun i => by
    simp [hs]
  have hqo : ∀ i, i ≠ u → i ≠ v → q i = F.adjMatrix ℝ i u - F.adjMatrix ℝ i v := by
    intro i h1 h2
    simp [hq, hs, h1, h2]
  have hqx : q x ^ 2 = 1 := by
    rw [hqo x hux.ne' hxv]
    simp [F.adj_comm x, hux, hvx]
  have hqy : q y ^ 2 = 1 := by
    rw [hqo y hyu hvy.ne']
    simp [F.adj_comm y, huy, hvy]
  have hqw : q w ^ 2 = 1 := by
    rw [hqo w hwu hwv]
    simp only [adjMatrix_apply]
    by_cases h1 : F.Adj w u <;> by_cases h2 : F.Adj w v <;> simp [h1, h2] at hcon ⊢
  have h3 : ∑ i ∈ ({x, y, w} : Finset V), q i ^ 2 = 3 := by
    rw [sum_insert (by simp [hxy, Ne.symm hwx]), sum_pair (Ne.symm hwy), hqx, hqy, hqw]
    norm_num
  have h4 := sum_le_sum_of_subset_of_nonneg (subset_univ ({x, y, w} : Finset V))
    (fun i _ _ => sq_nonneg (q i))
  rw [h3] at h4
  rw [hss] at hbound
  have h5 : (3 : ℝ) ≤ r ^ 2 * 2 := h4.trans hbound
  have hn3 : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1)]

omit [Fintype V] in
/-- Exchanging two vertices of a checkerboard changes only the checkerboard. -/
lemma swap_adj (F : SimpleGraph V) {u v x y : V}
    (hw : ∀ w, w ≠ u → w ≠ v → w ≠ x → w ≠ y → (F.Adj w u ↔ F.Adj w v)) (a b : V)
    (h1 : (a = u ∨ a = v) → b ≠ x ∧ b ≠ y) (h2 : (b = u ∨ b = v) → a ≠ x ∧ a ≠ y) :
    F.Adj (Equiv.swap u v a) (Equiv.swap u v b) ↔ F.Adj a b := by
  -- one end among `u, v`, the other outside
  have one : ∀ a b : V, (a = u ∨ a = v) → b ≠ u → b ≠ v → b ≠ x → b ≠ y →
      (F.Adj (Equiv.swap u v a) b ↔ F.Adj a b) := by
    intro a b ha hbu hbv hbx hby
    have h := hw b hbu hbv hbx hby
    rw [F.adj_comm b u, F.adj_comm b v] at h
    rcases ha with rfl | rfl
    · rw [Equiv.swap_apply_left]; exact h.symm
    · rw [Equiv.swap_apply_right]; exact h
  by_cases ha : a = u ∨ a = v
  · by_cases hb : b = u ∨ b = v
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [F.adj_comm]
    · rw [not_or] at hb
      rw [Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
      exact one a b ha hb.1 hb.2 (h1 ha).1 (h1 ha).2
  · have ha' := not_or.mp ha
    rw [Equiv.swap_apply_of_ne_of_ne ha'.1 ha'.2]
    by_cases hb : b = u ∨ b = v
    · rw [F.adj_comm, F.adj_comm a]
      exact one b a hb ha'.1 ha'.2 (h2 hb).1 (h2 hb).2
    · rw [not_or] at hb
      rw [Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]

lemma walks_comap (F : SimpleGraph V) [DecidableRel F.Adj] (σ : V ≃ V)
    [DecidableRel (F.comap σ).Adj] (k : ℕ) :
    walks (F.comap σ) k = walks F k ∘ σ := by
  induction k with
  | zero => funext i; simp [walks]
  | succ k ih =>
    have step : ∀ (F' : SimpleGraph V) [DecidableRel F'.Adj],
        walks F' (k + 1) = F'.adjMatrix ℝ *ᵥ walks F' k := by
      intro F' _
      simp only [walks, mulVec_mulVec, ← pow_succ']
    have hm : (F.comap σ).adjMatrix ℝ = (F.adjMatrix ℝ).submatrix σ σ := by
      ext i j
      simp [adjMatrix_apply]
    rw [step, step, ih, hm, submatrix_mulVec_equiv]
    congr 2
    funext i
    simp

lemma window_comap (G₀ G₁ F : SimpleGraph V) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    [DecidableRel F.Adj] (σ : V ≃ V) (hσ : ∀ i, σ (σ i) = i) [DecidableRel (F.comap σ).Adj]
    (hw : ∀ k, walks G₁ k = walks G₀ k) (hinv : ∀ k i, walks G₀ k (σ i) = walks G₀ k i)
    (hF : Window G₀ F c r) : Window G₁ (F.comap σ) c r := by
  intro z hz
  have hK : ∀ k, walks G₀ k ⬝ᵥ (z ∘ σ) = 0 := by
    intro k
    rw [← hz k, hw k]
    unfold dotProduct
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    simp [hinv]
  have h := hF (z ∘ σ) hK
  have hm : (F.comap σ).adjMatrix ℝ *ᵥ z = (F.adjMatrix ℝ *ᵥ (z ∘ σ)) ∘ σ := by
    have : (F.comap σ).adjMatrix ℝ = (F.adjMatrix ℝ).submatrix σ σ := by
      ext i j
      simp [adjMatrix_apply]
    rw [this, submatrix_mulVec_equiv]
    congr 2
    funext i
    have : σ.symm i = σ i := σ.symm_apply_eq.mpr (hσ i).symm
    simp [this]
  have h1 : ∑ i, (((F.comap σ).adjMatrix ℝ *ᵥ z) i - c * z i) ^ 2 =
      ∑ i, ((F.adjMatrix ℝ *ᵥ (z ∘ σ)) i - c * (z ∘ σ) i) ^ 2 := by
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    rw [hm]
    simp [hσ]
  have h2 : ∑ i, z i ^ 2 = ∑ i, (z ∘ σ) i ^ 2 :=
    (Equiv.sum_comp σ fun i => z i ^ 2).symm
  rw [h1, h2]
  exact h

omit [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
/-- The count behind a switch: three mismatched edges are repaired and at most one appears. -/
lemma fewer {S S' : Finset (V × V)} {u v x y : V} (huv : u ≠ v) (hxy : x ≠ y)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (hQ : ∀ p ∈ ({(u, x), (x, u), (u, y), (y, u), (v, y), (y, v)} : Finset (V × V)),
      p ∈ S ∧ p ∉ S')
    (hS : ∀ p ∈ S', p ∉ S → p = (v, x) ∨ p = (x, v)) : S'.card < S.card := by
  set Q : Finset (V × V) := {(u, x), (x, u), (u, y), (y, u), (v, y), (y, v)} with hQdef
  have hQS : Q ⊆ S := fun p hp => (hQ p hp).1
  have hQc : Q.card = 6 := by
    rw [hQdef]
    repeat rw [card_insert_of_notMem]
    · rfl
    all_goals simp [Prod.ext_iff, huv, hxy, hux, huy, hvy, hux.symm, huy.symm, hvx.symm,
      hvy.symm]
  have hsub : S' ⊆ (S \ Q) ∪ {(v, x), (x, v)} := by
    intro p hp
    rw [mem_union, mem_sdiff]
    by_cases h : p ∈ S
    · exact Or.inl ⟨h, fun hq => (hQ p hq).2 hp⟩
    · exact Or.inr (by simpa using hS p hp h)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : ({(v, x), (x, v)} : Finset (V × V)).card ≤ 2 := card_le_two
  have h3 := card_sdiff_add_card_eq_card hQS
  lia

end

/-- **Graphs with a narrow non-main spectrum.** Let `G` and `H` be graphs on the same `n ≥ 3`
vertices with the same walk vectors. Suppose both adjacency matrices are within `r` of the scalar
`c` on the orthogonal complement of the walk vectors, where `(n - 1) r ^ 2 < n`. Then `G` and `H`
are isomorphic. -/
theorem isomorphic_of_narrow_nonmain (hn : 3 ≤ Fintype.card V) {c r : ℝ}
    (hr : ((Fintype.card V : ℝ) - 1) * r ^ 2 < Fintype.card V)
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hw : ∀ k, walks H k = walks G k) (hG : Window G G c r) (hH : Window G H c r) :
    Nonempty (G ≃g H) := by
  classical
  set bad : SimpleGraph V → SimpleGraph V → Finset (V × V) := fun F O =>
    univ.filter fun p => ¬ (F.Adj p.1 p.2 ↔ O.Adj p.1 p.2) with hbad
  induction h : (bad G H).card using Nat.strong_induction_on generalizing G H with
  | h N ih =>
    by_cases hGH : G = H
    · subst hGH
      exact ⟨RelIso.refl _⟩
    -- an edge of `G` which is missing in `H`
    have hex : ∃ x u, diff G H x u = -1 := by
      have : ∃ a b, ¬ (G.Adj a b ↔ H.Adj a b) := by
        by_contra hcon
        push Not at hcon
        exact hGH (by ext a b; exact hcon a b)
      obtain ⟨a, b, hab⟩ := this
      have hd : diff G H a b = 1 ∨ diff G H a b = -1 := by
        simp only [diff, adjMatrix_apply]
        by_cases h1 : G.Adj a b <;> by_cases h2 : H.Adj a b <;> simp [h1, h2] at hab ⊢
      rcases hd with hd | hd
      · obtain ⟨k, hk⟩ := (column_shape hn hr hw hG hH b 1 (Or.inl rfl) a hd).2
        exact ⟨k, b, hk⟩
      · exact ⟨a, b, hd⟩
    obtain ⟨x, u, hxu⟩ := hex
    have neg : ∀ a b, diff G H a b = -1 → G.Adj a b ∧ ¬ H.Adj a b := by
      intro a b hab
      simp only [diff, adjMatrix_apply] at hab
      by_cases h1 : G.Adj a b <;> by_cases h2 : H.Adj a b <;> simp [h1, h2] at hab ⊢
      all_goals norm_num at hab
    have pos : ∀ a b, diff G H a b = 1 → ¬ G.Adj a b ∧ H.Adj a b := by
      intro a b hab
      simp only [diff, adjMatrix_apply] at hab
      by_cases h1 : G.Adj a b <;> by_cases h2 : H.Adj a b <;> simp [h1, h2] at hab ⊢
      all_goals norm_num at hab
    have hux : diff G H u x = -1 := (diff_comm u x).trans hxu
    have shapeu := column_shape hn hr hw hG hH u (-1) (Or.inr rfl) x hxu
    obtain ⟨y, hyu⟩ := shapeu.2
    rw [neg_neg] at hyu
    have huy : diff G H u y = 1 := (diff_comm u y).trans hyu
    have shapey := column_shape hn hr hw hG hH y 1 (Or.inl rfl) u huy
    obtain ⟨v, hvy⟩ := shapey.2
    have dGux := neg u x hux
    have dGuy := pos u y huy
    have dGvy := neg v y hvy
    have nux : u ≠ x := dGux.1.ne
    have nuy : u ≠ y := (pos u y huy).2.ne
    have nvy : v ≠ y := dGvy.1.ne
    have nxy : x ≠ y := by
      rintro rfl
      rw [hux] at huy
      norm_num at huy
    have nuv : u ≠ v := by
      rintro rfl
      rw [huy] at hvy
      norm_num at hvy
    have shapex := column_shape hn hr hw hG hH x (-1) (Or.inr rfl) u hux
    have nvx : v ≠ x := by
      rintro rfl
      exact nuy (shapex.1 y ((diff_comm y v).trans hvy)).symm
    -- the paired vertices have the same walk counts
    have pair : ∀ a p q : V, diff G H p a = 1 → diff G H q a = -1 → p ≠ q →
        ∀ k, walks G k p = walks G k q := by
      intro a p q hp hq hpq k
      have s1 := column_shape hn hr hw hG hH a 1 (Or.inl rfl) p hp
      have s2 := column_shape hn hr hw hG hH a (-1) (Or.inr rfl) q hq
      have hsum := diff_walks hw k a
      have hterm : ∀ j, diff G H a j * walks G k j =
          (if j = p then walks G k p else 0) - (if j = q then walks G k q else 0) := by
        intro j
        rcases eq_or_ne j p with rfl | hjp
        · rw [diff_comm, hp, ite_eq_left rfl, ite_eq_right hpq, one_mul, sub_zero]
        rcases eq_or_ne j q with rfl | hjq
        · rw [diff_comm, hq, ite_eq_right hjp, ite_eq_left rfl, neg_one_mul, zero_sub]
        have : diff G H a j = 0 := by
          rw [diff_comm]
          rcases diff_values (G := G) (H := H) j a with h' | h' | h'
          · exact absurd (s2.1 j h') hjq
          · exact h'
          · exact absurd (s1.1 j h') hjp
        rw [this, ite_eq_right hjp, ite_eq_right hjq, zero_mul, sub_zero]
      simp only [hterm, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true] at hsum
      linarith
    have wuv : ∀ k, walks G k u = walks G k v := pair y u v huy hvy nuv
    have wxy : ∀ k, walks G k y = walks G k x := pair u y x hyu hxu nxy.symm
    set σ := Equiv.swap u v with hσdef
    have hσ : ∀ i, σ (σ i) = i := fun i => Equiv.swap_apply_self u v i
    have hinv : ∀ k i, walks G k (σ i) = walks G k i := by
      intro k i
      rw [hσdef, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, wuv]
      · rw [h2, wuv]
      · rfl
    have hwalks : ∀ (F : SimpleGraph V) [DecidableRel F.Adj], (∀ k, walks F k = walks G k) →
        ∀ k, walks (F.comap σ) k = walks G k := by
      intro F _ hF k
      rw [walks_comap, hF]
      funext i
      exact hinv k i
    -- the mismatched pairs after exchanging `u` and `v` in one of the graphs
    have step : ∀ F O : SimpleGraph V,
        (∀ w, w ≠ u → w ≠ v → w ≠ x → w ≠ y → (F.Adj w u ↔ F.Adj w v)) →
        (¬ (F.Adj v x ↔ O.Adj u x) → False) → (¬ (F.Adj v y ↔ O.Adj u y) → False) →
        (¬ (F.Adj u y ↔ O.Adj v y) → False) →
        ¬ (F.Adj u x ↔ O.Adj u x) → ¬ (F.Adj u y ↔ O.Adj u y) →
        ¬ (F.Adj v y ↔ O.Adj v y) → (bad (F.comap σ) O).card < (bad F O).card := by
      intro F O hsw e1 e2 e3 m1 m2 m3
      have s1 : σ u = v := Equiv.swap_apply_left u v
      have s2 : σ v = u := Equiv.swap_apply_right u v
      have sx : σ x = x := Equiv.swap_apply_of_ne_of_ne nux.symm nvx.symm
      have sy : σ y = y := Equiv.swap_apply_of_ne_of_ne nuy.symm nvy.symm
      have mem : ∀ (F' : SimpleGraph V) a b, (a, b) ∈ bad F' O ↔ ¬ (F'.Adj a b ↔ O.Adj a b) :=
        fun F' a b => by simp [hbad]
      have sym : ∀ (F' : SimpleGraph V) a b, (b, a) ∈ bad F' O ↔ (a, b) ∈ bad F' O :=
        fun F' a b => by rw [mem, mem, F'.adj_comm, O.adj_comm]
      refine fewer nuv nxy nux nuy nvx nvy ?_ ?_
      · have k1 : (u, x) ∈ bad F O ∧ (u, x) ∉ bad (F.comap σ) O := by
          refine ⟨(mem _ _ _).mpr m1, fun h => (mem _ _ _).mp h ?_⟩
          rw [comap_adj, s1, sx]
          exact not_not.mp e1
        have k2 : (u, y) ∈ bad F O ∧ (u, y) ∉ bad (F.comap σ) O := by
          refine ⟨(mem _ _ _).mpr m2, fun h => (mem _ _ _).mp h ?_⟩
          rw [comap_adj, s1, sy]
          exact not_not.mp e2
        have k3 : (v, y) ∈ bad F O ∧ (v, y) ∉ bad (F.comap σ) O := by
          refine ⟨(mem _ _ _).mpr m3, fun h => (mem _ _ _).mp h ?_⟩
          rw [comap_adj, s2, sy]
          exact not_not.mp e3
        intro p hp
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact k1
        · rwa [sym F, sym (F.comap σ)]
        · exact k2
        · rwa [sym F, sym (F.comap σ)]
        · exact k3
        · rwa [sym F, sym (F.comap σ)]
      · rintro ⟨a, b⟩ hp hnp
        by_contra hcon
        rw [not_or] at hcon
        -- outside the checkerboard nothing changes
        have out : (F.comap σ).Adj a b ↔ F.Adj a b := by
          have inside : ∀ a b : V, (a = u ∨ a = v) → (b = x ∨ b = y) →
              (a, b) ∈ bad (F.comap σ) O → (a, b) ∉ bad F O → (a, b) ≠ (v, x) → False := by
            intro a b ha hb h1 h2 h3
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · refine (mem _ _ _).mp h1 ?_
              rw [comap_adj, s1, sx]
              exact not_not.mp e1
            · refine (mem _ _ _).mp h1 ?_
              rw [comap_adj, s1, sy]
              exact not_not.mp e2
            · exact h3 rfl
            · refine (mem _ _ _).mp h1 ?_
              rw [comap_adj, s2, sy]
              exact not_not.mp e3
          rw [comap_adj]
          refine swap_adj F hsw a b (fun ha => ?_) (fun hb => ?_)
          · refine ⟨fun hb => ?_, fun hb => ?_⟩
            · exact inside a b ha (Or.inl hb) hp hnp hcon.1
            · exact inside a b ha (Or.inr hb) hp hnp hcon.1
          · have hne : (b, a) ≠ (v, x) := fun h => by
              simp only [Prod.mk.injEq] at h
              exact hcon.2 (by rw [h.1, h.2])
            refine ⟨fun ha => ?_, fun ha => ?_⟩
            · exact inside b a hb (Or.inl ha) ((sym _ _ _).mpr hp)
                (fun h => hnp ((sym _ _ _).mp h)) hne
            · exact inside b a hb (Or.inr ha) ((sym _ _ _).mpr hp)
                (fun h => hnp ((sym _ _ _).mp h)) hne
        exact hnp ((mem _ _ _).mpr fun h => (mem _ _ _).mp hp (out.trans h))
    by_cases hGvx : G.Adj v x
    swap
    · -- switch inside `G`
      have hsw := switch hn hr G G hG nuv nxy nvx.symm nuy.symm dGux.1 dGvy.1 dGuy.1 hGvx wuv
      have hless : (bad (G.comap σ) H).card < N := by
        rw [← h]
        refine step G H hsw ?_ ?_ ?_ ?_ ?_ ?_
        · exact fun k => k (iff_of_false hGvx dGux.2)
        · exact fun k => k (iff_of_true dGvy.1 dGuy.2)
        · exact fun k => k (iff_of_false dGuy.1 dGvy.2)
        · exact fun k => dGux.2 (k.mp dGux.1)
        · exact fun k => dGuy.1 (k.mpr dGuy.2)
        · exact fun k => dGvy.2 (k.mp dGvy.1)
      have hwG := hwalks G (fun _ => rfl)
      have key := ih _ hless (G.comap σ) H (fun k => (hw k).trans (hwG k).symm)
        (window_comap G (G.comap σ) G σ hσ hwG hinv hG)
        (fun z hz => hH z fun k => by rw [← hwG k]; exact hz k) rfl
      exact key.map fun e => (Iso.comap σ G).symm.trans e
    · -- switch inside `H`
      have hHvx : H.Adj v x := by
        by_contra hcon
        have : diff G H v x = -1 := by
          simp [diff, adjMatrix_apply, hGvx, hcon]
        exact nuv (shapex.1 v this).symm
      have wHuv : ∀ k, walks G k u = walks G k v := wuv
      have hsw := switch hn hr G H hH nuv nxy.symm nvy.symm nux.symm dGuy.2 hHvx dGux.2 dGvy.2 wHuv
      have hsw' : ∀ w, w ≠ u → w ≠ v → w ≠ x → w ≠ y → (H.Adj w u ↔ H.Adj w v) :=
        fun w h1 h2 h3 h4 => hsw w h1 h2 h4 h3
      have hless : (bad (H.comap σ) G).card < N := by
        have hcomm : bad H G = bad G H := by
          ext p
          simp only [hbad, mem_filter, mem_univ, true_and, Iff.comm]
        rw [← h, ← hcomm]
        refine step H G hsw' ?_ ?_ ?_ ?_ ?_ ?_
        · exact fun k => k (iff_of_true hHvx dGux.1)
        · exact fun k => k (iff_of_false dGvy.2 dGuy.1)
        · exact fun k => k (iff_of_true dGuy.2 dGvy.1)
        · exact fun k => dGux.2 (k.mpr dGux.1)
        · exact fun k => dGuy.1 (k.mp dGuy.2)
        · exact fun k => dGvy.2 (k.mpr dGvy.1)
      have hcomm' : bad G (H.comap σ) = bad (H.comap σ) G := by
        ext p
        simp only [hbad, mem_filter, mem_univ, true_and, Iff.comm]
      have hwH := hwalks H hw
      have key := ih _ (hcomm' ▸ hless) G (H.comap σ) hwH hG
        (window_comap G G H σ hσ (fun _ => rfl) hinv hH) rfl
      exact key.map fun e => e.trans (Iso.comap σ H)

end NonMainSpectralWidth
