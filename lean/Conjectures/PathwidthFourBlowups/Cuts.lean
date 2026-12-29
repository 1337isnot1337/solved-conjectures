import Conjectures.PathwidthFourBlowups.Potential
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Sort

/-!
# Many disjoint separators

* `lemma_one`: Lemma 1 of the written proof.
* `Ordered`: the partition (1) of the written proof, given by the position of each vertex.
* `exists_ordered`: disjoint nested separators in a graph without a `K_h` minor.  It implies
  Lemma 2.  The bound on the set `X` of deleted vertices is better if the separators fill only one
  of `Q` blocks.
-/

namespace PathwidthFourBlowups

open Finset
open scoped Classical

universe u

/-! ## Lemma 1 -/

/-- The choice of the levels in Lemma 1.  Their distances are at least `ℓ / (4 T)`. -/
lemma exists_levels {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (hab : ∀ i ∈ s, a i ≤ b i) {T : ℕ}
    (hT : 1 ≤ T) {p ℓ B : ℝ} (hℓ : 0 < ℓ) (hB : 0 < B)
    (hint : ∫ θ in p..p + ℓ, ((s.filter fun i => θ ∈ Set.Icc (a i) (b i)).card : ℝ) ≤ B * ℓ) :
    ∃ θ : ℕ → ℝ, (∀ j < T, p < θ j ∧ θ j < p + ℓ) ∧
      (∀ i j, i < j → j < T → θ i + ℓ / (4 * T) ≤ θ j) ∧
      ∀ j < T, ((s.filter fun i => θ j ∈ Set.Icc (a i) (b i)).card : ℝ) ≤ 2 * B := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set η : ℝ := ℓ / (4 * T) with hη
  have hη0 : 0 < η := by positivity
  have hηT : 4 * T * η = ℓ := by rw [hη]; field_simp
  let F : ℝ → ℝ := fun θ => ((s.filter fun i => θ ∈ Set.Icc (a i) (b i)).card : ℝ)
  have hF : F = fun θ => ∑ i ∈ s with θ ∈ Set.Icc (a i) (b i), (1 : ℝ) := by
    funext θ; simp [F]
  have hFi : ∀ x y, IntervalIntegrable F MeasureTheory.volume x y := by
    have h1 : ∀ x y, x ≤ y → IntervalIntegrable F MeasureTheory.volume x y := fun x y hxy => by
      rw [hF]
      exact (integral_count_le s a b (fun _ => 1) hab (fun _ _ => zero_le_one) hxy).1
    intro x y
    rcases le_total x y with h | h
    exacts [h1 x y h, (h1 y x h).symm]
  let c : ℕ → ℝ := fun i => p + i * η
  have hc : ∀ i, c (i + 1) = c i + η := fun i => by simp only [c]; push_cast; ring
  have hsum : ∑ i ∈ range (4 * T), ∫ θ in c i..c (i + 1), F θ ≤ B * ℓ := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun i _ => hFi _ _]
    have h1 : c 0 = p := by simp [c]
    have h2 : c (4 * T) = p + ℓ := by simp only [c]; push_cast; rw [hηT]
    rw [h1, h2]; exact hint
  -- a point in each cell
  have hcell : ∀ i, ∃ θ, c i < θ ∧ θ < c i + η ∧ F θ * η ≤ ∫ θ in c i..c (i + 1), F θ := by
    intro i
    have hlt : c i < c (i + 1) := by rw [hc]; linarith
    have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).1 (hFi (c i) (c (i + 1)))
    obtain ⟨θ, hθ, h⟩ := MeasureTheory.exists_le_setAverage (by simp [hlt]) (by simp) h1
    refine ⟨θ, hθ.1, by rw [← hc]; exact hθ.2, ?_⟩
    rw [MeasureTheory.setAverage_eq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hlt.le] at h
    have hv : MeasureTheory.volume.real (Set.Ioo (c i) (c (i + 1))) = η := by
      rw [hc]; simp [MeasureTheory.Measure.real, hη0.le]
    rwa [hv, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hη0] at h
  choose φ hφ1 hφ2 hφ using hcell
  -- at least half of the cells are good
  let g := (range (4 * T)).filter fun i => F (φ i) ≤ 2 * B
  have hbad : ((range (4 * T)).filter fun i => ¬ F (φ i) ≤ 2 * B).card ≤ 2 * T := by
    have hF0 : ∀ θ, 0 ≤ F θ := fun θ => Nat.cast_nonneg _
    have h1 : (((range (4 * T)).filter fun i => ¬ F (φ i) ≤ 2 * B).card : ℝ) * (2 * B * η) ≤
        B * ℓ := by
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum _ (fun i => F (φ i) * η) _ fun i hi => ?_).trans
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
          mul_nonneg (hF0 _) hη0.le).trans ((sum_le_sum fun i _ => hφ i).trans hsum))
      exact mul_le_mul_of_nonneg_right (not_le.1 (mem_filter.1 hi).2).le hη0.le
    have h2 : B * ℓ = (2 * T) * (2 * B * η) := by rw [← hηT]; ring
    rw [h2] at h1
    exact_mod_cast le_of_mul_le_mul_right h1 (by positivity)
  have hg : 2 * T ≤ g.card := by
    have h1 := card_filter_add_card_filter_not (s := range (4 * T)) (fun i => F (φ i) ≤ 2 * B)
    rw [card_range] at h1
    change g.card + _ = _ at h1
    omega
  let e := g.orderEmbOfCardLe hg
  have he : ∀ i, F (φ (e i)) ≤ 2 * B ∧ e i < 4 * T := fun i => by
    have := mem_filter.1 (g.orderEmbOfCardLe_mem hg i)
    exact ⟨this.2, mem_range.1 this.1⟩
  have hφc : ∀ i j : ℕ, i + 2 ≤ j → φ i + η ≤ φ j := fun i j hij => by
    have h1 := hφ1 j
    have h2 := hφ2 i
    have h3 : (i : ℝ) + 2 ≤ j := by exact_mod_cast hij
    simp only [c] at h1 h2
    nlinarith
  refine ⟨fun j => if hj : 2 * j < 2 * T then φ (e ⟨2 * j, hj⟩) else 0, fun j hj => ?_,
    fun i j hij hj => ?_, fun j hj => ?_⟩
  · beta_reduce
    rw [dite_eq_left (by omega)]
    have h1 := hφ1 (e ⟨2 * j, by omega⟩)
    have h2 := hφ2 (e ⟨2 * j, by omega⟩)
    have h3 : ((e ⟨2 * j, by omega⟩ : ℕ) : ℝ) + 1 ≤ 4 * T := by
      exact_mod_cast (he ⟨2 * j, by omega⟩).2
    have h4 : (0 : ℝ) ≤ (e ⟨2 * j, by omega⟩ : ℕ) := Nat.cast_nonneg _
    simp only [c] at h1 h2
    constructor <;> nlinarith
  · beta_reduce
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    refine hφc _ _ ?_
    have h1 : e ⟨2 * i, by omega⟩ < e ⟨2 * i + 1, by omega⟩ := e.strictMono (Fin.mk_lt_mk.2 (by omega))
    have h2 : e ⟨2 * i + 1, by omega⟩ < e ⟨2 * j, by omega⟩ := e.strictMono (Fin.mk_lt_mk.2 (by omega))
    omega
  · beta_reduce
    rw [dite_eq_left (by omega)]
    exact (he _).1

/-- The partition (1) `P₀, S₁, P₁, …, S_T, P_T` of a set `W` of vertices.  The position of `v` is `2 j`
if `v ∈ P_j`, and it is `2 j + 1` if `v ∈ S_{j+1}`.  The last condition says that no vertex before a
separator is adjacent to a vertex after it. -/
structure Ordered {V : Type u} (G : SimpleGraph V) (W : Set V) (T : ℕ) (pos : V → ℕ) : Prop where
  le : ∀ v ∈ W, pos v ≤ 2 * T
  sep : ∀ j < T, ∀ u ∈ W, ∀ v ∈ W, pos u < 2 * j + 1 → 2 * j + 1 < pos v → ¬ G.Adj u v

/-- Levels that no interval meets twice give a partition as in (1). -/
lemma exists_position {V : Type u} {G : SimpleGraph V} {W : Set V} (a b : V → ℝ)
    (hab : ∀ v, a v ≤ b v) (hadj : ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → a v ≤ b u) {T : ℕ} {θ : ℕ → ℝ}
    (hθ : ∀ i j, i < j → j < T → θ i < θ j)
    (h1 : ∀ v ∈ W, ∀ i j, i < j → j < T → a v ≤ θ i → θ j ≤ b v → False) :
    ∃ pos : V → ℕ, Ordered G W T pos ∧
      (∀ v ∈ W, ∀ j < T, pos v = 2 * j + 1 ↔ θ j ∈ Set.Icc (a v) (b v)) ∧
      ∀ v ∈ W, ∀ j ≤ T, pos v = 2 * j ↔
        (∀ i < j, θ i < a v) ∧ ∀ i < T, j ≤ i → b v < θ i := by
  -- the number of levels below `x`
  have hcount : ∀ q : ℝ → Prop, (∀ x y, x < y → q y → q x) →
      ∃ n ≤ T, ∀ j < T, q (θ j) ↔ j < n := by
    intro q hq
    by_cases hall : ∀ j < T, q (θ j)
    · exact ⟨T, le_rfl, fun j hj => ⟨fun _ => hj, fun _ => hall j hj⟩⟩
    push Not at hall
    refine ⟨Nat.find hall, (Nat.find_spec hall).1.le, fun j hj => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra hlt
      rcases (not_lt.1 hlt).eq_or_lt with h2 | h2
      · exact (Nat.find_spec hall).2 (h2 ▸ h)
      · exact (Nat.find_spec hall).2 (hq _ _ (hθ _ _ h2 hj) h)
    · by_contra hn
      exact Nat.find_min hall h ⟨hj, hn⟩
  choose A hAT hA using fun v => hcount (fun x => x < a v) fun x y hxy hy => hxy.trans hy
  choose B hBT hB using fun v => hcount (fun x => x ≤ b v) fun x y hxy hy => hxy.le.trans hy
  have hAB : ∀ v ∈ W, A v ≤ B v ∧ B v ≤ A v + 1 := by
    intro v hv
    constructor
    · by_contra! h
      have h2 := (hA v (B v) (h.trans_le (hAT v))).2 h
      have h3 := (hB v (B v) (h.trans_le (hAT v))).1 (h2.le.trans (hab v))
      omega
    · by_contra! h
      have h2 := (hB v (A v + 1) (h.trans_le (hBT v))).2 h
      have h3 : ¬ θ (A v) < a v := fun h3 => by
        have := (hA v (A v) (by have := hBT v; omega)).1 h3
        omega
      exact h1 v hv (A v) (A v + 1) (by omega) (h.trans_le (hBT v)) (not_lt.1 h3) h2
  obtain ⟨pos, hpos⟩ : ∃ pos : V → ℕ, ∀ v, pos v = A v + B v := ⟨_, fun _ => rfl⟩
  refine ⟨pos, ⟨fun v _ => by have := hAT v; have := hBT v; have := hpos v; omega, ?_⟩, ?_, ?_⟩
  · intro j hj u hu v hv h2 h3 huv
    rw [hpos] at h2 h3
    obtain ⟨h4, h5⟩ := hAB u hu
    obtain ⟨h6, h7⟩ := hAB v hv
    have h8 : ¬ θ j ≤ b u := fun h => by have := (hB u j hj).1 h; omega
    have h9 := (hA v j hj).2 (by omega)
    have := hadj u hu v hv huv
    linarith
  · intro v hv j hj
    obtain ⟨h4, h5⟩ := hAB v hv
    have h6 := hA v j hj
    have h7 := hB v j hj
    rw [Set.mem_Icc, h7, ← not_lt, h6, hpos]
    omega
  · intro v hv j hj
    obtain ⟨h4, h5⟩ := hAB v hv
    rw [hpos]
    constructor
    · intro h
      refine ⟨fun i hi => (hA v i (by omega)).2 (by omega), fun i hi hji => ?_⟩
      by_contra hc
      have := (hB v i hi).1 (not_lt.1 hc)
      omega
    · rintro ⟨h6, h7⟩
      have h8 : j ≤ A v := by
        by_contra! hc
        have := (hA v (A v) (by omega)).1 (h6 _ hc)
        omega
      have h9 : B v ≤ j := by
        by_contra! hc
        have h10 := h7 j (by have := hBT v; omega) le_rfl
        exact absurd ((hB v j (by have := hBT v; omega)).2 hc) (not_le.2 h10)
      omega

/-- **Lemma 1.**  `F` has at most `m` vertices, `J` is an interval of length `ℓ` (the assumptions and
the conclusion are about its interior `(p, p + ℓ)`), and `[a v, b v]` are the intervals `I_v`.  The
levels are `θ 0 < … < θ (T - 1)`.  The sets `S_{j+1} = {v | pos v = 2 j + 1}` and
`P_j = {v | pos v = 2 j}` partition the vertices, so the separators are pairwise disjoint. -/
theorem lemma_one {V : Type u} [Fintype V] (F : SimpleGraph V) {T m : ℕ} (hT : 1 ≤ T) {K p ℓ : ℝ}
    (hK : 0 < K) (hℓ : 0 < ℓ) (hm : Fintype.card V ≤ m) (a b : V → ℝ) (hab : ∀ v, a v ≤ b v)
    (hadj : ∀ u v, F.Adj u v → (Set.Icc (a u) (b u) ∩ Set.Icc (a v) (b v)).Nonempty)
    (hshort : ∀ v, (Set.Icc (a v) (b v) ∩ Set.Ioo p (p + ℓ)).Nonempty → b v - a v < ℓ / (4 * T))
    (hint : ∫ θ in p..p + ℓ, ((univ.filter fun v => θ ∈ Set.Icc (a v) (b v)).card : ℝ) ≤
      K * ℓ * √m) :
    ∃ (θ : ℕ → ℝ) (pos : V → ℕ), (∀ j < T, θ j ∈ Set.Ioo p (p + ℓ)) ∧
      (∀ i j, i < j → j < T → θ i < θ j) ∧
      (∀ v, ∀ j < T, pos v = 2 * j + 1 ↔ θ j ∈ Set.Icc (a v) (b v)) ∧
      (∀ v, ∀ j ≤ T, pos v = 2 * j ↔ (∀ i < j, θ i < a v) ∧ ∀ i < T, j ≤ i → b v < θ i) ∧
      (∀ j < T, ((univ.filter fun v => θ j ∈ Set.Icc (a v) (b v)).card : ℝ) ≤ 2 * K * √m) ∧
      Ordered F Set.univ T pos := by
  obtain ⟨θ, h1, h2, h3⟩ : ∃ θ : ℕ → ℝ, (∀ j < T, p < θ j ∧ θ j < p + ℓ) ∧
      (∀ i j, i < j → j < T → θ i + ℓ / (4 * T) ≤ θ j) ∧
      ∀ j < T, ((univ.filter fun v => θ j ∈ Set.Icc (a v) (b v)).card : ℝ) ≤ 2 * K * √m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have hV : IsEmpty V := Fintype.card_eq_zero_iff.1 (by omega)
      obtain ⟨θ, h1, h2, -⟩ := exists_levels (univ : Finset V) a b (fun v _ => hab v) hT hℓ
        (zero_lt_one' ℝ) (p := p) (by simp [Finset.univ_eq_empty, hℓ.le])
      exact ⟨θ, h1, h2, fun j _ => by simp [Finset.univ_eq_empty]⟩
    · have hB : 0 < K * √m := mul_pos hK (Real.sqrt_pos.2 (by exact_mod_cast hm0))
      obtain ⟨θ, h1, h2, h3⟩ := exists_levels (univ : Finset V) a b (fun v _ => hab v) hT hℓ hB
        (p := p) (hint.trans_eq (by ring))
      exact ⟨θ, h1, h2, fun j hj => (h3 j hj).trans_eq (by ring)⟩
  have hgap : 0 < ℓ / (4 * T) := by
    have : (0 : ℝ) < T := by exact_mod_cast hT
    positivity
  have hθ : ∀ i j, i < j → j < T → θ i < θ j := fun i j hij hj => by linarith [h2 i j hij hj]
  obtain ⟨pos, h4, h5, h6⟩ := exists_position (G := F) (W := Set.univ) a b hab
    (fun u _ v _ huv => by
      obtain ⟨x, hx, hy⟩ := hadj u v huv
      exact hy.1.trans hx.2) hθ (fun v _ i j hij hj hi hj' => by
      have h7 := hshort v ⟨θ i, ⟨hi, (hθ i j hij hj).le.trans hj'⟩, h1 i (hij.trans hj)⟩
      linarith [h2 i j hij hj])
  exact ⟨θ, pos, h1, hθ, fun v => h5 v trivial, fun v => h6 v trivial, h3, h4⟩

/-! ## Separators in graphs without a complete minor -/

/-- A set of natural numbers in a real interval. -/
lemma card_le_of_between (s : Finset ℕ) {x y : ℝ} (h : ∀ i ∈ s, x < i ∧ (i : ℝ) < y)
    (hxy : x ≤ y) : (s.card : ℝ) ≤ y - x + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp; linarith
  have h1 : s ⊆ Icc (s.min' hs) (s.max' hs) := fun i hi => mem_Icc.2 ⟨s.min'_le i hi, s.le_max' i hi⟩
  have h2 := card_le_card h1
  rw [Nat.card_Icc] at h2
  have h3 := h _ (s.min'_mem hs)
  have h4 := h _ (s.max'_mem hs)
  have h5 := s.min'_le _ (s.max'_mem hs)
  have h6 : s.card + s.min' hs ≤ s.max' hs + 1 := by omega
  have h7 : (s.card : ℝ) + (s.min' hs : ℕ) ≤ (s.max' hs : ℕ) + 1 := by exact_mod_cast h6
  linarith [h3.1, h4.2]

/-- Some index is at most three times the average for three nonnegative sequences at once. -/
lemma exists_average {n : ℕ} (hn : 0 < n) {x y z : ℕ → ℝ} {A B C : ℝ} (hx : ∀ i ∈ range n, 0 ≤ x i)
    (hy : ∀ i ∈ range n, 0 ≤ y i) (hz : ∀ i ∈ range n, 0 ≤ z i) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h1 : ∑ i ∈ range n, x i ≤ A) (h2 : ∑ i ∈ range n, y i ≤ B) (h3 : ∑ i ∈ range n, z i ≤ C) :
    ∃ i ∈ range n, x i ≤ 3 / n * A ∧ y i ≤ 3 / n * B ∧ z i ≤ 3 / n * C := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨i, hi, h⟩ : ∃ i ∈ range n, x i / A + y i / B + z i / C ≤ 3 / n := by
    refine exists_le_of_sum_le (nonempty_range_iff.2 hn.ne') ?_
    rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← sum_div]
    have h4 := (div_le_one hA).2 h1
    have h5 := (div_le_one hB).2 h2
    have h6 := (div_le_one hC).2 h3
    have h7 : ∑ _i ∈ range n, 3 / (n : ℝ) = 3 := by
      rw [sum_const, card_range, nsmul_eq_mul]; field_simp
    rw [h7]; linarith
  have e1 := div_nonneg (hx i hi) hA.le
  have e2 := div_nonneg (hy i hi) hB.le
  have e3 := div_nonneg (hz i hi) hC.le
  exact ⟨i, hi, (div_le_iff₀ hA).1 (by linarith), (div_le_iff₀ hB).1 (by linarith),
    (div_le_iff₀ hC).1 (by linarith)⟩

/-- The choice of the block in `exists_ordered`: a subinterval `(q, q + β)` of `(1 / 3, 2 / 3)` that
meets few heavy and few light intervals and such that the light intervals cover its points only
`O(√|U|)` times on average. -/
lemma exists_block {V : Type u} (U : Finset V) (a b ω : V → ℝ) (hω : ∀ v, 0 ≤ ω v)
    (hb : ∀ v, b v = a v + ω v) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hωC : ∑ v ∈ U, ω v ^ 2 ≤ C₀)
    (hn : (1 : ℝ) ≤ U.card) {T Q : ℕ} (hT1 : (1 : ℝ) ≤ T) (hQ1 : (1 : ℝ) ≤ Q) {β τ : ℝ}
    (hβ' : β = 1 / (24 * Q)) (hτ' : τ = β / (4 * T)) (hβ : 0 < β) (hτ : 0 < τ)
    (hβQ : 24 * Q * β = 1) (hτβ : 4 * T * τ = β) {heavy light : Finset V}
    (hheavy : heavy = U.filter fun v => τ ≤ ω v) (hlight : light = U.filter fun v => ¬ τ ≤ ω v) :
    ∃ q : ℝ, (1 / 3 ≤ q ∧ q + β ≤ 2 / 3) ∧
      ((heavy.filter fun v => a v < q + β ∧ q < b v).card : ℝ) ≤ 10368 * C₀ * T ^ 2 * Q ∧
      (Q : ℝ) * (light.filter fun v => a v < q + β ∧ q < b v).card ≤ U.card ∧
      ∫ θ in q..q + β, ((light.filter fun v => θ ∈ Set.Icc (a v) (b v)).card : ℝ) ≤
        9 * √(C₀ * U.card) * β := by
  have hhU : heavy ⊆ U := hheavy ▸ filter_subset _ _
  have hlU : light ⊆ U := hlight ▸ filter_subset _ _
  have hh2 : ∀ v ∈ heavy, τ ≤ ω v := fun v hv => by rw [hheavy] at hv; exact (mem_filter.1 hv).2
  have hl2 : ∀ v ∈ light, ω v < τ := fun v hv => by
    rw [hlight] at hv; exact not_le.1 (mem_filter.1 hv).2
  have hQ : 0 < Q := by exact_mod_cast hQ1
  -- the blocks
  let p : ℕ → ℝ := fun i => 1 / 3 + i * β
  have hτβ' : 4 * τ ≤ β := by rw [← hτβ]; nlinarith
  have hβ1 : β ≤ 1 / 24 := by nlinarith
  have hab : ∀ v, a v ≤ b v := fun v => by linarith [hω v, hb v]
  let meets : V → ℕ → Prop := fun v i => a v < p i + β ∧ p i < b v
  have hmeets : ∀ v, (((range (8 * Q)).filter fun i => meets v i).card : ℝ) ≤ ω v / β + 2 := by
    intro v
    refine (card_le_of_between (x := (a v - 1 / 3) / β - 1) (y := (b v - 1 / 3) / β) _
      (fun i hi => ?_) ?_).trans (le_of_eq ?_)
    · obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
      simp only [p] at h1 h2
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hβ, lt_div_iff₀ hβ]
      constructor <;> linarith
    · have := div_le_div_of_nonneg_right (sub_le_sub_right (hab v) (1 / 3)) hβ.le
      linarith
    · rw [hb]; field_simp; ring
  let cnt : ℝ → ℝ := fun θ => ((light.filter fun v => θ ∈ Set.Icc (a v) (b v)).card : ℝ)
  -- the three averages
  have hswap : ∀ s : Finset V, ∑ i ∈ range (8 * Q), ((s.filter fun v => meets v i).card : ℝ) =
      ∑ v ∈ s, (((range (8 * Q)).filter fun i => meets v i).card : ℝ) := by
    intro s
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := range (8 * Q)) meets
    simp only [bipartiteAbove, bipartiteBelow] at this
    exact_mod_cast this.symm
  have hH : ∑ i ∈ range (8 * Q), ((heavy.filter fun v => meets v i).card : ℝ) ≤ 3 * C₀ / τ ^ 2 := by
    rw [hswap, mul_div_assoc, mul_comm (3 : ℝ), ← div_le_iff₀ (by norm_num), sum_div]
    refine le_trans (sum_le_sum (g := fun v => ω v ^ 2 / τ ^ 2) fun v hv => ?_) ?_
    · have h1 : 1 ≤ ω v / τ := (one_le_div hτ).2 (hh2 v hv)
      have h2 : ω v / β ≤ ω v / τ := div_le_div_of_nonneg_left (hω v) hτ (by linarith)
      rw [div_le_iff₀ (by norm_num), ← div_pow]
      nlinarith [hmeets v]
    · rw [← sum_div]
      exact div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg hhU
        fun _ _ _ => sq_nonneg _).trans hωC) (sq_nonneg _)
  have hL : ∑ i ∈ range (8 * Q), ((light.filter fun v => meets v i).card : ℝ) ≤ 2 * U.card := by
    rw [hswap]
    refine (sum_le_card_nsmul _ _ 2 fun v hv => ?_).trans ?_
    · have h1 : ω v / β < 1 := by
        rw [div_lt_one hβ]; linarith [hl2 v hv]
      have h2 : (((range (8 * Q)).filter fun i => meets v i).card : ℝ) < 3 := by
        linarith [hmeets v]
      have h3 : ((range (8 * Q)).filter fun i => meets v i).card < 3 := by exact_mod_cast h2
      exact_mod_cast Nat.le_of_lt_succ h3
    · rw [nsmul_eq_mul, mul_comm]
      have : (light.card : ℝ) ≤ U.card := by exact_mod_cast card_le_card hlU
      linarith
  have hcnt : cnt = fun θ => ∑ v ∈ light with θ ∈ Set.Icc (a v) (b v), (1 : ℝ) := by
    funext θ; simp [cnt]
  have hp : ∀ i, p (i + 1) = p i + β := fun i => by simp only [p]; push_cast; ring
  have hI0 : ∀ i, 0 ≤ ∫ θ in p i..p i + β, cnt θ := fun i =>
    intervalIntegral.integral_nonneg (by linarith) fun θ _ => Nat.cast_nonneg _
  have hI : ∑ i ∈ range (8 * Q), ∫ θ in p i..p i + β, cnt θ ≤ √(C₀ * U.card) := by
    have h0 := fun x y (hxy : x ≤ y) =>
      integral_count_le light a b (fun _ => 1) (fun v _ => hab v) (fun _ _ => zero_le_one) hxy
    simp only [← hp]
    rw [intervalIntegral.sum_integral_adjacent_intervals fun i _ => by
      rw [hcnt]; exact (h0 _ _ (by rw [hp]; linarith)).1]
    have h3 := (h0 (p 0) (p (8 * Q)) (by simp only [p]; push_cast; nlinarith)).2
    rw [hcnt]
    refine h3.trans ?_
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : ∑ v ∈ light, 1 * (b v - a v) = ∑ v ∈ light, ω v :=
      sum_congr rfl fun v _ => by rw [hb]; ring
    rw [h1]
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [mul_comm]
    refine mul_le_mul ((sum_le_sum_of_subset_of_nonneg hlU
      fun _ _ _ => sq_nonneg _).trans hωC) ?_ (Nat.cast_nonneg _) (by linarith)
    exact_mod_cast card_le_card hlU
  -- a block that is good for all three
  have hsq : 0 < √(C₀ * U.card) := Real.sqrt_pos.2 (by nlinarith)
  obtain ⟨i, hi, e1, e2, e3⟩ := exists_average (n := 8 * Q) (by omega)
    (fun i _ => Nat.cast_nonneg _) (fun i _ => Nat.cast_nonneg _) (fun i _ => hI0 i)
    (by positivity) (by positivity) hsq hH hL hI
  have hHi : ((heavy.filter fun v => meets v i).card : ℝ) ≤ 10368 * C₀ * T ^ 2 * Q := by
    refine e1.trans (le_of_eq ?_)
    push_cast
    rw [hτ', hβ']; field_simp; norm_num
  have hLi : (Q : ℝ) * (light.filter fun v => meets v i).card ≤ U.card := by
    push_cast at e2
    have h2 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ Q)
    have h3 : (Q : ℝ) * (3 / (8 * Q) * (2 * U.card)) = 3 / 4 * U.card := by field_simp; norm_num
    linarith
  have hIi : ∫ θ in p i..p i + β, cnt θ ≤ 9 * √(C₀ * U.card) * β := by
    refine e3.trans (le_of_eq ?_)
    push_cast
    rw [hβ']; field_simp; norm_num
  refine ⟨p i, ?_, hHi, hLi, hIi⟩
  -- the block lies in `(1 / 3, 2 / 3)`
  have h1 : (i : ℝ) + 1 ≤ 8 * Q := by exact_mod_cast mem_range.1 hi
  have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  simp only [p]
  constructor <;> nlinarith

/-- **Many disjoint nested balanced separators.**  In a graph without a `K_h` minor there are, for
every set `U` of vertices and all `T, Q ≥ 1`, a set `X ⊆ U` of at most `C T² Q` vertices and `T`
separators of `U \ X` of order at most `C √|U|`.  At most `|U| / Q` vertices are in the separators and
between them, and at most three fifths of `U` are on each side together with the separators. -/
theorem exists_ordered (h : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), NoMinor h G → ∀ (U : Finset V) (T Q : ℕ),
      1 ≤ T → 1 ≤ Q → ∃ (X : Finset V) (pos : V → ℕ), X ⊆ U ∧ (X.card : ℝ) ≤ C * T ^ 2 * Q ∧
        Ordered G (↑(U \ X) : Set V) T pos ∧
        (∀ j < T, (((U \ X).filter fun v => pos v = 2 * j + 1).card : ℝ) ≤ C * √U.card) ∧
        Q * ((U \ X).filter fun v => 1 ≤ pos v ∧ pos v < 2 * T).card ≤ U.card ∧
        5 * ((U \ X).filter fun v => pos v ≠ 0).card ≤ 3 * U.card ∧
        5 * ((U \ X).filter fun v => pos v ≠ 2 * T).card ≤ 3 * U.card := by
  obtain ⟨C₀, m₀, hC₀, hm₀, H⟩ := exists_potential.{u} h
  refine ⟨10368 * C₀ + m₀, by have : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
                              linarith, ?_⟩
  intro V _ G hG U T Q hT hQ
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hm : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hTQ : (1 : ℝ) ≤ (T : ℝ) ^ 2 * Q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) hQ1
  rcases lt_or_ge U.card m₀ with hU | hU
  · refine ⟨U, fun _ => 0, subset_rfl, ?_, ⟨by simp, by simp⟩, ?_, by simp, by simp, by simp⟩
    · have h1 : (U.card : ℝ) ≤ m₀ := by exact_mod_cast hU.le
      rw [mul_assoc]
      nlinarith
    · intro j _; simp; positivity
  obtain ⟨f, ω, hω, hωC, hf, hf0, hf1⟩ := H G hG U hU
  have hn : (1 : ℝ) ≤ U.card := by exact_mod_cast hm₀.trans hU
  -- the block
  obtain ⟨β, hβ'⟩ : ∃ β : ℝ, β = 1 / (24 * Q) := ⟨_, rfl⟩
  obtain ⟨τ, hτ'⟩ : ∃ τ : ℝ, τ = β / (4 * T) := ⟨_, rfl⟩
  let a : V → ℝ := fun v => f v - ω v / 2
  let b : V → ℝ := fun v => f v + ω v / 2
  have hβ : 0 < β := by rw [hβ']; positivity
  have hτ : 0 < τ := by rw [hτ']; positivity
  have hβQ : 24 * Q * β = 1 := by rw [hβ']; field_simp
  have hτβ : 4 * T * τ = β := by rw [hτ']; field_simp
  have hτβ' : 4 * τ ≤ β := by rw [← hτβ]; nlinarith
  have hβ1 : β ≤ 1 / 24 := by nlinarith
  have hab : ∀ v, a v ≤ b v := fun v => by simp only [a, b]; linarith [hω v]
  obtain ⟨heavy, hheavy⟩ : ∃ s : Finset V, s = U.filter fun v => τ ≤ ω v := ⟨_, rfl⟩
  obtain ⟨light, hlt⟩ : ∃ s : Finset V, s = U.filter fun v => ¬ τ ≤ ω v := ⟨_, rfl⟩
  obtain ⟨q, hpi, hHi, hLi, hIi⟩ := exists_block U a b ω hω (fun v => by simp only [a, b]; ring)
    hC₀ hωC hn hT1 hQ1 hβ' hτ' hβ hτ hβQ hτβ hheavy hlt
  let meets : V → Prop := fun v => a v < q + β ∧ q < b v
  obtain ⟨θ, hθ1, hθ2, hθ3⟩ := exists_levels light a b (fun v _ => hab v) hT hβ
    (by positivity : 0 < 9 * √(C₀ * U.card)) hIi
  have hθ : ∀ i j, i < j → j < T → θ i < θ j := fun i j hij hj => by
    have := hθ2 i j hij hj
    rw [← hτ'] at this
    linarith
  let X := heavy.filter fun v => meets v
  have hXU : X ⊆ U := (filter_subset _ _).trans (hheavy ▸ filter_subset _ _)
  have hlight : ∀ v ∈ U \ X, meets v → v ∈ light := by
    intro v hv hvi
    obtain ⟨hvU, hvX⟩ := mem_sdiff.1 hv
    rw [hlt]
    refine mem_filter.2 ⟨hvU, fun h1 => hvX (mem_filter.2 ⟨?_, hvi⟩)⟩
    rw [hheavy]
    exact mem_filter.2 ⟨hvU, h1⟩
  have hlight' : ∀ v ∈ light, ω v < τ := fun v hv => by
    rw [hlt] at hv; exact not_le.1 (mem_filter.1 hv).2
  obtain ⟨pos, hord, hpos1, hpos2⟩ := exists_position (G := G) (W := (↑(U \ X) : Set V)) a b hab
    (fun u hu v hv huv => by
      have := (abs_le.1 (hf u (mem_sdiff.1 hu).1 v (mem_sdiff.1 hv).1 huv)).1
      simp only [a, b]; linarith) hθ (fun v hv i' j hij hj hi' hj' => by
      have h1 := hθ1 i' (hij.trans hj)
      have h2 := hθ2 i' j hij hj
      rw [← hτ'] at h2
      have h3 := hlight' v (hlight v hv ⟨by linarith, by linarith⟩)
      simp only [a, b] at hi' hj'
      linarith)
  have hsqrt : √(C₀ * U.card) ≤ C₀ * √U.card := by
    rw [Real.sqrt_mul (by linarith)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  -- positions other than the first and the last one
  have hpos0 : ∀ v ∈ U \ X, pos v ≠ 0 → θ 0 ≤ b v := by
    intro v hv h1
    by_contra! h2
    refine h1 ((hpos2 v hv 0 (Nat.zero_le _)).2 ⟨by simp, fun j hj _ => h2.trans_le ?_⟩)
    rcases Nat.eq_zero_or_pos j with rfl | h3
    exacts [le_rfl, (hθ 0 j h3 hj).le]
  have hposT : ∀ v ∈ U \ X, pos v ≠ 2 * T → a v ≤ θ (T - 1) := by
    intro v hv h1
    by_contra! h2
    refine h1 ((hpos2 v hv T le_rfl).2 ⟨fun j hj => lt_of_le_of_lt ?_ h2, fun j hj hj' => by omega⟩)
    rcases (Nat.le_sub_one_of_lt hj).eq_or_lt with rfl | h3
    exacts [le_rfl, (hθ j (T - 1) h3 (by omega)).le]
  have ht0 := hθ1 0 (by omega)
  have htT := hθ1 (T - 1) (by omega)
  have hbal : ∀ (c : ℝ) (s : Finset V), s ⊆ U → (∀ v ∈ s, f v ≠ c) →
      2 * U.card ≤ 5 * (U.filter fun v => f v = c).card → 5 * s.card ≤ 3 * U.card := by
    intro c s hs hsc hc
    have h1 : Disjoint s (U.filter fun v => f v = c) := by
      rw [disjoint_left]
      exact fun v hv hv' => hsc v hv (mem_filter.1 hv').2
    have h2 := card_le_card (union_subset hs (filter_subset (fun v => f v = c) U))
    rw [card_union_of_disjoint h1] at h2
    omega
  have hC₀T : (0 : ℝ) ≤ √U.card := Real.sqrt_nonneg _
  refine ⟨X, pos, hXU, ?_, hord, fun j hj => ?_, ?_, ?_, ?_⟩
  · refine hHi.trans ?_
    have : 0 ≤ (m₀ : ℝ) * ((T : ℝ) ^ 2 * Q) := by positivity
    linarith
  · have h1 : (U \ X).filter (fun v => pos v = 2 * j + 1) ⊆
        light.filter fun v => θ j ∈ Set.Icc (a v) (b v) := by
      intro v hv
      obtain ⟨hv, h2⟩ := mem_filter.1 hv
      have h3 := (hpos1 v hv j hj).1 h2
      have h4 := hθ1 j hj
      exact mem_filter.2 ⟨hlight v hv ⟨h3.1.trans_lt h4.2, h4.1.trans_le h3.2⟩, h3⟩
    have h2 : (((U \ X).filter fun v => pos v = 2 * j + 1).card : ℝ) ≤
        (light.filter fun v => θ j ∈ Set.Icc (a v) (b v)).card := by exact_mod_cast card_le_card h1
    have h3 := h2.trans (hθ3 j hj)
    nlinarith
  · have h1 : (U \ X).filter (fun v => 1 ≤ pos v ∧ pos v < 2 * T) ⊆
        light.filter fun v => meets v := by
      intro v hv
      obtain ⟨hv, h2, h3⟩ := mem_filter.1 hv
      have h4 := hpos0 v hv (by omega)
      have h5 := hposT v hv h3.ne
      have h6 : meets v := ⟨by linarith, by linarith⟩
      exact mem_filter.2 ⟨hlight v hv h6, h6⟩
    exact (Nat.mul_le_mul_left _ (card_le_card h1)).trans (by exact_mod_cast hLi)
  · refine hbal 0 _ ((filter_subset _ _).trans sdiff_subset) (fun v hv h0 => ?_) hf0
    obtain ⟨hv, h2⟩ := mem_filter.1 hv
    have h4 := hpos0 v hv h2
    have h5 : ω v / 2 = b v := by simp only [b]; linarith
    have h6 : a v ≤ 0 := by simp only [a]; linarith [hω v]
    have h7 := hlight' v (hlight v hv ⟨by linarith, by linarith⟩)
    linarith
  · refine hbal 1 _ ((filter_subset _ _).trans sdiff_subset) (fun v hv h0 => ?_) hf1
    obtain ⟨hv, h2⟩ := mem_filter.1 hv
    have h4 := hposT v hv h2
    have h5 : 1 - ω v / 2 = a v := by simp only [a]; linarith
    have h6 : 1 ≤ b v := by simp only [b]; linarith [hω v]
    have h7 := hlight' v (hlight v hv ⟨by linarith, by linarith⟩)
    linarith

end PathwidthFourBlowups
