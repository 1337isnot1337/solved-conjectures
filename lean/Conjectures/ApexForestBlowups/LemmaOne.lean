import Conjectures.ApexForestBlowups.Edges
import Conjectures.BallTouchingBlowups

/-!
# Lemma 1 for graphs without a clique minor

`lemma_one` is Lemma 1 of the written proof for all classes that exclude a clique minor. As in the written
proof the measure is replaced by a counting measure: every vertex `v` gets about `M * ν v` new neighbours of
degree one. The spreading weights and the padded partitions, which the written proof cites, are proved in
`Conjectures.PathwidthFourBlowups`.

`hasCuts_noMinor` says that the graphs without a `K_h` minor have cuts of exponent two.
-/

namespace ApexForestBlowups

open Finset
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass BallTouchingBlowups

/-- The graph `G` in which every vertex `v` has `a v` new neighbours of degree one. -/
def leafGraph {V : Type u} (G : SimpleGraph V) (a : V → ℕ) : SimpleGraph (V ⊕ Σ v, Fin (a v)) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr x => u = x.1
    | .inr x, .inl v => v = x.1
    | .inr _, .inr _ => False
  symm := ⟨by rintro (u | x) (v | y) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (u | x) h; exacts [G.loopless.irrefl u h, h]⟩

/-- New vertices of degree one do not create a `K_h` minor if `h ≥ 3`. -/
lemma noMinor_leafGraph {V : Type u} {G : SimpleGraph V} {h : ℕ} (hh : 3 ≤ h)
    (hG : ¬ IsMinor (⊤ : SimpleGraph (Fin h)) G) (a : V → ℕ) :
    ¬ IsMinor (⊤ : SimpleGraph (Fin h)) (leafGraph G a) := by
  rintro ⟨B, hB⟩
  -- a branch set with a new vertex and another vertex contains the neighbour of the new vertex
  have hleaf : ∀ i x, .inr x ∈ B i → (∃ y ∈ B i, y ≠ .inr x) → .inl x.1 ∈ B i := by
    rintro i x hx ⟨y, hy, hyx⟩
    obtain ⟨p, -, hp, q, hq, -, hpq⟩ := ((connected_iff_cut _ _).1 (hB.connected i)).2 {.inr x}
      ⟨_, hx, rfl⟩ ⟨y, hy, hyx⟩
    obtain rfl : p = .inr x := hp
    rcases q with q | q
    · obtain rfl : q = x.1 := hpq
      exact hq
    · exact hpq.elim
  -- every branch set contains an old vertex
  have hold : ∀ i, ∃ v, .inl v ∈ B i := by
    intro i
    by_contra! hc
    obtain ⟨x, hx⟩ : ∃ x, .inr x ∈ B i := by
      obtain ⟨y, hy⟩ := ((connected_iff_cut _ _).1 (hB.connected i)).1
      rcases y with y | y
      exacts [absurd hy (hc y), ⟨y, hy⟩]
    have h1 : ∀ y ∈ B i, y = .inr x := fun y hy => by
      by_contra hyx
      exact hc _ (hleaf i x hx ⟨y, hy, hyx⟩)
    have h2 : ∀ j, i ≠ j → .inl x.1 ∈ B j := fun j hij => by
      obtain ⟨p, hp, q, hq, hpq⟩ := hB.edge i j hij
      obtain rfl := h1 p hp
      rcases q with q | q
      · obtain rfl : q = x.1 := hpq
        exact hq
      · exact hpq.elim
    obtain ⟨j, hj, k, hk, hjk⟩ : ∃ j, i ≠ j ∧ ∃ k, i ≠ k ∧ j ≠ k := by
      obtain ⟨j, hj, k, hk, hjk⟩ := one_lt_card.1 (show 1 < (univ.erase i).card by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
      exact ⟨j, (ne_of_mem_erase hj).symm, k, (ne_of_mem_erase hk).symm, hjk⟩
    exact Set.disjoint_left.1 (hB.disjoint j k hjk) (h2 j hj) (h2 k hk)
  have hleaf' : ∀ i x, .inr x ∈ B i → .inl x.1 ∈ B i := fun i x hx => by
    obtain ⟨v, hv⟩ := hold i
    exact hleaf i x hx ⟨_, hv, by simp⟩
  refine hG ⟨fun i => {v | .inl v ∈ B i}, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · refine (connected_iff_cut _ _).2 ⟨hold i, ?_⟩
    rintro A ⟨p, hp, hpA⟩ ⟨q, hq, hqA⟩
    obtain ⟨c, hc, hcA, d, hd, hdA, hcd⟩ := ((connected_iff_cut _ _).1 (hB.connected i)).2
      {y | Sum.elim id Sigma.fst y ∈ A} ⟨_, hp, hpA⟩ ⟨_, hq, hqA⟩
    rcases c with c | c <;> rcases d with d | d
    · exact ⟨c, hc, hcA, d, hd, hdA, hcd⟩
    · obtain rfl : c = d.1 := hcd
      exact absurd hcA hdA
    · obtain rfl : d = c.1 := hcd
      exact absurd hcA hdA
    · exact hcd.elim
  · exact Set.disjoint_left.2 fun v h1 h2 => Set.disjoint_left.1 (hB.disjoint i j hij) h1 h2
  · obtain ⟨c, hc, d, hd, hcd⟩ := hB.edge i j hij
    have hdis := Set.disjoint_left.1 (hB.disjoint i j hij.ne)
    rcases c with c | c <;> rcases d with d | d
    · exact ⟨c, hc, d, hd, hcd⟩
    · obtain rfl : c = d.1 := hcd
      exact absurd (hleaf' j d hd) (hdis hc)
    · obtain rfl : d = c.1 := hcd
      exact absurd hd (hdis (hleaf' i c hc))
    · exact hcd.elim

lemma noMinor_mono {V : Type u} {G : SimpleGraph V} {h h' : ℕ} (hG : NoMinor h G) (hh : h ≤ h') :
    NoMinor h' G := fun H => hG (isMinor_trans
  (isMinor_of_injective (Fin.castLE hh) (Fin.castLE_injective hh) fun _ _ h =>
    (Fin.castLE_injective hh).ne h.ne) H)

lemma noMinor_induce {V : Type u} {G : SimpleGraph V} {h : ℕ} (hG : NoMinor h G) (s : Set V) :
    NoMinor h (G.induce s) := fun H => hG (isMinor_trans H
  (isMinor_of_injective Subtype.val Subtype.val_injective fun _ _ h => h))

/-- The projection of the line to `[0, 1]`. -/
noncomputable def clip (x : ℝ) : ℝ := max 0 (min 1 x)

lemma clip_mono {x y : ℝ} (h : x ≤ y) : clip x ≤ clip y := max_le_max le_rfl (min_le_min le_rfl h)

lemma clip_sub_le {x y : ℝ} (h : x ≤ y) : clip y - clip x ≤ y - x := by
  unfold clip
  rcases max_cases 0 (min 1 x) with h1 | h1 <;> rcases max_cases 0 (min 1 y) with h2 | h2 <;>
    rcases min_cases 1 x with h3 | h3 <;> rcases min_cases 1 y with h4 | h4 <;> linarith

/-- **Lemma 1** for graphs without a `K_h` minor. The interval of `v` is `[a v, b v]`. There is no bound
for the measure of a single vertex except that it is not the whole measure. -/
theorem lemma_one (h : ℕ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (V : Type u) [Fintype V] [Nonempty V]
    (G : SimpleGraph V), NoMinor h G → PropertyP G 2 A 1 (1 / 16) := by
  obtain ⟨C, m₀, hC, -, H⟩ := PathwidthFourBlowups.exists_potential.{u} (max h 3)
  refine ⟨3 * C, by linarith, fun V _ _ G hG ν hν hν1 => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ v, ν v := ⟨_, rfl⟩
  simp only [← hN, div_one] at hν1 ⊢
  have hN0 : 0 < N := (hν (Classical.arbitrary V)).trans_lt (hν1 _)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 100 * (Fintype.card V + m₀) := ⟨_, rfl⟩
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hm₀ : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  have hM0 : 0 < M := by linarith
  let l : V → ℕ := fun v => ⌊M * ν v / N⌋₊
  have hl1 : ∀ v, (l v : ℝ) ≤ M * ν v / N := fun v =>
    Nat.floor_le (div_nonneg (mul_nonneg hM0.le (hν v)) hN0.le)
  have hl2 : ∀ v, M * ν v / N ≤ l v + 1 := fun v => (Nat.lt_floor_add_one _).le
  have hsum : ∑ v, M * ν v / N = M := by
    rw [← sum_div, ← mul_sum, ← hN]; field_simp
  have hL : M - Fintype.card V ≤ ∑ v, (l v : ℝ) := by
    have := sum_le_sum fun v (_ : v ∈ univ) => hl2 v
    rw [hsum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    linarith
  let X := V ⊕ Σ v, Fin (l v)
  have hX : (Fintype.card X : ℝ) = Fintype.card V + ∑ v, (l v : ℝ) := by
    simp [X]
  obtain ⟨f, ω, hω, hωC, hf, h0, h1⟩ := H (leafGraph G l)
    (noMinor_leafGraph (le_max_right _ _) (noMinor_mono hG (le_max_left _ _)) l) univ (by
      rw [card_univ]
      have : (m₀ : ℝ) ≤ Fintype.card X := by linarith
      exact_mod_cast this)
  -- the vertices with a leaf at which `f` has the value `c`
  have hbig : ∀ c : ℝ, 2 * (univ : Finset X).card ≤ 5 * (univ.filter fun x => f x = c).card →
      1 / 16 * N ≤ ∑ v with (∃ k, f (.inr ⟨v, k⟩) = c), ν v := by
    intro c hc
    have h2 : (univ.filter fun x => f x = c).card ≤
        Fintype.card V + ∑ v with (∃ k, f (.inr ⟨v, k⟩) = c), l v := by
      have h3 : (univ.filter fun x => f x = c) ⊆ univ.image Sum.inl ∪
          (((univ.filter fun v => ∃ k, f (.inr ⟨v, k⟩) = c).sigma fun _ => univ).image Sum.inr) := by
        rintro (x | ⟨v, k⟩) hx
        · exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
        · exact mem_union_right _ (mem_image_of_mem _ (mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, k,
            (mem_filter.1 hx).2⟩, mem_univ _⟩))
      refine (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le ?_))
      refine card_image_le.trans (le_of_eq ?_)
      rw [card_sigma]
      simp
    have h3 : (2 : ℝ) * Fintype.card X ≤
        5 * (Fintype.card V + ∑ v with (∃ k, f (.inr ⟨v, k⟩) = c), (l v : ℝ)) := by
      rw [card_univ] at hc
      exact_mod_cast hc.trans (Nat.mul_le_mul_left 5 h2)
    have h4 : ∑ v with (∃ k, f (.inr ⟨v, k⟩) = c), (l v : ℝ) ≤
        M / N * ∑ v with (∃ k, f (.inr ⟨v, k⟩) = c), ν v := by
      rw [mul_sum]
      exact sum_le_sum fun v _ => (hl1 v).trans (le_of_eq (by ring))
    have h5 : M / 16 ≤ M / N * ∑ v with (∃ k, f (.inr ⟨v, k⟩) = c), ν v := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hN0] at h5
    nlinarith
  -- the weight of such a leaf
  have hex : ∀ (c : ℝ) (v : V), ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 ≤ ∑ k, ω (.inr ⟨v, k⟩) ^ 2 ∧
      ((∃ k, f (.inr ⟨v, k⟩) = c) → |f (.inl v) - c| ≤ (ω (.inl v) + r) / 2) := by
    intro c v
    by_cases hc : ∃ k, f (.inr ⟨v, k⟩) = c
    · obtain ⟨k, hk⟩ := hc
      refine ⟨ω (.inr ⟨v, k⟩), hω _, single_le_sum (f := fun k => ω (.inr ⟨v, k⟩) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ k), fun _ => ?_⟩
      have := hf (.inl v) (mem_univ _) (.inr ⟨v, k⟩) (mem_univ _) rfl
      rwa [hk] at this
    · exact ⟨0, le_rfl, by simpa using sum_nonneg fun k _ => sq_nonneg (ω (.inr ⟨v, k⟩)),
        fun h => absurd h hc⟩
  choose r hr0 hr1 hr2 using hex
  let R : V → ℝ := fun v => (ω (.inl v) + r 0 v + r 1 v) / 2
  have hR : ∀ v, 0 ≤ R v := fun v => by
    have := hω (.inl v); have := hr0 0 v; have := hr0 1 v
    simp only [R]; linarith
  let a : V → ℝ := fun v => clip (f (.inl v) - R v)
  let b : V → ℝ := fun v => clip (f (.inl v) + R v)
  have hab : ∀ v, 0 ≤ a v ∧ a v ≤ b v ∧ b v ≤ 1 := fun v =>
    ⟨le_max_left _ _, clip_mono (by linarith [hR v]), max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨a, b, hab, fun u v huv => ?_, ?_, ?_, ?_⟩
  · have h2 := abs_le.1 (hf (.inl u) (mem_univ _) (.inl v) (mem_univ _) huv)
    have h3 : ∀ v, ω (.inl v) / 2 ≤ R v := fun v => by
      have := hr0 0 v; have := hr0 1 v
      simp only [R]; linarith
    have hu := h3 u
    have hv := h3 v
    have h4 : a u ≤ b v := clip_mono (by linarith)
    have h5 : a v ≤ b u := clip_mono (by linarith)
    exact ⟨max (a u) (a v), ⟨le_max_left _ _, max_le (hab u).2.1 h5⟩, le_max_right _ _,
      max_le h4 (hab v).2.1⟩
  · simp only [Real.rpow_two]
    have h2 : ∀ v, (b v - a v) ^ 2 ≤
        3 * (ω (.inl v) ^ 2 + 2 * ∑ k, ω (.inr ⟨v, k⟩) ^ 2) := fun v => by
      have h3 : b v - a v ≤ 2 * R v := (clip_sub_le (by linarith [hR v])).trans (by linarith)
      have h4 : (b v - a v) ^ 2 ≤ (2 * R v) ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.2 (hab v).2.1) h3 2
      have h5 : 2 * R v = ω (.inl v) + r 0 v + r 1 v := by simp only [R]; ring
      rw [h5] at h4
      have := hr1 0 v
      have := hr1 1 v
      nlinarith [sq_nonneg (ω (.inl v) - r 0 v), sq_nonneg (ω (.inl v) - r 1 v),
        sq_nonneg (r 0 v - r 1 v)]
    have h3 : ∑ x : X, ω x ^ 2 = ∑ v, ω (.inl v) ^ 2 + ∑ v, ∑ k, ω (.inr ⟨v, k⟩) ^ 2 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    have h4 : 0 ≤ ∑ v, ω (.inl v) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    calc ∑ v, (b v - a v) ^ 2 ≤ ∑ v, 3 * (ω (.inl v) ^ 2 + 2 * ∑ k, ω (.inr ⟨v, k⟩) ^ 2) :=
          sum_le_sum fun v _ => h2 v
      _ = 3 * (∑ v, ω (.inl v) ^ 2 + 2 * ∑ v, ∑ k, ω (.inr ⟨v, k⟩) ^ 2) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum]
      _ ≤ 6 * C := by linarith
      _ ≤ (3 * C) ^ 2 := by nlinarith
  · refine (hbig 0 h0).trans (sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hν v)
    have h2 := abs_le.1 (hr2 0 v (mem_filter.1 hv).2)
    have h3 : a v = 0 := by
      have := hr0 1 v
      exact max_eq_left ((min_le_right _ _).trans (by simp only [R]; linarith))
    exact mem_filter.2 ⟨mem_univ _, h3.le, h3 ▸ (hab v).2.1⟩
  · refine (hbig 1 h1).trans (sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hν v)
    have h2 := abs_le.1 (hr2 1 v (mem_filter.1 hv).2)
    have h3 : 1 ≤ b v := by
      have := hr0 0 v
      exact le_max_of_le_right (le_min le_rfl (by simp only [R]; linarith))
    exact mem_filter.2 ⟨mem_univ _, (hab v).2.1.trans (hab v).2.2, h3⟩

/-- The graphs without a `K_h` minor have cuts of exponent two. -/
theorem hasCuts_noMinor (h : ℕ) :
    HasCuts (fun (V : Type u) (G : SimpleGraph V) => NoMinor h G) 2 := by
  obtain ⟨A, hA, H⟩ := lemma_one.{u} h
  exact ⟨fun V G hG s => noMinor_induce hG s, ⟨2 ^ h, one_le_pow₀ one_le_two, fun V _ G hG =>
    ncard_edgeSet_le hG⟩, A, 1, 1 / 16, hA, le_rfl, by norm_num, by norm_num, H⟩

end ApexForestBlowups
