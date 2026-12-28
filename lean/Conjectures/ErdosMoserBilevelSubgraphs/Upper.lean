import Conjectures.ErdosMoserBilevelSubgraphs.Basic
import Conjectures.ErdosMoserBilevelSubgraphs.Numerics
import Mathlib.Data.Sym.Card

/-!
# The upper bounds: counting all `m`-edge graphs (Sections 2 and 7)
-/

namespace ErdosMoserBilevelSubgraphs

open Finset Real Filter
open scoped Classical

/-- A graph in which every complete bipartite subgraph has `|A||B| ≤ θ(|A|+|B|)` has no
packing with more than `θ` times the number of vertices carrying edges. -/
theorem le_of_balanced {V : Type*} (G : SimpleGraph V) (S : Finset V) {θ : ℝ} (hθ : 0 ≤ θ)
    (hS : ∀ u v, G.Adj u v → u ∈ S)
    (hbal : ∀ A B : Finset V, Disjoint A B → A.Nonempty → B.Nonempty →
      (∀ u ∈ A, ∀ v ∈ B, G.Adj u v) → (A.card : ℝ) * B.card ≤ θ * (A.card + B.card))
    {k : ℕ} (hk : HasBilevelSize G k) : (k : ℝ) ≤ θ * S.card := by
  obtain ⟨r, P, hd, ha, hs⟩ := hk
  let U : Fin r → Finset V := fun i => (P (i, false) ∪ P (i, true)) ∩ S
  have hU : ∑ i, (U i).card ≤ S.card := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)
    · intro i _ j _ hij
      refine Disjoint.mono inter_subset_left inter_subset_left ?_
      rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      exact ⟨⟨hd _ _ (by simp [hij]), hd _ _ (by simp [hij])⟩,
        hd _ _ (by simp [hij]), hd _ _ (by simp [hij])⟩
  have hi : ∀ i, ((P (i, false)).card : ℝ) * (P (i, true)).card ≤ θ * (U i).card := by
    intro i
    rcases (P (i, false)).eq_empty_or_nonempty with h0 | h0
    · simp [h0]; positivity
    rcases (P (i, true)).eq_empty_or_nonempty with h1 | h1
    · simp [h1]; positivity
    have hAB : Disjoint (P (i, false)) (P (i, true)) := hd _ _ (by simp)
    have hsub : P (i, false) ∪ P (i, true) ⊆ S := by
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨y, hy⟩ := h1
        exact hS x y (ha i x hx y hy)
      · obtain ⟨y, hy⟩ := h0
        exact hS x y (ha i y hy x hx).symm
    have : (U i).card = (P (i, false)).card + (P (i, true)).card := by
      simp only [U, inter_eq_left.2 hsub, card_union_of_disjoint hAB]
    rw [this]
    push_cast
    exact hbal _ _ hAB h0 h1 (ha i)
  calc (k : ℝ) = ∑ i, ((P (i, false)).card : ℝ) * (P (i, true)).card := by
        rw [← hs]; push_cast; rfl
    _ ≤ ∑ i, θ * (U i).card := sum_le_sum fun i _ => hi i
    _ = θ * ∑ i, ((U i).card : ℝ) := (mul_sum _ _ _).symm
    _ ≤ θ * S.card := mul_le_mul_of_nonneg_left (by exact_mod_cast hU) hθ

/-- The proportion of `m`-subsets containing a given `s`-set is at most `(m/N)^s`. -/
theorem card_superset_le {α : Type*} [DecidableEq α] (E F : Finset α) (hF : F ⊆ E) (m : ℕ)
    (hm : m ≤ E.card) (hE : 0 < E.card) :
    (((E.powersetCard m).filter fun S => F ⊆ S).card : ℝ)
      ≤ (E.card.choose m) * ((m : ℝ) / E.card) ^ F.card := by
  set N := E.card with hN
  set s := F.card with hs
  by_cases hsm : s ≤ m
  swap
  · have : (E.powersetCard m).filter (fun S => F ⊆ S) = ∅ := by
      refine filter_eq_empty_iff.2 fun S hS hFS => hsm ?_
      exact (card_le_card hFS).trans (mem_powersetCard.1 hS).2.le
    rw [this, card_empty, Nat.cast_zero]
    positivity
  have hsN : s ≤ N := hsm.trans hm
  have h1 : ((E.powersetCard m).filter fun S => F ⊆ S).card ≤ (N - s).choose (m - s) := by
    have : ((E.powersetCard m).filter fun S => F ⊆ S).card
        ≤ ((E \ F).powersetCard (m - s)).card := by
      refine card_le_card_of_injOn (fun S => S \ F) ?_ ?_
      · intro S hS
        rw [mem_coe, mem_filter, mem_powersetCard] at hS
        rw [mem_coe, mem_powersetCard]
        exact ⟨sdiff_subset_sdiff hS.1.1 Subset.rfl,
          by rw [card_sdiff_of_subset hS.2, hS.1.2]⟩
      · intro S hS T hT hST
        rw [mem_coe, mem_filter] at hS hT
        rw [← sdiff_union_of_subset hS.2, ← sdiff_union_of_subset hT.2]
        exact congrArg (· ∪ F) hST
    rwa [card_powersetCard, card_sdiff_of_subset hF] at this
  have h2 : m.descFactorial s * N ^ s ≤ N.descFactorial s * m ^ s := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
      pow_eq_prod_const, pow_eq_prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod fun i _ => ?_
    rw [Nat.sub_mul, Nat.sub_mul, mul_comm N m]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hm) _
  have h3 : m.choose s * N ^ s ≤ N.choose s * m ^ s := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      mul_assoc, mul_assoc] at h2
    exact Nat.le_of_mul_le_mul_left h2 s.factorial_pos
  have h4 := Nat.choose_mul (n := N) (k := m) (s := s) hsm
  have h5 : (N - s).choose (m - s) * N ^ s ≤ N.choose m * m ^ s := by
    have hpos : 0 < N.choose s := Nat.choose_pos hsN
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc N.choose s * ((N - s).choose (m - s) * N ^ s)
        = N.choose m * (m.choose s * N ^ s) := by rw [← mul_assoc, ← h4, mul_assoc]
      _ ≤ N.choose m * (N.choose s * m ^ s) := Nat.mul_le_mul_left _ h3
      _ = N.choose s * (N.choose m * m ^ s) := by ring
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hE
  rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right _ h1).trans h5

/-- **The counting argument.** If every unbalanced shape is rare enough, some graph with
`m` edges on `n` vertices contains no unbalanced complete bipartite subgraph. -/
theorem exists_balanced_graph (n m : ℕ) (θ : ℝ) (hn : 2 ≤ n) (hm : m ≤ n.choose 2)
    (hshape : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ n → θ * (a + b) < (a : ℝ) * b →
      (n.choose (a + b) : ℝ) * ((m : ℝ) / n.choose 2) ^ (a * b) ≤ (1 / 4) ^ (a + b)) :
    ∃ G : SimpleGraph (Fin n), Nat.card G.edgeSet = m ∧
      ∀ A B : Finset (Fin n), Disjoint A B → A.Nonempty → B.Nonempty →
        (∀ u ∈ A, ∀ v ∈ B, G.Adj u v) → (A.card : ℝ) * B.card ≤ θ * (A.card + B.card) := by
  set E : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset with hE
  have hEc : E.card = n.choose 2 := by
    rw [hE, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hE0 : 0 < E.card := by rw [hEc]; exact Nat.choose_pos hn
  set q : ℝ := (m : ℝ) / n.choose 2 with hq
  have hq0 : 0 ≤ q := by positivity
  let cross : Finset (Fin n) → Finset (Fin n) → Finset (Sym2 (Fin n)) :=
    fun A B => (A ×ˢ B).image fun x => s(x.1, x.2)
  have hcross : ∀ A B : Finset (Fin n), Disjoint A B →
      (cross A B).card = A.card * B.card ∧ cross A B ⊆ E := by
    intro A B hAB
    refine ⟨?_, ?_⟩
    · rw [card_image_of_injOn, card_product]
      rintro ⟨a, b⟩ hx ⟨c, d⟩ hy hxy
      rw [mem_coe, mem_product] at hx hy
      rcases Sym2.eq_iff.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp at h1 h2; rw [h1, h2]
      · dsimp at h1
        exact absurd hy.2 (Finset.disjoint_left.1 hAB (h1 ▸ hx.1))
    · intro e he
      obtain ⟨⟨a, b⟩, hx, rfl⟩ := mem_image.1 he
      rw [mem_product] at hx
      rw [hE, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact fun h => Finset.disjoint_left.1 hAB hx.1 (h ▸ hx.2)
  let bad : Finset (Fin n) → Finset (Fin n) → Prop :=
    fun T A => 1 ≤ A.card ∧ 1 ≤ (T \ A).card ∧ θ * (A.card + (T \ A).card)
      < (A.card : ℝ) * (T \ A).card
  have hgood : ∃ S ∈ E.powersetCard m, ∀ T : Finset (Fin n), ∀ A ∈ T.powerset, bad T A →
      ¬ cross A (T \ A) ⊆ S := by
    by_contra hcon
    push Not at hcon
    have hcount : ((E.powersetCard m).card : ℝ)
        ≤ ∑ T : Finset (Fin n), ∑ A ∈ T.powerset,
          if bad T A then
            (((E.powersetCard m).filter fun S => cross A (T \ A) ⊆ S).card : ℝ) else 0 := by
      have h1 : ∀ S ∈ E.powersetCard m, (1 : ℝ) ≤ ∑ T : Finset (Fin n), ∑ A ∈ T.powerset,
          if bad T A ∧ cross A (T \ A) ⊆ S then (1 : ℝ) else 0 := by
        intro S hS
        obtain ⟨T, A, hA, hb, hc⟩ := hcon S hS
        refine le_trans ?_ (single_le_sum (fun T' _ => sum_nonneg fun _ _ => by
          split_ifs <;> norm_num) (mem_univ T))
        refine le_trans ?_ (single_le_sum (fun _ _ => by split_ifs <;> norm_num) hA)
        rw [ite_eq_left ⟨hb, hc⟩]
      have h2 := sum_le_sum h1
      rw [sum_const, nsmul_eq_mul, mul_one, sum_comm] at h2
      refine h2.trans (le_of_eq (sum_congr rfl fun T _ => ?_))
      rw [sum_comm]
      refine sum_congr rfl fun A _ => ?_
      by_cases hb : bad T A
      · simp only [hb, true_and, ite_true, sum_boole]
      · simp [hb]
    have hterm : ∀ T : Finset (Fin n), ∀ A ∈ T.powerset,
        (if bad T A then
            (((E.powersetCard m).filter fun S => cross A (T \ A) ⊆ S).card : ℝ) else 0)
          ≤ if 2 ≤ T.card then
              ((E.powersetCard m).card : ℝ) * ((1 / 4) ^ T.card / n.choose T.card) else 0 := by
      intro T A hA
      rw [mem_powerset] at hA
      have hcard : (T \ A).card + A.card = T.card := card_sdiff_add_card_eq_card hA
      have hTn : T.card ≤ n := (card_le_univ T).trans_eq (Fintype.card_fin n)
      have hCpos : (0 : ℝ) < n.choose T.card := by exact_mod_cast Nat.choose_pos hTn
      split_ifs with hb h2 h2
      swap
      · exact absurd (by have := hb.1; have := hb.2.1; omega) h2
      swap
      · positivity
      · have hd : Disjoint A (T \ A) := disjoint_sdiff
        obtain ⟨hc, hsub⟩ := hcross A (T \ A) hd
        have h1 := card_superset_le E (cross A (T \ A)) hsub m (hEc ▸ hm) hE0
        rw [hc, hEc, ← hq] at h1
        rw [card_powersetCard, hEc]
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        rw [le_div_iff₀ hCpos, mul_comm]
        have e : A.card + (T \ A).card = T.card := by omega
        have := hshape A.card (T \ A).card hb.1 hb.2.1 (by omega) hb.2.2
        rwa [e] at this
      · exact le_rfl
    have hsum : ∑ T : Finset (Fin n), ∑ A ∈ T.powerset,
        (if 2 ≤ T.card then
          ((E.powersetCard m).card : ℝ) * ((1 / 4) ^ T.card / n.choose T.card) else 0)
        ≤ ((E.powersetCard m).card : ℝ) * (1 / 2) := by
      have h1 : ∀ T : Finset (Fin n), ∑ _A ∈ T.powerset,
          (if 2 ≤ T.card then
            ((E.powersetCard m).card : ℝ) * ((1 / 4) ^ T.card / n.choose T.card) else 0)
          = (fun k => (2 : ℝ) ^ k * if 2 ≤ k then
            ((E.powersetCard m).card : ℝ) * ((1 / 4) ^ k / n.choose k) else 0) T.card := by
        intro T
        rw [sum_const, card_powerset, nsmul_eq_mul]
        push_cast
        rfl
      rw [sum_congr rfl fun T _ => h1 T, ← powerset_univ,
        sum_powerset_apply_card (fun k => (2 : ℝ) ^ k * if 2 ≤ k then
          ((E.powersetCard m).card : ℝ) * ((1 / 4) ^ k / n.choose k) else 0), card_univ,
        Fintype.card_fin]
      have h2 : ∀ k ∈ range (n + 1), n.choose k • ((2 : ℝ) ^ k * if 2 ≤ k then
            ((E.powersetCard m).card : ℝ) * ((1 / 4) ^ k / n.choose k) else 0)
          = ((E.powersetCard m).card : ℝ) * if 2 ≤ k then (1 / 2) ^ k else 0 := by
        intro k hk
        have hC : (n.choose k : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk))).ne'
        split_ifs
        · have e : (2 : ℝ) ^ k * (1 / 4) ^ k = (1 / 2) ^ k := by
            rw [← mul_pow]; norm_num
          rw [nsmul_eq_mul, ← e]
          field_simp
        · simp
      rw [sum_congr rfl h2, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h3 : ∀ N : ℕ, ∑ k ∈ range (N + 2), (if 2 ≤ k then (1 / 2 : ℝ) ^ k else 0)
          = 1 / 2 - (1 / 2) ^ (N + 1) := by
        intro N
        induction N with
        | zero => simp [sum_range_succ]
        | succ N ih =>
          rw [sum_range_succ, ih, ite_eq_left (by omega)]
          ring
      have e : n + 1 = (n - 1) + 2 := by omega
      rw [e, h3]
      have : (0 : ℝ) ≤ (1 / 2) ^ (n - 1 + 1) := by positivity
      linarith
    have hpos : (0 : ℝ) < (E.powersetCard m).card := by
      rw [card_powersetCard]
      exact_mod_cast Nat.choose_pos (hEc ▸ hm)
    have := hcount.trans ((sum_le_sum fun T _ => sum_le_sum (hterm T)).trans hsum)
    linarith
  obtain ⟨S, hS, hav⟩ := hgood
  rw [mem_powersetCard] at hS
  refine ⟨SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n))), ?_, ?_⟩
  · have : (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).edgeSet = (S : Set _) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
      intro e he hd
      have h1 := hS.1 he
      rw [hE, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_top] at h1
      exact h1 hd
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset, hS.2]
  · intro A B hAB hA hB hadj
    by_contra hcon
    push Not at hcon
    have hTA : (A ∪ B) \ A = B := union_sdiff_cancel_left hAB
    refine hav (A ∪ B) A (mem_powerset.2 subset_union_left) ?_ ?_
    · simp only [bad, hTA]
      exact ⟨hA.card_pos, hB.card_pos, hcon⟩
    · rw [hTA]
      intro e he
      obtain ⟨⟨a, b⟩, hx, rfl⟩ := mem_image.1 he
      rw [mem_product] at hx
      have := hadj a hx.1 b hx.2
      rw [SimpleGraph.fromEdgeSet_adj] at this
      exact this.1

/-! ### Section 2: the sharp upper bound for arbitrary order -/

theorem choose_le_exp_mul_div (n k : ℕ) (hk : 0 < k) :
    (n.choose k : ℝ) ≤ (exp 1 * n / k) ^ k := by
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have h2 := pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ hf] at h2
  refine h1.trans ?_
  rw [div_le_iff₀ hf, div_pow, mul_pow, ← exp_nat_mul, mul_one, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) k)
  linarith

set_option maxHeartbeats 600000 in
-- the explicit choice of `n` and the union-bound estimate
/-- For all large `m` some graph with `m` edges has no packing with more than
`cX(h - log h + C)` edges, `X = √m`, `h = log X`. -/
theorem upper_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Nat.card G.edgeSet = m ∧
      ∀ k : ℕ, HasBilevelSize G k →
        (k : ℝ) ≤ cst * √m * (log √m - log (log √m) + C) := by
  set K := log 7 + log (4 * exp 1) with hK
  have hK0 : 0 < K := by
    have h1 : 0 < log 7 := log_pos (by norm_num)
    have h2 : 0 ≤ log (4 * exp 1) := by
      have := exp_one_gt_d9
      exact log_nonneg (by linarith)
    positivity
  refine ⟨K + 1, by linarith, ?_⟩
  have hX : Tendsto (fun m : ℕ => √(m : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ h : ℝ in atTop, 1 ≤ h ∧ h + K ≤ exp h := by
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop K,
      eventually_pow_le_exp 2 1] with h h1 h2 h3
    exact ⟨h1, by rw [pow_one] at h3; linarith⟩
  filter_upwards [(tendsto_log_atTop.comp hX).eventually hev,
    hX.eventually_ge_atTop 1, eventually_ge_atTop 1] with m hm hX1 hm1
  simp only [Function.comp] at hm
  set X := √(m : ℝ) with hXdef
  set h := log X with hh
  have hX0 : 0 < X := lt_of_lt_of_le one_pos hX1
  have hXh : exp h = X := exp_log hX0
  have hX2 : X ^ 2 = m := sq_sqrt (Nat.cast_nonneg m)
  have he := exp_one_gt_d9
  have he' := exp_one_lt_d9
  have hs2 : 1.4 ≤ √2 ∧ √2 ≤ 1.5 := by
    constructor
    · rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
    · rw [sqrt_le_left (by norm_num)]; norm_num
  set n := ⌈√2 * exp 1 * X⌉₊ + 1 with hn
  have hnlow : √2 * exp 1 * X + 1 ≤ (n : ℝ) := by
    rw [hn]; push_cast
    linarith [Nat.le_ceil (√2 * exp 1 * X)]
  have hnup : (n : ℝ) ≤ √2 * exp 1 * X + 2 := by
    rw [hn]; push_cast
    have := Nat.ceil_lt_add_one (a := √2 * exp 1 * X) (by positivity)
    linarith
  have h3 : 3.8 ≤ √2 * exp 1 := by
    have := mul_le_mul hs2.1 he.le (by norm_num) (sqrt_nonneg 2)
    linarith
  have h41 : √2 * exp 1 ≤ 4.1 := by
    have := mul_le_mul hs2.2 he'.le (exp_pos 1).le (by norm_num)
    linarith
  have h38 : 3.8 * X ≤ √2 * exp 1 * X := mul_le_mul_of_nonneg_right h3 hX0.le
  have hn3 : (4 : ℝ) ≤ n := by linarith
  have hn2 : 2 ≤ n := by
    have : (4 : ℕ) ≤ n := by exact_mod_cast hn3
    omega
  have hn0 : (0 : ℝ) < n := by linarith
  have hch : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have hbig : exp 1 ^ 2 * m ≤ (n.choose 2 : ℝ) := by
    have h1 : (√2 * exp 1 * X) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : (√2 * exp 1 * X) ^ 2 = 2 * (exp 1 ^ 2 * m) := by
      rw [mul_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hX2]; ring
    rw [hch]
    nlinarith
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hC0 : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn2
  have hmC : m ≤ n.choose 2 := by
    have h1 : (1 : ℝ) ≤ exp 1 ^ 2 := one_le_pow₀ (by linarith)
    have : (m : ℝ) ≤ n.choose 2 :=
      le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h1) hbig
    exact_mod_cast this
  have hq : (m : ℝ) / n.choose 2 ≤ exp (-2) := by
    have e : exp (-2) = (exp 1 ^ 2)⁻¹ := by
      rw [← exp_nat_mul, ← Real.exp_neg]; norm_num
    rw [e, div_le_iff₀ hC0, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact hbig
  set w := log n - log (log n) + log (4 * exp 1) with hw
  have hlogn : h ≤ log n := by
    refine log_le_log hX0 ?_
    linarith
  have hlogn0 : 0 < log n := lt_of_lt_of_le (lt_of_lt_of_le one_pos hm.1) hlogn
  have hlog4e : 0 ≤ log (4 * exp 1) := log_nonneg (by linarith)
  have hll : log (log n) ≤ log n / 2 := by
    have h1 := log_le_sub_one_of_pos (x := log n / 2) (by positivity)
    rw [log_div hlogn0.ne' (by norm_num)] at h1
    have h2 := log_two_lt_d9
    linarith
  have hw0 : 0 ≤ w := by rw [hw]; linarith
  have h2w : log n ≤ 2 * w := by rw [hw]; linarith
  obtain ⟨G, hG, hbal⟩ := exists_balanced_graph n m (w / 2) hn2 hmC (by
    intro a b ha hb hab hbad
    set k := a + b with hk
    have hk0 : 0 < k := by omega
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    have hcast : (a : ℝ) + b = k := by rw [hk]; push_cast; ring
    rw [hcast] at hbad
    have h4ab : 4 * ((a : ℝ) * b) ≤ (k : ℝ) ^ 2 := by
      rw [← hcast]; nlinarith [sq_nonneg ((a : ℝ) - b)]
    have hk2w : 2 * w < k := by
      have : (2 * w) * k < (k : ℝ) * k := by nlinarith
      exact lt_of_mul_lt_mul_right this hkR.le
    have hklog : log n ≤ k := by linarith
    have h1 : ((m : ℝ) / n.choose 2) ^ (a * b) ≤ exp (-w) ^ k := by
      refine (pow_le_pow_left₀ (by positivity) hq _).trans ?_
      rw [← exp_nat_mul, ← exp_nat_mul]
      refine exp_le_exp.2 ?_
      push_cast
      have := mul_le_mul_of_nonneg_left hbad.le (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith
    have h2 := choose_le_exp_mul_div n k hk0
    have h5 : exp 1 * n / k * exp (-w) ≤ 1 / 4 := by
      have e : exp (-w) = log n / (4 * exp 1 * n) := by
        have e1 : -w = log (log n) - log n - log (4 * exp 1) := by rw [hw]; ring
        rw [e1, exp_sub, exp_sub, exp_log hlogn0, exp_log hn0, exp_log (by positivity)]
        field_simp
      rw [e]
      have e2 : exp 1 * n / k * (log n / (4 * exp 1 * n)) = log n / k / 4 := by field_simp
      rw [e2]
      have : log n / k ≤ 1 := by rw [div_le_one hkR]; exact hklog
      linarith
    refine (mul_le_mul h2 h1 (by positivity) (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h5 _)
  refine ⟨n, G, hG, fun k hk => ?_⟩
  have h1 := le_of_balanced G univ (θ := w / 2) (by positivity) (fun _ _ _ => mem_univ _)
    hbal hk
  rw [card_univ, Fintype.card_fin] at h1
  have hwup : w ≤ h - log h + K := by
    have h2 : log n ≤ h + log 7 := by
      have : log n ≤ log (7 * X) := by
        refine log_le_log hn0 ?_
        have := mul_le_mul_of_nonneg_right h41 hX0.le
        linarith only [this, hnup, hX1]
      rw [log_mul (by norm_num) hX0.ne'] at this
      have e : log X = h := rfl
      linarith
    have h3 : log h ≤ log (log n) := log_le_log (lt_of_lt_of_le one_pos hm.1) hlogn
    rw [hw, hK]
    linarith
  have hwup0 : 0 ≤ h - log h + K := hw0.trans hwup
  have hlogh : 0 ≤ log h := log_nonneg hm.1
  have h2 : w / 2 * n ≤ (h - log h + K) / 2 * (√2 * exp 1 * X + 2) :=
    mul_le_mul (by linarith) hnup hn0.le (by positivity)
  have h4 : (h - log h + K) / 2 * (√2 * exp 1 * X + 2)
      = cst * X * (h - log h + K) + (h - log h + K) := by
    have e : √2 * exp 1 / 2 = cst := by
      unfold cst
      have h22 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
      have : (√2 : ℝ) ≠ 0 := by positivity
      field_simp
      linear_combination h22
    rw [← e]; ring
  have h5 : h - log h + K ≤ cst * X := by
    have h6 : h + K ≤ X := by rw [← hXh]; exact hm.2
    have h7 := le_mul_of_one_le_left hX0.le cst_bounds.1
    linarith only [h6, h7, hlogh]
  have e : cst * X * (h - log h + (K + 1)) = cst * X * (h - log h + K) + cst * X := by ring
  linarith only [e, h1, h2, h4, h5]

end ErdosMoserBilevelSubgraphs
