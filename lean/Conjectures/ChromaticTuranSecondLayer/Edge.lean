import Conjectures.ChromaticTuranSecondLayer.Extremal
import Conjectures.ChromaticTuranSecondLayer.Realize
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# The edge theorem

For `1 ≤ k`, `4 * k ≤ 3 * r` and large `n` the maximum number of edges is
`t_r(n + k) - k * n + k - choose k 2 - max 0 (max (4 * k - 2 * r) (16 * k - 10 * r))`.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset

section Convex

/-- The smallest sum of squares of `r` integers with sum `m`. -/
def minSq (r m : ℕ) : ℤ := (2 * (m / r : ℕ) + 1) * m - r * ((m / r : ℕ) * ((m / r : ℕ) + 1))

variable {ι : Type*} {A : Finset ι} {x : ι → ℤ} {r m : ℕ}

lemma sq_ge_line (q x : ℤ) : (2 * q + 1) * x - q * (q + 1) ≤ x ^ 2 := by
  rcases le_or_gt x q with h | h
  · nlinarith
  · nlinarith [show q + 1 ≤ x by omega]

lemma minSq_le (hA : #A = r) (hx : ∑ i ∈ A, x i = m) : minSq r m ≤ ∑ i ∈ A, x i ^ 2 := by
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => sq_ge_line (m / r : ℕ) (x i))
  rw [sum_sub_distrib, ← mul_sum, hx, sum_const, hA, nsmul_eq_mul]; rfl

lemma minSq_eq (hA : #A = r) (hx : ∑ i ∈ A, x i = m) {q : ℤ} (hq : ∀ i ∈ A, x i = q ∨ x i = q + 1) :
    ∑ i ∈ A, x i ^ 2 = minSq r m := by
  refine le_antisymm ?_ (minSq_le hA hx)
  have h1 : ∑ i ∈ A, x i ^ 2 = (2 * q + 1) * m - r * (q * (q + 1)) := by
    rw [← hx, ← hA, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by rcases hq i hi with h | h <;> rw [h] <;> ring
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0
    rw [card_eq_zero.1 hA] at hx ⊢
    simp at hx ⊢
    simp [minSq, ← hx]
  have h2 := Nat.div_add_mod m r
  have h3 := Nat.mod_lt m h0
  rw [h1, minSq]
  obtain ⟨d, hd⟩ : ∃ d, m / r = d := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, m % r = s := ⟨_, rfl⟩
  rw [hd, hs] at h2
  rw [hs] at h3
  rw [hd, ← h2]
  push_cast
  have h4 : (s : ℤ) < r := by exact_mod_cast h3
  have h5 : (0 : ℤ) ≤ s := by positivity
  rcases lt_trichotomy q d with h | h | h
  · nlinarith [mul_nonneg (show (0 : ℤ) ≤ d - q by omega) (show (0 : ℤ) ≤ r * (d - q - 1) + 2 * s by
      have := mul_nonneg (show (0 : ℤ) ≤ r by positivity) (show (0 : ℤ) ≤ d - q - 1 by omega)
      linarith)]
  · subst h; linarith
  · nlinarith [mul_nonneg (show (0 : ℤ) ≤ q - d by omega) (show (0 : ℤ) ≤ r * (q - d + 1) - 2 * s by
      have := mul_nonneg (show (0 : ℤ) ≤ r by positivity) (show (0 : ℤ) ≤ q - d - 1 by omega)
      linarith)]

lemma two_turan {r m : ℕ} (hr : 0 < r) :
    2 * (SimpleGraph.turanNumber m r : ℤ) = (m : ℤ) ^ 2 - minSq r m := by
  rw [SimpleGraph.turanNumber_eq, minSq]
  obtain ⟨d, hd⟩ : ∃ d, m / r = d := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, m % r = s := ⟨_, rfl⟩
  have h2 := Nat.div_add_mod m r
  rw [hd, hs] at h2
  rw [hd, hs]
  obtain ⟨a, rfl⟩ : ∃ a, r = a + 1 := ⟨r - 1, by omega⟩
  have h1 : (m ^ 2 - s ^ 2) * (a + 1 - 1) = (d * (a * (a + 1)) * d + 2 * (d * s * a)) * (a + 1) := by
    rw [← h2, Nat.sq_sub_sq]
    have : (a + 1) * d + s - s = (a + 1) * d := by omega
    rw [this, Nat.add_sub_cancel]; ring
  obtain ⟨u, hu⟩ := (Nat.even_mul_succ_self a).two_dvd
  have h3 : (m ^ 2 - s ^ 2) * (a + 1 - 1) / (2 * (a + 1)) = d * u * d + d * s * a := by
    rw [h1, hu, show (d * (2 * u) * d + 2 * (d * s * a)) * (a + 1)
      = (d * u * d + d * s * a) * (2 * (a + 1)) by ring]
    exact Nat.mul_div_cancel _ (by omega)
  have h4 : 2 * ((s.choose 2 : ℕ) : ℤ) = s * (s - 1) := by
    rw [Nat.choose_two_right]
    obtain ⟨v, hv⟩ := (Nat.even_mul_pred_self s).two_dvd
    rw [hv, Nat.mul_div_cancel_left _ (by omega)]
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hv; subst hv; simp
    · have h5 : ((s * (s - 1) : ℕ) : ℤ) = 2 * v := by rw [hv]; push_cast; ring
      rw [Nat.cast_mul, Nat.cast_sub h] at h5
      push_cast at h5; linarith
  have h5 : ((a * (a + 1) : ℕ) : ℤ) = 2 * u := by rw [hu]; push_cast; ring
  push_cast at h5
  rw [h3, Nat.cast_add, mul_add, h4, ← h2]
  push_cast
  linear_combination (-(d : ℤ) ^ 2) * h5

/-- The cost of a path with `c` edges in the edge problem, up to a linear term. -/
def pathCost (c : ℕ) : ℤ := (c : ℤ) ^ 2 + if c = 0 then 0 else 1

/-- The correction term. -/
def excess (r k : ℕ) : ℤ := max 0 (max (4 * k - 2 * r) (16 * k - 10 * r))

lemma pathCost_ge (c : ℕ) : 2 * (c : ℤ) ≤ pathCost c ∧ 3 * (c : ℤ) - 1 ≤ pathCost c ∧
    5 * (c : ℤ) - 5 ≤ pathCost c := by
  unfold pathCost
  rcases Nat.eq_zero_or_pos c with h | h
  · subst h; simp
  · rw [ite_eq_right (by omega)]
    have h1 := sq_ge_line 1 c
    have h2 := sq_ge_line 2 c
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg ((c : ℤ) - 1)]

lemma sum_pathCost_ge {k : ℕ} {c : ι → ℕ} (hA : #A + k = r) (hc : ∑ b ∈ A, c b = k) :
    4 * (k : ℤ) + excess r k ≤ 2 * ∑ b ∈ A, pathCost (c b) := by
  have h1 : ∑ b ∈ A, (c b : ℤ) = k := by exact_mod_cast hc
  have h2 : (#A : ℤ) = r - k := by omega
  have a1 := sum_le_sum fun b (_ : b ∈ A) => (pathCost_ge (c b)).1
  have a2 := sum_le_sum fun b (_ : b ∈ A) => (pathCost_ge (c b)).2.1
  have a3 := sum_le_sum fun b (_ : b ∈ A) => (pathCost_ge (c b)).2.2
  rw [← mul_sum, h1] at a1
  rw [sum_sub_distrib, ← mul_sum, h1, sum_const, nsmul_eq_mul, h2] at a2 a3
  unfold excess
  omega

lemma sum_pathCost_len {r k : ℕ} (hk : 1 ≤ k) (h : 4 * k ≤ 3 * r) :
    2 * ∑ b, pathCost (len r k b) ≤ 4 * (k : ℤ) + excess r k := by
  have h1 : ∑ b, (len r k b : ℤ) = k := by exact_mod_cast len_sum (r := r) (k := k) (by omega)
  have h2 : ((r - k : ℕ) : ℤ) = r - k := by omega
  have key : ∀ a b : ℤ, (∀ c : Fin (r - k), pathCost (len r k c) = a * len r k c + b) →
      ∑ c, pathCost (len r k c) = a * k + b * (r - k) := by
    intro a b h3
    rw [sum_congr rfl fun c _ => h3 c, sum_add_distrib, ← mul_sum, h1, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, h2]; ring
  have hq : k / (r - k) ≤ 3 := Nat.div_le_of_le_mul (by omega)
  have hl := fun b => len_le h b
  have hcase : ∀ b : Fin (r - k), len r k b = k / (r - k) ∨ len r k b = k / (r - k) + 1 := len_cases
  have hcast : (∑ c, pathCost (len r k c) = 2 * k + 0 * (r - k)) ∨
      (∑ c, pathCost (len r k c) = 3 * k + (-1) * (r - k)) ∨
      (∑ c, pathCost (len r k c) = 5 * k + (-5) * (r - k)) := by
    interval_cases hqk : k / (r - k)
    · refine Or.inl (key _ _ fun b => ?_)
      rcases hcase b with h4 | h4 <;> rw [h4] <;> simp [pathCost]
    · refine Or.inr (Or.inl (key _ _ fun b => ?_))
      rcases hcase b with h4 | h4 <;> rw [h4] <;> simp [pathCost]
    · refine Or.inr (Or.inr (key _ _ fun b => ?_))
      rcases hcase b with h4 | h4 <;> rw [h4] <;> simp [pathCost]
    · refine Or.inr (Or.inr (key _ _ fun b => ?_))
      rcases hcase b with h4 | h4
      · rw [h4]; simp [pathCost]
      · have := hl b; omega
  unfold excess
  rcases hcast with h4 | h4 | h4 <;> rw [h4] <;> omega

end Convex

section Upper

open scoped Classical

variable {P R : Type*} [Fintype P] [Fintype R] {T : SimpleGraph P} {root : R → P}
  {S : R → Finset (Sym2 P)}

/-- **The upper bound for the number of edges of a saturated rule graph.** -/
theorem rule_edges_le (h : RuleSys T root S) :
    2 * (edges (ruleGraph T root S) : ℤ) ≤ ((Fintype.card R + #T.edgeFinset : ℕ) : ℤ) ^ 2
      - minSq (Fintype.card P) (Fintype.card R + 2 * #T.edgeFinset) + 3 * #T.edgeFinset
      - 2 * excess (Fintype.card P) #T.edgeFinset := by
  obtain ⟨p⟩ := exists_picks h
  have h1 := cost_bound h p 1
  have h2 := p.slack_nonneg h zero_le_one le_rfl
  have h3 := nonadj_rule (root := root) h.acyclic h.sub 1 1
  have h4 : (Sum.elim (fun _ => 1) fun _ => 1 : R ⊕ T.edgeSet → ℝ) = fun _ => 1 := by
    funext x; cases x <;> rfl
  rw [h4, nonadj_one, Fintype.card_sum, ← SimpleGraph.edgeFinset_card] at h3
  have h5 : ∑ i, (size root i : ℝ) ^ 2 + 2 * ∑ i, (size root i : ℝ) * #(inc T i)
      + ∑ i, (#(inc T i) : ℝ) ^ 2 = ∑ i, ((size root i : ℝ) + #(inc T i)) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h6 : ∀ C ∈ comps T, 2 * treeCost 1 (#C - 1) = ((2 * (2 * pathCost (#C - 1)) : ℤ) : ℝ) := by
    intro C _
    unfold treeCost pathCost; push_cast; split_ifs <;> ring
  rw [mul_sum, sum_congr rfl h6, ← Int.cast_sum, ← mul_sum, ← mul_sum] at h1
  have h7 := sum_pathCost_ge (A := comps T) (r := Fintype.card P) (card_comps h.acyclic)
    (sum_size_comps h.acyclic)
  have h8 : ((2 * (4 * (#T.edgeFinset : ℤ) + excess (Fintype.card P) #T.edgeFinset) : ℤ) : ℝ)
      ≤ ((2 * (2 * ∑ C ∈ comps T, pathCost (#C - 1)) : ℤ) : ℝ) := by
    exact_mod_cast mul_le_mul_of_nonneg_left h7 (by norm_num)
  have h9 := minSq_le (A := (univ : Finset P)) (r := Fintype.card P)
    (m := Fintype.card R + 2 * #T.edgeFinset) (x := fun i => ((size root i + #(inc T i) : ℕ) : ℤ))
    (by simp) (by
      rw [← Nat.cast_sum, sum_add_distrib, sum_size, sum_inc])
  have h10 : ((minSq (Fintype.card P) (Fintype.card R + 2 * #T.edgeFinset) : ℤ) : ℝ)
      ≤ ∑ i, ((size root i : ℝ) + #(inc T i)) ^ 2 := by
    have := (Int.cast_le (R := ℝ)).2 h9
    push_cast at this ⊢
    exact this
  rw [← Int.cast_le (R := ℝ)]
  push_cast at h1 h3 h8 ⊢
  linarith

end Upper

section Lower

variable {r k : ℕ}

lemma card_parts {c : ℕ} (hc : c ≤ 3) : #(parts c) = c + 1 := by interval_cases c <;> rfl

lemma sum_dg {c : ℕ} (hc : c ≤ 3) : ∑ i ∈ parts c, dg c i = 2 * c := by
  interval_cases c <;> decide

lemma blockGain_eq (c : ℕ) :
    (blockMiss c : ℤ) - 2 * blockGain c = 4 * pathCost c - 12 * c + ∑ i ∈ parts c, (dg c i : ℤ) ^ 2 := by
  unfold blockMiss blockGain pathCost
  split_ifs with h
  · subst h; ring
  · ring

/-- The number of edges of a blown-up join of path blocks. -/
theorem join_edges {ι : Type*} [Fintype ι] {c : ι → ℕ} (hc : ∀ b, c b ≤ 3) (n : ι → Fin 4 → ℕ) {N K : ℕ}
    (hN : Fintype.card (Σ x, Fin (joinWeight c n x)) = N) (hK : ∑ b, c b = K) :
    2 * (edges (blow (joinGraph c) (joinWeight c n)) : ℤ) = (N : ℤ) ^ 2
      - ∑ b, ∑ i ∈ parts (c b), ((fullSize c n b i : ℤ) + dg (c b) i) ^ 2
      - 4 * ∑ b, pathCost (c b) + 11 * K := by
  have h1 := nonadj_blow_join hc n 1 1
  have h2 : (fun a : Σ x, Fin (joinWeight c n x) => cellWt 0 (fun _ => (1 : ℝ)) 1 1 a.1.2.1)
      = fun _ => 1 := by
    funext ⟨⟨b, x, hx⟩, j⟩
    rcases x with y | e <;> simp [cellWt]
  rw [h2, nonadj_one, hN] at h1
  have h3 : ∑ b, ∑ i ∈ parts (c b), ((fullSize c n b i : ℤ) + dg (c b) i) ^ 2
      = ∑ b, ∑ i ∈ parts (c b), (fullSize c n b i : ℤ) ^ 2
        + 2 * ∑ b, ∑ i ∈ parts (c b), (fullSize c n b i : ℤ) * dg (c b) i
        + ∑ b, ∑ i ∈ parts (c b), (dg (c b) i : ℤ) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h4 := sum_congr rfl fun b (_ : b ∈ (univ : Finset ι)) => blockGain_eq (c b)
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← Nat.cast_sum, hK] at h4
  have h5 : ∑ b, (c b : ℝ) = K := by rw [← hK]; push_cast; rfl
  rw [h5] at h1
  have h6 : (N : ℤ) ^ 2 - 2 * (edges (blow (joinGraph c) (joinWeight c n)) : ℤ)
      = ∑ b, ∑ i ∈ parts (c b), (fullSize c n b i : ℤ) ^ 2 + ∑ b, blockMiss (c b)
        + 2 * (∑ b, ∑ i ∈ parts (c b), (fullSize c n b i : ℤ) * dg (c b) i - ∑ b, blockGain (c b))
        + K := by
    rw [← Int.cast_inj (α := ℝ)]
    push_cast
    linarith
  linarith

lemma dg_stage {c : ℕ} (hc : c ≤ 3) {i : Fin 4} (hi : i.val ≤ c) :
    (stage c i = 0 ↔ dg c i = 0) ∧ (6 ≤ stage c i ∧ stage c i ≠ 5 ↔ dg c i = 2) ∧ dg c i ≤ 2 := by
  have h1 : ∀ c ≤ 3, ∀ i : Fin 4, i.val ≤ c → (stage c i = 0 ↔ dg c i = 0) ∧
      (6 ≤ stage c i ∧ stage c i ≠ 5 ↔ dg c i = 2) ∧ dg c i ≤ 2 := by
    intro c hc; interval_cases c <;> decide
  exact h1 c hc i hi

/-- Parts missed by fewer exceptional vertices are enlarged first. -/
lemma extra_dg {m : ℕ} {c : Fin m → ℕ} (hc : ∀ b, c b ≤ 3) {s : ℕ} {b b' : Fin m} {i i' : Fin 4}
    (hi : i ∈ parts (c b)) (hi' : i' ∈ parts (c b')) (h : dg (c b) i < dg (c b') i')
    (h1 : extra c s b' i' = 1) : extra c s b i = 1 := by
  refine extra_mono (key_lt ?_) h1
  obtain ⟨a1, a2, a3⟩ := dg_stage (hc b) (mem_parts.1 hi)
  obtain ⟨b1, b2, b3⟩ := dg_stage (hc b') (mem_parts.1 hi')
  have h2 : ∀ c ≤ 3, ∀ i : Fin 4, i.val ≤ c → dg c i = 1 → 1 ≤ stage c i ∧ stage c i ≤ 5 := by
    intro c hc; interval_cases c <;> decide
  have h3 := h2 (c b) (hc b) i (mem_parts.1 hi)
  have h4 := h2 (c b') (hc b') i' (mem_parts.1 hi')
  rcases Nat.lt_or_ge 0 (dg (c b) i) with h5 | h5
  · have := (b2.2 (by omega)).1
    have := h3 (by omega)
    omega
  · have h6 := a1.2 (by omega)
    have h7 : stage (c b') i' ≠ 0 := fun h => by have := b1.1 h; omega
    omega

/-- All parts of the extremal blocks are missed by `q` or `q + 1` exceptional vertices. -/
lemma dg_len (h : 4 * k ≤ 3 * r) :
    ∃ q, ∀ b : Fin (r - k), ∀ i ∈ parts (len r k b), dg (len r k b) i = q ∨ dg (len r k b) i = q + 1 := by
  have h0 : ∀ c ≤ 3, ∀ i ∈ parts c, (c ≤ 1 → dg c i = 0 ∨ dg c i = 1) ∧
      (1 ≤ c → dg c i = 1 ∨ dg c i = 2) := by
    intro c hc; interval_cases c <;> decide
  have h2 := len_cases (r := r) (k := k)
  obtain ⟨d, hd⟩ : ∃ d, k / (r - k) = d := ⟨_, rfl⟩
  rw [hd] at h2
  by_cases h1 : d = 0
  · exact ⟨0, fun b i hi => (h0 _ (len_le h b) i hi).1 (by have := h2 b; omega)⟩
  · exact ⟨1, fun b i hi => (h0 _ (len_le h b) i hi).2 (by have := h2 b; omega)⟩

/-- The enlarged degrees are balanced. -/
lemma extra_add_dg (h : 4 * k ≤ 3 * r) (s : ℕ) :
    ∃ q, (∀ b : Fin (r - k), ∀ i ∈ parts (len r k b),
        dg (len r k b) i = q ∨ dg (len r k b) i = q + 1) ∧
      ∃ u, (u = q ∨ u = q + 1) ∧ ∀ b : Fin (r - k), ∀ i ∈ parts (len r k b),
        extra (len r k) s b i + dg (len r k b) i = u ∨
          extra (len r k) s b i + dg (len r k b) i = u + 1 := by
  obtain ⟨q, hq⟩ := dg_len h
  refine ⟨q, hq, ?_⟩
  by_cases h1 : ∃ b : Fin (r - k), ∃ i ∈ parts (len r k b), dg (len r k b) i = q + 1 ∧
      extra (len r k) s b i = 1
  · obtain ⟨b', i', hi', h2, h3⟩ := h1
    refine ⟨q + 1, Or.inr rfl, fun b i hi => ?_⟩
    have h4 := extra_le (c := len r k) s b i
    rcases hq b i hi with h5 | h5
    · have := extra_dg (len_le h) hi hi' (by omega) h3
      omega
    · omega
  · push Not at h1
    refine ⟨q, Or.inl rfl, fun b i hi => ?_⟩
    have h4 := extra_le (c := len r k) s b i
    rcases hq b i hi with h5 | h5
    · omega
    · have := h1 b i hi h5
      omega

lemma sum_parts_sigma {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M] (c : ι → ℕ)
    (f : ι → Fin 4 → M) :
    ∑ b, ∑ i ∈ parts (c b), f b i = ∑ x ∈ univ.sigma fun b => parts (c b), f x.1 x.2 :=
  (sum_sigma (univ : Finset ι) (fun b => parts (c b)) fun x => f x.1 x.2).symm

/-- The value claimed by the edge theorem. -/
def edgeValue (r k n : ℕ) : ℤ :=
  SimpleGraph.turanNumber (n + k) r - k * n + k - k.choose 2 - excess r k

lemma two_edgeValue {r k n : ℕ} (hr : 0 < r) : 2 * edgeValue r k n
    = (n : ℤ) ^ 2 - minSq r (n + k) + 3 * k - 2 * excess r k := by
  have h1 := two_turan (m := n + k) hr
  have h2 : 2 * ((k.choose 2 : ℕ) : ℤ) = k * (k - 1) := by
    have h3 := Nat.choose_two_right k
    obtain ⟨v, hv⟩ := (Nat.even_mul_pred_self k).two_dvd
    rw [hv, Nat.mul_div_cancel_left _ (by omega)] at h3
    rw [h3]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hv; subst hv; simp
    · have h5 : ((k * (k - 1) : ℕ) : ℤ) = 2 * v := by rw [hv]; push_cast; ring
      rw [Nat.cast_mul, Nat.cast_sub h] at h5
      push_cast at h5; linarith
  unfold edgeValue
  push_cast at h1
  linarith

/-- **The extremal graph attains the value.** -/
theorem extremal_edges (hk : 1 ≤ k) (h : 4 * k ≤ 3 * r) {n : ℕ} (hn : 4 * r + k ≤ n) :
    edgeValue r k n ≤ edges (Extremal r k n) := by
  have hr : 0 < r := by omega
  have h1 := join_edges (len_le h) (ordSize r k n) (card_extremal h hr hn) (len_sum (by omega))
  obtain ⟨q, hq, u, -, hu⟩ := extra_add_dg h ((n - k) % r)
  have h2 : ∑ b, ∑ i ∈ parts (len r k b), ((fullSize (len r k) (ordSize r k n) b i : ℤ)
      + dg (len r k b) i) ^ 2 = minSq r (n + k) := by
    rw [sum_parts_sigma (len r k) fun b i => ((fullSize (len r k) (ordSize r k n) b i : ℤ)
      + dg (len r k b) i) ^ 2]
    refine minSq_eq (q := ((n - k) / r + u : ℕ)) ?_ ?_ fun x hx => ?_
    · rw [card_sigma, sum_congr rfl fun b _ => card_parts (len_le h b)]
      exact len_sum_succ (by omega)
    · rw [← sum_parts_sigma (len r k) fun b i => ((fullSize (len r k) (ordSize r k n) b i : ℤ)
        + dg (len r k b) i)]
      have h3 := card_extremal h hr hn
      rw [card_blow_join (len_le h), len_sum (by omega)] at h3
      have h4 : ∑ b, ∑ i ∈ parts (len r k b), dg (len r k b) i = 2 * k := by
        rw [sum_congr rfl fun b _ => sum_dg (len_le h b), ← mul_sum, len_sum (by omega)]
      have h5 : ∑ b, ∑ i ∈ parts (len r k b), (fullSize (len r k) (ordSize r k n) b i
          + dg (len r k b) i) = n + k := by
        simp only [sum_add_distrib] at h3 ⊢
        omega
      exact_mod_cast h5
    · have hx := (mem_sigma.1 hx).2
      rw [(fullSize_extremal h hn hr _ _).1]
      have := hu x.1 x.2 hx
      push_cast
      omega
  rw [h2] at h1
  have h3 := sum_pathCost_len hk h
  have h4 := two_edgeValue (r := r) (k := k) (n := n) hr
  linarith

end Lower

/-- **The edge theorem.** For `1 ≤ k`, `4 * k ≤ 3 * r` and all sufficiently large `n`, the extremal
graph has the largest number of edges among the `n`-vertex graphs without a clique of order `r + 1`
that need at least `r + k` colors, and that number is `edgeValue r k n`. -/
theorem edge_theorem (r k : ℕ) (hk : 1 ≤ k) (h : 4 * k ≤ 3 * r) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V], n₀ ≤ Fintype.card V →
      (∀ G : SimpleGraph V, Admissible r (r + k) G → (edges G : ℤ) ≤ edgeValue r k (Fintype.card V)) ∧
      (edges (Extremal r k (Fintype.card V)) : ℤ) = edgeValue r k (Fintype.card V) := by
  classical
  have hr : 2 ≤ r := by omega
  obtain ⟨K, -, n₀, h0⟩ := edge_structure r (r + k) hr
  refine ⟨max n₀ (4 * r + k), fun V _ hV => ?_⟩
  have hn : 4 * r + k ≤ Fintype.card V := (le_max_right _ _).trans hV
  obtain ⟨h1, ⟨M, hM, hgood⟩, -⟩ := h0 V ((le_max_left _ _).trans hV)
  obtain ⟨F, -, hF⟩ := h1 M hM hgood
  rw [(minL_eq_iff hr).2 (by omega)] at hF
  have hc := hgood.adm.1
  have hχ := hgood.adm.2
  have hsh := F.sharp_of_costL hc hχ hF.le
  have hrule := Frame.ruleSys hsh hc hχ hgood.sat
  obtain ⟨φ, -⟩ := Frame.exists_iso hsh hc hχ hgood.sat
  have hcard := Fintype.card_congr φ.toEquiv
  rw [Fintype.card_sum, ← SimpleGraph.edgeFinset_card, Frame.card_pairs hsh hc hχ] at hcard
  have h2 := rule_edges_le hrule
  rw [Frame.card_pairs hsh hc hχ, ← hcard, Fintype.card_fin,
    show Fintype.card F.Reg + 2 * k = Fintype.card V + k by omega] at h2
  have h3 : (edges M : ℤ) = edges F.rule := by rw [edges_eq_of_iso φ]
  have h4 := two_edgeValue (r := r) (k := k) (n := Fintype.card V) (by omega)
  have h5 : (edges M : ℤ) ≤ edgeValue r k (Fintype.card V) := by
    rw [h3]
    have h6 : 2 * (edges F.rule : ℤ) ≤ _ := h2
    linarith
  refine ⟨fun G hG => le_trans (by exact_mod_cast hM.2 G hG) h5, le_antisymm ?_ (extremal_edges hk h hn)⟩
  have e : (Σ x, Fin (joinWeight (len r k) (ordSize r k (Fintype.card V)) x)) ≃ V :=
    Fintype.equivOfCardEq (card_extremal h (by omega) hn)
  have h6 := SimpleGraph.Iso.map e (Extremal r k (Fintype.card V))
  have h7 := hM.2 _ ((extremal_admissible h (by omega) hn).of_iso h6)
  rw [← edges_eq_of_iso h6] at h7
  exact le_trans (by exact_mod_cast h7) h5

end ChromaticTuranSecondLayer
