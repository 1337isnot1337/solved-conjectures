import Conjectures.MultiWordRepresentability.Levels
import Conjectures.MultiWordRepresentability.Products
import Conjectures.MultiWordRepresentability.Sparse

/-!
# Questions of Kenkireth, Sajith and Sasidharan on multi-word-representability

A graph is word-representable if some word over its vertices has the property that two
letters alternate in it exactly when they are adjacent. `mu G` is the least number of
word-representable graphs with union `G`, and `cc G` is the least number of comparability
graphs with union `G`. `lex` is the lexicographic and `corona` the corona product. The
definitions are in `Conjectures.MultiWordRepresentability.Basic`.

* `exists_minimal_nonWordRep` (Theorem 1, in `Sparse`) gives triangle-free minimal
  non-word-representable graphs of arbitrarily large fractional chromatic number.
* `not_coverWithComparability_lexPi` and `mu_lexPi` are the two parts of Theorem 2.
* `question_one_sum`, `question_one_max` and `question_one_not_determined` answer Question 1.
* `question_two`, `question_three` and `question_four` answer Questions 2, 3 and 4.
* `corona_products` is the statement on corona products.

All results are unconditional. The bounds of the three authors for both products are proved
in `Conjectures.MultiWordRepresentability.Products`.
-/

namespace MultiWordRepresentability

open Finset SimpleGraph

universe u

/-! ## Coverings with a comparability graph -/

/-- `G` is the union of `k` word-representable graphs one of which is a comparability graph. -/
def CoverWithComparability (k : ℕ) {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ H : Fin k → G.Subgraph, ⨆ i, H i = ⊤ ∧ (∀ i, IsWordRep (H i).coe) ∧
    ∃ i, IsComparability (H i).coe

theorem CoverWithComparability.covComp {k : ℕ} {V : Type u} [Finite V] {G : SimpleGraph V}
    (h : CoverWithComparability k G) : CovComp k G := by
  obtain ⟨H, h1, h2, i, h3⟩ := h
  have key : ∀ i, (H i).spanningCoe = (H i).coe.map (Function.Embedding.subtype _) := by
    intro i
    ext x y
    simp only [Subgraph.spanningCoe_adj, SimpleGraph.map_adj, Subgraph.coe_adj,
      Function.Embedding.subtype_apply]
    constructor
    · intro h
      exact ⟨⟨x, h.fst_mem⟩, ⟨y, h.snd_mem⟩, h, rfl, rfl⟩
    · rintro ⟨a, b, h, rfl, rfl⟩
      exact h
  refine ⟨fun i => (H i).spanningCoe, fun i => ?_, ⟨i, ?_⟩, fun x y => ?_⟩
  · dsimp only
    rw [key]
    exact (isWordRep_iff_semi.1 (h2 i)).map _
  · dsimp only
    rw [key]
    exact h3.map _
  · have : G.Adj x y ↔ (⨆ i, H i).Adj x y := by rw [h1]; rfl
    rw [this, Subgraph.iSup_adj]
    rfl

/-- **Theorem 2**, first part. Let `F₁, …, F_k` be triangle-free graphs with `n₁, …, n_k`
vertices and `χ_f(F_j) > k! (2 j (n₁ ⋯ n_{j-1}) ^ 2) ^ j` for `1 ≤ j ≤ k`. Then
`F₁ ∘ ⋯ ∘ F_k` is not the union of a comparability graph and `k - 1` word-representable
graphs. The index `j : Fin k` stands for the number `j + 1`. -/
theorem not_coverWithComparability_lexPi {k : ℕ} (hk : 0 < k) {V : Fin k → Type u}
    [∀ j, Finite (V j)] [∀ j, Nonempty (V j)] (F : ∀ j, SimpleGraph (V j))
    (ht : ∀ j, (F j).CliqueFree 3)
    (hχ : ∀ j : Fin k, (k.factorial : ℝ) *
      (2 * ((j : ℕ) + 1) * (∏ i with i < j, (Nat.card (V i) : ℝ)) ^ 2) ^ ((j : ℕ) + 1)
        < chif (F j)) : ¬ CoverWithComparability k (lexPi F) :=
  fun h => not_covComp_lexPi F hk ht hχ h.covComp

/-! ## Building blocks -/

/-- For every `K` there is a triangle-free word-representable graph with `χ_f > K`. We use
`M - v` with `M` from Theorem 1. -/
theorem exists_wordRep_block (K : ℝ) : ∃ (V : Type) (_ : Finite V) (_ : Nonempty V)
    (F : SimpleGraph V), F.CliqueFree 3 ∧ Semi F ∧ K < chif F := by
  classical
  obtain ⟨V, hV, M, h1, h2, h3⟩ := exists_minimal_nonWordRep (max K 0 + 2)
  have := Fintype.ofFinite V
  have hK := le_max_left K 0
  have hK0 := le_max_right K 0
  obtain ⟨v⟩ := nonempty_of_chif_pos (show 0 < chif M by linarith)
  obtain ⟨ν, n0, n1, n2⟩ := exists_dual M
  have h4 := dual_le n0 n2 {x | x ≠ v}
  have h5 := n2 {v} (by simp)
  have h6 : ∑ x, ν x = ν v + ∑ x with x ∈ {x | x ≠ v}, ν x := by
    rw [← add_sum_erase univ ν (mem_univ v)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp
  rw [sum_singleton] at h5
  have h7 : K < chif (M.induce {x | x ≠ v}) := by linarith
  refine ⟨_, inferInstance, nonempty_of_chif_pos (G := M.induce {x | x ≠ v}) (by linarith),
    M.induce {x | x ≠ v}, triangleFree_of_hom (Embedding.induce _).toHom h1, ?_, h7⟩
  refine isWordRep_iff_semi.1 (h2.2 _ fun h => ?_)
  have : v ∈ ({x | x ≠ v} : Set V) := h ▸ Set.mem_univ v
  exact this rfl

/-- The graphs `F₁, F₂, …` are chosen one after the other: `χ_f(F_j)` may be required to be
larger than any bound that depends on `j` and on the product of the earlier orders. -/
theorem exists_sequence (T : ℕ → ℕ → ℝ) : ∃ (V : ℕ → Type) (_ : ∀ j, Finite (V j))
    (_ : ∀ j, Nonempty (V j)) (F : ∀ j, SimpleGraph (V j)), ∀ j, (F j).CliqueFree 3 ∧
      Semi (F j) ∧ T j (∏ i ∈ range j, Nat.card (V i)) < chif (F j) := by
  choose U h1 h2 F hF using exists_wordRep_block
  let N : ℕ → ℕ := fun j => Nat.rec 1 (fun j N => N * Nat.card (U (T j N))) j
  have hN : ∀ j, ∏ i ∈ range j, Nat.card (U (T i (N i))) = N j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [prod_range_succ, ih]
  refine ⟨fun j => U (T j (N j)), fun j => h1 _, fun j => h2 _, fun j => F _, fun j => ?_⟩
  rw [hN]
  exact hF _

/-- A sequence of triangle-free word-representable graphs whose first `k` members satisfy the
condition of Theorem 2 with an additional factor `k`, and with `χ_f(F_j) > 2 ^ C`. -/
structure Blocks (k C : ℕ) (V : ℕ → Type) [∀ j, Finite (V j)] (F : ∀ j, SimpleGraph (V j)) :
    Prop where
  free : ∀ j, (F j).CliqueFree 3
  semi : ∀ j, Semi (F j)
  big : ∀ j, (2 : ℝ) ^ C < chif (F j)
  bound : ∀ j, (k : ℝ) * bound (fun i => Nat.card (V i)) k j < chif (F j)

theorem exists_blocks (k C : ℕ) : ∃ (V : ℕ → Type) (_ : ∀ j, Finite (V j))
    (_ : ∀ j, Nonempty (V j)) (F : ∀ j, SimpleGraph (V j)), Blocks k C V F := by
  obtain ⟨V, h1, h2, F, hF⟩ := exists_sequence fun j N =>
    2 ^ C + (k : ℝ) * ((k.factorial : ℝ) * (2 * (j + 1 : ℕ) * (N : ℝ) ^ 2) ^ (j + 1))
  refine ⟨V, h1, h2, F, fun j => (hF j).1, fun j => (hF j).2.1, fun j => ?_, fun j => ?_⟩
  · refine lt_of_le_of_lt ?_ (hF j).2.2
    exact le_add_of_nonneg_right (by positivity)
  · refine lt_of_le_of_lt ?_ (hF j).2.2
    exact le_add_of_nonneg_left (by positivity)

section Blocks

variable {k C : ℕ} {V : ℕ → Type} [∀ j, Finite (V j)] [∀ j, Nonempty (V j)]
  {F : ∀ j, SimpleGraph (V j)}

/-- Every block of `l` consecutive graphs satisfies the condition of Theorem 2. The function
`g` with `g j = a + j` selects the block. -/
theorem Blocks.not_covComp (h : Blocks k C V F) {a l : ℕ} (hl : 0 < l) (hlk : a + l ≤ k)
    (g : ℕ → ℕ) (hg : ∀ j, g j = a + j) :
    ¬ CovComp l (lexPi fun j : Fin l => F (g j)) := by
  obtain ⟨l, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rintro ⟨H, h1, h2, h3⟩
  refine prop_C (fun i => Nat.card (V (g i))) (l + 1) _ _
    (isLevel_lexPi l _ (fun j => F (g j)) (fun j => inferInstance) (fun j => h.free _) fun j =>
      ⟨inferInstance, fun _ => le_rfl, ?_⟩) (Fin (l + 1)) (by simp) H h1 h2 h3
  refine lt_of_le_of_lt ?_ (h.bound (g j))
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  refine le_trans ?_ (le_mul_of_one_le_left (bound_nonneg _ _ _) hk)
  unfold MultiWordRepresentability.bound
  have hpos : ∀ s : Finset ℕ, 1 ≤ ∏ i ∈ s, Nat.card (V i) := fun s =>
    prod_pos fun i _ => Nat.card_pos
  have hprod : ∏ i ∈ range j, Nat.card (V (g i)) ≤ ∏ i ∈ range (g j), Nat.card (V i) := by
    rw [hg, prod_range_add]
    simp only [hg]
    exact Nat.le_mul_of_pos_left _ (hpos _)
  have hf : (l + 1).factorial ≤ k.factorial := Nat.factorial_le (by omega)
  have hj : (j : ℕ) ≤ g j := by rw [hg]; omega
  have hbase : (1 : ℝ) ≤ 2 * ((g j + 1 : ℕ) : ℝ) *
      ((∏ i ∈ range (g j), Nat.card (V i) : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast Nat.mul_pos (by omega) (Nat.pow_pos (hpos _))
  calc _ ≤ (k.factorial : ℝ) * (2 * ((g j + 1 : ℕ) : ℝ) *
        ((∏ i ∈ range (g j), Nat.card (V i) : ℕ) : ℝ) ^ 2) ^ ((j : ℕ) + 1) := by gcongr
    _ ≤ _ := by gcongr

theorem Blocks.mu_eq (h : Blocks k C V F) {a l : ℕ} (hl : 0 < l) (hlk : a + l ≤ k)
    (g : ℕ → ℕ) (hg : ∀ j, g j = a + j) : mu (lexPi fun j : Fin l => F (g j)) = l :=
  le_antisymm ((mu_le_iff _ _).2 ⟨hl, cov_lexPi _ fun _ => h.semi _⟩)
    (le_mu_of_not_covComp hl (h.not_covComp hl hlk g hg))

/-- The first factor is an induced subgraph of the product. -/
theorem lexPi_comap_zero {l : ℕ} {U : Fin (l + 1) → Type} (A : ∀ j, SimpleGraph (U j))
    (x : ∀ j, U j) : (lexPi A).comap (fun w => Function.update x 0 w) = A 0 := by
  ext a b
  simp only [comap_adj, lexPi]
  constructor
  · rintro ⟨j, -, h⟩
    by_cases hj : j = 0
    · subst hj
      simpa using h
    · rw [Function.update_of_ne hj, Function.update_of_ne hj] at h
      exact absurd rfl h.ne
  · intro h
    exact ⟨0, fun i hi => absurd hi (Fin.not_lt_zero i), by simpa using h⟩

/-- **(F6)** for the first factor of a block: `c` of the product is large. -/
theorem Blocks.le_cc (h : Blocks k C V F) {l : ℕ} (hl : 0 < l) (g : ℕ → ℕ) :
    C ≤ cc (lexPi fun j : Fin l => F (g j)) := by
  obtain ⟨l, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have h1 := cc_comap_le (lexPi fun j : Fin (l + 1) => F (g j))
    (fun w => Function.update (fun j => Classical.arbitrary (V (g j))) 0 w)
  have h2 := lexPi_comap_zero (U := fun j : Fin (l + 1) => V (g j)) (fun j => F (g j))
    fun j => Classical.arbitrary (V (g j))
  refine le_trans ?_ ((congrArg cc h2).ge.trans h1)
  exact le_cc_of_lt_chif (h.free _) (h.big _)

end Blocks

/-! ## Question 1 -/

/-- **Question 1, the sum.** For all `a, b ≥ 1` there are graphs with `μ(G₁) = a`,
`μ(G₂) = b` and `μ(G₁ ∘ G₂) = a + b`, and `c(G₂)` can be larger than `max {a, b}` and than
any given number `C`. For `a = 1` or `b = 1` the sum is the maximum plus one. -/
theorem question_one_sum (a b C : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ (V W : Type) (_ : Finite V) (_ : Finite W) (_ : Nonempty V) (_ : Nonempty W)
      (G₁ : SimpleGraph V) (G₂ : SimpleGraph W), mu G₁ = a ∧ mu G₂ = b ∧
        max a b < cc G₂ ∧ C ≤ cc G₂ ∧ mu (lex G₁ G₂) = a + b := by
  obtain ⟨V, h1, h2, F, h⟩ := exists_blocks (a + b) (C + a + b + 1)
  have e1 := h.mu_eq (a := 0) (l := a) ha (by omega) (fun j => j) (by simp)
  have e2 := h.mu_eq (a := a) (l := b) hb le_rfl (fun j => a + j) (by simp)
  have e3 := h.le_cc (l := b) hb (fun j => a + j)
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance,
    lexPi fun j : Fin a => F j, lexPi fun j : Fin b => F (a + j), e1, e2, by omega, by omega, ?_⟩
  refine le_antisymm ((mu_lex_le_add _ _).trans (by rw [e1, e2])) ?_
  refine le_mu_of_not_covComp (by omega) ?_
  rintro ⟨H, k1, k2, k3⟩
  obtain ⟨a, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  let P : ℕ → ∀ W : Type, SimpleGraph W → Prop := fun j W Q => ∃ _ : Finite W,
    (j + 1 < a + 1 + b → Nat.card W ≤ Nat.card (V j)) ∧
      bound (fun i => Nat.card (V i)) (a + 1 + b) j < chif Q
  have hP : ∀ j, P j _ (F j) := fun j => ⟨inferInstance, fun _ => le_rfl,
    lt_of_le_of_lt (le_mul_of_one_le_left (bound_nonneg _ _ _)
      (by exact_mod_cast (by omega : 1 ≤ a + 1 + b))) (h.bound j)⟩
  have hl := (isLevel_lexPi (P := P) a _ (fun j => F j) (fun j => inferInstance)
    (fun j => h.free _) fun j => hP _).lex_lexPi b _ (fun j => F (a + 1 + j))
      (fun j => inferInstance) (fun j => h.free _) fun j => hP _
  exact prop_C (fun i => Nat.card (V i)) (a + 1 + b) _ _ hl (Fin (a + 1 + b)) (by simp) H k1 k2 k3

/-- The second construction. The graph `X` has a vertex `v` with `μ(X - v) ≤ b - 1`, and `F`
is word-representable. Then `μ(G₁ ∘ (X ⊔ F)) = b` for every word-representable `G₁`. -/
theorem mu_lex_sum_eq {b : ℕ} (hb : 2 ≤ b) {X Y U : Type} [Finite X] [Finite Y] [Finite U]
    [Nonempty Y] [Nonempty U] {A : SimpleGraph X} (hA : mu A = b) (v : X)
    (hv : mu (A.induce {x | x ≠ v}) ≤ b - 1) {F : SimpleGraph Y} (hF : Semi F)
    {G₁ : SimpleGraph U} (h₁ : Semi G₁) :
    mu (A ⊕g F) = b ∧ mu (lex G₁ (A ⊕g F)) = b := by
  have hsum : mu (A ⊕g F) = b := by
    rw [mu_sum, hA, mu_eq_one_iff.2 hF]
    omega
  refine ⟨hsum, le_antisymm ?_ ?_⟩
  · rw [mu_eq, coverNumber_le_iff closed_semi] at hv
    obtain ⟨-, H, h1, h2⟩ := hv
    have := mu_lex_le_of_star (G₂ := A ⊕g F) h₁ (.inl v)
      (fun j => (H j).map (Function.Embedding.subtype _) ⊕g F)
      (fun j => ((h1 j).map _).sum hF) (by
        rintro (x | x) (y | y)
        · change A.Adj x y ↔ (A.Adj x y ∧ (Sum.inl x = Sum.inl v ∨ Sum.inl y = Sum.inl v)) ∨
            ∃ j, ((H j).map (Function.Embedding.subtype _)).Adj x y
          simp only [Sum.inl.injEq]
          constructor
          · intro h
            by_cases hx : x = v ∨ y = v
            · exact .inl ⟨h, hx⟩
            · push Not at hx
              obtain ⟨j, hj⟩ := (h2 ⟨x, hx.1⟩ ⟨y, hx.2⟩).1 h
              exact .inr ⟨j, (SimpleGraph.map_adj _ _ _ _).2 ⟨_, _, hj, rfl, rfl⟩⟩
          · rintro (h | ⟨j, h⟩)
            · exact h.1
            · obtain ⟨x, y, h', rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 h
              exact (h2 x y).2 ⟨j, h'⟩
        · simp [star]
        · simp [star]
        · have : Nonempty (Fin (b - 1)) := ⟨⟨0, by omega⟩⟩
          simp [star])
    omega
  · have : Nonempty X := ⟨v⟩
    have := max_mu_le_mu_lex G₁ (A ⊕g F)
    rw [hsum] at this
    exact (le_max_right _ _).trans this

/-- An induced subgraph `X` with `μ(X) = b` that loses this value when a vertex is deleted. -/
theorem exists_critical_mu (b : ℕ) (hb : 1 ≤ b) : ∃ (X : Type) (_ : Finite X)
    (A : SimpleGraph X) (v : X), mu A = b ∧ mu (A.induce {x | x ≠ v}) ≤ b - 1 := by
  obtain ⟨V, h1, h2, F, h⟩ := exists_blocks b 0
  have e := h.mu_eq (a := 0) (l := b) hb (by omega) (fun j => j) (by simp)
  rw [MultiWordRepresentability.mu_eq] at e
  obtain ⟨s, hs, v, hv⟩ := exists_critical closed_semi _ hb e.ge
  refine ⟨s, inferInstance, (lexPi fun j : Fin b => F j).induce s, v, ?_, ?_⟩
  · rw [MultiWordRepresentability.mu_eq]; exact hs
  · rw [MultiWordRepresentability.mu_eq]; exact hv

/-- **Question 1, the maximum.** For every `b ≥ 2` there are graphs with `μ(G₁) = 1`,
`μ(G₂) = b` and `μ(G₁ ∘ G₂) = b`, and `c(G₂)` can be larger than `b` and than any given
number `C`. -/
theorem question_one_max (b C : ℕ) (hb : 2 ≤ b) :
    ∃ (V W : Type) (_ : Finite V) (_ : Finite W) (_ : Nonempty V) (_ : Nonempty W)
      (G₁ : SimpleGraph V) (G₂ : SimpleGraph W), mu G₁ = 1 ∧ mu G₂ = b ∧
        max 1 b < cc G₂ ∧ C ≤ cc G₂ ∧ mu (lex G₁ G₂) = b := by
  obtain ⟨X, hX, A, v, h1, h2⟩ := exists_critical_mu b (by omega)
  obtain ⟨V, hV, hV', F, h⟩ := exists_blocks 1 (C + b + 1)
  have e := mu_lex_sum_eq hb h1 v h2 (h.semi 0) (h.semi 0)
  have hc : C + b + 1 ≤ cc (A ⊕g F 0) := by
    rw [cc_sum]
    exact (le_cc_of_lt_chif (h.free 0) (h.big 0)).trans (le_max_right _ _)
  exact ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, F 0, A ⊕g F 0,
    mu_eq_one_iff.2 (h.semi 0), e.1, by omega, by omega, e.2⟩

/-- **Question 1, no formula in three numbers.** For every `b ≥ 2` there are graphs `G₁`, `G₂`
and `G₂'` with `μ(G₁) = 1`, `μ(G₂) = μ(G₂') = b` and `c(G₂) = c(G₂') > b`, but
`μ(G₁ ∘ G₂) = b + 1` and `μ(G₁ ∘ G₂') = b`. -/
theorem question_one_same_numbers (b : ℕ) (hb : 2 ≤ b) :
    ∃ (V W W' : Type) (_ : Finite V) (_ : Finite W) (_ : Finite W') (_ : Nonempty V)
      (_ : Nonempty W) (_ : Nonempty W') (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
      (G₂' : SimpleGraph W'), mu G₁ = 1 ∧ mu G₂ = b ∧ mu G₂' = b ∧ b < cc G₂ ∧
        cc G₂' = cc G₂ ∧ mu (lex G₁ G₂) = b + 1 ∧ mu (lex G₁ G₂') = b := by
  obtain ⟨X, hX, A, v, h1, h2⟩ := exists_critical_mu b (by omega)
  obtain ⟨V, W, i1, i2, i3, i4, G₁, G₂, e1, e2, e3, e4, e5⟩ :=
    question_one_sum 1 b (cc A) le_rfl (by omega)
  obtain ⟨Y, i5, i6, F, h⟩ := exists_blocks 1 (cc G₂)
  have h3 : cc G₂ ≤ cc (F 0) := le_cc_of_lt_chif (h.free 0) (h.big 0)
  obtain ⟨s, hs, w, -⟩ := exists_critical closed_comparability (F 0) (by omega) h3
  have : Nonempty s := ⟨w⟩
  have h4 : cc ((F 0).induce s) = cc G₂ := hs
  have e := mu_lex_sum_eq hb h1 v h2 ((h.semi 0).comap (Subtype.val : s → Y 0))
    (mu_eq_one_iff.1 e1)
  refine ⟨V, W, X ⊕ s, i1, i2, inferInstance, i3, i4, inferInstance, G₁, G₂,
    A ⊕g (F 0).induce s, e1, e2, e.1, by omega, ?_, by omega, e.2⟩
  rw [cc_sum, h4]
  exact max_eq_right e4

/-- `μ(G₁ ∘ G₂)` is not a function of `μ(G₁)`, `μ(G₂)` and `c(G₂)`. -/
theorem question_one_not_determined : ¬ ∃ f : ℕ → ℕ → ℕ → ℕ, ∀ (V W : Type) (_ : Finite V)
    (_ : Finite W) (_ : Nonempty V) (_ : Nonempty W) (G₁ : SimpleGraph V) (G₂ : SimpleGraph W),
      mu (lex G₁ G₂) = f (mu G₁) (mu G₂) (cc G₂) := by
  rintro ⟨f, hf⟩
  obtain ⟨V, W, W', i1, i2, i3, i4, i5, i6, G₁, G₂, G₂', -, h2, h3, -, h5, h6, h7⟩ :=
    question_one_same_numbers 2 le_rfl
  rw [hf V W i1 i2 i4 i5, h2] at h6
  rw [hf V W' i1 i3 i4 i6, h3, h5] at h7
  omega

/-! ## Questions 2, 3 and 4 -/

/-- **Question 2: no.** The number `c` is unbounded on minimal non-word-representable graphs. -/
theorem question_two (C : ℕ) : ∃ (V : Type) (_ : Finite V) (M : SimpleGraph V),
    IsMinimalNonWordRep M ∧ C ≤ cc M := by
  obtain ⟨V, hV, M, h1, h2, h3⟩ := exists_minimal_nonWordRep (2 ^ C + 1)
  have : Nonempty V := nonempty_of_chif_pos (G := M) (lt_of_lt_of_le (by positivity) h3)
  exact ⟨V, hV, M, h2, le_cc_of_lt_chif h1 (by linarith)⟩

/-- **Question 3: yes.** For every minimal non-word-representable graph `G₁` there is a
minimal non-word-representable graph `G₂` with `μ(G₁ ∘ G₂) = 3`. -/
theorem question_three {V : Type u} [Finite V] (G₁ : SimpleGraph V)
    (h₁ : IsMinimalNonWordRep G₁) : ∃ (W : Type) (_ : Finite W) (G₂ : SimpleGraph W),
      IsMinimalNonWordRep G₂ ∧ mu (lex G₁ G₂) = 3 := by
  classical
  have := Fintype.ofFinite V
  have hns : ¬ Semi G₁ := fun h => h₁.1 (isWordRep_iff_semi.2 h)
  have hV : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hns (by convert semi_bot; ext x; exact isEmptyElim x)
  obtain ⟨W, hW, M, m1, m2, m3⟩ := exists_minimal_nonWordRep
    ((2 * 2 * (Fintype.card V : ℝ) ^ 2) ^ 2 + 1)
  have : Nonempty W := nonempty_of_chif_pos (G := M) (lt_of_lt_of_le (by positivity) m3)
  have del : ∀ {U : Type _} [Finite U] {G : SimpleGraph U}, IsMinimalNonWordRep G → ∀ u,
      Semi (G.induce {x | x ≠ u}) := fun h u => isWordRep_iff_semi.1 (h.2 _ fun h' =>
    (h' ▸ Set.mem_univ u : u ∈ ({x | x ≠ u} : Set _)) rfl)
  have del' : ∀ u, Semi (G₁.induce {x | x ≠ u}) := fun u => isWordRep_iff_semi.1 (h₁.2 _ fun h' =>
    (h' ▸ Set.mem_univ u : u ∈ ({x | x ≠ u} : Set _)) rfl)
  refine ⟨W, hW, M, m2, le_antisymm (mu_lex_le_three (Classical.arbitrary V)
    (Classical.arbitrary W) (del' _) (del m2 _)) ?_⟩
  by_contra hlt
  obtain ⟨-, H, h1, h2⟩ := (mu_le_iff (lex G₁ M) 2).1 (by omega)
  let e : (Σ _ : V, W) → V × W := fun z => (z.1, z.2)
  have hH : ∀ a b, (blow G₁ fun _ => M).Adj a b ↔ ∃ c, ((H c).comap e).Adj a b := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    refine Iff.trans ?_ (h2 (i, x) (j, y))
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨k, a, b, h1, h2, h⟩
      cases h1
      cases h2
      exact ⟨rfl, h⟩
    · rintro ⟨h, h'⟩
      change i = j at h
      subst h
      exact ⟨_, _, _, rfl, rfl, h'⟩
  obtain ⟨x, c, -, hx⟩ := lemma_A G₁ (fun _ => M) (fun _ => m1)
    (fun _ => by
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      linarith) (fun c => (H c).comap e)
    (fun c => (h1 c).comap e) hH ∅ (by simp)
  -- adjacent vertices have the same colour
  have hc : ∀ i j, G₁.Adj i j → c i = c j := by
    intro i j hij
    obtain ⟨d, d1, d2, -⟩ := hx i j hij
    omega
  by_cases hcon : ∃ a, ∀ i, c i = a
  · -- all edges lie in the graph of the other colour
    obtain ⟨a, ha⟩ := hcon
    obtain ⟨i, j, hij⟩ : ∃ i j, G₁.Adj i j := by
      by_contra h
      push Not at h
      exact hns (by convert semi_bot; ext x y; simp [h x y])
    obtain ⟨d, hd, -⟩ := hx i j hij
    refine hns ?_
    have : G₁ = (H d).comap fun i => (i, x i) := by
      ext p q
      constructor
      · intro h
        obtain ⟨d', d1, -, d3⟩ := hx p q h
        have : d' = d := by
          rw [ha] at d1 hd
          omega
        exact this ▸ d3
      · intro h
        rcases (h2 (p, x p) (q, x q)).2 ⟨d, h⟩ with h' | ⟨h', -⟩
        · exact h'
        · change p = q at h'
          subst h'
          exact absurd h ((H d).loopless.irrefl _)
    rw [this]
    exact (h1 d).comap _
  · -- the colour classes are proper and unions of components
    refine hns (semi_of_fibres c hc fun a => isWordRep_iff_semi.1 (h₁.2 _ fun h => ?_))
    exact hcon ⟨a, fun i => (h ▸ Set.mem_univ i : i ∈ {x | c x = a})⟩

/-- **Question 4: no, for every value of `μ`.** For every `k ≥ 2` there is a graph with
`μ(G) = k` that is not the union of `k` word-representable graphs one of which is a
comparability graph. -/
theorem question_four (k : ℕ) (hk : 2 ≤ k) : ∃ (V : Type) (_ : Finite V) (_ : Nonempty V)
    (G : SimpleGraph V), mu G = k ∧ ¬ CoverWithComparability k G := by
  obtain ⟨V, h1, h2, F, h⟩ := exists_blocks k 0
  exact ⟨_, inferInstance, inferInstance, lexPi fun j : Fin k => F j,
    h.mu_eq (a := 0) (by omega) (by omega) (fun j => j) (by simp),
    fun hc => h.not_covComp (a := 0) (by omega) (by omega) (fun j => j) (by simp) hc.covComp⟩

/-! ## Corona products -/

/-- **Corona products.** For every `k ≥ 1` there is a graph `G₂` with `μ(G₂) = k` such that
`μ(G₁ ⊙ G₂) = k + 1` for every graph `G₁` with at least one vertex and `μ(G₁) ≤ k`. -/
theorem corona_products (k : ℕ) (hk : 1 ≤ k) : ∃ (W : Type) (_ : Finite W) (_ : Nonempty W)
    (G₂ : SimpleGraph W), mu G₂ = k ∧ ∀ (V : Type u) (_ : Finite V) (_ : Nonempty V)
      (G₁ : SimpleGraph V), mu G₁ ≤ k → mu (corona G₁ G₂) = k + 1 := by
  obtain ⟨U, i1, i2, F, h⟩ := exists_blocks k 0
  have e := h.mu_eq (a := 0) (l := k) hk (by omega) (fun j => j) (by simp)
  refine ⟨_, inferInstance, inferInstance, lexPi fun j : Fin k => F j, e, ?_⟩
  intro V _ _ G₁ h₁
  refine le_antisymm ((mu_corona_le _ _).trans (by rw [e, max_eq_right h₁])) ?_
  by_contra hlt
  obtain ⟨-, H, h1, h2⟩ := (mu_le_iff (corona G₁ (lexPi fun j : Fin k => F j)) k).1 (by omega)
  let x : V := Classical.arbitrary V
  have hx : ∀ w, ∃ c, (H c).Adj (.inl x) (.inr (x, w)) := fun w => (h2 _ _).1 rfl
  choose f hf using hx
  obtain ⟨l, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let n : ℕ → ℕ := fun i => Nat.card (U i)
  have hl := isLevel_lexPi (P := fun j W Q => (Finite W ∧ Nat.card W ≤ n j) ∧ ∃ _ : Finite W,
      Fintype.card (Fin (l + 1)) * bound n (l + 1) j < chif Q) l _
    (fun j => F j) (fun j => inferInstance) (fun j => h.free _) fun j =>
      ⟨⟨inferInstance, le_rfl⟩, inferInstance, by rw [Fintype.card_fin]; exact h.bound j⟩
  obtain ⟨a, V', G', ε, h3, h4⟩ := lemma_B (fun j W W' Q Q' ⟨h, h'⟩ ε =>
    ⟨Finite.of_injective ε ε.injective, (Nat.card_le_card_of_injective ε ε.injective).trans h'⟩)
    (bound_nonneg n (l + 1)) hl f
  refine prop_C n (l + 1) V' G' (h4.mono fun j _ W Q ⟨h1, h2, h3⟩ => ⟨h2, fun _ => h1.2, h3⟩)
    (Fin (l + 1)) (by simp) (fun c => (H c).comap fun v => .inr (x, ε v))
    (fun c => (h1 c).comap _) ⟨a, (h1 a).neighbours (.inl x) _ fun v => h3 v ▸ hf (ε v)⟩ ?_
  intro v w
  refine Iff.trans ?_ (h2 (.inr (x, ε v)) (.inr (x, ε w)))
  exact ε.map_adj_iff.symm.trans ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

/-- Minimality can be tested on deletions of single vertices. -/
theorem isMinimalNonWordRep_iff {V : Type u} [Finite V] {G : SimpleGraph V} :
    IsMinimalNonWordRep G ↔ ¬ IsWordRep G ∧ ∀ v, IsWordRep (G.induce {x | x ≠ v}) := by
  refine and_congr_right fun _ => ⟨fun h v => h _ fun h' =>
    (h' ▸ Set.mem_univ v : v ∈ ({x | x ≠ v} : Set V)) rfl, fun h s hs => ?_⟩
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem s).1 hs
  exact isWordRep_iff_semi.2 ((isWordRep_iff_semi.1 (h v)).comap
    fun x : s => (⟨x.1, fun h => hv (h ▸ x.2)⟩ : {x | x ≠ v}))

/-- The three yes/no parts of Question 1 in the form of the source: with a maximum of at least
two and `c(G₂)` larger than it, the maximum, the maximum plus one and the sum all occur; the
sum can be larger than the maximum plus one. -/
theorem question_one_parts :
    (∃ (V W : Type) (_ : Finite V) (_ : Finite W) (_ : Nonempty V) (_ : Nonempty W)
      (G₁ : SimpleGraph V) (G₂ : SimpleGraph W), 2 ≤ max (mu G₁) (mu G₂) ∧
        max (mu G₁) (mu G₂) < cc G₂ ∧ mu (lex G₁ G₂) = max (mu G₁) (mu G₂)) ∧
    (∃ (V W : Type) (_ : Finite V) (_ : Finite W) (_ : Nonempty V) (_ : Nonempty W)
      (G₁ : SimpleGraph V) (G₂ : SimpleGraph W), 2 ≤ max (mu G₁) (mu G₂) ∧
        max (mu G₁) (mu G₂) < cc G₂ ∧ mu (lex G₁ G₂) = max (mu G₁) (mu G₂) + 1) ∧
    ∃ (V W : Type) (_ : Finite V) (_ : Finite W) (_ : Nonempty V) (_ : Nonempty W)
      (G₁ : SimpleGraph V) (G₂ : SimpleGraph W), 2 ≤ max (mu G₁) (mu G₂) ∧
        max (mu G₁) (mu G₂) < cc G₂ ∧ mu (lex G₁ G₂) = mu G₁ + mu G₂ ∧
          max (mu G₁) (mu G₂) + 1 < mu (lex G₁ G₂) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨V, W, i1, i2, i3, i4, G₁, G₂, h1, h2, h3, -, h4⟩ := question_one_max 2 0 le_rfl
    exact ⟨V, W, i1, i2, i3, i4, G₁, G₂, by omega, by omega, by omega⟩
  · obtain ⟨V, W, i1, i2, i3, i4, G₁, G₂, h1, h2, h3, -, h4⟩ :=
      question_one_sum 1 2 0 le_rfl (by omega)
    exact ⟨V, W, i1, i2, i3, i4, G₁, G₂, by omega, by omega, by omega⟩
  · obtain ⟨V, W, i1, i2, i3, i4, G₁, G₂, h1, h2, h3, -, h4⟩ :=
      question_one_sum 2 2 0 (by omega) (by omega)
    exact ⟨V, W, i1, i2, i3, i4, G₁, G₂, by omega, by omega, by omega, by omega⟩

/-- **Question 3** as asked: both factors are minimal non-word-representable. -/
theorem question_three_exists : ∃ (V W : Type) (_ : Finite V) (_ : Finite W)
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W), IsMinimalNonWordRep G₁ ∧
      IsMinimalNonWordRep G₂ ∧ mu (lex G₁ G₂) = 3 := by
  obtain ⟨V, hV, G₁, h₁, -⟩ := question_two 0
  obtain ⟨W, hW, G₂, h₂, h⟩ := question_three G₁ h₁
  exact ⟨V, W, hV, hW, G₁, G₂, h₁, h₂, h⟩

/-- A check of the definition: a complete graph with at least one vertex has `μ = 1`. -/
theorem mu_complete {V : Type u} [Finite V] [Nonempty V] : mu (⊤ : SimpleGraph V) = 1 := by
  classical
  have := Fintype.ofFinite V
  let e := Fintype.equivFin V
  refine mu_eq_one_iff.2 (IsComparability.semi (isComparability_iff.2
    ⟨fun x y => e x < e y, fun x => lt_irrefl _, fun x y z => lt_trans, fun x y => ?_⟩))
  rw [top_adj, ← e.injective.ne_iff]
  exact ne_iff_lt_or_gt

open Relation in
/-- The corona product of a word-representable graph and a comparability graph is
word-representable. -/
theorem Semi.corona {V W : Type u} {A : SimpleGraph V} {B : SimpleGraph W} (hA : Semi A)
    (hB : IsComparability B) : Semi (corona A B) := by
  -- `A` with a pendant vertex at every vertex
  let A' : SimpleGraph (V ⊕ V) := (MultiWordRepresentability.corona A (⊥ : SimpleGraph Unit)).comap
    (Sum.map id fun v => (v, ()))
  have hA' : Semi A' := by
    obtain ⟨D, hD⟩ := hA
    let E : V ⊕ V → V ⊕ V → Prop := fun a b => match a, b with
      | .inl x, .inl y => D x y
      | .inl x, .inr y => x = y
      | .inr _, _ => False
    have t : ∀ {a b}, TransGen E a b → ∃ x, a = .inl x ∧
        ((∃ y, b = .inl y ∧ TransGen D x y) ∨ ∃ y, b = .inr y ∧ ReflTransGen D x y) := by
      intro a b h
      induction h with
      | @single b h =>
        rcases a with x | x
        · rcases b with y | y
          · exact ⟨x, rfl, .inl ⟨y, rfl, .single h⟩⟩
          · exact ⟨x, rfl, .inr ⟨y, rfl, by cases (show x = y from h); exact .refl⟩⟩
        · exact h.elim
      | @tail b c _ h ih =>
        obtain ⟨x, rfl, ⟨y, rfl, h'⟩ | ⟨y, rfl, h'⟩⟩ := ih
        · rcases c with z | z
          · exact ⟨x, rfl, .inl ⟨z, rfl, h'.tail h⟩⟩
          · exact ⟨x, rfl, .inr ⟨z, rfl, by
              cases (show y = z from h); exact h'.to_reflTransGen⟩⟩
        · exact h.elim
    have r : ∀ {x y}, ReflTransGen E (.inl x) (.inl y) → ReflTransGen D x y := by
      intro x y h
      rcases reflTransGen_iff_eq_or_transGen.1 h with h | h
      · rw [Sum.inl_injective h]
      · obtain ⟨x', hx, ⟨y', hy, h⟩ | ⟨y', hy, h⟩⟩ := t h
        · cases hx; cases hy; exact h.to_reflTransGen
        · cases hy
    refine ⟨E, semiTransitive_of ?_ (fun a h => ?_) fun a x y b hab h1 h2 h3 => ?_⟩
    · rintro (x | x) (y | y)
      · exact hD.orient x y
      · simp [A', E, MultiWordRepresentability.corona]
      · simp [A', E, MultiWordRepresentability.corona, eq_comm]
      · simp [A', E, MultiWordRepresentability.corona]
    · obtain ⟨x, rfl, ⟨y, hy, h⟩ | ⟨y, hy, -⟩⟩ := t h
      · cases hy; exact hD.acyclic _ h
      · cases hy
    · rcases a with a | a
      swap
      · exact hab.elim
      obtain ⟨x, rfl, ⟨y, rfl, h2'⟩ | ⟨y, rfl, h2'⟩⟩ := t h2
      · rcases b with b | b
        · exact short hD hab (r h1) h2' (r h3)
        · cases (show a = b from hab)
          rcases reflTransGen_iff_eq_or_transGen.1 h3 with h | h
          · cases h
          · obtain ⟨_, hx, ⟨_, hy, -⟩ | ⟨_, hy, h⟩⟩ := t h
            · cases hy
            · cases hx; cases hy
              exact absurd ((TransGen.trans_right (r h1) h2').trans_left h) (hD.acyclic _)
      · rcases reflTransGen_iff_eq_or_transGen.1 h3 with h | h
        · subst h
          cases (show a = y from hab)
          rcases reflTransGen_iff_eq_or_transGen.1 (r h1) with h | h
          · exact h
          · exact absurd (h.trans_left h2') (hD.acyclic _)
        · obtain ⟨_, hx, -⟩ := t h
          cases hx
  obtain ⟨T, h1, h2, h3⟩ := isComparability_iff.1 hB
  refine semi_of_blowup (Sum.map id Prod.fst) hA' (fun a b => ∃ x w z, a = .inr (x, w) ∧
    b = .inr (x, z) ∧ T w z) ?_ ?_ ?_ ?_
  · rintro a b ⟨x, w, z, rfl, rfl, -⟩; rfl
  · rintro a ⟨x, w, z, rfl, h, h'⟩
    cases h; exact h1 _ h'
  · rintro a b c ⟨x, w, z, rfl, rfl, h⟩ ⟨x', w', z', h', rfl, h''⟩
    cases h'; exact ⟨x, w, z', rfl, rfl, h2 _ _ _ h h''⟩
  · rintro (x | ⟨x, w⟩) (y | ⟨y, z⟩)
    · simp [A', MultiWordRepresentability.corona]
    · simp [A', MultiWordRepresentability.corona]
    · simp [A', MultiWordRepresentability.corona]
    · by_cases h : x = y <;> simp [A', MultiWordRepresentability.corona, h3, h, eq_comm]

/-- The equality case of the source's bound for corona products: if `G₂` is the union of `k`
word-representable graphs one of which is a comparability graph and `μ(G₁) ≤ k`, then
`μ(G₁ ⊙ G₂) ≤ k`. -/
theorem mu_corona_le_of_coverWithComparability {V W : Type u} [Finite V] [Finite W] [Nonempty V]
    [Nonempty W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {k : ℕ} (h₁ : mu G₁ ≤ k)
    (h₂ : CoverWithComparability k G₂) : mu (corona G₁ G₂) ≤ k := by
  obtain ⟨hk, A, a1, a2⟩ := (mu_le_iff G₁ k).1 h₁
  obtain ⟨B, b1, ⟨c, b2⟩, b3⟩ := h₂.covComp
  -- without the edges between `G₁` and the copies
  let L : SimpleGraph V → SimpleGraph W → SimpleGraph (V ⊕ V × W) := fun P Q =>
    (P ⊕g copies V Q)
  refine (mu_le_iff _ _).2 ⟨hk, fun i => if i = c then corona (A i) (B i) else L (A i) (B i),
    fun i => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact (a1 i).corona (h ▸ b2)
    · exact (a1 i).sum (b1 i).copies
  · have key : ∀ i a b, (if i = c then corona (A i) (B i) else L (A i) (B i)).Adj a b ↔
        (L (A i) (B i)).Adj a b ∨ i = c ∧ ((∃ x w, a = .inl x ∧ b = .inr (x, w)) ∨
          ∃ x w, b = .inl x ∧ a = .inr (x, w)) := by
      intro i a b
      by_cases h : i = c <;> rcases a with x | ⟨x, w⟩ <;> rcases b with y | ⟨y, z⟩ <;>
        simp [h, L, corona, copies_adj, eq_comm]
    intro a b
    simp only [key]
    rcases a with x | ⟨x, w⟩ <;> rcases b with y | ⟨y, z⟩
    · simp [corona, L, a2]
    · simp [corona, L, eq_comm]
    · simp [corona, L, eq_comm]
    · simp [corona, L, copies_adj, b3]

/-- The equality case with the lower bound, so `μ(G₁ ⊙ G₂) = max {μ(G₁), μ(G₂)}`. -/
theorem mu_corona_eq_max {V W : Type u} [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (h : CoverWithComparability (max (mu G₁) (mu G₂)) G₂) :
    mu (corona G₁ G₂) = max (mu G₁) (mu G₂) :=
  le_antisymm (mu_corona_le_of_coverWithComparability (le_max_left _ _) h)
    (max_mu_le_mu_corona _ _)

end MultiWordRepresentability
