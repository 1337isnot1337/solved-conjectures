import Conjectures.PolynomialRemovalThresholdsDense.Box
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Random samples of a graph

Two facts about a random tuple of vertices of a graph `G`. If every map `V(G) → V(F)` has many bad
edges, then the sampled graph is homomorphic to `F` only with exponentially small probability. If
`G` has large minimum degree, then so has the sampled graph, up to exponentially small probability.
Probabilities are written as numbers of tuples.
-/

namespace PolynomialRemovalThresholdsDense

open SimpleGraph Finset

section Colour

variable {V X : Type*} (G : SimpleGraph V) (F : SimpleGraph X)

/-- The sampled graph on `Fin m` has a homomorphism to `F` that respects the lists `L`. -/
def ListCol (L : V → Finset X) {m : ℕ} (s : Fin m → V) : Prop :=
  ∃ col : Fin m → X, (∀ i, col i ∈ L (s i)) ∧
    ∀ i j, G.Adj (s i) (s j) → F.Adj (col i) (col j)

open Classical in
/-- The lists after the vertex `v` has got the colour `c`. -/
noncomputable def shrink (L : V → Finset X) (v : V) (c : X) (w : V) : Finset X :=
  if G.Adj v w then (L w).filter fun c' => F.Adj c c' else L w

variable {G F}

open Classical in
theorem shrink_subset (L : V → Finset X) (v : V) (c : X) (w : V) : shrink G F L v c w ⊆ L w := by
  unfold shrink
  split_ifs
  · exact filter_subset _ _
  · exact Subset.rfl

theorem ListCol.mono {L L' : V → Finset X} (h : ∀ v, L v ⊆ L' v) {m : ℕ} {s : Fin m → V}
    (hs : ListCol G F L s) : ListCol G F L' s :=
  let ⟨col, h1, h2⟩ := hs
  ⟨col, fun i => h _ (h1 i), h2⟩

open Classical in
theorem ListCol.step {L : V → Finset X} {m : ℕ} {v : V} {s : Fin m → V}
    (h : ListCol G F L ((0 : Fin (m + 1)).insertNth v s)) :
    ∃ c ∈ L v, ListCol G F (shrink G F L v c) s := by
  obtain ⟨col, h1, h2⟩ := h
  refine ⟨col 0, by simpa using h1 0, fun i => col i.succ, fun i => ?_, fun i j hij => ?_⟩
  · have a1 := h1 i.succ
    simp only [Fin.insertNth_zero', Fin.cons_succ] at a1
    unfold shrink
    split_ifs with h
    · exact mem_filter.2 ⟨a1, h2 0 i.succ (by simpa using h)⟩
    · exact a1
  · exact h2 i.succ j.succ (by simpa using hij)

variable [Fintype V]

open Classical in
theorem sum_shrink_le (L : V → Finset X) (v : V) (c : X) :
    ∑ w, (shrink G F L v c w).card +
      (univ.filter fun w => G.Adj v w ∧ ∃ c' ∈ L w, ¬ F.Adj c c').card ≤ ∑ w, (L w).card := by
  rw [card_filter, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  split_ifs with h
  · obtain ⟨h1, c', h2, h3⟩ := h
    refine card_lt_card ⟨shrink_subset L v c w, fun h => ?_⟩
    have := h h2
    simp only [shrink, h1, ite_true, mem_filter] at this
    exact h3 this.2
  · exact card_le_card (shrink_subset L v c w)

/-- Every colour of `v` in its list shrinks the lists by at least `t` in total. -/
def Useful (G : SimpleGraph V) (F : SimpleGraph X) (t : ℝ) (L : V → Finset X) (v : V) : Prop :=
  ∀ c ∈ L v, (∑ w, (shrink G F L v c w).card : ℝ) + t ≤ ∑ w, ((L w).card : ℝ)

open Classical in
/-- If every map `V → X` has at least `3 η n²` bad ordered pairs, at least `η n` vertices are
useful. -/
theorem card_useful_ge [Nonempty V] {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hfar : ∀ φ : V → X, 3 * η * (Fintype.card V : ℝ) ^ 2 ≤
      (univ.filter fun x : V × V => G.Adj x.1 x.2 ∧ ¬ F.Adj (φ x.1) (φ x.2)).card)
    (L : V → Finset X) :
    η * Fintype.card V ≤ (univ.filter (Useful G F (η * Fintype.card V) L)).card := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  set A := univ.filter (Useful G F (η * n) L) with hA
  by_contra hlt
  push Not at hlt
  have hbad : ∀ v, v ∉ A → ∃ c ∈ L v,
      ((univ.filter fun w => G.Adj v w ∧ ∃ c' ∈ L w, ¬ F.Adj c c').card : ℝ) ≤ η * n := by
    intro v hv
    simp only [hA, mem_filter, mem_univ, true_and, Useful] at hv
    push Not at hv
    obtain ⟨c, hc, h⟩ := hv
    refine ⟨c, hc, ?_⟩
    have h1 := sum_shrink_le (G := G) (F := F) L v c
    have h2 : (∑ w, ((shrink G F L v c w).card : ℝ)) +
        ((univ.filter fun w => G.Adj v w ∧ ∃ c' ∈ L w, ¬ F.Adj c c').card : ℝ) ≤
          ∑ w, ((L w).card : ℝ) := by exact_mod_cast h1
    linarith
  by_cases hall : ∀ v, v ∈ A
  · have : A = univ := eq_univ_iff_forall.2 hall
    rw [this, card_univ (α := V), ← hndef] at hlt
    nlinarith
  push Not at hall
  obtain ⟨v₀, hv₀⟩ := hall
  obtain ⟨c₀, -, -⟩ := hbad v₀ hv₀
  let φ : V → X := fun v => if h : v ∈ A then c₀ else (hbad v h).choose
  have hφ : ∀ v, v ∉ A → φ v ∈ L v ∧
      ((univ.filter fun w => G.Adj v w ∧ ∃ c' ∈ L w, ¬ F.Adj (φ v) c').card : ℝ) ≤ η * n := by
    intro v hv
    simp only [φ, hv, dite_false]
    exact (hbad v hv).choose_spec
  have h1 : (univ.filter fun x : V × V => G.Adj x.1 x.2 ∧ ¬ F.Adj (φ x.1) (φ x.2)) ⊆
      (A ×ˢ univ ∪ univ ×ˢ A) ∪ Aᶜ.biUnion fun v =>
        {v} ×ˢ univ.filter fun w => G.Adj v w ∧ ∃ c' ∈ L w, ¬ F.Adj (φ v) c' := by
    rintro ⟨v, w⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    by_cases hv : v ∈ A
    · exact mem_union_left _ (mem_union_left _ (by simp [hv]))
    by_cases hw : w ∈ A
    · exact mem_union_left _ (mem_union_right _ (by simp [hw]))
    refine mem_union_right _ (mem_biUnion.2 ⟨v, mem_compl.2 hv, ?_⟩)
    simp only [mem_product, mem_singleton, mem_filter, mem_univ, true_and]
    exact ⟨h.1, φ w, (hφ w hw).1, h.2⟩
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_biUnion_le))
  have h3 : ((univ.filter fun x : V × V => G.Adj x.1 x.2 ∧ ¬ F.Adj (φ x.1) (φ x.2)).card : ℝ) ≤
      (A.card * n + n * A.card) + ∑ v ∈ Aᶜ, ((univ.filter fun w =>
        G.Adj v w ∧ ∃ c' ∈ L w, ¬ F.Adj (φ v) c').card : ℝ) := by
    simp only [card_product, card_univ, card_singleton, one_mul] at h2
    rw [hndef]
    exact_mod_cast h2
  have h4 : ∑ v ∈ Aᶜ, ((univ.filter fun w =>
      G.Adj v w ∧ ∃ c' ∈ L w, ¬ F.Adj (φ v) c').card : ℝ) ≤ n * (η * n) := by
    refine (sum_le_card_nsmul _ _ (η * n) fun v hv => (hφ v (mem_compl.1 hv)).2).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ Aᶜ)) (by positivity)
  have h5 := hfar φ
  nlinarith

open Classical in
/-- The number of samples of size `m` that are homomorphic to `F` with colours from lists of total
size less than `j η n`. -/
theorem card_listCol_le [Nonempty V] [Fintype X] {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hfar : ∀ φ : V → X, 3 * η * (Fintype.card V : ℝ) ^ 2 ≤
      (univ.filter fun x : V × V => G.Adj x.1 x.2 ∧ ¬ F.Adj (φ x.1) (φ x.2)).card) (m : ℕ) :
    ∀ (j : ℕ) (L : V → Finset X), ∑ w, ((L w).card : ℝ) < j * (η * Fintype.card V) →
      ((univ.filter fun s : Fin m → V => ListCol G F L s).card : ℝ) ≤
        (2 * (Fintype.card X + 1)) ^ j * ((1 - η / 2) * Fintype.card V) ^ m := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hB : 0 ≤ (1 - η / 2) * n := by
    have : 0 ≤ 1 - η / 2 := by linarith
    positivity
  have hK : (1 : ℝ) ≤ 2 * (Fintype.card X + 1) := by
    linarith [(Nat.cast_nonneg (Fintype.card X) : (0 : ℝ) ≤ Fintype.card X)]
  induction m with
  | zero =>
    intro j L _
    rw [pow_zero, mul_one]
    refine le_trans ?_ (one_le_pow₀ hK)
    have := card_le_univ (univ.filter fun s : Fin 0 → V => ListCol G F L s)
    exact_mod_cast this.trans (by simp)
  | succ m ih =>
    intro j L hL
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
      rw [h, Nat.cast_zero, zero_mul] at hL
      exact absurd hL (not_lt.2 (sum_nonneg fun _ _ => Nat.cast_nonneg _))
    set K : ℝ := 2 * (Fintype.card X + 1) with hKdef
    set Q : ℝ := K ^ (j + 1) * ((1 - η / 2) * n) ^ m with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have h1 : ∀ v, ((univ.filter fun s : Fin m → V =>
        ListCol G F L ((0 : Fin (m + 1)).insertNth v s)).card : ℝ) ≤
          if Useful G F (η * n) L v then Q / 2 else Q := by
      intro v
      split_ifs with hv
      · have h2 : (univ.filter fun s : Fin m → V =>
            ListCol G F L ((0 : Fin (m + 1)).insertNth v s)) ⊆
            (L v).biUnion fun c => univ.filter fun s : Fin m → V =>
              ListCol G F (shrink G F L v c) s := by
          intro s hs
          obtain ⟨c, hc, h⟩ := (mem_filter.1 hs).2.step
          exact mem_biUnion.2 ⟨c, hc, mem_filter.2 ⟨mem_univ _, h⟩⟩
        have h3 : ((univ.filter fun s : Fin m → V =>
            ListCol G F L ((0 : Fin (m + 1)).insertNth v s)).card : ℝ) ≤
            ∑ c ∈ L v, ((univ.filter fun s : Fin m → V =>
              ListCol G F (shrink G F L v c) s).card : ℝ) := by
          exact_mod_cast (card_le_card h2).trans card_biUnion_le
        refine h3.trans ((sum_le_card_nsmul _ _ (K ^ j * ((1 - η / 2) * n) ^ m)
          fun c hc => ih j _ ?_).trans ?_)
        · have := hv c hc
          push_cast at hL
          linarith
        · rw [nsmul_eq_mul, hQ, pow_succ]
          have h4 : ((L v).card : ℝ) ≤ K / 2 := by
            have : ((L v).card : ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ _
            rw [hKdef]; linarith
          calc ((L v).card : ℝ) * (K ^ j * ((1 - η / 2) * n) ^ m)
              ≤ K / 2 * (K ^ j * ((1 - η / 2) * n) ^ m) := by gcongr
            _ = _ := by ring
      · refine le_trans ?_ (ih (j + 1) L hL)
        have : (univ.filter fun s : Fin m → V =>
            ListCol G F L ((0 : Fin (m + 1)).insertNth v s)) ⊆
            univ.filter fun s : Fin m → V => ListCol G F L s := by
          intro s hs
          obtain ⟨c, hc, h⟩ := (mem_filter.1 hs).2.step
          exact mem_filter.2 ⟨mem_univ _, h.mono (shrink_subset L v c)⟩
        exact_mod_cast card_le_card this
    rw [card_filter_insertNth 0]
    push_cast
    refine (sum_le_sum fun v _ => h1 v).trans ?_
    have h5 : ∀ v, (if Useful G F (η * n) L v then Q / 2 else Q) =
        Q - Q / 2 * if Useful G F (η * n) L v then 1 else 0 := by
      intro v; split_ifs <;> ring
    simp_rw [h5]
    have h8 : ∑ v, Q / 2 * (if Useful G F (η * n) L v then (1 : ℝ) else 0) =
        Q / 2 * ((univ.filter (Useful G F (η * n) L)).card : ℝ) := by
      rw [← mul_sum, sum_boole]
    rw [sum_sub_distrib, h8, sum_const, card_univ, nsmul_eq_mul]
    have h6 := card_useful_ge hη hη1 hfar L
    rw [← hndef] at h6 ⊢
    have h7 : Q / 2 * (η * n) ≤ Q / 2 * ((univ.filter (Useful G F (η * n) L)).card : ℝ) := by
      gcongr
    calc _ ≤ n * Q - Q / 2 * (η * n) := by linarith
      _ = _ := by rw [hQ]; ring

end Colour

section Degree

variable {V : Type*} [Fintype V]

theorem exp_le_one_sub {u : ℝ} (h1 : u ≤ 1 / 2) :
    Real.exp (-(u + 2 * u ^ 2)) ≤ 1 - u := by
  have hp : 0 < 1 - u := by linarith
  rw [← Real.le_log_iff_exp_le hp]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  have : (1 - u)⁻¹ ≤ 1 + (u + 2 * u ^ 2) := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg (sq_nonneg u) (by linarith : (0 : ℝ) ≤ 1 - 2 * u)]
  linarith

open Classical in
/-- Few tuples meet a set of density at least `γ + c` in less than `γ (m + 1)` places. -/
theorem card_few_le (A : Finset V) {γ c : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hc : 0 < c)
    (hc1 : c ≤ 1) (hA : (γ + c) * Fintype.card V ≤ A.card) (m : ℕ) :
    ((univ.filter fun s : Fin m → V =>
      ((univ.filter fun i => s i ∈ A).card : ℝ) < γ * (m + 1)).card : ℝ) ≤
        (Fintype.card V : ℝ) ^ m * Real.exp (1 - c ^ 2 / 8 * m) := by
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn : 0 ≤ n := Nat.cast_nonneg _
  set u := c / 4 with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 4 := by rw [hu]; linarith
  set x := 1 - u with hx
  have hx0 : 0 < x := by rw [hx]; linarith
  set B := univ.filter fun s : Fin m → V =>
      ((univ.filter fun i => s i ∈ A).card : ℝ) < γ * (m + 1)
  let f : V → ℝ := fun v => if v ∈ A then x else 1
  have hf0 : ∀ v, 0 ≤ f v := fun v => by simp only [f]; split_ifs <;> linarith
  have hsum : ∑ v, f v ≤ n * Real.exp (-((γ + c) * u)) := by
    have e : ∀ v, f v = 1 - u * if v ∈ A then 1 else 0 := fun v => by
      simp only [f, hx]; split_ifs <;> ring
    simp_rw [e]
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, sum_boole, mul_one,
      filter_mem_eq_inter, univ_inter]
    calc n - u * A.card ≤ n - u * ((γ + c) * n) := by gcongr
      _ = n * (-((γ + c) * u) + 1) := by ring
      _ ≤ _ := by gcongr; exact Real.add_one_le_exp _
  have h1 : ∀ s ∈ B, Real.exp (-(u + 2 * u ^ 2) * (γ * (m + 1))) ≤ ∏ i, f (s i) := by
    intro s hs
    have hs' := (mem_filter.1 hs).2
    have e : ∏ i, f (s i) = x ^ (univ.filter fun i => s i ∈ A).card := by
      simp only [f]
      rw [prod_ite, prod_const, prod_const_one, mul_one]
    rw [e]
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_one_sub (by linarith)) _)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have : 0 ≤ u + 2 * u ^ 2 := by positivity
    nlinarith
  have h2 : (B.card : ℝ) * Real.exp (-(u + 2 * u ^ 2) * (γ * (m + 1))) ≤
      (n * Real.exp (-((γ + c) * u))) ^ m := by
    calc _ = ∑ _s ∈ B, Real.exp (-(u + 2 * u ^ 2) * (γ * (m + 1))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ B, ∏ i, f (s i) := sum_le_sum h1
      _ ≤ ∑ s : Fin m → V, ∏ i, f (s i) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ => prod_nonneg fun i _ => hf0 _
      _ = (∑ v, f v) ^ m := (Fintype.sum_pow f m).symm
      _ ≤ _ := by gcongr
  rw [← le_div_iff₀ (Real.exp_pos _)] at h2
  refine h2.trans ?_
  rw [mul_pow, ← Real.exp_nat_mul, mul_div_assoc, ← Real.exp_sub]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e : (m : ℝ) * (-((γ + c) * u)) - -(u + 2 * u ^ 2) * (γ * (m + 1)) =
      -(c * u) * m + 2 * u ^ 2 * γ * m + (u + 2 * u ^ 2) * γ := by ring
  rw [e]
  have h3 : 2 * u ^ 2 * γ * m ≤ 2 * u ^ 2 * m := by
    have : 0 ≤ 2 * u ^ 2 * m := by positivity
    nlinarith
  have h4 : (u + 2 * u ^ 2) * γ ≤ 1 := by
    have h5 : u + 2 * u ^ 2 ≤ 1 := by nlinarith
    have h6 : 0 ≤ u + 2 * u ^ 2 := by positivity
    nlinarith
  have h5 : -(c * u) * m + 2 * u ^ 2 * m = -(c ^ 2 / 8) * m := by rw [hu]; ring
  linarith

open Classical in
/-- Few samples have a vertex of degree less than `γ (m + 1)`. -/
theorem card_lowDegree_le (G : SimpleGraph V) {γ c : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hc : 0 < c)
    (hc1 : c ≤ 1) (hd : ∀ v, (γ + c) * Fintype.card V ≤ G.degree v) (m : ℕ) :
    ((univ.filter fun s : Fin (m + 1) → V => ∃ i,
      ((univ.filter fun j => G.Adj (s i) (s j)).card : ℝ) < γ * (m + 1)).card : ℝ) ≤
        (m + 1) * ((Fintype.card V : ℝ) ^ (m + 1) * Real.exp (1 - c ^ 2 / 8 * m)) := by
  have h1 : (univ.filter fun s : Fin (m + 1) → V => ∃ i,
      ((univ.filter fun j => G.Adj (s i) (s j)).card : ℝ) < γ * (m + 1)) ⊆
      univ.biUnion fun i : Fin (m + 1) => univ.filter fun s : Fin (m + 1) → V =>
        ((univ.filter fun j => G.Adj (s i) (s j)).card : ℝ) < γ * (m + 1) := by
    intro s hs
    obtain ⟨i, hi⟩ := (mem_filter.1 hs).2
    exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  have h2 : ∀ i : Fin (m + 1), ((univ.filter fun s : Fin (m + 1) → V =>
      ((univ.filter fun j => G.Adj (s i) (s j)).card : ℝ) < γ * (m + 1)).card : ℝ) ≤
        (Fintype.card V : ℝ) ^ (m + 1) * Real.exp (1 - c ^ 2 / 8 * m) := by
    intro i
    rw [card_filter_insertNth i]
    push_cast
    have h3 : ∀ v, ((univ.filter fun s : Fin m → V =>
        ((univ.filter fun j => G.Adj ((i.insertNth v s : Fin (m + 1) → V) i)
          ((i.insertNth v s : Fin (m + 1) → V) j)).card : ℝ) < γ * (m + 1)).card : ℝ) ≤
        (Fintype.card V : ℝ) ^ m * Real.exp (1 - c ^ 2 / 8 * m) := by
      intro v
      refine le_trans ?_ (card_few_le (G.neighborFinset v) hγ hγ1 hc hc1
        (by rw [card_neighborFinset_eq_degree]; exact hd v) m)
      norm_cast
      refine card_le_card fun s hs => ?_
      simp only [mem_filter, mem_univ, true_and, Fin.insertNth_apply_same] at hs ⊢
      refine lt_of_le_of_lt ?_ hs
      norm_cast
      refine card_le_card_of_injOn i.succAbove (fun j hj => ?_)
        fun _ _ _ _ h => Fin.succAbove_right_injective h
      simpa using hj
    refine (sum_le_card_nsmul _ _ _ fun v _ => h3 v).trans (le_of_eq ?_)
    rw [card_univ, nsmul_eq_mul]
    ring
  calc _ ≤ ∑ i : Fin (m + 1), ((univ.filter fun s : Fin (m + 1) → V =>
        ((univ.filter fun j => G.Adj (s i) (s j)).card : ℝ) < γ * (m + 1)).card : ℝ) := by
        exact_mod_cast (card_le_card h1).trans card_biUnion_le
    _ ≤ _ := (sum_le_card_nsmul _ _ _ fun i _ => h2 i).trans (le_of_eq (by
        rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring))

end Degree

end PolynomialRemovalThresholdsDense
