import Conjectures.EdgeCriticalTreeTriples.GraphFormula

/-!
# Comparison with the usual cover constructions
-/

namespace EdgeCriticalTreeTriples

open Finset

/-- The number of triples meeting a set of `t` vertices among `n`. -/
def coverTriples (n t : ℕ) : ℕ := n.choose 3 - (n - t).choose 3

/-- The number of triangles in the join of a clique on `t` vertices with a balanced complete
bipartite graph on the other `n - t` vertices. -/
def coverTriangles (n t : ℕ) : ℕ :=
  t * ((n - t) / 2 * (n - t - (n - t) / 2)) + t.choose 2 * (n - t) + t.choose 3

variable {α : Type*} {T : SimpleGraph α} {t : ℕ}

/-- All triples meeting a set of `t` vertices form an admissible system. -/
theorem coverTriples_le (hτ : T.vertexCoverNum = (t + 1 : ℕ)) {n : ℕ} (hn : t ≤ n) :
    coverTriples n t ≤ exTriples n T := by
  classical
  obtain ⟨W, -, hW⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := t) (by simpa)
  let H : Finset (Finset (Fin n)) := powersetCard 3 univ \ powersetCard 3 Wᶜ
  have hfree : ExpansionFree T H := by
    refine free_of_cover (W := W) (fun h hh => (mem_powersetCard.1 (mem_sdiff.1 hh).1).2) ?_ ?_
    · rw [hτ, hW]; exact_mod_cast Nat.lt_succ_self t
    · intro h hh
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hh
      by_contra! hcon
      exact h2 (mem_powersetCard.2 ⟨fun v hv => mem_compl.2 fun h' => hcon v h' hv,
        (mem_powersetCard.1 h1).2⟩)
  have h := card_le_exTriples hfree
  rw [card_sdiff_of_subset (powersetCard_mono (subset_univ _)), card_powersetCard,
    card_powersetCard, card_compl, hW, card_univ, Fintype.card_fin] at h
  exact h

/-- An upper bound for the number of triangles of a graph with two independent classes, by the
traces of the triangles on the remaining vertices. -/
lemma card_triangles_le {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ℕ}
    (G : SimpleGraph (ι ⊕ (Fin a ⊕ Fin b))) [DecidableRel G.Adj]
    (hA : ∀ i j, ¬ G.Adj (.inr (.inl i)) (.inr (.inl j)))
    (hB : ∀ i j, ¬ G.Adj (.inr (.inr i)) (.inr (.inr j))) (P : ℕ → ℕ → Finset (Finset ι))
    (hP : ∀ h ∈ G.cliqueFinset 3, h.toLeft ∈ P #h.toRight.toLeft #h.toRight.toRight) :
    #(G.cliqueFinset 3) ≤ #(P 1 1) * (a * b) + #(P 1 0) * a + #(P 0 1) * b + #(P 0 0) := by
  classical
  let A (s : ℕ) : Finset (Finset (Fin a)) := powersetCard s univ
  let B (s : ℕ) : Finset (Finset (Fin b)) := powersetCard s univ
  let Q (s r : ℕ) := P s r ×ˢ (A s ×ˢ B r)
  have hQ : ∀ s r, #(Q s r) = #(P s r) * (a.choose s * b.choose r) := by
    intro s r; simp [Q, A, B, card_product]
  have h1 : #(G.cliqueFinset 3) ≤ #(((Q 1 1 ∪ Q 1 0) ∪ Q 0 1) ∪ Q 0 0) := by
    refine card_le_card_of_injOn (fun h => (h.toLeft, h.toRight.toLeft, h.toRight.toRight)) ?_ ?_
    · intro h hh
      have hcl := (SimpleGraph.mem_cliqueFinset_iff.1 hh).1
      have a1 : #h.toRight.toLeft ≤ 1 := card_le_one.2 fun i hi j hj => by
        by_contra hij
        exact hA i j (hcl (mem_toRight.1 (mem_toLeft.1 hi)) (mem_toRight.1 (mem_toLeft.1 hj))
          (by simpa using hij))
      have a2 : #h.toRight.toRight ≤ 1 := card_le_one.2 fun i hi j hj => by
        by_contra hij
        exact hB i j (hcl (mem_toRight.1 (mem_toRight.1 hi)) (mem_toRight.1 (mem_toRight.1 hj))
          (by simpa using hij))
      have a3 : (h.toLeft, h.toRight.toLeft, h.toRight.toRight) ∈
          Q #h.toRight.toLeft #h.toRight.toRight :=
        mem_product.2 ⟨hP h hh, mem_product.2 ⟨mem_powersetCard.2 ⟨subset_univ _, rfl⟩,
          mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩⟩
      generalize #h.toRight.toLeft = s at a1 a3
      generalize #h.toRight.toRight = r at a2 a3
      simp only [coe_union, Set.mem_union, mem_coe]
      interval_cases s <;> interval_cases r <;> tauto
    · intro h _ h' _ hh
      simp only [Prod.mk.injEq] at hh
      rw [← toLeft_disjSum_toRight (u := h), ← toLeft_disjSum_toRight (u := h.toRight), hh.1, hh.2.1,
        hh.2.2, toLeft_disjSum_toRight, toLeft_disjSum_toRight]
  have h2 := card_union_le ((Q 1 1 ∪ Q 1 0) ∪ Q 0 1) (Q 0 0)
  have h3 := card_union_le (Q 1 1 ∪ Q 1 0) (Q 0 1)
  have h4 := card_union_le (Q 1 1) (Q 1 0)
  simp only [hQ, Nat.choose_one_right, Nat.choose_zero_right, mul_one, one_mul] at h2 h3 h4
  omega

/-- The join of a clique with a complete bipartite graph. -/
def joinGraph (t k₁ k₂ : ℕ) : SimpleGraph (Fin t ⊕ (Fin k₁ ⊕ Fin k₂)) where
  Adj x y := x ≠ y ∧ (x.isLeft ∨ y.isLeft ∨ x.map id Sum.isLeft ≠ y.map id Sum.isLeft)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by have := h.2; tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (t k₁ k₂ : ℕ) : DecidableRel (joinGraph t k₁ k₂).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (x.isLeft ∨ y.isLeft ∨
    x.map id Sum.isLeft ≠ y.map id Sum.isLeft)))

/-- Every triangle of the join meets the clique, so the join is admissible. -/
theorem joinGraph_free (hτ : T.vertexCoverNum = (t + 1 : ℕ)) (k₁ k₂ : ℕ) :
    (triangleExpansion T).Free (joinGraph t k₁ k₂) := by
  classical
  rw [← expansionFree_triangles_iff]
  refine free_of_cover (W := univ.map Function.Embedding.inl) isTripleSystem_triangles ?_ ?_
  · rw [hτ, card_map, card_univ, Fintype.card_fin]; exact_mod_cast Nat.lt_succ_self t
  · intro h hh
    obtain ⟨x, y, z, -, -, -, rfl⟩ := card_eq_three.1 (isTripleSystem_triangles h hh)
    obtain ⟨h1, h2, h3⟩ := mem_triangles.1 hh
    rcases x with x | x | x
    · exact ⟨.inl x, by simp, by simp⟩
    all_goals
      rcases y with y | y | y
      · exact ⟨.inl y, by simp, by simp⟩
      all_goals
        rcases z with z | z | z
        · exact ⟨.inl z, by simp, by simp⟩
        all_goals simp [joinGraph] at h1 h2 h3

/-- The triangles in the join, counted from below. -/
theorem card_joinGraph_ge (t k₁ k₂ : ℕ) : t * (k₁ * k₂) + t.choose 2 * (k₁ + k₂) + t.choose 3 ≤
    #((joinGraph t k₁ k₂).cliqueFinset 3) := by
  classical
  set H := (joinGraph t k₁ k₂).cliqueFinset 3
  have hl : ∀ a b : Fin t, a ≠ b → (joinGraph t k₁ k₂).Adj (.inl a) (.inl b) := by
    intro a b h; simp [joinGraph, h]
  have hr : ∀ (a : Fin t) y, (joinGraph t k₁ k₂).Adj (.inl a) (.inr y) := by
    intro a y; simp [joinGraph]
  -- classify by the vertices outside the clique
  let S₁ := {h ∈ H | ∃ i j, .inr (.inl i) ∈ h ∧ .inr (.inr j) ∈ h}
  let S₂ := {h ∈ H | ∃ y, ∀ x, .inr x ∈ h ↔ x = y}
  let S₃ := {h ∈ H | ∀ x, .inr x ∉ h}
  have c1 : t * (k₁ * k₂) ≤ #S₁ := by
    have h1 : t * (k₁ * k₂) = #(univ : Finset (Fin t × Fin k₁ × Fin k₂)) := by simp
    rw [h1]
    refine card_le_card_of_injOn (fun q => {.inl q.1, .inr (.inl q.2.1), .inr (.inr q.2.2)}) ?_ ?_
    · rintro ⟨w, i, j⟩ -
      exact mem_filter.2 ⟨mem_triangles.2 (by simp [joinGraph]), i, j, by simp, by simp⟩
    · rintro ⟨w, i, j⟩ - ⟨w', i', j'⟩ - h
      simp only [Finset.ext_iff, mem_insert, mem_singleton] at h
      have a1 := (h (.inl w)).1 (.inl rfl)
      have a2 := (h (.inr (.inl i))).1 (.inr (.inl rfl))
      have a3 := (h (.inr (.inr j))).1 (.inr (.inr rfl))
      simp only [reduceCtorEq, or_false, false_or, Sum.inl.injEq, Sum.inr.injEq] at a1 a2 a3
      rw [a1, a2, a3]
  have c2 : t.choose 2 * (k₁ + k₂) ≤ #S₂ := by
    have h1 : t.choose 2 * (k₁ + k₂) =
        #(powersetCard 2 (univ : Finset (Fin t)) ×ˢ (univ : Finset (Fin k₁ ⊕ Fin k₂))) := by simp
    rw [h1]
    refine card_le_card_of_injOn (fun q => insert (.inr q.2) (q.1.map Function.Embedding.inl)) ?_ ?_
    · rintro ⟨e, y⟩ hq
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 (mem_product.1 hq).1).2
      refine mem_filter.2 ⟨?_, y, by simp⟩
      simp only [map_insert, map_singleton]
      exact mem_triangles.2 ⟨(hr a y).symm, (hr b y).symm, hl a b hab⟩
    · rintro ⟨e, y⟩ - ⟨e', y'⟩ - h
      simp only at h
      have h1 : y = y' := by
        have : Sum.inr y ∈ insert (Sum.inr y') (e'.map Function.Embedding.inl :
          Finset (Fin t ⊕ (Fin k₁ ⊕ Fin k₂))) := by rw [← h]; simp
        simpa using this
      subst h1
      have h2 : (e.map Function.Embedding.inl : Finset (Fin t ⊕ (Fin k₁ ⊕ Fin k₂))) =
          e'.map Function.Embedding.inl := by
        rw [← erase_insert (a := Sum.inr y) (s := e.map Function.Embedding.inl) (by simp), h,
          erase_insert (by simp)]
      rw [Finset.map_injective _ h2]
  have c3 : t.choose 3 ≤ #S₃ := by
    have h1 : t.choose 3 = #(powersetCard 3 (univ : Finset (Fin t))) := by simp
    rw [h1]
    refine card_le_card_of_injOn (fun e => e.map Function.Embedding.inl) (fun e he => ?_)
      (Finset.map_injective _).injOn
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 (mem_powersetCard.1 he).2
    refine mem_filter.2 ⟨?_, by simp⟩
    simp only [map_insert, map_singleton]
    exact mem_triangles.2 ⟨hl a b hab, hl a c hac, hl b c hbc⟩
  have d1 : Disjoint S₁ S₂ := disjoint_left.2 fun h h1 h2 => by
    obtain ⟨-, i, j, hi, hj⟩ := mem_filter.1 h1
    obtain ⟨-, y, hy⟩ := mem_filter.1 h2
    have := ((hy _).1 hi).trans ((hy _).1 hj).symm
    simp at this
  have d2 : Disjoint (S₁ ∪ S₂) S₃ := disjoint_left.2 fun h h1 h2 => by
    rcases mem_union.1 h1 with h1 | h1
    · obtain ⟨-, i, j, hi, hj⟩ := mem_filter.1 h1
      exact (mem_filter.1 h2).2 _ hi
    · obtain ⟨-, y, hy⟩ := mem_filter.1 h1
      exact (mem_filter.1 h2).2 _ ((hy y).2 rfl)
  have hsub : S₁ ∪ S₂ ∪ S₃ ⊆ H := by
    simp only [union_subset_iff]
    exact ⟨⟨filter_subset _ _, filter_subset _ _⟩, filter_subset _ _⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1] at this
  omega

/-- The number of triangles in the join. -/
theorem card_joinGraph (t k₁ k₂ : ℕ) : #((joinGraph t k₁ k₂).cliqueFinset 3) =
    t * (k₁ * k₂) + t.choose 2 * (k₁ + k₂) + t.choose 3 := by
  refine le_antisymm ?_ (card_joinGraph_ge t k₁ k₂)
  have h := card_triangles_le (joinGraph t k₁ k₂) (by simp [joinGraph]) (by simp [joinGraph])
    (fun s r => powersetCard (3 - (s + r)) univ) (fun h hh => by
      have h1 := (SimpleGraph.mem_cliqueFinset_iff.1 hh).2
      have h2 := card_toLeft_add_card_toRight (u := h)
      have h3 := card_toLeft_add_card_toRight (u := h.toRight)
      exact mem_powersetCard.2 ⟨subset_univ _, by omega⟩)
  simp only [card_powersetCard, card_univ, Fintype.card_fin, Nat.reduceAdd, Nat.reduceSub,
    Nat.choose_one_right] at h
  rw [Nat.mul_add]; omega

/-- The join with a balanced bipartite graph has `coverTriangles n t` triangles. -/
theorem card_joinGraph_balanced (n t : ℕ) :
    #((joinGraph t ((n - t) / 2) (n - t - (n - t) / 2)).cliqueFinset 3) = coverTriangles n t := by
  rw [card_joinGraph, coverTriangles,
    show (n - t) / 2 + (n - t - (n - t) / 2) = n - t by omega]

/-- The clique joined to a balanced complete bipartite graph gives a lower bound. -/
theorem coverTriangles_le (hτ : T.vertexCoverNum = (t + 1 : ℕ)) {n : ℕ} (hn : t ≤ n) :
    coverTriangles n t ≤ exTriangles n T := by
  have h1 := card_le_exTriangles _ (joinGraph_free hτ ((n - t) / 2) (n - t - (n - t) / 2))
  rw [card_joinGraph_balanced, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin,
    show t + ((n - t) / 2 + (n - t - (n - t) / 2)) = n by omega] at h1
  exact h1

lemma choose_three_add (m : ℕ) : ∀ t, m.choose 3 + t * m.choose 2 ≤ (m + t).choose 3 := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : (m + (t + 1)).choose 3 = (m + t).choose 2 + (m + t).choose 3 := rfl
    have h2 : m.choose 2 ≤ (m + t).choose 2 := Nat.choose_le_choose 2 (Nat.le_add_right _ _)
    rw [h1, Nat.add_mul]; omega

variable [Fintype α] [DecidableEq α]

/-- **The cover construction is optimal up to a linear term, for triples.** -/
theorem exTriples_sub_cover (hT : T.IsTree) (ht : 1 ≤ t) (hτ : T.vertexCoverNum = (t + 1 : ℕ))
    (hσ : crosscutNum T = (t + 1 : ℕ)) (he : ∃ e, IsCriticalEdge T e) :
    ∃ C n₀ : ℕ, ∀ n, n₀ ≤ n → coverTriples n t ≤ exTriples n T ∧
      exTriples n T ≤ coverTriples n t + C * n := by
  obtain ⟨a, b, n₀, h⟩ := exTriples_formula hT ht hτ hσ he
  let c : ℝ := |a| + |b| + t * (2 * t + 1) / 2
  refine ⟨⌈c⌉₊, n₀ + t + 1, fun n hn => ⟨coverTriples_le hτ (by omega), ?_⟩⟩
  have h1 : t * (n - t).choose 2 ≤ coverTriples n t := by
    have := choose_three_add (n - t) t
    rw [Nat.sub_add_cancel (by omega)] at this
    unfold coverTriples; omega
  have h1' : (t * (n - t).choose 2 : ℝ) ≤ coverTriples n t := by exact_mod_cast h1
  rw [Nat.cast_choose_two, Nat.cast_sub (by omega : t ≤ n)] at h1'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2 := h n (by omega)
  have h3 : c * n ≤ ⌈c⌉₊ * n := by gcongr; exact Nat.le_ceil _
  have h4 : a * n ≤ |a| * n := by gcongr; exact le_abs_self a
  have h5 : b ≤ |b| * n := (le_abs_self b).trans (le_mul_of_one_le_right (abs_nonneg b) hn1)
  have h6 : (0 : ℝ) ≤ t * (t * (t + 1)) := by positivity
  have h7 : c * n = |a| * n + |b| * n + t * (2 * t + 1) / 2 * n := by simp only [c]; ring
  have : (exTriples n T : ℝ) ≤ coverTriples n t + ⌈c⌉₊ * n := by linarith
  exact_mod_cast this

/-- **The cover construction is optimal up to a linear term, for triangles.** -/
theorem exTriangles_sub_cover (hT : T.IsTree) (ht : 1 ≤ t) (hτ : T.vertexCoverNum = (t + 1 : ℕ))
    (hσ : crosscutNum T = (t + 1 : ℕ)) (he : ∃ e, IsCriticalEdge T e) :
    ∃ C n₀ : ℕ, ∀ n, n₀ ≤ n → coverTriangles n t ≤ exTriangles n T ∧
      exTriangles n T ≤ coverTriangles n t + C * n := by
  obtain ⟨a, b₀, b₁, n₀, h⟩ := exTriangles_formula hT ht hτ hσ he
  let c : ℝ := |a| + (|b₀| + |b₁|) + (t * t / 2 + t / 4)
  refine ⟨⌈c⌉₊, n₀ + t + 1, fun n hn => ⟨coverTriangles_le hτ (by omega), ?_⟩⟩
  have h1 : t * (n - t) ^ 2 ≤ 4 * coverTriangles n t + t := by
    have h2 : (n - t) ^ 2 ≤ 4 * ((n - t) / 2 * (n - t - (n - t) / 2)) + 1 := by
      generalize n - t = s
      rcases Nat.even_or_odd' s with ⟨c, rfl | rfl⟩
      · rw [show 2 * c / 2 = c by omega, show 2 * c - c = c by omega]; nlinarith
      · rw [show (2 * c + 1) / 2 = c by omega, show 2 * c + 1 - c = c + 1 by omega]; nlinarith
    calc t * (n - t) ^ 2 ≤ t * (4 * ((n - t) / 2 * (n - t - (n - t) / 2)) + 1) := by gcongr
      _ = 4 * (t * ((n - t) / 2 * (n - t - (n - t) / 2))) + t := by ring
      _ ≤ _ := by unfold coverTriangles; omega
  have h1' : (t * ((n - t : ℕ) : ℝ) ^ 2 : ℝ) ≤ 4 * coverTriangles n t + t := by exact_mod_cast h1
  rw [Nat.cast_sub (by omega : t ≤ n)] at h1'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2 := h n (by omega)
  have h3 : c * n ≤ ⌈c⌉₊ * n := by gcongr; exact Nat.le_ceil _
  have h4 : a * n ≤ |a| * n := by gcongr; exact le_abs_self a
  have h5 : (if Even n then b₀ else b₁) ≤ (|b₀| + |b₁|) * n := by
    have h6 : (if Even n then b₀ else b₁) ≤ |b₀| + |b₁| := by
      split_ifs <;> linarith [le_abs_self b₀, le_abs_self b₁, abs_nonneg b₀, abs_nonneg b₁]
    exact h6.trans (le_mul_of_one_le_right (by positivity) hn1)
  have h6 : (0 : ℝ) ≤ t * (t * t) := by positivity
  have h8 : (t : ℝ) * 1 ≤ t * n := by gcongr
  have h7 : c * n = |a| * n + (|b₀| + |b₁|) * n + (t * t / 2 + t / 4) * n := by simp only [c]; ring
  have : (exTriangles n T : ℝ) ≤ coverTriangles n t + ⌈c⌉₊ * n := by linarith
  exact_mod_cast this

end EdgeCriticalTreeTriples
