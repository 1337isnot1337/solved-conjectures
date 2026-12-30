import Conjectures.MultiWordRepresentability.Cover
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Basic.Finite.Sum

/-!
# Coverings of products and disjoint unions

The upper and lower bounds of Kenkireth, Sajith and Sasidharan for the lexicographic and the
corona product are proved here, together with the coverings used for Questions 1 and 3.
All graphs have at least one vertex.
-/

namespace MultiWordRepresentability

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

/-- **(F3)** The lexicographic product of a word-representable graph and a comparability
graph is word-representable. -/
theorem Semi.lex {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (h₁ : Semi G₁)
    (h₂ : IsComparability G₂) : Semi (lex G₁ G₂) := by
  obtain ⟨T, h1, h2, h3⟩ := isComparability_iff.1 h₂
  refine semi_of_blowup Prod.fst h₁ (fun a b => a.1 = b.1 ∧ T a.2 b.2) (fun _ _ h => h.1)
    (fun a h => h1 _ h.2) (fun _ _ _ h h' => ⟨h.1.trans h'.1, h2 _ _ _ h.2 h'.2⟩) fun a b => ?_
  simp only [MultiWordRepresentability.lex, h3, eq_comm (a := b.1)]
  tauto

/-- One copy of `G` for every element of `V`. -/
def copies (V : Type u) (G : SimpleGraph W) : SimpleGraph (V × W) := lex ⊥ G

theorem copies_adj {G : SimpleGraph W} {a b : V × W} :
    (copies V G).Adj a b ↔ a.1 = b.1 ∧ G.Adj a.2 b.2 := by simp [copies, lex]

theorem Semi.copies {G : SimpleGraph W} (h : Semi G) :
    Semi (copies V G) := by
  refine semi_of_fibres Prod.fst (fun a b h => (copies_adj.1 h).1) fun i => ?_
  convert h.comap fun a : {a : V × W | a.1 = i} => a.1.2 using 1
  ext a b
  simp only [comap_adj, Function.Embedding.subtype_apply, copies_adj]
  exact ⟨fun h => h.2, fun h => ⟨a.2.trans b.2.symm, h⟩⟩

section Lex

variable [Finite V] [Finite W] [Nonempty V] [Nonempty W] (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)

omit [Finite V] [Finite W] [Nonempty V] [Nonempty W] in
theorem lex_comap_left (w : W) : (lex G₁ G₂).comap (fun v => (v, w)) = G₁ := by
  ext x y; simp [lex]

omit [Finite V] [Finite W] [Nonempty V] [Nonempty W] in
theorem lex_comap_right (v : V) : (lex G₁ G₂).comap (fun w => (v, w)) = G₂ := by
  ext x y; simp [lex]

/-- `max {μ(G₁), μ(G₂)} ≤ μ(G₁ ∘ G₂)`. -/
theorem max_mu_le_mu_lex : max (mu G₁) (mu G₂) ≤ mu (lex G₁ G₂) := by
  refine max_le ?_ ?_
  · simpa only [lex_comap_left] using
      mu_comap_le (lex G₁ G₂) fun v => (v, Classical.arbitrary W)
  · simpa only [lex_comap_right] using
      mu_comap_le (lex G₁ G₂) fun w => (Classical.arbitrary V, w)

/-- `μ(G₁ ∘ G₂) ≤ μ(G₁) + μ(G₂)`. -/
theorem mu_lex_le_add : mu (lex G₁ G₂) ≤ mu G₁ + mu G₂ := by
  obtain ⟨H, h1, h2⟩ := mu_cov G₁
  obtain ⟨K, k1, k2⟩ := mu_cov G₂
  refine (mu_le_iff _ _).2 ⟨Nat.add_pos_left (mu_pos G₁) _,
    cov_of_fintype (ι := Fin (mu G₁) ⊕ Fin (mu G₂)) (by simp)
      (Sum.elim (fun i => (H i).comap Prod.fst) fun j => copies V (K j)) ?_ fun a b => ?_⟩
  · rintro (i | j)
    · exact (h1 i).comap _
    · exact (k1 j).copies
  · simp only [lex, h2, k2, Sum.exists, Sum.elim_inl, Sum.elim_inr, copies_adj, comap_adj,
      exists_and_left]

/-- If `c(G₂) ≤ max {μ(G₁), μ(G₂)}`, then `μ(G₁ ∘ G₂) = max {μ(G₁), μ(G₂)}`. -/
theorem mu_lex_eq_max (h : cc G₂ ≤ max (mu G₁) (mu G₂)) :
    mu (lex G₁ G₂) = max (mu G₁) (mu G₂) := by
  refine le_antisymm ?_ (max_mu_le_mu_lex G₁ G₂)
  obtain ⟨h0, H, h1, h2⟩ := (mu_le_iff G₁ _).1 (le_max_left (mu G₁) (mu G₂))
  obtain ⟨-, K, k1, k2⟩ := (cc_le_iff G₂ _).1 h
  refine (mu_le_iff _ _).2 ⟨h0, fun i => lex (H i) (K i), fun i => (h1 i).lex (k1 i), fun a b => ?_⟩
  simp only [lex, h2, k2, exists_or, exists_and_left]

end Lex

section Special

variable [Finite V] [Finite W] [Nonempty V] [Nonempty W] {G₁ : SimpleGraph V}
  {G₂ : SimpleGraph W}

/-- If `G₁` is word-representable and `G₂` is covered by a star and `m` word-representable
graphs, then `μ(G₁ ∘ G₂) ≤ m + 1`. -/
theorem mu_lex_le_of_star (h₁ : Semi G₁) (u : W) {m : ℕ} (J : Fin m → SimpleGraph W)
    (hJ : ∀ j, Semi (J j)) (hG : ∀ x y, G₂.Adj x y ↔ (star G₂ u).Adj x y ∨ ∃ j, (J j).Adj x y) :
    mu (lex G₁ G₂) ≤ m + 1 := by
  refine (mu_le_iff _ _).2 ⟨Nat.succ_pos _, cov_of_fintype (ι := Option (Fin m)) (by simp)
    (fun i => i.elim (lex G₁ (star G₂ u)) fun j => copies V (J j)) ?_ fun a b => ?_⟩
  · rintro (_ | j)
    · exact h₁.lex (isComparability_star _ _)
    · exact (hJ j).copies
  · simp only [Option.exists, Option.elim_none, Option.elim_some, copies_adj, exists_and_left]
    change G₁.Adj a.1 b.1 ∨ a.1 = b.1 ∧ G₂.Adj a.2 b.2 ↔
      (G₁.Adj a.1 b.1 ∨ a.1 = b.1 ∧ (star G₂ u).Adj a.2 b.2) ∨ _
    rw [hG a.2 b.2]
    tauto

/-- If `G₁` and `G₂` become word-representable when a vertex is deleted, then
`μ(G₁ ∘ G₂) ≤ 3`. This is the direct covering in the answer to Question 3; the copy of
`M - v` on `V_u` is moved from the first to the third graph. -/
theorem mu_lex_le_three (u : V) (v : W) (h₁ : Semi (G₁.induce {x | x ≠ u}))
    (h₂ : Semi (G₂.induce {x | x ≠ v})) : mu (lex G₁ G₂) ≤ 3 := by
  let A := (G₁.induce {x | x ≠ u}).map (Function.Embedding.subtype _)
  let B := (G₂.induce {x | x ≠ v}).map (Function.Embedding.subtype _)
  have hA : ∀ x y, G₁.Adj x y ↔ A.Adj x y ∨ (star G₁ u).Adj x y := by
    intro x y
    simp only [A, SimpleGraph.map_adj, star]
    constructor
    · intro h
      by_cases hx : x = u ∨ y = u
      · exact .inr ⟨h, hx⟩
      · push Not at hx
        exact .inl ⟨⟨x, hx.1⟩, ⟨y, hx.2⟩, h, rfl, rfl⟩
    · rintro (⟨a, b, h, rfl, rfl⟩ | h)
      · exact h
      · exact h.1
  have hB : ∀ x y, G₂.Adj x y ↔ B.Adj x y ∨ (star G₂ v).Adj x y := by
    intro x y
    simp only [B, SimpleGraph.map_adj, star]
    constructor
    · intro h
      by_cases hx : x = v ∨ y = v
      · exact .inr ⟨h, hx⟩
      · push Not at hx
        exact .inl ⟨⟨x, hx.1⟩, ⟨y, hx.2⟩, h, rfl, rfl⟩
    · rintro (⟨a, b, h, rfl, rfl⟩ | h)
      · exact h
      · exact h.1
  refine (mu_le_iff _ _).2 ⟨Nat.succ_pos _, ![lex A (star G₂ v), lex (star G₁ u) (star G₂ v),
    copies V B], fun i => ?_, fun a b => ?_⟩
  · have hs := isComparability_star G₂ v
    fin_cases i
    · exact (h₁.map _).lex hs
    · exact (isComparability_star G₁ u).semi.lex hs
    · exact (h₂.map _).copies
  · rw [Fin.exists_fin_succ, Fin.exists_fin_two]
    change G₁.Adj a.1 b.1 ∨ a.1 = b.1 ∧ G₂.Adj a.2 b.2 ↔
      (A.Adj a.1 b.1 ∨ a.1 = b.1 ∧ (star G₂ v).Adj a.2 b.2) ∨
        ((star G₁ u).Adj a.1 b.1 ∨ a.1 = b.1 ∧ (star G₂ v).Adj a.2 b.2) ∨ (copies V B).Adj a b
    rw [copies_adj, hA, hB]
    tauto

end Special

section Corona

variable [Finite V] [Finite W] [Nonempty V] [Nonempty W] (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)

theorem max_mu_le_mu_corona : max (mu G₁) (mu G₂) ≤ mu (corona G₁ G₂) := by
  refine max_le ?_ ?_
  · exact mu_comap_le (corona G₁ G₂) Sum.inl
  · have : (corona G₁ G₂).comap (fun w => .inr (Classical.arbitrary V, w)) = G₂ := by
      ext x y; simp [corona]
    simpa only [this] using
      mu_comap_le (corona G₁ G₂) fun w => .inr (Classical.arbitrary V, w)

/-- `μ(G₁ ⊙ G₂) ≤ max {μ(G₁), μ(G₂)} + 1`. -/
theorem mu_corona_le : mu (corona G₁ G₂) ≤ max (mu G₁) (mu G₂) + 1 := by
  obtain ⟨h0, H, h1, h2⟩ := (mu_le_iff G₁ _).1 (le_max_left (mu G₁) (mu G₂))
  obtain ⟨-, K, k1, k2⟩ := (mu_le_iff G₂ _).1 (le_max_right (mu G₁) (mu G₂))
  -- the edges between `G₁` and the copies
  let J : SimpleGraph (V ⊕ V × W) :=
    { Adj := fun a b => (∃ x w, a = .inl x ∧ b = .inr (x, w)) ∨ ∃ x w, b = .inl x ∧ a = .inr (x, w)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨by rintro a (⟨x, w, h, h'⟩ | ⟨x, w, h, h'⟩) <;> simp [h] at h'⟩ }
  have hJ : IsComparability J := by
    refine isComparability_iff.2 ⟨fun a b => ∃ x w, a = .inl x ∧ b = .inr (x, w), ?_, ?_,
      fun _ _ => Iff.rfl⟩
    · rintro a ⟨x, w, h, h'⟩; simp [h] at h'
    · rintro a b c ⟨x, w, h, h'⟩ ⟨y, z, k, k'⟩; simp [k] at h'
  -- a disjoint union of a graph on `G₁` and of graphs on the copies
  let L : SimpleGraph V → SimpleGraph W → SimpleGraph (V ⊕ V × W) := fun A B =>
    { Adj := fun a b => (∃ x y, a = .inl x ∧ b = .inl y ∧ A.Adj x y) ∨
        ∃ x w z, a = .inr (x, w) ∧ b = .inr (x, z) ∧ B.Adj w z
      symm := ⟨by
        rintro a b (⟨x, y, h, h', h''⟩ | ⟨x, y, z, h, h', h''⟩)
        · exact .inl ⟨y, x, h', h, h''.symm⟩
        · exact .inr ⟨x, z, y, h', h, h''.symm⟩⟩
      loopless := ⟨by
        rintro a (⟨x, y, h, h', h''⟩ | ⟨x, y, z, h, h', h''⟩)
        · rw [h] at h'; exact h''.ne (Sum.inl_injective h')
        · rw [h] at h'; exact h''.ne (congrArg Prod.snd (Sum.inr_injective h'))⟩ }
  have hL : ∀ A B, Semi A → Semi B → Semi (L A B) := by
    intro A B hA hB
    refine semi_of_fibres (Sum.elim (fun _ => none) fun a => some a.1) ?_ fun i => ?_
    · rintro a b (⟨x, y, rfl, rfl, -⟩ | ⟨x, y, z, rfl, rfl, -⟩) <;> rfl
    · cases i with
      | none =>
        convert hA.comap fun a : {a : V ⊕ V × W | Sum.elim (fun _ => none)
          (fun a => some a.1) a = none} => Sum.elim id Prod.fst a.1 using 1
        ext ⟨a, ha⟩ ⟨b, hb⟩
        change _ = _ at ha hb
        rcases a with x | a <;> rcases b with y | b <;>
          first
          | (exfalso; simp at ha; done)
          | (exfalso; simp at hb; done)
          | simp_all [L]
      | some i =>
        convert hB.comap fun a : {a : V ⊕ V × W | Sum.elim (fun _ => none)
          (fun a => some a.1) a = some i} =>
            Sum.elim (fun _ => Classical.arbitrary W) Prod.snd a.1 using 1
        ext ⟨a, ha⟩ ⟨b, hb⟩
        change _ = _ at ha hb
        rcases a with x | ⟨x, w⟩ <;> rcases b with y | ⟨y, z⟩ <;>
          first
          | (exfalso; simp at ha; done)
          | (exfalso; simp at hb; done)
          | (simp at ha hb; subst ha; subst hb; simp [L])
  refine (mu_le_iff _ _).2 ⟨Nat.succ_pos _, cov_of_fintype
    (ι := Option (Fin (max (mu G₁) (mu G₂)))) (by simp)
    (fun i => i.elim J fun j => L (H j) (K j)) ?_ fun a b => ?_⟩
  · rintro (_ | j)
    · exact hJ.semi
    · exact hL _ _ (h1 j) (k1 j)
  · simp only [Option.exists, Option.elim_none, Option.elim_some]
    rcases a with x | ⟨x, w⟩ <;> rcases b with y | ⟨y, z⟩
    · simp [corona, J, L, h2]
    · simp [corona, J, L, eq_comm]
    · simp [corona, J, L, eq_comm]
    · simp only [corona, J, L, k2]
      simp [eq_comm]

end Corona

/-! ## Disjoint unions -/

section Sum

variable {V W : Type u}

theorem Semi.sum {A : SimpleGraph V} {B : SimpleGraph W} (hA : Semi A) (hB : Semi B) :
    Semi (A ⊕g B) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · convert hB.comap (Sum.elim (isEmptyElim : V → W) id) using 1
    ext (a | a) (b | b)
    · exact isEmptyElim a
    · exact isEmptyElim a
    · exact isEmptyElim b
    · simp
  rcases isEmpty_or_nonempty W with hW | ⟨⟨w⟩⟩
  · convert hA.comap (Sum.elim id (isEmptyElim : W → V)) using 1
    ext (a | a) (b | b)
    · simp
    · exact isEmptyElim b
    · exact isEmptyElim a
    · exact isEmptyElim a
  refine semi_of_fibres Sum.isLeft ?_ fun i => ?_
  · rintro (a | a) (b | b) h <;> simp_all
  · cases i
    · convert hB.comap fun a : {a : V ⊕ W | a.isLeft = false} => Sum.elim (fun _ => w) id a.1
        using 1
      ext ⟨a, ha⟩ ⟨b, hb⟩
      change _ = _ at ha hb
      rcases a with a | a <;> rcases b with b | b <;>
        first
        | (exfalso; simp at ha; done)
        | (exfalso; simp at hb; done)
        | simp_all
    · convert hA.comap fun a : {a : V ⊕ W | a.isLeft = true} => Sum.elim id (fun _ => v) a.1
        using 1
      ext ⟨a, ha⟩ ⟨b, hb⟩
      change _ = _ at ha hb
      rcases a with a | a <;> rcases b with b | b <;>
        first
        | (exfalso; simp at ha; done)
        | (exfalso; simp at hb; done)
        | simp_all

theorem IsComparability.sum {A : SimpleGraph V} {B : SimpleGraph W} (hA : IsComparability A)
    (hB : IsComparability B) : IsComparability (A ⊕g B) := by
  obtain ⟨S, s1, s2, s3⟩ := isComparability_iff.1 hA
  obtain ⟨T, t1, t2, t3⟩ := isComparability_iff.1 hB
  refine isComparability_iff.2 ⟨Sum.LiftRel S T, ?_, ?_, ?_⟩
  · rintro (a | a) h
    · exact s1 _ (Sum.liftRel_inl_inl.1 h)
    · exact t1 _ (Sum.liftRel_inr_inr.1 h)
  · rintro _ _ _ (⟨h⟩ | ⟨h⟩) (⟨h'⟩ | ⟨h'⟩)
    · exact .inl (s2 _ _ _ h h')
    · exact .inr (t2 _ _ _ h h')
  · rintro (a | a) (b | b) <;> simp [s3, t3]

/-- The covering numbers of a disjoint union are the maxima. -/
theorem coverNumber_sum {P : ∀ V : Type u, SimpleGraph V → Prop} (hP : Closed P)
    (hs : ∀ {V W : Type u} {A : SimpleGraph V} {B : SimpleGraph W}, P V A → P W B →
      P _ (A ⊕g B)) [Finite V] [Finite W] (A : SimpleGraph V) (B : SimpleGraph W) :
    coverNumber P (A ⊕g B) = max (coverNumber P A) (coverNumber P B) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · obtain ⟨h0, H, h1, h2⟩ := (coverNumber_le_iff hP A _).1
      (le_max_left (coverNumber P A) (coverNumber P B))
    obtain ⟨k0, K, k1, k2⟩ := (coverNumber_le_iff hP B _).1
      (le_max_right (coverNumber P A) (coverNumber P B))
    refine (coverNumber_le_iff hP _ _).2 ⟨?_, fun i => H i ⊕g K i, fun i => hs (h1 i) (k1 i), ?_⟩
    · rintro ⟨a | b⟩
      · exact h0 ⟨a⟩
      · exact k0 ⟨b⟩
    · rintro (a | a) (b | b) <;> simp [h2, k2]
  · have : (A ⊕g B).comap Sum.inl = A := by ext; simp
    simpa only [this] using coverNumber_comap_le hP (A ⊕g B) Sum.inl
  · have : (A ⊕g B).comap Sum.inr = B := by ext; simp
    simpa only [this] using coverNumber_comap_le hP (A ⊕g B) Sum.inr

theorem mu_sum [Finite V] [Finite W] (A : SimpleGraph V) (B : SimpleGraph W) :
    mu (A ⊕g B) = max (mu A) (mu B) := by
  rw [mu_eq, mu_eq, mu_eq]
  exact coverNumber_sum closed_semi Semi.sum A B

theorem cc_sum [Finite V] [Finite W] (A : SimpleGraph V) (B : SimpleGraph W) :
    cc (A ⊕g B) = max (cc A) (cc B) :=
  coverNumber_sum closed_comparability IsComparability.sum A B

end Sum

end MultiWordRepresentability
