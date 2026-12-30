import Conjectures.MultiWordRepresentability.Selection

/-!
# Lemma B, Proposition C and Theorem 2

Levels are numbered from `0` here, while the written proof numbers them from `1`.
-/

namespace MultiWordRepresentability

open Finset SimpleGraph

universe u v w

/-- `IsLevel P k V G`: the graph `G` is a `k`-level graph up to isomorphism, and its
constituents `Q` of level `j` (with `0 ≤ j < k`) satisfy `P j _ Q`. A `1`-level graph is a
nonempty triangle-free graph, and a `(k+1)`-level graph arises from a `k`-level graph by
replacing every vertex by a nonempty triangle-free graph. -/
inductive IsLevel (P : ℕ → ∀ W : Type u, SimpleGraph W → Prop) :
    ℕ → ∀ V : Type u, SimpleGraph V → Prop
  | base {V : Type u} {G : SimpleGraph V} : Nonempty V → G.CliqueFree 3 → P 0 V G →
      IsLevel P 1 V G
  | step {k : ℕ} {I : Type u} {W : I → Type u} {Γ : SimpleGraph I} {Q : ∀ i, SimpleGraph (W i)} :
      IsLevel P k I Γ → (∀ i, Nonempty (W i)) → (∀ i, (Q i).CliqueFree 3) →
        (∀ i, P k (W i) (Q i)) → IsLevel P (k + 1) (Σ i, W i) (blow Γ Q)
  | iso {k : ℕ} {V V' : Type u} {G : SimpleGraph V} {G' : SimpleGraph V'} :
      IsLevel P k V G → Nonempty (G ≃g G') → IsLevel P k V' G'

section

variable {P P' : ℕ → ∀ W : Type u, SimpleGraph W → Prop} {k : ℕ} {V : Type u} {G : SimpleGraph V}

theorem IsLevel.pos (h : IsLevel P k V G) : 0 < k := by
  induction h with
  | base => exact one_pos
  | step => exact Nat.succ_pos _
  | iso _ _ ih => exact ih

theorem IsLevel.nonempty (h : IsLevel P k V G) : Nonempty V := by
  induction h with
  | base h => exact h
  | step _ h _ _ ih => exact ⟨⟨ih.some, (h _).some⟩⟩
  | iso _ e ih => exact ⟨e.some ih.some⟩

theorem IsLevel.mono (h : IsLevel P k V G) :
    (∀ j < k, ∀ W Q, P j W Q → P' j W Q) → IsLevel P' k V G := by
  induction h with
  | base h1 h2 h3 => exact fun h => .base h1 h2 (h 0 one_pos _ _ h3)
  | step _ h1 h2 h3 ih =>
    exact fun h => .step (ih fun j hj => h j (hj.trans (Nat.lt_succ_self _))) h1 h2
      fun i => h _ (Nat.lt_succ_self _) _ _ (h3 i)
  | iso _ e ih => exact fun h => .iso (ih h) e

theorem IsLevel.inv (h : IsLevel P k V G) :
    (k = 1 ∧ G.CliqueFree 3 ∧ ∃ (W : Type u) (Q : SimpleGraph W), P 0 W Q ∧ Nonempty (Q ≃g G)) ∨
    ∃ (l : ℕ) (I : Type u) (W : I → Type u) (Γ : SimpleGraph I) (Q : ∀ i, SimpleGraph (W i)),
      k = l + 1 ∧ IsLevel P l I Γ ∧ (∀ i, (Q i).CliqueFree 3) ∧ (∀ i, P l (W i) (Q i)) ∧
        Nonempty (blow Γ Q ≃g G) := by
  induction h with
  | base _ h2 h3 => exact .inl ⟨rfl, h2, _, _, h3, ⟨Iso.refl⟩⟩
  | step h _ h2 h3 _ => exact .inr ⟨_, _, _, _, _, rfl, h, h2, h3, ⟨Iso.refl⟩⟩
  | iso _ e ih =>
    obtain ⟨e⟩ := e
    rcases ih with ⟨h1, h2, W, Q, h3, ⟨e'⟩⟩ | ⟨l, I, W, Γ, Q, h1, h2, h3, h4, ⟨e'⟩⟩
    · exact .inl ⟨h1, triangleFree_of_hom e.symm.toHom h2, W, Q, h3, ⟨e'.trans e⟩⟩
    · exact .inr ⟨l, I, W, Γ, Q, h1, h2, h3, h4, ⟨e'.trans e⟩⟩

theorem IsLevel.card_le {n : ℕ → ℕ} (h : IsLevel P k V G) :
    (∀ j < k, ∀ W Q, P j W Q → Finite W ∧ Nat.card W ≤ n j) →
      Finite V ∧ Nat.card V ≤ ∏ j ∈ range k, n j := by
  induction h with
  | base _ _ h => intro h'; simpa using h' 0 one_pos _ _ h
  | @step k I W Γ Q _ _ _ h ih =>
    intro h'
    obtain ⟨h1, h2⟩ := ih fun j hj => h' j (hj.trans (Nat.lt_succ_self _))
    have h3 := fun i => h' k (Nat.lt_succ_self _) _ _ (h i)
    have := fun i => (h3 i).1
    have := Fintype.ofFinite I
    refine ⟨inferInstance, ?_⟩
    rw [Nat.card_sigma, prod_range_succ]
    calc ∑ i, Nat.card (W i) ≤ ∑ _i : I, n k := sum_le_sum fun i _ => (h3 i).2
      _ = Nat.card I * n k := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ h2
  | iso _ e ih =>
    intro h'
    obtain ⟨h1, h2⟩ := ih h'
    obtain ⟨e⟩ := e
    exact ⟨Finite.of_equiv _ e.toEquiv, by rwa [← Nat.card_congr e.toEquiv]⟩

end

/-- **Lemma B.** The vertices of a `k`-level graph are partitioned into classes indexed by
`κ`, and every constituent of level `j` has fractional chromatic number greater than
`|κ| s j`. Then one class contains the vertex set of an induced `k`-level subgraph whose
constituents of level `j` have fractional chromatic number greater than `s j` and are induced
subgraphs of constituents of level `j` of `G`: every property `P j` that passes to induced
subgraphs is inherited by them. -/
theorem lemma_B {P : ℕ → ∀ W : Type u, SimpleGraph W → Prop}
    (hP : ∀ j (W W' : Type u) (Q : SimpleGraph W) (Q' : SimpleGraph W'), P j W Q → (Q' ↪g Q) →
      P j W' Q')
    {s : ℕ → ℝ} (hs : ∀ j, 0 ≤ s j) {κ : Type w} [Fintype κ] {k : ℕ} {V : Type u}
    {G : SimpleGraph V}
    (h : IsLevel (fun j W Q => P j W Q ∧ ∃ _ : Finite W, Fintype.card κ * s j < chif Q) k V G) :
    ∀ f : V → κ, ∃ (a : κ) (V' : Type u) (G' : SimpleGraph V') (ε : G' ↪g G),
      (∀ v, f (ε v) = a) ∧
        IsLevel (fun j W Q => P j W Q ∧ ∃ _ : Finite W, s j < chif Q) k V' G' := by
  have one : ∀ (j : ℕ) (W : Type u) (Q : SimpleGraph W) (_ : Finite W) (_ : Nonempty W)
      (f : W → κ), Fintype.card κ * s j < chif Q → ∃ a, s j < chif (Q.induce {v | f v = a}) := by
    intro j W Q _ _ f h
    have : Nonempty κ := ⟨f (Classical.arbitrary W)⟩
    obtain ⟨a, ha⟩ := exists_class Q f
    have hκ : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    exact ⟨a, lt_of_mul_lt_mul_left (h.trans_le ha) hκ.le⟩
  induction h with
  | @base V G hV ht h =>
    intro f
    obtain ⟨hP0, hfin, hχ⟩ := h
    obtain ⟨a, ha⟩ := one 0 V G hfin hV f hχ
    refine ⟨a, _, _, Embedding.induce _, fun v => v.2, .base ?_ ?_ ⟨?_, inferInstance, ha⟩⟩
    · exact nonempty_of_chif_pos ((hs 0).trans_lt ha)
    · exact triangleFree_of_hom (Embedding.induce _).toHom ht
    · exact hP _ _ _ _ _ hP0 (Embedding.induce _)
  | @step k I W Γ Q _ hW ht h ih =>
    intro f
    have hfin := fun i => (h i).2.fst
    have := fun i => one k (W i) (Q i) (hfin i) (hW i) (fun w => f ⟨i, w⟩) (h i).2.snd
    choose lab hlab using this
    obtain ⟨a, I', Γ', ε, hε, hl⟩ := ih lab
    refine ⟨a, _, blow Γ' fun v => (Q (ε v)).induce {w | f ⟨ε v, w⟩ = lab (ε v)},
      ⟨⟨fun z => ⟨ε z.1, z.2.1⟩, ?_⟩, ?_⟩, ?_, .step hl ?_ ?_ ?_⟩
    · rintro ⟨v, w, hw⟩ ⟨v', w', hw'⟩ h
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
      obtain rfl := ε.injective h1
      obtain rfl := eq_of_heq h2
      rfl
    · rintro ⟨v, w⟩ ⟨v', w'⟩
      by_cases hv : v = v'
      · subst hv
        exact ⟨fun h => blow_adj_same.2 ((blow_adj_same (Γ := Γ) (Q := Q)).1 h),
          fun h => by
            have h := blow_adj_same.1 h
            exact (blow_adj_same (Γ := Γ) (Q := Q)).2 h⟩
      · constructor
        · rintro (h | ⟨i, x, y, h1, h2, -⟩)
          · exact .inl (ε.map_adj_iff.1 h)
          · exact absurd (ε.injective ((congrArg Sigma.fst h1).trans
              (congrArg Sigma.fst h2).symm)) hv
        · rintro (h | ⟨i, x, y, h1, h2, -⟩)
          · exact .inl (ε.map_adj_iff.2 h)
          · exact absurd ((congrArg Sigma.fst h1).trans (congrArg Sigma.fst h2).symm) hv
    · rintro ⟨v, w, hw⟩
      exact hw.trans (hε v)
    · exact fun v => nonempty_of_chif_pos ((hs k).trans_lt (hlab (ε v)))
    · exact fun v => triangleFree_of_hom (Embedding.induce _).toHom (ht _)
    · exact fun v => ⟨hP _ _ _ _ _ (h _).1 (Embedding.induce _), inferInstance, hlab (ε v)⟩
  | iso _ e ih =>
    intro f
    obtain ⟨e⟩ := e
    obtain ⟨a, V', G', ε, h1, h2⟩ := ih (f ∘ e)
    exact ⟨a, V', G', ε.trans e.toEmbedding, h1, h2⟩

/-- The bound of Theorem 2 for the level with the index `j ≥ 0`, which has the number `j + 1` in
the written proof: `k! (2 (j + 1) (n 0 ⋯ n (j - 1)) ^ 2) ^ (j + 1)`. -/
noncomputable def bound (n : ℕ → ℕ) (k j : ℕ) : ℝ :=
  (k.factorial : ℝ) * (2 * (j + 1 : ℕ) * (∏ i ∈ range j, n i : ℕ) ^ 2) ^ (j + 1)

theorem bound_nonneg (n : ℕ → ℕ) (k j : ℕ) : 0 ≤ bound n k j := by unfold bound; positivity

/-- **Proposition C.** A `k`-level graph whose constituents of level `j` have fractional
chromatic number greater than `bound n k j`, and at most `n j` vertices when `j` is not the
last level, is not the union of `k` word-representable graphs one of which is a
comparability graph. -/
theorem prop_C (n : ℕ → ℕ) : ∀ (k : ℕ) (V : Type u) (G : SimpleGraph V),
    IsLevel (fun j W Q => ∃ _ : Finite W, (j + 1 < k → Nat.card W ≤ n j) ∧ bound n k j < chif Q)
      k V G → ∀ (κ : Type w) [Fintype κ], Fintype.card κ = k → ∀ H : κ → SimpleGraph V,
        (∀ c, Semi (H c)) → (∃ c, IsComparability (H c)) →
          ¬ ∀ x y, G.Adj x y ↔ ∃ c, (H c).Adj x y := by
  classical
  intro k
  induction k with
  | zero => intro V G h; exact absurd h.pos (lt_irrefl _)
  | succ k ih =>
    intro V G h κ _ hκ H hs ⟨c₀, h₀⟩ hG
    rcases h.inv with ⟨h1, h2, W, Q, ⟨_, -, h3⟩, ⟨e⟩⟩ | ⟨l, I, W, Γ, Q, h1, h2, h3, h4, ⟨e⟩⟩
    · obtain rfl : k = 0 := by omega
      have hs : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.1 hκ.le
      have hle : G ≤ H c₀ := fun x y h => by
        obtain ⟨c, hc⟩ := (hG x y).1 h
        rwa [Subsingleton.elim c₀ c]
      have hc : G.Colorable 2 :=
        (h₀.colorable (h2.anti fun x y h => (hG x y).2 ⟨_, h⟩)).mono_left hle
      obtain ⟨C⟩ := hc
      have := chif_le_colorable (G := Q) ⟨C.comp e.toHom⟩
      norm_num [bound] at h3 this
      linarith
    · obtain rfl : k = l := by omega
      have hk : 0 < k := h2.pos
      have : ∀ i, Finite (W i) := fun i => (h4 i).fst
      obtain ⟨hI, hcard⟩ := h2.card_le (n := n) fun j hj W Q ⟨hf, h, _⟩ =>
        ⟨hf, h (by omega)⟩
      have := Fintype.ofFinite I
      have := h2.nonempty
      have : Nonempty κ := ⟨c₀⟩
      have hH : ∀ a b, (blow Γ Q).Adj a b ↔ ∃ c, ((H c).comap e).Adj a b := fun a b =>
        e.map_adj_iff.symm.trans (hG _ _)
      obtain ⟨x, c, hc, hx⟩ := lemma_A Γ Q h3 (fun i => by
        refine lt_of_le_of_lt ?_ (h4 i).snd.2
        rw [hκ, bound]
        rw [Nat.card_eq_fintype_card] at hcard
        have h1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
        refine le_trans ?_ (le_mul_of_one_le_left (by positivity) h1)
        have h2 : (Fintype.card I : ℝ) ≤ (∏ i ∈ range k, n i : ℕ) := by exact_mod_cast hcard
        gcongr) (fun c => (H c).comap e) (fun c => (hs c).comap e) hH {c₀}
        (fun c hc => by rw [mem_singleton.1 hc]; exact h₀.comap e)
      have hκ' : ∀ c : κ, Fintype.card {d // d ≠ c} = k := fun c => by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hκ]; rfl
      have h5 : IsLevel (fun j W Q => (j + 1 < k → Nat.card W ≤ n j ∧ Finite W) ∧
          ∃ _ : Finite W, Fintype.card {d // d ≠ c₀} * bound n k j < chif Q) k I Γ := by
        refine h2.mono fun j hj W Q ⟨hf, h1, h2⟩ => ⟨fun h => ⟨h1 (by omega), hf⟩, hf, ?_⟩
        refine lt_of_le_of_lt ?_ h2
        rw [hκ', bound, bound, ← mul_assoc, Nat.factorial_succ]
        push_cast
        gcongr
        linarith
      obtain ⟨⟨a, ha⟩, V', G', ε, h6, h7⟩ := lemma_B (by
        intro j W W' Q Q' h ε hj
        obtain ⟨h1, h2⟩ := h hj
        exact ⟨(Nat.card_le_card_of_injective ε ε.injective).trans h1,
          Finite.of_injective ε ε.injective⟩) (bound_nonneg n k) h5
        fun i => ⟨c i, by simpa using hc i⟩
      have h6' : ∀ v, c (ε v) = a := fun v => congrArg Subtype.val (h6 v)
      refine ih V' G' (h7.mono fun j _ W Q ⟨h1, h2, h3⟩ => ⟨h2, fun h => (h1 h).1, h3⟩)
        {d // d ≠ a} (hκ' a) (fun d => (H d).comap fun v => e ⟨ε v, x (ε v)⟩)
        (fun d => (hs d).comap _) ⟨⟨c₀, ha.symm⟩, h₀.comap _⟩ fun v w => ?_
      constructor
      · intro h
        obtain ⟨d, h1, -, h2⟩ := hx _ _ (ε.map_adj_iff.2 h)
        exact ⟨⟨d, fun h => h1 (h.trans (h6' v).symm)⟩, h2⟩
      · rintro ⟨d, hd⟩
        rcases (hH ⟨ε v, x (ε v)⟩ ⟨ε w, x (ε w)⟩).2 ⟨d, hd⟩ with h | ⟨i, y, z, h1, h2, -⟩
        · exact ε.map_adj_iff.1 h
        · have := ε.injective ((congrArg Sigma.fst h1).trans (congrArg Sigma.fst h2).symm)
          subst this
          exact absurd hd ((H d).loopless.irrefl _)

/-! ## Lexicographic products -/

/-- The lexicographic product of `k` graphs: two tuples are adjacent when the first
coordinate in which they differ gives adjacent vertices. -/
def lexPi {k : ℕ} {V : Fin k → Type u} (F : ∀ j, SimpleGraph (V j)) : SimpleGraph (∀ j, V j) where
  Adj x y := ∃ j, (∀ i < j, x i = y i) ∧ (F j).Adj (x j) (y j)
  symm := ⟨fun _ _ ⟨j, h1, h2⟩ => ⟨j, fun i hi => (h1 i hi).symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ => h.ne rfl⟩

/-- The product of `k + 1` graphs is the product of the first `k` with the last one. -/
def lexPiSucc {k : ℕ} {V : Fin (k + 1) → Type u} (F : ∀ j, SimpleGraph (V j)) :
    lexPi F ≃g lex (lexPi fun j : Fin k => F j.castSucc) (F (Fin.last k)) where
  toFun x := (fun j => x j.castSucc, x (Fin.last k))
  invFun z := Fin.snoc z.1 z.2
  left_inv x := Fin.snoc_init_self x
  right_inv z := by ext <;> simp
  map_rel_iff' {x y} := by
    simp only [lex, lexPi]
    constructor
    · rintro (⟨j, h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨j.castSucc, fun i hi => ?_, h2⟩
        have := h1 (i.castLT (hi.trans j.castSucc_lt_last)) hi
        exact this
      · refine ⟨Fin.last k, fun i hi => ?_, h2⟩
        have := congrFun h1 (i.castLT hi)
        exact this
    · rintro ⟨j, h1, h2⟩
      induction j using Fin.lastCases with
      | last => exact .inr ⟨funext fun i => h1 _ i.castSucc_lt_last, h2⟩
      | cast j => exact .inl ⟨j, fun i hi => h1 _ (Fin.castSucc_lt_castSucc_iff.2 hi), h2⟩

/-- The lexicographic product as a graph obtained by replacing vertices. -/
def lexBlow {V W : Type u} (G : SimpleGraph V) (F : SimpleGraph W) :
    blow G (fun _ => F) ≃g lex G F where
  toEquiv := Equiv.sigmaEquivProd V W
  map_rel_iff' {a b} := by
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    simp only [lex, blow, Equiv.sigmaEquivProd_apply]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨rfl, h⟩
      exact ⟨_, _, _, rfl, rfl, h⟩
    · rintro ⟨k, a, b, h1, h2, h⟩
      cases h1
      cases h2
      exact ⟨rfl, h⟩

/-- The lexicographic product is associative. -/
def lexAssoc {U V W : Type u} (A : SimpleGraph U) (B : SimpleGraph V) (C : SimpleGraph W) :
    lex (lex A B) C ≃g lex A (lex B C) where
  toEquiv := Equiv.prodAssoc U V W
  map_rel_iff' {a b} := by
    obtain ⟨⟨a1, a2⟩, a3⟩ := a
    obtain ⟨⟨b1, b2⟩, b3⟩ := b
    simp only [lex, Equiv.prodAssoc_apply, Prod.mk.injEq]
    tauto

def lexCongr {U V V' : Type u} (A : SimpleGraph U) {B : SimpleGraph V} {B' : SimpleGraph V'}
    (e : B ≃g B') : lex A B ≃g lex A B' where
  toEquiv := (Equiv.refl U).prodCongr e.toEquiv
  map_rel_iff' {a b} := by
    simp only [lex, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply]
    exact or_congr Iff.rfl (and_congr Iff.rfl e.map_adj_iff)

theorem IsLevel.lex {P : ℕ → ∀ W : Type u, SimpleGraph W → Prop} {k : ℕ} {V W : Type u}
    {G : SimpleGraph V} {F : SimpleGraph W} (h : IsLevel P k V G) (hW : Nonempty W)
    (ht : F.CliqueFree 3) (hF : P k W F) : IsLevel P (k + 1) (V × W) (lex G F) :=
  .iso (.step h (fun _ => hW) (fun _ => ht) fun _ => hF) ⟨lexBlow G F⟩

/-- `G ∘ F₁ ∘ ⋯ ∘ F_b` is an `(a + b)`-level graph if `G` is an `a`-level graph. -/
theorem IsLevel.lex_lexPi {P : ℕ → ∀ W : Type u, SimpleGraph W → Prop} {a : ℕ} {U : Type u}
    {G : SimpleGraph U} (h : IsLevel P a U G) : ∀ (b : ℕ) (V : Fin b → Type u)
      (F : ∀ j, SimpleGraph (V j)), (∀ j, Nonempty (V j)) → (∀ j, (F j).CliqueFree 3) →
        (∀ j : Fin b, P (a + j) _ (F j)) →
          IsLevel P (a + b) (U × ∀ j, V j) (MultiWordRepresentability.lex G (lexPi F)) := by
  intro b
  induction b with
  | zero =>
    intro V F _ _ _
    refine h.iso ⟨⟨(Equiv.prodUnique U (∀ j : Fin 0, V j)).symm, fun {x y} => ?_⟩⟩
    simp [MultiWordRepresentability.lex, lexPi]
  | succ b ih =>
    intro V F h1 h2 h3
    have := (ih (fun j => V j.castSucc) (fun j => F j.castSucc) (fun j => h1 _) (fun j => h2 _)
      fun j => h3 j.castSucc).lex (h1 (Fin.last b)) (h2 _) (h3 (Fin.last b))
    exact this.iso ⟨(lexAssoc _ _ _).trans (lexCongr G (lexPiSucc F).symm)⟩

/-- `F₁ ∘ ⋯ ∘ F_k` is a `k`-level graph whose constituents of level `j` are copies of `F j`. -/
theorem isLevel_lexPi {P : ℕ → ∀ W : Type u, SimpleGraph W → Prop} : ∀ (k : ℕ)
    (V : Fin (k + 1) → Type u) (F : ∀ j, SimpleGraph (V j)), (∀ j, Nonempty (V j)) →
      (∀ j, (F j).CliqueFree 3) → (∀ j : Fin (k + 1), P j _ (F j)) →
        IsLevel P (k + 1) (∀ j, V j) (lexPi F) := by
  intro k
  induction k with
  | zero =>
    intro V F h1 h2 h3
    refine (IsLevel.base (h1 0) (h2 0) (h3 0)).iso
      ⟨⟨(Equiv.piUnique (α := Fin 1) V).symm, fun {x y} => ?_⟩⟩
    constructor
    · rintro ⟨j, -, h⟩
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      exact h
    · exact fun h => ⟨0, by simp, h⟩
  | succ k ih =>
    intro V F h1 h2 h3
    exact ((ih _ (fun j => F j.castSucc) (fun j => h1 _) (fun j => h2 _) fun j => h3 j.castSucc).lex
      (h1 (Fin.last _)) (h2 _) (h3 (Fin.last _))).iso ⟨(lexPiSucc F).symm⟩

/-- The edges of level `j` of a product of word-representable graphs form a
word-representable graph, so the product of `k` such graphs is covered by `k` of them. -/
theorem cov_lexPi {k : ℕ} {V : Fin k → Type u} (F : ∀ j, SimpleGraph (V j))
    (h : ∀ j, Semi (F j)) : Cov (fun V : Type u => Semi (V := V)) k (lexPi F) := by
  have key : ∀ j, ∃ H : SimpleGraph (∀ j, V j), Semi H ∧
      ∀ x y, H.Adj x y ↔ (∀ i < j, x i = y i) ∧ (F j).Adj (x j) (y j) := by
    intro j
    let H : SimpleGraph (∀ j, V j) :=
      { Adj := fun x y => (∀ i < j, x i = y i) ∧ (F j).Adj (x j) (y j)
        symm := ⟨fun _ _ h => ⟨fun i hi => (h.1 i hi).symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => h.2.ne rfl⟩ }
    refine ⟨H, semi_of_fibres (fun x (i : Fin j) => x (i.castLT (i.2.trans j.2)))
      (fun x y h => funext fun i => h.1 _ i.2) fun z => ?_, fun _ _ => Iff.rfl⟩
    have := (h j).comap fun x : {x : ∀ j, V j | (fun i : Fin j => x (i.castLT (i.2.trans j.2))) = z}
      => x.1 j
    convert this using 1
    ext x y
    refine ⟨fun h => h.2, fun h => ⟨fun i hi => ?_, h⟩⟩
    exact congrFun (x.2.trans y.2.symm) ⟨i, hi⟩
  choose H h1 h2 using key
  exact ⟨H, h1, fun x y => by simp only [h2]; rfl⟩

/-- A number of graphs with a comparability graph among them covers `G`. -/
def CovComp (k : ℕ) {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ H : Fin k → SimpleGraph V, (∀ i, Semi (H i)) ∧ (∃ i, IsComparability (H i)) ∧
    ∀ x y, G.Adj x y ↔ ∃ i, (H i).Adj x y

theorem le_mu_of_not_covComp {k : ℕ} (hk : 0 < k) {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (h : ¬ CovComp k G) : k ≤ mu G := by
  by_contra hlt
  push Not at hlt
  obtain ⟨H, h1, h2⟩ := ((mu_le_iff G (k - 1)).1 (by omega)).2
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  refine h ⟨Fin.snoc H ⊥, fun i => ?_, ⟨Fin.last k, by simpa using isComparability_bot⟩,
    fun x y => ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa using semi_bot
    | cast i => simpa using h1 i
  · rw [h2]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.castSucc, by simpa using hi⟩
    · rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => simp at hi
      | cast i => exact ⟨i, by simpa using hi⟩

/-! ## Theorem 2 -/

section Theorem2

variable {k : ℕ} {V : Fin k → Type u} [∀ j, Finite (V j)] [∀ j, Nonempty (V j)]
  (F : ∀ j, SimpleGraph (V j))

/-- **Theorem 2**, first part. Let `F₁, …, F_k` be triangle-free graphs with
`χ_f(F_j) > k! (2 j (n₁ ⋯ n_{j-1}) ^ 2) ^ j`, where `n_i` is the number of vertices of `F_i`.
Then `F₁ ∘ ⋯ ∘ F_k` is not the union of `k` word-representable graphs one of which is a
comparability graph. The index `j : Fin k` stands for the number `j + 1`. -/
theorem not_covComp_lexPi (hk : 0 < k) (ht : ∀ j, (F j).CliqueFree 3)
    (hχ : ∀ j : Fin k, (k.factorial : ℝ) *
      (2 * ((j : ℕ) + 1) * (∏ i with i < j, (Nat.card (V i) : ℝ)) ^ 2) ^ ((j : ℕ) + 1)
        < chif (F j)) : ¬ CovComp k (lexPi F) := by
  rintro ⟨H, h1, h2, h3⟩
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  let n : ℕ → ℕ := fun i => if h : i < k + 1 then Nat.card (V ⟨i, h⟩) else 1
  refine prop_C n (k + 1) _ _ (isLevel_lexPi k V F inferInstance ht fun j =>
    ⟨inferInstance, fun _ => by
      simp only [n]
      rw [dite_eq_left j.2], ?_⟩) (Fin (k + 1)) (by simp) H h1 h2 h3
  convert hχ j using 1
  unfold bound
  push_cast
  congr 4
  refine prod_bij' (fun i hi => ⟨i, (mem_range.1 hi).trans j.2⟩) (fun i _ => i.val) ?_ ?_ ?_ ?_ ?_
  · exact fun i hi => mem_filter.2 ⟨mem_univ _, mem_range.1 hi⟩
  · exact fun i hi => mem_range.2 (mem_filter.1 hi).2
  · exact fun i _ => rfl
  · exact fun i _ => rfl
  · exact fun i hi => congrArg Nat.cast (dite_eq_left ((mem_range.1 hi).trans j.2))

/-- **Theorem 2**, second part: if the graphs `F_j` are also word-representable, then
`μ(F₁ ∘ ⋯ ∘ F_k) = k`. -/
theorem mu_lexPi (hk : 0 < k) (ht : ∀ j, (F j).CliqueFree 3) (hw : ∀ j, IsWordRep (F j))
    (hχ : ∀ j : Fin k, (k.factorial : ℝ) *
      (2 * ((j : ℕ) + 1) * (∏ i with i < j, (Nat.card (V i) : ℝ)) ^ 2) ^ ((j : ℕ) + 1)
        < chif (F j)) : mu (lexPi F) = k :=
  le_antisymm ((mu_le_iff _ _).2 ⟨hk, cov_lexPi F fun j => isWordRep_iff_semi.1 (hw j)⟩)
    (le_mu_of_not_covComp hk (not_covComp_lexPi F hk ht hχ))

end Theorem2

end MultiWordRepresentability
