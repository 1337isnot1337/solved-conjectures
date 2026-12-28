import Conjectures.HomomorphismThresholdPositivity.Shift

/-!
# Dense graphs without short odd cycles from a template

Proposition 5 of the written proof, with the shift graphs of `exists_gadget` in place of Kneser
graphs. Every vertex `i` of the template `T` becomes three sets: a copy of the vertices of the shift
graph `K`, and two copies `Y_i`, `Z_i` of a finite set `P`.
-/

namespace HomomorphismThresholdPositivity

open Finset SimpleGraph

/-- The vertices of the dense graph: `(i, inl x)` lies in `X_i`, `(i, inr (inl p))` in `Y_i` and
`(i, inr (inr p))` in `Z_i`. -/
abbrev DenseV (V S P : Type) := V × (S ⊕ P ⊕ P)

variable {V S P : Type}

/-- The adjacency of the dense graph. -/
def denseAdj (T : SimpleGraph V) (K : SimpleGraph S) (R : S → P → Prop) :
    DenseV V S P → DenseV V S P → Prop
  | (i, .inl x), (j, .inl x') => T.Adj i j ∧ K.Adj x x'
  | (i, .inl x), (j, .inr (.inl y)) => i = j ∧ R x y
  | (i, .inr (.inl y)), (j, .inl x) => i = j ∧ R x y
  | (i, .inr (.inl _)), (j, .inr (.inr _)) => i = j
  | (i, .inr (.inr _)), (j, .inr (.inl _)) => i = j
  | _, _ => False

/-- The dense graph: `X_i` and `X_j` are joined as in `K` if `ij` is an edge of `T`, `X_i` and
`Y_i` are joined by the relation `R`, and `Y_i` and `Z_i` are joined completely. -/
def dense (T : SimpleGraph V) (K : SimpleGraph S) (R : S → P → Prop) :
    SimpleGraph (DenseV V S P) where
  Adj := denseAdj T K R
  symm := ⟨by
    rintro ⟨i, x | y | z⟩ ⟨j, x' | y' | z'⟩ h
    all_goals first
      | exact h.elim
      | exact ⟨h.1.symm, h.2.symm⟩
      | exact ⟨h.1.symm, h.2⟩
      | exact Eq.symm h⟩
  loopless := ⟨by
    rintro ⟨i, x | y | z⟩ h
    · exact h.1.ne rfl
    · exact h
    · exact h⟩

variable {T : SimpleGraph V} {K : SimpleGraph S} {R : S → P → Prop}

/-- What is known about the start of a walk of length `n` to the vertex `(i₀, inl x₀)`: there is a
walk of some length `m ≤ n` in `T` between the projections, `m = n` if the walk stays in the sets
`X_i`, and `m = n - 2` if it leaves them for one vertex. -/
def DenseInv (T : SimpleGraph V) (K : SimpleGraph S) (R : S → P → Prop) (i₀ : V) (x₀ : S) (n : ℕ) :
    DenseV V S P → Prop
  | (i, .inl x) => ∃ w : T.Walk i i₀, (w.length = n ∧ ∃ p : K.Walk x x₀, p.length = n) ∨
      (w.length + 2 = n ∧ ∃ x₁ x₂ y, R x₁ y ∧ R x₂ y ∧ ∃ (p₁ : K.Walk x x₁) (p₂ : K.Walk x₂ x₀),
        p₁.length + p₂.length = w.length) ∨ ∃ k, n = w.length + 2 * k + 4
  | (i, .inr (.inl y)) => ∃ w : T.Walk i i₀, (w.length + 1 = n ∧ ∃ x₁, R x₁ y ∧
      ∃ p : K.Walk x₁ x₀, p.length = w.length) ∨ ∃ k, n = w.length + 2 * k + 3
  | (i, .inr (.inr _)) => ∃ w : T.Walk i i₀, ∃ k, n = w.length + 2 * k + 2

theorem denseInv_of_walk {i₀ : V} {x₀ : S} {u v : DenseV V S P} (w : (dense T K R).Walk u v)
    (hv : v = (i₀, .inl x₀)) : DenseInv T K R i₀ x₀ w.length u := by
  induction w with
  | nil =>
    subst hv
    exact ⟨.nil, .inl ⟨rfl, .nil, rfl⟩⟩
  | @cons u u' v h w ih =>
    have ih := ih hv
    rw [Walk.length_cons]
    generalize w.length = n at *
    obtain ⟨i, x | y | z⟩ := u <;> obtain ⟨j, x' | y' | z'⟩ := u'
    · obtain ⟨h1, h2⟩ : T.Adj i j ∧ K.Adj x x' := h
      obtain ⟨q, ⟨h3, p, h4⟩ | ⟨h3, x₁, x₂, y, h4, h5, p₁, p₂, h6⟩ | ⟨k, h3⟩⟩ := ih
      · exact ⟨.cons h1 q, .inl ⟨by simp [h3], .cons h2 p, by simp [h4]⟩⟩
      · exact ⟨.cons h1 q, .inr (.inl ⟨by simp only [Walk.length_cons]; omega, x₁, x₂, y, h4, h5,
          .cons h2 p₁, p₂, by simp only [Walk.length_cons]; omega⟩)⟩
      · exact ⟨.cons h1 q, .inr (.inr ⟨k, by simp only [Walk.length_cons]; omega⟩)⟩
    · obtain ⟨rfl, h2⟩ : i = j ∧ R x y' := h
      obtain ⟨q, ⟨h3, x₁, h4, p, h5⟩ | ⟨k, h3⟩⟩ := ih
      · exact ⟨q, .inr (.inl ⟨by omega, x, x₁, y', h2, h4, .nil, p, by simpa using h5⟩)⟩
      · exact ⟨q, .inr (.inr ⟨k, by omega⟩)⟩
    · exact h.elim
    · obtain ⟨rfl, h2⟩ : i = j ∧ R x' y := h
      obtain ⟨q, ⟨h3, p, h4⟩ | ⟨h3, -⟩ | ⟨k, h3⟩⟩ := ih
      · exact ⟨q, .inl ⟨by omega, x', h2, p, by omega⟩⟩
      · exact ⟨q, .inr ⟨0, by omega⟩⟩
      · exact ⟨q, .inr ⟨k + 1, by omega⟩⟩
    · exact h.elim
    · obtain rfl : i = j := h
      obtain ⟨q, k, h3⟩ := ih
      exact ⟨q, .inr ⟨k, by omega⟩⟩
    · exact h.elim
    · obtain rfl : i = j := h
      obtain ⟨q, ⟨h3, -⟩ | ⟨k, h3⟩⟩ := ih
      · exact ⟨q, 0, by omega⟩
      · exact ⟨q, k + 1, by omega⟩
    · exact h.elim

/-- A walk that avoids the sets `X_i` alternates between the sets `Y_i` and `Z_i`. -/
theorem even_of_avoid {u v : DenseV V S P} (w : (dense T K R).Walk u v)
    (h : ∀ i x, (i, Sum.inl x) ∉ w.support) :
    ((∃ y, u.2 = .inr (.inl y)) ↔ ∃ y, v.2 = .inr (.inl y)) ↔ Even w.length := by
  induction w with
  | nil => simp
  | @cons u u' v h' w ih =>
    have ih := ih fun i x hx => h i x (by simp [hx])
    rw [Walk.length_cons, Nat.even_add_one, ← ih]
    have h1 := h u.1
    have h2 := h u'.1
    obtain ⟨i, x | y | z⟩ := u
    · exact absurd (by simp) (h1 x)
    all_goals
      obtain ⟨j, x' | y' | z'⟩ := u'
      · exact absurd (by simp) (h2 x')
    · exact h'.elim
    · simp
    · simp
    · exact h'.elim

/-- The dense graph has no odd closed walk of length at most `g + 2`. -/
theorem dense_noOdd {g : ℕ} (hT : NoOdd T (g - 1)) (hK : NoOdd K (g + 2))
    (hR : ∀ x x' y, R x y → R x' y → ∀ w : K.Walk x x', Odd w.length → g + 2 < w.length) :
    NoOdd (dense T K R) (g + 2) := by
  classical
  have main : ∀ i x (w : (dense T K R).Walk (i, .inl x) (i, .inl x)), Odd w.length →
      g + 2 < w.length := by
    intro i x w hw
    by_contra hlen
    obtain ⟨q, ⟨h3, p, h4⟩ | ⟨h3, x₁, x₂, y, h4, h5, p₁, p₂, h6⟩ | ⟨k, h3⟩⟩ :=
      denseInv_of_walk w rfl
    · have := hK _ p (h4 ▸ hw)
      omega
    · have := hR _ _ _ h5 h4 (p₂.append p₁) (by
        rw [Walk.length_append]
        grind)
      rw [Walk.length_append] at this
      omega
    · have := hT _ q (by grind)
      omega
  intro a w hw
  by_cases h : ∀ i x, (i, Sum.inl x) ∉ w.support
  · exact absurd ((even_of_avoid w h).1 Iff.rfl) (Nat.not_even_iff_odd.2 hw)
  · push Not at h
    obtain ⟨i, x, h⟩ := h
    simpa using main i x (w.rotate _ h) (by simpa using hw)

open Classical in
/-- The minimum degree of the dense graph. -/
theorem dense_minDegree [Fintype V] [Fintype S] [Fintype P] [Nonempty V] [Nonempty P]
    (hSP : Fintype.card S ≤ Fintype.card P)
    (hR : ∀ x, Fintype.card P ≤ 4 * (univ.filter fun y => R x y).card) :
    1 / (12 * Fintype.card V : ℝ) * Fintype.card (DenseV V S P) ≤ (dense T K R).minDegree := by
  have hdeg : ∀ v, Fintype.card P ≤ 4 * (dense T K R).degree v := by
    have key : ∀ (v : DenseV V S P) (A : Finset P) (f : P → DenseV V S P), Function.Injective f →
        (∀ p ∈ A, (dense T K R).Adj v (f p)) → A.card ≤ (dense T K R).degree v := by
      intro v A f hf hA
      rw [← card_image_of_injective A hf]
      refine card_le_card fun u hu => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hu
      exact (mem_neighborFinset _ _ _).2 (hA p hp)
    rintro ⟨i, x | y | z⟩
    · have := key (i, .inl x) (univ.filter fun y => R x y) (fun p => (i, .inr (.inl p)))
        (fun p p' h => by simpa using h) (fun p hp => ⟨rfl, (mem_filter.1 hp).2⟩)
      have := hR x
      omega
    · have := key (i, .inr (.inl y)) univ (fun p => (i, .inr (.inr p)))
        (fun p p' h => by simpa using h) (fun p hp => rfl)
      rw [card_univ] at this
      omega
    · have := key (i, .inr (.inr z)) univ (fun p => (i, .inr (.inl p)))
        (fun p p' h => by simpa using h) (fun p hp => rfl)
      rw [card_univ] at this
      omega
  obtain ⟨v, hv⟩ := (dense T K R).exists_minimal_degree_vertex
  have h1 := hdeg v
  rw [← hv] at h1
  have h2 : Fintype.card (DenseV V S P) ≤ 12 * Fintype.card V * (dense T K R).minDegree := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_sum, mul_comm 12, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hV : (0 : ℝ) < 12 * Fintype.card V := by
    have : 0 < Fintype.card V := Fintype.card_pos
    positivity
  rw [one_div, inv_mul_le_iff₀ hV]
  exact_mod_cast h2

/-- A homomorphism from the dense graph to a graph on few vertices gives one from `T`. -/
theorem dense_image [Fintype V] {X : Type} [Fintype X] {F : SimpleGraph X}
    (hK : ¬ K.Colorable (Fintype.card X ^ Fintype.card V)) (φ : dense T K R →g F) :
    Nonempty (T →g F) := by
  classical
  by_contra hne
  refine hK ?_
  rw [← Fintype.card_fun]
  refine (Coloring.mk (fun x (i : V) => φ (i, .inl x)) ?_).colorable
  intro x x' hx he
  refine hne ⟨⟨fun i => φ (i, .inl x), fun {i j} hij => ?_⟩⟩
  have h1 : F.Adj (φ (i, .inl x)) (φ (j, .inl x')) := φ.map_adj ⟨hij, hx⟩
  rwa [← congrFun he j] at h1

open Classical in
/-- **Proposition 5.** For a finite graph `T` of odd girth `g` and every `M` there is a finite graph
`G` of odd girth at least `g + 4` and minimum degree at least `|G| / (12 |T|)` such that, if `G`
has a homomorphism to a graph `F` on at most `M` vertices, then so does `T`. -/
theorem proposition_five [Fintype V] {g : ℕ} (hT : IsOddGirth T g) (M : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (G : SimpleGraph U),
      (∀ (a : U) (w : G.Walk a a), w.IsCycle → Odd w.length → g + 4 ≤ w.length) ∧
      1 / (12 * Fintype.card V : ℝ) * Fintype.card U ≤ G.minDegree ∧
      ∀ (X : Type) [Fintype X] (F : SimpleGraph X), Fintype.card X ≤ M → Nonempty (G →g F) →
        Nonempty (T →g F) := by
  have hV : Nonempty V := ⟨hT.1.2.choose⟩
  obtain ⟨S, Y, _, _, K, R, _, hK, hKo, hR, hd⟩ := exists_gadget (M ^ Fintype.card V) (g + 2)
  -- `|S| + 1` copies of `Y`
  let P := Y × Fin (Fintype.card S + 1)
  have hP : Fintype.card P = Fintype.card Y * (Fintype.card S + 1) := by
    simp [P]
  have hY : 0 < Fintype.card Y := Fintype.card_pos
  refine ⟨DenseV V S P, inferInstance, ⟨hV.some, .inr (.inl ⟨Classical.arbitrary Y, 0⟩)⟩,
    dense T K fun x p => R x p.1, ?_, ?_, ?_⟩
  · intro a w _ hw
    have := dense_noOdd (isOddGirth_iff.1 hT).2.2 hKo
      (fun x x' (y : P) h h' w hw => hR x x' y.1 h h' w hw) a w hw
    have := hT.odd
    grind
  · refine dense_minDegree (by rw [hP]; nlinarith) fun x => ?_
    have h1 : (univ.filter fun p : P => R x p.1) = (univ.filter fun y => R x y) ×ˢ univ := by
      ext p
      rw [mem_filter, mem_product]
      simp
    rw [h1, card_product, card_univ, Fintype.card_fin, hP, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (hd x)
  · rintro X _ F hX ⟨φ⟩
    exact dense_image (fun h => hK (h.mono (Nat.pow_le_pow_left hX _))) φ

end HomomorphismThresholdPositivity
