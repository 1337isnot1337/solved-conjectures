import Conjectures.TreeAlphaFragileIndependenceDegeneracy.Subgraph

/-!
# Adding and deleting an edge of an embedded graph

The cellular embeddings are those of `Conjectures.TreeAlphaFragileIndependenceDegeneracy.Surface`: a flag
is an edge with a chosen end and a chosen side, and the map `corner` exchanges the two flags at a corner.

* `exists_chord`: a new edge can be drawn along a corner. The number of faces grows by one.
* `delEmbedding`, `euler_del`: an edge can be deleted without raising the genus. Here the graph can become
  disconnected, and `Euler` is the version of Euler's inequality for such graphs.

Both statements keep track of the corners at the other vertices.
-/

namespace AcyclicGenusUniversal

open SimpleGraph Relation TreeAlphaFragileIndependenceDegeneracy
open scoped Classical

universe u

variable {W : Type u}

/-- The flag at the end `a` of the edge between `a` and `b`, on the side `s`. -/
abbrev flag {B : SimpleGraph W} {a b : W} (h : B.Adj a b) (s : Bool) : Flag B := (⟨(a, b), h⟩, s)

lemma flag_ext {B : SimpleGraph W} {f f' : Flag B} (h1 : f.1.fst = f'.1.fst)
    (h2 : f.1.snd = f'.1.snd) (h3 : f.2 = f'.2) : f = f' :=
  Prod.ext (Dart.ext _ _ (Prod.ext h1 h2)) h3

/-- The flags of a subgraph. -/
def lift {B B' : SimpleGraph W} (h : B ≤ B') (f : Flag B) : Flag B' :=
  (⟨(f.1.fst, f.1.snd), h f.1.adj⟩, f.2)

lemma lift_injective {B B' : SimpleGraph W} (h : B ≤ B') : Function.Injective (lift h) := by
  intro f f' e
  exact flag_ext (congrArg (fun f : Flag B' => f.1.fst) e) (congrArg (fun f : Flag B' => f.1.snd) e)
    (congrArg (fun f : Flag B' => f.2) e)

/-- The generated equivalence relation is transported by a map that commutes with the generators. -/
lemma orb_map {Φ Ψ : Type*} {σ τ : Φ → Φ} {σ' τ' : Ψ → Ψ} (K : Φ → Ψ)
    (h1 : ∀ a, orb σ' τ' (K a) (K (σ a))) (h2 : ∀ a, orb σ' τ' (K a) (K (τ a))) {a b : Φ}
    (h : orb σ τ a b) : orb σ' τ' (K a) (K b) :=
  of_orb (r := Setoid.comap K (orb σ' τ')) h1 h2 h

/-- The genus condition for a cellular embedding: `|V| - |E| + |F| ≥ 2 - g`. -/
def GenusLe [Finite W] {B : SimpleGraph W} (E : CellularEmbedding B) (g : ℕ) : Prop :=
  Nat.card B.edgeSet + 2 ≤ Nat.card W + E.numFaces + g

/-! ## A chord -/

section Chord

variable {B : SimpleGraph W} (E : CellularEmbedding B) (f : Flag B)

/-- The four flags at the two new corners: at the first end `x` of the chord before and after it, and in
the same way at the second end. -/
def cornerFlag : Bool × Bool → Flag B
  | (true, true) => otherEnd f
  | (true, false) => E.corner (otherEnd f)
  | (false, true) => otherEnd (E.corner f)
  | (false, false) => E.corner (otherEnd (E.corner f))

/-- The corners after the chord is drawn. The flags of the chord are `inr (b, t)`, where `b` tells the end
and `t` the side. -/
noncomputable def chordCorner : Flag B ⊕ Bool × Bool → Flag B ⊕ Bool × Bool
  | .inr k => .inl (cornerFlag E f k)
  | .inl a => if h : ∃ k, cornerFlag E f k = a then .inr h.choose else .inl (E.corner a)

/-- The other side of an edge, or of the chord. -/
def chordSide : Flag B ⊕ Bool × Bool → Flag B ⊕ Bool × Bool
  | .inl a => .inl (otherSide a)
  | .inr (b, t) => .inr (b, !t)

/-- The other end of an edge, or of the chord. -/
def chordEnd : Flag B ⊕ Bool × Bool → Flag B ⊕ Bool × Bool
  | .inl a => .inl (otherEnd a)
  | .inr (b, t) => .inr (!b, t)

/-- The vertex at a flag. -/
def chordFst : Flag B ⊕ Bool × Bool → W
  | .inl a => a.1.fst
  | .inr (b, _) => if b then f.1.snd else (E.corner f).1.snd

variable {E f} (hxy : f.1.snd ≠ (E.corner f).1.snd)

lemma cornerFlag_fst (b t : Bool) :
    (cornerFlag E f (b, t)).1.fst = if b then f.1.snd else (E.corner f).1.snd := by
  cases b <;> cases t <;> simp [cornerFlag, otherEnd, E.corner_fst]

lemma corner_cornerFlag (b t : Bool) :
    E.corner (cornerFlag E f (b, t)) = cornerFlag E f (b, !t) := by
  cases b <;> cases t <;> simp [cornerFlag, E.corner_corner]

include hxy in
lemma cornerFlag_injective : Function.Injective (cornerFlag E f) := by
  rintro ⟨b, t⟩ ⟨b', t'⟩ h
  have h1 := congrArg (fun f : Flag B => f.1.fst) h
  simp only [cornerFlag_fst] at h1
  have h2 : b = b' := by cases b <;> cases b' <;> simp_all
  subst h2
  by_cases h3 : t = t'
  · rw [h3]
  · have h4 : t' = !t := by cases t <;> cases t' <;> simp_all
    rw [h4, ← corner_cornerFlag] at h
    exact absurd h.symm (E.corner_ne _)

include hxy in
lemma chordCorner_cornerFlag (k : Bool × Bool) :
    chordCorner E f (.inl (cornerFlag E f k)) = .inr k := by
  have h : ∃ k', cornerFlag E f k' = cornerFlag E f k := ⟨k, rfl⟩
  simp only [chordCorner, dite_eq_left h]
  exact congrArg _ (cornerFlag_injective hxy h.choose_spec)

lemma chordCorner_of_ne {a : Flag B} (h : ∀ k, cornerFlag E f k ≠ a) :
    chordCorner E f (.inl a) = .inl (E.corner a) := by
  have h : ¬ ∃ k, cornerFlag E f k = a := fun ⟨k, hk⟩ => h k hk
  simp only [chordCorner, dite_eq_right h]

lemma cornerFlag_ne_corner {a : Flag B} (h : ∀ k, cornerFlag E f k ≠ a) (k : Bool × Bool) :
    cornerFlag E f k ≠ E.corner a := by
  intro h1
  apply h (k.1, !k.2)
  rw [← corner_cornerFlag, h1, E.corner_corner]

include hxy in
lemma chordCorner_chordCorner (a : Flag B ⊕ Bool × Bool) :
    chordCorner E f (chordCorner E f a) = a := by
  rcases a with a | k
  · by_cases h : ∃ k, cornerFlag E f k = a
    · obtain ⟨k, rfl⟩ := h
      rw [chordCorner_cornerFlag hxy]; rfl
    · push Not at h
      rw [chordCorner_of_ne h, chordCorner_of_ne (cornerFlag_ne_corner h), E.corner_corner]
  · exact chordCorner_cornerFlag hxy k

include hxy in
lemma chordCorner_ne (a : Flag B ⊕ Bool × Bool) : chordCorner E f a ≠ a := by
  rcases a with a | k
  · by_cases h : ∃ k, cornerFlag E f k = a
    · obtain ⟨k, rfl⟩ := h
      rw [chordCorner_cornerFlag hxy]; simp
    · push Not at h
      rw [chordCorner_of_ne h]
      exact fun h => E.corner_ne a (Sum.inl.inj h)
  · simp [chordCorner]

include hxy in
lemma chordCorner_fst (a : Flag B ⊕ Bool × Bool) :
    chordFst E f (chordCorner E f a) = chordFst E f a := by
  rcases a with a | k
  · by_cases h : ∃ k, cornerFlag E f k = a
    · obtain ⟨⟨b, t⟩, rfl⟩ := h
      rw [chordCorner_cornerFlag hxy]
      exact (cornerFlag_fst b t).symm
    · push Not at h
      rw [chordCorner_of_ne h]
      exact E.corner_fst a
  · exact cornerFlag_fst k.1 k.2

lemma chord_cyclic (a a' : Flag B ⊕ Bool × Bool) (h : chordFst E f a = chordFst E f a') :
    orb (chordCorner E f) chordSide a a' := by
  set r := orb (chordCorner E f) (chordSide (B := B)) with hr
  -- the flags of the chord are connected with old flags
  have h1 : ∀ k, r (.inr k) (.inl (cornerFlag E f k)) := fun k => orb_left _
  have h2 : ∀ b t, r (.inl (cornerFlag E f (b, t))) (.inl (cornerFlag E f (b, !t))) := fun b t =>
    r.trans' (r.symm' (h1 _)) (r.trans' (orb_right _) (h1 (b, !t)))
  have h3 : ∀ a a' : Flag B, a.1.fst = a'.1.fst → r (.inl a) (.inl a') := by
    intro a a' h
    refine orb_map Sum.inl (fun a => ?_) (fun a => orb_right _) (E.cyclic a a' h)
    by_cases h : ∃ k, cornerFlag E f k = a
    · obtain ⟨⟨b, t⟩, rfl⟩ := h
      rw [corner_cornerFlag]
      exact h2 b t
    · push Not at h
      rw [← chordCorner_of_ne h]
      exact orb_left _
  have h4 : ∀ a, ∃ a', r a (.inl a') ∧ a'.1.fst = chordFst E f a := by
    rintro (a | ⟨b, t⟩)
    · exact ⟨a, r.refl' _, rfl⟩
    · exact ⟨_, h1 _, cornerFlag_fst b t⟩
  obtain ⟨b, h5, h6⟩ := h4 a
  obtain ⟨b', h7, h8⟩ := h4 a'
  exact r.trans' h5 (r.trans' (h3 b b' (h6.trans (h.trans h8.symm))) (r.symm' h7))

/-- The six flags of the new triangular face. -/
def InTriangle (E : CellularEmbedding B) (f a : Flag B) : Prop :=
  a = f ∨ a = otherEnd f ∨ a = E.corner f ∨ a = otherEnd (E.corner f)

/-- The old face of a flag, where the new triangle is `none`. -/
noncomputable def oldFace (E : CellularEmbedding B) (f : Flag B) :
    Flag B ⊕ Bool × Bool → Option (Quotient (orb E.corner otherEnd))
  | .inl a => if InTriangle E f a then none else some (Quotient.mk _ a)
  | .inr (_, true) => none
  | .inr (_, false) => some (Quotient.mk _ f)

lemma snd_ne (a : Flag B) : a.1.snd ≠ a.1.fst := a.1.adj.ne'

include hxy in
lemma oldFace_corner (a : Flag B ⊕ Bool × Bool) :
    oldFace E f a = oldFace E f (chordCorner E f a) := by
  have hfx : (E.corner f).1.fst = f.1.fst := E.corner_fst f
  have e1 : (otherEnd f).1.fst = f.1.snd := rfl
  have e2 : (otherEnd (E.corner f)).1.fst = (E.corner f).1.snd := rfl
  have n1 := snd_ne f
  have n2 := snd_ne (E.corner f)
  rw [hfx] at n2
  have key : ∀ k, oldFace E f (.inl (cornerFlag E f k)) = oldFace E f (.inr k) := by
    rintro ⟨b, t⟩
    cases t
    · have h1 : ¬ InTriangle E f (cornerFlag E f (b, false)) := by
        have h2 := cornerFlag_fst (E := E) (f := f) b false
        rintro (h | h | h | h)
        · rw [h] at h2; cases b
          · exact n2 h2.symm
          · exact n1 h2.symm
        · have := cornerFlag_injective hxy (show _ = cornerFlag E f (true, true) from h)
          simp at this
        · rw [h, hfx] at h2; cases b
          · exact n2 h2.symm
          · exact n1 h2.symm
        · have := cornerFlag_injective hxy (show _ = cornerFlag E f (false, true) from h)
          simp at this
      simp only [oldFace, ite_eq_right h1]
      refine congrArg some (Quotient.sound ?_)
      have r := orb E.corner (otherEnd (B := B))
      cases b
      · exact (orb _ _).symm' ((orb _ _).trans' (orb_left f)
          ((orb _ _).trans' (orb_right _) (orb_left _)))
      · exact (orb _ _).symm' ((orb _ _).trans' (orb_right f) (orb_left _))
    · have h1 : InTriangle E f (cornerFlag E f (b, true)) := by
        cases b
        · exact .inr (.inr (.inr rfl))
        · exact .inr (.inl rfl)
      simp only [oldFace, ite_eq_left h1]
  rcases a with a | k
  · by_cases h : ∃ k, cornerFlag E f k = a
    · obtain ⟨k, rfl⟩ := h
      rw [chordCorner_cornerFlag hxy, key]
    · push Not at h
      rw [chordCorner_of_ne h]
      have h1 : InTriangle E f a ↔ InTriangle E f (E.corner a) := by
        have h2 : ∀ a, (∀ k, cornerFlag E f k ≠ a) → InTriangle E f a →
            InTriangle E f (E.corner a) := by
          rintro a h (rfl | h' | rfl | h')
          · exact .inr (.inr (.inl rfl))
          · exact absurd h'.symm (h (true, true))
          · exact .inl (E.corner_corner f)
          · exact absurd h'.symm (h (false, true))
        refine ⟨h2 a h, fun h3 => ?_⟩
        have := h2 _ (cornerFlag_ne_corner h) h3
        rwa [E.corner_corner] at this
      have h2 : Quotient.mk (orb E.corner otherEnd) a = Quotient.mk _ (E.corner a) :=
        Quotient.sound (orb_left a)
      simp only [oldFace, h1, h2]
  · exact (key k).symm

lemma oldFace_end (a : Flag B ⊕ Bool × Bool) : oldFace E f a = oldFace E f (chordEnd a) := by
  rcases a with a | ⟨b, t⟩
  · have h1 : InTriangle E f a ↔ InTriangle E f (otherEnd a) := by
      have h2 : ∀ a, InTriangle E f a → InTriangle E f (otherEnd a) := by
        rintro a (rfl | rfl | rfl | rfl)
        · exact .inr (.inl rfl)
        · exact .inl (CellularEmbedding.otherEnd_otherEnd _)
        · exact .inr (.inr (.inr rfl))
        · exact .inr (.inr (.inl (CellularEmbedding.otherEnd_otherEnd _)))
      refine ⟨h2 a, fun h3 => ?_⟩
      have := h2 _ h3
      rwa [CellularEmbedding.otherEnd_otherEnd] at this
    have h2 : Quotient.mk (orb E.corner otherEnd) a = Quotient.mk _ (otherEnd a) :=
      Quotient.sound (orb_right a)
    simp only [oldFace, chordEnd, h1, h2]
  · cases t <;> rfl

lemma oldFace_surjective : Function.Surjective (oldFace E f) := by
  rintro (_ | ⟨⟨a⟩⟩)
  · exact ⟨.inr (true, true), rfl⟩
  · by_cases h : InTriangle E f a
    · refine ⟨.inr (true, false), congrArg some (Quotient.sound ?_)⟩
      rcases h with rfl | rfl | rfl | rfl
      · exact (orb _ _).refl' _
      · exact orb_right _
      · exact orb_left _
      · exact (orb _ _).trans' (orb_left _) (orb_right _)
    · exact ⟨.inl a, by simp only [oldFace, ite_eq_right h]; rfl⟩

end Chord

/-- A new edge along a corner. If the ends `x` and `y` of the two edges at the corner of `f` are
different and not adjacent, then the edge between them can be added without raising the genus. The corners
at the other vertices stay the same. -/
theorem exists_chord [Finite W] {B : SimpleGraph W} (E : CellularEmbedding B) {g : ℕ}
    (hE : GenusLe E g) (f : Flag B) (hxy : f.1.snd ≠ (E.corner f).1.snd)
    (hadj : ¬ B.Adj f.1.snd (E.corner f).1.snd) :
    ∃ (B' : SimpleGraph W) (E' : CellularEmbedding B') (hB : B ≤ B'), GenusLe E' g ∧
      B'.Adj f.1.snd (E.corner f).1.snd ∧
      (∀ a b, B'.Adj a b → B.Adj a b ∨ (a = f.1.snd ∧ b = (E.corner f).1.snd) ∨
        (a = (E.corner f).1.snd ∧ b = f.1.snd)) ∧
      ∀ a : Flag B, a.1.fst ≠ f.1.snd → a.1.fst ≠ (E.corner f).1.snd →
        E'.corner (lift hB a) = lift hB (E.corner a) := by
  set x := f.1.snd with hx
  set y := (E.corner f).1.snd with hy
  let B' : SimpleGraph W := B ⊔ edge x y
  have hB' : ∀ a b, B'.Adj a b ↔ B.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
    intro a b
    simp only [B', sup_adj, edge_adj]
    constructor
    · rintro (h | ⟨h | h, -⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl h
      · exact .inr ⟨.inl ⟨rfl, rfl⟩, hxy⟩
      · exact .inr ⟨.inr ⟨rfl, rfl⟩, hxy.symm⟩
  have hB : B ≤ B' := le_sup_left
  have h1 : B'.Adj x y := (hB' _ _).2 (.inr (.inl ⟨rfl, rfl⟩))
  let k : Bool × Bool → Flag B' := fun p => if p.1 then flag h1 p.2 else flag h1.symm p.2
  let K : Flag B ⊕ Bool × Bool → Flag B' := Sum.elim (lift hB) k
  have hK : Function.Bijective K := by
    constructor
    · rintro (a | ⟨b, t⟩) (a' | ⟨b', t'⟩) h
      · exact congrArg _ (lift_injective hB h)
      · exfalso
        have e1 := congrArg (fun f : Flag B' => f.1.fst) h
        have e2 := congrArg (fun f : Flag B' => f.1.snd) h
        have e3 := a.1.adj
        cases b'
        · rw [show a.1.fst = y from e1, show a.1.snd = x from e2] at e3
          exact hadj e3.symm
        · rw [show a.1.fst = x from e1, show a.1.snd = y from e2] at e3
          exact hadj e3
      · exfalso
        have e1 := congrArg (fun f : Flag B' => f.1.fst) h.symm
        have e2 := congrArg (fun f : Flag B' => f.1.snd) h.symm
        have e3 := a'.1.adj
        cases b
        · rw [show a'.1.fst = y from e1, show a'.1.snd = x from e2] at e3
          exact hadj e3.symm
        · rw [show a'.1.fst = x from e1, show a'.1.snd = y from e2] at e3
          exact hadj e3
      · have e1 := congrArg (fun f : Flag B' => f.1.fst) h
        have e2 := congrArg Prod.snd h
        cases b <;> cases b' <;> simp_all [K, k]
    · rintro ⟨⟨⟨a, b⟩, h⟩, t⟩
      rcases (hB' a b).1 h with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨.inl (flag h' t), rfl⟩
      · exact ⟨.inr (true, t), rfl⟩
      · exact ⟨.inr (false, t), rfl⟩
  let e := Equiv.ofBijective K hK
  have he : ∀ a, e a = K a := fun _ => rfl
  have hfst : ∀ a, (K a).1.fst = chordFst E f a := by
    rintro (a | ⟨b, t⟩)
    · rfl
    · cases b <;> rfl
  have hside : ∀ a, K (chordSide a) = otherSide (K a) := by
    rintro (a | ⟨b, t⟩)
    · rfl
    · cases b <;> rfl
  have hend : ∀ a, K (chordEnd a) = otherEnd (K a) := by
    rintro (a | ⟨b, t⟩)
    · rfl
    · cases b <;> rfl
  let E' : CellularEmbedding B' :=
    { corner := fun a => K (chordCorner E f (e.symm a))
      corner_corner := fun a => by
        rw [← he, ← he, e.symm_apply_apply, chordCorner_chordCorner hxy, e.apply_symm_apply]
      corner_ne := fun a h => by
        rw [← he, ← Equiv.eq_symm_apply] at h
        exact chordCorner_ne hxy _ h
      corner_fst := fun a => by
        rw [hfst, chordCorner_fst hxy, ← hfst, ← he, e.apply_symm_apply]
      cyclic := fun a a' h => by
        obtain ⟨b, rfl⟩ := hK.2 a
        obtain ⟨b', rfl⟩ := hK.2 a'
        rw [hfst, hfst] at h
        refine orb_map K (fun c => ?_) (fun c => ?_) (chord_cyclic b b' h)
        · have := orb_left (σ := fun a => K (chordCorner E f (e.symm a))) (τ := otherSide) (K c)
          rwa [show e.symm (K c) = c from e.symm_apply_apply c] at this
        · rw [hside]; exact orb_right _ }
  have hE' : ∀ a, E'.corner (K a) = K (chordCorner E f a) := fun a =>
    congrArg (fun c => K (chordCorner E f c)) (e.symm_apply_apply a)
  refine ⟨B', E', hB, ?_, h1, fun a b h => (hB' a b).1 h, fun a h2 h3 => ?_⟩
  · -- the numbers of faces and edges
    have h2 : E.numFaces + 1 ≤ E'.numFaces := by
      have : Finite (Quotient (orb E.corner (otherEnd (B := B)))) := Quotient.finite _
      have : Finite (Quotient (orb E'.corner (otherEnd (B := B')))) := Quotient.finite _
      unfold CellularEmbedding.numFaces classes
      rw [← Finite.card_option]
      refine Nat.card_le_card_of_surjective (Quotient.lift (fun a => oldFace E f (e.symm a)) ?_) ?_
      · intro a a' h
        have h3 : (Setoid.comap (fun a => oldFace E f (e.symm a)) ⊥) a a' := by
          refine of_orb (fun a => ?_) (fun a => ?_) h
          · obtain ⟨b, rfl⟩ := hK.2 a
            show oldFace E f (e.symm (K b)) = oldFace E f (e.symm (E'.corner (K b)))
            rw [hE', ← he, ← he, e.symm_apply_apply, e.symm_apply_apply]
            exact oldFace_corner hxy b
          · obtain ⟨b, rfl⟩ := hK.2 a
            show oldFace E f (e.symm (K b)) = oldFace E f (e.symm (otherEnd (K b)))
            rw [← hend, ← he, ← he, e.symm_apply_apply, e.symm_apply_apply]
            exact oldFace_end b
        exact h3
      · intro o
        obtain ⟨a, ha⟩ := oldFace_surjective (E := E) (f := f) o
        exact ⟨Quotient.mk _ (K a), (congrArg (oldFace E f) (e.symm_apply_apply a)).trans ha⟩
    have h3 : Nat.card B'.edgeSet ≤ Nat.card B.edgeSet + 1 := by
      have h4 : B'.edgeSet ⊆ insert s(x, y) B.edgeSet := by
        intro c
        induction c using Sym2.ind with | _ a b
        intro h
        rcases (hB' a b).1 h with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr h'
        · exact .inl rfl
        · exact .inl Sym2.eq_swap
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard h4 (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
    unfold GenusLe at hE ⊢
    omega
  · have h4 : ∀ k, cornerFlag E f k ≠ a := by
      rintro ⟨b, t⟩ rfl
      rw [cornerFlag_fst] at h2 h3
      cases b
      · exact h3 rfl
      · exact h2 rfl
    exact (hE' (.inl a)).trans (congrArg K (chordCorner_of_ne h4))

/-! ## Deleting an edge -/

/-- The isolated vertices. -/
def isolated (B : SimpleGraph W) : Set W := {w | ∀ u, ¬ B.Adj w u}

/-- Euler's inequality `|V| - |E| + |F| ≥ 2 c - g` for a cellular embedding of each component, where `c` is
the number of components. Isolated vertices have no flags, and each of them counts for one more face. -/
def Euler [Finite W] {B : SimpleGraph W} (E : CellularEmbedding B) (g : ℕ) : Prop :=
  Nat.card B.edgeSet + 2 * classes (CellularEmbedding.comp B ∅) ≤
    Nat.card W + E.numFaces + Nat.card (isolated B) + g

lemma comp_connected {B : SimpleGraph W} (hB : B.Connected) (x y : W) :
    CellularEmbedding.comp B ∅ x y := by
  obtain ⟨p⟩ := hB.preconnected x y
  induction p with
  | nil => exact (CellularEmbedding.comp B _).refl' _
  | cons h _ ih =>
    exact (CellularEmbedding.comp B _).trans'
      (CellularEmbedding.comp_dart (d := ⟨(_, _), h⟩) (by simp)) ih

lemma classes_comp_of_connected [Finite W] {B : SimpleGraph W} (hB : B.Connected) :
    classes (CellularEmbedding.comp B ∅) = 1 := by
  have := hB.nonempty
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨Quotient.mk _ (Classical.arbitrary W)⟩⟩
  rintro ⟨x⟩ ⟨y⟩
  exact Quotient.sound (comp_connected hB x y)

lemma isolated_of_connected {B : SimpleGraph W} (hB : B.Connected) {x y : W} (h : B.Adj x y) :
    isolated B = ∅ := by
  have : Nontrivial W := ⟨x, y, h.ne⟩
  refine Set.eq_empty_of_forall_notMem fun w hw => ?_
  obtain ⟨u, hu⟩ := hB.preconnected.exists_adj_of_nontrivial w
  exact hw u hu

lemma euler_iff [Finite W] {B : SimpleGraph W} (E : CellularEmbedding B) {g : ℕ} (hB : B.Connected)
    {x y : W} (h : B.Adj x y) : Euler E g ↔ GenusLe E g := by
  unfold Euler GenusLe
  rw [classes_comp_of_connected hB, isolated_of_connected hB h]
  simp

section Delete

variable {B' : SimpleGraph W} (E' : CellularEmbedding B') (e : Sym2 W)

/-- The graph without the edge `e`. -/
abbrev del (B' : SimpleGraph W) (e : Sym2 W) : SimpleGraph W := B'.deleteEdges {e}

lemma del_le : del B' e ≤ B' := deleteEdges_le _

variable {e}

lemma lift_edge (a : Flag (del B' e)) : (lift (del_le e) a).1.edge ≠ e := by
  have h := a.1.adj
  rw [deleteEdges_adj] at h
  exact fun h' => h.2 h'

/-- The flags of the other edges. -/
def unlift (a : Flag B') (h : a.1.edge ≠ e) : Flag (del B' e) :=
  (⟨(a.1.fst, a.1.snd), deleteEdges_adj.2 ⟨a.1.adj, h⟩⟩, a.2)

lemma lift_unlift (a : Flag B') (h : a.1.edge ≠ e) : lift (del_le e) (unlift a h) = a := rfl

/-- If the corner of `a` leads to the deleted edge, then the corner on the other side of this edge leads to
a different edge. -/
lemma corner_edge_ne {a : Flag B'} (ha : a.1.edge ≠ e) (h : (E'.corner a).1.edge = e) :
    (E'.corner (otherSide (E'.corner a))).1.edge ≠ e := by
  intro h1
  set b := E'.corner a with hb
  have h2 : (E'.corner (otherSide b)).1.fst = b.1.fst := E'.corner_fst _
  have h3 : (E'.corner (otherSide b)).1 = b.1 := by
    rcases (dart_edge_eq_iff _ _).1 (h1.trans h.symm) with h4 | h4
    · exact h4
    · rw [h4] at h2
      exact absurd h2 (snd_ne b)
  have h4 : E'.corner (otherSide b) = b := by
    refine Prod.ext h3 ?_
    have h5 : (E'.corner (otherSide b)).2 ≠ !b.2 := fun h => E'.corner_ne _ (Prod.ext h3 h)
    cases h6 : (E'.corner (otherSide b)).2 <;> cases h7 : b.2 <;> simp_all
  have h5 : a = otherSide b := by
    rw [← E'.corner_corner a, ← hb, ← h4, E'.corner_corner, h4]
  exact ha (by rw [h5]; exact h)

/-- The corners after the deletion of `e`. -/
noncomputable def delCorner (a : Flag (del B' e)) : Flag (del B' e) :=
  if h : (E'.corner (lift (del_le e) a)).1.edge = e then
    unlift _ (corner_edge_ne E' (lift_edge a) h)
  else unlift _ h

lemma lift_delCorner (a : Flag (del B' e)) : lift (del_le e) (delCorner E' a) =
    if (E'.corner (lift (del_le e) a)).1.edge = e then
      E'.corner (otherSide (E'.corner (lift (del_le e) a))) else E'.corner (lift (del_le e) a) := by
  unfold delCorner
  split_ifs <;> exact lift_unlift _ _

/-- The embedding after the deletion of `e`. -/
noncomputable def delEmbedding : CellularEmbedding (del B' e) where
  corner := delCorner E'
  corner_corner a := by
    apply lift_injective (del_le e)
    by_cases h : (E'.corner (lift (del_le e) a)).1.edge = e
    · have h1 := lift_delCorner E' a
      rw [ite_eq_left h] at h1
      rw [lift_delCorner, h1, E'.corner_corner, ite_eq_left (by exact h),
        CellularEmbedding.otherSide_otherSide, E'.corner_corner]
    · have h1 := lift_delCorner E' a
      rw [ite_eq_right h] at h1
      rw [lift_delCorner, h1, E'.corner_corner, ite_eq_right (lift_edge a)]
  corner_ne a h := by
    have h1 := lift_delCorner E' a
    rw [h] at h1
    split_ifs at h1 with h2
    · have h3 := congrArg E'.corner h1
      rw [E'.corner_corner] at h3
      exact CellularEmbedding.otherSide_ne _ h3.symm
    · exact E'.corner_ne _ h1.symm
  corner_fst a := by
    have h1 := congrArg (fun f : Flag B' => f.1.fst) (lift_delCorner E' a)
    refine h1.trans ?_
    split_ifs
    · exact (E'.corner_fst _).trans (E'.corner_fst _)
    · exact E'.corner_fst _
  cyclic a a' h := by
    set r := orb (delCorner E') (otherSide (B := del B' e)) with hr
    -- a flag of `e` is replaced by the flag at the same corner
    let p : Flag B' → Prop := fun b => ∀ c, (lift (del_le e) c = b ∨
      (b.1.edge = e ∧ lift (del_le e) c = E'.corner b)) → r a c
    have hside : ∀ b, p b → p (otherSide b) := by
      rintro b hb c (h | ⟨h1, h2⟩)
      · refine r.trans' (hb (otherSide c) (.inl ?_)) (r.symm' (orb_right c))
        rw [← CellularEmbedding.otherSide_otherSide b, ← h]; rfl
      · have h3 : (E'.corner (lift (del_le e) c)).1.edge = e := by rw [h2, E'.corner_corner]; exact h1
        have h4 := lift_delCorner E' c
        rw [ite_eq_left h3, h2, E'.corner_corner, CellularEmbedding.otherSide_otherSide] at h4
        exact r.trans' (hb _ (.inr ⟨h1, h4⟩)) (r.symm' (orb_left c))
    have hcorner : ∀ b, p b → p (E'.corner b) := by
      rintro b hb c (h | ⟨h1, h2⟩)
      · by_cases h1 : b.1.edge = e
        · exact hb c (.inr ⟨h1, h⟩)
        · refine r.trans' (hb (unlift b h1) (.inl rfl)) ?_
          have h3 := lift_delCorner E' (unlift b h1)
          rw [lift_unlift, ite_eq_right (by rw [← h]; exact lift_edge c), ← h] at h3
          rw [← lift_injective _ h3]
          exact orb_left _
      · rw [E'.corner_corner] at h2
        exact hb c (.inl h2)
    have h1 := orb_iff (σ := E'.corner) (τ := otherSide) (p := p)
      (fun b => ⟨hcorner b, fun h => by simpa [E'.corner_corner] using hcorner _ h⟩)
      (fun b => ⟨hside b, fun h => by
        simpa [CellularEmbedding.otherSide_otherSide] using hside _ h⟩)
      (E'.cyclic (lift (del_le e) a) (lift (del_le e) a') h)
    refine h1.1 ?_ a' (.inl rfl)
    rintro c (h2 | ⟨h2, -⟩)
    · rw [lift_injective _ h2]
    · exact absurd h2 (lift_edge a)

lemma lift_corner_of_ne {a : Flag (del B' e)} (h : a.1.fst ∉ e) :
    lift (del_le e) ((delEmbedding E' (e := e)).corner a) = E'.corner (lift (del_le e) a) := by
  refine (lift_delCorner E' a).trans (ite_eq_right fun h1 => h ?_)
  have h2 := E'.corner_fst (lift (del_le e) a)
  have h3 : (E'.corner (lift (del_le e) a)).1.fst ∈ (E'.corner (lift (del_le e) a)).1.edge :=
    Sym2.mem_mk_left _ _
  rw [h1, h2] at h3
  exact h3

lemma comp_del : CellularEmbedding.comp (del B' e) ∅ = CellularEmbedding.comp B' {e} := by
  refine Setoid.ext fun x y => ⟨CellularEmbedding.of_comp fun d _ => ?_,
    CellularEmbedding.of_comp fun d h => ?_⟩
  · have h := deleteEdges_adj.1 d.adj
    exact CellularEmbedding.comp_dart (d := (⟨(d.fst, d.snd), h.1⟩ : B'.Dart)) h.2
  · exact CellularEmbedding.comp_dart
      (d := (⟨(d.fst, d.snd), deleteEdges_adj.2 ⟨d.adj, h⟩⟩ : (del B' e).Dart)) (by simp)

/-- The faces after the deletion of `e`. The last two summands count the new isolated vertices. -/
lemma classes_faces_le [Finite W] : classes (E'.faces {e}) + Nat.card (isolated B') ≤
    (delEmbedding E' (e := e)).numFaces + Nat.card (isolated (del B' e)) := by
  set E := delEmbedding E' (e := e) with hE
  have hsub : isolated B' ⊆ isolated (del B' e) := fun w hw u h => hw u (del_le e h)
  have h1 : Nat.card (isolated (del B' e)) =
      Nat.card (isolated B') + Nat.card (isolated (del B' e) \ isolated B' : Set W) := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq, add_comm]
    exact (Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)).symm
  -- old faces are faces of the new embedding
  have hface : ∀ {a a'}, orb E.corner otherEnd a a' →
      E'.faces {e} (lift (del_le e) a) (lift (del_le e) a') := by
    intro a a' h
    refine orb_map (lift (del_le e)) (fun a => ?_) (fun a => ?_) h
    · have h2 := lift_delCorner E' a
      rw [show E.corner a = delCorner E' a from rfl, h2]
      split_ifs with h3
      · refine (orb _ _).trans' (orb_left _) ((orb _ _).trans' ?_ (orb_left _))
        have := orb_right (σ := E'.corner) (τ := CellularEmbedding.cross ({e} : Set (Sym2 W)))
          (E'.corner (lift (del_le e) a))
        rwa [CellularEmbedding.cross_of_mem (by exact h3)] at this
      · exact orb_left _
    · have := orb_right (σ := E'.corner) (τ := CellularEmbedding.cross ({e} : Set (Sym2 W)))
        (lift (del_le e) a)
      rwa [CellularEmbedding.cross_of_notMem (by exact lift_edge a)] at this
  have key : ∀ q : Quotient (E'.faces ({e} : Set (Sym2 W))),
      ∃ z : Quotient (orb E.corner (otherEnd (B := del B' e))) ⊕
        (isolated (del B' e) \ isolated B' : Set W),
      (∀ a, z = .inl (Quotient.mk _ a) → q = Quotient.mk _ (lift (del_le e) a)) ∧
      (∀ w, z = .inr w → ∃ a, a.1.fst = (w : W) ∧ q = Quotient.mk _ a ∧
        ∀ a', a'.1.fst = (w : W) → q = Quotient.mk _ a') := by
    intro q
    induction q using Quotient.inductionOn with
    | _ f =>
      by_cases h : ∃ a, E'.faces {e} f a ∧ a.1.edge ∉ ({e} : Set (Sym2 W))
      · obtain ⟨a, h2, h3⟩ := h
        refine ⟨.inl (Quotient.mk _ (unlift a h3)), fun a' ha' => ?_, fun w hw => by simp at hw⟩
        exact Quotient.sound ((E'.faces _).trans' h2 (hface (Quotient.exact (Sum.inl.inj ha'))))
      · push Not at h
        have h2 : ∀ f', f'.1.fst = f.1.fst → E'.faces {e} f f' := fun f' => E'.faces_of_isolated h
        have h3 : f.1.fst ∈ (isolated (del B' e) \ isolated B' : Set W) := by
          refine ⟨fun u hu => ?_, fun h3 => h3 _ f.1.adj⟩
          exact lift_edge (flag hu true) (h _ (h2 (lift (del_le e) (flag hu true)) rfl))
        refine ⟨.inr ⟨_, h3⟩, fun f' hf' => by simp at hf', fun w hw => ?_⟩
        obtain rfl := Sum.inr.inj hw
        exact ⟨f, rfl, rfl, fun f' hf' => Quotient.sound (h2 f' hf')⟩
  choose z hz1 hz2 using key
  have hinj : Function.Injective z := by
    intro q q' h
    rcases hq : z q with c | w
    · obtain ⟨f, rfl⟩ := Quotient.exists_rep c
      rw [hz1 q f hq, hz1 q' f (h ▸ hq)]
    · obtain ⟨f, h1, h2, -⟩ := hz2 q w hq
      obtain ⟨-, -, -, h3⟩ := hz2 q' w (h ▸ hq)
      rw [h2, h3 f h1]
  have : Finite (Quotient (orb E.corner (otherEnd (B := del B' e)))) := Quotient.finite _
  have h2 := Nat.card_le_card_of_injective z hinj
  rw [Nat.card_sum] at h2
  unfold CellularEmbedding.numFaces classes
  omega

/-- The deletion of an edge does not raise the genus. -/
theorem euler_del [Finite W] {g : ℕ} (h : Euler E' g) (d : B'.Dart) :
    Euler (delEmbedding E' (e := d.edge)) g := by
  have h1 := E'.step (R := ∅) (d := d) (by simp)
  rw [insert_empty_eq] at h1
  have h2 : E'.faces ∅ = orb E'.corner otherEnd := by
    unfold CellularEmbedding.faces
    congr 1
    funext f
    exact CellularEmbedding.cross_of_notMem (by simp)
  have h3 := classes_faces_le E' (e := d.edge)
  have h4 : Nat.card (del B' d.edge).edgeSet + 1 = Nat.card B'.edgeSet := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, edgeSet_deleteEdges]
    exact Set.ncard_sdiff_singleton_add_one d.edge_mem (Set.toFinite _)
  unfold Euler at h ⊢
  rw [comp_del]
  rw [h2] at h1
  unfold CellularEmbedding.numFaces at h h3 ⊢
  omega

end Delete

end AcyclicGenusUniversal
