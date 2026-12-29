import Conjectures.AcyclicGenusUniversal.Chord
import Mathlib.Data.Fintype.Lattice

/-!
# Joining components, and additivity of the Euler genus

* `exists_join`: components can be joined by new edges without raising the genus.
* `genus_cut`: if a graph has Euler genus at most `g + 1` and a part `T` of it is not planar, then the
  rest has Euler genus at most `g`. This is the part of Miller's additivity theorem that the written proof
  uses. It is proved here directly from the embedding.
-/

namespace AcyclicGenusUniversal

open SimpleGraph Relation TreeAlphaFragileIndependenceDegeneracy
open scoped Classical

universe u

variable {W : Type u}

/-! ## An edge between two components -/

section Bridge

variable {B : SimpleGraph W} (E : CellularEmbedding B) (a : Bool → Option (Flag B))

/-- The old flag at the new corner `(b, t)`. The new edge is drawn into the corner of the flag `a b` at the
end `b`. If this end is isolated, then `a b` is `none`. -/
noncomputable def bridgeFlag : Bool × Bool → Option (Flag B)
  | (b, true) => a b
  | (b, false) => (a b).map E.corner

/-- The corners after the new edge is drawn. -/
noncomputable def bridgeCorner : Flag B ⊕ Bool × Bool → Flag B ⊕ Bool × Bool
  | .inr k => match bridgeFlag E a k with
    | some f => .inl f
    | none => .inr (k.1, !k.2)
  | .inl f => if h : ∃ k, bridgeFlag E a k = some f then .inr h.choose else .inl (E.corner f)

variable {E a} {x y : W} (hxy : x ≠ y)
  (ha : ∀ b f, a b = some f → f.1.fst = if b then x else y)
  (hn : ∀ b, a b = none → ∀ u, ¬ B.Adj (if b then x else y) u)

lemma bridgeFlag_not {b t : Bool} {f : Flag B} (h : bridgeFlag E a (b, t) = some f) :
    bridgeFlag E a (b, !t) = some (E.corner f) := by
  cases t
  · obtain ⟨f', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [bridgeFlag, Bool.not_false]
    rw [E.corner_corner, h1]
  · simp only [bridgeFlag] at h
    simp [bridgeFlag, h]

lemma bridgeFlag_none {b t : Bool} : bridgeFlag E a (b, t) = none ↔ a b = none := by
  cases t <;> simp [bridgeFlag]

include ha in
lemma bridgeFlag_fst {b t : Bool} {f : Flag B} (h : bridgeFlag E a (b, t) = some f) :
    f.1.fst = if b then x else y := by
  cases t
  · obtain ⟨f', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [E.corner_fst]; exact ha b f' h1
  · exact ha b f h

include hxy ha in
lemma bridgeFlag_injective {k k' : Bool × Bool} {f : Flag B} (h : bridgeFlag E a k = some f)
    (h' : bridgeFlag E a k' = some f) : k = k' := by
  obtain ⟨b, t⟩ := k
  obtain ⟨b', t'⟩ := k'
  have h1 := (bridgeFlag_fst ha h).symm.trans (bridgeFlag_fst ha h')
  have h2 : b = b' := by cases b <;> cases b' <;> simp_all
  subst h2
  by_cases h3 : t = t'
  · rw [h3]
  · have h4 : t' = !t := by cases t <;> cases t' <;> simp_all
    rw [h4, bridgeFlag_not h] at h'
    exact absurd (Option.some.inj h') (E.corner_ne _)

lemma bridgeCorner_new {k : Bool × Bool} {f : Flag B} (h : bridgeFlag E a k = some f) :
    bridgeCorner E a (.inr k) = .inl f := by
  simp only [bridgeCorner, h]

lemma bridgeCorner_none {k : Bool × Bool} (h : bridgeFlag E a k = none) :
    bridgeCorner E a (.inr k) = .inr (k.1, !k.2) := by
  simp only [bridgeCorner, h]

include hxy ha in
lemma bridgeCorner_old {k : Bool × Bool} {f : Flag B} (h : bridgeFlag E a k = some f) :
    bridgeCorner E a (.inl f) = .inr k := by
  have h1 : ∃ k, bridgeFlag E a k = some f := ⟨k, h⟩
  simp only [bridgeCorner, dite_eq_left h1]
  exact congrArg _ (bridgeFlag_injective hxy ha h1.choose_spec h)

lemma bridgeCorner_of_ne {f : Flag B} (h : ∀ k, bridgeFlag E a k ≠ some f) :
    bridgeCorner E a (.inl f) = .inl (E.corner f) := by
  have h1 : ¬ ∃ k, bridgeFlag E a k = some f := fun ⟨k, hk⟩ => h k hk
  simp only [bridgeCorner, dite_eq_right h1]

lemma bridgeFlag_ne_corner {f : Flag B} (h : ∀ k, bridgeFlag E a k ≠ some f) (k : Bool × Bool) :
    bridgeFlag E a k ≠ some (E.corner f) := by
  intro h1
  have h2 := bridgeFlag_not (b := k.1) (t := k.2) h1
  rw [E.corner_corner] at h2
  exact h _ h2

include hxy ha in
lemma bridgeCorner_bridgeCorner (f : Flag B ⊕ Bool × Bool) :
    bridgeCorner E a (bridgeCorner E a f) = f := by
  rcases f with f | k
  · by_cases h : ∃ k, bridgeFlag E a k = some f
    · obtain ⟨k, h⟩ := h
      rw [bridgeCorner_old hxy ha h, bridgeCorner_new h]
    · push Not at h
      rw [bridgeCorner_of_ne h, bridgeCorner_of_ne (bridgeFlag_ne_corner h), E.corner_corner]
  · rcases h : bridgeFlag E a k with _ | f
    · rw [bridgeCorner_none h, bridgeCorner_none
        (bridgeFlag_none.2 (bridgeFlag_none.1 (show bridgeFlag E a (k.1, k.2) = none from h)))]
      simp
    · rw [bridgeCorner_new h, bridgeCorner_old hxy ha h]

include hxy ha in
lemma bridgeCorner_ne (f : Flag B ⊕ Bool × Bool) : bridgeCorner E a f ≠ f := by
  rcases f with f | k
  · by_cases h : ∃ k, bridgeFlag E a k = some f
    · obtain ⟨k, h⟩ := h
      rw [bridgeCorner_old hxy ha h]; simp
    · push Not at h
      rw [bridgeCorner_of_ne h]
      exact fun h => E.corner_ne f (Sum.inl.inj h)
  · rcases h : bridgeFlag E a k with _ | f
    · rw [bridgeCorner_none h]
      intro h1
      have := congrArg Prod.snd (Sum.inr.inj h1)
      simp at this
    · rw [bridgeCorner_new h]; simp

/-- The vertex at a flag. -/
def bridgeFst (x y : W) : Flag B ⊕ Bool × Bool → W
  | .inl f => f.1.fst
  | .inr (b, _) => if b then x else y

include hxy ha in
lemma bridgeCorner_fst (f : Flag B ⊕ Bool × Bool) :
    bridgeFst x y (bridgeCorner E a f) = bridgeFst x y f := by
  rcases f with f | k
  · by_cases h : ∃ k, bridgeFlag E a k = some f
    · obtain ⟨k, h⟩ := h
      rw [bridgeCorner_old hxy ha h]
      exact (bridgeFlag_fst ha (b := k.1) (t := k.2) h).symm
    · push Not at h
      rw [bridgeCorner_of_ne h]
      exact E.corner_fst f
  · rcases h : bridgeFlag E a k with _ | f
    · rw [bridgeCorner_none h]; rfl
    · rw [bridgeCorner_new h]
      exact bridgeFlag_fst ha (b := k.1) (t := k.2) h

include hxy ha hn in
lemma bridge_cyclic (f f' : Flag B ⊕ Bool × Bool) (h : bridgeFst x y f = bridgeFst x y f') :
    orb (bridgeCorner E a) chordSide f f' := by
  set r := orb (bridgeCorner E a) (chordSide (B := B)) with hr
  have h2 : ∀ b t, r (.inr (b, t)) (.inr (b, !t)) := fun b t => orb_right _
  have h1 : ∀ {k f}, bridgeFlag E a k = some f → r (.inr k) (.inl f) := fun {k f} h => by
    rw [← bridgeCorner_new h]; exact orb_left _
  have h3 : ∀ f f' : Flag B, f.1.fst = f'.1.fst → r (.inl f) (.inl f') := by
    intro f f' h
    refine orb_map Sum.inl (fun f => ?_) (fun a => orb_right _) (E.cyclic f f' h)
    by_cases h : ∃ k, bridgeFlag E a k = some f
    · obtain ⟨⟨b, t⟩, h⟩ := h
      exact r.trans' (r.symm' (h1 h)) (r.trans' (h2 b t) (h1 (bridgeFlag_not h)))
    · push Not at h
      rw [← bridgeCorner_of_ne h]
      exact orb_left _
  -- a flag of the new edge at a vertex that is not isolated
  have h4 : ∀ b t (f : Flag B), f.1.fst = (if b then x else y) → r (.inr (b, t)) (.inl f) := by
    intro b t f hf
    rcases h5 : bridgeFlag E a (b, t) with _ | f'
    · exact absurd f.1.adj (by rw [hf]; exact hn b (bridgeFlag_none.1 h5) _)
    · exact r.trans' (h1 h5) (h3 _ _ ((bridgeFlag_fst ha h5).trans hf.symm))
  rcases f with f | ⟨b, t⟩ <;> rcases f' with f' | ⟨b', t'⟩
  · exact h3 f f' h
  · exact r.symm' (h4 b' t' f h)
  · exact h4 b t f' h.symm
  · have h5 : b = b' := by
      simp only [bridgeFst] at h
      cases b <;> cases b' <;> simp_all
    subst h5
    by_cases h6 : t = t'
    · rw [h6]
    · have h7 : t' = !t := by cases t <;> cases t' <;> simp_all
      rw [h7]; exact h2 b t

/-- The old face of a flag. A new flag at an isolated vertex gets the face of this vertex. -/
noncomputable def bridgeFace (E : CellularEmbedding B) (a : Bool → Option (Flag B)) :
    Flag B ⊕ Bool × Bool → Quotient (orb E.corner otherEnd) ⊕ Bool
  | .inl f => .inl (Quotient.mk _ f)
  | .inr (b, _) => match a b with
    | some f => .inl (Quotient.mk _ f)
    | none => .inr b

lemma bridgeFace_new {k : Bool × Bool} {f : Flag B} (h : bridgeFlag E a k = some f) :
    bridgeFace E a (.inr k) = .inl (Quotient.mk _ f) := by
  obtain ⟨b, t⟩ := k
  cases t
  · obtain ⟨f', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [bridgeFace, h1]
    exact congrArg _ (Quotient.sound (orb_left _))
  · have h1 : a b = some f := h
    simp only [bridgeFace, h1]

include hxy ha in
lemma bridgeFace_corner (f : Flag B ⊕ Bool × Bool) :
    bridgeFace E a f = bridgeFace E a (bridgeCorner E a f) := by
  rcases f with f | k
  · by_cases h : ∃ k, bridgeFlag E a k = some f
    · obtain ⟨k, h⟩ := h
      rw [bridgeCorner_old hxy ha h, bridgeFace_new h]; rfl
    · push Not at h
      rw [bridgeCorner_of_ne h]
      exact congrArg Sum.inl (Quotient.sound (orb_left _))
  · rcases h : bridgeFlag E a k with _ | f
    · rw [bridgeCorner_none h]; rfl
    · rw [bridgeCorner_new h, bridgeFace_new h]; rfl

/-- The number of faces after the new edge is drawn. -/
lemma card_bridgeFace_le [Finite W] (hxy : x ≠ y)
    (ha : ∀ b f, a b = some f → f.1.fst = if b then x else y) :
    E.numFaces + Nat.card {b // a b = none} ≤ classes (orb (bridgeCorner E a) chordEnd) + 1 := by
  let r₀ : Setoid (Flag B ⊕ Bool × Bool) := Setoid.comap (bridgeFace E a) ⊥
  have : Finite (Quotient (orb E.corner (otherEnd (B := B)))) := Quotient.finite _
  have h1 : E.numFaces + Nat.card {b // a b = none} ≤ classes r₀ := by
    unfold CellularEmbedding.numFaces classes
    rw [← Nat.card_sum]
    let F : Quotient r₀ → Quotient (orb E.corner (otherEnd (B := B))) ⊕ Bool :=
      Quotient.lift (bridgeFace E a) fun _ _ h => h
    have : Finite (Quotient r₀) := Quotient.finite _
    have hrange : ∀ z : Quotient (orb E.corner (otherEnd (B := B))) ⊕ {b // a b = none},
        ∃ q, F q = z.map id Subtype.val := by
      rintro (q | ⟨b, hb⟩)
      · obtain ⟨f, rfl⟩ := Quotient.exists_rep q
        exact ⟨Quotient.mk _ (.inl f), rfl⟩
      · refine ⟨Quotient.mk _ (.inr (b, true)), ?_⟩
        show bridgeFace E a (.inr (b, true)) = .inr b
        simp only [bridgeFace, hb]
    choose z hz using hrange
    refine Nat.card_le_card_of_injective z fun p q h => ?_
    have h2 := (hz p).symm.trans ((congrArg F h).trans (hz q))
    exact Sum.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩ h2
  have h2 : classes (link r₀ (.inr (true, true)) (.inr (false, true))) ≤
      classes (orb (bridgeCorner E a) (chordEnd (B := B))) := by
    refine classes_anti fun {p q} h => of_orb (fun f => ?_) (fun f => ?_) h
    · exact le_link (bridgeFace_corner hxy ha f)
    · rcases f with f | ⟨b, t⟩
      · exact le_link (congrArg Sum.inl (Quotient.sound (orb_right f)))
      · have h3 : ∀ b t, r₀ (.inr (b, t)) (.inr (b, true)) := fun b t => rfl
        have h4 : link r₀ (.inr (b, true)) (.inr (!b, true)) (.inr (b, t)) (.inr (!b, t)) :=
          (link _ _ _).trans' (le_link (h3 b t)) ((link _ _ _).trans' link_pair
            (le_link (r₀.symm' (h3 _ t))))
        cases b
        · refine of_link (fun h => le_link h) ((link _ _ _).symm' link_pair) h4
        · exact h4
  have h3 := classes_le_link (r := r₀) (.inr (true, true)) (.inr (false, true))
  omega

end Bridge

/-- Two components can be joined by an edge. -/
lemma exists_bridge [Finite W] {B : SimpleGraph W} (E : CellularEmbedding B) {g : ℕ} (hE : Euler E g)
    {x y : W} (h : ¬ CellularEmbedding.comp B ∅ x y) :
    ∃ (B' : SimpleGraph W) (E' : CellularEmbedding B'), B ≤ B' ∧ Euler E' g ∧
      classes (CellularEmbedding.comp B' ∅) + 1 ≤ classes (CellularEmbedding.comp B ∅) := by
  have hxy : x ≠ y := by rintro rfl; exact h ((CellularEmbedding.comp B ∅).refl' _)
  have hadj : ¬ B.Adj x y := fun h' => h (CellularEmbedding.comp_dart (d := ⟨(x, y), h'⟩) (by simp))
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
  -- the corners into which the edge is drawn
  have hex : ∀ b : Bool, ∃ o : Option (Flag B), (∀ f, o = some f → f.1.fst = if b then x else y) ∧
      (o = none → ∀ u, ¬ B.Adj (if b then x else y) u) := by
    intro b
    by_cases h2 : ∃ u, B.Adj (if b then x else y) u
    · obtain ⟨u, hu⟩ := h2
      exact ⟨some (flag hu true), fun f hf => by rw [← Option.some.inj hf], fun h => by simp at h⟩
    · push Not at h2
      exact ⟨none, fun f hf => by simp at hf, fun _ => h2⟩
  choose a ha hn using hex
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
  have hfst : ∀ a, (K a).1.fst = bridgeFst x y a := by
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
    { corner := fun f => K (bridgeCorner E a (e.symm f))
      corner_corner := fun f => by
        rw [← he, ← he, e.symm_apply_apply, bridgeCorner_bridgeCorner hxy ha, e.apply_symm_apply]
      corner_ne := fun f h => by
        rw [← he, ← Equiv.eq_symm_apply] at h
        exact bridgeCorner_ne hxy ha _ h
      corner_fst := fun f => by
        rw [hfst, bridgeCorner_fst hxy ha, ← hfst, ← he, e.apply_symm_apply]
      cyclic := fun f f' h => by
        obtain ⟨b, rfl⟩ := hK.2 f
        obtain ⟨b', rfl⟩ := hK.2 f'
        rw [hfst, hfst] at h
        refine orb_map K (fun c => ?_) (fun c => ?_)
          (bridge_cyclic (E := E) hxy ha hn b b' h)
        · have := orb_left (σ := fun f => K (bridgeCorner E a (e.symm f))) (τ := otherSide) (K c)
          rwa [show e.symm (K c) = c from e.symm_apply_apply c] at this
        · rw [hside]; exact orb_right _ }
  -- the number of components
  have hcomp : classes (CellularEmbedding.comp B' ∅) + 1 ≤ classes (CellularEmbedding.comp B ∅) := by
    refine le_trans (Nat.add_le_add_right (classes_anti fun {p q} h2 => ?_) 1) (classes_link_lt h)
    refine of_link (fun h3 => ?_)
      (CellularEmbedding.comp_dart (d := (⟨(x, y), h1⟩ : B'.Dart)) (by simp)) h2
    exact CellularEmbedding.of_comp (fun d _ => CellularEmbedding.comp_dart
      (d := (⟨(d.fst, d.snd), hB d.adj⟩ : B'.Dart)) (by simp)) h3
  refine ⟨B', E', hB, ?_, hcomp⟩
  have h2 : classes (orb (bridgeCorner E a) (chordEnd (B := B))) ≤ E'.numFaces := by
    have : Finite (Quotient (orb E'.corner (otherEnd (B := B')))) := Quotient.finite _
    unfold CellularEmbedding.numFaces classes
    refine Nat.card_le_card_of_surjective (Quotient.map' e.symm fun f f' h => ?_) ?_
    · refine orb_map e.symm (fun f => ?_) (fun f => ?_) h
      · have h3 : e.symm (E'.corner f) = bridgeCorner E a (e.symm f) := e.symm_apply_apply _
        rw [h3]; exact orb_left _
      · obtain ⟨b, rfl⟩ := hK.2 f
        rw [← hend, ← he, ← he, e.symm_apply_apply, e.symm_apply_apply]
        exact orb_right _
    · rintro ⟨b⟩
      exact ⟨Quotient.mk _ (K b), congrArg (Quotient.mk _) (e.symm_apply_apply b)⟩
  have h3 := card_bridgeFace_le (E := E) hxy ha
  have h4 : Nat.card B'.edgeSet ≤ Nat.card B.edgeSet + 1 := by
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
  -- the number of isolated vertices
  have h5 : Nat.card (isolated B) ≤ Nat.card (isolated B') + Nat.card {b // a b = none} := by
    rw [← Nat.card_sum]
    have key : ∀ w : isolated B, ∃ z : isolated B' ⊕ {b // a b = none},
        z.elim Subtype.val (fun b => if b.1 then x else y) = (w : W) := by
      rintro ⟨w, hw⟩
      by_cases hwx : w = x
      · have h6 : a true = none := by
          rcases h7 : a true with _ | f
          · rfl
          · exact absurd f.1.adj (by rw [ha true f h7]; exact hwx ▸ hw _)
        exact ⟨.inr ⟨true, h6⟩, hwx.symm⟩
      by_cases hwy : w = y
      · have h6 : a false = none := by
          rcases h7 : a false with _ | f
          · rfl
          · exact absurd f.1.adj (by rw [ha false f h7]; exact hwy ▸ hw _)
        exact ⟨.inr ⟨false, h6⟩, hwy.symm⟩
      · refine ⟨.inl ⟨w, fun u hu => ?_⟩, rfl⟩
        rcases (hB' w u).1 hu with h | ⟨h, -⟩ | ⟨h, -⟩
        · exact hw u h
        · exact hwx h
        · exact hwy h
    choose z hz using key
    exact Nat.card_le_card_of_injective z fun p q h => Subtype.ext (by rw [← hz p, h, hz q])
  unfold Euler at hE ⊢
  omega

/-- All components can be joined. -/
lemma exists_join [Finite W] [Nontrivial W] {g : ℕ} (n : ℕ) : ∀ {B : SimpleGraph W}
    (E : CellularEmbedding B), classes (CellularEmbedding.comp B ∅) = n → Euler E g →
    ∃ (B' : SimpleGraph W) (E' : CellularEmbedding B'), B ≤ B' ∧ B'.Connected ∧ GenusLe E' g := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B E hn hE
  by_cases h : ∃ x y, ¬ CellularEmbedding.comp B ∅ x y
  · obtain ⟨x, y, h⟩ := h
    obtain ⟨B₁, E₁, h1, h2, h3⟩ := exists_bridge E hE h
    obtain ⟨B', E', h4, h5, h6⟩ := ih _ (by omega) E₁ rfl h2
    exact ⟨B', E', h1.trans h4, h5, h6⟩
  · push Not at h
    have hB : B.Connected := by
      refine ⟨fun x y => ?_⟩
      exact CellularEmbedding.of_comp (s := B.reachableSetoid) (fun d _ => d.adj.reachable) (h x y)
    obtain ⟨x⟩ : Nonempty W := inferInstance
    obtain ⟨y, hy⟩ := hB.preconnected.exists_adj_of_nontrivial x
    exact ⟨B, E, le_rfl, hB, (euler_iff E hB hy).1 hE⟩

/-- A graph that has a cellular embedding in several surfaces of total Euler genus at most `g`. -/
lemma eulerGenusAtMost_of_euler {N g : ℕ} (hN : 2 ≤ N) {B : SimpleGraph (Fin N)}
    (E : CellularEmbedding B) (hE : Euler E g) : EulerGenusAtMost B g := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  obtain ⟨B', E', h1, h2, h3⟩ := exists_join _ E rfl hE
  unfold GenusLe at h3
  rw [Nat.card_fin] at h3
  exact ⟨N, B', E', h2, IsContained.of_le h1, h3⟩

/-- A graph with at most one vertex is planar. -/
lemma planar_of_subsingleton {V : Type*} [Subsingleton V] (A : SimpleGraph V) (g : ℕ) :
    EulerGenusAtMost A g := by
  have hno : ∀ f : Flag (⊥ : SimpleGraph (Fin 2)), False := fun f => f.1.adj
  let E : CellularEmbedding (⊥ : SimpleGraph (Fin 2)) :=
    { corner := id
      corner_corner := fun _ => rfl
      corner_ne := fun f => (hno f).elim
      corner_fst := fun f => rfl
      cyclic := fun f => (hno f).elim }
  have hE : Euler E g := by
    have h1 : classes (CellularEmbedding.comp (⊥ : SimpleGraph (Fin 2)) ∅) ≤ 2 := by
      have := Nat.card_le_card_of_surjective
        (Quotient.mk (CellularEmbedding.comp (⊥ : SimpleGraph (Fin 2)) ∅)) Quotient.mk_surjective
      rwa [Nat.card_fin] at this
    have h2 : isolated (⊥ : SimpleGraph (Fin 2)) = Set.univ :=
      Set.eq_univ_of_forall fun _ _ h => h
    unfold Euler
    rw [h2, Nat.card_congr (Equiv.Set.univ _), Nat.card_fin]
    simp only [edgeSet_bot, Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    omega
  obtain ⟨N, B, E', h1, ⟨φ⟩, h3⟩ := eulerGenusAtMost_of_euler le_rfl E hE
  refine ⟨N, B, E', h1, ⟨⟨⟨fun _ => φ 0, fun {a b} h => ?_⟩, fun a b _ => Subsingleton.elim a b⟩⟩, h3⟩
  exact absurd (Subsingleton.elim a b) h.ne

/-! ## Parts of an embedded graph -/

/-- All edges outside a subgraph can be deleted. -/
lemma exists_delete [Finite W] {g : ℕ} {H : SimpleGraph W} (n : ℕ) : ∀ {B : SimpleGraph W}
    (E : CellularEmbedding B), Nat.card B.edgeSet = n → H ≤ B → Euler E g →
    ∃ E' : CellularEmbedding H, Euler E' g := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B E hn hHB hE
  by_cases h : ∃ d : B.Dart, ¬ H.Adj d.fst d.snd
  · obtain ⟨d, hd⟩ := h
    refine ih _ ?_ (delEmbedding E (e := d.edge)) rfl (fun a b h => ?_) (euler_del E hE d)
    · rw [← hn, Nat.card_coe_set_eq, Nat.card_coe_set_eq, edgeSet_deleteEdges]
      have := Set.ncard_sdiff_singleton_add_one d.edge_mem (Set.toFinite _)
      omega
    · refine deleteEdges_adj.2 ⟨hHB h, fun h' => ?_⟩
      have h1 : H.Adj d.fst d.snd := by
        rcases Sym2.eq_iff.1 (show s(a, b) = s(d.fst, d.snd) from h') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact h.symm
      exact hd h1
  · push Not at h
    obtain rfl : H = B := le_antisymm hHB fun a b hab => h ⟨(a, b), hab⟩
    exact ⟨E, hE⟩

section Part

variable {H : SimpleGraph W} (E : CellularEmbedding H) {X : Set W}

/-- The edges in `X`, where no edge leaves `X`. -/
def part (H : SimpleGraph W) {X : Set W} (hX : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∈ X)) :
    SimpleGraph W where
  Adj a b := H.Adj a b ∧ a ∈ X
  symm := ⟨fun _ _ h => ⟨h.1.symm, (hX _ _ h.1).1 h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable (hX : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∈ X))

lemma part_le : part H hX ≤ H := fun _ _ h => h.1

/-- A flag at a vertex in `X`. -/
def unpart (f : Flag H) (h : f.1.fst ∈ X) : Flag (part H hX) := (⟨(f.1.fst, f.1.snd), f.1.adj, h⟩, f.2)

/-- The corners of a part. -/
def partCorner (f : Flag (part H hX)) : Flag (part H hX) :=
  unpart hX (E.corner (lift (part_le hX) f)) (by rw [E.corner_fst]; exact f.1.adj.2)

lemma lift_partCorner (f : Flag (part H hX)) :
    lift (part_le hX) (partCorner E hX f) = E.corner (lift (part_le hX) f) := rfl

/-- The embedding of a part. -/
def partEmbedding : CellularEmbedding (part H hX) where
  corner := partCorner E hX
  corner_corner f := lift_injective (part_le hX) (by
    rw [lift_partCorner, lift_partCorner, E.corner_corner])
  corner_ne f h := E.corner_ne _ (congrArg (lift (part_le hX)) h)
  corner_fst f := E.corner_fst _
  cyclic f f' h := by
    let p : Flag H → Prop := fun b => ∃ c, lift (part_le hX) c = b ∧
      orb (partCorner E hX) otherSide f c
    have h1 : ∀ b, p b → p (E.corner b) := by
      rintro _ ⟨c, rfl, hc⟩
      exact ⟨partCorner E hX c, rfl, (orb _ _).trans' hc (orb_left c)⟩
    have h2 : ∀ b, p b → p (otherSide b) := by
      rintro _ ⟨c, rfl, hc⟩
      exact ⟨otherSide c, rfl, (orb _ _).trans' hc (orb_right c)⟩
    obtain ⟨c, h3, h4⟩ := (orb_iff (σ := E.corner) (τ := otherSide) (p := p)
      (fun b => ⟨h1 b, fun h => by simpa [E.corner_corner] using h1 _ h⟩)
      (fun b => ⟨h2 b, fun h => by simpa [CellularEmbedding.otherSide_otherSide] using h2 _ h⟩)
      (E.cyclic (lift (part_le hX) f) (lift (part_le hX) f') h)).1 ⟨f, rfl, (orb _ _).refl' _⟩
    rwa [lift_injective _ h3] at h4

/-- The genus is additive for two parts without edges between them. -/
lemma euler_part [Finite W] {g : ℕ} (hE : Euler E (g + 1))
    (hX' : ∀ a b, H.Adj a b → (a ∈ Xᶜ ↔ b ∈ Xᶜ)) (h0 : ¬ Euler (partEmbedding E hX) 0) :
    Euler (partEmbedding E hX') g := by
  set E₁ := partEmbedding E hX with hE₁
  set E₂ := partEmbedding E hX' with hE₂
  have hlift1 : ∀ {f f'}, orb E₁.corner otherEnd f f' →
      orb E.corner otherEnd (lift (part_le hX) f) (lift (part_le hX) f') := fun h =>
    orb_map (lift (part_le hX)) (fun f => orb_left _) (fun f => orb_right _) h
  have hlift2 : ∀ {f f'}, orb E₂.corner otherEnd f f' →
      orb E.corner otherEnd (lift (part_le hX') f) (lift (part_le hX') f') := fun h =>
    orb_map (lift (part_le hX')) (fun f => orb_left _) (fun f => orb_right _) h
  -- faces
  have h1 : E.numFaces ≤ E₁.numFaces + E₂.numFaces := by
    have : Finite (Quotient (orb E₁.corner (otherEnd (B := part H hX)))) := Quotient.finite _
    have : Finite (Quotient (orb E₂.corner (otherEnd (B := part H hX')))) := Quotient.finite _
    unfold CellularEmbedding.numFaces classes
    rw [← Nat.card_sum]
    refine Nat.card_le_card_of_surjective (Sum.elim
      (Quotient.map' (lift (part_le hX)) fun _ _ h => hlift1 h)
      (Quotient.map' (lift (part_le hX')) fun _ _ h => hlift2 h)) ?_
    rintro ⟨f⟩
    by_cases hf : f.1.fst ∈ X
    · exact ⟨.inl (Quotient.mk _ (unpart hX f hf)), rfl⟩
    · exact ⟨.inr (Quotient.mk _ (unpart hX' f hf)), rfl⟩
  -- edges
  have h2 : Nat.card (part H hX).edgeSet + Nat.card (part H hX').edgeSet ≤ Nat.card H.edgeSet := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← Set.ncard_union_eq]
    · exact Set.ncard_le_ncard (Set.union_subset (edgeSet_mono (part_le hX))
        (edgeSet_mono (part_le hX'))) (Set.toFinite _)
    · rw [Set.disjoint_left]
      intro e
      induction e using Sym2.ind with | _ a b
      exact fun h h' => h'.2 h.2
  -- isolated vertices
  have h3 : Nat.card W + Nat.card (isolated H) ≤
      Nat.card (isolated (part H hX)) + Nat.card (isolated (part H hX')) := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      ← Set.ncard_union_add_ncard_inter, ← Set.ncard_univ]
    refine Nat.add_le_add (Set.ncard_le_ncard (fun w _ => ?_) (Set.toFinite _))
      (Set.ncard_le_ncard (fun w hw => ⟨fun u h => hw u h.1, fun u h => hw u h.1⟩) (Set.toFinite _))
    by_cases hw : w ∈ X
    · exact .inr fun u h => h.2 hw
    · exact .inl fun u h => hw h.2
  -- components
  have h4 : classes (CellularEmbedding.comp (part H hX) ∅) +
      classes (CellularEmbedding.comp (part H hX') ∅) ≤
      classes (CellularEmbedding.comp H ∅) + Nat.card W := by
    have key : ∀ {Y : Set W} (hY : ∀ a b, H.Adj a b → (a ∈ Y ↔ b ∈ Y)) {a b : W},
        CellularEmbedding.comp H ∅ a b → (a ∈ Y ↔ b ∈ Y) ∧
          (a ∈ Y → CellularEmbedding.comp (part H hY) ∅ a b) := by
      intro Y hY a b h
      let s : Setoid W :=
        { r := fun a b => (a ∈ Y ↔ b ∈ Y) ∧ (a ∈ Y → CellularEmbedding.comp (part H hY) ∅ a b)
          iseqv := ⟨fun a => ⟨Iff.rfl, fun _ => (CellularEmbedding.comp _ _).refl' _⟩,
            fun h => ⟨h.1.symm, fun ha => (CellularEmbedding.comp _ _).symm' (h.2 (h.1.2 ha))⟩,
            fun h h' => ⟨h.1.trans h'.1, fun ha =>
              (CellularEmbedding.comp _ _).trans' (h.2 ha) (h'.2 (h.1.1 ha))⟩⟩ }
      exact CellularEmbedding.of_comp (s := s) (fun d _ => ⟨hY _ _ d.adj, fun hd =>
        CellularEmbedding.comp_dart
          (d := (⟨(d.fst, d.snd), d.adj, hd⟩ : (part H hY).Dart)) (by simp)⟩) h
    unfold classes
    rw [← Nat.card_sum, ← Nat.card_sum]
    let m₁ : Quotient (CellularEmbedding.comp (part H hX) ∅) →
        Quotient (CellularEmbedding.comp H ∅) ⊕ W := fun q =>
      if q.out ∈ X then .inl (Quotient.mk _ q.out) else .inr q.out
    let m₂ : Quotient (CellularEmbedding.comp (part H hX') ∅) →
        Quotient (CellularEmbedding.comp H ∅) ⊕ W := fun q =>
      if q.out ∈ X then .inr q.out else .inl (Quotient.mk _ q.out)
    refine Nat.card_le_card_of_injective (Sum.elim m₁ m₂) ?_
    rintro (p | p) (q | q) h
    · simp only [Sum.elim_inl, m₁] at h
      refine congrArg _ ?_
      split_ifs at h with k1 k2 k2
      · rw [← p.out_eq, ← q.out_eq]
        exact Quotient.sound ((key hX (Quotient.exact (Sum.inl.inj h))).2 k1)
      · rw [← p.out_eq, ← q.out_eq, Sum.inr.inj h]
    · exfalso
      simp only [Sum.elim_inl, Sum.elim_inr, m₁, m₂] at h
      split_ifs at h with k1 k2 k2
      · exact k2 ((key hX (Quotient.exact (Sum.inl.inj h))).1.1 k1)
      · exact k1 (Sum.inr.inj h ▸ k2)
    · exfalso
      simp only [Sum.elim_inl, Sum.elim_inr, m₁, m₂] at h
      split_ifs at h with k1 k2 k2
      · exact k2 (Sum.inr.inj h ▸ k1)
      · exact k1 ((key hX (Quotient.exact (Sum.inl.inj h))).1.2 k2)
    · simp only [Sum.elim_inr, m₂] at h
      refine congrArg _ ?_
      split_ifs at h with k1 k2 k2
      · rw [← p.out_eq, ← q.out_eq, Sum.inr.inj h]
      · rw [← p.out_eq, ← q.out_eq]
        exact Quotient.sound ((key hX' (Quotient.exact (Sum.inl.inj h))).2 k1)
  unfold Euler at hE h0 ⊢
  omega

end Part

/-- If a graph has Euler genus at most `g + 1` and the subgraph induced on `T` is not planar, then the
subgraph induced on the other vertices has Euler genus at most `g`. -/
theorem genus_cut {V : Type*} {A : SimpleGraph V} {g : ℕ} (hA : EulerGenusAtMost A (g + 1)) {T : Set V}
    (hT : ¬ EulerGenusAtMost (A.induce T) 0) : EulerGenusAtMost (A.induce Tᶜ) g := by
  obtain ⟨N, B, E, hB, ⟨φ, hφ⟩, hE⟩ := hA
  by_cases hN : N ≤ 1
  · exfalso
    have : Subsingleton (Fin N) := Fin.subsingleton_iff_le_one.2 hN
    have : Subsingleton V := hφ.subsingleton
    exact hT (planar_of_subsingleton _ _)
  let ψ : V ↪ Fin N := ⟨φ, hφ⟩
  -- the edges between the two parts are deleted
  let X : Set (Fin N) := ψ '' T
  have hψ : ∀ v, ψ v ∈ X ↔ v ∈ T := fun v => ψ.injective.mem_set_image
  let H : SimpleGraph (Fin N) :=
    { Adj := fun a b => (A.map ψ).Adj a b ∧ (a ∈ X ↔ b ∈ X)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hHB : H ≤ B := by
    rintro _ _ ⟨⟨-, a, b, h, rfl, rfl⟩, -⟩
    exact φ.map_adj h
  have hE' : Euler E (g + 1) := by
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨x⟩ : Nonempty (Fin N) := inferInstance
    obtain ⟨y, hy⟩ := hB.preconnected.exists_adj_of_nontrivial x
    refine (euler_iff E hB hy).2 ?_
    unfold GenusLe
    rwa [Nat.card_fin]
  obtain ⟨E₁, hE₁⟩ := exists_delete _ E rfl hHB hE'
  have hX : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∈ X) := fun _ _ h => h.2
  have hX' : ∀ a b, H.Adj a b → (a ∈ Xᶜ ↔ b ∈ Xᶜ) := fun _ _ h => not_congr h.2
  have hcopy : ∀ {S : Set V} {Y : Set (Fin N)} (hY : ∀ a b, H.Adj a b → (a ∈ Y ↔ b ∈ Y)),
      (∀ v ∈ S, ψ v ∈ Y) → (∀ u ∈ S, ∀ v ∈ S, (ψ u ∈ X ↔ ψ v ∈ X)) → A.induce S ⊑ part H hY := by
    intro S Y hY h1 h2
    refine ⟨⟨⟨fun v => ψ v, fun {u v} h => ⟨⟨map_adj_apply.2 h, h2 u u.2 v v.2⟩, h1 u u.2⟩⟩, ?_⟩⟩
    exact fun u v h => Subtype.ext (ψ.injective h)
  refine (eulerGenusAtMost_of_euler (by omega) _ (euler_part E₁ hX hE₁ hX' fun h => hT ?_)).mono
    (hcopy hX' (fun v hv h => hv ((hψ v).1 h)) fun u hu v hv =>
      iff_of_false (fun h => hu ((hψ u).1 h)) (fun h => hv ((hψ v).1 h)))
  exact (eulerGenusAtMost_of_euler (by omega) _ h).mono
    (hcopy hX (fun v hv => (hψ v).2 hv) fun u hu v hv => iff_of_true ((hψ u).2 hu) ((hψ v).2 hv))

end AcyclicGenusUniversal
