import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith

/-!
# Planar graphs by rotation systems

A finite graph is planar if it has a rotation system in which every connected component has genus
zero. This is the usual combinatorial form of an embedding in the sphere. Mathlib has no planar graphs.

* `IsPlanar.card_edges_le`: a planar graph has at most three times as many edges as vertices.
* `IsPlanar.card_edges_add_six_le`: Euler's bound `|E| ≤ 3|V| - 6` for connected graphs.
* `isPlanar_of_isTree`: finite trees are planar.
* `not_isPlanar_K5`: the complete graph on five vertices is not planar.
-/

namespace ProductStructureSizeOfH

open SimpleGraph Equiv
open scoped Classical

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- A rotation system of `G`: a permutation of the darts (the edges with a direction) whose cycles are
the sets of darts that start at the same vertex. So it is a cyclic order of the darts at each vertex. -/
structure RotationSystem (G : SimpleGraph V) where
  /-- The next dart around the same vertex. -/
  next : Perm G.Dart
  sameCycle_iff : ∀ d e, next.SameCycle d e ↔ d.fst = e.fst

/-- The face permutation: go along the dart `d`, and continue with the next dart after the reverse of
`d`. Its cycles are the boundary walks of the faces. -/
def RotationSystem.face (R : RotationSystem G) : Perm G.Dart :=
  (Dart.symm_involutive (G := G)).toPerm.trans R.next

/-- The number of faces. Each component is embedded in a sphere of its own. The faces of a component
with an edge are the cycles of the face permutation, and an isolated vertex has one face. -/
noncomputable def RotationSystem.numFaces (R : RotationSystem G) : ℕ :=
  Nat.card (Quotient (Perm.SameCycle.setoid R.face)) + Nat.card {v // ∀ w, ¬ G.Adj v w}

/-- A finite graph is planar if it has a rotation system with `|V| - |E| + |F| = 2 k`, where `k` is the
number of components. For every rotation system each component contributes `2 - 2 g`, where `g ≥ 0`
is its genus. So the equation says that all components have genus zero. -/
def IsPlanar (G : SimpleGraph V) : Prop :=
  ∃ R : RotationSystem G,
    Nat.card V + R.numFaces = Nat.card G.edgeSet + 2 * Nat.card G.ConnectedComponent

namespace RotationSystem

variable (R : RotationSystem G)

lemma face_apply (d : G.Dart) : R.face d = R.next d.symm := rfl

lemma next_fst (d : G.Dart) : (R.next d).fst = d.fst :=
  ((R.sameCycle_iff _ _).1 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ d))).symm

lemma face_fst (d : G.Dart) : (R.face d).fst = d.snd := R.next_fst d.symm

lemma face_ne (d : G.Dart) : R.face d ≠ d := fun h => by
  have := R.face_fst d
  rw [h] at this
  exact d.fst_ne_snd this

/-- A dart that is fixed by the rotation is the only dart at its vertex. -/
lemma eq_of_next_eq {d e : G.Dart} (h : R.next d = d) (he : e.fst = d.fst) : e = d := by
  obtain ⟨i, hi⟩ := (R.sameCycle_iff d e).2 he.symm
  rw [Perm.zpow_apply_eq_self_of_apply_eq_self h] at hi
  exact hi.symm

/-- If the boundary of a face has length two, then its edge is a component of the graph. -/
lemma of_face_face {d : G.Dart} (h : R.face (R.face d) = d) :
    R.face d = d.symm ∧ ∀ v, G.Reachable d.fst v → v = d.fst ∨ v = d.snd := by
  have h1 : R.face d = d.symm := by
    apply Dart.ext
    apply Prod.ext
    · exact R.face_fst d
    · have := R.face_fst (R.face d)
      rw [h] at this
      exact this.symm
  have h2 : R.next d.symm = d.symm := h1
  have h3 : R.next d = d := by
    have := h
    rw [h1, face_apply, Dart.symm_symm] at this
    exact this
  refine ⟨h1, fun v hv => ?_⟩
  obtain ⟨p⟩ := hv.symm
  generalize hx : d.fst = x at p
  induction p with
  | nil => exact .inl rfl
  | @cons a b c hab p ih =>
    subst hx
    rcases ih ⟨p.reverse⟩ rfl with hb | hb
    · right
      have := R.eq_of_next_eq (e := ⟨(b, a), hab.symm⟩) h3 hb
      exact congrArg (fun e : G.Dart => e.snd) this
    · left
      have := R.eq_of_next_eq (e := ⟨(b, a), hab.symm⟩) h2 hb
      exact congrArg (fun e : G.Dart => e.snd) this

/-- The faces whose boundary has length two. -/
def Short (q : Quotient (Perm.SameCycle.setoid R.face)) : Prop :=
  ∃ d, Quotient.mk _ d = q ∧ R.face (R.face d) = d

variable [Finite V]

lemma three_mul_faces_le :
    3 * Nat.card (Quotient (Perm.SameCycle.setoid R.face)) ≤
      2 * Nat.card G.edgeSet + Nat.card {q // R.Short q} := by
  have := Fintype.ofFinite V
  have h1 : Fintype.card G.Dart = 2 * Nat.card G.edgeSet := by
    rw [G.dart_card_eq_twice_card_edges, Nat.card_eq_fintype_card, ← edgeFinset_card]
  rw [← h1, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter, ← Finset.card_univ (α := G.Dart),
    Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
      (f := fun d => (Quotient.mk (Perm.SameCycle.setoid R.face) d)) (by simp),
    ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun q _ => ?_
  induction q using Quotient.inductionOn with | _ d
  have m1 : (Quotient.mk (Perm.SameCycle.setoid R.face) (R.face d)) = Quotient.mk _ d :=
    Quotient.sound (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ d))
  have m2 : (Quotient.mk (Perm.SameCycle.setoid R.face) (R.face (R.face d))) = Quotient.mk _ d :=
    Quotient.sound (Perm.sameCycle_apply_left.2 (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ d)))
  by_cases h : R.face (R.face d) = d
  · rw [ite_eq_left ⟨d, rfl, h⟩]
    have : ({d, R.face d} : Finset G.Dart).card = 2 := Finset.card_pair (R.face_ne d).symm
    have h2 := Finset.card_le_card (s := {d, R.face d})
      (t := {a | Quotient.mk (Perm.SameCycle.setoid R.face) a = Quotient.mk _ d}) (by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · simp
        · rw [Finset.mem_singleton.1 hx]; simpa using m1)
    omega
  · have : ({d, R.face d, R.face (R.face d)} : Finset G.Dart).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, (R.face_ne d).symm, Ne.symm h, (R.face_ne _).symm, rfl⟩
    have h2 := Finset.card_le_card (s := {d, R.face d, R.face (R.face d)})
      (t := {a | Quotient.mk (Perm.SameCycle.setoid R.face) a = Quotient.mk _ d}) (by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · simp
        rcases Finset.mem_insert.1 hx with rfl | hx
        · simpa using m1
        · rw [Finset.mem_singleton.1 hx]; simpa using m2)
    omega

lemma card_short_le : Nat.card {q // R.Short q} ≤ Nat.card G.ConnectedComponent := by
  choose d hd hd' using fun q : {q // R.Short q} => q.2
  refine Nat.card_le_card_of_injective (fun q => G.connectedComponentMk (d q).fst) fun q q' h => ?_
  have h1 : G.Reachable (d q).fst (d q').fst := ConnectedComponent.exact h
  obtain ⟨h2, h3⟩ := R.of_face_face (hd' q)
  have h4 : R.next (d q).symm = (d q).symm := h2
  have h5 : R.next (d q) = d q := by
    have := hd' q
    rwa [h2, face_apply, Dart.symm_symm] at this
  apply Subtype.ext
  rw [← hd q, ← hd q']
  rcases h3 _ h1 with h6 | h6
  · rw [R.eq_of_next_eq h5 h6]
  · rw [R.eq_of_next_eq (e := d q') h4 h6, ← h2]
    exact Quotient.sound (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))

lemma card_isolated_le :
    Nat.card {v // ∀ w, ¬ G.Adj v w} ≤ Nat.card G.ConnectedComponent := by
  refine Nat.card_le_card_of_injective (fun v => G.connectedComponentMk v.1) fun v v' h => ?_
  obtain ⟨p⟩ : G.Reachable v.1 v'.1 := ConnectedComponent.exact h
  obtain ⟨v, hv⟩ := v
  obtain ⟨v', hv'⟩ := v'
  apply Subtype.ext
  change G.Walk v v' at p
  cases p with
  | nil => rfl
  | cons h _ => exact absurd h (hv _)

end RotationSystem

/-- **The edge bound.** A planar graph has at most `3 |V|` edges. -/
theorem IsPlanar.card_edges_le [Finite V] (h : IsPlanar G) :
    Nat.card G.edgeSet ≤ 3 * Nat.card V := by
  obtain ⟨R, h⟩ := h
  have h1 := R.three_mul_faces_le
  have h2 := R.card_short_le
  have h3 := RotationSystem.card_isolated_le (G := G)
  rw [RotationSystem.numFaces] at h
  omega

/-- **Euler's bound** for a connected planar graph with at least three vertices. -/
theorem IsPlanar.card_edges_add_six_le [Finite V] (h : IsPlanar G) (hc : G.Connected)
    (hV : 3 ≤ Nat.card V) : Nat.card G.edgeSet + 6 ≤ 3 * Nat.card V := by
  obtain ⟨R, h⟩ := h
  have := Fintype.ofFinite V
  have h1 := R.three_mul_faces_le
  have h2 : IsEmpty {q // R.Short q} := ⟨fun ⟨q, d, _, hd⟩ => by
    have h3 := (R.of_face_face hd).2
    have h4 : (Finset.univ : Finset V) ⊆ {d.fst, d.snd} := fun v _ => by
      simpa using h3 v (hc.preconnected _ _)
    have h5 := (Finset.card_le_card h4).trans Finset.card_le_two
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h5
    omega⟩
  have h3 : IsEmpty {v // ∀ w, ¬ G.Adj v w} := ⟨fun ⟨v, hv⟩ => by
    have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨w, hw⟩ := hc.preconnected.exists_adj_of_nontrivial v
    exact hv w hw⟩
  have := hc.preconnected.subsingleton_connectedComponent
  have h4 : 0 < Nat.card G.ConnectedComponent :=
    Nat.card_pos_iff.2 ⟨hc.nonempty.map G.connectedComponentMk, inferInstance⟩
  rw [Nat.card_of_isEmpty (α := {q // R.Short q})] at h1
  rw [RotationSystem.numFaces, Nat.card_of_isEmpty (α := {v // _})] at h
  omega

/-- The definition is not vacuous: `K₅` is not planar. -/
theorem not_isPlanar_K5 : ¬ IsPlanar (⊤ : SimpleGraph (Fin 5)) := fun h => by
  have h1 := h.card_edges_add_six_le connected_top (by simp)
  have h2 : Nat.card (⊤ : SimpleGraph (Fin 5)).edgeSet = 10 := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
    decide
  rw [h2] at h1
  simp at h1

/-! ## Trees are planar -/

/-- A finite set has a permutation with a single cycle. -/
lemma exists_transitive_perm (α : Type*) [Finite α] : ∃ σ : Perm α, ∀ x y, σ.SameCycle x y := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  match n, e with
  | 0, e => exact ⟨1, fun x => (e x).elim0⟩
  | 1, e => exact ⟨1, fun x y => by rw [e.injective (Subsingleton.elim (e x) (e y))]⟩
  | n + 2, e =>
    refine ⟨e.symm.permCongr (finRotate (n + 2)), fun x y => ?_⟩
    have h : ∀ z, finRotate (n + 2) z ≠ z := fun z => by
      have : z ∈ (finRotate (n + 2)).support := by rw [support_finRotate]; simp
      exact Perm.mem_support.1 this
    obtain ⟨i, hi⟩ := isCycle_finRotate.sameCycle (h (e x)) (h (e y))
    refine ⟨i, ?_⟩
    have := map_zpow (e.symm.permCongrHom) (finRotate (n + 2)) i
    have h2 := congrArg (fun σ : Perm α => σ x) this
    exact h2.symm.trans (by simp [hi])

/-- The fibres of a map from a finite set are the cycles of a permutation. -/
lemma exists_perm_fibres {α β : Type*} [Finite α] (f : α → β) :
    ∃ σ : Perm α, ∀ x y, σ.SameCycle x y ↔ f x = f y := by
  choose c hc using fun b => exists_transitive_perm {x // f x = b}
  let σ : Perm α := (sigmaFiberEquiv f).permCongr (Perm.sigmaCongrRight c)
  have hσ : ∀ x, σ x = c (f x) ⟨x, rfl⟩ := fun x => rfl
  have hf : ∀ x, f (σ x) = f x := fun x => by rw [hσ]; exact (c (f x) ⟨x, rfl⟩).2
  refine ⟨σ, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
    clear h
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Perm.mul_apply, hf]; exact ih
  · obtain ⟨i, -, hi⟩ := (hc (f y) ⟨x, h⟩ ⟨y, rfl⟩).exists_pow_eq'
    have key : ∀ b (z : {x // f x = b}), σ z = c b z := by
      rintro _ ⟨z, rfl⟩
      rfl
    have : ∀ i : ℕ, (σ ^ i) x = ((c (f y)) ^ i) ⟨x, h⟩ := fun i => by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
        exact key _ _
    exact ⟨i, by rw [zpow_natCast, this, hi]⟩

lemma exists_rotationSystem [Finite V] (G : SimpleGraph V) : Nonempty (RotationSystem G) := by
  have := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := exists_perm_fibres fun d : G.Dart => d.fst
  exact ⟨⟨σ, hσ⟩⟩

/-- In a forest every edge has the same face on both sides. -/
lemma RotationSystem.sameCycle_symm [Finite V] (R : RotationSystem G) (hG : G.IsAcyclic)
    (d : G.Dart) : R.face.SameCycle d d.symm := by
  have := Fintype.ofFinite V
  by_contra hd
  let f : V → ℤ := fun v => if (G.deleteEdges {d.edge}).Reachable d.snd v then 1 else 0
  let O : Finset G.Dart := {e | R.face.SameCycle d e}
  have hO : ∀ e, e ∈ O ↔ R.face.SameCycle d e := fun e => by simp [O]
  have h1 : ∑ e ∈ O, f e.snd = ∑ e ∈ O, f e.fst := by
    refine Finset.sum_bij (fun e _ => R.face e) (fun e he => ?_) (fun a _ b _ h => R.face.injective h)
      (fun e he => ⟨R.face.symm e, ?_, by simp⟩) (fun e _ => by rw [R.face_fst])
    · rw [hO] at he ⊢; exact Perm.sameCycle_apply_right.2 he
    · rw [hO] at he ⊢; exact Perm.sameCycle_symm_apply_right.2 he
  have h2 : ∑ e ∈ O, (f e.snd - f e.fst) = f d.snd - f d.fst := by
    refine Finset.sum_eq_single d (fun e he hne => ?_) (fun h => ?_)
    · have h3 : e ≠ d.symm := by rintro rfl; exact hd ((hO _).1 he)
      have h4 : (G.deleteEdges {d.edge}).Adj e.fst e.snd := by
        rw [deleteEdges_adj]
        refine ⟨e.adj, fun h => ?_⟩
        rcases (dart_edge_eq_iff e d).1 h with h | h
        · exact hne h
        · exact h3 h
      have h5 : (G.deleteEdges {d.edge}).Reachable d.snd e.snd ↔
          (G.deleteEdges {d.edge}).Reachable d.snd e.fst :=
        ⟨fun h => h.trans h4.reachable.symm, fun h => h.trans h4.reachable⟩
      simp [f, h5]
    · exact absurd ((hO d).2 (Perm.SameCycle.refl _ _)) h
  have h3 : ¬ (G.deleteEdges {d.edge}).Reachable d.snd d.fst := fun h =>
    (isBridge_iff.1 (isAcyclic_iff_forall_isBridge.1 hG d.edge_mem)) h.symm
  rw [Finset.sum_sub_distrib, h1, sub_self] at h2
  simp [f, h3] at h2

/-- A rotation system of a tree has only one face. -/
lemma RotationSystem.sameCycle_of_isTree [Finite V] (R : RotationSystem G) (hG : G.IsTree)
    (d e : G.Dart) : R.face.SameCycle d e := by
  have := Fintype.ofFinite V
  have h1 : ∀ a b : G.Dart, a.fst = b.fst → R.face.SameCycle a b := fun a b hab => by
    obtain ⟨i, -, rfl⟩ := ((R.sameCycle_iff a b).2 hab).exists_pow_eq'
    clear hab
    induction i with
    | zero => exact Perm.SameCycle.refl _ _
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      refine ih.trans ?_
      generalize (R.next ^ i) a = b
      have : R.next b = R.face b.symm := by rw [R.face_apply, Dart.symm_symm]
      rw [this]
      exact Perm.sameCycle_apply_right.2 (R.sameCycle_symm hG.isAcyclic b)
  obtain ⟨p⟩ := hG.connected.preconnected d.fst e.fst
  suffices ∀ {v w : V} (_ : G.Walk v w) (a b : G.Dart), a.fst = v → b.fst = w →
      R.face.SameCycle a b from this p d e rfl rfl
  intro v w p
  induction p with
  | nil => exact fun a b ha hb => h1 a b (ha.trans hb.symm)
  | @cons x y z hxy p ih =>
    intro a b ha hb
    let c : G.Dart := ⟨(x, y), hxy⟩
    exact ((h1 a c ha).trans (R.sameCycle_symm hG.isAcyclic c)).trans (ih c.symm b rfl hb)

/-- Finite trees are planar. -/
theorem isPlanar_of_isTree [Finite V] (hG : G.IsTree) : IsPlanar G := by
  have := Fintype.ofFinite V
  obtain ⟨R⟩ := exists_rotationSystem G
  refine ⟨R, ?_⟩
  have h1 := (isTree_iff_connected_and_card.1 hG).2
  have := hG.connected.preconnected.subsingleton_connectedComponent
  have := hG.connected.nonempty
  have h2 : Nat.card G.ConnectedComponent = 1 := Nat.card_eq_one_iff_unique.2
    ⟨inferInstance, this.map G.connectedComponentMk⟩
  suffices R.numFaces = 1 by omega
  rw [RotationSystem.numFaces]
  by_cases hV : Nontrivial V
  · have h3 : IsEmpty {v // ∀ w, ¬ G.Adj v w} := ⟨fun ⟨v, hv⟩ => by
      obtain ⟨w, hw⟩ := hG.connected.preconnected.exists_adj_of_nontrivial v
      exact hv w hw⟩
    obtain ⟨v⟩ := this
    obtain ⟨w, hw⟩ := hG.connected.preconnected.exists_adj_of_nontrivial v
    rw [Nat.card_of_isEmpty (α := {v // _}), Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => ?_⟩,
      ⟨Quotient.mk _ (⟨(v, w), hw⟩ : G.Dart)⟩⟩]
    induction a, b using Quotient.inductionOn₂ with | _ a b
    exact Quotient.sound (R.sameCycle_of_isTree hG a b)
  · rw [not_nontrivial_iff_subsingleton] at hV
    have h3 : IsEmpty G.Dart := ⟨fun d => d.fst_ne_snd (Subsingleton.elim _ _)⟩
    have h4 : IsEmpty (Quotient (Perm.SameCycle.setoid R.face)) :=
      ⟨fun q => Quotient.inductionOn q fun d => h3.elim d⟩
    rw [Nat.card_of_isEmpty (α := Quotient _), Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ?_⟩]
    exact this.map fun v => ⟨v, fun w h => h.ne (Subsingleton.elim _ _)⟩

end ProductStructureSizeOfH
