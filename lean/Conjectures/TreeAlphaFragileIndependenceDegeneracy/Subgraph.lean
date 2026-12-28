import Conjectures.TreeAlphaFragileIndependenceDegeneracy.Surface
import Mathlib.Basic.Finite.Sum

/-!
# Subgraphs of embedded graphs

* `CellularEmbedding.exists_corner`: the corners of a graph that arises by deleting edges.
* `exists_faces`: the faces of a subgraph `H` of an embedded graph as classes of flags of `H`, and
  Euler's inequality for them.
-/

namespace TreeAlphaFragileIndependenceDegeneracy

open SimpleGraph Relation
open scoped Classical

universe u

namespace CellularEmbedding

variable {W : Type u} {B : SimpleGraph W} (E : CellularEmbedding B) {R : Set (Sym2 W)}

/-- The map that crosses the deleted edges and fixes the flags of the other edges. -/
noncomputable def skip (R : Set (Sym2 W)) (f : Flag B) : Flag B :=
  if f.1.edge ∈ R then otherSide f else f

lemma skip_of_mem {f : Flag B} (h : f.1.edge ∈ R) : skip R f = otherSide f := ite_eq_left h

lemma skip_of_notMem {f : Flag B} (h : f.1.edge ∉ R) : skip R f = f := ite_eq_right h

lemma skip_skip (f : Flag B) : skip R (skip R f) = f := by
  by_cases h : f.1.edge ∈ R
  · rw [skip_of_mem h, skip_of_mem (by exact h), otherSide_otherSide]
  · rw [skip_of_notMem h, skip_of_notMem h]

lemma skip_eq_iff (f : Flag B) : skip R f = f ↔ f.1.edge ∉ R :=
  ⟨fun h h' => otherSide_ne f (by rwa [skip_of_mem h'] at h), skip_of_notMem⟩

/-- Going around a corner of the remaining graph stays in the face and at the vertex. -/
lemma faces_of_skip {f f' : Flag B} (h : orb E.corner (skip R) f f') :
    E.faces R f f' ∧ f.1.fst = f'.1.fst := by
  constructor
  · refine of_orb (fun a => orb_left a) (fun a => ?_) h
    by_cases ha : a.1.edge ∈ R
    · rw [skip_of_mem ha, ← cross_of_mem ha]; exact orb_right a
    · rw [skip_of_notMem ha]
  · refine of_orb (r := Setoid.comap (fun f : Flag B => f.1.fst) ⊥) (fun a => (E.corner_fst a).symm)
      (fun a => ?_) h
    show a.1.fst = (skip R a).1.fst
    unfold skip; split_ifs <;> rfl

/-- At the end of an edge that is not deleted there is a corner. If a second edge remains at this
vertex, then the corner leads to a different edge. -/
lemma exists_corner [Finite W] {f : Flag B} (hf : f.1.edge ∉ R) {d : B.Dart}
    (hd : d.edge ∉ R) (hdf : d.fst = f.1.fst) (hne : d ≠ f.1) :
    ∃ f' : Flag B, f'.1.edge ∉ R ∧ E.faces R f f' ∧ f'.1.fst = f.1.fst ∧ f'.1 ≠ f.1 := by
  by_contra hcon
  have hall : ∀ f', orb E.corner (skip R) f f' → f'.1.edge ∉ R → f'.1 = f.1 := by
    intro f' h1 h2
    by_contra h3
    obtain ⟨h4, h5⟩ := E.faces_of_skip h1
    exact hcon ⟨f', h2, h4, h5.symm, h3⟩
  have hflip : orb E.corner (skip R) f (otherSide f) := by
    obtain ⟨b, h1, h2, h3⟩ := exists_fixed (σ := E.corner) (τ := skip R) E.corner_corner E.corner_ne
      skip_skip (skip_of_notMem hf)
    have h4 := hall b h3 ((skip_eq_iff b).1 h2)
    have h5 : b = otherSide f := by
      refine Prod.ext h4 ?_
      have h6 : b.2 ≠ f.2 := fun h => h1 (Prod.ext h4 h)
      show b.2 = !f.2
      cases hb : b.2 <;> cases hf2 : f.2 <;> simp_all
    rwa [h5] at h3
  have key : ∀ a, a.1 = f.1 → orb E.corner (skip R) f a := by
    rintro ⟨a, s⟩ rfl
    obtain ⟨d', t⟩ := f
    by_cases hs : s = t
    · subst hs; exact (orb _ _).refl' _
    · have : s = !t := by cases s <;> cases t <;> simp_all
      subst this; exact hflip
  have h1 : orb E.corner (skip R) f f ↔ orb E.corner (skip R) f (d, true) := by
    refine orb_iff (σ := E.corner) (τ := otherSide)
      (p := fun a => orb E.corner (skip R) f a) (fun a => ?_) (fun a => ?_)
      (E.cyclic f (d, true) hdf.symm)
    · exact ⟨fun h => (orb _ _).trans' h (orb_left a),
        fun h => (orb _ _).trans' h ((orb _ _).symm' (orb_left a))⟩
    · by_cases ha : a.1.edge ∈ R
      · have h2 := orb_right (σ := E.corner) (τ := skip R) a
        rw [skip_of_mem ha] at h2
        exact ⟨fun h => (orb _ _).trans' h h2, fun h => (orb _ _).trans' h ((orb _ _).symm' h2)⟩
      · exact ⟨fun h => key _ (hall a h ha), fun h => key _ (hall (otherSide a) h ha)⟩
  exact hne (hall _ (h1.1 ((orb _ _).refl' _)) hd)

/-- If no edge remains at the vertex of the flag `f`, then the face of `f` consists of the flags at
this vertex. -/
lemma faces_of_isolated {f f' : Flag B} (h : ∀ a, E.faces R f a → a.1.edge ∈ R)
    (hf : f'.1.fst = f.1.fst) : E.faces R f f' := by
  refine (orb_iff (σ := E.corner) (τ := otherSide) (p := fun a => E.faces R f a) (fun a => ?_)
    (fun a => ?_) (E.cyclic f f' hf.symm)).1 ((E.faces R).refl' _)
  · exact ⟨fun h => (E.faces R).trans' h (orb_left a),
      fun h => (E.faces R).trans' h ((E.faces R).symm' (orb_left a))⟩
  · have h2 : a.1.edge ∈ R → E.faces R a (otherSide a) := fun ha => by
      have := orb_right (σ := E.corner) (τ := cross R) a
      rwa [cross_of_mem ha] at this
    exact ⟨fun h' => (E.faces R).trans' h' (h2 (h a h')),
      fun h' => (E.faces R).trans' h' ((E.faces R).symm' (h2 (h (otherSide a) h')))⟩

end CellularEmbedding

/-! ## The faces of a subgraph -/

lemma EulerGenusAtMost.mono {V V' : Type*} {A : SimpleGraph V} {A' : SimpleGraph V'} {g : ℕ}
    (h : EulerGenusAtMost A g) (h' : A' ⊑ A) : EulerGenusAtMost A' g := by
  obtain ⟨N, B, E, h1, h2, h3⟩ := h
  exact ⟨N, B, E, h1, h'.trans h2, h3⟩

/-- The faces of an embedded graph `H` with at least one edge, as an equivalence relation on its flags.
The two ends of an edge on the same side belong to the same face. At a vertex with at least two edges
the boundary of the face continues along a different edge. Euler's inequality holds, where isolated
vertices are not counted. -/
theorem exists_faces {V : Type*} [Finite V] {H : SimpleGraph V} {g : ℕ} (hH : EulerGenusAtMost H g)
    (hne : ∃ x y, H.Adj x y) :
    ∃ r : Setoid (Flag H), (∀ f, r f (otherEnd f)) ∧
      (∀ f : Flag H, (∃ z, z ≠ f.1.snd ∧ H.Adj f.1.fst z) →
        ∃ f', r f f' ∧ f'.1.fst = f.1.fst ∧ f'.1.snd ≠ f.1.snd) ∧
      Nat.card H.edgeSet + 2 ≤ Nat.card H.support + classes r + g := by
  obtain ⟨N, B, E, hB, ⟨φ, hφ⟩, hE⟩ := hH
  -- the edges of `H` in `B` and the deleted edges
  have hφe : Function.Injective (Sym2.map φ) := Sym2.map.injective hφ
  let S : Finset (Sym2 (Fin N)) := Finset.univ.filter fun e => ∃ e' ∈ H.edgeSet, Sym2.map φ e' = e
  let R : Finset (Sym2 (Fin N)) := Finset.univ.filter fun e => e ∈ B.edgeSet ∧ e ∉ S
  have hSB : ∀ e ∈ S, e ∈ B.edgeSet := by
    intro e he
    obtain ⟨e', h1, rfl⟩ := (Finset.mem_filter.1 he).2
    induction e' using Sym2.ind with
    | _ x y => exact φ.map_adj h1
  have hRmem : ∀ e, e ∈ (R : Set (Sym2 (Fin N))) ↔ e ∈ B.edgeSet ∧ e ∉ S := fun e => by simp [R]
  have hRB : (R : Set (Sym2 (Fin N))) ⊆ B.edgeSet := fun e he => ((hRmem e).1 he).1
  have hS : S.card = Nat.card H.edgeSet := by
    rw [← Nat.card_eq_finsetCard]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun e : H.edgeSet => (⟨Sym2.map φ e, by simpa [S] using ⟨e.1, e.2, rfl⟩⟩ : S))
      ⟨fun a b h => Subtype.ext (hφe (congrArg Subtype.val h)), fun ⟨e, he⟩ => ?_⟩)).symm
    obtain ⟨e', h1, h2⟩ := (Finset.mem_filter.1 he).2
    exact ⟨⟨e', h1⟩, Subtype.ext h2⟩
  have hRS : R.card + S.card = Nat.card B.edgeSet := by
    rw [← Finset.card_union_of_disjoint, ← Nat.card_eq_finsetCard]
    · refine Nat.card_congr (Equiv.subtypeEquivRight fun e => ?_)
      rw [Finset.mem_union]
      have := hRmem e
      rw [Finset.mem_coe] at this
      rw [this]
      exact ⟨fun h => h.elim And.left (hSB e), fun h => by by_cases h' : e ∈ S <;> simp [h, h']⟩
    · rw [Finset.disjoint_left]
      intro e he
      exact ((hRmem e).1 he).2
  -- the flags of `H` in `B`
  have hme : ∀ d : H.Dart, (φ.mapDart d).edge = Sym2.map φ d.edge := fun _ => rfl
  let m : Flag H → Flag B := fun f => (φ.mapDart f.1, f.2)
  have hm : ∀ f, (m f).1.edge ∉ (R : Set (Sym2 (Fin N))) := by
    intro f h
    refine ((hRmem _).1 h).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, f.1.edge, f.1.edge_mem, ?_⟩)
    exact (hme f.1).symm
  have hm' : ∀ f : Flag B, f.1.edge ∉ (R : Set (Sym2 (Fin N))) → ∃ f', m f' = f := by
    rintro ⟨d, s⟩ h
    have h1 : d.edge ∈ S := by
      by_contra h'
      exact h ((hRmem _).2 ⟨d.edge_mem, h'⟩)
    obtain ⟨e, h2, h3⟩ := (Finset.mem_filter.1 h1).2
    induction e using Sym2.ind with
    | _ x y =>
      rcases (dart_edge_eq_iff (φ.mapDart ⟨(x, y), h2⟩) d).1
        ((hme _).trans h3) with h4 | h4
      · exact ⟨(⟨(x, y), h2⟩, s), Prod.ext h4 rfl⟩
      · refine ⟨(⟨(y, x), h2.symm⟩, s), Prod.ext ?_ rfl⟩
        have h5 := congrArg Dart.symm h4
        rw [Dart.symm_symm] at h5
        exact h5
  let r : Setoid (Flag H) := Setoid.comap m (E.faces R)
  refine ⟨r, fun f => ?_, ?_, ?_⟩
  · have := orb_right (σ := E.corner) (τ := CellularEmbedding.cross (R : Set (Sym2 (Fin N)))) (m f)
    rwa [CellularEmbedding.cross_of_notMem (hm f)] at this
  · rintro f ⟨z, hz, hadj⟩
    obtain ⟨f', h1, h2, h3, h4⟩ := E.exists_corner (hm f) (d := φ.mapDart ⟨(f.1.fst, z), hadj⟩)
      (hm (⟨(f.1.fst, z), hadj⟩, true)) rfl (fun h => hz (hφ (congrArg (fun d : B.Dart => d.snd) h)))
    obtain ⟨f'', rfl⟩ := hm' f' h1
    have h5 : f''.1.fst = f.1.fst := hφ h3
    refine ⟨f'', h2, h5, fun h6 => h4 ?_⟩
    have : f''.1 = f.1 := Dart.ext _ _ (Prod.ext h5 h6)
    show φ.mapDart f''.1 = φ.mapDart f.1
    rw [this]
  · -- the isolated vertices
    let I : Set (Fin N) := {w | ∀ v ∈ H.support, φ v ≠ w}
    have hI : Nat.card I + Nat.card H.support = N := by
      have h1 : Nat.card H.support = Nat.card (φ '' H.support : Set (Fin N)) :=
        (Nat.card_image_of_injective hφ _).symm
      have h2 : I = (φ '' H.support)ᶜ := by
        ext w; simp [I]
      rw [h1, h2, add_comm, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl,
        Nat.card_fin]
    have hIR : ∀ d : B.Dart, d.fst ∈ I → d.edge ∈ (R : Set (Sym2 (Fin N))) := by
      intro d hd
      by_contra h
      obtain ⟨f, hf⟩ := hm' (d, true) h
      exact hd f.1.fst ⟨_, f.1.adj⟩ (congrArg (fun f : Flag B => f.1.fst) hf)
    -- the number of components
    have hcomp : Nat.card I + 1 ≤ classes (CellularEmbedding.comp B R) := by
      obtain ⟨x, y, hxy⟩ := hne
      let k : Option I → Quotient (CellularEmbedding.comp B (R : Set (Sym2 (Fin N)))) := fun o =>
        Quotient.mk _ (o.elim (φ x) Subtype.val)
      have hk : ∀ w ∈ I, ∀ w', CellularEmbedding.comp B (R : Set (Sym2 (Fin N))) w w' → w = w' := by
        intro w hw w' h
        have h1 := CellularEmbedding.of_comp (s := Setoid.comap (· = w) ⊥) (fun d hd => ?_) h
        · exact (cast h1 rfl : w' = w).symm
        · refine propext ⟨fun h2 => absurd (hIR d ((show d.fst = w from h2) ▸ hw)) hd, fun h2 => ?_⟩
          have := hIR d.symm (show d.snd ∈ I from (show d.snd = w from h2) ▸ hw)
          rw [Dart.edge_symm] at this
          exact absurd this hd
      have : Function.Injective k := by
        rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
        · rfl
        · exact absurd (hk b hb _ (Setoid.symm' _ (Quotient.exact h))).symm (hb x ⟨y, hxy⟩)
        · exact absurd (hk a ha _ (Quotient.exact h)).symm (ha x ⟨y, hxy⟩)
        · exact congrArg some (Subtype.ext (hk a ha _ (Quotient.exact h)))
      have := Nat.card_le_card_of_injective k this
      rwa [Finite.card_option] at this
    -- the number of faces
    have hfaces : classes (E.faces R) ≤ classes r + Nat.card I := by
      have key : ∀ q : Quotient (E.faces (R : Set (Sym2 (Fin N)))), ∃ z : Quotient r ⊕ I,
          (∀ f, z = .inl (Quotient.mk r f) → q = Quotient.mk _ (m f)) ∧
          (∀ w, z = .inr w → ∃ f, f.1.fst = (w : Fin N) ∧ q = Quotient.mk _ f ∧
            ∀ f', f'.1.fst = (w : Fin N) → q = Quotient.mk _ f') := by
        intro q
        induction q using Quotient.inductionOn with
        | _ f =>
          by_cases h : ∃ a, E.faces (R : Set (Sym2 (Fin N))) f a ∧ a.1.edge ∉ (R : Set (Sym2 (Fin N)))
          · obtain ⟨a, h1, h2⟩ := h
            obtain ⟨a, rfl⟩ := hm' a h2
            refine ⟨.inl (Quotient.mk r a), fun f' hf' => ?_, fun w hw => by simp at hw⟩
            have h3 : r a f' := Quotient.exact (Sum.inl.inj hf')
            exact Quotient.sound ((E.faces _).trans' h1 h3)
          · push Not at h
            have h1 : ∀ f', f'.1.fst = f.1.fst → E.faces (R : Set (Sym2 (Fin N))) f f' :=
              fun f' => E.faces_of_isolated h
            have h2 : f.1.fst ∈ I := by
              rintro v ⟨u, hu⟩ hv
              exact hm (⟨(v, u), hu⟩, true) (h _ (h1 _ hv))
            refine ⟨.inr ⟨_, h2⟩, fun f' hf' => by simp at hf', fun w hw => ?_⟩
            obtain rfl := Sum.inr.inj hw
            exact ⟨f, rfl, rfl, fun f' hf' => Quotient.sound (h1 f' hf')⟩
      choose z hz1 hz2 using key
      have hinj : Function.Injective z := by
        intro q q' h
        rcases hq : z q with c | w
        · obtain ⟨f, rfl⟩ := Quotient.exists_rep c
          rw [hz1 q f hq, hz1 q' f (h ▸ hq)]
        · obtain ⟨f, h1, h2, -⟩ := hz2 q w hq
          obtain ⟨-, -, -, h3⟩ := hz2 q' w (h ▸ hq)
          rw [h2, h3 f h1]
      have : Finite (Quotient r) := Quotient.finite r
      have := Nat.card_le_card_of_injective z hinj
      rwa [Nat.card_sum] at this
    have h1 := E.euler_delete hB (by rwa [Nat.card_fin]) R hRB
    rw [Nat.card_fin] at h1
    omega

end TreeAlphaFragileIndependenceDegeneracy
