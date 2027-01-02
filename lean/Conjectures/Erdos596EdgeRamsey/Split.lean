import Conjectures.Erdos596EdgeRamsey.Lift
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.SetTheory.Ordinal.Rank

/-!
# Triangle Ramsey hosts whose small subgraphs have three-colorable split graphs

The theorem of `results/erdos-596-edge-ramsey/ordered-lifts.md`, Section 1, with the cancellation
argument of Section 4 and the coloring of Section 5.

* `splitGraph`: the graph obtained from `F` by splitting each vertex along the components of its
  link.
* `exists_split_host`: for every infinite palette and every `m` there is a triangle Ramsey graph
  such that every subgraph with at most `m` edges has a three-colorable split graph.
* `exists_host_avoiding`: graphs with connected links that are not three-colorable can be avoided.

The written proof uses fundamental cycles of a spanning forest. Here the potential is defined with
shortest paths, so closed walks of length at most `2 m` are used and the radius is `2 m`.
-/

namespace Erdos596EdgeRamsey

open SimpleGraph Cardinal

universe u v w

/-! ## Potentials -/

/-- A step of a labeled relation, forwards or backwards. -/
def SignedStep {S N : Type*} (rel : S → N → N → Prop) (s : S × Bool) (x y : N) : Prop :=
  if s.2 then rel s.1 x y else rel s.1 y x

lemma Path.reverse {S N : Type*} {rel : S → N → N → Prop} {G : Type*} [Group G] (θ : S → G)
    {l : List (S × Bool)} {x y : N} (h : Path (SignedStep rel) x l y) :
    ∃ l', l'.length = l.length ∧ Path (SignedStep rel) y l' x ∧
      FreeGroup.lift θ (FreeGroup.mk l') = (FreeGroup.lift θ (FreeGroup.mk l))⁻¹ := by
  induction l generalizing x with
  | nil =>
    obtain rfl : x = y := h
    exact ⟨[], rfl, rfl, by simp⟩
  | cons s l ih =>
    obtain ⟨z, h1, h2⟩ := h
    obtain ⟨l', h3, h4, h5⟩ := ih h2
    refine ⟨l' ++ [(s.1, !s.2)], by simp [h3], Path.append.2 ⟨z, h4, x, ?_, rfl⟩, ?_⟩
    · rcases s with ⟨s, _ | _⟩ <;> simpa [SignedStep] using h1
    · rcases s with ⟨s, _ | _⟩ <;> simp at h5 ⊢ <;> rw [h5]

/-- If all closed walks of length at most `2 |N|` have trivial product, then the increments come
from a potential. -/
lemma exists_potential {S N : Type*} [Finite N] (rel : S → N → N → Prop) {G : Type*} [Group G]
    (θ : S → G) (hclosed : ∀ x l, l.length ≤ 2 * Nat.card N → Path (SignedStep rel) x l x →
      FreeGroup.lift θ (FreeGroup.mk l) = 1) :
    ∃ φ : N → G, ∀ s x y, rel s x y → φ y = φ x * θ s := by
  classical
  have := Fintype.ofFinite N
  let H : SimpleGraph N := fromRel fun x y => ∃ s, rel s x y
  have hwalk : ∀ {x y : N} (p : H.Walk x y), ∃ l, l.length = p.length ∧
      Path (SignedStep rel) x l y := by
    intro x y p
    induction p with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons h p ih =>
      obtain ⟨l, h1, h2⟩ := ih
      obtain ⟨-, ⟨s, hs⟩ | ⟨s, hs⟩⟩ := (fromRel_adj _ _ _).1 h
      · exact ⟨(s, true) :: l, by simp [h1], _, by simpa [SignedStep] using hs, h2⟩
      · exact ⟨(s, false) :: l, by simp [h1], _, by simpa [SignedStep] using hs, h2⟩
  let root : N → N := fun x => (H.connectedComponentMk x).out
  have hroot : ∀ x, H.Reachable (root x) x := fun x =>
    ConnectedComponent.exact (H.connectedComponentMk x).out_eq
  have hlist : ∀ x, ∃ l, l.length < Nat.card N ∧ Path (SignedStep rel) (root x) l x := by
    intro x
    obtain ⟨p, hp⟩ := (hroot x).exists_isPath
    obtain ⟨l, h1, h2⟩ := hwalk p
    exact ⟨l, by rw [h1, Nat.card_eq_fintype_card]; exact hp.length_lt, h2⟩
  choose l hl1 hl2 using hlist
  refine ⟨fun x => FreeGroup.lift θ (FreeGroup.mk (l x)), fun s x y h => ?_⟩
  have hxy : root x = root y := by
    by_cases hne : x = y
    · rw [hne]
    · have h1 : H.Adj x y := (fromRel_adj _ _ _).2 ⟨hne, Or.inl ⟨s, h⟩⟩
      exact congrArg Quot.out (ConnectedComponent.sound h1.reachable)
  obtain ⟨l', h1, h2, h3⟩ := (hl2 y).reverse θ
  have h4 := hclosed (root x) (l x ++ (s, true) :: l') (by
    have := hl1 x
    have := hl1 y
    simp only [List.length_append, List.length_cons]
    omega) (Path.append.2 ⟨x, hl2 x, y, by simpa [SignedStep] using h, hxy ▸ h2⟩)
  rw [← FreeGroup.mul_mk, show (s, true) :: l' = [(s, true)] ++ l' from rfl, ← FreeGroup.mul_mk,
    map_mul, map_mul, h3] at h4
  have h5 : FreeGroup.lift θ (FreeGroup.mk [(s, true)]) = θ s := by simp
  rw [h5, ← mul_assoc, mul_inv_eq_one] at h4
  exact h4.symm

/-! ## The split graph -/

/-- The link of a vertex: the graph induced by its neighbors. -/
abbrev link {W : Type*} (F : SimpleGraph W) (x : W) : SimpleGraph (F.neighborSet x) :=
  F.induce (F.neighborSet x)

/-- The vertices of the split graph: one for each vertex and component of its link, and the
isolated vertices. -/
abbrev SplitVertex {W : Type*} (F : SimpleGraph W) : Type _ :=
  (Σ x : W, (link F x).ConnectedComponent) ⊕ {x : W // F.neighborSet x = ∅}

/-- The split graph. An edge `xy` becomes an edge from `x` with the component of `y` in the link of
`x` to `y` with the component of `x` in the link of `y`. -/
def splitGraph {W : Type*} (F : SimpleGraph W) : SimpleGraph (SplitVertex F) where
  Adj
    | .inl a, .inl b => ∃ h : F.Adj a.1 b.1, a.2 = (link F a.1).connectedComponentMk ⟨b.1, h⟩ ∧
        b.2 = (link F b.1).connectedComponentMk ⟨a.1, h.symm⟩
    | _, _ => False
  symm := by
    constructor
    rintro (a | a) (b | b) h
    · obtain ⟨h1, h2, h3⟩ := h
      exact ⟨h1.symm, h3, h2⟩
    all_goals exact h.elim
  loopless := by
    constructor
    rintro (a | a) h
    · exact h.1.ne rfl
    · exact h

/-- A coloring of the ends of the edges which agrees at the common vertex of two edges of a
triangle and is proper along each edge gives a coloring of the split graph. -/
lemma splitGraph_colorable {W : Type*} {F : SimpleGraph W} {n : ℕ} [NeZero n] (κ : W → W → Fin n)
    (h1 : ∀ x y, F.Adj x y → κ x y ≠ κ y x)
    (h2 : ∀ x y z, F.Adj x y → F.Adj x z → F.Adj y z → κ x y = κ x z) :
    (splitGraph F).Colorable n := by
  have h3 : ∀ x, ∀ a b : F.neighborSet x, ∀ p : (link F x).Walk a b, κ x a = κ x b := by
    intro x a b p
    induction p with
    | nil => rfl
    | @cons a b c h p ih => exact (h2 x a b a.2 b.2 h).trans ih
  refine ⟨Coloring.mk (fun
    | .inl a => a.2.lift (fun b : F.neighborSet a.1 => κ a.1 b) fun b c p _ => h3 a.1 b c p
    | .inr _ => 0) ?_⟩
  rintro (⟨x, C⟩ | a) (⟨y, D⟩ | b) h
  · obtain ⟨hxy, hC, hD⟩ := h
    change F.Adj x y at hxy
    change C = (link F x).connectedComponentMk ⟨y, hxy⟩ at hC
    change D = (link F y).connectedComponentMk ⟨x, hxy.symm⟩ at hD
    subst hC hD
    exact h1 x y hxy
  all_goals exact h.elim

/-- If all links are connected or empty, then a coloring of the split graph gives a coloring. -/
lemma colorable_of_splitGraph {W : Type*} {F : SimpleGraph W} (hF : ∀ x, (link F x).Preconnected)
    {n : ℕ} (h : (splitGraph F).Colorable n) : F.Colorable n := by
  classical
  let f : W → SplitVertex F := fun x => if h : F.neighborSet x = ∅ then .inr ⟨x, h⟩ else
    .inl ⟨x, (link F x).connectedComponentMk ⟨_, (Set.nonempty_iff_ne_empty.2 h).choose_spec⟩⟩
  have hf : ∀ x y (h : F.Adj x y), f x = .inl ⟨x, (link F x).connectedComponentMk ⟨y, h⟩⟩ := by
    intro x y h
    have h1 : ¬ F.neighborSet x = ∅ := Set.nonempty_iff_ne_empty.1 ⟨y, h⟩
    simp only [f, dite_eq_right h1]
    congr 2
    exact ConnectedComponent.sound (hF x _ _)
  refine h.of_hom ⟨f, fun {x y} h => ?_⟩
  rw [hf x y h, hf y x h.symm]
  exact ⟨h, rfl, rfl⟩

/-! ## The host -/

/-- Closed walks of edges through triangles, at most `B` steps long, have trivial words, for
elements `P`, `Q` of an arbitrary group in the two kinds of steps. -/
lemma triangle_walk_trivial {N T₁ T₂ X₂ : Type*} {B : ℕ} {ℓ₂ : T₂ → X₂} {h₂ : T₁ → T₂ → X₂}
    (hclosed : ∀ l t, l.length ≤ B → Path (LabelStep ℓ₂ h₂) t l t → FreeGroup.mk l = 1)
    (rel : Bool → N → N → Prop) (b : N → ℤ) (p : N → T₂) (bT : T₁ → ℤ)
    (hP : ∀ x y, rel true x y → b y = b x ∧ ∃ t, bT t = b x + 1 ∧ h₂ t (p x) = ℓ₂ (p y))
    (hQ : ∀ x y, rel false x y → b y = b x + 1 ∧ p y = p x)
    {G : Type*} [Group G] (P Q : G) {l : List (Bool × Bool)} {x : N} (hl : l.length ≤ B)
    (hp : Path (SignedStep rel) x l x) :
    FreeGroup.lift (fun s => if s then P else Q) (FreeGroup.mk l) = 1 := by
  let Θ : T₁ → G := fun t => Q ^ (bT t - 1) * P * (Q ^ (bT t - 1))⁻¹
  have key : ∀ (l : List (Bool × Bool)) (x y : N), Path (SignedStep rel) x l y →
      ∃ l', l'.length ≤ l.length ∧ Path (LabelStep ℓ₂ h₂) (p x) l' (p y) ∧
        FreeGroup.lift (fun s => if s then P else Q) (FreeGroup.mk l) =
          (Q ^ b x)⁻¹ * FreeGroup.lift Θ (FreeGroup.mk l') * Q ^ b y := by
    intro l
    induction l with
    | nil =>
      rintro x y h
      obtain rfl : x = y := h
      exact ⟨[], le_rfl, rfl, by simp⟩
    | cons s l ih =>
      rintro x y ⟨z, h1, h2⟩
      obtain ⟨l', h3, h4, h5⟩ := ih z y h2
      have hs : ∀ g : G, FreeGroup.lift (fun s => if s then P else Q) (FreeGroup.mk [s]) = g →
          FreeGroup.lift (fun s => if s then P else Q) (FreeGroup.mk (s :: l)) =
            g * ((Q ^ b z)⁻¹ * FreeGroup.lift Θ (FreeGroup.mk l') * Q ^ b y) := by
        rintro g rfl
        rw [← h5, ← map_mul, FreeGroup.mul_mk]
        rfl
      have ht : ∀ s', FreeGroup.lift Θ (FreeGroup.mk (s' :: l')) =
          FreeGroup.lift Θ (FreeGroup.mk [s']) * FreeGroup.lift Θ (FreeGroup.mk l') := fun s' => by
        rw [← map_mul, FreeGroup.mul_mk]
        rfl
      rcases s with ⟨_ | _, _ | _⟩
      · -- a backward `Q` step
        obtain ⟨h6, h7⟩ := hQ z x (by simpa [SignedStep] using h1)
        refine ⟨l', by simp; omega, h7 ▸ h4, ?_⟩
        rw [hs Q⁻¹ (by simp), h6, zpow_add_one]
        group
      · obtain ⟨h6, h7⟩ := hQ x z (by simpa [SignedStep] using h1)
        refine ⟨l', by simp; omega, h7 ▸ h4, ?_⟩
        rw [hs Q (by simp), h6, zpow_add_one]
        group
      · -- a backward `P` step
        obtain ⟨h6, t, h7, h8⟩ := hP z x (by simpa [SignedStep] using h1)
        refine ⟨(t, false) :: l', by simpa using h3, ⟨p z, by simpa [LabelStep] using h8, h4⟩, ?_⟩
        rw [hs P⁻¹ (by simp), ht, h6]
        have h9 : FreeGroup.lift Θ (FreeGroup.mk [(t, false)]) = (Q ^ b z * P * (Q ^ b z)⁻¹)⁻¹ := by
          simp [Θ, h7]
        rw [h9]
        group
      · obtain ⟨h6, t, h7, h8⟩ := hP x z (by simpa [SignedStep] using h1)
        refine ⟨(t, true) :: l', by simpa using h3, ⟨p z, by simpa [LabelStep] using h8, h4⟩, ?_⟩
        rw [hs P (by simp), ht, h6]
        have h9 : FreeGroup.lift Θ (FreeGroup.mk [(t, true)]) = Q ^ b x * P * (Q ^ b x)⁻¹ := by
          simp [Θ, h7]
        rw [h9]
        group
  obtain ⟨l', h1, h2, h3⟩ := key l x x hp
  rw [h3, hclosed l' _ (h1.trans hl) h2]
  simp

/-- **The theorem.** For every infinite palette and every `m` there is a triangle Ramsey graph such
that every graph with at most `m` edges contained in it has a three-colorable split graph. -/
theorem exists_split_host {L : Type u} (hL : ℵ₀ ≤ #L) (m : ℕ) :
    ∃ (V : Type u) (G : SimpleGraph V), Arrows G (⊤ : SimpleGraph (Fin 3)) L ∧
      ∀ {W : Type v} (F : SimpleGraph W), F ⊑ G → F.edgeSet.encard ≤ m →
        (splitGraph F).Colorable 3 := by
  classical
  have hL0 : Nonempty L := mk_ne_zero_iff.1 (aleph0_pos.trans_le hL).ne'
  obtain ⟨V, E, T₁, X₁, T₂, X₂, ℓ₁, h₁, ℓ₂, h₂, q, p, hwf, harr, hc₁, hc₂, htri⟩ :=
    exists_two_labels hL (2 * m)
  have hasym : ∀ x y, E x y → ¬ E y x := fun x y h h' =>
    lt_asymm (hwf.rank_lt_of_rel h) (hwf.rank_lt_of_rel h')
  refine ⟨V, fromRel E, arrows_fromRel hasym fun c => ?_, fun {W} F hF hm => ?_⟩
  · obtain ⟨x, y, z, d, hxy, hxz, hyz, c1, c2, c3⟩ := harr c
    have hne : ∀ a b, E a b → a ≠ b := fun a b h h' => hasym a b h (h' ▸ h)
    refine ⟨![x, y, z], d, ?_, ?_⟩
    · have n1 := hne _ _ hxy
      have n2 := hne _ _ hxz
      have n3 := hne _ _ hyz
      have n1' := n1.symm
      have n2' := n2.symm
      have n3' := n3.symm
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨f⟩ := hF
  have hfin : F.edgeSet.Finite := Set.finite_of_encard_le_coe hm
  have : Finite F.edgeSet := hfin
  have hcard : Nat.card F.edgeSet ≤ m := by
    have h1 := hfin.cast_ncard_eq.trans_le hm
    exact_mod_cast h1
  -- the smaller and the larger end of an edge
  have hends : ∀ e : F.edgeSet, ∃ x y : W, e.1 = s(x, y) ∧ E (f x) (f y) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases ((fromRel_adj _ _ _).1 (f.toHom.map_adj he)).2 with h | h
      · exact ⟨x, y, rfl, h⟩
      · exact ⟨y, x, Sym2.eq_swap, h⟩
  choose src tgt hst hE using hends
  have huniq : ∀ e x y, e.1 = s(x, y) → E (f x) (f y) → src e = x ∧ tgt e = y := by
    intro e x y h h'
    rw [hst e, Sym2.eq_iff] at h
    rcases h with h | ⟨h1, h2⟩
    · exact h
    · have h3 := hE e
      rw [h1, h2] at h3
      exact absurd h3 (hasym _ _ h')
  -- heights of the labels `q`
  let qe : F.edgeSet → T₁ := fun e => q (f (src e)) (f (tgt e))
  let pe : F.edgeSet → T₂ := fun e => p (f (src e)) (f (tgt e))
  have hqcard : Nat.card (Set.range qe) ≤ m :=
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hcard
  obtain ⟨b₀, hb₀⟩ := exists_potential (N := Set.range qe)
    (fun (_ : PUnit.{u + 1}) t t' => h₁ PUnit.unit t.1 = ℓ₁ t'.1)
    (fun _ => Multiplicative.ofAdd (1 : ℤ)) fun x l hl hp => by
      have h1 : Path (LabelStep ℓ₁ h₁) x.1 l x.1 := hp.map Subtype.val fun s t t' h => h
      rw [hc₁ l _ (hl.trans (by omega)) h1, map_one]
  let bT : T₁ → ℤ := fun t => if h : t ∈ Set.range qe then (b₀ ⟨t, h⟩).toAdd else 0
  have hbT : ∀ e e', h₁ PUnit.unit (qe e) = ℓ₁ (qe e') → bT (qe e') = bT (qe e) + 1 := by
    intro e e' h
    have h1 := hb₀ PUnit.unit ⟨qe e, e, rfl⟩ ⟨qe e', e', rfl⟩ h
    simp only [bT, dite_eq_left (show qe e ∈ Set.range qe from ⟨e, rfl⟩),
      dite_eq_left (show qe e' ∈ Set.range qe from ⟨e', rfl⟩), h1]
    rfl
  -- the two kinds of steps
  let rel : Bool → F.edgeSet → F.edgeSet → Prop := fun s e e' =>
    if s then tgt e = tgt e' ∧ F.Adj (src e) (src e') ∧ E (f (src e)) (f (src e'))
    else src e = src e' ∧ F.Adj (tgt e') (tgt e) ∧ E (f (tgt e')) (f (tgt e))
  have hedge : ∀ x y (h : F.Adj x y), E (f x) (f y) →
      src ⟨s(x, y), h⟩ = x ∧ tgt ⟨s(x, y), h⟩ = y := fun x y h h' => huniq _ _ _ rfl h'
  obtain ⟨φ, hφ⟩ := exists_potential (G := Equiv.Perm (Fin 3)) rel
    (fun s => if s then Equiv.swap 1 2 else Equiv.swap 0 2) fun e l hl hp =>
      triangle_walk_trivial hc₂ rel (fun e => bT (qe e)) pe bT (by
        rintro e e' h
        obtain ⟨h1, h2, h3⟩ : tgt e = tgt e' ∧ F.Adj (src e) (src e') ∧ E (f (src e)) (f (src e')) :=
          by simpa [rel] using h
        have h4 := htri (f (src e)) (f (src e')) (f (tgt e)) h3 (hE e) (by rw [h1]; exact hE e')
        have h5 : qe e' = qe e := by simp only [qe, ← h1]; exact h4.2.1
        obtain ⟨h6, h7⟩ := hedge _ _ h2 h3
        refine ⟨by rw [h5], q (f (src e)) (f (src e')), ?_, ?_⟩
        · have h8 : qe ⟨s(src e, src e'), h2⟩ = q (f (src e)) (f (src e')) := by
            simp only [qe, h6, h7]
          rw [← h8]
          exact hbT _ _ (by rw [h8]; exact h4.1.2)
        · have h8 : pe e' = p (f (src e')) (f (tgt e)) := by simp only [pe, h1]
          rw [h8]
          exact h4.2.2) (by
        rintro e e' h
        obtain ⟨h1, h2, h3⟩ : src e = src e' ∧ F.Adj (tgt e') (tgt e) ∧ E (f (tgt e')) (f (tgt e)) :=
          by simpa [rel] using h
        have h4 := htri (f (src e)) (f (tgt e')) (f (tgt e)) (by rw [h1]; exact hE e') (hE e) h3
        have h5 : qe e' = q (f (src e)) (f (tgt e')) := by simp only [qe, h1]
        have h6 : pe e' = p (f (src e)) (f (tgt e')) := by simp only [pe, h1]
        exact ⟨hbT _ _ (by rw [h5]; exact h4.1.2), by rw [h6]; exact h4.1.1⟩)
        _ _ (hl.trans (by omega)) hp
  -- the colors at the two ends of an edge
  let κ : W → W → Fin 3 := fun x y => if h : F.Adj x y then
    (if E (f x) (f y) then φ ⟨s(x, y), h⟩ 1 else φ ⟨s(x, y), h⟩ 0) else 0
  have hκ1 : ∀ x y (h : F.Adj x y), E (f x) (f y) → κ x y = φ ⟨s(x, y), h⟩ 1 := fun x y h h' => by
    simp only [κ, dite_eq_left h, ite_eq_left h']
  have hκ2 : ∀ x y (h : F.Adj x y), E (f x) (f y) → κ y x = φ ⟨s(x, y), h⟩ 0 := fun x y h h' => by
    simp only [κ, dite_eq_left h.symm, ite_eq_right (hasym _ _ h')]
    congr 2
    exact Subtype.ext Sym2.eq_swap
  have horient : ∀ x y, F.Adj x y → E (f x) (f y) ∨ E (f y) (f x) := fun x y h =>
    ((fromRel_adj _ _ _).1 (f.toHom.map_adj h)).2
  have htriangle : ∀ x y z, F.Adj x y → F.Adj x z → F.Adj y z → E (f x) (f y) → E (f y) (f z) →
      κ x y = κ x z ∧ κ y x = κ y z ∧ κ z x = κ z y := by
    intro x y z hxy hxz hyz h1 h2
    have h3 : E (f x) (f z) := (horient x z hxz).resolve_right fun h =>
      lt_asymm ((hwf.rank_lt_of_rel h1).trans (hwf.rank_lt_of_rel h2)) (hwf.rank_lt_of_rel h)
    obtain ⟨a1, a2⟩ := hedge x y hxy h1
    obtain ⟨b1, b2⟩ := hedge x z hxz h3
    obtain ⟨c1, c2⟩ := hedge y z hyz h2
    have h4 := hφ true ⟨s(x, z), hxz⟩ ⟨s(y, z), hyz⟩ (by
      simp only [rel, ite_true, b1, b2, c1, c2]
      exact ⟨trivial, hxy, h1⟩)
    have h5 := hφ false ⟨s(x, z), hxz⟩ ⟨s(x, y), hxy⟩ (by
      simp only [rel, Bool.false_eq_true, ite_false, b1, b2, a1, a2]
      exact ⟨trivial, hyz, h2⟩)
    simp only [ite_true, Bool.false_eq_true, ite_false] at h4 h5
    rw [hκ1 x y hxy h1, hκ1 x z hxz h3, hκ1 y z hyz h2, hκ2 x y hxy h1, hκ2 x z hxz h3,
      hκ2 y z hyz h2, h4, h5]
    simp only [Equiv.Perm.mul_apply]
    exact ⟨congrArg _ (by decide), congrArg _ (by decide), congrArg _ (by decide)⟩
  refine splitGraph_colorable κ (fun x y h => ?_) fun x y z hxy hxz hyz => ?_
  · rcases horient x y h with h' | h'
    · rw [hκ1 x y h h', hκ2 x y h h']
      exact (φ _).injective.ne (by decide)
    · rw [hκ1 y x h.symm h', hκ2 y x h.symm h']
      exact (φ _).injective.ne (by decide)
  · rcases horient x y hxy with h1 | h1 <;> rcases horient x z hxz with h2 | h2 <;>
      rcases horient y z hyz with h3 | h3
    · exact (htriangle x y z hxy hxz hyz h1 h3).1
    · exact (htriangle x z y hxz hxy hyz.symm h2 h3).1.symm
    · exact (htriangle x y z hxy hxz hyz h1 h3).1
    · exact (htriangle z x y hxz.symm hyz.symm hxy h2 h1).2.1.symm
    · exact (htriangle y x z hxy.symm hyz hxz h1 h2).2.1
    · exact (htriangle y x z hxy.symm hyz hxz h1 h2).2.1
    · exact (htriangle y z x hyz hxy.symm hxz.symm h3 h2).2.2
    · exact (htriangle z y x hyz.symm hxz.symm hxy.symm h3 h1).2.2.symm

/-- The theorem for subgraphs of the host. -/
theorem exists_split_host_subgraph {L : Type u} (hL : ℵ₀ ≤ #L) (m : ℕ) :
    ∃ (V : Type u) (G : SimpleGraph V), Arrows G (⊤ : SimpleGraph (Fin 3)) L ∧
      ∀ F : G.Subgraph, F.edgeSet.encard ≤ m → (splitGraph F.coe).Colorable 3 := by
  obtain ⟨V, G, h1, h2⟩ := exists_split_host.{u, u} hL m
  refine ⟨V, G, h1, fun F hF => h2 F.coe ⟨⟨F.hom, F.hom_injective⟩⟩ (le_trans ?_ hF)⟩
  refine Set.encard_le_encard_of_injOn (f := Sym2.map Subtype.val) ?_
    (Sym2.map.injective Subtype.val_injective).injOn
  intro e he
  induction e using Sym2.ind with
  | _ x y => exact he

/-- **Avoiding graphs with connected links.** If every link of the finite graph `F` is connected or
empty and `F` is not three-colorable, then for every infinite palette there is an `F`-free triangle
Ramsey graph. -/
theorem exists_host_avoiding {W : Type v} [Finite W] {F : SimpleGraph W}
    (hlink : ∀ x, (link F x).Preconnected) (hF : ¬ F.Colorable 3) {L : Type u} (hL : ℵ₀ ≤ #L) :
    ∃ (V : Type u) (G : SimpleGraph V), F.Free G ∧ Arrows G (⊤ : SimpleGraph (Fin 3)) L := by
  obtain ⟨V, G, h1, h2⟩ := exists_split_host.{u, v} hL F.edgeSet.ncard
  exact ⟨V, G, fun h => hF (colorable_of_splitGraph hlink (h2 F h
    (F.edgeSet.toFinite.cast_ncard_eq.symm.le))), h1⟩

end Erdos596EdgeRamsey
