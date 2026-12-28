import Conjectures.TreeAlphaFragileIndependenceDegeneracy.Subgraph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting faces of bipartite graphs on surfaces

A map graph is given by a bipartite graph `A` with parts `X` and `Y`. A set `Y₁ ⊆ Y` is irredundant for
`X₀ ⊆ X` if every `y ∈ Y₁` has two neighbours in `X₀` with no other common neighbour in `Y₁`. The main
result is `Irredundant.card_edges_le`: if in addition every `x ∈ X₀` has at least two neighbours in
`Y₁`, then there are at most `8 |X₀| + 8 g - 16` edges between `X₀` and `Y₁`. It replaces the auxiliary
graph `F` in the proof of Proposition 3: every face gets the weights of its corners in `Y₁`.
-/

namespace TreeAlphaFragileIndependenceDegeneracy

open SimpleGraph
open scoped Classical

variable {V Y : Type*} {A : SimpleGraph (V ⊕ Y)}

/-- Every `y ∈ Y₁` has two neighbours in `X₀` that have no other common neighbour in `Y₁`. -/
def Irredundant (A : SimpleGraph (V ⊕ Y)) (X₀ : Finset V) (Y₁ : Finset Y) : Prop :=
  ∀ y ∈ Y₁, ∃ u ∈ X₀, ∃ v ∈ X₀, u ≠ v ∧ A.Adj (.inl u) (.inr y) ∧ A.Adj (.inl v) (.inr y) ∧
    ∀ z ∈ Y₁, A.Adj (.inl u) (.inr z) → A.Adj (.inl v) (.inr z) → z = y

/-- The neighbours of `x` in `Y₁`. -/
noncomputable def nbrY (A : SimpleGraph (V ⊕ Y)) (Y₁ : Finset Y) (x : V) : Finset Y :=
  Y₁.filter fun y => A.Adj (.inl x) (.inr y)

/-- The neighbours of `y` in `X₀`. -/
noncomputable def nbrX (A : SimpleGraph (V ⊕ Y)) (X₀ : Finset V) (y : Y) : Finset V :=
  X₀.filter fun x => A.Adj (.inl x) (.inr y)

/-- The edges between `X₀` and `Y₁`. -/
noncomputable def edgesXY (A : SimpleGraph (V ⊕ Y)) (X₀ : Finset V) (Y₁ : Finset Y) :
    Finset (V × Y) := (X₀ ×ˢ Y₁).filter fun p => A.Adj (.inl p.1) (.inr p.2)

lemma card_edgesXY (X₀ : Finset V) (Y₁ : Finset Y) :
    (edgesXY A X₀ Y₁).card = ∑ x ∈ X₀, (nbrY A Y₁ x).card := by
  simp only [edgesXY, nbrY, Finset.card_filter, Finset.sum_product]

lemma sum_edgesXY (X₀ : Finset V) (Y₁ : Finset Y) (c : Y → ℕ) :
    ∑ p ∈ edgesXY A X₀ Y₁, c p.2 = ∑ y ∈ Y₁, (nbrX A X₀ y).card * c y := by
  simp only [edgesXY, nbrX, Finset.card_filter, Finset.sum_filter, Finset.sum_product_right,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- The bipartite graph between `X₀` and `Y₁`. -/
def between (A : SimpleGraph (V ⊕ Y)) (X₀ : Finset V) (Y₁ : Finset Y) : SimpleGraph (V ⊕ Y) where
  Adj p q := A.Adj p q ∧ ((∃ x ∈ X₀, ∃ y ∈ Y₁, p = .inl x ∧ q = .inr y) ∨
    ∃ x ∈ X₀, ∃ y ∈ Y₁, p = .inr y ∧ q = .inl x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm.imp
    (fun ⟨x, hx, y, hy, h1, h2⟩ => ⟨x, hx, y, hy, h2, h1⟩)
    (fun ⟨x, hx, y, hy, h1, h2⟩ => ⟨x, hx, y, hy, h2, h1⟩)⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma between_le (X₀ : Finset V) (Y₁ : Finset Y) : between A X₀ Y₁ ≤ A := fun _ _ h => h.1

lemma between_inl {X₀ : Finset V} {Y₁ : Finset Y} {x : V} {q : V ⊕ Y} :
    (between A X₀ Y₁).Adj (.inl x) q ↔ x ∈ X₀ ∧ ∃ y ∈ nbrY A Y₁ x, q = .inr y := by
  constructor
  · rintro ⟨h, ⟨x', hx, y, hy, h1, rfl⟩ | ⟨x', hx, y, hy, h1, h2⟩⟩
    · obtain rfl := Sum.inl.inj h1
      exact ⟨hx, y, Finset.mem_filter.2 ⟨hy, h⟩, rfl⟩
    · cases h1
  · rintro ⟨hx, y, hy, rfl⟩
    obtain ⟨hy, h⟩ := Finset.mem_filter.1 hy
    exact ⟨h, Or.inl ⟨x, hx, y, hy, rfl, rfl⟩⟩

lemma between_inr {X₀ : Finset V} {Y₁ : Finset Y} {y : Y} {q : V ⊕ Y} :
    (between A X₀ Y₁).Adj (.inr y) q ↔ y ∈ Y₁ ∧ ∃ x ∈ nbrX A X₀ y, q = .inl x := by
  constructor
  · rintro ⟨h, ⟨x', hx, y, hy, h1, rfl⟩ | ⟨x', hx, y', hy, h1, rfl⟩⟩
    · cases h1
    · obtain rfl := Sum.inr.inj h1
      exact ⟨hy, x', Finset.mem_filter.2 ⟨hx, h.symm⟩, rfl⟩
  · rintro ⟨hy, x, hx, rfl⟩
    obtain ⟨hx, h⟩ := Finset.mem_filter.1 hx
    exact ⟨h.symm, Or.inr ⟨x, hx, y, hy, rfl, rfl⟩⟩

/-- The weight of a flag at a vertex `y ∈ Y₁` of degree `n`. Six times the weights `5`, `13/3`, `3` of the
corners at vertices of degree at least four, three and two is divided by the two flags of the corner. -/
def cornerWeight (n : ℕ) : ℕ := if n = 2 then 9 else if n = 3 then 13 else 15

lemma nine_le_cornerWeight (n : ℕ) : 9 ≤ cornerWeight n := by
  unfold cornerWeight; split_ifs <;> omega

lemma cornerWeight_bound {n : ℕ} (hn : 2 ≤ n) : 48 + 2 * (n * cornerWeight n) ≤ 42 * n := by
  unfold cornerWeight; split_ifs <;> omega

lemma Irredundant.two_le {X₀ : Finset V} {Y₁ : Finset Y} (h : Irredundant A X₀ Y₁) {y : Y}
    (hy : y ∈ Y₁) : 2 ≤ (nbrX A X₀ y).card := by
  obtain ⟨u, hu, v, hv, huv, h1, h2, -⟩ := h y hy
  exact Finset.one_lt_card.2 ⟨u, Finset.mem_filter.2 ⟨hu, h1⟩, v, Finset.mem_filter.2 ⟨hv, h2⟩, huv⟩

/-- If `y ∈ Y₁` has only two neighbours, then no other member of `Y₁` is adjacent to both of them. -/
lemma Irredundant.eq_of_two {X₀ : Finset V} {Y₁ : Finset Y} (h : Irredundant A X₀ Y₁) {y z : Y}
    (hy : y ∈ Y₁) (hz : z ∈ Y₁) (h2 : (nbrX A X₀ y).card = 2) {a b : V} (hab : a ≠ b)
    (ha : a ∈ nbrX A X₀ y) (hb : b ∈ nbrX A X₀ y) (ha' : a ∈ nbrX A X₀ z) (hb' : b ∈ nbrX A X₀ z) :
    z = y := by
  obtain ⟨u, hu, v, hv, huv, h3, h4, h5⟩ := h y hy
  have hset : nbrX A X₀ y = {a, b} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))
    (by rw [h2, Finset.card_pair hab])).symm
  have key : ∀ w ∈ nbrX A X₀ y, A.Adj (.inl w) (.inr z) := by
    intro w hw
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact (Finset.mem_filter.1 ha').2
    · exact (Finset.mem_filter.1 hb').2
  exact h5 z hz (key u (Finset.mem_filter.2 ⟨hu, h3⟩)) (key v (Finset.mem_filter.2 ⟨hv, h4⟩))

section Faces

variable {X₀ : Finset V} {Y₁ : Finset Y} {r : Setoid (Flag (between A X₀ Y₁))}

/-- The class `c` contains a flag at the end `y` of the edge between `x` and `y`. -/
def HasFlag (r : Setoid (Flag (between A X₀ Y₁))) (c : Quotient r) (y : Y) (x : V) : Prop :=
  ∃ f, Quotient.mk r f = c ∧ f.1.fst = .inr y ∧ f.1.snd = .inl x

/-- The weight of a flag. -/
noncomputable def flagWeight (A : SimpleGraph (V ⊕ Y)) (X₀ : Finset V) (f : Flag (between A X₀ Y₁)) :
    ℕ := f.1.fst.elim (fun _ => 0) fun y => cornerWeight (nbrX A X₀ y).card

/-- A class with given flags at vertices of `Y₁` has at least the sum of their weights. -/
lemma sum_le_weight [Fintype (Flag (between A X₀ Y₁))] {c : Quotient r} (s : Finset (Y × V))
    (hs : ∀ p ∈ s, HasFlag r c p.1 p.2) :
    ∑ p ∈ s, cornerWeight (nbrX A X₀ p.1).card ≤
      ∑ f with Quotient.mk r f = c, flagWeight A X₀ f := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have : Nonempty (Flag (between A X₀ Y₁)) := ⟨(hs p₀ hp₀).choose⟩
  choose! F h1 h2 h3 using hs
  have hinj : Set.InjOn F (s : Set (Y × V)) := by
    intro p hp q hq h
    have h4 := (h2 p hp).symm.trans ((congrArg (fun f => f.1.fst) h).trans (h2 q hq))
    have h5 := (h3 p hp).symm.trans ((congrArg (fun f => f.1.snd) h).trans (h3 q hq))
    exact Prod.ext (Sum.inr.inj h4) (Sum.inl.inj h5)
  calc _ = ∑ p ∈ s, flagWeight A X₀ (F p) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        unfold flagWeight
        rw [h2 p hp]; rfl
    _ = ∑ f ∈ s.image F, flagWeight A X₀ f := (Finset.sum_image hinj).symm
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset fun f hf => ?_
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hf
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 p hp⟩

lemma HasFlag.mem {c : Quotient r} {y : Y} {x : V} (h : HasFlag r c y x) :
    y ∈ Y₁ ∧ x ∈ nbrX A X₀ y := by
  obtain ⟨f, -, h1, h2⟩ := h
  have h3 := f.1.adj
  rw [h1, h2, between_inr] at h3
  obtain ⟨h3, x', h4, h5⟩ := h3
  obtain rfl := Sum.inl.inj h5
  exact ⟨h3, h4⟩

variable (h1 : ∀ f, r f (otherEnd f))
  (h2 : ∀ f : Flag (between A X₀ Y₁), (∃ z, z ≠ f.1.snd ∧ (between A X₀ Y₁).Adj f.1.fst z) →
    ∃ f', r f f' ∧ f'.1.fst = f.1.fst ∧ f'.1.snd ≠ f.1.snd)
  (hA : Irredundant A X₀ Y₁) (hX : ∀ x ∈ X₀, 2 ≤ (nbrY A Y₁ x).card)

include h2 hA in
/-- The corner of a face at `y`. -/
lemma HasFlag.turn {c : Quotient r} {y : Y} {x : V} (h : HasFlag r c y x) :
    ∃ x', x' ≠ x ∧ HasFlag r c y x' := by
  obtain ⟨hy, -⟩ := h.mem
  obtain ⟨f, rfl, h3, h4⟩ := h
  obtain ⟨z, hz, hzx⟩ := Finset.exists_mem_ne (hA.two_le hy) x
  obtain ⟨f', h5, h6, h7⟩ := h2 f ⟨.inl z, by rw [h4]; exact fun h => hzx (Sum.inl.inj h), by
    rw [h3]; exact between_inr.2 ⟨hy, z, hz, rfl⟩⟩
  have h8 := f'.1.adj
  rw [h6, h3, between_inr] at h8
  obtain ⟨-, x', -, h9⟩ := h8
  exact ⟨x', fun h => h7 (by rw [h9, h4, h]), f', Quotient.sound (r.symm' h5), h6.trans h3, h9⟩

include h1 h2 hX in
/-- The corner of a face at `x`. -/
lemma HasFlag.hop {c : Quotient r} {y : Y} {x : V} (h : HasFlag r c y x) :
    ∃ y', y' ≠ y ∧ HasFlag r c y' x := by
  obtain ⟨hy, hx⟩ := h.mem
  have hx' := (Finset.mem_filter.1 hx).1
  obtain ⟨f, rfl, h3, h4⟩ := h
  obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne (hX x hx') y
  obtain ⟨f', h5, h6, h7⟩ := h2 (otherEnd f) ⟨.inr z, by
      show _ ≠ f.1.fst; rw [h3]; exact fun h => hzy (Sum.inr.inj h), by
      show (between A X₀ Y₁).Adj f.1.snd _; rw [h4]; exact between_inl.2 ⟨hx', z, hz, rfl⟩⟩
  have h6' : f'.1.fst = .inl x := h6.trans h4
  have h7' : f'.1.snd ≠ .inr y := fun h => h7 (h.trans h3.symm)
  have h8 := f'.1.adj
  rw [h6', between_inl] at h8
  obtain ⟨-, y', -, h9⟩ := h8
  refine ⟨y', fun h => h7' (by rw [h9, h]), otherEnd f', Quotient.sound ?_, h9, h6'⟩
  exact r.symm' (r.trans' (h1 f) (r.trans' h5 (h1 f')))

include h1 h2 hA hX in
/-- Every face has weight at least `48`. -/
lemma face_weight [Fintype (Flag (between A X₀ Y₁))] (c : Quotient r) :
    48 ≤ ∑ f with Quotient.mk r f = c, flagWeight A X₀ f := by
  -- a flag at a vertex of `Y₁`
  obtain ⟨y, x, a1⟩ : ∃ y x, HasFlag r c y x := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep c
    have h3 := f.1.adj
    rcases h4 : f.1.fst with x | y
    · rw [h4, between_inl] at h3
      obtain ⟨-, y, -, h5⟩ := h3
      exact ⟨y, x, otherEnd f, Quotient.sound (r.symm' (h1 f)), h5, h4⟩
    · rw [h4, between_inr] at h3
      obtain ⟨-, x, -, h5⟩ := h3
      exact ⟨y, x, f, rfl, h4, h5⟩
  obtain ⟨x', hx', a2⟩ := a1.turn h2 hA
  obtain ⟨y', hy', a3⟩ := a2.hop h1 h2 hX
  obtain ⟨x'', hx'', a4⟩ := a3.turn h2 hA
  -- six flags
  have six : ∀ y'' z, y'' ≠ y → y'' ≠ y' → HasFlag r c y'' z →
      48 ≤ ∑ f with Quotient.mk r f = c, flagWeight A X₀ f := by
    intro y'' z h3 h4 b1
    obtain ⟨z', hz', b2⟩ := b1.turn h2 hA
    have h5 := sum_le_weight (c := c) {(y, x), (y, x'), (y', x'), (y', x''), (y'', z), (y'', z')} (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption)
    refine le_trans ?_ (le_trans (Finset.card_nsmul_le_sum _ _ 9 fun p _ =>
      nine_le_cornerWeight _) h5)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair]
    · simp
    all_goals simp [hx'.symm, hy'.symm, hx''.symm, h3.symm, h4.symm, hz'.symm]
  have h3 := sum_le_weight (c := c) {(y, x), (y, x'), (y', x'), (y', x'')} (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro p (rfl | rfl | rfl | rfl) <;> assumption)
  rw [Finset.sum_insert (by simp [hx'.symm, hy'.symm]), Finset.sum_insert (by simp [hy'.symm]),
    Finset.sum_pair (by simp [hx''.symm])] at h3
  by_cases hy2 : (nbrX A X₀ y).card = 2
  · -- `y` has degree two
    have h4 : x'' ≠ x := by
      rintro rfl
      exact hy' (hA.eq_of_two a1.mem.1 a3.mem.1 hy2 hx' a2.mem.2 a1.mem.2 a3.mem.2 a4.mem.2)
    obtain ⟨y'', h5, b1⟩ := a4.hop h1 h2 hX
    refine six y'' x'' ?_ h5 b1
    rintro rfl
    have h6 : ({x, x', x''} : Finset V) ⊆ nbrX A X₀ y'' := by
      simp [Finset.insert_subset_iff, a1.mem.2, a2.mem.2, b1.mem.2]
    have h7 := Finset.card_le_card h6
    rw [Finset.card_eq_three.2 ⟨x, x', x'', hx'.symm, h4.symm, hx''.symm, rfl⟩] at h7
    omega
  by_cases hy2' : (nbrX A X₀ y').card = 2
  · -- `y'` has degree two
    have h4 : x ≠ x'' := by
      rintro rfl
      exact hy' (hA.eq_of_two a3.mem.1 a1.mem.1 hy2' hx' a3.mem.2 a4.mem.2 a2.mem.2 a1.mem.2).symm
    obtain ⟨y'', h5, b1⟩ := a1.hop h1 h2 hX
    refine six y'' x h5 ?_ b1
    rintro rfl
    have h6 : ({x, x', x''} : Finset V) ⊆ nbrX A X₀ y'' := by
      simp [Finset.insert_subset_iff, b1.mem.2, a3.mem.2, a4.mem.2]
    have h7 := Finset.card_le_card h6
    rw [Finset.card_eq_three.2 ⟨x, x', x'', hx'.symm, h4, hx''.symm, rfl⟩] at h7
    omega
  · -- both have degree at least three
    have h4 : ∀ n, n ≠ 2 → 13 ≤ cornerWeight n := fun n hn => by
      unfold cornerWeight; split_ifs <;> omega
    have h5 := h4 _ hy2
    have h6 := h4 _ hy2'
    simp only at h3
    omega

end Faces

/-- The number of edges between `X₀` and an irredundant set `Y₁`, if every vertex of `X₀` has at least two
neighbours in `Y₁`. -/
theorem Irredundant.card_edges_le [Finite V] [Finite Y] {X₀ : Finset V} {Y₁ : Finset Y} {g : ℕ}
    (hA : Irredundant A X₀ Y₁) (hg : EulerGenusAtMost A g) (hne : X₀.Nonempty)
    (hX : ∀ x ∈ X₀, 2 ≤ (nbrY A Y₁ x).card) :
    (edgesXY A X₀ Y₁).card + 16 ≤ 8 * X₀.card + 8 * g := by
  set H := between A X₀ Y₁ with hH
  have hedge : ∀ p ∈ edgesXY A X₀ Y₁, H.Adj (.inr p.2) (.inl p.1) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
    exact between_inr.2 ⟨h4, p.1, Finset.mem_filter.2 ⟨h3, h2⟩, rfl⟩
  obtain ⟨r, h1, h2, h3⟩ := exists_faces (H := H) (hg.mono (IsContained.of_le (between_le _ _))) (by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (lt_of_lt_of_le two_pos (hX x hx))
    exact ⟨_, _, between_inl.2 ⟨hx, y, hy, rfl⟩⟩)
  have : Fintype (Flag H) := Fintype.ofFinite _
  have : Finite (Quotient r) := Quotient.finite r
  have : Fintype (Quotient r) := Fintype.ofFinite _
  -- the total weight of the faces
  have h4 : 48 * classes r ≤ ∑ f : Flag H, flagWeight A X₀ f := by
    rw [← Finset.sum_fiberwise (g := Quotient.mk r), classes, Nat.card_eq_fintype_card, mul_comm,
      ← smul_eq_mul, Fintype.card]
    exact Finset.card_nsmul_le_sum _ _ _ fun c _ => face_weight h1 h2 hA hX c
  have h5 : ∑ f : Flag H, flagWeight A X₀ f ≤
      2 * ∑ y ∈ Y₁, (nbrX A X₀ y).card * cornerWeight (nbrX A X₀ y).card := by
    rw [← sum_edgesXY X₀ Y₁ fun y => cornerWeight (nbrX A X₀ y).card]
    let F : (edgesXY A X₀ Y₁) × Bool → Flag H := fun q =>
      (⟨(.inr q.1.1.2, .inl q.1.1.1), hedge q.1.1 q.1.2⟩, q.2)
    have hF : Function.Injective F := by
      rintro ⟨⟨⟨a, b⟩, h⟩, s⟩ ⟨⟨⟨a', b'⟩, h'⟩, s'⟩ he
      have e1 := Sum.inr.inj (congrArg (fun f : Flag H => f.1.fst) he)
      have e2 := Sum.inl.inj (congrArg (fun f : Flag H => f.1.snd) he)
      have e3 : s = s' := congrArg Prod.snd he
      simp only at e1 e2
      subst e1 e2 e3; rfl
    have h6 : ∑ f : Flag H, flagWeight A X₀ f = ∑ f ∈ Finset.univ.image F, flagWeight A X₀ f := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun f _ hf => ?_).symm
      rcases hfy : f.1.fst with x | y
      · unfold flagWeight; rw [hfy]; rfl
      · refine absurd (Finset.mem_image.2 ?_) hf
        have h7 := f.1.adj
        rw [hfy, between_inr] at h7
        obtain ⟨hy, x, hx, h8⟩ := h7
        obtain ⟨hx, hxy⟩ := Finset.mem_filter.1 hx
        refine ⟨(⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hxy⟩⟩, f.2),
          Finset.mem_univ _, Prod.ext (Dart.ext _ _ (Prod.ext hfy.symm h8.symm)) rfl⟩
    rw [h6, Finset.sum_image hF.injOn, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fintype.sum_bool, two_mul]
    rw [← Finset.sum_coe_sort (edgesXY A X₀ Y₁)]
    exact le_rfl
  -- the numbers of edges and vertices
  have h6 : (edgesXY A X₀ Y₁).card ≤ Nat.card H.edgeSet := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun p : edgesXY A X₀ Y₁ =>
      (⟨s(.inr p.1.2, .inl p.1.1), hedge p.1 p.2⟩ : H.edgeSet)) ?_
    rintro ⟨⟨a, b⟩, h⟩ ⟨⟨a', b'⟩, h'⟩ he
    have := congrArg Subtype.val he
    simp only [Sym2.eq_iff] at this
    rcases this with ⟨h7, h8⟩ | ⟨h7, -⟩
    · obtain rfl := Sum.inr.inj h7
      obtain rfl := Sum.inl.inj h8
      rfl
    · cases h7
  have h7 : Nat.card H.support ≤ X₀.card + Y₁.card := by
    rw [← Finset.card_disjSum, ← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective
      (fun p : H.support => (⟨p.1, ?_⟩ : X₀.disjSum Y₁)) fun a b h => Subtype.ext
        (congrArg (fun q : X₀.disjSum Y₁ => (q : V ⊕ Y)) h)
    obtain ⟨p, q, hpq⟩ := p
    rcases p with x | y
    · exact Finset.inl_mem_disjSum.2 (between_inl.1 hpq).1
    · exact Finset.inr_mem_disjSum.2 (between_inr.1 hpq).1
  have h8 : (edgesXY A X₀ Y₁).card = ∑ y ∈ Y₁, (nbrX A X₀ y).card := by
    have := sum_edgesXY (A := A) X₀ Y₁ fun _ => 1
    simpa using this
  have h9 : 48 * Y₁.card + 2 * ∑ y ∈ Y₁, (nbrX A X₀ y).card * cornerWeight (nbrX A X₀ y).card ≤
      42 * ∑ y ∈ Y₁, (nbrX A X₀ y).card := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y hy => cornerWeight_bound (hA.two_le hy)
  omega

/-- Some vertex of `X₀` has at most `8 + 8 g / |X₀|` neighbours in `Y₁`. -/
theorem Irredundant.exists_small [Finite V] [Finite Y] {X₀ : Finset V} {Y₁ : Finset Y} {g : ℕ}
    (hA : Irredundant A X₀ Y₁) (hg : EulerGenusAtMost A g) (hne : X₀.Nonempty) :
    ∃ x ∈ X₀, X₀.card * (nbrY A Y₁ x).card ≤ 8 * X₀.card + 8 * g := by
  by_cases hX : ∀ x ∈ X₀, 2 ≤ (nbrY A Y₁ x).card
  · have h1 := hA.card_edges_le hg hne hX
    rw [card_edgesXY] at h1
    obtain ⟨x, hx, h2⟩ := X₀.exists_min_image (fun x => (nbrY A Y₁ x).card) hne
    refine ⟨x, hx, ?_⟩
    have h3 := Finset.card_nsmul_le_sum _ _ _ h2
    rw [smul_eq_mul] at h3
    omega
  · push Not at hX
    obtain ⟨x, hx, h⟩ := hX
    exact ⟨x, hx, by nlinarith⟩

/-- The size of an irredundant set. -/
theorem Irredundant.card_le [Finite V] [Finite Y] {g : ℕ} (hg : EulerGenusAtMost A g)
    {X₀ : Finset V} {Y₁ : Finset Y} (hA : Irredundant A X₀ Y₁) :
    Y₁.card ≤ 4 * X₀.card + 4 * g := by
  induction X₀ using Finset.strongInduction generalizing Y₁ with
  | _ X₀ ih =>
    rcases X₀.eq_empty_or_nonempty with rfl | hne
    · rcases Y₁.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · simp
      · obtain ⟨u, hu, -⟩ := hA y hy
        simp at hu
    by_cases hX : ∀ x ∈ X₀, 2 ≤ (nbrY A Y₁ x).card
    · have h1 := hA.card_edges_le hg hne hX
      have h2 := sum_edgesXY (A := A) X₀ Y₁ fun _ => 1
      have h3 := Finset.card_nsmul_le_sum _ _ _ fun y hy => hA.two_le (y := y) hy
      simp only [mul_one, Finset.sum_const, smul_eq_mul] at h2 h3
      omega
    · push Not at hX
      obtain ⟨x, hx, h⟩ := hX
      have h1 : Irredundant A (X₀.erase x) (Y₁ \ nbrY A Y₁ x) := by
        intro y hy
        obtain ⟨hyY, hy'⟩ := Finset.mem_sdiff.1 hy
        obtain ⟨u, hu, v, hv, huv, h1, h2, h3⟩ := hA y hyY
        have h4 : ∀ w, A.Adj (.inl w) (.inr y) → w ≠ x := by
          rintro w hw rfl
          exact hy' (Finset.mem_filter.2 ⟨hyY, hw⟩)
        exact ⟨u, Finset.mem_erase.2 ⟨h4 u h1, hu⟩, v, Finset.mem_erase.2 ⟨h4 v h2, hv⟩, huv, h1, h2,
          fun z hz => h3 z (Finset.mem_sdiff.1 hz).1⟩
      have h2 := ih _ (Finset.erase_ssubset hx) h1
      have h3 := Finset.card_erase_add_one hx
      have h4 := Finset.le_card_sdiff (nbrY A Y₁ x) Y₁
      omega

/-- For every finite set `X₀` there is an irredundant set `Y₁` such that two vertices of `X₀` with a common
neighbour have a common neighbour in `Y₁`. -/
theorem exists_irredundant [Finite Y] (A : SimpleGraph (V ⊕ Y)) (X₀ : Finset V) :
    ∃ Y₁ : Finset Y, Irredundant A X₀ Y₁ ∧ ∀ u ∈ X₀, ∀ v ∈ X₀, u ≠ v →
      (∃ y, A.Adj (.inl u) (.inr y) ∧ A.Adj (.inl v) (.inr y)) →
      ∃ y ∈ Y₁, A.Adj (.inl u) (.inr y) ∧ A.Adj (.inl v) (.inr y) := by
  have := Fintype.ofFinite Y
  obtain ⟨Y₁, h1, hmin⟩ := (Finset.univ.filter fun Y₁ : Finset Y => ∀ u ∈ X₀, ∀ v ∈ X₀, u ≠ v →
      (∃ y, A.Adj (.inl u) (.inr y) ∧ A.Adj (.inl v) (.inr y)) →
      ∃ y ∈ Y₁, A.Adj (.inl u) (.inr y) ∧ A.Adj (.inl v) (.inr y)).exists_min_image Finset.card
    ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u _ v _ _ ⟨y, h⟩ =>
      ⟨y, Finset.mem_univ _, h⟩⟩⟩
  have h1 := (Finset.mem_filter.1 h1).2
  refine ⟨Y₁, fun y hy => ?_, h1⟩
  by_contra hcon
  refine absurd (hmin (Y₁.erase y) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩))
    (not_le.2 (Finset.card_erase_lt_of_mem hy))
  intro u hu v hv huv h
  obtain ⟨z, hz, h2, h3⟩ := h1 u hu v hv huv h
  by_cases hzy : z = y
  · subst hzy
    by_contra h4
    refine hcon ⟨u, hu, v, hv, huv, h2, h3, fun z' hz' h5 h6 => ?_⟩
    by_contra h7
    exact h4 ⟨z', Finset.mem_erase.2 ⟨h7, hz'⟩, h5, h6⟩
  · exact ⟨z, Finset.mem_erase.2 ⟨hzy, hz⟩, h2, h3⟩

end TreeAlphaFragileIndependenceDegeneracy
