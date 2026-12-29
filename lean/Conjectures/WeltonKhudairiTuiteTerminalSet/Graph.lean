import Conjectures.WeltonKhudairiTuiteTerminalSet.Basic
import Conjectures.WeltonKhudairiTuiteTerminalSet.Ramsey
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# The graph and its distances

A finite metric `M` with distances `2,3,4` is copied many times into a graph. The auxiliary
vertices are index pairs, in five layers, and blocks. Every point of a copy is joined to vertices
of the blocks in its support. This file defines the graph and computes the distances.

Compared with the written construction, the auxiliary graph on index pairs is a lexicographic
product of the five-cycle with an arbitrary graph `R` that has only small unions of cliques. This
gives diameter two and the incidence property without a further choice. The supports are described
by an injection from a fixed type of slots into the indices.
-/

namespace WeltonKhudairiTuiteTerminalSet

open SimpleGraph

/-! ### Short distances -/

section Short

variable {V : Type*} {G : SimpleGraph V}

lemma exists_adj_of_dist_succ (hG : G.Connected) {u v : V} {k : ℕ} (h : G.dist u v = k + 1) :
    ∃ w, G.Adj u w ∧ G.dist w v = k := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  cases p with
  | nil => simp at h
  | @cons _ w _ ha q =>
    refine ⟨w, ha, ?_⟩
    have h1 := dist_le q
    have h2 := hG.dist_triangle (u := u) (v := w) (w := v)
    rw [dist_eq_one_iff_adj.mpr ha] at h2
    rw [Walk.length_cons] at hp
    omega

lemma dist_le_two_iff (hG : G.Connected) {u v : V} :
    G.dist u v ≤ 2 ↔ u = v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v := by
  constructor
  · intro h
    rcases h0 : G.dist u v with _ | _ | k
    · exact .inl (hG.dist_eq_zero_iff.mp h0)
    · exact .inr (.inl (dist_eq_one_iff_adj.mp h0))
    · obtain ⟨w, h1, h2⟩ := exists_adj_of_dist_succ hG h0
      exact .inr (.inr ⟨w, h1, dist_eq_one_iff_adj.mp (by omega)⟩)
  · rintro (rfl | h | ⟨w, h1, h2⟩)
    · simp
    · rw [dist_eq_one_iff_adj.mpr h]; omega
    · exact dist_le (.cons h1 (.cons h2 .nil))

lemma dist_le_three_cases (hG : G.Connected) {u v : V} (h : G.dist u v ≤ 3) :
    G.dist u v ≤ 2 ∨ ∃ w z, G.Adj u w ∧ G.Adj w z ∧ G.Adj z v := by
  by_cases h2 : G.dist u v ≤ 2
  · exact .inl h2
  obtain ⟨w, h3, h4⟩ := exists_adj_of_dist_succ hG (show G.dist u v = 2 + 1 by omega)
  obtain ⟨z, h5, h6⟩ := exists_adj_of_dist_succ hG (show G.dist w v = 1 + 1 by omega)
  exact .inr ⟨w, z, h3, h5, dist_eq_one_iff_adj.mp h6⟩

end Short

/-! ### The construction -/

/-- Distances `2,3,4` between distinct points. -/
structure IsMet {M : Type} (d : M → M → ℕ) : Prop where
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  vals : ∀ x y, x ≠ y → d x y = 2 ∨ d x y = 3 ∨ d x y = 4

/-- The fixed data: the metric, the number `l` of private slots of each point, the number `n` of
blocks, a graph on ordered index pairs and one distinguished index. -/
structure Data (M : Type) where
  d : M → M → ℕ
  met : IsMet d
  l : ℕ
  n : ℕ
  R : SimpleGraph (Fin n × Fin n)
  i0 : Fin n

namespace Data

variable {M : Type} (D : Data M)

/-- The slots of a copy. The first kind is reserved for meeting the supports of given points, the
second kind is private, and the third kind belongs to pairs of points. -/
abbrev Slot := (M × M) ⊕ (M × Fin D.l) ⊕ (M × M)

/-- The slot `s` belongs to the support of `a`. -/
def Inc (a : M) : D.Slot → Prop
  | .inl p => p.1 = a
  | .inr (.inl p) => p.1 = a
  | .inr (.inr p) => (a = p.1 ∨ a = p.2) ∧ D.d p.1 p.2 ≤ 3

/-- The label of the neighbours of `a` at a slot. In a slot of a pair at distance three the two
points have different labels, and otherwise all points use the same label. -/
def own (a : M) : D.Slot → Option M
  | .inr (.inr p) => if D.d p.1 p.2 = 3 then some a else none
  | _ => none

/-- A choice of a block for every slot, and of two cells in distinct parts of it: the part
`(θ.2 s).1` is left out and `(θ.2 s).2` names a cell in each part. -/
abbrev Choice := (D.Slot ↪ Fin D.n) × (D.Slot → Fin 3 × (Fin 3 → Bool))

variable (t r : ℕ)

/-- Vertices in blocks: an unused one in every cell, `r` additional unused ones in one cell, and
the possible neighbours of points. -/
abbrev Blk := (Fin D.n × Fin 3 × Bool) ⊕ Fin r ⊕ ((D.Choice × Fin t) × D.Slot × Fin 3 × Option M)

/-- The vertices: index pairs in five layers, block vertices, and points of the `t` copies for every
choice. -/
abbrev Vx := (ZMod 5 × Fin D.n × Fin D.n) ⊕ D.Blk t r ⊕ ((D.Choice × Fin t) × M)

variable {t r}

/-- The block containing a block vertex. -/
def ix : D.Blk t r → Fin D.n
  | .inl c => c.1
  | .inr (.inl _) => D.i0
  | .inr (.inr v) => v.1.1.1 v.2.1

/-- The part and the side of the cell containing a block vertex. -/
def cell : D.Blk t r → Fin 3 × Bool
  | .inl c => c.2
  | .inr (.inl _) => (0, false)
  | .inr (.inr v) => (v.2.2.1, (v.1.1.2 v.2.1).2 v.2.2.1)

/-- The five-cycle. -/
def Five (a b : ZMod 5) : Prop := b = a + 1 ∨ a = b + 1

instance (a b : ZMod 5) : Decidable (Five a b) := inferInstanceAs (Decidable (_ ∨ _))

lemma five_symm : ∀ a b, Five a b → Five b a := by decide
lemma five_irrefl : ∀ a, ¬ Five a a := by decide
lemma five_succ : ∀ a, Five a (a + 1) := by decide
lemma five_two : ∀ a b, Five a b ∨ ∃ c, Five a c ∧ Five c b := by decide

/-- The graph on index pairs. -/
def WAdj (w v : ZMod 5 × Fin D.n × Fin D.n) : Prop :=
  Five w.1 v.1 ∨ (w.1 = v.1 ∧ D.R.Adj w.2 v.2)

/-- The index `i` is on the pair `w`. -/
def Touch (w : ZMod 5 × Fin D.n × Fin D.n) (i : Fin D.n) : Prop := w.2.1 = i ∨ w.2.2 = i

/-- Two block vertices are adjacent when they lie in the same block, in the same cell or in
different parts. -/
def BAdj (b c : D.Blk t r) : Prop :=
  b ≠ c ∧ D.ix b = D.ix c ∧ (D.cell b = D.cell c ∨ (D.cell b).1 ≠ (D.cell c).1)

/-- The neighbours of a point. -/
def PAdj (x : (D.Choice × Fin t) × M) (b : D.Blk t r) : Prop :=
  ∃ s q, D.Inc x.2 s ∧ q ≠ (x.1.1.2 s).1 ∧ b = .inr (.inr (x.1, s, q, D.own x.2 s))

/-- Adjacency in the final graph. -/
def adj : D.Vx t r → D.Vx t r → Prop
  | .inl w, .inl v => D.WAdj w v
  | .inl w, .inr (.inl b) => D.Touch w (D.ix b)
  | .inr (.inl b), .inl w => D.Touch w (D.ix b)
  | .inr (.inl b), .inr (.inl c) => D.BAdj b c
  | .inr (.inl b), .inr (.inr x) => D.PAdj x b
  | .inr (.inr x), .inr (.inl b) => D.PAdj x b
  | .inl _, .inr (.inr _) => False
  | .inr (.inr _), .inl _ => False
  | .inr (.inr _), .inr (.inr _) => False

variable (t r)

/-- The final graph. -/
def graph : SimpleGraph (D.Vx t r) where
  Adj := D.adj
  symm := ⟨by
    rintro (w | b | x) (v | c | y) h
    · rcases h with h | ⟨h1, h2⟩
      · exact .inl (five_symm _ _ h)
      · exact .inr ⟨h1.symm, h2.symm⟩
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.imp Eq.symm Ne.symm⟩
    · exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (w | b | x) h
    · rcases h with h | ⟨-, h⟩
      · exact five_irrefl _ h
      · exact D.R.loopless.irrefl _ h
    · exact h.1 rfl
    · exact h⟩

variable {t r}

/-- An index pair as a vertex. -/
abbrev w (w : ZMod 5 × Fin D.n × Fin D.n) : D.Vx t r := .inl w
/-- A block vertex as a vertex. -/
abbrev b (b : D.Blk t r) : D.Vx t r := .inr (.inl b)
/-- A point as a vertex. -/
abbrev p (x : (D.Choice × Fin t) × M) : D.Vx t r := .inr (.inr x)

/-- The support of a point. -/
def Supp (x : (D.Choice × Fin t) × M) (i : Fin D.n) : Prop := ∃ s, D.Inc x.2 s ∧ x.1.1.1 s = i

lemma exists_part : ∀ p q : Fin 3, ∃ r, r ≠ p ∧ r ≠ q := by decide
lemma exists_parts : ∀ p q : Fin 3, ∃ r s, r ≠ p ∧ s ≠ q ∧ r ≠ s := by decide

lemma PAdj.supp {x : (D.Choice × Fin t) × M} {b : D.Blk t r} (h : D.PAdj x b) :
    D.Supp x (D.ix b) := by
  obtain ⟨s, q, h1, -, rfl⟩ := h
  exact ⟨s, h1, rfl⟩

lemma exists_padj (x : (D.Choice × Fin t) × M) : ∃ b : D.Blk t r, D.PAdj x b := by
  obtain ⟨q, hq, -⟩ := exists_part (x.1.1.2 (.inl (x.2, x.2))).1 0
  exact ⟨_, .inl (x.2, x.2), q, rfl, hq, rfl⟩

/-- Any two vertices outside the copies are joined by at most two edges. -/
lemma aux_two (u v : (ZMod 5 × Fin D.n × Fin D.n) ⊕ D.Blk t r) :
    let f : (ZMod 5 × Fin D.n × Fin D.n) ⊕ D.Blk t r → D.Vx t r := Sum.elim D.w D.b
    (D.graph t r).Adj (f u) (f v) ∨ ∃ z, (D.graph t r).Adj (f u) z ∧ (D.graph t r).Adj z (f v) := by
  rcases u with u | b <;> rcases v with v | c
  · rcases five_two u.1 v.1 with h | ⟨z, h1, h2⟩
    · exact .inl (.inl h)
    · exact .inr ⟨D.w (z, u.2), .inl h1, .inl h2⟩
  · exact .inr ⟨D.w (u.1 + 1, D.ix c, D.ix c), .inl (five_succ _), .inl rfl⟩
  · exact .inr ⟨D.w (v.1 + 1, D.ix b, D.ix b), .inl rfl, .inl (five_symm _ _ (five_succ _))⟩
  · exact .inr ⟨D.w (0, D.ix b, D.ix c), .inl rfl, .inr rfl⟩

lemma aux_reachable (u v : (ZMod 5 × Fin D.n × Fin D.n) ⊕ D.Blk t r) :
    (D.graph t r).Reachable (Sum.elim D.w D.b u) (Sum.elim D.w D.b v) := by
  rcases D.aux_two u v with h | ⟨z, h1, h2⟩
  · exact h.reachable
  · exact h1.reachable.trans h2.reachable

theorem connected : (D.graph t r).Connected := by
  have : Nonempty (D.Vx t r) := ⟨D.w (0, D.i0, D.i0)⟩
  have key : ∀ v : D.Vx t r, ∃ u, (D.graph t r).Reachable v (Sum.elim D.w D.b u) := by
    rintro (w | b | x)
    · exact ⟨.inl w, .rfl⟩
    · exact ⟨.inr b, .rfl⟩
    · obtain ⟨b, hb⟩ := D.exists_padj x (r := r)
      exact ⟨.inr b, Adj.reachable hb⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨u', hu⟩ := key u
  obtain ⟨v', hv⟩ := key v
  exact hu.trans ((D.aux_reachable u' v').trans hv.symm)

lemma aux_dist (u v : (ZMod 5 × Fin D.n × Fin D.n) ⊕ D.Blk t r) :
    (D.graph t r).dist (Sum.elim D.w D.b u) (Sum.elim D.w D.b v) ≤ 2 :=
  (dist_le_two_iff D.connected).mpr (.inr (D.aux_two u v))

lemma dist_aux_le (x : (D.Choice × Fin t) × M) (v : (ZMod 5 × Fin D.n × Fin D.n) ⊕ D.Blk t r) :
    (D.graph t r).dist (D.p x) (Sum.elim D.w D.b v) ≤ 3 := by
  obtain ⟨b, hb⟩ := D.exists_padj x (r := r)
  have h1 := D.connected.dist_triangle (u := D.p x) (v := D.b b) (w := Sum.elim D.w D.b v)
  have h2 := D.aux_dist (.inr b) v
  have h3 : (D.graph t r).dist (D.p x) (D.b b) = 1 := dist_eq_one_iff_adj.mpr hb
  simp only [Sum.elim_inr] at h2
  omega

lemma dist_w_le (x : (D.Choice × Fin t) × M) (w) : (D.graph t r).dist (D.p x) (D.w w) ≤ 3 :=
  D.dist_aux_le x (.inl w)

lemma dist_b_le (x : (D.Choice × Fin t) × M) (b) : (D.graph t r).dist (D.p x) (D.b b) ≤ 3 :=
  D.dist_aux_le x (.inr b)

lemma dist_w_two (x : (D.Choice × Fin t) × M) (w) :
    (D.graph t r).dist (D.p x) (D.w w) ≤ 2 → ∃ i, D.Supp x i ∧ D.Touch w i := by
  rw [dist_le_two_iff D.connected]
  rintro (h | h | ⟨v | b | y, h1, h2⟩)
  · cases h
  · exact h.elim
  · exact h1.elim
  · exact ⟨_, PAdj.supp D h1, h2⟩
  · exact h1.elim

lemma dist_b_two (x : (D.Choice × Fin t) × M) (b) :
    (D.graph t r).dist (D.p x) (D.b b) ≤ 2 ↔ D.Supp x (D.ix b) := by
  rw [dist_le_two_iff D.connected]
  constructor
  · rintro (h | h | ⟨v | c | y, h1, h2⟩)
    · cases h
    · exact PAdj.supp D h
    · exact h1.elim
    · exact h2.2.1 ▸ PAdj.supp D h1
    · exact h1.elim
  · rintro ⟨s, h1, h2⟩
    obtain ⟨q, hq1, hq2⟩ := exists_part (x.1.1.2 s).1 (D.cell b).1
    refine .inr (.inr ⟨D.b (.inr (.inr (x.1, s, q, D.own x.2 s))), ⟨s, q, h1, hq1, rfl⟩, ?_, h2,
      .inr hq2⟩)
    rintro rfl
    exact hq2 rfl

lemma dist_p_le (x y : (D.Choice × Fin t) × M) : (D.graph t r).dist (D.p x) (D.p y) ≤ 4 := by
  obtain ⟨b, hb⟩ := D.exists_padj x (r := r)
  have h1 := D.connected.dist_triangle (u := D.p x) (v := D.b b) (w := D.p y)
  have h2 := D.dist_b_le y b
  have h3 : (D.graph t r).dist (D.p x) (D.b b) = 1 := dist_eq_one_iff_adj.mpr hb
  rw [dist_comm] at h2
  omega

/-- Distinct points at distance two belong to the same copy. -/
lemma dist_p_two {x y : (D.Choice × Fin t) × M} (hne : x ≠ y)
    (h : (D.graph t r).dist (D.p x) (D.p y) ≤ 2) : x.1 = y.1 ∧ D.d x.2 y.2 ≤ 2 := by
  rcases (dist_le_two_iff D.connected).mp h with h | h | ⟨v | b | z, h1, h2⟩
  · exact absurd (Sum.inr.inj (Sum.inr.inj h)) hne
  · exact h.elim
  · exact h1.elim
  · obtain ⟨s, q, h3, -, rfl⟩ := h1
    obtain ⟨s', q', h4, -, h5⟩ := h2
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h5
    obtain ⟨h5, rfl, -, h6⟩ := h5
    refine ⟨h5, ?_⟩
    have hne2 : x.2 ≠ y.2 := fun h => hne (Prod.ext h5 h)
    rcases s with s | s | s
    · exact absurd (Eq.trans (Eq.symm h3) h4) hne2
    · exact absurd (Eq.trans (Eq.symm h3) h4) hne2
    · obtain ⟨h3, h3'⟩ := h3
      obtain ⟨h4, -⟩ := h4
      have hn3 : D.d s.1 s.2 ≠ 3 := fun h => by
        simp only [own, h, ite_true, Option.some.injEq] at h6
        exact hne2 h6
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
      · exact absurd (h3.trans h4.symm) hne2
      · rw [h3, h4]; omega
      · rw [h3, h4, D.met.symm]; omega
      · exact absurd (h3.trans h4.symm) hne2
  · exact h1.elim

/-- Points have distance at most three exactly when their supports meet. -/
lemma dist_p_three (x y : (D.Choice × Fin t) × M) :
    (D.graph t r).dist (D.p x) (D.p y) ≤ 3 ↔ ∃ i, D.Supp x i ∧ D.Supp y i := by
  constructor
  · intro h
    rcases dist_le_three_cases D.connected h with h | ⟨v | b | z, v' | b' | z', h1, h2, h3⟩
    · rcases (dist_le_two_iff D.connected).mp h with h | h | ⟨v | b | z, h1, h2⟩
      · obtain rfl := Sum.inr.inj (Sum.inr.inj h)
        obtain ⟨b, hb⟩ := D.exists_padj x (r := r)
        exact ⟨_, PAdj.supp D hb, PAdj.supp D hb⟩
      · exact h.elim
      · exact h1.elim
      · exact ⟨_, PAdj.supp D h1, PAdj.supp D h2⟩
      · exact h1.elim
    · exact h1.elim
    · exact h1.elim
    · exact h1.elim
    · exact h3.elim
    · exact ⟨_, PAdj.supp D h1, h2.2.1 ▸ PAdj.supp D h3⟩
    · exact h3.elim
    · exact h1.elim
    · exact h1.elim
    · exact h1.elim
  · rintro ⟨i, ⟨s, hs, hi⟩, s', hs', hi'⟩
    obtain ⟨q, q', h1, h2, h3⟩ := exists_parts (x.1.1.2 s).1 (y.1.1.2 s').1
    have a1 : (D.graph t r).Adj (D.p x) (D.b (.inr (.inr (x.1, s, q, D.own x.2 s)))) :=
      ⟨s, q, hs, h1, rfl⟩
    have a2 : (D.graph t r).Adj (D.b (.inr (.inr (y.1, s', q', D.own y.2 s')))) (D.p y) :=
      ⟨s', q', hs', h2, rfl⟩
    have a3 : (D.graph t r).Adj (D.b (.inr (.inr (x.1, s, q, D.own x.2 s))))
        (D.b (.inr (.inr (y.1, s', q', D.own y.2 s')))) := by
      refine ⟨fun h => h3 ?_, hi.trans hi'.symm, .inr h3⟩
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact h.2.2.1
    exact dist_le (.cons a1 (.cons a3 (.cons a2 .nil)))

/-- Every copy is isometric. -/
theorem dist_copy (κ : D.Choice × Fin t) (a c : M) :
    (D.graph t r).dist (D.p (κ, a)) (D.p (κ, c)) = D.d a c := by
  by_cases hac : a = c
  · rw [hac, SimpleGraph.dist_self, D.met.self]
  have hne : ((κ, a) : (D.Choice × Fin t) × M) ≠ (κ, c) := fun h => hac (congrArg Prod.snd h)
  have hge : 2 ≤ (D.graph t r).dist (D.p (κ, a)) (D.p (κ, c)) :=
    D.connected.one_lt_dist_of_ne_of_not_adj
      (fun h => hne (Sum.inr.inj (Sum.inr.inj h))) (fun h => h)
  have h4 := D.dist_p_le (r := r) (κ, a) (κ, c)
  have h2 : (D.graph t r).dist (D.p (κ, a)) (D.p (κ, c)) ≤ 2 → D.d a c ≤ 2 :=
    fun h => (D.dist_p_two hne h).2
  have h2' : D.d a c = 2 → (D.graph t r).dist (D.p (κ, a)) (D.p (κ, c)) ≤ 2 := fun h => by
    obtain ⟨q, hq, -⟩ := exists_part (κ.1.2 (.inr (.inr (a, c)))).1 0
    have hown : ∀ e, D.own e (.inr (.inr (a, c))) = none := fun e => by simp [own, h]
    exact (dist_le_two_iff D.connected).mpr (.inr (.inr
      ⟨D.b (.inr (.inr (κ, .inr (.inr (a, c)), q, none))),
        ⟨.inr (.inr (a, c)), q, ⟨.inl rfl, by simp [h]⟩, hq, by rw [hown]⟩,
        ⟨.inr (.inr (a, c)), q, ⟨.inr rfl, by simp [h]⟩, hq, by rw [hown]⟩⟩))
  have h3 : (D.graph t r).dist (D.p (κ, a)) (D.p (κ, c)) ≤ 3 → D.d a c ≤ 3 := fun h => by
    obtain ⟨i, ⟨s, h5, h6⟩, s', h7, h8⟩ := (D.dist_p_three _ _).mp h
    obtain rfl : s = s' := κ.1.1.injective (h6.trans h8.symm)
    rcases s with s | s | s
    · exact absurd (Eq.trans (Eq.symm h5) h7) hac
    · exact absurd (Eq.trans (Eq.symm h5) h7) hac
    · obtain ⟨h5, h5'⟩ := h5
      obtain ⟨h7, -⟩ := h7
      rcases h5 with h5 | h5 <;> rcases h7 with h7 | h7
      · exact absurd (Eq.trans h5 h7.symm) hac
      · change a = _ at h5; change c = _ at h7; rw [h5, h7]; exact h5'
      · change a = _ at h5; change c = _ at h7; rw [h5, h7, D.met.symm]; exact h5'
      · exact absurd (Eq.trans h5 h7.symm) hac
  have h3' : D.d a c ≤ 3 → (D.graph t r).dist (D.p (κ, a)) (D.p (κ, c)) ≤ 3 := fun h =>
    (D.dist_p_three _ _).mpr ⟨κ.1.1 (.inr (.inr (a, c))), ⟨.inr (.inr (a, c)), ⟨.inl rfl, h⟩, rfl⟩,
      ⟨.inr (.inr (a, c)), ⟨.inr rfl, h⟩, rfl⟩⟩
  have := D.met.vals a c hac
  omega

/-- The diameter is at most four. -/
theorem dist_le_four (u v : D.Vx t r) : (D.graph t r).dist u v ≤ 4 := by
  rcases u with u | u | x <;> rcases v with v | v | y
  · exact (D.aux_dist (.inl u) (.inl v)).trans (by omega)
  · exact (D.aux_dist (.inl u) (.inr v)).trans (by omega)
  · rw [dist_comm]; exact (D.dist_w_le y u).trans (by omega)
  · exact (D.aux_dist (.inr u) (.inl v)).trans (by omega)
  · exact (D.aux_dist (.inr u) (.inr v)).trans (by omega)
  · rw [dist_comm]; exact (D.dist_b_le y u).trans (by omega)
  · exact (D.dist_w_le x v).trans (by omega)
  · exact (D.dist_b_le x v).trans (by omega)
  · exact D.dist_p_le x y

end Data

end WeltonKhudairiTuiteTerminalSet
