import Conjectures.GraphicalDistFamily.Core
import Mathlib.Data.Fin.Tuple.Sort

/-! The stars at the first vertex, the graphs of the infinite family, and their
elimination order. -/

namespace GraphicalDistFamily

/-- `R` stars. Star `s` has centre `c s`, leaves `l s k`, and one more leaf, the
common vertex `root`. -/
inductive Star (R L : ℕ) : Type
  | root : Star R L
  | l (s : Fin R) (k : Fin L) : Star R L
  | c (s : Fin R) : Star R L

namespace Star

variable {R L : ℕ}

/-- The vertex type as a sum type. -/
def equivSum (R L : ℕ) : Star R L ≃ Unit ⊕ ((Fin R × Fin L) ⊕ Fin R) where
  toFun
    | root => .inl ()
    | l s k => .inr (.inl (s,k))
    | c s => .inr (.inr s)
  invFun
    | .inl _ => root
    | .inr (.inl p) => l p.1 p.2
    | .inr (.inr s) => c s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _|(_|_) <;> rfl

instance : Fintype (Star R L) := Fintype.ofEquiv _ (equivSum R L).symm

theorem sum_eq {N : Type*} [AddCommMonoid N] (f : Star R L → N) :
    ∑ x, f x = f root + (∑ s, ∑ k, f (l s k) + ∑ s, f (c s)) := by
  rw [← (equivSum R L).symm.sum_comp]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, equivSum]

/-- The vertex order: the common vertex, all other leaves, all centres. -/
def key : Star R L → ℕ ×ₗ (ℕ ×ₗ ℕ)
  | root => toLex (0, toLex (0,0))
  | l s k => toLex (4, toLex (s.val,k.val))
  | c s => toLex (5, toLex (s.val,0))

theorem key_injective : Function.Injective (key : Star R L → _) := by
  intro a b e
  cases a <;> cases b <;> simp [key, Prod.ext_iff, Fin.val_inj] at e ⊢ <;> exact e

noncomputable instance : LinearOrder (Star R L) := LinearOrder.lift' key key_injective

theorem lt_iff (a b : Star R L) : a < b ↔ key a < key b := Iff.rfl

theorem root_le (x : Star R L) : root ≤ x := by
  change key root ≤ key x
  cases x <;> simp [key, Prod.Lex.toLex_le_toLex]

/-- Edges, written from the smaller to the larger vertex. -/
def edge : Star R L → Star R L → Prop
  | root, c _ => True
  | l s _, c s' => s = s'
  | _, _ => False

/-- The union of the stars. -/
def graph (R L : ℕ) : SimpleGraph (Star R L) where
  Adj a b := edge a b ∨ edge b a
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun a e => by cases a <;> simp [edge] at e⟩

end Star

/-- The directions of the edges of one star. The value at `none` belongs to the edge
at the common vertex. -/
abbrev Pattern (L : ℕ) := Option (Fin L) → Bool

/-- The early indegree of a centre. -/
def patternValue {L : ℕ} (p : Pattern L) : ℕ := ∑ o, (p o).toNat

variable {R L : ℕ}

/-- The orientation of the stars given by the directions. -/
def starArc (σ : Fin R → Pattern L) : Star R L → Star R L → Bool
  | .root, .c s => σ s none
  | .c s, .root => !σ s none
  | .l s k, .c s' => decide (s = s') && σ s (some k)
  | .c s', .l s k => decide (s = s') && !σ s (some k)
  | _, _ => false

/-- An explicit rank that increases along every arc. -/
def starRank (σ : Fin R → Pattern L) : Star R L → ℤ
  | .root => 0
  | .c s => if σ s none then 10 else -10
  | .l s k => (if σ s none then 10 else -10) + if σ s (some k) then -1 else 1

theorem good_starArc (σ : Fin R → Pattern L) : Good (Star.graph R L) (starArc σ) := by
  constructor
  · intro a b
    cases a <;> cases b <;> simp [Star.graph, Star.edge, starArc] <;>
      (generalize σ _ (some _) = z; cases z <;> simp +contextual [eq_comm])
  · refine ⟨starRank σ, ?_⟩
    intro a b e
    cases a <;> cases b <;> simp only [starArc, starRank, Bool.false_eq_true, Bool.not_eq_true',
      Bool.and_eq_true, decide_eq_true_eq] at e ⊢
    · simp [e]
    · obtain ⟨rfl,e⟩ := e
      simp [e]
    · simp [e]
    · obtain ⟨rfl,e⟩ := e
      simp [e]

theorem starArc_injective : Function.Injective (starArc : (Fin R → Pattern L) → _) := by
  intro σ σ' e
  have ev : ∀ a b, starArc σ a b = starArc σ' a b := fun a b => by rw [e]
  funext s o
  cases o with
  | none => exact ev .root (.c s)
  | some k => simpa [starArc] using ev (.l s k) (.c s)

theorem starArc_surjective {E : Star R L → Star R L → Bool} (hE : Good (Star.graph R L) E) :
    ∃ σ, starArc σ = E := by
  obtain ⟨o,-⟩ := hE
  have rev : ∀ a b, Star.edge a b → E b a = !E a b := by
    intro a b ab
    obtain ⟨p,q⟩ := o a b
    have := p.mp (Or.inl ab)
    cases h1 : E a b <;> cases h2 : E b a <;> simp_all
  have non : ∀ a b, ¬ Star.edge a b → ¬ Star.edge b a → E a b = false := by
    intro a b n1 n2
    by_contra h
    exact ((o a b).1.mpr (Or.inl (by simpa using h))).elim n1 n2
  refine ⟨fun s k => k.elim (E .root (.c s)) fun k => E (.l s k) (.c s), ?_⟩
  funext a b
  cases a <;> cases b <;> simp only [starArc, Option.elim]
  · exact (non _ _ id id).symm
  · exact (non _ _ id id).symm
  · exact (non _ _ id id).symm
  · exact (non _ _ id id).symm
  · rename_i s k s'
    by_cases e : s = s'
    · subst e; simp
    · simpa [e] using (non _ _ (show ¬ Star.edge (.l s k) (.c s') from e) id).symm
  · exact (rev .root (.c _) trivial).symm
  · rename_i s' s k
    by_cases e : s = s'
    · subst e; simpa using (rev (.l s k) (.c s) rfl).symm
    · simpa [e] using (non _ _ id (show ¬ Star.edge (.l s k) (.c s') from e)).symm
  · exact (non _ _ id id).symm

theorem early_root (σ : Fin R → Pattern L) : earlyValue (starArc σ) .root = 0 := by
  rw [earlyValue, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun x _ h => absurd h.1 (not_lt.mpr (Star.root_le x))

theorem early_l (σ : Fin R → Pattern L) (s : Fin R) (k : Fin L) :
    earlyValue (starArc σ) (.l s k) = 0 := by
  rw [earlyValue_eq_sum, Star.sum_eq]
  simp [Star.lt_iff, Star.key, Prod.Lex.toLex_lt_toLex, starArc]

theorem early_c (σ : Fin R → Pattern L) (s : Fin R) :
    earlyValue (starArc σ) (.c s) = patternValue (σ s) := by
  have inner : ∀ t : Fin R, (∑ k : Fin L, if t = s ∧ σ t (some k) = true then 1 else 0) =
      if t = s then ∑ k : Fin L, (if σ t (some k) = true then 1 else 0) else 0 := by
    intro t
    by_cases e : t = s <;> simp [e]
  rw [earlyValue_eq_sum, Star.sum_eq]
  simp only [Star.lt_iff, Star.key, Prod.Lex.toLex_lt_toLex, starArc, Bool.and_eq_true,
    decide_eq_true_eq]
  simp only [show (0:ℕ) < 5 by norm_num, show (4:ℕ) < 5 by norm_num,
    true_or, true_and, inner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [patternValue, Fintype.sum_option]
  simp [Bool.toNat, Bool.cond_eq_ite]

/-- The positive early indegrees in the stars. -/
def starValues (σ : Fin R → Pattern L) : Finset ℕ :=
  (Finset.univ.image fun s => patternValue (σ s)).erase 0

theorem mem_starValues (σ : Fin R → Pattern L) (k : ℕ) :
    k ∈ starValues σ ↔ k ≠ 0 ∧ ∃ s, patternValue (σ s) = k := by simp [starValues]

theorem values_starArc (σ : Fin R → Pattern L) : positiveValues (starArc σ) = starValues σ := by
  ext k
  rw [mem_positiveValues, mem_starValues]
  refine and_congr_right fun k0 => ⟨?_,?_⟩
  · rintro ⟨x,hx⟩
    cases x with
    | root => rw [early_root] at hx; exact absurd hx.symm k0
    | l s j => rw [early_l] at hx; exact absurd hx.symm k0
    | c s => rw [early_c] at hx; exact ⟨s,hx⟩
  · rintro ⟨s,hx⟩
    exact ⟨.c s, (early_c σ s).trans hx⟩

theorem sum_star {N : Type*} [AddCommMonoid N] (g : Finset ℕ → N) :
    ∑ E ∈ goodSet (Star.graph R L), g (positiveValues E) =
      ∑ σ : Fin R → Pattern L, g (starValues σ) := by
  symm
  refine Finset.sum_nbij starArc ?_ starArc_injective.injOn ?_ ?_
  · intro σ _
    exact (mem_goodSet _ _).mpr (good_starArc σ)
  · intro E hE
    obtain ⟨σ,h⟩ := starArc_surjective ((mem_goodSet _ _).mp hE)
    exact ⟨σ, by simp, h⟩
  · intro σ _
    rw [values_starArc]

/-! ### The graphs of the family -/

/-- The core followed by the other leaves and the centres of the stars. -/
inductive Fam (r : ℕ) (M : Fin r → ℕ) (R L : ℕ) : Type
  | core (x : Core r M) : Fam r M R L
  | l (s : Fin R) (k : Fin L) : Fam r M R L
  | c (s : Fin R) : Fam r M R L

namespace Fam

variable {r : ℕ} {M : Fin r → ℕ}

/-- The vertex type as a sum type. -/
def equivSum (r : ℕ) (M : Fin r → ℕ) (R L : ℕ) :
    Fam r M R L ≃ Core r M ⊕ ((Fin R × Fin L) ⊕ Fin R) where
  toFun
    | core x => .inl x
    | l s k => .inr (.inl (s,k))
    | c s => .inr (.inr s)
  invFun
    | .inl x => core x
    | .inr (.inl p) => l p.1 p.2
    | .inr (.inr s) => c s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _|(_|_) <;> rfl

instance : Fintype (Fam r M R L) := Fintype.ofEquiv _ (equivSum r M R L).symm

/-- The stars inside the graph, with their common vertex at `u`. -/
def ofStar : Star R L → Fam r M R L
  | .root => core .u
  | .l s k => l s k
  | .c s => c s

/-- The vertex order: the core, then the other leaves, then the centres. -/
def key : Fam r M R L → ℕ ×ₗ (ℕ ×ₗ ℕ)
  | core x => x.key
  | l s k => toLex (4, toLex (s.val,k.val))
  | c s => toLex (5, toLex (s.val,0))

theorem key_ofStar (x : Star R L) : key (ofStar x : Fam r M R L) = x.key := by
  cases x <;> rfl

theorem key_injective : Function.Injective (key : Fam r M R L → _) := by
  intro a b e
  cases a <;> cases b
  · exact congrArg core (Core.key_injective e)
  · rename_i x _ _; cases x <;> simp [key, Core.key] at e
  · rename_i x _; cases x <;> simp [key, Core.key] at e
  · rename_i x; cases x <;> simp [key, Core.key] at e
  · simp [key, Fin.val_inj] at e ⊢; exact e
  · simp [key] at e
  · rename_i x; cases x <;> simp [key, Core.key] at e
  · simp [key] at e
  · simp [key, Fin.val_inj] at e ⊢; exact e

noncomputable instance : LinearOrder (Fam r M R L) := LinearOrder.lift' key key_injective

/-- Edges, written from the smaller to the larger vertex. -/
def edge : Fam r M R L → Fam r M R L → Prop
  | core x, core y => Core.edge x y
  | core .u, c _ => True
  | l s _, c s' => s = s'
  | _, _ => False

/-- The glued graph. -/
def graph (r : ℕ) (M : Fin r → ℕ) (R L : ℕ) : SimpleGraph (Fam r M R L) where
  Adj a b := edge a b ∨ edge b a
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun a e => by
    cases a
    · exact (Core.graph r M).loopless.irrefl _ e
    · simp [edge] at e
    · simp [edge] at e⟩

theorem isWedge : IsWedge (graph r M R L) (Core.graph r M) (Star.graph R L) core ofStar
    .u .root where
  mono₁ _ _ h := h
  mono₂ a b h := by
    change key (ofStar a) < key (ofStar b)
    rw [key_ofStar, key_ofStar]; exact h
  least₁ := Core.u_le
  least₂ := Star.root_le
  root := rfl
  meet a b e := by
    cases b <;> simp [ofStar] at e ⊢
    exact e
  cover x := by
    cases x with
    | core x => exact Or.inl ⟨x,rfl⟩
    | l s k => exact Or.inr ⟨.l s k,rfl⟩
    | c s => exact Or.inr ⟨.c s,rfl⟩
  adj₁ _ _ := Iff.rfl
  adj₂ a b := by
    cases a <;> cases b <;> simp [graph, Star.graph, ofStar, edge, Star.edge, Core.edge]
  cross a b e := by
    cases a <;> cases b <;> simp [graph, ofStar, edge, Core.edge] at e ⊢

/-- The elimination position: leaves, centres, pages, hubs, `v`, `u`. -/
def position : Fam r M R L → ℕ
  | l _ _ => 0
  | c _ => 1
  | core (.y _ _) => 2
  | core (.h _) => 3
  | core .v => 4
  | core .u => 5

theorem position_ne (a b : Fam r M R L) (h : (graph r M R L).Adj a b) :
    position a ≠ position b := by
  rcases a with (_|_|_|_)|_|_ <;> rcases b with (_|_|_|_)|_|_ <;>
    simp [graph, edge, Core.edge, position] at h ⊢

/-- The later neighbours of a vertex are at most two adjacent vertices. -/
theorem later (x : Fam r M R L) : ∃ a b, (∀ y, (graph r M R L).Adj x y →
    position x < position y → y = a ∨ y = b) ∧ (a = b ∨ (graph r M R L).Adj a b) := by
  rcases x with (_|_|⟨i,j⟩|i)|⟨s,k⟩|s
  · refine ⟨core .u, core .u, ?_, Or.inl rfl⟩
    rintro ((_|_|_|_)|_|_) <;> simp [graph, edge, Core.edge, position]
  · refine ⟨core .u, core .u, ?_, Or.inl rfl⟩
    rintro ((_|_|_|_)|_|_) <;> simp [graph, edge, Core.edge, position]
  · refine ⟨core .u, core (.h i), ?_, Or.inr (Or.inl trivial)⟩
    rintro ((_|_|_|_)|_|_) <;> simp +contextual [graph, edge, Core.edge, position]
  · refine ⟨core .u, core .v, ?_, Or.inr (Or.inl trivial)⟩
    rintro ((_|_|_|_)|_|_) <;> simp [graph, edge, Core.edge, position]
  · refine ⟨c s, c s, ?_, Or.inl rfl⟩
    rintro ((_|_|_|_)|_|_) <;> simp +contextual [graph, edge, position]
  · refine ⟨core .u, core .u, ?_, Or.inl rfl⟩
    rintro ((_|_|_|_)|_|_) <;> simp [graph, edge, position]

theorem connected : (graph r M R L).Connected := by
  have base : ∀ x, (graph r M R L).Reachable (core .u) x := by
    have hc : ∀ s, (graph r M R L).Reachable (core .u) (c s) := fun s =>
      SimpleGraph.Adj.reachable (Or.inl trivial)
    rintro ((_|_|⟨i,j⟩|i)|⟨s,k⟩|s)
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (Or.inl trivial)
    · exact SimpleGraph.Adj.reachable (Or.inl trivial)
    · exact SimpleGraph.Adj.reachable (Or.inl trivial)
    · exact (hc s).trans (SimpleGraph.Adj.reachable (Or.inr rfl))
    · exact hc s
  have : Nonempty (Fam r M R L) := ⟨core .u⟩
  exact ⟨fun x y => (base x).symm.trans (base y)⟩

end Fam

/-- An elimination position that separates adjacent vertices gives a permutation. -/
theorem chordal_of_position {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → ℕ)
    (ne : ∀ a b, G.Adj a b → p a ≠ p b)
    (later : ∀ x, ∃ a b, (∀ y, G.Adj x y → p x < p y → y = a ∨ y = b) ∧ (a = b ∨ G.Adj a b))
    (tri : ∃ u v w : Fin n, G.Adj u v ∧ G.Adj v w ∧ G.Adj w u) : ChordalWidthTwo G := by
  refine ⟨⟨(Tuple.sort p).symm, fun x => ?_⟩, tri⟩
  have lt : ∀ y, G.Adj x y → (Tuple.sort p).symm x < (Tuple.sort p).symm y → p x < p y := by
    intro y a h
    have := Tuple.monotone_sort p h.le
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    exact lt_of_le_of_ne this (ne x y a)
  obtain ⟨a,b,hab,adj⟩ := later x
  constructor
  · have sub : {u | G.Adj x u ∧ (Tuple.sort p).symm x < (Tuple.sort p).symm u} ⊆
        ({a,b} : Set (Fin n)) := fun y hy => hab y hy.1 (lt y hy.1 hy.2)
    exact (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans (by simp))
  · intro u w xu xw hu hw uw
    rcases hab u xu (lt u xu hu) with rfl | rfl <;> rcases hab w xw (lt w xw hw) with rfl | rfl
    · exact absurd rfl uw
    · exact adj.resolve_left uw
    · exact (adj.resolve_left (Ne.symm uw)).symm
    · exact absurd rfl uw

/-- The number of vertices. -/
def order (r : ℕ) (M : Fin r → ℕ) (R L : ℕ) : ℕ := Fintype.card (Fam r M R L)

/-- The increasing enumeration of the vertices. -/
noncomputable def enum (r : ℕ) (M : Fin r → ℕ) (R L : ℕ) :
    Fin (order r M R L) ≃o Fam r M R L := Fintype.orderIsoFinOfCardEq _ rfl

/-- The graph of the family on an initial segment of the natural numbers. -/
noncomputable def familyGraph (r : ℕ) (M : Fin r → ℕ) (R L : ℕ) : SimpleGraph (Fin (order r M R L)) :=
  (Fam.graph r M R L).comap (enum r M R L)

variable {r : ℕ} {M : Fin r → ℕ}

theorem familyGraph_connected : (familyGraph r M R L).Connected :=
  (SimpleGraph.Iso.comap (enum r M R L).toEquiv (Fam.graph r M R L)).connected_iff.mpr
    Fam.connected

theorem familyGraph_chordal (hr : 0 < r) : ChordalWidthTwo (familyGraph r M R L) := by
  refine chordal_of_position _ (fun x => (enum r M R L x).position)
    (fun a b h => Fam.position_ne _ _ h) (fun x => ?_) ?_
  · obtain ⟨a,b,h,e⟩ := Fam.later (enum r M R L x)
    refine ⟨(enum r M R L).symm a, (enum r M R L).symm b, fun y hy lt => ?_, ?_⟩
    · rw [(enum r M R L).eq_symm_apply, (enum r M R L).eq_symm_apply]
      exact h _ hy lt
    · rcases e with e | e
      · exact Or.inl (by rw [e])
      · refine Or.inr ?_
        simpa [familyGraph] using e
  · refine ⟨(enum r M R L).symm (.core .u), (enum r M R L).symm (.core .v),
      (enum r M R L).symm (.core (.h ⟨0,hr⟩)), ?_, ?_, ?_⟩ <;>
      simp [familyGraph, Fam.graph, Fam.edge, Core.edge]

theorem familyGraph_isWedge : IsWedge (familyGraph r M R L) (Core.graph r M) (Star.graph R L)
    (fun x => (enum r M R L).symm (.core x)) (fun x => (enum r M R L).symm (Fam.ofStar x))
    .u .root where
  mono₁ _ _ h := (enum r M R L).symm.strictMono (Fam.isWedge.mono₁ h)
  mono₂ _ _ h := (enum r M R L).symm.strictMono (Fam.isWedge.mono₂ h)
  least₁ := Core.u_le
  least₂ := Star.root_le
  root := rfl
  meet a b e := Fam.isWedge.meet a b ((enum r M R L).symm.injective e)
  cover x := by
    rcases Fam.isWedge.cover (enum r M R L x) with ⟨a,h⟩ | ⟨a,h⟩
    · exact Or.inl ⟨a, by rw [h]; simp⟩
    · exact Or.inr ⟨a, by rw [h]; simp⟩
  adj₁ a b := by simpa [familyGraph] using Fam.isWedge.adj₁ a b
  adj₂ a b := by simpa [familyGraph] using Fam.isWedge.adj₂ a b
  cross a b e := Fam.isWedge.cross a b (by simpa [familyGraph] using e)

/-- The orientation sum of a graph of the family over independent choices. -/
theorem dist_familyGraph : distPolynomial (familyGraph r M R L) =
    ∑ ω : CoreData r M, ∑ σ : Fin R → Pattern L,
      Polynomial.X^(coreValues ω ∪ starValues σ).card := by
  rw [distPolynomial_eq, sum_wedge familyGraph_isWedge (fun S => Polynomial.X^S.card)]
  rw [sum_core (fun S => ∑ E₂ ∈ goodSet (Star.graph R L),
    (Polynomial.X^(S ∪ positiveValues E₂).card : Polynomial ℂ))]
  exact Finset.sum_congr rfl fun ω _ =>
    sum_star (fun S => (Polynomial.X^(coreValues ω ∪ S).card : Polynomial ℂ))

end GraphicalDistFamily
