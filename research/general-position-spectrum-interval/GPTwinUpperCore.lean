import GPPairUpper

/-!
# Replacing one vertex of a transitive set by a clique of true twins

Use a prescribed tournament inside the clique. Direct the boundary of the
enlarged set outwards. A walk ending in the set stays in it and either
stays inside the clique or projects to an arc after contraction, unless
it has length zero.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U D E : Arcs V} {X T R : Finset V} {a b r : V}

/-- Walks between vertices of X can be realized at the same length
inside X. This condition suffices to bound selections in X. -/
def TwinInternal (D : Arcs V) (X : Finset V) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ n, Walk D n a b → Walk (restricted D X) n a b

/-- General position in the ambient orientation restricts to X. -/
theorem TwinInternal.bound [DecidableEq V] (internal : TwinInternal D X)
    {S : Finset V} (g : General D S) : (S ∩ X).card ≤ scoreOn D X := by
  apply scoreOn_bound _ _ _ inter_subset_right
  rintro a ha b hb c hc ab bc ac ⟨i, j, p, q, shortest⟩
  exact g a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 c (mem_inter.mp hc).1 ab bc ac
    ⟨i, j, lift_walk (fun _ _ e => e.1) p, lift_walk (fun _ _ e => e.1) q,
      fun k hk w => shortest k hk (internal a (mem_inter.mp ha).2 c (mem_inter.mp hc).2 k w)⟩

variable [DecidableEq V]

private def contract (X : Finset V) (r a : V) := if a ∈ X then r else a

private structure Expansion (D E : Arcs V) (T X : Finset V) (r : V) : Prop where
  hr : r ∈ T
  tr : TransitiveOn D T
  closed : ∀ a b, b ∈ T ∪ X → E a b → a ∈ T ∪ X
  project : ∀ a ∈ T ∪ X, ∀ b ∈ T ∪ X, E a b →
    a ∈ X ∧ b ∈ X ∨ D (contract X r a) (contract X r b)
  lift : ∀ a ∈ T ∪ X, ∀ b ∈ T ∪ X, D (contract X r a) (contract X r b) → E a b

private theorem Expansion.inside (ex : Expansion D E T X r) (h : a ∈ T ∪ X) :
    contract X r a ∈ T := by
  unfold contract
  split
  · exact ex.hr
  · exact (mem_union.mp h).resolve_right ‹a ∉ X›

private theorem same_point (ha : a ∈ X) (hb : b ∈ X) : contract X r a = contract X r b := by
  simp [contract, ha, hb]

/-- After deleting steps inside the clique, transitivity compresses
the remaining walk to one arc. -/
private theorem Expansion.walk (ex : Expansion D E T X r) {n : ℕ}
    (hb : b ∈ T ∪ X) (w : Walk E n a b) :
    a ∈ T ∪ X ∧ ((a = b ∧ n = 0) ∨ (a ∈ X ∧ b ∈ X ∧ Walk (restricted E X) n a b) ∨
      D (contract X r a) (contract X r b)) := by
  induction n generalizing a with
  | zero =>
    obtain rfl : a = b := w
    exact ⟨hb, .inl ⟨rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨c, ac, tail⟩ := w
    obtain ⟨hc, info⟩ := ih tail
    have ha := ex.closed _ _ hc ac
    refine ⟨ha, .inr ?_⟩
    rcases ex.project _ ha _ hc ac with ⟨ax, cx⟩ | edge
    · rcases info with ⟨h, zero⟩ | ⟨_, bx, walk⟩ | cb
      · subst n
        exact .inl ⟨ax, h ▸ cx, c, ⟨ac, ax, cx⟩, h⟩
      · exact .inl ⟨ax, bx, c, ⟨ac, ax, cx⟩, walk⟩
      · exact .inr (by rw [same_point ax cx]; exact cb)
    right
    rcases info with ⟨rfl, _⟩ | ⟨cx, bx, _⟩ | cb
    · exact edge
    · rw [same_point bx cx]
      exact edge
    exact ex.tr _ (ex.inside ha) _ (ex.inside hc) _ (ex.inside hb) edge cb

private theorem Expansion.internal (ex : Expansion D E T X r) (o : Orients U D) :
    TwinInternal E X := by
  intro a ax b bx n w
  have impossible (edge : D (contract X r a) (contract X r b)) : False := by
    rw [same_point ax bx] at edge
    exact (o _ _).2.1 edge edge
  rcases (ex.walk (mem_union_right _ bx) w).2 with ⟨h, rfl⟩ | ⟨_, _, walk⟩ | edge
  · exact h
  · exact walk
  exact (impossible edge).elim

/-- A selection inside X can coexist with all of the outside vertices
of the transitive set. Any offending triple must lie wholly in X. -/
private theorem Expansion.general (ex : Expansion D E T X r)
    (sub : R ⊆ X) (g : General (restricted E X) R) : General E ((T \ X) ∪ R) := by
  have part : (T \ X) ∪ R ⊆ T ∪ X := union_subset_union sdiff_subset sub
  have inside {u : V} (hu : u ∈ (T \ X) ∪ R) (ux : u ∈ X) : u ∈ R :=
    (mem_union.mp hu).resolve_left fun h => (mem_sdiff.mp h).2 ux
  rintro a ha b hb c hc ab bc ac ⟨i, j, p, q, shortest⟩
  have direct (edge : D (contract X r a) (contract X r c)) : False := by
    have ip : 0 < i := Nat.pos_of_ne_zero fun h => by subst i; exact ab p
    have jp : 0 < j := Nat.pos_of_ne_zero fun h => by subst j; exact bc q
    exact shortest 1 (by omega) ⟨c, ex.lift _ (part ha) _ (part hc) edge, rfl⟩
  have first := (ex.walk (part hb) p).2.resolve_left fun h => ab h.1
  have second := (ex.walk (part hc) q).2.resolve_left fun h => bc h.1
  rcases first with ⟨ax, bx, left⟩ | arc
  · rcases second with ⟨_, cx, right⟩ | edge
    · exact g a (inside ha ax) b (inside hb bx) c (inside hc cx) ab bc ac
        ⟨i, j, left, right, fun k hk w => shortest k hk (lift_walk (fun _ _ e => e.1) w)⟩
    exact direct (by rw [same_point ax bx]; exact edge)
  rcases second with ⟨bx, cx, _⟩ | edge
  · exact direct (by rw [same_point cx bx]; exact arc)
  exact direct (ex.tr _ (ex.inside (part ha)) _ (ex.inside (part hb)) _ (ex.inside (part hc)) arc edge)

/-- Keep the representative's incidences within T and replace its
fiber by an arbitrary tournament. -/
private theorem expand (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (cl : Clique U X)
    (hom : ∀ a ∈ X, ∀ b ∈ X, ∀ y, y ∉ X → (U a y ↔ U b y))
    (o : Orients U D) (tr : TransitiveOn D T) (hr : r ∈ T) (rx : r ∈ X)
    (F : Arcs ↥X) (tourn : Orients (fun a b => a ≠ b) F) :
    ∃ E, Orients U E ∧ Expansion D E T X r ∧ scoreOn E X = score F := by
  let B := T ∪ X
  let E : Arcs V := fun a b =>
    if h : a ∈ X ∧ b ∈ X then F ⟨a, h.1⟩ ⟨b, h.2⟩
    else if a ∈ B then
      if b ∈ B then D (contract X r a) (contract X r b) else U a b
    else b ∉ B ∧ D a b
  have eq (a b : V) (h : ¬(a ∈ X ∧ b ∈ X)) : U a b ↔ U (contract X r a) (contract X r b) := by
    by_cases ax : a ∈ X
    · have bx : b ∉ X := fun k => h ⟨ax, k⟩
      simpa only [contract, ite_eq_left ax, ite_eq_right bx] using hom a ax r rx b bx
    by_cases bx : b ∈ X
    · simp only [contract, ite_eq_right ax, ite_eq_left bx]
      exact (sym a b).trans ((hom b bx r rx a ax).trans (sym r a))
    simp [contract, ax, bx]
  have oe : Orients U E := by
    intro a b
    by_cases h : a ∈ X ∧ b ∈ X
    · have edge : U a b ↔ (⟨a, h.1⟩ : ↥X) ≠ ⟨b, h.2⟩ := by
        simp only [ne_eq, Subtype.ext_iff]
        exact ⟨fun d e => loopless b (e ▸ d), cl _ h.1 _ h.2⟩
      simp only [E, dite_eq_left h, dite_eq_left h.symm, edge]
      exact tourn _ _
    have k : ¬(b ∈ X ∧ a ∈ X) := fun h' => h h'.symm
    simp only [E, dite_eq_right h, dite_eq_right k]
    by_cases ha : a ∈ B
    · by_cases hb : b ∈ B
      · simp only [ite_eq_left ha, ite_eq_left hb, eq _ _ h]
        exact o _ _
      simp [ha, hb]
    by_cases hb : b ∈ B
    · simp [ha, hb, sym a b]
    simp [ha, hb]
    exact o _ _
  refine ⟨E, oe, ⟨hr, tr, ?_, ?_, ?_⟩, scoreOn_subtype (fun a b => ?_)⟩
  · intro a b hb edge
    change b ∈ B at hb
    by_contra ha
    have ax : a ∉ X := fun h => ha (mem_union_right _ h)
    change a ∉ B at ha
    simp [E, ax, ha, hb] at edge
  · intro a ha b hb edge
    by_cases h : a ∈ X ∧ b ∈ X
    · exact .inl h
    right
    simpa only [E, B, dite_eq_right h, ite_eq_left ha, ite_eq_left hb] using edge
  · intro a ha b hb edge
    have h : ¬(a ∈ X ∧ b ∈ X) := by
      rintro ⟨ax, bx⟩
      rw [same_point ax bx] at edge
      exact (o _ _).2.1 edge edge
    simpa only [E, B, dite_eq_right h, ite_eq_left ha, ite_eq_left hb] using edge
  simp only [E, dite_eq_left (And.intro a.2 b.2)]

variable [Fintype V]

/-- Choose the internal score freely, keeping the outside part of T
and a maximum selection in X simultaneously in general position. -/
theorem twin_expand (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cl : Clique U X) (hom : ∀ a ∈ X, ∀ b ∈ X, ∀ y, y ∉ X → (U a y ↔ U b y))
    (o : Orients U D) (tr : TransitiveOn D T) (meet : (T ∩ X).Nonempty)
    (s : ℕ) (lo : 2 ≤ s) (hi : s ≤ X.card) :
    ∃ E, Orients U E ∧ TwinInternal E X ∧ scoreOn E X = s ∧ (T \ X).card + s ≤ score E := by
  obtain ⟨r, hr⟩ := meet
  obtain ⟨F, tourn, size⟩ := complete_score (V := ↥X) s lo (by rwa [Fintype.card_coe])
  obtain ⟨E, oe, ex, exactScore⟩ := expand sym loopless cl hom o tr
    (mem_inter.mp hr).1 (mem_inter.mp hr).2 F tourn
  obtain ⟨R, sub, g, count⟩ := scoreOn_max E X
  refine ⟨E, oe, ex.internal o, exactScore.trans size, ?_⟩
  have bound := score_bound E _ (ex.general sub g)
  have dis : Disjoint (T \ X) R := sdiff_disjoint.mono_right sub
  rwa [card_union_of_disjoint dis, count, exactScore, size] at bound

end GPInterval.Rank.Pair
