import Conjectures.GyarfasNearlyBipartite.Basic
import Conjectures.GyarfasNearlyBipartite.Noncrossing
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# A nearly bipartite graph that needs five deletions

The graph is the five-by-five grid with each of its forty edges subdivided once, together with the
five edges joining the top row to the bottom row in reversed order. The `65` vertices are placed on
a nine-by-nine board: a grid vertex `(y, x)` is at `(2 y, 2 x)`, and the vertex subdividing an edge
is at the midpoint of that edge.
-/

namespace GyarfasNearlyBipartite

open SimpleGraph Finset

/-- The positions on the nine-by-nine board that do not have two odd coordinates. -/
abbrev SharpVertex : Type :=
  {p : Fin 9 × Fin 9 // ¬(p.1.val % 2 = 1 ∧ p.2.val % 2 = 1)}

/-- Two positions of the board at distance one. -/
def boardStep (p q : SharpVertex) : Prop :=
  (p.1.1 = q.1.1 ∧ (p.1.2.val + 1 = q.1.2.val ∨ q.1.2.val + 1 = p.1.2.val)) ∨
  (p.1.2 = q.1.2 ∧ (p.1.1.val + 1 = q.1.1.val ∨ q.1.1.val + 1 = p.1.1.val))

instance (p q : SharpVertex) : Decidable (boardStep p q) := by unfold boardStep; infer_instance

/-- A grid vertex of the top row and the grid vertex of the bottom row in the reversed column. -/
def seamStep (p q : SharpVertex) : Prop :=
  p.1.1.val = 0 ∧ q.1.1.val = 8 ∧ p.1.2.val % 2 = 0 ∧ p.1.2.val + q.1.2.val = 8

instance (p q : SharpVertex) : Decidable (seamStep p q) := by unfold seamStep; infer_instance

/-- The sharpness example on `65` vertices. -/
def sharpGraph : SimpleGraph SharpVertex where
  Adj p q := boardStep p q ∨ seamStep p q ∨ seamStep q p
  symm := ⟨fun p q h => by
    rcases h with h | h | h
    · left
      unfold boardStep at *
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun p h => by
    rcases h with h | h | h
    · unfold boardStep at h; omega
    · unfold seamStep at h; omega
    · unfold seamStep at h; omega⟩

instance : DecidableRel sharpGraph.Adj := fun p q => by
  change Decidable (boardStep p q ∨ seamStep p q ∨ seamStep q p); infer_instance

theorem card_sharpVertex : Fintype.card SharpVertex = 65 := by decide +kernel

/-- It has the eighty halves of subdivided grid edges and the five reversing edges. -/
theorem card_sharpGraph_edges :
    (univ.filter fun e : SharpVertex × SharpVertex => sharpGraph.Adj e.1 e.2).card = 2 * 85 := by
  decide +kernel

/-! ### Five deletions suffice -/

theorem sharpGraph_deletableTo_five : DeletableTo sharpGraph 5 := by
  refine ⟨univ.filter fun p => p.1.1.val = 0 ∧ p.1.2.val % 2 = 0, by decide +kernel, ?_⟩
  rw [bipartiteOff_iff]
  refine ⟨fun p => ((p.1.1.val + p.1.2.val : ℕ) : ZMod 2), ?_⟩
  have key : ∀ m n : ℕ, (m + 1 = n ∨ n + 1 = m) → (m : ZMod 2) ≠ n := by
    intro m n h e
    rw [ZMod.natCast_eq_natCast_iff'] at e
    omega
  intro u v hu hv huv
  simp only [mem_filter, mem_univ, true_and] at hu hv
  refine key _ _ ?_
  rcases huv with h | h | h
  · unfold boardStep at h; omega
  · unfold seamStep at h; omega
  · unfold seamStep at h; omega

/-! ### Four deletions do not suffice -/

/-- The position of row `a` and column `b`, where not both are odd. -/
def pos (a b : ℕ) (ha : a < 9) (hb : b < 9) (h : ¬(a % 2 = 1 ∧ b % 2 = 1)) : SharpVertex :=
  ⟨(⟨a, ha⟩, ⟨b, hb⟩), h⟩

theorem exists_disjoint_of_card {α : Type*} [DecidableEq α] (D : Finset α) (k : ℕ)
    (hD : D.card < k) (F : Fin k → α → Prop) (hF : ∀ i j x, F i x → F j x → i = j) :
    ∃ i, ∀ x ∈ D, ¬F i x := by
  classical
  by_contra hcon
  push Not at hcon
  choose f hf1 hf2 using hcon
  have hinj : Function.Injective f := fun i j h => hF i j (f i) (hf2 i) (h ▸ hf2 j)
  have := Finset.card_le_card (s := univ.image f) (t := D) (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact hf1 i)
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this
  omega

theorem sharpGraph_not_deletableTo_four : ¬DeletableTo sharpGraph 4 := by
  rintro ⟨D, hD, hbip⟩
  rw [bipartiteOff_iff] at hbip
  obtain ⟨c, hc⟩ := hbip
  obtain ⟨r, hr⟩ := exists_disjoint_of_card D 5 (by omega)
    (fun r p => p.1.1.val = 2 * r.val) (fun i j x h1 h2 => Fin.ext (by omega))
  obtain ⟨j, hj⟩ := exists_disjoint_of_card D 5 (by omega)
    (fun j p => (p.1.1.val < 2 * r.val ∧ p.1.2.val = 2 * j.val) ∨
      (2 * r.val < p.1.1.val ∧ p.1.2.val = 8 - 2 * j.val))
    (fun i j x h1 h2 => Fin.ext (by omega))
  -- The colouring corrected by the parity of the position is constant along steps of the board.
  let c' : SharpVertex → ZMod 2 := fun p => c p + ((p.1.1.val + p.1.2.val : ℕ) : ZMod 2)
  have hne : ∀ a b : ZMod 2, a ≠ b → a + 1 = b := by decide
  have hstep : ∀ p q : SharpVertex, p ∉ D → q ∉ D →
      (p.1.1.val + p.1.2.val) + 1 = q.1.1.val + q.1.2.val → sharpGraph.Adj p q →
      c' p = c' q := by
    intro p q hp hq hpq h
    simp only [c']
    rw [← hpq, Nat.cast_succ, ← hne _ _ (hc p q hp hq h)]
    have : ∀ x y : ZMod 2, x + y = x + 1 + (y + 1) := by decide
    exact this _ _
  have hrow : ∀ b (hb : b < 9), c' (pos (2 * r.val) b (by omega) hb (by omega)) =
      c' (pos (2 * r.val) 0 (by omega) (by omega) (by omega)) := by
    intro b
    induction b with
    | zero => intro _; rfl
    | succ b ih =>
      intro hb
      rw [← ih (by omega)]
      refine (hstep _ _ (fun h => hr _ h rfl) (fun h => hr _ h rfl) ?_ ?_).symm
      · simp only [pos]; omega
      · exact Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)
  have hup : ∀ a (ha : a ≤ 2 * r.val),
      c' (pos a (2 * j.val) (by omega) (by omega) (by omega)) =
      c' (pos 0 (2 * j.val) (by omega) (by omega) (by omega)) := by
    have hoff : ∀ a (ha : a ≤ 2 * r.val),
        pos a (2 * j.val) (by omega) (by omega) (by omega) ∉ D := by
      intro a ha h
      rcases ha.eq_or_lt with h' | h'
      · exact hr _ h h'
      · exact hj _ h (Or.inl ⟨h', rfl⟩)
    intro a
    induction a with
    | zero => intro _; rfl
    | succ a ih =>
      intro ha
      rw [← ih (by omega)]
      refine (hstep _ _ (hoff a (by omega)) (hoff _ ha) ?_ ?_).symm
      · simp only [pos]; omega
      · exact Or.inl (Or.inr ⟨rfl, Or.inl rfl⟩)
  have hoff : ∀ a (ha : a < 9), 2 * r.val ≤ a →
      pos a (8 - 2 * j.val) ha (by omega) (by omega) ∉ D := by
    intro a ha har h
    rcases har.eq_or_lt with h' | h'
    · exact hr _ h h'.symm
    · exact hj _ h (Or.inr ⟨h', rfl⟩)
  have hdown : ∀ k (hk : 2 * r.val + k < 9),
      c' (pos (2 * r.val + k) (8 - 2 * j.val) hk (by omega) (by omega)) =
      c' (pos (2 * r.val) (8 - 2 * j.val) (by omega) (by omega) (by omega)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega)]
      refine (hstep _ _ (hoff _ _ (by omega)) (hoff _ hk (by omega)) ?_ ?_).symm
      · simp only [pos]; omega
      · exact Or.inl (Or.inr ⟨rfl, Or.inl (by simp only [pos]; omega)⟩)
  have h8 : c' (pos 8 (8 - 2 * j.val) (by omega) (by omega) (by omega)) =
      c' (pos (2 * r.val) (8 - 2 * j.val) (by omega) (by omega) (by omega)) := by
    have h := hdown (8 - 2 * r.val) (by omega)
    have e : pos (2 * r.val + (8 - 2 * r.val)) (8 - 2 * j.val) (by omega) (by omega) (by omega) =
        pos 8 (8 - 2 * j.val) (by omega) (by omega) (by omega) :=
      Subtype.ext (Prod.ext (Fin.ext (by simp only [pos]; omega)) rfl)
    rwa [e] at h
  have h0 : pos 0 (2 * j.val) (by omega) (by omega) (by omega) ∉ D := by
    intro h
    rcases Nat.eq_zero_or_pos r.val with h' | h'
    · exact hr _ h (by simp [pos, h'])
    · exact hj _ h (Or.inl ⟨by simp only [pos]; omega, rfl⟩)
  have hseam := hc _ _ h0 (hoff 8 (by omega) (by omega))
    (Or.inr (Or.inl ⟨rfl, rfl, by simp only [pos]; omega, by simp only [pos]; omega⟩))
  have e1 := (hup (2 * r.val) le_rfl).symm.trans ((hrow _ _).trans (hrow (8 - 2 * j.val)
    (by omega)).symm) |>.trans h8.symm
  have e2 : ∀ n : ℕ, ((2 * n : ℕ) : ZMod 2) = 0 := by
    intro n; rw [Nat.cast_mul]; exact zero_mul _
  have p1 : ((0 + 2 * j.val : ℕ) : ZMod 2) = 0 := by rw [zero_add]; exact e2 _
  have p2 : ((8 + (8 - 2 * j.val) : ℕ) : ZMod 2) = 0 := by
    rw [show 8 + (8 - 2 * j.val) = 2 * (8 - j.val) by omega]; exact e2 _
  simp only [c', pos] at e1
  rw [p1, p2, add_zero, add_zero] at e1
  exact hseam e1

/-! ### The graph is nearly bipartite -/

/-- The position of a grid vertex. -/
def orig (v : Fin 5 × Fin 5) : SharpVertex :=
  ⟨(⟨2 * v.1.val, by omega⟩, ⟨2 * v.2.val, by omega⟩), by dsimp only; omega⟩

/-- The midpoint of two grid vertices, for adjacent vertices the vertex subdividing the edge. For
other pairs the value is irrelevant. -/
def mid (u v : Fin 5 × Fin 5) : SharpVertex :=
  if h : ¬((u.1.val + v.1.val) % 2 = 1 ∧ (u.2.val + v.2.val) % 2 = 1) then
    ⟨(⟨u.1.val + v.1.val, by omega⟩, ⟨u.2.val + v.2.val, by omega⟩), h⟩ else orig u

theorem mid_comm : ∀ u v, gridStep u v = true → mid u v = mid v u := by decide +kernel

theorem gridStep_symm : ∀ u v, gridStep u v = true → gridStep v u = true := by decide +kernel

theorem orig_injective : Function.Injective orig := by
  have : ∀ u v, orig u = orig v → u = v := by decide +kernel
  exact this

theorem orig_ne_mid : ∀ u v w, gridStep u v = true → mid u v ≠ orig w := by decide +kernel

theorem orig_or_mid : ∀ p : SharpVertex, (∃ v, orig v = p) ∨ ∃ u v, gridStep u v = true ∧
    mid u v = p := by decide +kernel

set_option synthInstance.maxSize 1000 in
theorem mid_determines : ∀ u v, gridStep u v = true → ∀ u' v', gridStep u' v' = true →
    mid u v = mid u' v' → (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by decide +kernel

theorem adj_orig_orig : ∀ u v, sharpGraph.Adj (orig u) (orig v) →
    ∃ j : Fin 5, (u = port ⟨j.val, by omega⟩ ∧ v = port ⟨j.val + 5, by omega⟩) ∨
      (v = port ⟨j.val, by omega⟩ ∧ u = port ⟨j.val + 5, by omega⟩) := by decide +kernel

theorem adj_orig_mid : ∀ u v, gridStep u v = true → ∀ w, sharpGraph.Adj (mid u v) (orig w) →
    w = u ∨ w = v := by decide +kernel

theorem not_adj_mid_mid : ∀ u v, gridStep u v = true → ∀ u' v', gridStep u' v' = true →
    ¬sharpGraph.Adj (mid u v) (mid u' v') := by decide +kernel

section NearlyBipartite

variable (S : Finset SharpVertex)

/-- The part of the grid all of whose subdivided edges belong to `S`. -/
def innerGrid : SimpleGraph (Fin 5 × Fin 5) where
  Adj u v := gridStep u v = true ∧ orig u ∈ S ∧ orig v ∈ S ∧ mid u v ∈ S
  symm := ⟨fun u v h => ⟨gridStep_symm _ _ h.1, h.2.2.1, h.2.1, mid_comm u v h.1 ▸ h.2.2.2⟩⟩
  loopless := ⟨fun u h => by
    have : ∀ u, gridStep u u = false := by decide
    rw [this] at h
    exact absurd h.1 (by simp)⟩

open Classical in
/-- A component of the inner grid has at most one more vertex than it has edges. -/
theorem component_bound (P : (innerGrid S).ConnectedComponent) :
    (S.filter fun p => ∃ v, orig v = p ∧ (innerGrid S).connectedComponentMk v = P).card ≤
    (S.filter fun p => ∃ u v, (innerGrid S).Adj u v ∧ mid u v = p ∧
      (innerGrid S).connectedComponentMk u = P).card + 1 := by
  set F := S.filter fun p => ∃ u v, (innerGrid S).Adj u v ∧ mid u v = p ∧
      (innerGrid S).connectedComponentMk u = P with hF
  have h1 : (S.filter fun p => ∃ v, orig v = p ∧ (innerGrid S).connectedComponentMk v = P).card ≤
      Nat.card P.supp := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, ← card_image_of_injective _ orig_injective]
    refine card_le_card fun p hp => ?_
    obtain ⟨v, rfl, hv⟩ := (mem_filter.1 hp).2
    exact mem_image.2 ⟨v, by rw [Set.mem_toFinset]; exact hv, rfl⟩
  have hconn : ((innerGrid S).induce P.supp).Connected := ConnectedComponent.connected_toSimpleGraph P
  have h2 := hconn.card_vert_le_card_edgeSet_add_one
  have h3 : Nat.card ((innerGrid S).induce P.supp).edgeSet ≤ F.card := by
    rw [show F.card = Nat.card F by simp]
    let f : Sym2 P.supp → SharpVertex := Sym2.lift ⟨fun u v =>
      if gridStep u.1 v.1 = true then mid u.1 v.1 else orig (0, 0), fun u v => by
        by_cases h : gridStep u.1 v.1 = true
        · simp [h, gridStep_symm _ _ h, mid_comm _ _ h]
        · have h' : gridStep v.1 u.1 ≠ true := fun h' => h (gridStep_symm _ _ h')
          simp [h, h']⟩
    have hf : ∀ e ∈ ((innerGrid S).induce P.supp).edgeSet, f e ∈ F := by
      intro e
      induction e with
      | h u v =>
        intro he
        have he : (innerGrid S).Adj u.1 v.1 := he
        simp only [f, Sym2.lift_mk, he.1, ite_true]
        exact mem_filter.2 ⟨he.2.2.2, u.1, v.1, he, rfl, u.2⟩
    refine Nat.card_le_card_of_injective (fun e => (⟨f e.1, hf _ e.2⟩ : F)) ?_
    rintro ⟨e, he⟩ ⟨e', he'⟩ h
    have h := congrArg Subtype.val h
    simp only at h
    refine Subtype.ext ?_
    induction e with
    | h u v =>
      induction e' with
      | h u' v' =>
        have he : (innerGrid S).Adj u.1 v.1 := he
        have he' : (innerGrid S).Adj u'.1 v'.1 := he'
        simp only [f, Sym2.lift_mk, he.1, he'.1, ite_true] at h
        change s(u, v) = s(u', v')
        rcases mid_determines _ _ he.1 _ _ he'.1 h with ⟨a, b⟩ | ⟨a, b⟩
        · rw [Subtype.ext a, Subtype.ext b]
        · rw [Subtype.ext a, Subtype.ext b]; exact Sym2.eq_swap
  omega

theorem sharpGraph_nearlyBipartite : NearlyBipartite sharpGraph := by
  classical
  rw [nearlyBipartite_iff]
  intro S
  let K := (innerGrid S).ConnectedComponent
  let κ : Fin 5 × Fin 5 → K := (innerGrid S).connectedComponentMk
  have hreach : ∀ {u v}, κ u = κ v ↔ (innerGrid S).Reachable u v := ConnectedComponent.eq
  let q : ℕ → Fin 5 × Fin 5 := fun i => if h : i < 10 then port ⟨i, h⟩ else (0, 0)
  have hq : ∀ i (h : i < 10), q i = port ⟨i, h⟩ := fun i h => by simp [q, h]
  obtain ⟨p, hp, g, hg⟩ := exists_central_class (fun i => κ (q i)) (by
    intro a b c d hab hbc hcd hd h1 h2
    simp only [hreach] at h1 h2 ⊢
    rw [hq a (by omega), hq c (by omega)] at h1
    rw [hq b (by omega), hq d (by omega)] at h2
    rw [hq a (by omega), hq b (by omega)]
    exact grid_noncrossing (Γ := innerGrid S) (fun u v h => h.1) (i := ⟨a, by omega⟩) (j := ⟨b, by omega⟩)
      (k := ⟨c, by omega⟩) (l := ⟨d, hd⟩) hab hbc hcd h1 h2)
  set P := κ (q p) with hP
  -- The grid vertices outside the central component in the colour class `s`.
  let T : Bool → SharpVertex → Prop := fun s z => ∃ v, orig v = z ∧ z ∈ S ∧ κ v ≠ P ∧ g (κ v) = s
  let J : Bool → Finset SharpVertex := fun s => S.filter fun z => T s z ∨
    ((∀ v, orig v ≠ z) ∧ ∀ z', T s z' → ¬sharpGraph.Adj z z')
  have hind : ∀ s, sharpGraph.IsIndepSet (J s : Set SharpVertex) := by
    intro s z hz z' hz' _ hadj
    rcases (mem_filter.1 (mem_coe.1 hz)).2 with h1 | ⟨h1, h1'⟩ <;>
    rcases (mem_filter.1 (mem_coe.1 hz')).2 with h2 | ⟨h2, h2'⟩
    · obtain ⟨u, rfl, -, hu, hgu⟩ := h1
      obtain ⟨v, rfl, -, hv, hgv⟩ := h2
      have key : ∀ j : Fin 5, κ (port ⟨j.val, by omega⟩) ≠ P →
          κ (port ⟨j.val + 5, by omega⟩) ≠ P →
          g (κ (port ⟨j.val, by omega⟩)) = s → g (κ (port ⟨j.val + 5, by omega⟩)) = s →
          False := by
        intro j a1 a2 a3 a4
        have := hg j.val j.2
        simp only [hq j.val (by omega), hq (j.val + 5) (by omega)] at this
        rcases this with h | h | h
        · exact a1 h
        · exact a2 h
        · exact h (a3.trans a4.symm)
      obtain ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := adj_orig_orig u v hadj
      · exact key j hu hv hgu hgv
      · exact key j hv hu hgv hgu
    · exact h2' _ h1 hadj.symm
    · exact h1' _ h2 hadj
    · obtain ⟨u, v, huv, rfl⟩ := (orig_or_mid z).resolve_left (fun ⟨v, h⟩ => h1 v h)
      obtain ⟨u', v', huv', rfl⟩ := (orig_or_mid z').resolve_left (fun ⟨v, h⟩ => h2 v h)
      exact not_adj_mid_mid _ _ huv _ _ huv' hadj
  let A := S.filter fun p => ∃ v, orig v = p ∧ κ v = P
  let B := S.filter fun p => ∃ u v, (innerGrid S).Adj u v ∧ mid u v = p ∧ κ u = P
  have hcomp : A.card ≤ B.card + 1 := component_bound S P
  have hT : ∀ u v, gridStep u v = true → ∀ s, (mid u v ∈ J s ↔ mid u v ∈ S ∧
      ¬(orig u ∈ S ∧ κ u ≠ P ∧ g (κ u) = s) ∧ ¬(orig v ∈ S ∧ κ v ≠ P ∧ g (κ v) = s)) := by
    have hadj : ∀ u v, gridStep u v = true → sharpGraph.Adj (mid u v) (orig u) ∧
        sharpGraph.Adj (mid u v) (orig v) := by decide +kernel
    intro u v huv s
    simp only [J, mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro (⟨w, hw, -⟩ | ⟨-, h⟩)
      · exact absurd hw.symm (orig_ne_mid _ _ _ huv)
      · exact ⟨fun h' => h _ ⟨u, rfl, h'⟩ (hadj u v huv).1,
          fun h' => h _ ⟨v, rfl, h'⟩ (hadj u v huv).2⟩
    · rintro ⟨h1, h2⟩
      refine Or.inr ⟨fun w hw => orig_ne_mid _ _ _ huv hw.symm, ?_⟩
      rintro _ ⟨w, rfl, hw⟩ had
      rcases adj_orig_mid _ _ huv _ had with rfl | rfl
      · exact h1 hw
      · exact h2 hw
  have hcount : S.card + B.card ≤ (J false).card + (J true).card + A.card := by
    have h1 : ∀ X : Finset SharpVertex, X ⊆ S → X.card = ∑ z ∈ S, if z ∈ X then 1 else 0 := by
      intro X hX
      rw [sum_ite_mem, inter_eq_right.2 hX, sum_const, smul_eq_mul, mul_one]
    rw [h1 B (filter_subset _ _), h1 (J false) (filter_subset _ _),
      h1 (J true) (filter_subset _ _), h1 A (filter_subset _ _), card_eq_sum_ones,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    rcases orig_or_mid z with ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
    · have hB : orig v ∉ B := by
        intro h
        obtain ⟨a, b, hab, h, -⟩ := (mem_filter.1 h).2
        exact orig_ne_mid _ _ _ hab.1 h
      rw [ite_eq_right hB]
      by_cases hv : κ v = P
      · have : orig v ∈ A := mem_filter.2 ⟨hz, v, rfl, hv⟩
        rw [ite_eq_left this]; omega
      · have : orig v ∈ J (g (κ v)) := mem_filter.2 ⟨hz, Or.inl ⟨v, rfl, hz, hv, rfl⟩⟩
        cases hs : g (κ v) <;> rw [hs] at this <;> rw [ite_eq_left this] <;> omega
    · by_cases hB : mid u v ∈ B
      · obtain ⟨a, b, hab, h, hPa⟩ := (mem_filter.1 hB).2
        have hPb : κ b = P := (hreach.2 hab.reachable).symm.trans hPa
        have hPuv : κ u = P ∧ κ v = P := by
          rcases mid_determines _ _ hab.1 _ _ huv h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hPa, hPb⟩
          · exact ⟨hPb, hPa⟩
        have : ∀ s, mid u v ∈ J s := fun s => (hT u v huv s).2
          ⟨hz, fun h => h.2.1 hPuv.1, fun h => h.2.1 hPuv.2⟩
        rw [ite_eq_left (this _), ite_eq_left (this _), ite_eq_left hB]; omega
      · rw [ite_eq_right hB]
        have : mid u v ∈ J false ∨ mid u v ∈ J true := by
          rw [hT u v huv, hT u v huv]
          by_cases hin : orig u ∈ S ∧ orig v ∈ S
          · have : κ u = κ v := hreach.2 (Adj.reachable ⟨huv, hin.1, hin.2, hz⟩)
            rw [← this]
            cases g (κ u) <;> simp [hz]
          · by_cases h1 : orig u ∈ S
            · have h2 : orig v ∉ S := fun h => hin ⟨h1, h⟩
              cases g (κ u) <;> simp [hz, h2]
            · cases g (κ v) <;> simp [hz, h1]
        rcases this with h | h <;> rw [ite_eq_left h] <;> omega
  by_cases hlarge : S.card / 2 ≤ (J false).card
  · exact ⟨J false, filter_subset _ _, hlarge, hind _⟩
  · exact ⟨J true, filter_subset _ _, by omega, hind _⟩

end NearlyBipartite

/-- Five deletions are best possible: some nearly bipartite graph on `65` vertices can be made
bipartite by five deletions and not by four. -/
theorem five_is_sharp : NearlyBipartite sharpGraph ∧ DeletableTo sharpGraph 5 ∧
    ¬DeletableTo sharpGraph 4 :=
  ⟨sharpGraph_nearlyBipartite, sharpGraph_deletableTo_five, sharpGraph_not_deletableTo_four⟩

end GyarfasNearlyBipartite
