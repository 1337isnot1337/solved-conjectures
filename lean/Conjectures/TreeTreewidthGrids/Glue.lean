import Conjectures.TreeTreewidthGrids.Chains
import Conjectures.NearestNeighbourProducts.Treewidth

/-!
# The complex `Y` that is glued from products of trees

* `Rooted`, `exists_rooted`: trees are described by a root and a parent function, and connected
  sets of nodes by their highest node.
* `Glue`: a rooted tree with a rooted tree at every node.
* `Glue.cells`: the complex. For every edge of the main tree it contains the product of the two trees at
  the ends, each with one additional node above its root.
* `Glue.sub`: the subcomplex that belongs to a set of nodes in each of the trees.
* `Glue.good_sub`, `Glue.conn_inter`, `Glue.good_univ`, `Glue.injective`: its topology.
-/

namespace TreeTreewidthGrids

open SimpleGraph
open scoped Classical

/-! ## Rooted trees -/

/-- A rooted tree, given by the parents. -/
structure Rooted (ι : Type*) where
  /-- The root. -/
  r : ι
  /-- The parent of a node; the value at the root has no meaning. -/
  par : ι → ι
  /-- A rank that decreases towards the root. -/
  rk : ι → ℕ
  hpar : ∀ x, x ≠ r → rk (par x) < rk x

namespace Rooted

variable {ι : Type*} (R : Rooted ι)

lemma induct {P : ι → Prop} (h₀ : P R.r) (h : ∀ x, x ≠ R.r → P (R.par x) → P x) (x : ι) : P x := by
  induction hn : R.rk x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : x = R.r
    · exact hx ▸ h₀
    · exact h x hx (ih _ (hn ▸ R.hpar x hx) _ rfl)

/-- Sums along the paths to the root. -/
lemma exists_sum (g : ι → F) : ∃ β : ι → F, β R.r = g R.r ∧ ∀ x, x ≠ R.r → β x = g x + β (R.par x) := by
  have wf : WellFounded fun x y : ι => R.rk x < R.rk y := InvImage.wf R.rk Nat.lt_wfRel.wf
  let β : ι → F := wf.fix fun x f => g x + if h : x = R.r then 0 else f (R.par x) (R.hpar x h)
  have hβ : ∀ x, β x = g x + if h : x = R.r then 0 else β (R.par x) := fun x => wf.fix_eq _ x
  exact ⟨β, by rw [hβ]; simp, fun x hx => by rw [hβ]; simp [hx]⟩

/-- The edge from `x` to its parent exists and has both ends in `A`. -/
def Ed (A : Set ι) (x : ι) : Prop := x ∈ A ∧ x ≠ R.r ∧ R.par x ∈ A

/-- The nodes in `A` form a nonempty subtree. -/
def IsSubtree (A : Set ι) : Prop := ∃ τ ∈ A, ∀ x ∈ A, x ≠ τ → R.Ed A x

lemma isSubtree_univ : R.IsSubtree Set.univ := ⟨R.r, trivial, fun _ _ h => ⟨trivial, h, trivial⟩⟩

variable {R}

lemma IsSubtree.const {A : Set ι} (hA : R.IsSubtree A) {α : Type*} {f : ι → α}
    (hf : ∀ x, R.Ed A x → f x = f (R.par x)) : ∀ x ∈ A, ∀ y ∈ A, f x = f y := by
  obtain ⟨τ, -, hτ⟩ := hA
  have key : ∀ n x, R.rk x = n → x ∈ A → f x = f τ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hn hx
      by_cases h : x = τ
      · rw [h]
      · have h' := hτ x hx h
        rw [hf x h', ih _ (hn ▸ R.hpar x h'.2.1) _ rfl h'.2.2]
  exact fun x hx y hy => (key _ x rfl hx).trans (key _ y rfl hy).symm

lemma IsSubtree.nonempty {A : Set ι} (hA : R.IsSubtree A) : A.Nonempty :=
  let ⟨τ, h, _⟩ := hA; ⟨τ, h⟩

end Rooted

/-- A tree can be rooted. Then its edges join the nodes to their parents, and the connected sets of nodes
are subtrees. -/
lemma exists_rooted_adj {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree) :
    ∃ R : Rooted ι, (∀ C : Set ι, (T.induce C).Connected → R.IsSubtree C) ∧
      (∀ x, x ≠ R.r → T.Adj x (R.par x)) ∧
      ∀ x y, T.Adj x y → (x ≠ R.r ∧ y = R.par x) ∨ (y ≠ R.r ∧ x = R.par y) := by
  obtain ⟨r⟩ := hT.connected.nonempty
  have h : ∀ x, ∃ y, x ≠ r → T.dist y x = 1 ∧ T.dist r y + 1 = T.dist r x := fun x => by
    by_cases hx : x = r
    · exact ⟨x, fun h => absurd hx h⟩
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x r
    cases p with
    | nil => exact absurd rfl hx
    | @cons _ y _ h q =>
      refine ⟨y, fun _ => ⟨dist_eq_one_iff_adj.2 h.symm, ?_⟩⟩
      have h1 := dist_le q
      have h2 := hT.connected.dist_triangle (u := x) (v := y) (w := r)
      rw [dist_eq_one_iff_adj.2 h] at h2
      rw [Walk.length_cons] at hp
      rw [T.dist_comm (u := r), T.dist_comm (u := r)]
      omega
  choose par hpar using h
  refine ⟨⟨r, par, T.dist r, fun x hx => by have := (hpar x hx).2; omega⟩, ?_,
    fun x hx => (dist_eq_one_iff_adj.1 (hpar x hx).1).symm, ?_⟩
  swap
  · have key : ∀ x y, T.Adj x y → T.dist r y < T.dist r x → x ≠ r ∧ y = par x := by
      intro x y h hlt
      have hxr : x ≠ r := by rintro rfl; rw [dist_self] at hlt; omega
      obtain ⟨h1, h2⟩ := hpar x hxr
      have h3 := dist_eq_one_iff_adj.2 h.symm
      have h4 := hT.connected.dist_triangle (u := r) (v := y) (w := x)
      refine ⟨hxr, ?_⟩
      have h5 := NearestNeighbourProducts.above_chain hT (r := r) (a := y) (b := par x) (c := x)
        (by unfold NearestNeighbourProducts.Above; omega)
        (by unfold NearestNeighbourProducts.Above; omega)
      unfold NearestNeighbourProducts.Above at h5
      rcases h5 with h5 | h5
      · exact hT.connected.dist_eq_zero_iff.1 (by omega)
      · exact (hT.connected.dist_eq_zero_iff.1 (by omega)).symm
    intro x y h
    have h3 := dist_eq_one_iff_adj.2 h
    have h4 := hT.connected.dist_triangle (u := r) (v := x) (w := y)
    have h5 := hT.connected.dist_triangle (u := r) (v := y) (w := x)
    rw [T.dist_comm (u := y)] at h5
    by_cases h6 : T.dist r y < T.dist r x
    · exact Or.inl (key x y h h6)
    by_cases h7 : T.dist r x < T.dist r y
    · exact Or.inr (key y x h.symm h7)
    exfalso
    -- the ends of an edge do not have the same distance from the root
    obtain ⟨p, hp, hp'⟩ := hT.connected.exists_path_of_dist x r
    have h8 : y ∉ p.support := fun hy => by
      have := NearestNeighbourProducts.dist_add_of_mem hp' hy
      rw [T.dist_comm (u := y), T.dist_comm (u := x) (v := r)] at this
      omega
    have h9 := NearestNeighbourProducts.length_eq_dist hT (hp.cons (h := h.symm) h8)
    rw [Walk.length_cons, hp', T.dist_comm (u := y), T.dist_comm (u := x)] at h9
    omega
  intro C hC
  obtain ⟨τ, hτ, htop⟩ := NearestNeighbourProducts.exists_highest hT r hC
  refine ⟨τ, hτ, fun x hx hne => ?_⟩
  have h1 := htop x hx
  have h0 : 0 < T.dist τ x := hT.connected.pos_dist_of_ne (Ne.symm hne)
  have hxr : x ≠ r := by
    rintro rfl
    unfold NearestNeighbourProducts.Above at h1
    rw [dist_self] at h1
    omega
  obtain ⟨h2, h3⟩ := hpar x hxr
  refine ⟨hx, hxr, ?_⟩
  change par x ∈ C
  have h4 : NearestNeighbourProducts.Above T r (par x) x := by
    unfold NearestNeighbourProducts.Above; omega
  rcases NearestNeighbourProducts.above_chain hT h4 h1 with h5 | h5
  · unfold NearestNeighbourProducts.Above at h1 h5
    have : T.dist (par x) τ = 0 := by omega
    rw [hT.connected.dist_eq_zero_iff] at this
    rwa [this]
  · unfold NearestNeighbourProducts.Above at h1 h5
    exact NearestNeighbourProducts.mem_of_between hT hC hτ hx (by omega)

/-- A tree can be rooted, and then the connected sets of nodes are subtrees. -/
lemma exists_rooted {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree) :
    ∃ R : Rooted ι, ∀ C : Set ι, (T.induce C).Connected → R.IsSubtree C :=
  let ⟨R, h, _⟩ := exists_rooted_adj hT; ⟨R, h⟩

/-! ## The complex -/

/-- A rooted tree with a rooted tree at every node. -/
structure Glue where
  /-- The nodes of the main tree. -/
  ι : Type
  /-- The main tree. -/
  R : Rooted ι
  /-- The nodes of the tree at a node. -/
  N : ι → Type
  /-- The tree at a node. -/
  Q : ∀ t, Rooted (N t)

namespace Glue

variable (D : Glue)

/-- The edges of the main tree, given by their lower ends. -/
abbrev E := {t // t ≠ D.R.r}

/-- The upper end of an edge. -/
abbrev up (e : D.E) : D.ι := D.R.par e.1

/-- The vertices of the complex. -/
inductive V₀
  | tn (t : D.ι) (a : D.N t)
  | pr (e : D.E) (a : D.N (D.up e)) (b : D.N e.1)
  | inf (e : D.E)

/-- The edges of the complex. -/
inductive V₁
  | te (t : D.ι) (a : D.N t) (h : a ≠ (D.Q t).r)
  | hh (e : D.E) (a : D.N (D.up e)) (b : D.N e.1)
  | vv (e : D.E) (a : D.N (D.up e)) (b : D.N e.1)
  | dg (e : D.E) (a : D.N (D.up e)) (b : D.N e.1)
  | hr (e : D.E)
  | vr (e : D.E)

/-- The triangles of the complex. -/
inductive V₂
  | lo (e : D.E) (a : D.N (D.up e)) (b : D.N e.1)
  | hi (e : D.E) (a : D.N (D.up e)) (b : D.N e.1)

variable {D}

/-- The next node on the way to the additional node `none` above the root. -/
noncomputable def nx {α : Type*} (Q : Rooted α) (a : α) : Option α :=
  if a = Q.r then none else some (Q.par a)

/-- The vertices of the product that belongs to an edge. -/
def vx (e : D.E) : Option (D.N (D.up e)) → Option (D.N e.1) → D.V₀
  | some a, some b => .pr e a b
  | some a, none => .tn _ a
  | none, some b => .tn _ b
  | none, none => .inf e

/-- The edges in the first direction. -/
noncomputable def hz (e : D.E) (a : D.N (D.up e)) : Option (D.N e.1) → D.V₁
  | some b => .hh e a b
  | none => if h : a = (D.Q _).r then .hr e else .te _ a h

/-- The edges in the second direction. -/
noncomputable def vz (e : D.E) (b : D.N e.1) : Option (D.N (D.up e)) → D.V₁
  | some a => .vv e a b
  | none => if h : b = (D.Q _).r then .vr e else .te _ b h

variable (D)

/-- One end of an edge. -/
def src : D.V₁ → D.V₀
  | .te t a _ => .tn t a
  | .hh e a b => .pr e a b
  | .vv e a b => .pr e a b
  | .dg e a b => .pr e a b
  | .hr e => .tn _ (D.Q (D.up e)).r
  | .vr e => .tn _ (D.Q e.1).r

/-- The other end of an edge. -/
noncomputable def tgt : D.V₁ → D.V₀
  | .te t a _ => .tn t ((D.Q t).par a)
  | .hh e a b => vx e (nx (D.Q _) a) (some b)
  | .vv e a b => vx e (some a) (nx (D.Q _) b)
  | .dg e a b => vx e (nx (D.Q _) a) (nx (D.Q _) b)
  | .hr e => .inf e
  | .vr e => .inf e

variable {D}

lemma src_hz (e : D.E) (a : D.N (D.up e)) (y : Option (D.N e.1)) :
    D.src (hz e a y) = vx e (some a) y := by
  cases y with
  | some b => rfl
  | none =>
    rw [hz]
    split_ifs with h
    · rw [src, h]; rfl
    · rfl

lemma tgt_hz (e : D.E) (a : D.N (D.up e)) (y : Option (D.N e.1)) :
    D.tgt (hz e a y) = vx e (nx (D.Q _) a) y := by
  cases y with
  | some b => rfl
  | none =>
    rw [hz]
    split_ifs with h
    · rw [nx, ite_eq_left h]; rfl
    · rw [nx, ite_eq_right h]; rfl

lemma src_vz (e : D.E) (b : D.N e.1) (x : Option (D.N (D.up e))) :
    D.src (vz e b x) = vx e x (some b) := by
  cases x with
  | some b => rfl
  | none =>
    rw [vz]
    split_ifs with h
    · rw [src, h]; rfl
    · rfl

lemma tgt_vz (e : D.E) (b : D.N e.1) (x : Option (D.N (D.up e))) :
    D.tgt (vz e b x) = vx e x (nx (D.Q _) b) := by
  cases x with
  | some b => rfl
  | none =>
    rw [vz]
    split_ifs with h
    · rw [nx, ite_eq_left h]; rfl
    · rw [nx, ite_eq_right h]; rfl

variable (D)

/-- The glued complex. -/
noncomputable def cells : Cells D.V₀ D.V₁ D.V₂ where
  s := D.src
  t := D.tgt
  p
    | .lo e a b => ![.pr e a b, vx e (nx (D.Q _) a) (some b), vx e (nx (D.Q _) a) (nx (D.Q _) b)]
    | .hi e a b => ![.pr e a b, vx e (some a) (nx (D.Q _) b), vx e (nx (D.Q _) a) (nx (D.Q _) b)]
  e
    | .lo e a b => ![vz e b (nx (D.Q _) a), .dg e a b, .hh e a b]
    | .hi e a b => ![hz e a (nx (D.Q _) b), .dg e a b, .vv e a b]
  ends f i := by
    rcases f with ⟨e, a, b⟩ | ⟨e, a, b⟩ <;> fin_cases i
    · exact Or.inl ⟨src_vz e b _, tgt_vz e b _⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨src_hz e a _, tgt_hz e a _⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

lemma δ_lo (c : D.V₁ → F) (e a b) :
    D.cells.δ' c (.lo e a b) = c (vz e b (nx (D.Q _) a)) + c (.dg e a b) + c (.hh e a b) := rfl

lemma δ_hi (c : D.V₁ → F) (e a b) :
    D.cells.δ' c (.hi e a b) = c (hz e a (nx (D.Q _) b)) + c (.dg e a b) + c (.vv e a b) := rfl

instance [Finite D.ι] [∀ t, Finite (D.N t)] : Finite D.V₀ :=
  Finite.of_surjective (α := (Σ t, D.N t) ⊕ (Σ e : D.E, D.N (D.up e) × D.N e.1) ⊕ D.E)
    (fun | .inl x => .tn x.1 x.2 | .inr (.inl x) => .pr x.1 x.2.1 x.2.2 | .inr (.inr e) => .inf e)
    (by
      rintro (⟨t, a⟩ | ⟨e, a, b⟩ | e)
      exacts [⟨.inl ⟨t, a⟩, rfl⟩, ⟨.inr (.inl ⟨e, a, b⟩), rfl⟩, ⟨.inr (.inr e), rfl⟩])

instance [Finite D.ι] [∀ t, Finite (D.N t)] : Finite D.V₂ :=
  Finite.of_surjective (α := Bool × (Σ e : D.E, D.N (D.up e) × D.N e.1))
    (fun x => bif x.1 then .lo x.2.1 x.2.2.1 x.2.2.2 else .hi x.2.1 x.2.2.1 x.2.2.2)
    (by
      rintro (⟨e, a, b⟩ | ⟨e, a, b⟩)
      exacts [⟨(true, ⟨e, a, b⟩), rfl⟩, ⟨(false, ⟨e, a, b⟩), rfl⟩])

instance [Finite D.ι] [∀ t, Finite (D.N t)] : Finite D.V₁ :=
  Finite.of_surjective (α := (Σ t, {a : D.N t // a ≠ (D.Q t).r}) ⊕
      (Fin 3 × (Σ e : D.E, D.N (D.up e) × D.N e.1)) ⊕ (Bool × D.E))
    (fun
      | .inl x => .te x.1 x.2.1 x.2.2
      | .inr (.inl (0, x)) => .hh x.1 x.2.1 x.2.2
      | .inr (.inl (1, x)) => .vv x.1 x.2.1 x.2.2
      | .inr (.inl (2, x)) => .dg x.1 x.2.1 x.2.2
      | .inr (.inr (true, e)) => .hr e
      | .inr (.inr (false, e)) => .vr e)
    (by
      rintro (⟨t, a, h⟩ | ⟨e, a, b⟩ | ⟨e, a, b⟩ | ⟨e, a, b⟩ | e | e)
      exacts [⟨.inl ⟨t, a, h⟩, rfl⟩, ⟨.inr (.inl (0, ⟨e, a, b⟩)), rfl⟩,
        ⟨.inr (.inl (1, ⟨e, a, b⟩)), rfl⟩, ⟨.inr (.inl (2, ⟨e, a, b⟩)), rfl⟩,
        ⟨.inr (.inr (true, e)), rfl⟩, ⟨.inr (.inr (false, e)), rfl⟩])

/-! ## Subcomplexes -/

variable {D}

/-- Both trees at the ends of the edge contain a node of `A`. -/
def Act (A : ∀ t, Set (D.N t)) (e : D.E) : Prop := (A (D.up e)).Nonempty ∧ (A e.1).Nonempty

/-- An edge at a node of `A`, in one of the two trees. -/
def Two (A : ∀ t, Set (D.N t)) (e : D.E) (a : D.N (D.up e)) (b : D.N e.1) : Prop :=
  (D.Q _).Ed (A _) a ∨ (D.Q _).Ed (A _) b

/-- The subcomplex that belongs to a set of nodes in each of the trees. -/
noncomputable def sub (A : ∀ t, Set (D.N t)) : Sub D.cells where
  S₀ := {x | match x with
    | .tn t a => a ∈ A t
    | .pr e a b => Act A e ∧ (a ∈ A _ ∨ b ∈ A _)
    | .inf _ => False}
  S₁ := {x | match x with
    | .te t a _ => (D.Q t).Ed (A t) a
    | .hh e a b => Act A e ∧ ((D.Q _).Ed (A _) a ∨ b ∈ A _)
    | .vv e a b => Act A e ∧ (a ∈ A _ ∨ (D.Q _).Ed (A _) b)
    | .dg e a b => Act A e ∧ Two A e a b
    | .hr _ => False
    | .vr _ => False}
  S₂ := {x | match x with
    | .lo e a b => Act A e ∧ Two A e a b
    | .hi e a b => Act A e ∧ Two A e a b}
  hs x hx := by
    rcases x with ⟨t, a, h⟩ | ⟨e, a, b⟩ | ⟨e, a, b⟩ | ⟨e, a, b⟩ | e | e
    · exact hx.1
    · exact ⟨hx.1, hx.2.imp_left And.left⟩
    · exact ⟨hx.1, hx.2.imp_right And.left⟩
    · exact ⟨hx.1, hx.2.imp And.left And.left⟩
    · exact (hx : False).elim
    · exact (hx : False).elim
  ht x hx := by
    rcases x with ⟨t, a, h⟩ | ⟨e, a, b⟩ | ⟨e, a, b⟩ | ⟨e, a, b⟩ | e | e
    · exact hx.2.2
    · obtain ⟨h0, h | h⟩ := hx <;> simp only [cells, tgt, nx]
      · rw [ite_eq_right h.2.1]; exact ⟨h0, Or.inl h.2.2⟩
      · split_ifs
        exacts [h, ⟨h0, Or.inr h⟩]
    · obtain ⟨h0, h | h⟩ := hx <;> simp only [cells, tgt, nx]
      · split_ifs
        exacts [h, ⟨h0, Or.inl h⟩]
      · rw [ite_eq_right h.2.1]; exact ⟨h0, Or.inr h.2.2⟩
    · obtain ⟨h0, h | h⟩ := hx <;> simp only [cells, tgt, nx] <;> rw [ite_eq_right h.2.1] <;> split_ifs
      exacts [h.2.2, ⟨h0, Or.inl h.2.2⟩, h.2.2, ⟨h0, Or.inr h.2.2⟩]
    · exact hx
    · exact hx
  he f hf i := by
    rcases f with ⟨e, a, b⟩ | ⟨e, a, b⟩ <;> obtain ⟨h0, h⟩ := hf <;> fin_cases i
    · change vz e b (nx (D.Q _) a) ∈ _
      rcases h with h | h
      · rw [nx, ite_eq_right h.2.1]; exact ⟨h0, Or.inl h.2.2⟩
      · by_cases ha : a = (D.Q _).r
        · rw [nx, ite_eq_left ha, vz, dite_eq_right h.2.1]; exact h
        · rw [nx, ite_eq_right ha]; exact ⟨h0, Or.inr h⟩
    · exact ⟨h0, h⟩
    · exact ⟨h0, h.imp_right And.left⟩
    · change hz e a (nx (D.Q _) b) ∈ _
      rcases h with h | h
      · by_cases hb : b = (D.Q _).r
        · rw [nx, ite_eq_left hb, hz, dite_eq_right h.2.1]; exact h
        · rw [nx, ite_eq_right hb]; exact ⟨h0, Or.inl h⟩
      · rw [nx, ite_eq_right h.2.1]; exact ⟨h0, Or.inr h.2.2⟩
    · exact ⟨h0, h⟩
    · exact ⟨h0, h.imp_left And.left⟩

/-! ## Connected intersections -/

/-- The nodes at which `A` is not empty. -/
def act (A : ∀ t, Set (D.N t)) : Set D.ι := {t | (A t).Nonempty}

/-- The intersection of two of the subcomplexes is connected if the sets of nodes meet in subtrees. -/
lemma conn_inter {A A' : ∀ t, Set (D.N t)} (hA : ∀ t, (A t).Nonempty → (D.Q t).IsSubtree (A t))
    (hA' : ∀ t, (A' t).Nonempty → (D.Q t).IsSubtree (A' t))
    (hC : ∀ t, (A t).Nonempty → (A' t).Nonempty → (D.Q t).IsSubtree (A t ∩ A' t))
    (hW : D.R.IsSubtree (act A ∩ act A')) : ((sub A).inter (sub A')).Conn := by
  have hC' : ∀ t ∈ act A ∩ act A', (D.Q t).IsSubtree (A t ∩ A' t) := fun t h => hC t h.1 h.2
  have hne := fun t h => (hC' t h).nonempty
  obtain ⟨t₀, ht₀⟩ := hW.nonempty
  obtain ⟨a₀, ha₀⟩ := hne t₀ ht₀
  refine ⟨⟨.tn t₀ a₀, ha₀⟩, fun b hb => ?_⟩
  have h : ∀ x, x ∈ (sub A).S₁ → x ∈ (sub A').S₁ → b (D.src x) = b (D.tgt x) :=
    fun x h h' => F.eq_of_add (hb x ⟨h, h'⟩)
  have hmem : ∀ e : D.E, Act A e → Act A' e →
      D.up e ∈ act A ∩ act A' ∧ e.1 ∈ act A ∩ act A' := fun e h h' => ⟨⟨h.1, h'.1⟩, h.2, h'.2⟩
  -- in one tree
  have k₁ : ∀ t ∈ act A ∩ act A', ∀ a ∈ A t ∩ A' t, ∀ a' ∈ A t ∩ A' t, b (.tn t a) = b (.tn t a') :=
    fun t ht => (hC' t ht).const fun a ha =>
      h (.te t a ha.2.1) ⟨ha.1.1, ha.2.1, ha.2.2.1⟩ ⟨ha.1.2, ha.2.1, ha.2.2.2⟩
  -- in the products
  have k₂ : ∀ e, Act A e → Act A' e → ∀ a ∈ A _ ∩ A' _, ∀ y, b (.pr e a y) = b (.tn _ a) :=
    fun e he he' a ha y => by
      induction y using (D.Q e.1).induct with
      | h₀ => simpa [tgt, src, nx, vx] using h (.vv e a (D.Q e.1).r) ⟨he, Or.inl ha.1⟩ ⟨he', Or.inl ha.2⟩
      | h y hy ih =>
        rw [← ih]
        simpa [tgt, src, nx, vx, hy] using h (.vv e a y) ⟨he, Or.inl ha.1⟩ ⟨he', Or.inl ha.2⟩
  have k₃ : ∀ e, Act A e → Act A' e → ∀ y ∈ A _ ∩ A' _, ∀ a, b (.pr e a y) = b (.tn _ y) :=
    fun e he he' y hy a => by
      induction a using (D.Q (D.up e)).induct with
      | h₀ => simpa [tgt, src, nx, vx] using h (.hh e (D.Q _).r y) ⟨he, Or.inr hy.1⟩ ⟨he', Or.inr hy.2⟩
      | h a ha ih =>
        rw [← ih]
        simpa [tgt, src, nx, vx, ha] using h (.hh e a y) ⟨he, Or.inr hy.1⟩ ⟨he', Or.inr hy.2⟩
  have k₄ : ∀ t ∈ act A ∩ act A', ∀ a ∈ A t ∩ A' t, b (.tn t a) = b (.tn t₀ a₀) := by
    have : ∀ t, Nonempty (D.N t) := fun t => ⟨(D.Q t).r⟩
    choose! f hf using hne
    have := hW.const (f := fun t => b (.tn t (f t))) fun t ht => by
      have he : Act A ⟨t, ht.2.1⟩ := ⟨ht.2.2.1, ht.1.1⟩
      have he' : Act A' ⟨t, ht.2.1⟩ := ⟨ht.2.2.2, ht.1.2⟩
      have h1 := k₂ ⟨t, ht.2.1⟩ he he' _ (hf _ ht.2.2) (f t)
      have h2 := k₃ ⟨t, ht.2.1⟩ he he' _ (hf _ ht.1) (f (D.R.par t))
      exact h2.symm.trans h1
    intro t ht a ha
    rw [k₁ t ht a ha _ (hf t ht), this t ht t₀ ht₀, k₁ t₀ ht₀ a₀ ha₀ _ (hf t₀ ht₀)]
  have k₅ : ∀ x ∈ ((sub A).inter (sub A')).S₀, b x = b (.tn t₀ a₀) := by
    rintro (⟨t, a⟩ | ⟨e, a, y⟩ | e) ⟨hx, hx'⟩
    · exact k₄ t ⟨⟨a, hx⟩, ⟨a, hx'⟩⟩ a ⟨hx, hx'⟩
    · obtain ⟨he, hx⟩ := hx
      obtain ⟨he', hx'⟩ := hx'
      obtain ⟨m₁, m₂⟩ := hmem e he he'
      have j₁ : ∀ a ∈ A _ ∩ A' _, b (.pr e a y) = b (.tn t₀ a₀) := fun a ha => by
        rw [k₂ e he he' a ha y, k₄ _ m₁ a ha]
      have j₂ : ∀ y ∈ A _ ∩ A' _, b (.pr e a y) = b (.tn t₀ a₀) := fun y hy => by
        rw [k₃ e he he' y hy a, k₄ _ m₂ y hy]
      obtain ⟨a₁, ha₁⟩ := (hC' _ m₁).nonempty
      rcases hx with hx | hx <;> rcases hx' with hx' | hx'
      · exact j₁ a ⟨hx, hx'⟩
      · rw [← j₁ a₁ ha₁]
        refine (hA _ he.1).const (f := fun a => b (.pr e a y)) (fun a ha => ?_) a hx a₁ ha₁.1
        simpa [tgt, src, nx, vx, ha.2.1] using h (.hh e a y) ⟨he, Or.inl ha⟩ ⟨he', Or.inr hx'⟩
      · rw [← j₁ a₁ ha₁]
        refine (hA' _ he'.1).const (f := fun a => b (.pr e a y)) (fun a ha => ?_) a hx' a₁ ha₁.2
        simpa [tgt, src, nx, vx, ha.2.1] using h (.hh e a y) ⟨he, Or.inr hx⟩ ⟨he', Or.inl ha⟩
      · exact j₂ y ⟨hx, hx'⟩
    · exact (hx : False).elim
  exact fun x hx y hy => (k₅ x hx).trans (k₅ y hy).symm

/-! ## Potentials -/

/-- The subcomplex of a family of subtrees is good. -/
lemma good_sub {A : ∀ t, Set (D.N t)} (hA : ∀ t, (A t).Nonempty → (D.Q t).IsSubtree (A t))
    (hW : D.R.IsSubtree (act A)) : (sub A).Good := by
  constructor
  · have := conn_inter hA hA (fun t h _ => by rw [Set.inter_self]; exact hA t h)
      (by rw [Set.inter_self]; exact hW)
    refine ⟨this.1.imp fun x hx => hx.1, fun b hb x hx y hy => ?_⟩
    exact this.2 b (fun x hx => hb x hx.1) x ⟨hx, hx⟩ y ⟨hy, hy⟩
  intro c hc
  choose β _hβ₀ hβ using fun t => (D.Q t).exists_sum
    fun a => if h : a = (D.Q t).r then 0 else c (.te t a h)
  choose V hV₀ hV using fun (e : D.E) a => (D.Q e.1).exists_sum fun b => c (.vv e a b)
  choose H hH₀ hH using fun (e : D.E) b => (D.Q (D.up e)).exists_sum fun a => c (.hh e a b)
  -- the strips
  have lo : ∀ e, Act A e → ∀ a b, Two A e a b →
      c (vz e b (nx (D.Q _) a)) + c (.dg e a b) + c (.hh e a b) = 0 :=
    fun e he a b h => hc (.lo e a b) ⟨he, h⟩
  have hi : ∀ e, Act A e → ∀ a b, Two A e a b →
      c (hz e a (nx (D.Q _) b)) + c (.dg e a b) + c (.vv e a b) = 0 :=
    fun e he a b h => hc (.hi e a b) ⟨he, h⟩
  have sV : ∀ e, Act A e → ∀ a, (D.Q _).Ed (A _) a → ∀ b,
      V e a b + V e ((D.Q _).par a) b = c (.hh e a b) + (β _ a + β _ ((D.Q _).par a)) := by
    intro e he a ha b
    have h1 := hβ _ a ha.2.1
    rw [dite_eq_right ha.2.1] at h1
    have h2 := lo e he a b (Or.inl ha)
    have h3 := hi e he a b (Or.inl ha)
    rw [nx, ite_eq_right ha.2.1, vz] at h2
    induction b using (D.Q e.1).induct with
    | h₀ =>
      rw [nx, ite_eq_left rfl, hz, dite_eq_right ha.2.1] at h3
      rw [hV₀, hV₀]
      grind
    | h b hb ih =>
      rw [nx, ite_eq_right hb, hz] at h3
      have h4 := lo e he a _ (Or.inl ha : Two A e a ((D.Q e.1).par b))
      have h5 := hi e he a _ (Or.inl ha : Two A e a ((D.Q e.1).par b))
      rw [nx, ite_eq_right ha.2.1, vz] at h4
      have h6 := ih h4 h5
      rw [hV e _ b hb, hV e _ b hb]
      grind
  have sH : ∀ e, Act A e → ∀ b, (D.Q _).Ed (A _) b → ∀ a,
      H e b a + H e ((D.Q _).par b) a = c (.vv e a b) + (β _ b + β _ ((D.Q _).par b)) := by
    intro e he b hb a
    have h1 := hβ _ b hb.2.1
    rw [dite_eq_right hb.2.1] at h1
    have h2 := lo e he a b (Or.inr hb)
    have h3 := hi e he a b (Or.inr hb)
    rw [nx, ite_eq_right hb.2.1, hz] at h3
    induction a using (D.Q (D.up e)).induct with
    | h₀ =>
      rw [nx, ite_eq_left rfl, vz, dite_eq_right hb.2.1] at h2
      rw [hH₀, hH₀]
      grind
    | h a ha ih =>
      rw [nx, ite_eq_right ha, vz] at h2
      have h4 := lo e he _ b (Or.inr hb : Two A e ((D.Q (D.up e)).par a) b)
      have h5 := hi e he _ b (Or.inr hb : Two A e ((D.Q (D.up e)).par a) b)
      rw [nx, ite_eq_right hb.2.1, hz] at h5
      have h6 := ih h4 h5
      rw [hH e _ a ha, hH e _ a ha]
      grind
  -- the difference between the potentials of two adjacent trees
  have hd : ∀ e, ∃ d, Act A e → ∀ a ∈ A (D.up e), ∀ b ∈ A e.1,
      β _ a + V e a b + (β _ b + H e b a) = d := by
    intro e
    by_cases he : Act A e
    · obtain ⟨⟨a₀, ha₀⟩, b₀, hb₀⟩ := id he
      refine ⟨β _ a₀ + V e a₀ b₀ + (β _ b₀ + H e b₀ a₀), fun _ a ha b hb => ?_⟩
      refine ((hA _ he.1).const (f := fun a => β _ a + V e a b + (β _ b + H e b a))
        (fun a ha => ?_) a ha a₀ ha₀).trans ((hA _ he.2).const
        (f := fun b => β _ a₀ + V e a₀ b + (β _ b + H e b a₀)) (fun b hb => ?_) b hb b₀ hb₀)
      · have h1 := sV e he a ha b
        have h2 := hH e b a ha.2.1
        grind
      · have h1 := sH e he b hb a₀
        have h2 := hV e a₀ b hb.2.1
        grind
    · exact ⟨0, fun h => absurd h he⟩
  choose d hd using hd
  obtain ⟨κ, -, hκ⟩ := D.R.exists_sum fun t => if h : t = D.R.r then 0 else d ⟨t, h⟩
  let B : D.V₀ → F := fun
    | .tn t a => κ t + β t a
    | .pr e a b => if a ∈ A (D.up e) then κ (D.up e) + β (D.up e) a + V e a b
      else κ e.1 + β e.1 b + H e b a
    | .inf _ => 0
  have B₁ : ∀ t a, B (.tn t a) = κ t + β t a := fun _ _ => rfl
  have B₂ : ∀ (e : D.E) a b, a ∈ A (D.up e) →
      B (.pr e a b) = κ (D.up e) + β _ a + V e a b := fun e a b h => ite_eq_left h
  have B₃ : ∀ e, Act A e → ∀ a, ∀ b ∈ A e.1, B (.pr e a b) = κ e.1 + β _ b + H e b a := by
    intro e he a b hb
    by_cases ha : a ∈ A (D.up e)
    · rw [B₂ e a b ha]
      have h1 := hd e he a ha b hb
      have h2 := hκ e.1 e.2
      rw [dite_eq_right e.2] at h2
      grind
    · exact ite_eq_right ha
  have B₄ : ∀ e, Act A e → ∀ a, (D.Q _).Ed (A _) a → ∀ b, c (.hh e a b) =
      B (.pr e a b) + B (.pr e ((D.Q _).par a) b) := fun e he a ha b => by
    have := sV e he a ha b
    rw [B₂ e _ b ha.1, B₂ e _ b ha.2.2]
    grind
  have B₅ : ∀ e, Act A e → ∀ b, (D.Q _).Ed (A _) b → ∀ a, c (.vv e a b) =
      B (.pr e a b) + B (.pr e a ((D.Q _).par b)) := fun e he b hb a => by
    have := sH e he b hb a
    rw [B₃ e he a _ hb.1, B₃ e he a _ hb.2.2]
    grind
  have B₆ : ∀ e, Act A e → ∀ a ∈ A _, ∀ b, c (.vv e a b) = D.cells.δ B (.vv e a b) := by
    intro e he a ha b
    change _ = B (.pr e a b) + B (vx e (some a) (nx (D.Q _) b))
    rw [B₂ e a b ha, nx]
    split_ifs with h
    · rw [vx, B₁, h, hV₀]
      grind
    · rw [vx, B₂ e a _ ha, hV e a b h]
      grind
  have B₇ : ∀ e, Act A e → ∀ b ∈ A _, ∀ a, c (.hh e a b) = D.cells.δ B (.hh e a b) := by
    intro e he b hb a
    change _ = B (.pr e a b) + B (vx e (nx (D.Q _) a) (some b))
    rw [B₃ e he a b hb, nx]
    split_ifs with h
    · rw [vx, B₁, h, hH₀]
      grind
    · rw [vx, B₃ e he _ b hb, hH e b a h]
      grind
  have B₈ : ∀ t a (h : a ≠ (D.Q t).r), c (.te t a h) = D.cells.δ B (.te t a h) := by
    intro t a h
    change _ = B (.tn t a) + B (.tn t ((D.Q t).par a))
    have := hβ t a h
    rw [dite_eq_right h] at this
    rw [B₁, B₁]
    grind
  have B₉ : ∀ x ∈ (sub A).S₁, (∀ e a b, x ≠ .dg e a b) → c x = D.cells.δ B x := by
    rintro (⟨t, a, h⟩ | ⟨e, a, b⟩ | ⟨e, a, b⟩ | ⟨e, a, b⟩ | e | e) hx hne
    · exact B₈ t a h
    · obtain ⟨he, h | h⟩ := hx
      · refine (B₄ e he a h b).trans ?_
        change _ = B (.pr e a b) + B (vx e (nx (D.Q _) a) (some b))
        rw [nx, ite_eq_right h.2.1, vx]
      · exact B₇ e he b h a
    · obtain ⟨he, h | h⟩ := hx
      · exact B₆ e he a h b
      · refine (B₅ e he b h a).trans ?_
        change _ = B (.pr e a b) + B (vx e (some a) (nx (D.Q _) b))
        rw [nx, ite_eq_right h.2.1, vx]
    · exact absurd rfl (hne e a b)
    · exact (hx : False).elim
    · exact (hx : False).elim
  refine ⟨B, fun x hx => ?_⟩
  by_cases h : ∃ e a b, x = .dg e a b
  · obtain ⟨e, a, b, rfl⟩ := h
    have h1 := hc (.lo e a b) hx
    have h2 := D.cells.δ'_δ B (.lo e a b)
    have h3 := (sub A).he (.lo e a b) hx
    rw [δ_lo] at h1 h2
    have h4 : c (vz e b (nx (D.Q _) a)) = D.cells.δ B (vz e b (nx (D.Q _) a)) :=
      B₉ _ (h3 0) (by
        intro e' a' b'
        cases nx (D.Q (D.up e)) a with
        | none => rw [vz]; split_ifs <;> exact fun h => nomatch h
        | some a => exact fun h => nomatch h)
    have h5 : c (.hh e a b) = D.cells.δ B (.hh e a b) := B₉ _ (h3 2) (fun _ _ _ h => nomatch h)
    rw [h4, h5] at h1
    grind
  · push Not at h
    exact B₉ x hx h

/-! ## The whole complex -/

/-- The whole glued complex is good. -/
lemma good_univ : (Sub.univ D.cells).Good := by
  have hu : ∀ t, (Set.univ : Set (D.N t)).Nonempty := fun t => ⟨(D.Q t).r, trivial⟩
  have hu' : ∀ e, Act (fun t => (Set.univ : Set (D.N t))) e := fun e => ⟨hu _, hu _⟩
  have hS := good_sub (D := D) (A := fun _ => Set.univ) (fun t _ => (D.Q t).isSubtree_univ) (by
    have : act (fun t => (Set.univ : Set (D.N t))) = Set.univ := Set.eq_univ_of_forall hu
    rw [this]
    exact D.R.isSubtree_univ)
  constructor
  · refine ⟨hS.1.1.imp fun _ _ => trivial, fun b hb => ?_⟩
    obtain ⟨z, hz⟩ := hS.1.1
    have h := hS.1.2 b fun x _ => hb x trivial
    have key : ∀ x, b x = b z := by
      rintro (⟨t, a⟩ | ⟨e, a, y⟩ | e)
      · exact h (.tn t a) trivial _ hz
      · exact h (.pr e a y) ⟨hu' e, Or.inl trivial⟩ _ hz
      · have h1 : b (.tn _ (D.Q (D.up e)).r) = b (.inf e) := F.eq_of_add (hb (.hr e) trivial)
        exact h1.symm.trans (h (.tn _ _) trivial _ hz)
    exact fun x _ y _ => (key x).trans (key y).symm
  intro c hc
  obtain ⟨b, hb⟩ := hS.2 c fun f _ => hc f trivial
  let B : D.V₀ → F := fun x => match x with
    | .inf e => c (.hr e) + b (.tn _ (D.Q (D.up e)).r)
    | .tn t a => b (.tn t a)
    | .pr e a y => b (.pr e a y)
  have b₀ : ∀ x ∈ (sub fun t => (Set.univ : Set (D.N t))).S₀, B x = b x := by
    rintro (⟨t, a⟩ | ⟨e, a, y⟩ | e) hx
    exacts [rfl, rfl, (hx : False).elim]
  have b₁ : ∀ x ∈ (sub fun t => (Set.univ : Set (D.N t))).S₁, c x = D.cells.δ B x := fun x hx => by
    rw [hb x hx, Cells.δ, Cells.δ, b₀ _ ((sub _).hs x hx), b₀ _ ((sub _).ht x hx)]
  have b₂ : ∀ e, c (.hr e) = D.cells.δ B (.hr e) := fun e => by
    change _ = b _ + (c (.hr e) + b _)
    grind
  have b₃ : ∀ e a y, c (.hh e a y) = D.cells.δ B (.hh e a y) := fun e a y =>
    b₁ _ ⟨hu' e, Or.inr trivial⟩
  have b₄ : ∀ e a y, c (.vv e a y) = D.cells.δ B (.vv e a y) := fun e a y =>
    b₁ _ ⟨hu' e, Or.inl trivial⟩
  have b₅ : ∀ e a y, c (hz e a y) = D.cells.δ B (hz e a y) := fun e a y => by
    cases y with
    | some y => exact b₃ e a y
    | none =>
      rw [hz]
      split_ifs with h
      · exact b₂ e
      · exact b₁ _ ⟨trivial, h, trivial⟩
  have b₆ : ∀ e a y, c (.dg e a y) = D.cells.δ B (.dg e a y) := fun e a y => by
    have h1 := hc (.hi e a y) trivial
    have h2 := D.cells.δ'_δ B (.hi e a y)
    rw [δ_hi] at h1 h2
    rw [b₅, b₄] at h1
    grind
  refine ⟨B, ?_⟩
  rintro (⟨t, a, h⟩ | ⟨e, a, y⟩ | ⟨e, a, y⟩ | ⟨e, a, y⟩ | e | e) -
  · exact b₁ _ ⟨trivial, h, trivial⟩
  · exact b₃ e a y
  · exact b₄ e a y
  · exact b₆ e a y
  · exact b₂ e
  · have h1 := hc (.lo e (D.Q _).r (D.Q _).r) trivial
    have h2 := D.cells.δ'_δ B (.lo e (D.Q _).r (D.Q _).r)
    rw [δ_lo, nx, ite_eq_left rfl, vz, dite_eq_left rfl] at h1 h2
    rw [b₃, b₆] at h1
    grind

/-- No nonzero chain of triangles is a cycle. -/
lemma injective [Fintype D.V₂] (w : D.V₂ → F) (hw : ∀ c, ∑ f, w f * D.cells.δ' c f = 0) : w = 0 := by
  have key : ∀ f₀, ∃ c, ∀ f, D.cells.δ' c f = if f = f₀ then 1 else 0 := by
    have h1 : ∀ e a₀ b₀, ∃ c, ∀ f, D.cells.δ' c f = if f = .hi e a₀ b₀ then 1 else 0 := by
      intro e a₀ b₀
      obtain ⟨d, hd₀, hd⟩ := (D.Q (D.up e)).exists_sum fun a => if a = a₀ then 1 else 0
      let c : D.V₁ → F := fun
        | .vv e' a b => if h : e' = e then
            if h ▸ b = b₀ then d (h ▸ a) else 0 else 0
        | .dg e' a b => if h : e' = e then
            if h ▸ b = b₀ then d (h ▸ a) + (if h ▸ a = a₀ then 1 else 0) else 0 else 0
        | _ => 0
      have hz0 : ∀ e a y, c (hz e a y) = 0 := fun e a y => by
        cases y with
        | some y => rfl
        | none => rw [hz]; split_ifs <;> rfl
      have vz0 : ∀ e y, c (vz e y none) = 0 := fun e y => by
        rw [vz]; split_ifs <;> rfl
      refine ⟨c, ?_⟩
      rintro (⟨e', a, b⟩ | ⟨e', a, b⟩)
      · rw [δ_lo, ite_eq_right (fun h => nomatch h)]
        by_cases he : e' = e
        · subst he
          by_cases hb : b = b₀
          · by_cases ha : a = (D.Q (D.up e')).r
            · rw [nx, ite_eq_left ha, vz0]
              simp only [c, hb, ha, hd₀, dite_true, ite_true]
              grind
            · rw [nx, ite_eq_right ha, vz]
              simp only [c, hb, hd a ha, dite_true, ite_true]
              grind
          · rw [nx]
            split_ifs
            · rw [vz0]; simp [c, hb]
            · simp [vz, c, hb]
        · rw [nx]
          split_ifs
          · rw [vz0]; simp [c, he]
          · simp [vz, c, he]
      · rw [δ_hi, hz0]
        by_cases he : e' = e
        · subst he
          by_cases hb : b = b₀
          · subst hb
            by_cases ha : a = a₀
            · subst ha
              simp only [c, dite_true, ite_true]
              grind
            · have : (V₂.hi e' a b : D.V₂) ≠ .hi e' a₀ b := fun h => ha (by injection h)
              simp only [c, dite_true, ite_true, ite_eq_right ha, ite_eq_right this]
              grind
          · have : (V₂.hi e' a b : D.V₂) ≠ .hi e' a₀ b₀ := fun h => hb (by injection h)
            simp [c, hb]
        · have : (V₂.hi e' a b : D.V₂) ≠ .hi e a₀ b₀ := fun h => he (by injection h)
          simp [c, he, this]
    rintro (⟨e, a, b⟩ | ⟨e, a, b⟩)
    · obtain ⟨c, hc⟩ := h1 e a b
      refine ⟨fun x => c x + if x = .dg e a b then 1 else 0, fun f => ?_⟩
      have h2 : D.cells.δ' (fun x => c x + if x = .dg e a b then 1 else 0) f =
          D.cells.δ' c f + D.cells.δ' (fun x => if x = .dg e a b then 1 else 0) f := by
        simp only [Cells.δ']; ring
      have hzd : ∀ e' a' y, hz (D := D) e' a' y ≠ .dg e a b := fun e' a' y => by
        cases y with
        | some y => exact fun h => nomatch h
        | none => rw [hz]; split_ifs <;> exact fun h => nomatch h
      have vzd : ∀ e' a' y, vz (D := D) e' a' y ≠ .dg e a b := fun e' a' y => by
        cases y with
        | some y => exact fun h => nomatch h
        | none => rw [vz]; split_ifs <;> exact fun h => nomatch h
      rw [h2, hc]
      rcases f with ⟨e', a', b'⟩ | ⟨e', a', b'⟩
      · rw [δ_lo]
        simp [vzd]
      · rw [δ_hi]
        simp [hzd, F.add_self]
    · exact h1 e a b
  ext f₀
  obtain ⟨c, hc⟩ := key f₀
  simpa [hc] using hw c

end Glue

end TreeTreewidthGrids
