import Conjectures.TreeAlphaFragileIndependenceDegeneracy.Construct
import Conjectures.TreeAlphaFragileIndependenceDegeneracy.Fragile
import Mathlib.Algebra.Ring.Parity
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Complete bipartite graphs on surfaces

By Ringel's theorems `K_{n,n}` embeds in a surface of Euler genus `⌈(n-2)²/2⌉` if `n ≥ 2`. This file proves
this with explicit corners at the vertices. The surface may be non-orientable.

* `isMapGraph_of_corners`: an embedding of a complete bipartite graph from the corners at its vertices.
* `exists_matchings`: three perfect matchings of `2k` points such that the union of any two of them is a
  Hamiltonian cycle.
* `isMapGraph_even`, `isMapGraph_odd`: the embeddings of `K_{2k,2k}` and `K_{2k+1,2k+1}`.
* `isMapGraph_completeBipartite`: `K_{n,n}` is a `g`-map graph if `(n - 2)² ≤ 2 g`.
* `exists_cliqueCoverDegeneracy_ge`: the lower bound in Proposition 3.
-/

namespace TreeAlphaFragileIndependenceDegeneracy

open SimpleGraph
open scoped Classical

/-! ## Corners at one vertex -/

/-- The other side. -/
def flipSide {α : Type*} (p : α × Bool) : α × Bool := (p.1, !p.2)

/-- The corners at a vertex with set `α` of incident edges: an involution without fixed points on the
sides of these edges that gives a single cycle. -/
structure IsCorner {α : Type*} (c : α × Bool → α × Bool) : Prop where
  invol : ∀ a, c (c a) = a
  ne : ∀ a, c a ≠ a
  total : ∀ a b, orb c flipSide a b

lemma orb_symm_total {α : Type*} {N N' : α → α} (h : ∀ a b, orb N N' a b) (a b : α) :
    orb N' N a b := of_orb (fun a => orb_right a) (fun a => orb_left a) (h a b)

/-- It is enough to connect the flags `(a, true)`. -/
lemma total_of_true {α : Type*} {c : α × Bool → α × Bool}
    (h : ∀ a b, orb c flipSide (a, true) (b, true)) (a b : α × Bool) : orb c flipSide a b := by
  have key : ∀ a : α × Bool, orb c flipSide a (a.1, true) := by
    rintro ⟨a, s⟩
    cases s
    · exact orb_right (σ := c) (τ := flipSide) (a, false)
    · exact (orb _ _).refl' _
  exact (orb _ _).trans' (key a) ((orb _ _).trans' (h _ _) ((orb _ _).symm' (key b)))

/-- The corners given by two perfect matchings `N` and `N'` of the edges. -/
def pairCorner {α : Type*} (N N' : α → α) (p : α × Bool) : α × Bool :=
  if p.2 then (N p.1, true) else (N' p.1, false)

lemma isCorner_pair {α : Type*} {N N' : α → α} (h1 : ∀ a, N (N a) = a) (h2 : ∀ a, N a ≠ a)
    (h1' : ∀ a, N' (N' a) = a) (h2' : ∀ a, N' a ≠ a) (h : ∀ a b, orb N N' a b) :
    IsCorner (pairCorner N N') := by
  refine ⟨?_, ?_, total_of_true fun a b => ?_⟩
  · rintro ⟨a, s⟩; cases s <;> simp [pairCorner, h1, h1']
  · rintro ⟨a, s⟩; cases s <;> simp [pairCorner, h2, h2']
  · refine of_orb (r := Setoid.comap (fun a => (a, true)) (orb (pairCorner N N') flipSide))
      (fun a => orb_left (σ := pairCorner N N') (τ := flipSide) (a, true)) (fun a => ?_) (h a b)
    refine (orb (pairCorner N N') flipSide).trans' (orb_right (a, true))
      ((orb (pairCorner N N') flipSide).trans' (orb_left (a, false)) (orb_right (N' a, false)))

/-- The next element of `Fin n` in the cyclic order. -/
def nxt {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val + 1 = n then 0 else i.val + 1, by have := i.isLt; split_ifs <;> omega⟩

/-- The previous element of `Fin n` in the cyclic order. -/
def prv {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by have := i.isLt; split_ifs <;> omega⟩

lemma nxt_prv {n : ℕ} (i : Fin n) : nxt (prv i) = i := by
  have := i.isLt
  ext
  by_cases h : i.val = 0
  · simp only [nxt, prv, h, ite_true]; split_ifs <;> omega
  · simp only [nxt, prv, h, ite_false]; split_ifs <;> omega

lemma prv_nxt {n : ℕ} (i : Fin n) : prv (nxt i) = i := by
  have := i.isLt
  ext
  by_cases h : i.val + 1 = n
  · simp only [nxt, prv, h, ite_true]; omega
  · simp only [nxt, prv, h, ite_false]; rw [ite_eq_right (by omega)]; omega

/-- The corners for the cyclic order of `Fin n`. The side `true` is the side towards the next
element. -/
def ringCorner {n : ℕ} (p : Fin n × Bool) : Fin n × Bool :=
  if p.2 then (nxt p.1, false) else (prv p.1, true)

lemma isCorner_ring (n : ℕ) : IsCorner (ringCorner (n := n)) := by
  refine ⟨?_, ?_, total_of_true fun a b => ?_⟩
  · rintro ⟨a, s⟩; cases s <;> simp [ringCorner, nxt_prv, prv_nxt]
  · rintro ⟨a, s⟩; cases s <;> simp [ringCorner]
  · have key : ∀ m (h : m < n), orb (ringCorner (n := n)) flipSide (⟨0, by omega⟩, true)
        (⟨m, h⟩, true) := by
      intro m
      induction m with
      | zero => exact fun _ => (orb _ _).refl' _
      | succ m ih =>
        intro h
        refine (orb _ _).trans' (ih (by omega)) ((orb _ _).trans' (orb_left _) ?_)
        have h1 : ringCorner ((⟨m, by omega⟩ : Fin n), true) = (⟨m + 1, h⟩, false) := by
          simp only [ringCorner, nxt]
          refine Prod.ext (Fin.ext ?_) rfl
          simp only [ite_true]
          exact ite_eq_right (by omega)
        rw [h1]
        exact orb_right (σ := ringCorner) (τ := flipSide) (⟨m + 1, h⟩, false)
    exact (orb _ _).trans' ((orb _ _).symm' (key a.1 a.2)) (key b.1 b.2)

/-- The corners that arise from two perfect matchings `P` and `Q` of `Option α` when `none` is
contracted. Here `pn` and `qn` are the partners of `none`. -/
def contractCorner {α : Type*} (P Q : Option α → Option α) (pn qn : α) (p : α × Bool) : α × Bool :=
  if p.2 then (P (some p.1)).elim (qn, false) (·, true) else (Q (some p.1)).elim (pn, true) (·, false)

section Contract

variable {α : Type*} {P Q : Option α → Option α} {pn qn : α}

lemma contract_true (x : α) :
    contractCorner P Q pn qn (x, true) = (P (some x)).elim (qn, false) (·, true) := rfl

lemma contract_false (x : α) :
    contractCorner P Q pn qn (x, false) = (Q (some x)).elim (pn, true) (·, false) := rfl

lemma isCorner_contract (h1 : ∀ a, P (P a) = a) (h2 : ∀ a, P a ≠ a) (h1' : ∀ a, Q (Q a) = a)
    (h2' : ∀ a, Q a ≠ a) (h : ∀ a b, orb P Q a b) (hp : P none = some pn) (hq : Q none = some qn) :
    IsCorner (contractCorner P Q pn qn) := by
  have hp' : ∀ x, P (some x) = none → x = pn := fun x hx => by
    have := h1 (some x); rw [hx, hp] at this; exact (Option.some.inj this).symm
  have hq' : ∀ x, Q (some x) = none → x = qn := fun x hx => by
    have := h1' (some x); rw [hx, hq] at this; exact (Option.some.inj this).symm
  have hpp : P (some pn) = none := by rw [← hp, h1]
  have hqq : Q (some qn) = none := by rw [← hq, h1']
  refine ⟨?_, ?_, total_of_true fun a b => ?_⟩
  · rintro ⟨x, s⟩
    cases s
    · rw [contract_false]
      rcases hx : Q (some x) with _ | z
      · rw [Option.elim, contract_true, hpp, hq' x hx]; rfl
      · rw [Option.elim, contract_false, ← hx, h1']; rfl
    · rw [contract_true]
      rcases hx : P (some x) with _ | z
      · rw [Option.elim, contract_false, hqq, hp' x hx]; rfl
      · rw [Option.elim, contract_true, ← hx, h1]; rfl
  · rintro ⟨x, s⟩ he
    cases s
    · rw [contract_false] at he
      rcases hx : Q (some x) with _ | z <;> rw [hx, Option.elim] at he
      · simp at he
      · exact h2' _ (hx.trans (congrArg some (congrArg Prod.fst he)))
    · rw [contract_true] at he
      rcases hx : P (some x) with _ | z <;> rw [hx, Option.elim] at he
      · simp at he
      · exact h2 _ (hx.trans (congrArg some (congrArg Prod.fst he)))
  · set c := contractCorner P Q pn qn with hc
    let f : Option α → α × Bool := fun o => o.elim (pn, true) (·, true)
    refine of_orb (r := Setoid.comap f (orb c flipSide)) ?_ ?_ (h (some a) (some b))
    · rintro (_ | x)
      · show orb c flipSide (f none) (f (P none))
        rw [hp]; exact (orb _ _).refl' _
      · show orb c flipSide (f (some x)) (f (P (some x)))
        rcases hx : P (some x) with _ | z
        · rw [hp' x hx]; exact (orb _ _).refl' _
        · have := orb_left (σ := c) (τ := flipSide) (x, true)
          rwa [hc, contract_true, hx] at this
    · have key : ∀ x, orb c flipSide (f (some x)) (f (Q (some x))) := by
        intro x
        have h3 := orb_left (σ := c) (τ := flipSide) (x, false)
        rw [hc, contract_false, ← hc] at h3
        refine (orb _ _).trans' (orb_right (x, true)) ((orb _ _).trans' h3 ?_)
        rcases hx : Q (some x) with _ | z
        · exact (orb _ _).refl' _
        · exact orb_right (σ := c) (τ := flipSide) (z, false)
      rintro (_ | x)
      · show orb c flipSide (f none) (f (Q none))
        have := (orb _ _).symm' (key qn)
        rwa [hqq, ← hq] at this
      · exact key x

end Contract

/-- The corners that arise from two perfect matchings `N` and `N'` of `Option α` when `none` is replaced by
two consecutive edges, `inr t` and `inr !t`. Here `a` and `a'` are the partners of `none`. -/
def expandCorner {α : Type*} (N N' : Option α → Option α) (a a' : α) (t : Bool)
    (p : (α ⊕ Bool) × Bool) : (α ⊕ Bool) × Bool :=
  match p with
  | (.inl p, true) => (N (some p)).elim (.inr t, true) (.inl ·, true)
  | (.inl p, false) => (N' (some p)).elim (.inr !t, true) (.inl ·, false)
  | (.inr b, true) => if b = t then (.inl a, true) else (.inl a', false)
  | (.inr b, false) => (.inr !b, false)

section Expand

variable {α : Type*} {N N' : Option α → Option α} {a a' : α} {t : Bool}

lemma isCorner_expand (h1 : ∀ a, N (N a) = a) (h2 : ∀ a, N a ≠ a) (h1' : ∀ a, N' (N' a) = a)
    (h2' : ∀ a, N' a ≠ a) (h : ∀ a b, orb N N' a b) (ha : N none = some a) (ha' : N' none = some a') :
    IsCorner (expandCorner N N' a a' t) := by
  have hN : ∀ x, N (some x) = none → x = a := fun x hx => by
    have := h1 (some x); rw [hx, ha] at this; exact (Option.some.inj this).symm
  have hN' : ∀ x, N' (some x) = none → x = a' := fun x hx => by
    have := h1' (some x); rw [hx, ha'] at this; exact (Option.some.inj this).symm
  have haa : N (some a) = none := by rw [← ha, h1]
  have haa' : N' (some a') = none := by rw [← ha', h1']
  have e1 : ∀ x, expandCorner N N' a a' t (.inl x, true) =
    (N (some x)).elim (.inr t, true) (.inl ·, true) := fun _ => rfl
  have e2 : ∀ x, expandCorner N N' a a' t (.inl x, false) =
    (N' (some x)).elim (.inr !t, true) (.inl ·, false) := fun _ => rfl
  have e3 : expandCorner N N' a a' t (.inr t, true) = (.inl a, true) := by simp [expandCorner]
  have e4 : expandCorner N N' a a' t (.inr !t, true) = (.inl a', false) := by simp [expandCorner]
  have e5 : ∀ b, expandCorner N N' a a' t (.inr b, false) = (.inr !b, false) := fun _ => rfl
  have ht : ∀ b, b = t ∨ b = !t := by cases t <;> decide
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x | b, s⟩
    · cases s
      · rw [e2]
        rcases hx : N' (some x) with _ | z
        · rw [Option.elim, e4, hN' x hx]
        · rw [Option.elim, e2, ← hx, h1']; rfl
      · rw [e1]
        rcases hx : N (some x) with _ | z
        · rw [Option.elim, e3, hN x hx]
        · rw [Option.elim, e1, ← hx, h1]; rfl
    · cases s
      · rw [e5, e5, Bool.not_not]
      · rcases ht b with rfl | rfl
        · rw [e3, e1, haa]; rfl
        · rw [e4, e2, haa']; rfl
  · rintro ⟨x | b, s⟩ he
    · cases s
      · rw [e2] at he
        rcases hx : N' (some x) with _ | z <;> rw [hx, Option.elim] at he
        · simp at he
        · exact h2' _ (hx.trans (congrArg some (Sum.inl.inj (congrArg Prod.fst he))))
      · rw [e1] at he
        rcases hx : N (some x) with _ | z <;> rw [hx, Option.elim] at he
        · simp at he
        · exact h2 _ (hx.trans (congrArg some (Sum.inl.inj (congrArg Prod.fst he))))
    · cases s
      · rw [e5] at he; simp at he
      · rcases ht b with rfl | rfl
        · rw [e3] at he; simp at he
        · rw [e4] at he; simp at he
  · set c := expandCorner N N' a a' t with hc
    let f : Option α → (α ⊕ Bool) × Bool := fun o => o.elim (.inr t, true) (.inl ·, true)
    have hnew : orb c flipSide (Sum.inr t, true) (Sum.inr !t, true) := by
      refine (orb _ _).trans' (orb_right (Sum.inr t, true)) ?_
      have h3 := orb_left (σ := c) (τ := flipSide) (Sum.inr t, false)
      rw [e5] at h3
      exact (orb _ _).trans' h3 (orb_right (Sum.inr !t, false))
    have hf : ∀ x y, orb c flipSide (f x) (f y) := by
      intro x y
      refine of_orb (r := Setoid.comap f (orb c flipSide)) ?_ ?_ (h x y)
      · have key : ∀ x, orb c flipSide (f (some x)) (f (N (some x))) := by
          intro x
          have := orb_left (σ := c) (τ := flipSide) (Sum.inl x, true)
          rw [e1] at this
          rcases hx : N (some x) with _ | z <;> rwa [hx] at this
        rintro (_ | x)
        · show orb c flipSide (f none) (f (N none))
          have := (orb _ _).symm' (key a)
          rwa [haa, ← ha] at this
        · exact key x
      · have key : ∀ x, orb c flipSide (f (some x)) (f (N' (some x))) := by
          intro x
          have h3 := orb_left (σ := c) (τ := flipSide) (Sum.inl x, false)
          rw [e2] at h3
          refine (orb _ _).trans' (orb_right (Sum.inl x, true)) ((orb _ _).trans' h3 ?_)
          rcases hx : N' (some x) with _ | z
          · exact (orb _ _).symm' hnew
          · exact orb_right (σ := c) (τ := flipSide) (Sum.inl z, false)
        rintro (_ | x)
        · show orb c flipSide (f none) (f (N' none))
          have := (orb _ _).symm' (key a')
          rwa [haa', ← ha'] at this
        · exact key x
    have hall : ∀ x : α ⊕ Bool, orb c flipSide (f none) (x, true) := by
      rintro (x | b)
      · exact hf none (some x)
      · rcases ht b with rfl | rfl
        · exact (orb _ _).refl' _
        · exact hnew
    exact total_of_true fun x y => (orb _ _).trans' ((orb _ _).symm' (hall x)) (hall y)

end Expand

/-! ## Embeddings of complete bipartite graphs -/

section Bipartite

variable {X Y : Type}

/-- The flags of a complete bipartite graph: an edge, an end (`true` for the end in `X`) and a side. -/
noncomputable def bipFlag (X Y : Type) :
    X × Y × Bool × Bool ≃ Flag (completeBipartiteGraph X Y) :=
  Equiv.ofBijective (fun p => (if p.2.2.1 then ⟨(.inl p.1, .inr p.2.1), by simp⟩ else
    ⟨(.inr p.2.1, .inl p.1), by simp⟩, p.2.2.2)) (by
    constructor
    · rintro ⟨x, y, b, s⟩ ⟨x', y', b', s'⟩ h
      have h1 := congrArg (fun f : Flag (completeBipartiteGraph X Y) => f.1.fst) h
      have h2 := congrArg (fun f : Flag (completeBipartiteGraph X Y) => f.1.snd) h
      have h3 : s = s' := congrArg Prod.snd h
      cases b <;> cases b' <;> simp at h1 h2 <;> simp [h1, h2, h3]
    · rintro ⟨⟨⟨p, q⟩, h⟩, s⟩
      rcases p with x | y <;> rcases q with x' | y'
      · simp at h
      · exact ⟨(x, y', true, s), rfl⟩
      · exact ⟨(x', y, false, s), rfl⟩
      · simp at h)

/-- An embedding of a complete bipartite graph is given by the corners `cx x` at the vertices of `X` and
`cy y` at the vertices of `Y`. A labelling `l` of the sides of the edges that is constant on faces gives a
lower bound for the number of faces. -/
lemma isMapGraph_of_corners [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] {L : Type}
    (cx : X → Y × Bool → Y × Bool) (cy : Y → X × Bool → X × Bool) (hx : ∀ x, IsCorner (cx x))
    (hy : ∀ y, IsCorner (cy y)) (l : X → Y × Bool → L) (hl1 : ∀ x p, l x (cx x p) = l x p)
    (hl2 : ∀ y p, l (cy y p).1 (y, (cy y p).2) = l p.1 (y, p.2)) {g : ℕ}
    (h : Nat.card X * Nat.card Y + 2 ≤ Nat.card X + Nat.card Y +
      Nat.card (Set.range fun p : X × Y × Bool => l p.1 p.2) + g) :
    IsMapGraph g (completeBipartiteGraph X Y) := by
  let κ : X × Y × Bool × Bool → X × Y × Bool × Bool := fun p =>
    if p.2.2.1 then (p.1, (cx p.1 (p.2.1, p.2.2.2)).1, true, (cx p.1 (p.2.1, p.2.2.2)).2) else
      ((cy p.2.1 (p.1, p.2.2.2)).1, p.2.1, false, (cy p.2.1 (p.1, p.2.2.2)).2)
  let side : X × Y × Bool × Bool → X × Y × Bool × Bool := fun p => (p.1, p.2.1, p.2.2.1, !p.2.2.2)
  let other : X × Y × Bool × Bool → X × Y × Bool × Bool := fun p =>
    (p.1, p.2.1, !p.2.2.1, p.2.2.2)
  have hside : ∀ a, otherSide (bipFlag X Y a) = bipFlag X Y (side a) := fun _ => rfl
  have hother : ∀ a, otherEnd (bipFlag X Y a) = bipFlag X Y (other a) := by
    rintro ⟨x, y, b, s⟩; cases b <;> rfl
  have h1 : ∀ a, κ (κ a) = a := by
    rintro ⟨x, y, b, s⟩
    cases b <;> simp [κ, (hx x).invol, (hy y).invol]
  have h2 : ∀ a, κ a ≠ a := by
    rintro ⟨x, y, b, s⟩ he
    cases b
    · exact (hy y).ne (x, s) (Prod.ext (congrArg (fun p : X × Y × Bool × Bool => p.1) he)
        (congrArg (fun p : X × Y × Bool × Bool => p.2.2.2) he))
    · exact (hx x).ne (y, s) (Prod.ext (congrArg (fun p : X × Y × Bool × Bool => p.2.1) he)
        (congrArg (fun p : X × Y × Bool × Bool => p.2.2.2) he))
  have h3 : ∀ a, (bipFlag X Y (κ a)).1.fst = (bipFlag X Y a).1.fst := by
    rintro ⟨x, y, b, s⟩; cases b <;> rfl
  have h4 : ∀ a b, (bipFlag X Y a).1.fst = (bipFlag X Y b).1.fst → orb κ side a b := by
    rintro ⟨x, y, b, s⟩ ⟨x', y', b', s'⟩ he
    cases b <;> cases b'
    · obtain rfl : y = y' := Sum.inr.inj he
      exact of_orb (r := Setoid.comap (fun p : X × Bool => (p.1, y, false, p.2)) (orb κ side))
        (fun a => orb_left (σ := κ) (τ := side) (a.1, y, false, a.2))
        (fun a => orb_right (σ := κ) (τ := side) (a.1, y, false, a.2))
        ((hy y).total (x, s) (x', s'))
    · cases he
    · cases he
    · obtain rfl : x = x' := Sum.inl.inj he
      exact of_orb (r := Setoid.comap (fun p : Y × Bool => (x, p.1, true, p.2)) (orb κ side))
        (fun a => orb_left (σ := κ) (τ := side) (x, a.1, true, a.2))
        (fun a => orb_right (σ := κ) (τ := side) (x, a.1, true, a.2))
        ((hx x).total (y, s) (y', s'))
  have h5 := CellularEmbedding.card_range_le (bipFlag X Y) κ side other hside hother h1 h2 h3 h4
    (fun p => l p.1 (p.2.1, p.2.2.2)) (by
      rintro ⟨x, y, b, s⟩
      cases b
      · exact hl2 y (x, s)
      · exact hl1 x (y, s)) fun _ => rfl
  have h6 : (Set.range fun p : X × Y × Bool × Bool => l p.1 (p.2.1, p.2.2.2)) =
      Set.range fun p : X × Y × Bool => l p.1 p.2 := by
    ext z
    exact ⟨fun ⟨p, hp⟩ => ⟨(p.1, p.2.1, p.2.2.2), hp⟩, fun ⟨p, hp⟩ => ⟨(p.1, p.2.1, true, p.2.2), hp⟩⟩
  rw [h6] at h5
  refine isMapGraph_of_embedding (CellularEmbedding.ofData (bipFlag X Y) κ side hside h1 h2 h3 h4)
    ?_ ?_
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine (connected_iff_exists_forall_reachable _).2 ⟨.inl x₀, ?_⟩
    have h7 : ∀ y, (completeBipartiteGraph X Y).Reachable (.inl x₀) (.inr y) := fun y =>
      Adj.reachable (by simp)
    rintro (x | y)
    · exact (h7 y₀).trans (Adj.reachable (by simp))
    · exact h7 y
  · have h7 : Nat.card (completeBipartiteGraph X Y).edgeSet ≤ Nat.card X * Nat.card Y := by
      rw [← Nat.card_prod]
      refine Nat.card_le_card_of_surjective (fun p : X × Y =>
        (⟨s(.inl p.1, .inr p.2), by simp⟩ : (completeBipartiteGraph X Y).edgeSet)) ?_
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ p q =>
        rcases p with x | y <;> rcases q with x' | y'
        · simp at he
        · exact ⟨(x, y'), rfl⟩
        · exact ⟨(x', y), Subtype.ext Sym2.eq_swap⟩
        · simp at he
    rw [Nat.card_sum]
    omega

end Bipartite

/-! ## Three perfect matchings -/

/-- Three perfect matchings `A`, `B`, `C` of `2k` points such that the union of any two of them is a
Hamiltonian cycle. The matchings `A` and `B` consist of alternate edges of the cycle `0, 1, …, 2k-1`. For
`k ≥ 2` the matching `C` consists of the pairs `{0, 2}`, `{2k-3, 2k-1}` and `{j, j+3}` for the odd numbers
`j ≤ 2k-5`. -/
lemma exists_matchings {k : ℕ} (hk : 1 ≤ k) : ∃ A B C : Fin (2 * k) → Fin (2 * k),
    (∀ j, (A j).val = if j.val % 2 = 0 then j.val + 1 else j.val - 1) ∧
    (∀ j, (B j).val = if j.val = 0 then 2 * k - 1 else if j.val = 2 * k - 1 then 0 else
      if j.val % 2 = 1 then j.val + 1 else j.val - 1) ∧
    ((∀ j, A (A j) = j) ∧ (∀ j, A j ≠ j)) ∧ ((∀ j, B (B j) = j) ∧ (∀ j, B j ≠ j)) ∧
    ((∀ j, C (C j) = j) ∧ (∀ j, C j ≠ j)) ∧
    (∀ a b, orb A B a b) ∧ (∀ a b, orb A C a b) ∧ (∀ a b, orb B C a b) := by
  let A : Fin (2 * k) → Fin (2 * k) := fun j =>
    ⟨if j.val % 2 = 0 then j.val + 1 else j.val - 1, by have := j.isLt; split_ifs <;> omega⟩
  let B : Fin (2 * k) → Fin (2 * k) := fun j =>
    ⟨if j.val = 0 then 2 * k - 1 else if j.val = 2 * k - 1 then 0 else
      if j.val % 2 = 1 then j.val + 1 else j.val - 1, by have := j.isLt; split_ifs <;> omega⟩
  let C : Fin (2 * k) → Fin (2 * k) := fun j =>
    ⟨if k = 1 then 1 - j.val else if j.val = 0 then 2 else if j.val = 2 then 0 else
      if j.val = 2 * k - 1 then 2 * k - 3 else if j.val = 2 * k - 3 then 2 * k - 1 else
      if j.val % 2 = 1 then j.val + 3 else j.val - 3, by have := j.isLt; split_ifs <;> omega⟩
  have hA : ∀ j, (A j).val = if j.val % 2 = 0 then j.val + 1 else j.val - 1 := fun _ => rfl
  have hB : ∀ j, (B j).val = if j.val = 0 then 2 * k - 1 else if j.val = 2 * k - 1 then 0 else
      if j.val % 2 = 1 then j.val + 1 else j.val - 1 := fun _ => rfl
  have hC : ∀ j, (C j).val = if k = 1 then 1 - j.val else if j.val = 0 then 2 else
      if j.val = 2 then 0 else
      if j.val = 2 * k - 1 then 2 * k - 3 else if j.val = 2 * k - 3 then 2 * k - 1 else
      if j.val % 2 = 1 then j.val + 3 else j.val - 3 := fun _ => rfl
  -- it is enough to connect all points to `0`
  have total : ∀ {σ τ : Fin (2 * k) → Fin (2 * k)},
      (∀ m (h : m < 2 * k), orb σ τ ⟨m, h⟩ ⟨0, by omega⟩) → ∀ a b, orb σ τ a b :=
    fun h a b => (orb _ _).trans' (h a.1 a.2) ((orb _ _).symm' (h b.1 b.2))
  have hl : ∀ {σ τ : Fin (2 * k) → Fin (2 * k)} (a b : Fin (2 * k)), (σ a).val = b.val →
      orb σ τ a b := fun a b h => Fin.ext h ▸ orb_left a
  have hr : ∀ {σ τ : Fin (2 * k) → Fin (2 * k)} (a b : Fin (2 * k)), (τ a).val = b.val →
      orb σ τ a b := fun a b h => Fin.ext h ▸ orb_right a
  refine ⟨A, B, C, hA, hB, ⟨fun j => Fin.ext ?_, fun j h => ?_⟩, ⟨fun j => Fin.ext ?_, fun j h => ?_⟩,
    ⟨fun j => Fin.ext ?_, fun j h => ?_⟩, total ?_, total ?_, total ?_⟩
  · have := j.isLt; have h1 := hA j; rw [hA (A j)]; split_ifs at h1 ⊢ <;> omega
  · have := congrArg Fin.val h; rw [hA] at this; split_ifs at this <;> omega
  · have := j.isLt; have h1 := hB j; rw [hB (B j)]; split_ifs at h1 ⊢ <;> omega
  · have := congrArg Fin.val h; rw [hB] at this; have := j.isLt; split_ifs at * <;> omega
  · have := j.isLt; have h1 := hC j; rw [hC (C j)]; split_ifs at h1 ⊢ <;> omega
  · have := congrArg Fin.val h; rw [hC] at this; have := j.isLt; split_ifs at * <;> omega
  · intro m
    induction m with
    | zero => exact fun _ => (orb _ _).refl' _
    | succ m ih =>
      intro h
      refine (orb _ _).trans' ?_ (ih (by omega))
      by_cases hm : m % 2 = 0
      · refine hl _ _ ?_
        rw [hA]; dsimp only; split_ifs <;> omega
      · refine hr _ _ ?_
        rw [hB]; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]; omega
  · intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro h
      by_cases h0 : m = 0
      · subst h0; exact (orb _ _).refl' _
      by_cases h1 : m % 2 = 1
      · refine (orb _ _).trans' (hl _ ⟨m - 1, by omega⟩ ?_) (ih (m - 1) (by omega) (by omega))
        rw [hA]; dsimp only; split_ifs <;> omega
      by_cases h2 : m = 2
      · subst h2
        refine hr _ _ ?_
        rw [hC]; dsimp only; split_ifs <;> omega
      · refine (orb _ _).trans' (hr _ ⟨m - 3, by omega⟩ ?_) (ih (m - 3) (by omega) (by omega))
        rw [hC]; dsimp only; split_ifs <;> omega
  · have even : ∀ m (h : m < 2 * k), m % 2 = 0 → orb B C ⟨m, h⟩ ⟨0, by omega⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro h h1
        by_cases h0 : m = 0
        · subst h0; exact (orb _ _).refl' _
        by_cases h2 : m = 2
        · subst h2
          refine hr _ _ ?_
          rw [hC]; dsimp only; split_ifs <;> omega
        · refine (orb _ _).trans' (hr _ ⟨m - 3, by omega⟩ ?_)
            ((orb _ _).trans' (hl _ ⟨m - 2, by omega⟩ ?_) (ih (m - 2) (by omega) (by omega)
              (by omega)))
          · rw [hC]; dsimp only; split_ifs <;> omega
          · rw [hB]; dsimp only; split_ifs <;> omega
    intro m h
    by_cases h1 : m % 2 = 0
    · exact even m h h1
    by_cases h2 : m = 2 * k - 1
    · refine hl _ _ ?_
      rw [hB]; dsimp only; split_ifs <;> omega
    · refine (orb _ _).trans' (hl _ ⟨m + 1, by omega⟩ ?_) (even (m + 1) (by omega) (by omega))
      rw [hB]; dsimp only; split_ifs <;> omega

/-- The pairs of a perfect matching: there are at least half as many as points. -/
lemma card_le_classes {α : Type*} [Finite α] {N : α → α} (hN : ∀ a, N (N a) = a) :
    Nat.card α ≤ 2 * classes (orb N N) := by
  have : Finite (Quotient (orb N N)) := Quotient.finite _
  have h : Function.Surjective fun p : Quotient (orb N N) × Bool =>
      if p.2 then p.1.out else N p.1.out := by
    intro a
    have h1 : orb N N (Quotient.mk (orb N N) a).out a := Quotient.mk_out (s := orb N N) a
    have h2 : ∀ {a b}, orb N N a b → b = a ∨ b = N a := by
      intro a b h
      refine (orb_iff (σ := N) (τ := N) (p := fun b => b = a ∨ b = N a) ?_ ?_ h).1 (Or.inl rfl) <;>
      · intro b
        constructor
        · rintro (rfl | rfl)
          · exact Or.inr rfl
          · exact Or.inl (hN a)
        · rintro (h | h)
          · exact Or.inr (by rw [← h, hN])
          · exact Or.inl (by rw [← hN b, h, hN])
    rcases h2 h1 with h3 | h3
    · exact ⟨(Quotient.mk _ a, true), h3.symm⟩
    · exact ⟨(Quotient.mk _ a, false), h3.symm⟩
  have := Nat.card_le_card_of_surjective _ h
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm] at this

/-! ## The embeddings -/

/-- The matching `N i` on the second coordinate of the pairs `(i, t)`. -/
def fibre {α β : Type*} (N : α → β → β) (p : α × β) : α × β := (p.1, N p.1 p.2)

/-- `K_{2k,2k}` is a `2(k-1)²`-map graph. -/
lemma isMapGraph_even {k g : ℕ} (hk : 1 ≤ k) (hg : 4 * k ^ 2 + 2 ≤ 4 * k + 2 * k ^ 2 + g) :
    IsMapGraph g (completeBipartiteGraph (Fin (2 * k)) (Fin (2 * k))) := by
  obtain ⟨A, B, -, -, -, ⟨hA, hA'⟩, ⟨hB, hB'⟩, -, hAB, -, -⟩ := exists_matchings hk
  let N : Fin (2 * k) → Fin (2 * k) → Fin (2 * k) := fun i => if i.val % 2 = 0 then A else B
  have hN : ∀ i y, N i (N i y) = y := fun i y => by simp only [N]; split_ifs <;> simp [hA, hB]
  have hN' : ∀ i y, N i y ≠ y := fun i y => by simp only [N]; split_ifs <;> simp [hA', hB']
  have hNN : ∀ i a b, orb (N i) (N (prv i)) a b := by
    intro i
    have h1 : (prv i).val = if i.val = 0 then 2 * k - 1 else i.val - 1 := rfl
    by_cases h : i.val % 2 = 0
    · have h2 : ¬ (prv i).val % 2 = 0 := by rw [h1]; split_ifs <;> omega
      rw [show N i = A from ite_eq_left h, show N (prv i) = B from ite_eq_right h2]; exact hAB
    · have h2 : (prv i).val % 2 = 0 := by rw [h1]; split_ifs <;> omega
      rw [show N i = B from ite_eq_right h, show N (prv i) = A from ite_eq_left h2]
      exact orb_symm_total hAB
  have hν : ∀ p, fibre N (fibre N p) = p := fun p => Prod.ext rfl (hN _ _)
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  refine isMapGraph_of_corners (L := Quotient (orb (fibre N) (fibre N)))
    (fun i => pairCorner (N i) (N (prv i))) (fun _ => ringCorner)
    (fun i => isCorner_pair (hN i) (hN' i) (hN _) (hN' _) (hNN i)) (fun _ => isCorner_ring _)
    (fun i p => Quotient.mk _ (if p.2 then i else prv i, p.1)) ?_ ?_ ?_
  · rintro i ⟨y, s⟩
    cases s
    · exact Quotient.sound ((orb _ _).symm' (orb_left (σ := fibre N) (τ := fibre N) (prv i, y)))
    · exact Quotient.sound ((orb _ _).symm' (orb_left (σ := fibre N) (τ := fibre N) (i, y)))
  · rintro y ⟨i, s⟩
    cases s
    · rfl
    · simp [ringCorner, prv_nxt]
  · rw [Set.range_eq_univ.2 fun q => by
      obtain ⟨⟨i, y⟩, rfl⟩ := Quotient.exists_rep q; exact ⟨(i, y, true), rfl⟩]
    rw [Nat.card_congr (Equiv.Set.univ _)]
    have h1 := card_le_classes hν
    rw [Nat.card_prod, Nat.card_fin] at h1
    rw [Nat.card_fin]
    unfold classes at h1
    nlinarith

/-- Transport of a perfect matching along a bijection. -/
lemma matching_equiv {α β : Type*} (e : α ≃ β) {N : α → α} (h : (∀ j, N (N j) = j) ∧ ∀ j, N j ≠ j) :
    (∀ j, e (N (e.symm (e (N (e.symm j))))) = j) ∧ ∀ j, e (N (e.symm j)) ≠ j :=
  ⟨fun j => by simp [h.1], fun j h' => h.2 (e.symm j) (by rw [Equiv.eq_symm_apply]; exact h')⟩

lemma total_equiv {α β : Type*} (e : α ≃ β) {N N' : α → α} (h : ∀ a b, orb N N' a b) (a b : β) :
    orb (fun j => e (N (e.symm j))) (fun j => e (N' (e.symm j))) a b := by
  have := (orb_equiv e (σ := N) (τ := N') (σ' := fun j => e (N (e.symm j)))
    (τ' := fun j => e (N' (e.symm j))) (by simp) (by simp)).2 (h (e.symm a) (e.symm b))
  simpa using this

/-- The matchings of `exists_matchings` for `2k = n + 1` points, with the last point as `none`. -/
lemma exists_matchings_option {m k : ℕ} (hk : 1 ≤ k) (hm : 2 * k = m + 1) :
    ∃ A B C : Option (Fin m) → Option (Fin m),
    ((∀ j, A (A j) = j) ∧ (∀ j, A j ≠ j)) ∧ ((∀ j, B (B j) = j) ∧ (∀ j, B j ≠ j)) ∧
    ((∀ j, C (C j) = j) ∧ (∀ j, C j ≠ j)) ∧
    (∀ a b, orb A B a b) ∧ (∀ a b, orb A C a b) ∧ (∀ a b, orb B C a b) ∧
    (∀ i z, A (some i) = some z → (i.val % 2 = 0 ∧ z = nxt i) ∨ (z.val % 2 = 0 ∧ i = nxt z)) ∧
    (∀ i, A (some i) = none → i.val + 1 = m) ∧
    (∀ i z, B (some i) = some z → (i.val % 2 = 1 ∧ z = nxt i) ∨ (z.val % 2 = 1 ∧ i = nxt z)) ∧
    (∀ i, B (some i) = none → i.val = 0) := by
  obtain ⟨A, B, C, hA, hB, h1, h2, h3, h4, h5, h6⟩ := exists_matchings hk
  let e : Fin (2 * k) ≃ Option (Fin m) := (finCongr hm).trans finSuccEquivLast
  have he : ∀ i, (e.symm (some i)).val = i.val := fun i => by simp [e]
  have he' : ∀ x, e x = none → x.val = m := fun x hx => by
    have h : x = e.symm none := by rw [Equiv.eq_symm_apply]; exact hx
    rw [h]; simp [e]
  have he'' : ∀ x z, e x = some z → x.val = z.val := fun x z hx => by
    have h : x = e.symm (some z) := by rw [Equiv.eq_symm_apply]; exact hx
    rw [h, he]
  refine ⟨fun j => e (A (e.symm j)), fun j => e (B (e.symm j)), fun j => e (C (e.symm j)),
    matching_equiv e h1, matching_equiv e h2, matching_equiv e h3, total_equiv e h4,
    total_equiv e h5, total_equiv e h6, fun i z h => ?_, fun i h => ?_, fun i z h => ?_,
    fun i h => ?_⟩
  · have h := he'' _ _ h
    rw [hA, he] at h
    have := i.isLt; have := z.isLt
    by_cases h7 : i.val % 2 = 0
    · refine Or.inl ⟨h7, Fin.ext ?_⟩
      simp only [nxt]; split_ifs at * <;> omega
    · refine Or.inr ⟨?_, Fin.ext ?_⟩
      · split_ifs at h; omega
      · simp only [nxt]; split_ifs at * <;> omega
  · have h := he' _ h
    rw [hA, he] at h
    have := i.isLt
    split_ifs at h <;> omega
  · have h := he'' _ _ h
    rw [hB, he] at h
    have := i.isLt; have := z.isLt
    by_cases h7 : i.val % 2 = 1
    · refine Or.inl ⟨h7, Fin.ext ?_⟩
      simp only [nxt]; split_ifs at * <;> omega
    · refine Or.inr ⟨?_, Fin.ext ?_⟩
      · split_ifs at h <;> omega
      · simp only [nxt]; split_ifs at * <;> omega
  · have h := he' _ h
    rw [hB, he] at h
    have := i.isLt
    split_ifs at h <;> omega

/-- `K_{2k+1,2k+1}` is a `(2k²-2k+1)`-map graph, here with `k = m + 1`. The construction starts with an
embedding of `K_{2k+1,2k}` in which all faces are quadrangles and replaces one vertex of the second part by
two vertices. All faces are quadrangles, except for one hexagon. -/
lemma isMapGraph_odd {m g : ℕ} (hg : 2 * (m + 1) ^ 2 + 1 ≤ 2 * (m + 1) + g) :
    IsMapGraph g (completeBipartiteGraph (Fin (2 * m + 3)) (Fin (2 * m + 1) ⊕ Bool)) := by
  -- matchings for the vertices of the first part
  obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC, -, -, -, -⟩ :=
    exists_matchings_option (m := 2 * m + 1) (k := m + 1) (by omega) (by omega)
  -- matchings for the two new vertices
  obtain ⟨P, Q, R, hP, hQ, hR, -, hPR, hQR, hP1, hP2, hQ1, hQ2⟩ :=
    exists_matchings_option (m := 2 * m + 3) (k := m + 2) (by omega) (by omega)
  have partner : ∀ {n : ℕ} {N : Option (Fin n) → Option (Fin n)}, (∀ j, N j ≠ j) →
      ∃ a, N none = some a := fun h => Option.ne_none_iff_exists'.1 (h none)
  obtain ⟨pn, hpn⟩ := partner hP.2
  obtain ⟨qn, hqn⟩ := partner hQ.2
  obtain ⟨rn, hrn⟩ := partner hR.2
  let N : Fin (2 * m + 3) → Option (Fin (2 * m + 1)) → Option (Fin (2 * m + 1)) := fun i =>
    if i.val = 2 * m + 2 then C else if i.val % 2 = 0 then A else B
  have hN : ∀ i, (∀ y, N i (N i y) = y) ∧ ∀ y, N i y ≠ y := fun i => by
    simp only [N]; split_ifs <;> assumption
  have hNN : ∀ i a b, orb (N i) (N (prv i)) a b := by
    intro i
    have h0 := i.isLt
    have h1 : (prv i).val = if i.val = 0 then 2 * m + 3 - 1 else i.val - 1 := rfl
    have e1 : ∀ i : Fin (2 * m + 3), i.val = 2 * m + 2 → N i = C := fun i h => ite_eq_left h
    have e2 : ∀ i : Fin (2 * m + 3), i.val ≠ 2 * m + 2 → i.val % 2 = 0 → N i = A := fun i h h' =>
      (ite_eq_right h).trans (ite_eq_left h')
    have e3 : ∀ i : Fin (2 * m + 3), i.val % 2 = 1 → N i = B := fun i h =>
      (ite_eq_right (by omega)).trans (ite_eq_right (by omega))
    by_cases h2 : i.val = 0
    · rw [ite_eq_left h2] at h1
      rw [e2 i (by omega) (by omega), e1 (prv i) (by omega)]; exact hAC
    rw [ite_eq_right h2] at h1
    by_cases h3 : i.val = 2 * m + 2
    · rw [e1 i h3, e3 (prv i) (by omega)]; exact orb_symm_total hBC
    by_cases h4 : i.val % 2 = 0
    · rw [e2 i h3 h4, e3 (prv i) (by omega)]; exact hAB
    · rw [e3 i (by omega), e2 (prv i) (by omega) (by omega)]; exact orb_symm_total hAB
  choose a ha using fun i => partner (hN i).2
  let t : Fin (2 * m + 3) → Bool := fun i => decide (i.val % 2 = 0)
  let last : Fin (2 * m + 3) := ⟨2 * m + 2, by omega⟩
  -- the labels of the faces
  let ν := fibre N
  have hν : ∀ p, ν (ν p) = p := fun p => Prod.ext rfl ((hN _).1 _)
  let q₁ : Fin (2 * m + 3) × Option (Fin (2 * m + 1)) → Quotient (orb ν ν) := Quotient.mk _
  let q₂ : Option (Fin (2 * m + 3)) → Quotient (orb R R) := Quotient.mk _
  have hq₁ : ∀ i y, q₁ (i, N i y) = q₁ (i, y) := fun i y =>
    Quotient.sound ((orb ν ν).symm' (orb_left (i, y)))
  have hq₂ : ∀ y, q₂ (R y) = q₂ y := fun y => Quotient.sound ((orb R R).symm' (orb_left y))
  let l : Fin (2 * m + 3) → (Fin (2 * m + 1) ⊕ Bool) × Bool →
      Quotient (orb ν ν) ⊕ Quotient (orb R R) := fun i p => match p with
    | (.inl y, s) => .inl (q₁ (if s then i else prv i, some y))
    | (.inr b, true) => .inl (q₁ (if b = t i then i else prv i, none))
    | (.inr _, false) => if R (some i) = none then .inl (q₁ (last, none)) else .inr (q₂ (some i))
  have l1 : ∀ i y, l i (.inl y, true) = .inl (q₁ (i, some y)) := fun _ _ => rfl
  have l2 : ∀ i y, l i (.inl y, false) = .inl (q₁ (prv i, some y)) := fun _ _ => rfl
  have l3 : ∀ i b, b = t i → l i (.inr b, true) = .inl (q₁ (i, none)) := fun i b h => by
    simp only [l, h, ite_true]
  have l4 : ∀ i b, b ≠ t i → l i (.inr b, true) = .inl (q₁ (prv i, none)) := fun i b h => by
    simp only [l, h, ite_false]
  have l5 : ∀ i b, R (some i) = none → l i (.inr b, false) = .inl (q₁ (last, none)) :=
    fun i b h => ite_eq_left h
  have l6 : ∀ i b, R (some i) ≠ none → l i (.inr b, false) = .inr (q₂ (some i)) :=
    fun i b h => ite_eq_right h
  have hRrn : R (some rn) = none := by rw [← hrn, hR.1]
  -- the labels at the new vertices
  have hcontract : ∀ (P : Option (Fin (2 * m + 3)) → Option (Fin (2 * m + 3))) (pn) (b : Bool),
      (∀ i z, P (some i) = some z → l i (.inr b, true) = l z (.inr b, true)) →
      (∀ i, P (some i) = none → l i (.inr b, true) = .inl (q₁ (last, none))) →
      P (some pn) = none → ∀ p : Fin (2 * m + 3) × Bool,
      l (contractCorner P R pn rn p).1 (.inr b, (contractCorner P R pn rn p).2) =
        l p.1 (.inr b, p.2) := by
    rintro P pn b h1 h2 h3 ⟨i, s⟩
    cases s
    · rw [contract_false]
      rcases hi : R (some i) with _ | z
      · exact (h2 pn h3).trans (l5 i b hi).symm
      · have hz : R (some z) ≠ none := by rw [← hi, hR.1]; simp
        refine (l6 z b hz).trans (Eq.trans ?_ (l6 i b (by simp [hi])).symm)
        rw [← hq₂ (some i), hi]
    · rw [contract_true]
      rcases hi : P (some i) with _ | z
      · exact (l5 rn b hRrn).trans (h2 i hi).symm
      · exact (h1 i z hi).symm
  have ht : ∀ i : Fin (2 * m + 3), i.val % 2 = 0 → t i = true := fun i h => by simp [t, h]
  have ht' : ∀ i : Fin (2 * m + 3), i.val % 2 = 1 → t i = false := fun i h => by simp [t, h]
  have hnxt : ∀ i z : Fin (2 * m + 3), z = nxt i → i.val ≠ 2 * m + 2 → z.val = i.val + 1 := by
    rintro i _ rfl h
    exact ite_eq_right (by omega)
  -- the new vertex `true`
  have step1 : ∀ i z : Fin (2 * m + 3), i.val % 2 = 0 → z = nxt i → P (some i) = some z →
      l i (.inr true, true) = l z (.inr true, true) := by
    intro i z h1 h2 h3
    by_cases h4 : i.val = 2 * m + 2
    · -- the last element is matched with `none`
      exfalso
      have h5 : z.val = 0 := by rw [h2]; exact ite_eq_left (by omega)
      have h6 : P (some z) = some i := by rw [← h3, hP.1]
      rcases hP1 z i h6 with ⟨-, h7⟩ | ⟨-, h7⟩
      · have := hnxt z i h7 (by omega); omega
      · rcases hpi : P (some pn) with _ | w
        · have h8 := hP2 pn hpi
          have h9 : pn = i := Fin.ext (by omega)
          rw [h9, h3] at hpi; cases hpi
        · rw [← hpn, hP.1] at hpi; cases hpi
    · have h5 := hnxt i z h2 h4
      rw [l3 i _ (ht i h1).symm, l4 z _ (by rw [ht' z (by omega)]; simp), h2, prv_nxt]
  have step2 : ∀ i z : Fin (2 * m + 3), i.val % 2 = 1 → z = nxt i →
      l i (.inr false, true) = l z (.inr false, true) := by
    intro i z h1 h2
    have h5 := hnxt i z h2 (by omega)
    rw [l3 i _ (ht' i h1).symm, l4 z _ (by rw [ht z (by omega)]; simp), h2, prv_nxt]
  have cu := hcontract P pn true (fun i z h => by
      rcases hP1 i z h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact step1 i z h1 h2 h
      · exact (step1 z i h1 h2 (by rw [← h, hP.1])).symm) (fun i h => by
      have h1 := hP2 i h
      have h2 : i = last := Fin.ext (by show i.val = 2 * m + 2; omega)
      rw [l3 i _ (ht i (by omega)).symm, h2]) (by rw [← hpn, hP.1])
  have cv := hcontract Q qn false (fun i z h => by
      rcases hQ1 i z h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact step2 i z h1 h2
      · exact (step2 z i h1 h2).symm) (fun i h => by
      have h1 := hQ2 i h
      have h2 : prv i = last := Fin.ext (ite_eq_left h1)
      rw [l4 i _ (by rw [ht i (by omega)]; simp), h2]) (by rw [← hqn, hQ.1])
  refine isMapGraph_of_corners (fun i => expandCorner (N i) (N (prv i)) (a i) (a (prv i)) (t i))
    (fun y => y.elim (fun _ => ringCorner) fun b => if b then contractCorner P R pn rn else
      contractCorner Q R qn rn)
    (fun i => isCorner_expand (hN i).1 (hN i).2 (hN _).1 (hN _).2 (hNN i) (ha i) (ha _)) ?_ l ?_ ?_ ?_
  · rintro (y | b)
    · exact isCorner_ring _
    · cases b
      · exact isCorner_contract hQ.1 hQ.2 hR.1 hR.2 hQR hqn hrn
      · exact isCorner_contract hP.1 hP.2 hR.1 hR.2 hPR hpn hrn
  · -- the corners at the first part
    rintro i ⟨y | b, s⟩
    · cases s
      · show l i ((N (prv i) (some y)).elim (.inr !(t i), true) (.inl ·, false)) = _
        rw [l2, ← hq₁]
        rcases N (prv i) (some y) with _ | z
        · exact l4 i _ (by simp)
        · rfl
      · show l i ((N i (some y)).elim (.inr (t i), true) (.inl ·, true)) = _
        rw [l1, ← hq₁]
        rcases N i (some y) with _ | z
        · exact l3 i _ rfl
        · rfl
    · cases s
      · rfl
      · show l i (if b = t i then (.inl (a i), true) else (.inl (a (prv i)), false)) = _
        split_ifs with h
        · rw [l3 i b h, l1, ← ha, hq₁]
        · rw [l4 i b h, l2, ← ha, hq₁]
  · -- the corners at the second part
    rintro (y | b) ⟨i, s⟩
    · cases s
      · rfl
      · show l (nxt i) (.inl y, false) = l i (.inl y, true)
        rw [l1, l2, prv_nxt]
    · cases b
      · exact cv (i, s)
      · exact cu (i, s)
  · -- the number of labels
    have h1 : Nat.card (Quotient (orb ν ν) ⊕ Quotient (orb R R)) ≤
        Nat.card (Set.range fun p : Fin (2 * m + 3) × (Fin (2 * m + 1) ⊕ Bool) × Bool =>
          l p.1 p.2) + 1 := by
      have : Finite (Quotient (orb ν ν)) := Quotient.finite _
      have : Finite (Quotient (orb R R)) := Quotient.finite _
      rw [← Finite.card_option]
      refine Nat.card_le_card_of_surjective
        (fun o => o.elim (.inr (q₂ none)) Subtype.val) ?_
      rintro (q | q)
      · obtain ⟨⟨i, y | y⟩, rfl⟩ := Quotient.exists_rep q
        · exact ⟨some ⟨_, (i, .inr (t i), true), rfl⟩, l3 i _ rfl⟩
        · exact ⟨some ⟨_, (i, .inl y, true), rfl⟩, rfl⟩
      · obtain ⟨i | i, rfl⟩ := Quotient.exists_rep q
        · exact ⟨none, rfl⟩
        · by_cases hi : R (some i) = none
          · refine ⟨none, ?_⟩
            show Sum.inr (q₂ none) = Sum.inr (q₂ (some i))
            rw [← hi, hq₂]
          · exact ⟨some ⟨_, (i, .inr true, false), rfl⟩, l6 i true hi⟩
    have h2 := card_le_classes hν
    have h3 := card_le_classes hR.1
    rw [Nat.card_prod, Finite.card_option, Nat.card_fin, Nat.card_fin] at h2
    rw [Finite.card_option, Nat.card_fin] at h3
    rw [Nat.card_sum] at h1
    unfold classes at h2 h3
    rw [Nat.card_sum, Nat.card_fin, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool]
    nlinarith

lemma indepNum_le_cliqueCoverNum {W : Type*} [Finite W] (H : SimpleGraph W) :
    H.indepNum ≤ cliqueCoverNum H := by
  have := Fintype.ofFinite W
  obtain ⟨s, hs⟩ := exists_isNIndepSet_indepNum (G := H)
  have hne : {m | ∃ 𝒦 : Finset (Set W), 𝒦.card = m ∧ (∀ K ∈ 𝒦, H.IsClique K) ∧
      ∀ v, ∃ K ∈ 𝒦, v ∈ K}.Nonempty := by
    refine ⟨_, Finset.univ.image fun w : W => ({w} : Set W), rfl, fun K hK => ?_, fun v =>
      ⟨{v}, Finset.mem_image.2 ⟨v, Finset.mem_univ _, rfl⟩, rfl⟩⟩
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hK
    simp
  obtain ⟨𝒦, h1, h2, h3⟩ := Nat.sInf_mem hne
  rw [← hs.card_eq, cliqueCoverNum, ← h1]
  choose K hK hv using h3
  refine Finset.card_le_card_of_injOn K (fun v _ => hK v) fun a ha b hb h => ?_
  by_contra hab
  exact hs.isIndepSet ha hb hab (h2 _ (hK a) (hv a) (h ▸ hv b) hab)

/-- **Ringel's theorem** in the form that is needed here: if `n ≥ 2` and `(n - 2)² ≤ 2 g`, then `K_{n,n}`
is a `g`-map graph. -/
theorem isMapGraph_completeBipartite {n g : ℕ} (hn : 2 ≤ n) (hg : (n - 2) ^ 2 ≤ 2 * g) :
    IsMapGraph g (completeBipartiteGraph (Fin n) (Fin n)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left] at hg
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 + 2 * k = 2 * (k + 1) by ring]
    exact isMapGraph_even (by omega) (by nlinarith)
  · let e : Fin (2 + (2 * k + 1)) ≃ Fin (2 * k + 3) := finCongr (by omega)
    let e' : Fin (2 + (2 * k + 1)) ≃ Fin (2 * k + 1) ⊕ Bool :=
      Fintype.equivOfCardEq (by simp; omega)
    have h : 2 * (k + 1) ^ 2 + 1 ≤ 2 * (k + 1) + g := by
      have h1 : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
      have h2 : 2 * (k + 1) ^ 2 = 2 * k ^ 2 + 4 * k + 2 := by ring
      omega
    refine (isMapGraph_odd h).of_embedding ⟨(e.sumCongr e').toEmbedding, ?_⟩
    rintro (a | a) (b | b) <;> simp

/-- **Proposition 3, lower bound.** For every `g` there is a `g`-map graph with clique cover degeneracy
at least `2 + ⌊√(2g)⌋`, namely a balanced complete bipartite graph. -/
theorem exists_cliqueCoverDegeneracy_ge (g : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n)), IsMapGraph g G ∧
      2 + ⌊√(2 * g)⌋₊ ≤ cliqueCoverDegeneracy G := by
  set d := 2 + ⌊√(2 * (g : ℝ))⌋₊ with hd
  refine ⟨d, completeBipartiteGraph (Fin d) (Fin d), isMapGraph_completeBipartite (by omega) ?_, ?_⟩
  · have h1 : (⌊√(2 * (g : ℝ))⌋₊ : ℝ) ≤ √(2 * g) := Nat.floor_le (Real.sqrt_nonneg _)
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    rw [Real.sq_sqrt (by positivity)] at h2
    rw [hd, Nat.add_sub_cancel_left]
    exact_mod_cast h2
  · refine (indepDegeneracy_completeBipartite d).symm.le.trans (csSup_le' ?_)
    rintro k ⟨X, hX, h⟩
    exact HasDenseSubgraph.le_cliqueCoverDegeneracy ⟨X, hX, fun v =>
      (h v).trans (indepNum_le_cliqueCoverNum _)⟩

end TreeAlphaFragileIndependenceDegeneracy
