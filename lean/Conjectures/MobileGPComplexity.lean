import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Relation

/-!
# Mobile general position complexity: correctness of the reduction

This file formalizes, as pure finite graph theory, the correctness of the reduction in
`results/mobile-general-position-complexity/PROOF.md`, from proper four-colouring
reachability (Bonsma--Cereceda) to the mobile general position threshold problem.

Complexity-theoretic statements (PSPACE membership, PSPACE-hardness of the source problem,
polynomial size of the construction) are *not* formalized.
-/

set_option linter.unusedSectionVars false

namespace MobileGPComplexity

open Finset Relation

/-! ## General position and robot moves -/

section General

variable {W : Type*} (G : SimpleGraph W)

/-- Three vertices lie on a common shortest path (geodesic): some walk whose length equals
the graph distance between its ends passes through all three. -/
def OnCommonGeodesic (x y z : W) : Prop :=
  ∃ (a b : W) (p : G.Walk a b), p.length = G.dist a b ∧
    x ∈ p.support ∧ y ∈ p.support ∧ z ∈ p.support

/-- A general position set: no three distinct vertices lie on a common geodesic. -/
def IsGP (S : Finset W) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → ¬ OnCommonGeodesic G x y z

variable [DecidableEq W]

/-- One robot slides along an edge `x y` to the unoccupied vertex `y`. -/
def Slide (S T : Finset W) : Prop :=
  ∃ x ∈ S, ∃ y, y ∉ S ∧ G.Adj x y ∧ T = insert y (S.erase x)

/-- A legal move on states `(occupied set, visited set)`: a slide into a general position
set, after which the new occupied vertices are recorded as visited. -/
def Step (P Q : Finset W × Finset W) : Prop :=
  Slide G P.1 Q.1 ∧ IsGP G Q.1 ∧ Q.2 = P.2 ∪ Q.1

/-- `S` is a mobile general position set: it is in general position and some sequence of
legal moves (each configuration in general position) visits every vertex. -/
def Mobile [Fintype W] (S : Finset W) : Prop :=
  IsGP G S ∧ ∃ Q, ReflTransGen (Step G) (S, S) Q ∧ Q.2 = Finset.univ

/-- Threshold problem: there is a mobile general position set with at least `k` robots,
i.e. the mobile general position number is at least `k`. -/
def MobAtLeast [Fintype W] (k : ℕ) : Prop :=
  ∃ S : Finset W, k ≤ S.card ∧ Mobile G S

/-- Labelled robots: robot `i` moves along an edge to an unoccupied vertex, the new set of
positions is in general position, and each robot records its own visited vertices. -/
def LStep {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q : (ι → W) × (ι → Finset W)) : Prop :=
  (∃ i y, y ∉ Set.range P.1 ∧ G.Adj (P.1 i) y ∧ Q.1 = Function.update P.1 i y) ∧
    IsGP G (Finset.univ.image Q.1) ∧ Q.2 = fun j => P.2 j ∪ {Q.1 j}

/-- Completely mobile: robots at distinct positions `p`, in general position, and some
sequence of legal labelled moves makes *every* robot visit *every* vertex. -/
def CompletelyMobile [Fintype W] {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → W) : Prop :=
  Function.Injective p ∧ IsGP G (Finset.univ.image p) ∧
    ∃ Q, ReflTransGen (LStep G) (p, fun i => {p i}) Q ∧ ∀ i, Q.2 i = Finset.univ

/-- Completely mobile threshold: some completely mobile placement of at least `k` robots. -/
def CompMobAtLeast [Fintype W] (k : ℕ) : Prop :=
  ∃ n, k ≤ n ∧ ∃ p : Fin n → W, CompletelyMobile G p

end General

/-! ### Geodesic lemmas -/

section GeodesicLemmas

variable {W : Type*} [DecidableEq W] {G : SimpleGraph W}

theorem dist_tri {a x z : W} (h1 : G.Reachable a x) (h2 : G.Reachable x z) :
    G.dist a z ≤ G.dist a x + G.dist x z := by
  obtain ⟨p, hp⟩ := h1.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := h2.exists_walk_length_eq_dist
  have := SimpleGraph.dist_le (p.append q)
  simp [SimpleGraph.Walk.length_append] at this
  omega

theorem geod_prefix {a b u : W} (p : G.Walk a b) (hp : p.length = G.dist a b)
    (hu : u ∈ p.support) : (p.takeUntil u hu).length = G.dist a u := by
  have hs := congrArg SimpleGraph.Walk.length (p.take_spec hu)
  rw [SimpleGraph.Walk.length_append] at hs
  have h1 := SimpleGraph.dist_le (p.takeUntil u hu)
  have h2 := SimpleGraph.dist_le (p.dropUntil u hu)
  have h3 := dist_tri (G := G) ⟨p.takeUntil u hu⟩ ⟨p.dropUntil u hu⟩
  omega

theorem geod_pos_unique {a b u v : W} (p : G.Walk a b) (hp : p.length = G.dist a b)
    (hu : u ∈ p.support) (hv : v ∈ p.support) (h : G.dist a u = G.dist a v) : u = v := by
  have e1 := SimpleGraph.Walk.getVert_length_takeUntil hu
  have e2 := SimpleGraph.Walk.getVert_length_takeUntil hv
  rw [geod_prefix p hp hu] at e1
  rw [geod_prefix p hp hv] at e2
  rw [← e1, ← e2, h]

theorem dist_le_one_of_adj {x y : W} (h : G.Adj x y) : G.dist x y ≤ 1 := by
  have := SimpleGraph.dist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
  simpa using this

/-- Three pairwise adjacent distinct vertices never lie on a common geodesic. -/
theorem not_onCommonGeodesic_of_adj {x y z : W} (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hyz : G.Adj y z) (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z) :
    ¬ OnCommonGeodesic G x y z := by
  rintro ⟨a, b, p, hp, hx, hy, hz⟩
  have rx : G.Reachable a x := ⟨p.takeUntil x hx⟩
  have ry : G.Reachable a y := ⟨p.takeUntil y hy⟩
  have rz : G.Reachable a z := ⟨p.takeUntil z hz⟩
  have t1 := dist_tri rx hxy.reachable
  have t2 := dist_tri ry hxy.symm.reachable
  have t3 := dist_tri rx hxz.reachable
  have t4 := dist_tri rz hxz.symm.reachable
  have t5 := dist_tri ry hyz.reachable
  have t6 := dist_tri rz hyz.symm.reachable
  have d1 := dist_le_one_of_adj hxy
  have d2 := dist_le_one_of_adj hxy.symm
  have d3 := dist_le_one_of_adj hxz
  have d4 := dist_le_one_of_adj hxz.symm
  have d5 := dist_le_one_of_adj hyz
  have d6 := dist_le_one_of_adj hyz.symm
  have n1 : G.dist a x ≠ G.dist a y := fun h => nxy (geod_pos_unique p hp hx hy h)
  have n2 : G.dist a x ≠ G.dist a z := fun h => nxz (geod_pos_unique p hp hx hz h)
  have n3 : G.dist a y ≠ G.dist a z := fun h => nyz (geod_pos_unique p hp hy hz h)
  omega

/-- A set of pairwise adjacent vertices is in general position. -/
theorem isGP_of_clique {S : Finset W} (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) :
    IsGP G S := by
  intro x hx y hy z hz nxy nxz nyz
  exact not_onCommonGeodesic_of_adj (h x hx y hy nxy) (h x hx z hz nxz) (h y hy z hz nyz)
    nxy nxz nyz

/-- Two distinct nonadjacent vertices with a common neighbour `u` lie, together with `u`,
on a two-edge geodesic. -/
theorem onCommonGeodesic_of_nonadj {x y u : W} (hne : x ≠ y) (hn : ¬ G.Adj x y)
    (hxu : G.Adj x u) (huy : G.Adj u y) : OnCommonGeodesic G x u y := by
  refine ⟨x, y, SimpleGraph.Walk.cons hxu (SimpleGraph.Walk.cons huy SimpleGraph.Walk.nil),
    ?_, by simp, by simp, by simp⟩
  have hle := SimpleGraph.dist_le
    (SimpleGraph.Walk.cons hxu (SimpleGraph.Walk.cons huy SimpleGraph.Walk.nil))
  have hpos := (hxu.reachable.trans huy.reachable).pos_dist_of_ne hne
  have h1 : G.dist x y ≠ 1 := fun h => hn (SimpleGraph.dist_eq_one_iff_adj.mp h)
  simp at hle ⊢
  omega

/-- In a general position set containing a universal vertex, all vertices are pairwise
adjacent. -/
theorem clique_of_isGP_universal {S : Finset W} (hS : IsGP G S) {u : W} (hu : u ∈ S)
    (huniv : ∀ w, w ≠ u → G.Adj u w) : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y := by
  intro x hx y hy hxy
  by_contra hn
  have hxu : x ≠ u := by
    rintro rfl; exact hn (huniv y (Ne.symm hxy))
  have hyu : y ≠ u := by
    rintro rfl; exact hn (huniv x hxy).symm
  exact hS x hx u hu y hy hxu hxy (Ne.symm hyu)
    (onCommonGeodesic_of_nonadj hxy hn (huniv x hxu).symm (huniv y hyu))

end GeodesicLemmas

/-! ## Source problem: proper four-colouring reachability -/

section Source

variable {V : Type*} (X : SimpleGraph V)

/-- A proper colouring with the four colours `Fin 4`. -/
def Proper4 (c : V → Fin 4) : Prop := ∀ v w, X.Adj v w → c v ≠ c w

/-- One recolouring step: change the colour of (at most) one vertex, both colourings proper. -/
def Recolor (c c' : V → Fin 4) : Prop :=
  Proper4 X c ∧ Proper4 X c' ∧ ∃ v, ∀ w, w ≠ v → c' w = c w

/-- Four-colouring reachability (the Bonsma--Cereceda source problem). -/
def Reconf (s t : V → Fin 4) : Prop := ReflTransGen (Recolor X) s t

theorem Reconf.proper {X : SimpleGraph V} {s c : V → Fin 4} (hs : Proper4 X s)
    (h : Reconf X s c) : Proper4 X c := by
  induction h with
  | refl => exact hs
  | tail _ h2 _ => exact h2.2.1

end Source

/-! ## The gadget graph `B` -/

/-- The four values of the mode slot. -/
inductive Mode | start | sim | bridge | sweep
  deriving DecidableEq

instance : Fintype Mode :=
  ⟨{.start, .sim, .bridge, .sweep}, by intro x; cases x <;> simp⟩

/-- The two values of the lock slot. -/
inductive Lock | left | right
  deriving DecidableEq

instance : Fintype Lock := ⟨{.left, .right}, by intro x; cases x <;> simp⟩

/-- Vertices of the gadget graph `B`: for each source vertex `v` a data slot with the four
colour values `some a` and the backup `none`; the mode slot; the lock slot. -/
abbrev BV (V : Type*) := (V × Option (Fin 4)) ⊕ (Mode ⊕ Lock)

section Gadget

variable {V : Type*} (X : SimpleGraph V) (s t : V → Fin 4)

/-- Mode--lock adjacencies (table in PROOF.md). -/
def modeLock : Mode → Lock → Prop
  | .start, .left => True
  | .sim, .left => True
  | .bridge, _ => True
  | .sweep, .right => True
  | _, _ => False

/-- Mode--data adjacencies (table in PROOF.md). -/
def modeData : Mode → V → Option (Fin 4) → Prop
  | .start, v, x => x = some (s v)
  | .sim, _, x => x ≠ none
  | .bridge, v, x => x = some (t v) ∨ x = none
  | .sweep, _, _ => True

/-- Data--data adjacencies: values in distinct slots; two ordinary colours are adjacent iff
they can coexist in a proper colouring; a backup is adjacent to every value of every other
data slot. -/
def dataAdj : V × Option (Fin 4) → V × Option (Fin 4) → Prop
  | (v, some a), (w, some b) => v ≠ w ∧ (X.Adj v w → a ≠ b)
  | (v, some _), (w, none) => v ≠ w
  | (v, none), (w, some _) => v ≠ w
  | (v, none), (w, none) => v ≠ w

/-- The (one-directional) defining relation of the gadget; locks are adjacent to every data
value. -/
def baseRel : BV V → BV V → Prop
  | .inl p, .inl q => dataAdj X p q
  | .inl _, .inr (.inr _) => True
  | .inr (.inl μ), .inr (.inr r) => modeLock μ r
  | .inr (.inl μ), .inl (v, x) => modeData s t μ v x
  | _, _ => False

/-- The gadget graph `B`. -/
def gadget : SimpleGraph (BV V) := SimpleGraph.fromRel (baseRel X s t)

/-- Cliques of `B`. -/
def IsCl (C : Finset (BV V)) : Prop := ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (gadget X s t).Adj a b

/-- The slot of a vertex of `B`. -/
def slot : BV V → V ⊕ Bool
  | .inl (v, _) => .inl v
  | .inr (.inl _) => .inr false
  | .inr (.inr _) => .inr true

theorem slot_nonadj {a b : BV V} (h : slot a = slot b) : ¬ (gadget X s t).Adj a b := by
  rcases a with ⟨v, _ | x⟩ | μ | r <;> rcases b with ⟨w, _ | y⟩ | ν | q <;>
    simp_all [slot, gadget, baseRel, dataAdj]

theorem card_le_of_isCl [Fintype V] {C : Finset (BV V)} (hC : IsCl X s t C) :
    C.card ≤ Fintype.card V + 2 := by
  have := Finset.card_le_card_of_injOn (slot (V := V)) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) (by
      intro a ha b hb hab
      by_contra hne
      exact slot_nonadj X s t hab (hC a ha b hb hne))
  simpa [Fintype.card_sum] using this

variable [Fintype V] [DecidableEq V]

/-- The full clique with data `d`, mode `μ` and lock `r`. -/
def full (d : V → Option (Fin 4)) (μ : Mode) (r : Lock) : Finset (BV V) :=
  insert (.inr (.inl μ)) (insert (.inr (.inr r)) (Finset.univ.image fun v => .inl (v, d v)))

omit [Fintype V] [DecidableEq V] in
variable {X s t} in
theorem isCl_mono {C D : Finset (BV V)} (h : IsCl X s t D) (hCD : C ⊆ D) : IsCl X s t C :=
  fun a ha b hb hab => h a (hCD ha) b (hCD hb) hab

@[simp] theorem mem_full_data {d : V → Option (Fin 4)} {μ r v x} :
    (.inl (v, x) : BV V) ∈ full d μ r ↔ x = d v := by
  simp [full, eq_comm]

@[simp] theorem mem_full_mode {d : V → Option (Fin 4)} {μ r ν} :
    (.inr (.inl ν) : BV V) ∈ full d μ r ↔ ν = μ := by
  simp [full]

@[simp] theorem mem_full_lock {d : V → Option (Fin 4)} {μ r q} :
    (.inr (.inr q) : BV V) ∈ full d μ r ↔ q = r := by
  simp [full]

theorem card_full (d : V → Option (Fin 4)) (μ r) :
    (full d μ r).card = Fintype.card V + 2 := by
  unfold full
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (by intro a b h; simp at h; exact h.1)]
  simp

end Gadget

/-! ## The host graph `H`: the gadget plus a bank of universal vertices -/

section Host

variable {V : Type*} [Fintype V] [DecidableEq V] (X : SimpleGraph V) (s t : V → Fin 4)

/-- The bank `U`: a clique of `L = |V(B)| + 1` universal vertices. -/
abbrev Bank (V : Type*) [Fintype V] := Fin (Fintype.card (BV V) + 1)

/-- Vertices of the host graph `H`. -/
abbrev HV (V : Type*) [Fintype V] := BV V ⊕ Bank V

/-- Defining relation of the host: `B` on the gadget part, bank vertices adjacent to all. -/
def hostRel : HV V → HV V → Prop
  | .inl a, .inl b => (gadget X s t).Adj a b
  | .inr _, _ => True
  | .inl _, .inr _ => False

/-- The host graph `H` of the reduction. -/
def host : SimpleGraph (HV V) := SimpleGraph.fromRel (hostRel X s t)

/-- The robot threshold `R = L + K - 1`, where `K = m + 2` and `L = |V(B)| + 1`. -/
def robots (V : Type*) [Fintype V] : ℕ := (Fintype.card (BV V) + 1) + (Fintype.card V + 2) - 1

variable {X s t}

@[simp] theorem host_adj_inl {a b : BV V} :
    (host X s t).Adj (.inl a) (.inl b) ↔ (gadget X s t).Adj a b := by
  simp only [host, SimpleGraph.fromRel_adj, hostRel]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h; exact ⟨by simpa using h.ne, Or.inl h⟩

@[simp] theorem host_adj_inr_left {i : Bank V} {w : HV V} :
    (host X s t).Adj (.inr i) w ↔ .inr i ≠ w := by
  simp [host, SimpleGraph.fromRel_adj, hostRel]

@[simp] theorem host_adj_inr_right {i : Bank V} {w : HV V} :
    (host X s t).Adj w (.inr i) ↔ w ≠ .inr i := by
  rw [SimpleGraph.adj_comm]; simp [eq_comm]

theorem toLeft_isCl {T : Finset (HV V)} (hT : IsGP (host X s t) T) {i : Bank V}
    (hi : .inr i ∈ T) : IsCl X s t T.toLeft := by
  intro a ha b hb hab
  have := clique_of_isGP_universal hT hi (fun w hw => host_adj_inr_left.mpr (Ne.symm hw))
    (.inl a) (Finset.mem_toLeft.mp ha) (.inl b) (Finset.mem_toLeft.mp hb) (by simpa using hab)
  simpa using this

theorem exists_bank {T : Finset (HV V)} (h : Fintype.card (BV V) < T.card) :
    ∃ i : Bank V, .inr i ∈ T := by
  have h1 := T.card_toLeft_add_card_toRight
  have h2 : T.toLeft.card ≤ Fintype.card (BV V) := Finset.card_le_univ _
  obtain ⟨i, hi⟩ : T.toRight.Nonempty := by
    rw [← Finset.card_pos]; omega
  exact ⟨i, Finset.mem_toRight.mp hi⟩

theorem card_le_toLeft (T : Finset (HV V)) :
    T.card ≤ T.toLeft.card + (Fintype.card (BV V) + 1) := by
  have h1 := T.card_toLeft_add_card_toRight
  have h2 : T.toRight.card ≤ Fintype.card (Bank V) := Finset.card_le_univ _
  rw [Fintype.card_fin] at h2
  omega

end Host

/-! ## Mobility implies reconfigurability -/

section Converse

variable {V : Type*} [Fintype V] [DecidableEq V] {X : SimpleGraph V} {s t : V → Fin 4}

/-- Source-side base cliques: contained in a full clique with mode `Start` or `Sim`, lock
`Left`, and the data of a proper colouring reachable from `s`. -/
def Qb (X : SimpleGraph V) (s : V → Fin 4) (C : Finset (BV V)) : Prop :=
  ∃ c : V → Fin 4, Reconf X s c ∧ ∃ μ, (μ = .start ∨ μ = .sim) ∧
    C ⊆ full (fun v => some (c v)) μ .left

theorem Qb.mono {C D : Finset (BV V)} (h : Qb X s D) (hCD : C ⊆ D) : Qb X s C := by
  obtain ⟨c, hc, μ, hμ, hsub⟩ := h
  exact ⟨c, hc, μ, hμ, hCD.trans hsub⟩

theorem mem_of_card {α : Type*} [DecidableEq α] {C F : Finset α} {f : α} (hCF : C ⊆ F)
    (hfF : f ∈ F) (hf : f ∉ C) (hcard : F.card ≤ C.card + 1) : ∀ e ∈ F, e ≠ f → e ∈ C := by
  have hsub : C ⊆ F.erase f := fun x hx => Finset.mem_erase.mpr ⟨fun h => hf (h ▸ hx), hCF hx⟩
  have hc : (F.erase f).card ≤ C.card := by
    rw [Finset.card_erase_of_mem hfF]; omega
  have := Finset.eq_of_subset_of_card_le hsub hc
  intro e he hef
  rw [this]; exact Finset.mem_erase.mpr ⟨hef, he⟩

theorem gadget_adj_iff (a b : BV V) :
    (gadget X s t).Adj a b ↔ a ≠ b ∧ (baseRel X s t a b ∨ baseRel X s t b a) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The key closure step: adding a vertex to a source-side clique of size at least `K - 1`
keeps it source side, unless `t` is reachable from `s`. -/
theorem qb_insert (hs : Proper4 X s) (hst : ¬ Reconf X s t) {C : Finset (BV V)} {y : BV V}
    (hQ : Qb X s C) (hcl : IsCl X s t (insert y C)) (hcard : Fintype.card V + 2 ≤ C.card + 1) :
    Qb X s (insert y C) := by
  obtain ⟨c, hc, μ, hμ, hsub⟩ := hQ
  set F := full (fun v => some (c v)) μ .left with hF
  by_cases hy : y ∈ F
  · exact ⟨c, hc, μ, hμ, Finset.insert_subset hy hsub⟩
  have hcardF : F.card ≤ C.card + 1 := by rw [card_full]; exact hcard
  -- the element of `F` in the slot of `y` is missing from `C`
  have hmiss : ∀ f ∈ F, slot f = slot y → f ∉ C := by
    intro f hf hsl hfC
    have hne : y ≠ f := fun h => hy (h ▸ hf)
    exact slot_nonadj X s t hsl.symm
      (hcl y (Finset.mem_insert_self _ _) f (Finset.mem_insert_of_mem hfC) hne)
  have key : ∀ f ∈ F, slot f = slot y → ∀ e ∈ F, e ≠ f → e ∈ C ∧ (gadget X s t).Adj y e := by
    intro f hf hsl e he hef
    have heC := mem_of_card hsub hf (hmiss f hf hsl) hcardF e he hef
    exact ⟨heC, hcl y (Finset.mem_insert_self _ _) e (Finset.mem_insert_of_mem heC)
      (fun h => hy (h ▸ he))⟩
  have hcp := hc.proper hs
  rcases y with ⟨v, x⟩ | μ' | r'
  · -- a data value
    have hf : (.inl (v, some (c v)) : BV V) ∈ F := by simp [hF]
    have hfC := hmiss _ hf rfl
    have hm := (key _ hf rfl (.inr (.inl μ)) (by simp [hF]) (by simp)).2
    rcases x with _ | a
    · rcases hμ with rfl | rfl <;> simp [gadget_adj_iff, baseRel, modeData] at hm
    · have hdata : ∀ w, w ≠ v → X.Adj v w → a ≠ c w := by
        intro w hwv hadj
        have := (key _ hf rfl (.inl (w, some (c w))) (by simp [hF])
          (by simp [hwv])).2
        simp [gadget_adj_iff, baseRel, dataAdj] at this
        rcases this with ⟨_, h | h⟩
        · exact h.2 hadj
        · exact fun e => h.2 hadj.symm e.symm
      set c' := Function.update c v a with hc'
      have hp' : Proper4 X c' := by
        intro u w huw
        by_cases hu : u = v
        · subst hu
          have hw : w ≠ u := fun h => (h ▸ huw).ne rfl
          simp [hc', Function.update_of_ne hw]
          exact hdata w hw huw
        · by_cases hw : w = v
          · subst hw
            simp [hc', Function.update_of_ne hu]
            exact fun e => hdata u hu huw.symm e.symm
          · simp [hc', Function.update_of_ne hu, Function.update_of_ne hw]
            exact hcp u w huw
      have hrec : Recolor X c c' :=
        ⟨hcp, hp', v, fun w hw => by simp [hc', Function.update_of_ne hw]⟩
      refine ⟨c', hc.tail hrec, μ, hμ, Finset.insert_subset (by simp [hc']) ?_⟩
      intro b hb
      have hbF := hsub hb
      rcases b with ⟨w, z⟩ | ν | q
      · have hz : z = some (c w) := by simpa [hF] using hbF
        have hwv : w ≠ v := by
          rintro rfl; exact hfC (hz ▸ hb)
        simp [hc', Function.update_of_ne hwv, hz]
      · simpa [hF] using hbF
      · simpa [hF] using hbF
  · -- a mode value
    have hf : (.inr (.inl μ) : BV V) ∈ F := by simp [hF]
    have hμ' : μ' ≠ μ := fun h => hy (by simp [hF, h])
    have hl := (key _ hf rfl (.inr (.inr .left)) (by simp [hF]) (by simp)).2
    have hdat : ∀ w, (gadget X s t).Adj (.inr (.inl μ')) (.inl (w, some (c w))) :=
      fun w => (key _ hf rfl (.inl (w, some (c w))) (by simp [hF]) (by simp)).2
    have hmC : ∀ b ∈ C, b ∈ full (fun v => some (c v)) μ' .left := by
      intro b hb
      have hbF := hsub hb
      have hbne : b ≠ .inr (.inl μ) := fun h => hmiss _ hf rfl (h ▸ hb)
      rcases b with ⟨w, z⟩ | ν | q
      · simpa [hF] using hbF
      · simp [hF] at hbF; exact absurd (congrArg _ (congrArg _ hbF)) hbne
      · simpa [hF] using hbF
    cases μ' with
    | start => exact ⟨c, hc, .start, Or.inl rfl, Finset.insert_subset (by simp) hmC⟩
    | sim => exact ⟨c, hc, .sim, Or.inr rfl, Finset.insert_subset (by simp) hmC⟩
    | bridge =>
      exfalso; apply hst
      have : c = t := by
        funext w
        have := hdat w
        simpa [gadget_adj_iff, baseRel, modeData] using this
      exact this ▸ hc
    | sweep => simp [gadget_adj_iff, baseRel, modeLock] at hl
  · -- a lock value
    have hf : (.inr (.inr .left) : BV V) ∈ F := by simp [hF]
    have hr : r' = .right := by
      cases r'
      · exact absurd (by simp [hF]) hy
      · rfl
    subst hr
    have hm := (key _ hf rfl (.inr (.inl μ)) (by simp [hF]) (by simp)).2
    rcases hμ with rfl | rfl <;> simp [gadget_adj_iff, baseRel, modeLock] at hm

/-- A clique of `B` containing `Start` is contained in the source full clique. -/
theorem sub_full_start {C : Finset (BV V)} (hC : IsCl X s t C) (h : .inr (.inl .start) ∈ C) :
    C ⊆ full (fun v => some (s v)) .start .left := by
  intro b hb
  by_cases hbe : b = .inr (.inl .start)
  · subst hbe; simp
  have := hC _ h b hb (Ne.symm hbe)
  rcases b with ⟨v, x⟩ | ν | q
  · simpa [gadget_adj_iff, baseRel, modeData] using this
  · simp [gadget_adj_iff, baseRel] at this
  · cases q
    · simp
    · simp [gadget_adj_iff, baseRel, modeLock] at this

end Converse

section Converse2

variable {V : Type*} [Fintype V] [DecidableEq V] {X : SimpleGraph V} {s t : V → Fin 4}

theorem slide_card {W : Type*} [DecidableEq W] {G : SimpleGraph W} {T T' : Finset W}
    (h : Slide G T T') : T'.card = T.card := by
  obtain ⟨x, hx, y, hy, _, rfl⟩ := h
  rw [Finset.card_insert_of_notMem (fun h => hy (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem hx]
  have := Finset.card_pos.mpr ⟨x, hx⟩
  omega

theorem slide_symm {W : Type*} [DecidableEq W] {G : SimpleGraph W} {T T' : Finset W}
    (h : Slide G T T') : Slide G T' T := by
  obtain ⟨x, hx, y, hy, hadj, rfl⟩ := h
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  refine ⟨y, Finset.mem_insert_self _ _, x, ?_, hadj.symm, ?_⟩
  · simp [hxy]
  · rw [Finset.erase_insert (fun h => hy (Finset.mem_of_mem_erase h)),
      Finset.insert_erase hx]

/-- After a slide into a general position set, the base part of the old configuration
together with the new base vertex is a clique. -/
theorem slide_insert_isCl {T : Finset (HV V)} {x : HV V} {y : BV V} (hx : x ∈ T)
    (hadj : (host X s t).Adj x (.inl y)) (hT : IsGP (host X s t) T)
    (hT' : IsGP (host X s t) (insert (.inl y) (T.erase x)))
    {i j : Bank V} (hi : .inr i ∈ T) (hj : .inr j ∈ insert (.inl y) (T.erase x)) :
    IsCl X s t (insert y T.toLeft) := by
  have hc := toLeft_isCl hT hi
  have hc' := toLeft_isCl hT' hj
  have side : ∀ b ∈ T.toLeft, b ≠ y → (gadget X s t).Adj y b := by
    intro b hb hby
    by_cases hbx : (.inl b : HV V) = x
    · subst hbx; exact (host_adj_inl.mp hadj).symm
    · apply hc' y (by simp) b
      · simp only [Finset.mem_toLeft, Finset.mem_insert, Finset.mem_erase] at hb ⊢
        exact Or.inr ⟨hbx, hb⟩
      · exact Ne.symm hby
  intro a ha b hb hab
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · exact side b hb (Ne.symm hab)
  · exact (side a ha hab).symm
  · exact hc a ha b hb hab

theorem card_toLeft_ge {T : Finset (HV V)} (h : robots V ≤ T.card) :
    Fintype.card V + 2 ≤ T.toLeft.card + 1 := by
  have := card_le_toLeft T
  unfold robots at h
  omega

theorem bank_of_robots {T : Finset (HV V)} (h : robots V ≤ T.card) : ∃ i : Bank V, .inr i ∈ T :=
  exists_bank (by unfold robots at h; omega)

/-- Closure of the source-side property under one legal move with `R` robots. -/
theorem qb_step (hs : Proper4 X s) (hst : ¬ Reconf X s t) {T T' : Finset (HV V)}
    (hQ : Qb X s T.toLeft) (hsl : Slide (host X s t) T T') (hT : IsGP (host X s t) T)
    (hT' : IsGP (host X s t) T') (hc : robots V ≤ T.card) : Qb X s T'.toLeft := by
  have hc' : robots V ≤ T'.card := by rw [slide_card hsl]; exact hc
  obtain ⟨i, hi⟩ := bank_of_robots hc
  obtain ⟨j, hj⟩ := bank_of_robots hc'
  have hk := card_toLeft_ge hc
  obtain ⟨x, hx, y, hy, hadj, rfl⟩ := hsl
  rcases y with y | j'
  · have hcl := slide_insert_isCl hx hadj hT hT' hi hj
    have hQ' := qb_insert hs hst hQ hcl hk
    apply hQ'.mono
    intro b hb
    simp only [Finset.mem_toLeft, Finset.mem_insert, Finset.mem_erase, Sum.inl.injEq] at hb ⊢
    rcases hb with rfl | ⟨_, hb⟩
    · exact Or.inl rfl
    · exact Or.inr hb
  · apply hQ.mono
    intro b hb
    simp only [Finset.mem_toLeft, Finset.mem_insert, Finset.mem_erase, reduceCtorEq,
      false_or] at hb ⊢
    exact hb.2

/-- The symmetric relation of legal moves between general position configurations of
`N` robots. -/
def Rel (G : SimpleGraph (HV V)) (N : ℕ) (T T' : Finset (HV V)) : Prop :=
  Slide G T T' ∧ IsGP G T ∧ IsGP G T' ∧ T.card = N

theorem rel_symm {G : SimpleGraph (HV V)} {N : ℕ} {T T' : Finset (HV V)} (h : Rel G N T T') :
    Rel G N T' T :=
  ⟨slide_symm h.1, h.2.2.1, h.2.1, by rw [slide_card h.1]; exact h.2.2.2⟩

theorem rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : ReflTransGen r a b) : ReflTransGen r b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (hr _ _ hbc) ih

theorem path_inv {G : SimpleGraph (HV V)} {S A : Finset (HV V)} (hS : IsGP G S)
    {Q : Finset (HV V) × Finset (HV V)} (h : ReflTransGen (Step G) (S, A) Q) :
    ReflTransGen (Rel G S.card) S Q.1 ∧ IsGP G Q.1 ∧ Q.1.card = S.card ∧
      ∀ w ∈ Q.2, w ∈ A ∨ ∃ T, ReflTransGen (Rel G S.card) S T ∧ w ∈ T := by
  induction h with
  | refl => exact ⟨ReflTransGen.refl, hS, rfl, fun w hw => Or.inl hw⟩
  | tail _ hbc ih =>
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
    obtain ⟨hsl, hgp, hvis⟩ := hbc
    have hrel : Rel G S.card _ _ := ⟨hsl, ih2, hgp, ih3⟩
    refine ⟨ih1.tail hrel, hgp, by rw [slide_card hsl, ih3], ?_⟩
    intro w hw
    rw [hvis, Finset.mem_union] at hw
    rcases hw with hw | hw
    · exact ih4 w hw
    · exact Or.inr ⟨_, ih1.tail hrel, hw⟩

theorem rel_star_card {G : SimpleGraph (HV V)} {N : ℕ} {T T' : Finset (HV V)}
    (h : ReflTransGen (Rel G N) T T') (hT : T.card = N) : T'.card = N := by
  induction h with
  | refl => exact hT
  | tail _ hbc _ => rw [slide_card hbc.1]; exact hbc.2.2.2

theorem qb_rel_star (hs : Proper4 X s) (hst : ¬ Reconf X s t) {N : ℕ} (hN : robots V ≤ N)
    {T T' : Finset (HV V)} (h : ReflTransGen (Rel (host X s t) N) T T') (hQ : Qb X s T.toLeft) :
    Qb X s T'.toLeft := by
  induction h with
  | refl => exact hQ
  | tail _ hbc ih =>
    exact qb_step hs hst ih hbc.1 hbc.2.1 hbc.2.2.1 (hbc.2.2.2 ▸ hN)

/-- With more than `R` robots no legal move exists at all. -/
theorem no_slide_above (S T : Finset (HV V)) (hS : IsGP (host X s t) S)
    (hcard : robots V + 1 ≤ S.card) (hsl : Slide (host X s t) S T) (hT : IsGP (host X s t) T) :
    False := by
  have hc' : robots V ≤ T.card := by rw [slide_card hsl]; omega
  obtain ⟨i, hi⟩ := bank_of_robots (le_trans (Nat.le_succ _) hcard)
  obtain ⟨j, hj⟩ := bank_of_robots hc'
  have hclS := toLeft_isCl hS hi
  have hK := card_le_of_isCl X s t hclS
  have h1 := S.card_toLeft_add_card_toRight
  have hfull : S.toRight = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
    have := Finset.card_le_univ S.toRight
    rw [Fintype.card_fin] at this
    unfold robots at hcard
    omega
  obtain ⟨x, hx, y, hy, hadj, rfl⟩ := hsl
  rcases y with y | j'
  · have hcl := slide_insert_isCl hx hadj hS hT hi hj
    have := card_le_of_isCl X s t hcl
    rw [Finset.card_insert_of_notMem (by simpa using hy)] at this
    have hge := card_le_toLeft S
    unfold robots at hcard
    omega
  · exact hy (Finset.mem_toRight.mp (hfull ▸ Finset.mem_univ j'))

/-- **Mobility implies reconfigurability.** If the host has a mobile general position set
with at least `R` robots, then `s` reconfigures to `t`. -/
theorem reconf_of_mobile (hs : Proper4 X s) {S : Finset (HV V)}
    (hS : Mobile (host X s t) S) (hcard : robots V ≤ S.card) : Reconf X s t := by
  by_contra hst
  obtain ⟨hgp, Q, hpath, hQ⟩ := hS
  obtain ⟨_, _, _, hvis⟩ := path_inv hgp hpath
  rcases Nat.lt_or_ge (robots V) S.card with hlt | hle
  · -- more robots than `R`: frozen
    rcases ReflTransGen.cases_head hpath with h | ⟨c, hc, _⟩
    · have hSu : S = Finset.univ := by rw [← hQ, ← h]
      obtain ⟨i, hi⟩ := bank_of_robots hcard
      have hcl := toLeft_isCl hgp hi
      have := hcl (.inr (.inl .start)) (by simp [hSu]) (.inr (.inl .sweep)) (by simp [hSu])
        (by simp)
      exact slot_nonadj X s t (a := .inr (.inl .start)) (b := .inr (.inl .sweep)) rfl this
    · exact no_slide_above S c.1 hgp hlt hc.1 hc.2.1
  · have hN : S.card = robots V := le_antisymm hle hcard
    have get : ∀ w, ∃ T, ReflTransGen (Rel (host X s t) S.card) S T ∧ w ∈ T := by
      intro w
      rcases hvis w (hQ ▸ Finset.mem_univ w) with h | h
      · exact ⟨S, ReflTransGen.refl, h⟩
      · exact h
    obtain ⟨T1, h1, hm1⟩ := get (.inl (.inr (.inl .start)))
    obtain ⟨T2, h2, hm2⟩ := get (.inl (.inr (.inl .sweep)))
    have h12 : ReflTransGen (Rel (host X s t) S.card) T1 T2 :=
      (rtg_symm (fun _ _ => rel_symm) h1).trans h2
    have hc1 : robots V ≤ T1.card := by rw [rel_star_card h1 rfl]; omega
    obtain ⟨i1, hi1⟩ := bank_of_robots hc1
    have hgp1 : IsGP (host X s t) T1 := by
      rcases ReflTransGen.cases_tail h1 with h | ⟨_, _, hr⟩
      · exact h ▸ hgp
      · exact hr.2.2.1
    have hQ1 : Qb X s T1.toLeft :=
      ⟨s, ReflTransGen.refl, .start, Or.inl rfl,
        sub_full_start (toLeft_isCl hgp1 hi1) (Finset.mem_toLeft.mpr hm1)⟩
    obtain ⟨c, _, μ, hμ, hsub⟩ := qb_rel_star hs hst (hN ▸ le_refl _) h12 hQ1
    have := hsub (Finset.mem_toLeft.mpr hm2)
    rcases hμ with rfl | rfl <;> simp at this

end Converse2

/-! ## Reconfigurability implies mobility -/

section Forward

variable {V : Type*} [Fintype V] [DecidableEq V] {X : SimpleGraph V} {s t : V → Fin 4}

/-- Walks between configurations that add exactly `D` to whatever was visited before. -/
def Walks {W : Type*} [DecidableEq W] (G : SimpleGraph W) (S T D : Finset W) : Prop :=
  ∀ A, ReflTransGen (Step G) (S, A) (T, A ∪ D)

theorem walks_refl {W : Type*} [DecidableEq W] {G : SimpleGraph W} (S : Finset W) :
    Walks G S S ∅ := fun A => by simpa using ReflTransGen.refl

theorem walks_trans {W : Type*} [DecidableEq W] {G : SimpleGraph W} {S T U D E : Finset W}
    (h1 : Walks G S T D) (h2 : Walks G T U E) : Walks G S U (D ∪ E) := fun A => by
  have := h2 (A ∪ D)
  rw [Finset.union_assoc] at this
  exact (h1 A).trans this

theorem walks_single {W : Type*} [DecidableEq W] {G : SimpleGraph W} {S T : Finset W}
    (h : Slide G S T) (hT : IsGP G T) : Walks G S T T := fun _ =>
  ReflTransGen.single ⟨h, hT, rfl⟩

theorem isGP_disjSum {F : Finset (BV V)} (hF : IsCl X s t F) (Bk : Finset (Bank V)) :
    IsGP (host X s t) (F.disjSum Bk) := by
  apply isGP_of_clique
  intro a ha b hb hab
  rcases a with a | i
  · rcases b with b | j
    · simp only [Finset.inl_mem_disjSum] at ha hb
      exact host_adj_inl.mpr (hF a ha b hb (by simpa using hab))
    · exact host_adj_inr_right.mpr hab
  · exact host_adj_inr_left.mpr hab

/-- A configuration with full base clique `F` and the bank hole at the last bank vertex. -/
def conf (F : Finset (BV V)) : Finset (HV V) := F.disjSum (Finset.univ.erase (Fin.last _))

/-- Full-clique token jumps in `B`. -/
def Jump (X : SimpleGraph V) (s t : V → Fin 4) (F F' : Finset (BV V)) : Prop :=
  IsCl X s t F ∧ IsCl X s t F' ∧ ∃ x ∈ F, ∃ y, y ∉ F ∧ F' = insert y (F.erase x)

theorem jump_symm {F F' : Finset (BV V)} (h : Jump X s t F F') : Jump X s t F' F := by
  obtain ⟨h1, h2, x, hx, y, hy, rfl⟩ := h
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  refine ⟨h2, h1, y, Finset.mem_insert_self _ _, x, by simp [hxy], ?_⟩
  rw [Finset.erase_insert (fun h => hy (Finset.mem_of_mem_erase h)), Finset.insert_erase hx]

/-- A full-clique token jump is realised by two robot slides through the bank hole. -/
theorem jump_walk {F F' : Finset (BV V)} (h : Jump X s t F F') :
    ∃ D, Walks (host X s t) (conf F) (conf F') D ∧ conf F' ⊆ D ∧ .inr (Fin.last _) ∈ D := by
  obtain ⟨h1, h2, x, hx, y, hy, rfl⟩ := h
  set mid : Finset (HV V) := (F.erase x).disjSum Finset.univ with hmid
  have s1 : Slide (host X s t) (conf F) mid := by
    refine ⟨.inl x, by simp [conf, hx], .inr (Fin.last _), by simp [conf], by simp, ?_⟩
    ext w; rcases w with b | i
    · simp [hmid, conf]
    · by_cases hi : i = Fin.last _ <;> simp [hmid, conf, hi]
  have g1 : IsGP (host X s t) mid := isGP_disjSum (isCl_mono h1 (Finset.erase_subset _ _)) _
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have s2 : Slide (host X s t) mid (conf (insert y (F.erase x))) := by
    refine ⟨.inr (Fin.last _), by simp [hmid], .inl y, by simp [hmid, hy], by simp, ?_⟩
    ext w; rcases w with b | i
    · simp [hmid, conf]
    · simp [hmid, conf]
  have g2 := isGP_disjSum h2 (Finset.univ.erase (Fin.last _))
  refine ⟨mid ∪ conf (insert y (F.erase x)),
    walks_trans (walks_single s1 g1) (walks_single s2 g2), Finset.subset_union_right, ?_⟩
  simp [hmid]

theorem jumps_walk {F F' : Finset (BV V)} (h : ReflTransGen (Jump X s t) F F') :
    ∃ D, Walks (host X s t) (conf F) (conf F') D := by
  induction h with
  | refl => exact ⟨∅, walks_refl _⟩
  | tail _ hbc ih =>
    obtain ⟨D, hD⟩ := ih
    obtain ⟨E, hE, _⟩ := jump_walk hbc
    exact ⟨D ∪ E, walks_trans hD hE⟩

theorem dataAdj_of {d : V → Option (Fin 4)} {v w : V} (hvw : v ≠ w)
    (h : ∀ a b, d v = some a → d w = some b → X.Adj v w → a ≠ b) :
    dataAdj X (v, d v) (w, d w) := by
  cases hv : d v <;> cases hw : d w <;> simp [dataAdj, hvw]
  exact h _ _ hv hw

theorem full_isCl {d : V → Option (Fin 4)} {μ : Mode} {r : Lock} (hml : modeLock μ r)
    (hmd : ∀ v, modeData s t μ v (d v))
    (hdd : ∀ v w, v ≠ w → ∀ a b, d v = some a → d w = some b → X.Adj v w → a ≠ b) :
    IsCl X s t (full d μ r) := by
  intro a ha b hb hab
  rw [gadget_adj_iff]
  refine ⟨hab, ?_⟩
  rcases a with ⟨v, x⟩ | ν | q <;> rcases b with ⟨w, z⟩ | ν' | q' <;>
    simp only [mem_full_data, mem_full_mode, mem_full_lock] at ha hb <;> subst ha <;> subst hb
  · have hvw : v ≠ w := fun h => hab (by subst h; rfl)
    exact Or.inl (dataAdj_of hvw (hdd v w hvw))
  · exact Or.inr (hmd v)
  · exact Or.inl trivial
  · exact Or.inl (hmd w)
  · exact absurd rfl hab
  · exact Or.inl hml
  · exact Or.inr trivial
  · exact Or.inr hml
  · exact absurd rfl hab

theorem full_mode_change (d : V → Option (Fin 4)) (μ μ' : Mode) (r : Lock) :
    full d μ' r = insert (.inr (.inl μ')) ((full d μ r).erase (.inr (.inl μ))) := by
  ext b; rcases b with ⟨w, z⟩ | ν | q
  · simp
  · by_cases h1 : ν = μ' <;> simp [h1]
  · simp

theorem full_lock_change (d : V → Option (Fin 4)) (μ : Mode) (r r' : Lock) :
    full d μ r' = insert (.inr (.inr r')) ((full d μ r).erase (.inr (.inr r))) := by
  ext b; rcases b with ⟨w, z⟩ | ν | q
  · simp
  · simp
  · by_cases h1 : q = r' <;> simp [h1]

theorem full_data_change (d : V → Option (Fin 4)) (μ : Mode) (r : Lock) (v : V)
    {x : Option (Fin 4)} (h : x ≠ d v) :
    full (Function.update d v x) μ r = insert (.inl (v, x)) ((full d μ r).erase (.inl (v, d v))) := by
  ext b; rcases b with ⟨w, z⟩ | ν | q
  · by_cases hw : w = v
    · subst hw; simp
    · simp [hw]
  · simp
  · simp

theorem jump_mode {d : V → Option (Fin 4)} {μ μ' : Mode} {r : Lock} (h : μ ≠ μ')
    (h1 : IsCl X s t (full d μ r)) (h2 : IsCl X s t (full d μ' r)) :
    Jump X s t (full d μ r) (full d μ' r) :=
  ⟨h1, h2, _, by simp, _, by simp [Ne.symm h], full_mode_change d μ μ' r⟩

theorem jump_lock {d : V → Option (Fin 4)} {μ : Mode} {r r' : Lock} (h : r ≠ r')
    (h1 : IsCl X s t (full d μ r)) (h2 : IsCl X s t (full d μ r')) :
    Jump X s t (full d μ r) (full d μ r') :=
  ⟨h1, h2, _, by simp, _, by simp [Ne.symm h], full_lock_change d μ r r'⟩

theorem jump_data {d : V → Option (Fin 4)} {μ : Mode} {r : Lock} {v : V} {x : Option (Fin 4)}
    (h : x ≠ d v) (h1 : IsCl X s t (full d μ r))
    (h2 : IsCl X s t (full (Function.update d v x) μ r)) :
    Jump X s t (full d μ r) (full (Function.update d v x) μ r) :=
  ⟨h1, h2, _, by simp, _, by simp [h], full_data_change d μ r v h⟩

theorem isCl_sim {c : V → Fin 4} (hc : Proper4 X c) :
    IsCl X s t (full (fun v => some (c v)) .sim .left) :=
  full_isCl trivial (fun v => by simp [modeData])
    (fun v w _ a b ha hb hadj => by
      simp only [Option.some.injEq] at ha hb; subst ha; subst hb; exact hc v w hadj)

theorem recolor_jumps {c c' : V → Fin 4} (h : Recolor X c c') :
    ReflTransGen (Jump X s t) (full (fun v => some (c v)) .sim .left)
      (full (fun v => some (c' v)) .sim .left) := by
  obtain ⟨hc, hc', v, hv⟩ := h
  by_cases heq : c' v = c v
  · have : c' = c := funext fun w => by
      by_cases hw : w = v
      · subst hw; exact heq
      · exact hv w hw
    subst this; exact ReflTransGen.refl
  · have hd : (fun w => some (c' w)) = Function.update (fun w => some (c w)) v (some (c' v)) := by
      funext w; by_cases hw : w = v
      · subst hw; simp
      · simp [Function.update_of_ne hw, hv w hw]
    rw [hd]
    refine ReflTransGen.single (jump_data (by simpa using heq) (isCl_sim hc) ?_)
    rw [← hd]; exact isCl_sim hc'

theorem reconf_jumps {c : V → Fin 4} (h : Reconf X s c) :
    ReflTransGen (Jump X s t) (full (fun v => some (s v)) .sim .left)
      (full (fun v => some (c v)) .sim .left) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ih.trans (recolor_jumps hbc)

/-- Data of the bridge phase after the vertices of `A` have switched to their backups. -/
def dA (t : V → Fin 4) (A : Finset V) (v : V) : Option (Fin 4) :=
  if v ∈ A then none else some (t v)

theorem isCl_bridge (ht : Proper4 X t) (A : Finset V) (r : Lock) :
    IsCl X s t (full (dA t A) .bridge r) :=
  full_isCl (by cases r <;> trivial)
    (fun v => by by_cases hv : v ∈ A <;> simp [dA, modeData, hv])
    (fun v w _ a b ha hb hadj => by
      by_cases hv : v ∈ A <;> by_cases hw : w ∈ A <;> simp [dA, hv, hw] at ha hb
      subst ha; subst hb; exact ht v w hadj)

theorem bridge_jumps (ht : Proper4 X t) (A : Finset V) :
    ReflTransGen (Jump X s t) (full (dA t ∅) .bridge .left) (full (dA t A) .bridge .left) := by
  induction A using Finset.induction_on with
  | empty => exact ReflTransGen.refl
  | insert v A hv ih =>
    have hd : dA t (insert v A) = Function.update (dA t A) v none := by
      funext w; by_cases hw : w = v
      · subst hw; simp [dA]
      · simp [dA, hw]
    rw [hd]
    refine ih.tail (jump_data (by simp [dA, hv]) (isCl_bridge ht A .left) ?_)
    rw [← hd]; exact isCl_bridge ht _ .left

theorem isCl_sweep_one (v : V) (a : Option (Fin 4)) :
    IsCl X s t (full (Function.update (fun _ => none) v a) .sweep .right) :=
  full_isCl trivial (fun _ => trivial) (fun u w huw a' b' ha hb _ => by
    exfalso
    by_cases hu : u = v
    · subst hu; rw [Function.update_of_ne (Ne.symm huw)] at hb; simp at hb
    · rw [Function.update_of_ne hu] at ha; simp at ha)

theorem isCl_sweep : IsCl X s t (full (fun _ : V => none) .sweep .right) :=
  full_isCl trivial (fun _ => trivial) (fun _ _ _ _ _ ha _ _ => by simp at ha)

/-- Excursions from the all-backup sweep clique visit every ordinary data value. -/
theorem sweep_loops (P : Finset (V × Fin 4)) :
    ∃ D, Walks (host X s t) (conf (full (fun _ : V => none) .sweep .right))
      (conf (full (fun _ : V => none) .sweep .right)) D ∧
      ∀ p ∈ P, (.inl (.inl (p.1, some p.2)) : HV V) ∈ D := by
  induction P using Finset.induction_on with
  | empty => exact ⟨∅, walks_refl _, by simp⟩
  | insert p P _ ih =>
    obtain ⟨D, hD, hmem⟩ := ih
    have hj : Jump X s t (full (fun _ : V => none) .sweep .right)
        (full (Function.update (fun _ => none) p.1 (some p.2)) .sweep .right) :=
      jump_data (by simp) isCl_sweep (isCl_sweep_one _ _)
    obtain ⟨D1, hD1, hsub1, _⟩ := jump_walk hj
    obtain ⟨D2, hD2, _, _⟩ := jump_walk (jump_symm hj)
    refine ⟨D ∪ D1 ∪ D2, walks_trans (walks_trans hD hD1) hD2, ?_⟩
    intro q hq
    rw [Finset.mem_insert] at hq
    rcases hq with rfl | hq
    · have : (.inl (.inl (q.1, some q.2)) : HV V) ∈ D1 := hsub1 (by simp [conf])
      simp [this]
    · simp [hmem q hq]

end Forward

section Tour

variable {V : Type*} [Fintype V] [DecidableEq V] {X : SimpleGraph V} {s t : V → Fin 4}

/-- The source full clique: mode `Start`, lock `Left`, data `s`. -/
def Fs (s : V → Fin 4) : Finset (BV V) := full (fun v => some (s v)) .start .left

theorem isCl_Fs (hs : Proper4 X s) : IsCl X s t (Fs s) :=
  full_isCl trivial (fun v => by simp [modeData])
    (fun v w _ a b ha hb hadj => by
      simp only [Option.some.injEq] at ha hb; subst ha; subst hb; exact hs v w hadj)

/-- **Closed covering tour.** If `s` reconfigures to `t`, there is a closed walk of legal
moves from the configuration `conf (Fs s)` back to itself which, together with that
configuration, visits every vertex of the host. -/
theorem closed_tour (hs : Proper4 X s) (ht : Proper4 X t) (h : Reconf X s t) :
    ∃ D, Walks (host X s t) (conf (Fs s)) (conf (Fs s)) D ∧ ∀ w, w ∈ conf (Fs s) ∨ w ∈ D := by
  have j1 : Jump X s t (Fs s) (full (fun v => some (s v)) .sim .left) :=
    jump_mode (by decide) (isCl_Fs hs) (isCl_sim hs)
  have r2 := reconf_jumps (s := s) (t := t) h
  have hdt : dA t ∅ = fun v => some (t v) := by funext v; simp [dA]
  have hdu : dA t Finset.univ = fun _ => none := by funext v; simp [dA]
  have j3 : Jump X s t (full (fun v => some (t v)) .sim .left)
      (full (fun v => some (t v)) .bridge .left) :=
    jump_mode (by decide) (isCl_sim ht) (hdt ▸ isCl_bridge ht ∅ .left)
  have r4 := bridge_jumps (s := s) ht Finset.univ
  rw [hdt, hdu] at r4
  have j5 : Jump X s t (full (fun _ => none) .bridge .left) (full (fun _ => none) .bridge .right) :=
    jump_lock (by decide) (hdu ▸ isCl_bridge ht _ .left) (hdu ▸ isCl_bridge ht _ .right)
  have j6 : Jump X s t (full (fun _ => none) .bridge .right) (full (fun _ : V => none) .sweep .right) :=
    jump_mode (by decide) (hdu ▸ isCl_bridge ht _ .right) isCl_sweep
  have chain : ReflTransGen (Jump X s t) (Fs s) (full (fun _ : V => none) .sweep .right) :=
    ((((ReflTransGen.single j1).trans r2).tail j3).trans r4).tail j5 |>.tail j6
  obtain ⟨D1, w1, c1, l1⟩ := jump_walk j1
  obtain ⟨D2, w2⟩ := jumps_walk r2
  obtain ⟨D3, w3, c3, _⟩ := jump_walk j3
  obtain ⟨D4, w4⟩ := jumps_walk r4
  obtain ⟨D5, w5, c5, _⟩ := jump_walk j5
  obtain ⟨D6, w6, c6, _⟩ := jump_walk j6
  obtain ⟨D7, w7, c7⟩ := sweep_loops (X := X) (s := s) (t := t) Finset.univ
  obtain ⟨D8, w8⟩ := jumps_walk (rtg_symm (fun _ _ => jump_symm) chain)
  refine ⟨D1 ∪ D2 ∪ D3 ∪ D4 ∪ D5 ∪ D6 ∪ D7 ∪ D8,
    walks_trans (walks_trans (walks_trans (walks_trans (walks_trans (walks_trans
      (walks_trans w1 w2) w3) w4) w5) w6) w7) w8, ?_⟩
  intro w
  rcases w with (⟨v, _ | a⟩ | μ | r) | i
  · right; simp only [Finset.mem_union]
    have := c5 (show (.inl (.inl (v, none)) : HV V) ∈ conf _ by simp [conf]); tauto
  · right; simp only [Finset.mem_union]
    have := c7 (v, a) (Finset.mem_univ _); tauto
  · cases μ with
    | start => left; simp [conf, Fs]
    | sim =>
      right; simp only [Finset.mem_union]
      have := c1 (show (.inl (.inr (.inl .sim)) : HV V) ∈ conf _ by simp [conf]); tauto
    | bridge =>
      right; simp only [Finset.mem_union]
      have := c3 (show (.inl (.inr (.inl .bridge)) : HV V) ∈ conf _ by simp [conf]); tauto
    | sweep =>
      right; simp only [Finset.mem_union]
      have := c6 (show (.inl (.inr (.inl .sweep)) : HV V) ∈ conf _ by simp [conf]); tauto
  · cases r with
    | left => left; simp [conf, Fs]
    | right =>
      right; simp only [Finset.mem_union]
      have := c5 (show (.inl (.inr (.inr .right)) : HV V) ∈ conf _ by simp [conf]); tauto
  · by_cases hi : i = Fin.last _
    · right; subst hi; simp only [Finset.mem_union]; tauto
    · left; simp [conf, hi]

end Tour

/-! ## Main theorems for ordinary mobility -/

section Main

variable {V : Type*} [Fintype V] [DecidableEq V] {X : SimpleGraph V} {s t : V → Fin 4}

/-- The supplied initial set: the source full clique `Start, Left, s` in `B`, together with
all bank vertices except bank vertex `0`. -/
def startSet (s : V → Fin 4) : Finset (HV V) := (Fs s).disjSum (Finset.univ.erase 0)

theorem bank_zero_ne_last : (0 : Bank V) ≠ Fin.last _ := by
  have : 0 < Fintype.card (BV V) := Fintype.card_pos_iff.mpr ⟨.inr (.inl .start)⟩
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_zero, Fin.val_last] at this
  omega

theorem card_startSet : (startSet s : Finset (HV V)).card = robots V := by
  unfold startSet Fs robots
  rw [Finset.card_disjSum, card_full, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  omega

theorem isGP_startSet (hs : Proper4 X s) : IsGP (host X s t) (startSet s) :=
  isGP_disjSum (isCl_Fs hs) _

theorem conf_eq_startSet :
    conf (Fs s) = insert (.inr 0) ((startSet s).erase (.inr (Fin.last _))) := by
  have hne := (bank_zero_ne_last (V := V))
  ext w; rcases w with b | i
  · simp [startSet, conf]
  · by_cases h0 : i = 0
    · subst h0
      exact ⟨fun _ => Finset.mem_insert_self _ _, fun _ =>
        Finset.inr_mem_disjSum.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)⟩
    · simp [startSet, conf, h0]

theorem last_mem_startSet : (.inr (Fin.last _) : HV V) ∈ startSet s := by
  simp [startSet, Ne.symm (bank_zero_ne_last (V := V))]

theorem zero_not_mem_startSet : (.inr 0 : HV V) ∉ startSet s := by simp [startSet]

theorem slide_startSet : Slide (host X s t) (startSet s) (conf (Fs s)) :=
  ⟨.inr (Fin.last _), last_mem_startSet, .inr 0, zero_not_mem_startSet,
    host_adj_inr_left.mpr (fun h => bank_zero_ne_last (Sum.inr_injective h).symm),
    conf_eq_startSet⟩

/-- **Reconfigurability implies mobility from the supplied start.** -/
theorem mobile_startSet (hs : Proper4 X s) (ht : Proper4 X t) (h : Reconf X s t) :
    Mobile (host X s t) (startSet s) := by
  obtain ⟨D, hD, hcov⟩ := closed_tour hs ht h
  have w0 := walks_single slide_startSet (isGP_disjSum (isCl_Fs (t := t) hs) _)
  have w := walks_trans w0 hD
  refine ⟨isGP_startSet hs, _, w (startSet s), ?_⟩
  apply Finset.eq_univ_of_forall
  intro x
  rcases hcov x with h | h <;> simp [h]

/-- **Main theorem (threshold version).** For proper four-colourings `s, t` of a finite
graph `X`, the host graph `H` has a mobile general position set of at least `R` robots iff
`s` reconfigures to `t` by single-vertex recolourings through proper colourings. -/
theorem mobAtLeast_iff_reconf (hs : Proper4 X s) (ht : Proper4 X t) :
    MobAtLeast (host X s t) (robots V) ↔ Reconf X s t :=
  ⟨fun ⟨_, hc, hm⟩ => reconf_of_mobile hs hm hc,
    fun h => ⟨startSet s, card_startSet.ge, mobile_startSet hs ht h⟩⟩

/-- **Main theorem (supplied initial set).** The explicit general position set
`startSet s` of exactly `R` robots is mobile iff `s` reconfigures to `t`. -/
theorem startSet_mobile_iff_reconf (hs : Proper4 X s) (ht : Proper4 X t) :
    IsGP (host X s t) (startSet s) ∧ (startSet s).card = robots V ∧
      (Mobile (host X s t) (startSet s) ↔ Reconf X s t) :=
  ⟨isGP_startSet hs, card_startSet,
    fun hm => reconf_of_mobile hs hm card_startSet.ge, mobile_startSet hs ht⟩

/-- Every pair of host vertices is joined by a walk of length at most two. -/
theorem host_walk_le_two (a b : HV V) : ∃ p : (host X s t).Walk a b, p.length ≤ 2 := by
  by_cases hab : a = b
  · subst hab; exact ⟨.nil, by simp⟩
  rcases a with a | i
  · rcases b with b | j
    · have h1 : (host X s t).Adj (.inl a) (.inr 0) := by simp
      have h2 : (host X s t).Adj (.inr 0) (.inl b) := by simp
      exact ⟨.cons h1 (.cons h2 .nil), by simp⟩
    · exact ⟨.cons (host_adj_inr_right.mpr hab) .nil, by simp⟩
  · exact ⟨.cons (host_adj_inr_left.mpr hab) .nil, by simp⟩

/-- **Host structure.** For a nonempty source graph the host is connected, has diameter
two, and more than half of its vertices are universal. -/
theorem host_structure [Nonempty V] :
    (host X s t).Connected ∧ (host X s t).diam = 2 ∧
      ∃ U : Finset (HV V), (∀ u ∈ U, ∀ w, w ≠ u → (host X s t).Adj u w) ∧
        Fintype.card (HV V) < 2 * U.card := by
  have hconn : (host X s t).Connected := by
    rw [SimpleGraph.connected_iff]
    exact ⟨fun a b => ⟨(host_walk_le_two a b).choose⟩, ⟨.inr 0⟩⟩
  have hle : (host X s t).ediam ≤ 2 := by
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    obtain ⟨p, hp⟩ := host_walk_le_two (X := X) (s := s) (t := t) u v
    exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hp)
  obtain ⟨v0⟩ := ‹Nonempty V›
  set a : HV V := .inl (.inl (v0, some 0))
  set b : HV V := .inl (.inl (v0, some 1))
  have hd : (host X s t).dist a b = 2 := by
    obtain ⟨p, hp⟩ := host_walk_le_two (X := X) (s := s) (t := t) a b
    have h1 := SimpleGraph.dist_le p
    have hne : a ≠ b := by simp [a, b]
    have h2 := (hconn.preconnected a b).pos_dist_of_ne hne
    have h3 : (host X s t).dist a b ≠ 1 := by
      intro h
      have := SimpleGraph.dist_eq_one_iff_adj.mp h
      simp only [a, b, host_adj_inl] at this
      exact slot_nonadj X s t (a := .inl (v0, some 0)) (b := .inl (v0, some 1)) rfl this
    omega
  have hge : 2 ≤ (host X s t).ediam := by
    have := (hconn.preconnected a b).coe_dist_eq_edist
    rw [hd] at this
    rw [show (2 : ℕ∞) = (host X s t).edist a b by exact_mod_cast this]
    exact SimpleGraph.edist_le_ediam
  have hed : (host X s t).ediam = 2 := le_antisymm hle hge
  refine ⟨hconn, by rw [SimpleGraph.diam, hed]; rfl, Finset.univ.image Sum.inr, ?_, ?_⟩
  · intro u hu w hw
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu
    obtain ⟨i, rfl⟩ := hu
    exact host_adj_inr_left.mpr (Ne.symm hw)
  · rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin]
    omega

end Main

/-! ## Labelled robots: generic lemmas -/

section Labelled

variable {W : Type*} [DecidableEq W] {G : SimpleGraph W}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem image_update {p : ι → W} (hp : Function.Injective p) {i : ι} {y : W}
    (hy : y ∉ Set.range p) :
    Finset.univ.image (Function.update p i y) = insert y ((Finset.univ.image p).erase (p i)) := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k = i
    · subst hk; simp
    · right
      rw [Function.update_of_ne hk]
      exact ⟨fun h => hk (hp h), k, rfl⟩
  · rintro (rfl | ⟨hne, k, rfl⟩)
    · exact ⟨i, by simp⟩
    · have hk : k ≠ i := fun h => hne (h ▸ rfl)
      exact ⟨k, Function.update_of_ne hk _ _⟩

theorem injective_update {p : ι → W} (hp : Function.Injective p) {i : ι} {y : W}
    (hy : y ∉ Set.range p) : Function.Injective (Function.update p i y) := by
  intro a b hab
  by_cases ha : a = i <;> by_cases hb : b = i
  · rw [ha, hb]
  · subst ha; rw [Function.update_self, Function.update_of_ne hb] at hab
    exact absurd ⟨b, hab.symm⟩ hy
  · subst hb; rw [Function.update_self, Function.update_of_ne ha] at hab
    exact absurd ⟨a, hab⟩ hy
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact hp hab

/-- Projection of a labelled run to an ordinary (unlabelled) run. -/
theorem project_run {P Q : (ι → W) × (ι → Finset W)} (h : ReflTransGen (LStep G) P Q)
    (hp : Function.Injective P.1) (A0 : Finset W) :
    Function.Injective Q.1 ∧ ∃ B, ReflTransGen (Step G) (Finset.univ.image P.1, A0)
      (Finset.univ.image Q.1, B) ∧ A0 ⊆ B ∧ ∀ k, Q.2 k ⊆ P.2 k ∪ B := by
  induction h with
  | refl => exact ⟨hp, A0, ReflTransGen.refl, subset_rfl, fun k => Finset.subset_union_left⟩
  | tail _ hbc ih =>
    obtain ⟨hinj, B, hB, hA0, hvis⟩ := ih
    obtain ⟨⟨i, y, hy, hadj, hq⟩, hgp, hq2⟩ := hbc
    refine ⟨hq ▸ injective_update hinj hy, B ∪ Finset.univ.image _, hB.tail ⟨?_, hgp, rfl⟩,
      hA0.trans Finset.subset_union_left, ?_⟩
    · refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), y, ?_, hadj, ?_⟩
      · simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact fun ⟨k, hk⟩ => hy ⟨k, hk⟩
      · rw [hq, image_update hinj hy]
    · intro k
      rw [hq2]
      intro w hw
      rcases Finset.mem_union.mp hw with hw | hw
      · rcases Finset.mem_union.mp (hvis k hw) with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
      · rw [Finset.mem_singleton] at hw
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (hw ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)))

/-- Labelled walks adding exactly `D k` to the visited set of robot `k`. -/
def LWalks (G : SimpleGraph W) (p q : ι → W) (D : ι → Finset W) : Prop :=
  ∀ A, ReflTransGen (LStep G) (p, A) (q, fun k => A k ∪ D k)

theorem lwalks_refl (p : ι → W) : LWalks G p p (fun _ => ∅) := fun A => by
  simpa using ReflTransGen.refl

theorem lwalks_trans {p q r : ι → W} {D E : ι → Finset W} (h1 : LWalks G p q D)
    (h2 : LWalks G q r E) : LWalks G p r (fun k => D k ∪ E k) := fun A => by
  have := h2 (fun k => A k ∪ D k)
  simp only [Finset.union_assoc] at this
  exact (h1 A).trans this

theorem lwalks_single {p : ι → W} {i : ι} {y : W} (hy : y ∉ Set.range p)
    (hadj : G.Adj (p i) y) (hgp : IsGP G (Finset.univ.image (Function.update p i y))) :
    LWalks G p (Function.update p i y) (fun k => {Function.update p i y k}) := fun _ =>
  ReflTransGen.single ⟨⟨i, y, hy, hadj, rfl⟩, hgp, rfl⟩

theorem run_pos_visited {P Q : (ι → W) × (ι → Finset W)} (h : ReflTransGen (LStep G) P Q)
    (hP : ∀ k, P.1 k ∈ P.2 k) : ∀ k, Q.1 k ∈ Q.2 k := by
  induction h with
  | refl => exact hP
  | tail _ hbc _ =>
    intro k; rw [hbc.2.2]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

/-- Relabelling the robots of a labelled walk along an equivalence. -/
theorem lwalks_relabel {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) {p q : ι → W}
    {D : ι → Finset W} (h : LWalks G p q D) : LWalks G (p ∘ e) (q ∘ e) (D ∘ e) := by
  intro A
  let f : (ι → W) × (ι → Finset W) → (κ → W) × (κ → Finset W) := fun P => (P.1 ∘ e, P.2 ∘ e)
  have hlift : ∀ P Q, LStep G P Q → LStep G (f P) (f Q) := by
    rintro ⟨p1, A1⟩ ⟨q1, B1⟩ ⟨⟨i, y, hy, hadj, hq⟩, hgp, hB⟩
    simp only at hy hadj hq hgp hB
    refine ⟨⟨e.symm i, y, ?_, by simpa [f] using hadj, ?_⟩, ?_, ?_⟩
    · rintro ⟨k, hk⟩; exact hy ⟨e k, hk⟩
    · simp only [f]; subst hq
      funext k
      by_cases hk : e k = i
      · have : k = e.symm i := by rw [← hk]; simp
        subst this; simp
      · have hk' : k ≠ e.symm i := fun h => hk (by rw [h]; simp)
        simp [Function.update_of_ne hk, Function.update_of_ne hk']
    · have : Finset.univ.image (q1 ∘ e) = Finset.univ.image q1 := by
        ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨k, hk⟩ => ⟨e k, hk⟩, fun ⟨k, hk⟩ => ⟨e.symm k, by simpa using hk⟩⟩
      simp only [f]; rw [this]; exact hgp
    · simp only [f]; subst hB; rfl
  have := ReflTransGen.lift f hlift _ _ (h (A ∘ e.symm))
  simpa [f, Function.comp_def, Function.onFun] using this

theorem isGP_image_of_sub {S : Finset W} (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)
    {q : ι → W} (hq : ∀ k, q k ∈ S) : IsGP G (Finset.univ.image q) := by
  apply isGP_of_clique
  intro x hx y hy hxy
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx hy
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  exact hS _ (hq a) _ (hq b) hxy

/-- Exchanging two robots through a universal hole: if `insert h S` is a clique with
`h ∉ S`, any robot can be brought to any occupied position, restoring the occupied set. -/
theorem swap_walk {S : Finset W} {h : W} (hh : h ∉ S)
    (hcl : ∀ x ∈ insert h S, ∀ y ∈ insert h S, x ≠ y → G.Adj x y)
    {p : ι → W} (hp : Function.Injective p) (himg : Finset.univ.image p = S) (i : ι) {z : W}
    (hz : z ∈ S) : ∃ p' D, Function.Injective p' ∧ Finset.univ.image p' = S ∧ p' i = z ∧
      LWalks G p p' D := by
  have hmemS : ∀ k, p k ∈ S := fun k => himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hrange : ∀ w, w ∈ Set.range p ↔ w ∈ S := by
    intro w; rw [← himg]; simp
  by_cases hpi : p i = z
  · exact ⟨p, _, hp, himg, hpi, lwalks_refl p⟩
  obtain ⟨j, hj⟩ : ∃ j, p j = z := (hrange z).mpr hz
  have hij : i ≠ j := fun e => hpi (e ▸ hj)
  have hhz : h ≠ z := fun e => hh (e ▸ hz)
  have hhpi : h ≠ p i := fun e => hh (e ▸ hmemS i)
  -- three moves
  set q1 := Function.update p i h with hq1
  set q2 := Function.update q1 j (p i) with hq2
  set q3 := Function.update q2 i z with hq3
  have hin : ∀ k, q3 k ∈ insert h S ∧ q2 k ∈ insert h S ∧ q1 k ∈ insert h S := by
    intro k
    simp only [hq1, hq2, hq3, Function.update_apply]
    split_ifs <;> simp [hmemS, hz]
  have m1 : h ∉ Set.range p := fun hm => hh ((hrange h).mp hm)
  have m2 : p i ∉ Set.range q1 := by
    rintro ⟨k, hk⟩
    by_cases hki : k = i
    · subst hki; simp [hq1] at hk; exact hhpi hk
    · rw [hq1, Function.update_of_ne hki] at hk; exact hki (hp hk)
  have m3 : z ∉ Set.range q2 := by
    rintro ⟨k, hk⟩
    by_cases hkj : k = j
    · subst hkj; simp [hq2] at hk; exact hpi hk
    · rw [hq2, Function.update_of_ne hkj] at hk
      by_cases hki : k = i
      · subst hki; simp [hq1] at hk; exact hhz hk
      · rw [hq1, Function.update_of_ne hki] at hk; exact hkj (hp (hk.trans hj.symm))
  have a1 : G.Adj (p i) h :=
    hcl _ (Finset.mem_insert_of_mem (hmemS i)) _ (Finset.mem_insert_self _ _) (Ne.symm hhpi)
  have a2 : G.Adj (q1 j) (p i) := by
    have : q1 j = z := by rw [hq1, Function.update_of_ne (Ne.symm hij)]; exact hj
    rw [this]
    exact hcl _ (Finset.mem_insert_of_mem hz) _ (Finset.mem_insert_of_mem (hmemS i))
      (fun e => hpi e.symm)
  have a3 : G.Adj (q2 i) z := by
    have : q2 i = h := by rw [hq2, Function.update_of_ne hij]; simp [hq1]
    rw [this]
    exact hcl _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hz) hhz
  have w1 := lwalks_single (G := G) m1 a1 (isGP_image_of_sub hcl (fun k => (hin k).2.2))
  have w2 := lwalks_single (G := G) m2 a2 (isGP_image_of_sub hcl (fun k => (hin k).2.1))
  have w3 := lwalks_single (G := G) m3 a3 (isGP_image_of_sub hcl (fun k => (hin k).1))
  have hq3eq : q3 = p ∘ Equiv.swap i j := by
    funext k
    simp only [hq1, hq2, hq3, Function.comp_apply]
    by_cases hki : k = i
    · subst hki; simp [hj]
    · by_cases hkj : k = j
      · subst hkj; simp [Function.update_of_ne hki]
      · simp [Function.update_of_ne hki, Function.update_of_ne hkj,
          Equiv.swap_apply_of_ne_of_ne hki hkj]
  refine ⟨q3, _, ?_, ?_, by simp [hq3], lwalks_trans (lwalks_trans w1 w2) w3⟩
  · rw [hq3eq]; exact hp.comp (Equiv.injective _)
  · rw [hq3eq, ← himg]
    ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨k, hk⟩ => ⟨_, hk⟩, fun ⟨k, hk⟩ => ⟨Equiv.swap i j k, by simpa using hk⟩⟩

end Labelled

section Labelled2

variable {W : Type*} [DecidableEq W] {G : SimpleGraph W}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lifting an ordinary run to labelled robots (the robot on the moving vertex moves). -/
theorem lift_run {P Q : Finset W × Finset W} (h : ReflTransGen (Step G) P Q) (p : ι → W)
    (hp : Function.Injective p) (himg : Finset.univ.image p = P.1) :
    ∃ q E, Function.Injective q ∧ Finset.univ.image q = Q.1 ∧ LWalks G p q E ∧
      Q.2 ⊆ P.2 ∪ Finset.univ.biUnion E := by
  induction h with
  | refl => exact ⟨p, _, hp, himg, lwalks_refl p, Finset.subset_union_left⟩
  | @tail b c _ hbc ih =>
    obtain ⟨q1, E1, hinj, himg1, hw, hsub⟩ := ih
    obtain ⟨⟨x, hx, y, hy, hadj, hc⟩, hgp, hvis⟩ := hbc
    rw [← himg1] at hx hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    have hy' : y ∉ Set.range q1 := by
      rintro ⟨k, hk⟩; exact hy (hk ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have himg2 : Finset.univ.image (Function.update q1 i y) = c.1 := by
      rw [image_update hinj hy', hc, himg1]
    have w2 := lwalks_single (G := G) hy' hadj (himg2 ▸ hgp)
    refine ⟨_, _, injective_update hinj hy', himg2, lwalks_trans hw w2, ?_⟩
    rw [hvis]
    intro w hw'
    rcases Finset.mem_union.mp hw' with hw' | hw'
    · rcases Finset.mem_union.mp (hsub hw') with h | h
      · exact Finset.mem_union_left _ h
      · apply Finset.mem_union_right
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at h ⊢
        obtain ⟨k, hk⟩ := h
        exact ⟨k, Finset.mem_union_left _ hk⟩
    · apply Finset.mem_union_right
      rw [← himg2] at hw'
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw'
      obtain ⟨k, rfl⟩ := hw'
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨k, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩

theorem run_mono {P Q : (ι → W) × (ι → Finset W)} (h : ReflTransGen (LStep G) P Q) :
    ∀ k, P.2 k ⊆ Q.2 k := by
  induction h with
  | refl => exact fun _ => subset_rfl
  | tail _ hbc ih =>
    intro k; rw [hbc.2.2]; exact (ih k).trans Finset.subset_union_left

/-- Iterating "bring robot `i` to a suitable position, then run a covering round" makes
every robot visit every vertex. -/
theorem iterate_rounds {S : Finset W} {Vis : W → Finset W}
    (hround : ∀ p : ι → W, Function.Injective p → Finset.univ.image p = S →
      ∃ q E, Function.Injective q ∧ Finset.univ.image q = S ∧ LWalks G p q E ∧
        ∀ k, Vis (p k) ⊆ E k)
    (hswap : ∀ p : ι → W, Function.Injective p → Finset.univ.image p = S → ∀ i z, z ∈ S →
      ∃ p' D, Function.Injective p' ∧ Finset.univ.image p' = S ∧ p' i = z ∧ LWalks G p p' D)
    (hcov : ∀ w, ∃ z ∈ S, w ∈ Vis z ∨ w = z) (P : Finset (ι × W)) :
    ∀ (p : ι → W) (A : ι → Finset W), Function.Injective p → Finset.univ.image p = S →
      (∀ k, p k ∈ A k) → ∃ Q, ReflTransGen (LStep G) (p, A) Q ∧ Function.Injective Q.1 ∧
        Finset.univ.image Q.1 = S ∧ (∀ k, Q.1 k ∈ Q.2 k) ∧ ∀ x ∈ P, x.2 ∈ Q.2 x.1 := by
  induction P using Finset.induction_on with
  | empty =>
    intro p A hp himg hA
    exact ⟨(p, A), ReflTransGen.refl, hp, himg, hA, by simp⟩
  | insert x P _ ih =>
    intro p A hp himg hA
    obtain ⟨Q1, h1, hinj1, himg1, hpos1, hP1⟩ := ih p A hp himg hA
    obtain ⟨z, hz, hxz⟩ := hcov x.2
    obtain ⟨p', D', hinj', himg', hpz, hw'⟩ := hswap Q1.1 hinj1 himg1 x.1 z hz
    obtain ⟨q, E, hinjq, himgq, hwq, hvis⟩ := hround p' hinj' himg'
    have r1 := hw' Q1.2
    have r2 := hwq (fun k => Q1.2 k ∪ D' k)
    have hpos' := run_pos_visited r1 hpos1
    refine ⟨_, (h1.trans r1).trans r2, hinjq, himgq, run_pos_visited r2 hpos', ?_⟩
    intro y hy
    rw [Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · rcases hxz with hxz | hxz
      · exact Finset.mem_union_right _ (hvis _ (hpz ▸ hxz))
      · exact Finset.mem_union_left _ (hxz ▸ hpz ▸ hpos' y.1)
    · exact run_mono r2 _ (run_mono r1 _ (hP1 y hy))

end Labelled2

/-! ## Completely mobile variant -/

section CompMobile

variable {V : Type*} [Fintype V] [DecidableEq V] {X : SimpleGraph V} {s t : V → Fin 4}

theorem adj_of_disjSum {F : Finset (BV V)} (hF : IsCl X s t F) (Bk : Finset (Bank V)) :
    ∀ x ∈ F.disjSum Bk, ∀ y ∈ F.disjSum Bk, x ≠ y → (host X s t).Adj x y := by
  intro a ha b hb hab
  rcases a with a | i
  · rcases b with b | j
    · simp only [Finset.inl_mem_disjSum] at ha hb
      exact host_adj_inl.mpr (hF a ha b hb (by simpa using hab))
    · exact host_adj_inr_right.mpr hab
  · exact host_adj_inr_left.mpr hab

/-- **Labelled mobility implies reconfigurability.** -/
theorem reconf_of_completelyMobile (hs : Proper4 X s) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {p : κ → HV V} (hcm : CompletelyMobile (host X s t) p)
    (hcard : robots V ≤ Fintype.card κ) : Reconf X s t := by
  obtain ⟨hp, hgp, Q, hQ, hall⟩ := hcm
  obtain ⟨_, B, hB, hA0, hvis⟩ := project_run hQ hp (Finset.univ.image p)
  have hne : Nonempty κ := by
    rw [← Fintype.card_pos_iff]; unfold robots at hcard; omega
  obtain ⟨k⟩ := hne
  have hBu : B = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro w
    have := hvis k (by rw [hall k]; exact Finset.mem_univ w)
    rcases Finset.mem_union.mp this with h | h
    · simp only [Finset.mem_singleton] at h
      exact hA0 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
    · exact h
  refine reconf_of_mobile hs (S := Finset.univ.image p) ⟨hgp, _, hB, hBu⟩ ?_
  rw [Finset.card_image_of_injective _ hp, Finset.card_univ]; exact hcard

/-- **Reconfigurability implies complete mobility from the supplied start, for every
labelling of the robots.** -/
theorem completelyMobile_of_reconf (hs : Proper4 X s) (ht : Proper4 X t) (h : Reconf X s t)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (p : κ → HV V) (hp : Function.Injective p)
    (himg : Finset.univ.image p = startSet s) : CompletelyMobile (host X s t) p := by
  obtain ⟨D, hD, hcov⟩ := closed_tour hs ht h
  set S := conf (Fs s) with hS
  -- the fixed reference labelling by the occupied positions themselves
  have hlift := lift_run (hD ∅) (Subtype.val : {w // w ∈ S} → HV V) Subtype.val_injective
    (by ext w; simp)
  obtain ⟨q0, E0, hinj0, himg0, hw0, hsub0⟩ := hlift
  simp only [Finset.empty_union] at himg0 hsub0
  classical
  let Vis : HV V → Finset (HV V) := fun w => if hw : w ∈ S then E0 ⟨w, hw⟩ else ∅
  have hcov' : ∀ w, ∃ z ∈ S, w ∈ Vis z ∨ w = z := by
    intro w
    rcases hcov w with hw | hw
    · exact ⟨w, hw, Or.inr rfl⟩
    · have := hsub0 hw
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at this
      obtain ⟨j, hj⟩ := this
      exact ⟨j.1, j.2, Or.inl (by simpa [Vis, j.2] using hj)⟩
  have hround : ∀ p : κ → HV V, Function.Injective p → Finset.univ.image p = S →
      ∃ q E, Function.Injective q ∧ Finset.univ.image q = S ∧ LWalks (host X s t) p q E ∧
        ∀ k, Vis (p k) ⊆ E k := by
    intro p hp himg
    have hmem : ∀ k, p k ∈ S := fun k => himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
    let e : κ ≃ {w // w ∈ S} := Equiv.ofBijective (fun k => ⟨p k, hmem k⟩) ⟨
      fun a b hab => hp (congrArg Subtype.val hab), fun ⟨w, hw⟩ => by
        rw [← himg] at hw
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw
        obtain ⟨k, rfl⟩ := hw
        exact ⟨k, rfl⟩⟩
    have hw := lwalks_relabel e hw0
    have hpe : (Subtype.val ∘ e) = p := rfl
    rw [hpe] at hw
    refine ⟨q0 ∘ e, E0 ∘ e, hinj0.comp e.injective, ?_, hw, ?_⟩
    · refine Eq.trans ?_ himg0; ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨k, hk⟩ => ⟨e k, hk⟩, fun ⟨k, hk⟩ => ⟨e.symm k, by simpa using hk⟩⟩
    · intro k
      have : e k = ⟨p k, hmem k⟩ := rfl
      simp only [Function.comp_apply, this, Vis, hmem k, dite_true]
      exact subset_rfl
  have hswap : ∀ p : κ → HV V, Function.Injective p → Finset.univ.image p = S → ∀ i z, z ∈ S →
      ∃ p' D, Function.Injective p' ∧ Finset.univ.image p' = S ∧ p' i = z ∧
        LWalks (host X s t) p p' D := by
    intro p hp himg i z hz
    refine swap_walk (h := .inr (Fin.last _)) (by simp [hS, conf]) ?_ hp himg i hz
    have hsub : insert (.inr (Fin.last _)) S ⊆ (Fs s).disjSum Finset.univ := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · simp
      · rcases w with b | j
        · simpa [hS, conf] using hw
        · simp
    intro x hx y hy hxy
    exact adj_of_disjSum (isCl_Fs hs) _ x (hsub hx) y (hsub hy) hxy
  -- the first move: bank robot at the last bank vertex moves to bank vertex `0`
  have hlast : (.inr (Fin.last _) : HV V) ∈ Finset.univ.image p := himg ▸ last_mem_startSet
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hlast
  obtain ⟨i0, hi0⟩ := hlast
  have hy0 : (.inr 0 : HV V) ∉ Set.range p := by
    rintro ⟨k, hk⟩
    have := Finset.mem_image_of_mem p (Finset.mem_univ k)
    rw [hk, himg] at this
    exact zero_not_mem_startSet this
  have himg1 : Finset.univ.image (Function.update p i0 (.inr 0)) = S := by
    rw [image_update hp hy0, himg, hi0, hS, conf_eq_startSet]
  have step1 : LStep (host X s t) (p, fun k => {p k})
      (Function.update p i0 (.inr 0), fun k => {p k} ∪ {Function.update p i0 (.inr 0) k}) :=
    ⟨⟨i0, .inr 0, hy0, by
        show (host X s t).Adj (p i0) (.inr 0)
        rw [hi0]; exact host_adj_inr_left.mpr (fun h => bank_zero_ne_last (Sum.inr_injective h).symm),
        rfl⟩, by rw [himg1]; exact isGP_disjSum (isCl_Fs hs) _, rfl⟩
  obtain ⟨Q, hQ, -, -, -, hall⟩ := iterate_rounds hround hswap hcov' Finset.univ
    (Function.update p i0 (.inr 0)) _ (injective_update hp hy0) himg1
    (fun k => Finset.mem_union_right _ (Finset.mem_singleton_self _))
  refine ⟨hp, himg ▸ isGP_startSet hs, Q, (ReflTransGen.single step1).trans hQ, ?_⟩
  intro k
  exact Finset.eq_univ_of_forall fun w => hall (k, w) (Finset.mem_univ _)

/-- **Main theorem (completely mobile threshold).** Some placement of at least `R`
labelled robots on the host is completely mobile (every robot visits every vertex) iff `s`
reconfigures to `t`. -/
theorem compMobAtLeast_iff_reconf (hs : Proper4 X s) (ht : Proper4 X t) :
    CompMobAtLeast (host X s t) (robots V) ↔ Reconf X s t := by
  constructor
  · rintro ⟨n, hn, p, hcm⟩
    exact reconf_of_completelyMobile hs hcm (by simpa using hn)
  · intro h
    refine ⟨(startSet s).card, card_startSet.ge, fun i => ((startSet s).equivFin.symm i).1, ?_⟩
    apply completelyMobile_of_reconf hs ht h
    · intro a b hab
      exact (startSet s).equivFin.symm.injective (Subtype.val_injective hab)
    · ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact ((startSet s).equivFin.symm i).2
      · intro hw; exact ⟨(startSet s).equivFin ⟨w, hw⟩, by simp⟩

/-- **Main theorem (completely mobile, supplied start, arbitrary labels).** For every
labelling `p` of the robots on the supplied initial set, the labelled configuration is
completely mobile iff `s` reconfigures to `t`. -/
theorem startSet_completelyMobile_iff (hs : Proper4 X s) (ht : Proper4 X t)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (p : κ → HV V) (hp : Function.Injective p)
    (himg : Finset.univ.image p = startSet s) :
    CompletelyMobile (host X s t) p ↔ Reconf X s t := by
  constructor
  · intro hcm
    refine reconf_of_completelyMobile hs hcm ?_
    have := Finset.card_image_of_injective Finset.univ hp
    rw [himg, card_startSet, Finset.card_univ] at this
    omega
  · exact fun h => completelyMobile_of_reconf hs ht h p hp himg

end CompMobile

/-! ## Equivalent sequence formulation of mobility -/

section Sequence

variable {W : Type*} [DecidableEq W] [Fintype W] (G : SimpleGraph W)

/-- Mobility as a finite sequence of configurations `σ 0 = S, σ 1, …, σ n`: consecutive
configurations differ by one robot sliding along an edge to an empty vertex, every
configuration is in general position, and every vertex is occupied at some time. -/
def MobileSeq (S : Finset W) : Prop :=
  IsGP G S ∧ ∃ (n : ℕ) (σ : ℕ → Finset W), σ 0 = S ∧
    (∀ i < n, Slide G (σ i) (σ (i + 1)) ∧ IsGP G (σ (i + 1))) ∧ ∀ v, ∃ i ≤ n, v ∈ σ i

variable {G}

theorem seq_of_run {S A : Finset W} {Q : Finset W × Finset W}
    (h : ReflTransGen (Step G) (S, A) Q) :
    ∃ (n : ℕ) (σ : ℕ → Finset W), σ 0 = S ∧ σ n = Q.1 ∧
      (∀ i < n, Slide G (σ i) (σ (i + 1)) ∧ IsGP G (σ (i + 1))) ∧
      ∀ v ∈ Q.2, v ∈ A ∨ ∃ i ≤ n, v ∈ σ i := by
  induction h with
  | refl => exact ⟨0, fun _ => S, rfl, rfl, by simp, fun v hv => Or.inl hv⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, σ, h0, hn, hst, hv⟩ := ih
    refine ⟨n + 1, fun i => if i = n + 1 then c.1 else σ i, by simp [h0], by simp, ?_, ?_⟩
    · intro i hi
      by_cases hin : i = n
      · subst hin; simp [hn, hbc.1, hbc.2.1]
      · have hi' : i < n := by omega
        have e1 : i ≠ n + 1 := by omega
        have e2 : i + 1 ≠ n + 1 := by omega
        simp only [e1, e2, ite_false]
        exact hst i hi'
    · intro v hvc
      rw [hbc.2.2, Finset.mem_union] at hvc
      rcases hvc with hvc | hvc
      · rcases hv v hvc with h | ⟨i, hi, hvi⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, by simp [show i ≠ n + 1 by omega, hvi]⟩
      · exact Or.inr ⟨n + 1, le_rfl, by simp [hvc]⟩

theorem run_of_seq {S : Finset W} {n : ℕ} {σ : ℕ → Finset W} (h0 : σ 0 = S)
    (hst : ∀ i < n, Slide G (σ i) (σ (i + 1)) ∧ IsGP G (σ (i + 1))) :
    ∀ k ≤ n, ReflTransGen (Step G) (S, S) (σ k, (Finset.range (k + 1)).biUnion σ) := by
  intro k
  induction k with
  | zero => intro _; simp [h0]; exact ReflTransGen.refl
  | succ k ih =>
    intro hk
    refine (ih (by omega)).tail ⟨(hst k (by omega)).1, (hst k (by omega)).2, ?_⟩
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]

/-- The state-based definition `Mobile` agrees with the sequence definition. -/
theorem mobile_iff_mobileSeq (S : Finset W) : Mobile G S ↔ MobileSeq G S := by
  constructor
  · rintro ⟨hgp, Q, hQ, hQu⟩
    obtain ⟨n, σ, h0, _, hst, hv⟩ := seq_of_run hQ
    refine ⟨hgp, n, σ, h0, hst, fun v => ?_⟩
    rcases hv v (hQu ▸ Finset.mem_univ v) with h | h
    · exact ⟨0, Nat.zero_le _, h0 ▸ h⟩
    · exact h
  · rintro ⟨hgp, n, σ, h0, hst, hv⟩
    refine ⟨hgp, _, run_of_seq h0 hst n le_rfl, ?_⟩
    apply Finset.eq_univ_of_forall
    intro v
    obtain ⟨i, hi, hvi⟩ := hv v
    simp only [Finset.mem_biUnion, Finset.mem_range]
    exact ⟨i, by omega, hvi⟩

end Sequence

end MobileGPComplexity

