import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.Basic

/-!
# Balls, ball types and hosts

The basic notions of Lehner's Problem 35.3.  A graph is a simple graph on a countable vertex type, a
class of graphs is a set `𝒢 : Set Gph`, `ball G v r` is the set of vertices at distance at most `r`
from `v`, and `BallType 𝒢 r` is the type of isomorphism classes of the rooted induced balls of
radius `r` in members of `𝒢`.  The second half of the file rewrites rooted ball isomorphisms as
functions between the vertex types, which is the form used in the proofs.
-/

namespace SmallClassUniversal

/-- A finite or countably infinite simple graph. -/
structure Gph where
  /-- The vertices. -/
  V : Type
  [countable : Countable V]
  /-- The graph. -/
  graph : SimpleGraph V

attribute [instance] Gph.countable

variable {V W U : Type} {G : SimpleGraph V} {G' : SimpleGraph W} {G'' : SimpleGraph U}

/-- The vertices at distance at most `r` from `v`. -/
def ball (G : SimpleGraph V) (v : V) (r : ℕ) : Set V := {w | G.edist v w ≤ r}

theorem mem_ball_self (G : SimpleGraph V) (v : V) (r : ℕ) : v ∈ ball G v r := by
  simp [ball]

/-- The induced balls of radius `r` around `v` and `v'` are isomorphic as rooted graphs. -/
def RootedBallIso (G : SimpleGraph V) (v : V) (G' : SimpleGraph W) (v' : W) (r : ℕ) : Prop :=
  ∃ φ : G.induce (ball G v r) ≃g G'.induce (ball G' v' r),
    φ ⟨v, mem_ball_self G v r⟩ = ⟨v', mem_ball_self G' v' r⟩

/-- A vertex of a member of the class `𝒢`. -/
abbrev Point (𝒢 : Set Gph) : Type 1 := Σ g : 𝒢, g.1.V

/-- Two vertices of members of `𝒢` are equivalent if their rooted balls of radius `r` are
isomorphic. -/
def ballSetoid (𝒢 : Set Gph) (r : ℕ) : Setoid (Point 𝒢) where
  r p q := RootedBallIso p.1.1.graph p.2 q.1.1.graph q.2 r
  iseqv :=
    { refl := fun p => ⟨SimpleGraph.Iso.refl, rfl⟩
      symm := by
        rintro p q ⟨φ, h⟩
        exact ⟨φ.symm, by rw [← h]; simp⟩
      trans := by
        rintro p q s ⟨φ, h⟩ ⟨ψ, h'⟩
        exact ⟨φ.trans ψ, by rw [← h', ← h]; rfl⟩ }

/-- The isomorphism types of the rooted balls of radius `r` in members of `𝒢`. -/
def BallType (𝒢 : Set Gph) (r : ℕ) : Type 1 := Quotient (ballSetoid 𝒢 r)

/-- `β_𝒢(r) ≤ x`: there are finitely many types of rooted balls of radius `r`, and at most `x`. -/
def BallCountLE (𝒢 : Set Gph) (r : ℕ) (x : ℝ) : Prop :=
  Finite (BallType 𝒢 r) ∧ (Nat.card (BallType 𝒢 r) : ℝ) ≤ x

/-- Every vertex has at most `d` neighbours. -/
def MaxDegLE (G : SimpleGraph V) (d : ℕ) : Prop := ∀ v, (G.neighborSet v).encard ≤ d

/-- The graph has finite maximum degree. -/
def FiniteMaxDeg (G : SimpleGraph V) : Prop := ∃ d, MaxDegLE G d

/-! ### Balls -/

theorem mem_ball_iff {v w : V} {r : ℕ} :
    w ∈ ball G v r ↔ ∃ p : G.Walk v w, p.length ≤ r := by
  constructor
  · intro h
    have hne : G.edist v w ≠ ⊤ := fun h' => by simp [ball, h'] at h
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    refine ⟨p, ?_⟩
    have : (p.length : ℕ∞) ≤ r := hp ▸ h
    exact_mod_cast this
  · rintro ⟨p, hp⟩
    exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hp)

theorem mem_ball_zero {v w : V} : w ∈ ball G v 0 ↔ w = v := by
  change G.edist v w ≤ ((0 : ℕ) : ℕ∞) ↔ w = v
  rw [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff, eq_comm]

theorem ball_mono {v : V} {r s : ℕ} (h : r ≤ s) : ball G v r ⊆ ball G v s := fun _ hw =>
  le_trans (show G.edist v _ ≤ r from hw) (by exact_mod_cast h)

theorem mem_ball_succ_of_adj {v u w : V} {r : ℕ} (hu : u ∈ ball G v r) (h : G.Adj u w) :
    w ∈ ball G v (r + 1) := by
  obtain ⟨p, hp⟩ := mem_ball_iff.1 hu
  exact mem_ball_iff.2 ⟨p.concat h, by simpa using hp⟩

theorem mem_ball_succ {v w : V} {r : ℕ} :
    w ∈ ball G v (r + 1) ↔ w ∈ ball G v r ∨ ∃ u ∈ ball G v r, G.Adj u w := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := mem_ball_iff.1 h
    by_cases hn : p.Nil
    · exact Or.inl (hn.eq ▸ mem_ball_self G v r)
    · refine Or.inr ⟨p.penultimate, mem_ball_iff.2 ⟨p.dropLast, ?_⟩, p.adj_penultimate hn⟩
      simp only [SimpleGraph.Walk.length_dropLast]
      omega
  · rintro (h | ⟨u, hu, h⟩)
    · exact ball_mono (Nat.le_succ r) h
    · exact mem_ball_succ_of_adj hu h

/-- The ball of radius `r` in a graph of maximum degree at most `D` has at most `(D+1)^r`
vertices. -/
theorem encard_ball_le {D : ℕ} (hG : MaxDegLE G D) (v : V) (r : ℕ) :
    (ball G v r).encard ≤ ((D + 1) ^ r : ℕ) := by
  classical
  induction r with
  | zero =>
    have : ball G v 0 = {v} := by ext w; simp [mem_ball_zero]
    simp [this]
  | succ r ih =>
    have hfin : (ball G v r).Finite := Set.finite_of_encard_le_coe ih
    have hsub : ball G v (r + 1) ⊆ ⋃ u ∈ hfin.toFinset, insert u (G.neighborSet u) := by
      intro w hw
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_insert_iff]
      rcases mem_ball_succ.1 hw with h | ⟨u, hu, h⟩
      · exact ⟨w, h, Or.inl rfl⟩
      · exact ⟨u, hu, Or.inr h⟩
    have h1 : ∀ u, (insert u (G.neighborSet u)).encard ≤ ((D + 1 : ℕ) : ℕ∞) := fun u =>
      (Set.encard_insert_le _ _).trans (by push_cast; gcongr; exact hG u)
    have h2 : ∀ s : Finset V, (⋃ u ∈ s, insert u (G.neighborSet u)).encard
        ≤ ((s.card * (D + 1) : ℕ) : ℕ∞) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
        refine (Set.encard_union_le _ _).trans ((add_le_add (h1 a) ih).trans ?_)
        norm_cast
        rw [add_mul, one_mul, add_comm]
    refine (Set.encard_le_encard hsub).trans ((h2 _).trans ?_)
    rw [hfin.encard_eq_coe_toFinset_card] at ih
    have ih' : hfin.toFinset.card ≤ (D + 1) ^ r := by exact_mod_cast ih
    exact_mod_cast (Nat.mul_le_mul_right (D + 1) ih').trans (pow_succ _ _).ge

theorem ball_finite (hG : ∀ v, (G.neighborSet v).Finite) (v : V) (r : ℕ) :
    (ball G v r).Finite := by
  induction r with
  | zero => exact (Set.finite_singleton v).subset fun w hw => mem_ball_zero.1 hw
  | succ r ih =>
    refine (ih.union (ih.biUnion fun u _ => hG u)).subset fun w hw => ?_
    rcases mem_ball_succ.1 hw with h | ⟨u, hu, h⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_biUnion hu h)

/-! ### Ball isomorphisms as functions -/

/-- The function `φ` restricts to a rooted isomorphism between the balls of radius `r`. -/
structure BallMap (G : SimpleGraph V) (v : V) (G' : SimpleGraph W) (v' : W) (r : ℕ)
    (φ : V → W) : Prop where
  root : φ v = v'
  maps : ∀ a ∈ ball G v r, φ a ∈ ball G' v' r
  inj : ∀ a ∈ ball G v r, ∀ b ∈ ball G v r, φ a = φ b → a = b
  surj : ∀ b ∈ ball G' v' r, ∃ a ∈ ball G v r, φ a = b
  adj : ∀ a ∈ ball G v r, ∀ b ∈ ball G v r, (G'.Adj (φ a) (φ b) ↔ G.Adj a b)

theorem rootedBallIso_iff {v : V} {v' : W} {r : ℕ} :
    RootedBallIso G v G' v' r ↔ ∃ φ, BallMap G v G' v' r φ := by
  classical
  constructor
  · rintro ⟨φ, h⟩
    have key : ∀ a (ha : a ∈ ball G v r),
        (if h : a ∈ ball G v r then (φ ⟨a, h⟩ : W) else v') = φ ⟨a, ha⟩ := fun a ha => dite_eq_left ha
    refine ⟨fun a => if h : a ∈ ball G v r then φ ⟨a, h⟩ else v', ?_, ?_, ?_, ?_, ?_⟩
    · rw [key _ (mem_ball_self G v r), h]
    · intro a ha
      rw [key a ha]
      exact (φ ⟨a, ha⟩).2
    · intro a ha b hb hab
      rw [key a ha, key b hb] at hab
      simpa using φ.injective (Subtype.ext hab)
    · intro b hb
      obtain ⟨⟨a, ha⟩, hab⟩ := φ.surjective ⟨b, hb⟩
      exact ⟨a, ha, by rw [key a ha, hab]⟩
    · intro a ha b hb
      rw [key a ha, key b hb]
      exact φ.map_adj_iff (v := ⟨a, ha⟩) (w := ⟨b, hb⟩)
  · rintro ⟨φ, h⟩
    let f : ball G v r → ball G' v' r := fun a => ⟨φ a, h.maps a a.2⟩
    have hf : Function.Bijective f := by
      constructor
      · intro a b hab
        exact Subtype.ext (h.inj a a.2 b b.2 (congrArg Subtype.val hab))
      · rintro ⟨b, hb⟩
        obtain ⟨a, ha, hab⟩ := h.surj b hb
        exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
    exact ⟨⟨Equiv.ofBijective f hf, fun {a b} => h.adj a a.2 b b.2⟩, Subtype.ext h.root⟩

namespace BallMap

variable {v : V} {v' : W} {r : ℕ} {φ : V → W}

theorem maps_le (h : BallMap G v G' v' r φ) {k : ℕ} (hk : k ≤ r) :
    ∀ a ∈ ball G v k, φ a ∈ ball G' v' k := by
  induction k with
  | zero => intro a ha; rw [mem_ball_zero] at ha ⊢; rw [ha, h.root]
  | succ k ih =>
    intro a ha
    rcases mem_ball_succ.1 ha with h1 | ⟨u, hu, h1⟩
    · exact ball_mono k.le_succ (ih (by omega) a h1)
    · exact mem_ball_succ_of_adj (ih (by omega) u hu)
        ((h.adj u (ball_mono (by omega) hu) a (ball_mono hk ha)).2 h1)

theorem surj_le (h : BallMap G v G' v' r φ) {k : ℕ} (hk : k ≤ r) :
    ∀ b ∈ ball G' v' k, ∃ a ∈ ball G v k, φ a = b := by
  induction k with
  | zero => intro b hb; exact ⟨v, mem_ball_self G v 0, by rw [mem_ball_zero.1 hb, h.root]⟩
  | succ k ih =>
    intro b hb
    rcases mem_ball_succ.1 hb with h1 | ⟨u, hu, h1⟩
    · obtain ⟨a, ha, hab⟩ := ih (by omega) b h1
      exact ⟨a, ball_mono k.le_succ ha, hab⟩
    · obtain ⟨u', hu', rfl⟩ := ih (by omega) u hu
      obtain ⟨a, ha, rfl⟩ := h.surj b (ball_mono hk hb)
      exact ⟨a, mem_ball_succ_of_adj hu' ((h.adj u' (ball_mono (by omega) hu') a ha).1 h1), rfl⟩

theorem mem_iff (h : BallMap G v G' v' r φ) {k : ℕ} (hk : k ≤ r) {a : V} (ha : a ∈ ball G v r) :
    φ a ∈ ball G' v' k ↔ a ∈ ball G v k := by
  refine ⟨fun h1 => ?_, h.maps_le hk a⟩
  obtain ⟨b, hb, hab⟩ := h.surj_le hk _ h1
  rwa [← h.inj b (ball_mono hk hb) a ha hab]

theorem mono (h : BallMap G v G' v' r φ) {k : ℕ} (hk : k ≤ r) : BallMap G v G' v' k φ where
  root := h.root
  maps := h.maps_le hk
  inj a ha b hb := h.inj a (ball_mono hk ha) b (ball_mono hk hb)
  surj := h.surj_le hk
  adj a ha b hb := h.adj a (ball_mono hk ha) b (ball_mono hk hb)

end BallMap

theorem RootedBallIso.mono {v : V} {v' : W} {r k : ℕ} (h : RootedBallIso G v G' v' r)
    (hk : k ≤ r) : RootedBallIso G v G' v' k := by
  obtain ⟨φ, hφ⟩ := rootedBallIso_iff.1 h
  exact rootedBallIso_iff.2 ⟨φ, hφ.mono hk⟩

/-- Counting ball types: if equal codes force isomorphic balls, there are at most as many ball types
as codes. -/
theorem ballCountLE_of_code {𝒢 : Set Gph} {r : ℕ} {K : Type*} [Finite K] (c : Point 𝒢 → K)
    (hc : ∀ p q, c p = c q → RootedBallIso p.1.1.graph p.2 q.1.1.graph q.2 r) :
    BallCountLE 𝒢 r (Nat.card K) := by
  have hinj : Function.Injective fun x : BallType 𝒢 r => c (Quotient.out x) := by
    intro x y hxy
    rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    exact Quotient.sound (hc _ _ hxy)
  exact ⟨Finite.of_injective _ hinj, by exact_mod_cast Nat.card_le_card_of_injective _ hinj⟩

theorem BallCountLE.mono {𝒢 : Set Gph} {r : ℕ} {x y : ℝ} (h : BallCountLE 𝒢 r x) (hxy : x ≤ y) :
    BallCountLE 𝒢 r y := ⟨h.1, h.2.trans hxy⟩

end SmallClassUniversal
