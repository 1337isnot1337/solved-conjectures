import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Preorder.Finite

/-!
# General position and terminal sets

Definitions for an arbitrary distance function, the equivalent descriptions by shortest paths in a
connected graph, the existence of terminal sets in diameter at most three, and the relation between
terminal sets and layers of Cartesian products.
-/

namespace WeltonKhudairiTuiteTerminalSet

variable {V R : Type*}

/-- No three distinct members `x,y,z` of `S` satisfy `d(x,z) = d(x,y) + d(y,z)`. -/
def GeneralPosition [Add R] (d : V → V → R) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → d x z ≠ d x y + d y z

/-- Two distinct members `y,z` of `S` satisfy `d(x,z) = d(x,y) + d(y,z)`. -/
def Witnesses [Add R] (d : V → V → R) (S : Set V) (x : V) : Prop :=
  ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ d x z = d x y + d y z

/-- A terminal set is in general position and witnesses every point outside it. -/
def IsTerminal [Add R] (d : V → V → R) (S : Set V) : Prop :=
  GeneralPosition d S ∧ ∀ x ∉ S, Witnesses d S x

lemma GeneralPosition.mono [Add R] {d : V → V → R} {S T : Set V} (h : GeneralPosition d S)
    (hT : T ⊆ S) : GeneralPosition d T :=
  fun x hx y hy z hz => h x (hT hx) y (hT hy) z (hT hz)

lemma Witnesses.mono [Add R] {d : V → V → R} {S T : Set V} {x : V} (h : Witnesses d S x)
    (hT : S ⊆ T) : Witnesses d T x := by
  obtain ⟨y, hy, z, hz, h⟩ := h
  exact ⟨y, hT hy, z, hT hz, h⟩

/-- A terminal set is a maximal set in general position. -/
theorem IsTerminal.maximal [Add R] {d : V → V → R} {S : Set V} (h : IsTerminal d S) :
    Maximal (GeneralPosition d) S := by
  refine ⟨h.1, fun T hT hST x hx => ?_⟩
  by_contra hxS
  obtain ⟨y, hy, z, hz, hne, he⟩ := h.2 x hxS
  exact hT x hx y (hST hy) z (hST hz) (fun h => hxS (h ▸ hy)) hne (fun h => hxS (h ▸ hz)) he

/-! ### Shortest paths -/

section Geodesic

variable {G : SimpleGraph V}

/-- Along a shortest path the distance of two vertices is the difference of their positions. -/
lemma dist_getVert (hG : G.Connected) {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have h1 : G.dist u (p.getVert i) ≤ i := (SimpleGraph.dist_le (p.take i)).trans (by simp)
  have h3 : G.dist (p.getVert j) v ≤ p.length - j :=
    (SimpleGraph.dist_le (p.drop j)).trans (by simp)
  have h2 : G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
    have h := SimpleGraph.dist_le ((p.drop i).take (j - i))
    have he : (p.drop i).getVert (j - i) = p.getVert j := by
      rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_cancel' hij]
    exact he ▸ h.trans (by simp)
  have h4 := hG.dist_triangle (u := u) (v := p.getVert i) (w := v)
  have h5 := hG.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := v)
  omega

/-- A distance equality is realized by a shortest path through the middle vertex. -/
lemma exists_geodesic (hG : G.Connected) {x y z : V} (h : G.dist x z = G.dist x y + G.dist y z) :
    ∃ p : G.Walk x z, p.length = G.dist x z ∧ y ∈ p.support := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist y z
  exact ⟨p.append q, by rw [SimpleGraph.Walk.length_append, hp, hq, h],
    by rw [SimpleGraph.Walk.mem_support_append_iff]; exact .inl p.end_mem_support⟩

/-- In a connected graph a set is in general position exactly when no shortest path contains three
distinct members of it. -/
theorem generalPosition_iff (hG : G.Connected) (S : Set V) :
    GeneralPosition G.dist S ↔
      ∀ (u v : V) (p : G.Walk u v), p.length = G.dist u v →
        ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z →
          ¬ (x ∈ p.support ∧ y ∈ p.support ∧ z ∈ p.support) := by
  constructor
  · rintro h u v p hp x hx y hy z hz hxy hyz hxz ⟨h1, h2, h3⟩
    obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp h1
    obtain ⟨j, rfl, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp h2
    obtain ⟨k, rfl, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp h3
    -- it suffices to treat ordered positions
    have key : ∀ a b c, a ≤ b → b ≤ c → c ≤ p.length → p.getVert a ∈ S → p.getVert b ∈ S →
        p.getVert c ∈ S → p.getVert a ≠ p.getVert b → p.getVert b ≠ p.getVert c →
        p.getVert a ≠ p.getVert c → False := by
      intro a b c hab hbc hc ha hb hc' h1 h2 h3
      refine h _ ha _ hb _ hc' h1 h2 h3 ?_
      rw [dist_getVert hG p hp hab (hbc.trans hc), dist_getVert hG p hp hbc hc,
        dist_getVert hG p hp (hab.trans hbc) hc]
      omega
    rcases le_total i j with h1 | h1 <;> rcases le_total j k with h2 | h2 <;>
      rcases le_total i k with h3 | h3
    · exact key i j k h1 h2 hk hx hy hz hxy hyz hxz
    · exact key i j k h1 h2 hk hx hy hz hxy hyz hxz
    · exact key i k j h3 h2 hj hx hz hy hxz hyz.symm hxy
    · exact key k i j h3 h1 hj hz hx hy hxz.symm hxy hyz.symm
    · exact key j i k h1 h3 hk hy hx hz hxy.symm hxz hyz
    · exact key j k i h2 h3 hi hy hz hx hyz hxz.symm hxy.symm
    · exact key k j i h2 h1 hi hz hy hx hyz.symm hxy.symm hxz.symm
    · exact key k j i h2 h1 hi hz hy hx hyz.symm hxy.symm hxz.symm
  · intro h x hx y hy z hz h1 h2 h3 he
    obtain ⟨p, hp, hyp⟩ := exists_geodesic hG he
    exact h x z p hp x hx y hy z hz h1 h2 h3 ⟨p.start_mem_support, hyp, p.end_mem_support⟩

/-- In a connected graph `S` witnesses `x` exactly when some shortest path starting at `x` contains
two members of `S`. -/
theorem witnesses_iff (hG : G.Connected) (S : Set V) (x : V) :
    Witnesses G.dist S x ↔
      ∃ (v : V) (p : G.Walk x v), p.length = G.dist x v ∧
        ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ y ∈ p.support ∧ z ∈ p.support := by
  constructor
  · rintro ⟨y, hy, z, hz, hne, he⟩
    obtain ⟨p, hp, hyp⟩ := exists_geodesic hG he
    exact ⟨z, p, hp, y, hy, z, hz, hne, hyp, p.end_mem_support⟩
  · rintro ⟨v, p, hp, y, hy, z, hz, hne, h1, h2⟩
    obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp h1
    obtain ⟨j, rfl, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp h2
    have h0 : ∀ k ≤ p.length, G.dist x (p.getVert k) = k := fun k hk => by
      simpa using dist_getVert hG p hp (Nat.zero_le k) hk
    rcases le_total i j with h | h
    · refine ⟨_, hy, _, hz, hne, ?_⟩
      rw [h0 i hi, h0 j hj, dist_getVert hG p hp h hj]; omega
    · refine ⟨_, hz, _, hy, hne.symm, ?_⟩
      rw [h0 i hi, h0 j hj, dist_getVert hG p hp h hi]; omega

/-- The definition of Welton, Khudairi and Tuite: a maximal set in general position such that every
vertex outside it is the first vertex of a shortest path containing two of its members. -/
theorem isTerminal_iff (hG : G.Connected) (S : Set V) :
    IsTerminal G.dist S ↔ Maximal (GeneralPosition G.dist) S ∧
      ∀ x ∉ S, ∃ (v : V) (p : G.Walk x v), p.length = G.dist x v ∧
        ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ y ∈ p.support ∧ z ∈ p.support := by
  constructor
  · exact fun h => ⟨h.maximal, fun x hx => (witnesses_iff hG S x).mp (h.2 x hx)⟩
  · exact fun h => ⟨h.1.1, fun x hx => (witnesses_iff hG S x).mpr (h.2 x hx)⟩

end Geodesic

/-! ### Diameter at most three -/

section Small

variable [Finite V] {d : V → V → ℕ}

/-- A finite metric space with integer distances at most three has a terminal set. -/
theorem exists_isTerminal_of_le_three (hpos : ∀ x y, x ≠ y → d x y ≠ 0)
    (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (h3 : ∀ x y, d x y ≤ 3) : ∃ S, IsTerminal d S := by
  classical
  have := Fintype.ofFinite V
  -- outside points that are not witnessed stay at distance at least two
  let Inv : Set V → Prop := fun S =>
    GeneralPosition d S ∧ ∀ x ∉ S, Witnesses d S x ∨ ∀ s ∈ S, 2 ≤ d x s
  obtain ⟨S, -, hS, hmax⟩ := (Set.toFinite {S | Inv S}).exists_le_maximal
    (a := (∅ : Set V)) ⟨fun x hx => hx.elim, fun x _ => .inr fun s hs => hs.elim⟩
  obtain ⟨hgp, hout⟩ := hS
  refine ⟨S, hgp, ?_⟩
  by_contra! hne
  obtain ⟨x1, hx1S, hx1⟩ := hne
  let Q : Set V := {x | x ∉ S ∧ ¬ Witnesses d S x}
  have hQ2 : ∀ x ∈ Q, ∀ s ∈ S, 2 ≤ d x s := fun x hx => (hout x hx.1).resolve_left hx.2
  -- a point with least distance sum, and a maximal clique with the same distances to `S`
  obtain ⟨x0, hx0, hmin⟩ := Set.exists_min_image Q (fun x => ∑ s with s ∈ S, d x s)
    (Set.toFinite Q) ⟨x1, hx1S, hx1⟩
  let Cl : Set V → Prop := fun K =>
    (∀ x ∈ K, x ∈ Q ∧ ∀ s ∈ S, d x s = d x0 s) ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → d x y = 1
  obtain ⟨K, hK0, hK, hKmax⟩ := (Set.toFinite {K | Cl K}).exists_le_maximal
    (a := ({x0} : Set V)) (by
      constructor
      · rintro x rfl; exact ⟨hx0, fun _ _ => rfl⟩
      · rintro x rfl y rfl h; exact absurd rfl h)
  obtain ⟨hKQ, hKd⟩ := hK
  have hx0K : x0 ∈ K := hK0 rfl
  have hKS : ∀ k ∈ K, ∀ s ∈ S, 2 ≤ d k s := fun k hk => hQ2 k (hKQ k hk).1
  have hSK : ∀ k ∈ K, ∀ s ∈ S, 2 ≤ d s k := fun k hk s hs => hsymm s k ▸ hKS k hk s hs
  have hinv : Inv (S ∪ K) := by
    constructor
    · rintro x hx y hy z hz hxy hyz hxz he
      have hb := h3 x z
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
      · exact hgp x hx y hy z hz hxy hyz hxz he
      · refine (hKQ z hz).1.2 ⟨y, hy, x, hx, hxy.symm, ?_⟩
        rw [hsymm z x, he, hsymm z y, hsymm y x]; omega
      · have := hSK y hy x hx; have := hKS y hy z hz; omega
      · rw [hsymm x z, hsymm x y, (hKQ z hz).2 x hx, (hKQ y hy).2 x hx] at he
        exact hpos y z hyz (by omega)
      · exact (hKQ x hx).1.2 ⟨y, hy, z, hz, hyz, he⟩
      · have := hKS x hx y hy; have := hSK z hz y hy; omega
      · rw [(hKQ x hx).2 z hz, (hKQ y hy).2 z hz] at he
        exact hpos x y hxy (by omega)
      · rw [hKd x hx y hy hxy, hKd y hy z hz hyz, hKd x hx z hz hxz] at he; omega
    · intro x hx
      rw [Set.mem_union, not_or] at hx
      by_cases hw : Witnesses d (S ∪ K) x
      · exact .inl hw
      right
      have hxQ : x ∈ Q := ⟨hx.1, fun h => hw (h.mono Set.subset_union_left)⟩
      rintro s (hs | hs)
      · exact hQ2 x hxQ s hs
      by_contra hlt
      have hxs : d x s = 1 := by
        have := hpos x s fun h => hx.2 (h ▸ hs); omega
      -- then `x` is adjacent to all of `K`
      have hall : ∀ k ∈ K, d x k = 1 := fun k hk => by
        by_cases hks : s = k
        · rw [← hks, hxs]
        have h1 := hKd s hs k hk hks
        have h2 := htri x s k
        have h4 := hpos x k fun h => hx.2 (h ▸ hk)
        by_contra h5
        exact hw ⟨s, .inr hs, k, .inr hk, hks, by omega⟩
      -- and no farther from `S` than `K` is
      have hle : ∀ t ∈ S, d x t ≤ d x0 t := fun t ht => by
        by_contra h
        have h1 := htri x s t
        have h2 := (hKQ s hs).2 t ht
        refine hw ⟨s, .inr hs, t, .inl ht, fun h => (hKQ s hs).1.1 (h ▸ ht), by omega⟩
      have heq : ∀ t ∈ S, d x t = d x0 t := by
        have h1 := hmin x hxQ
        have h2 := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ.filter (· ∈ S))
          (f := fun t => d x t) (g := fun t => d x0 t)
          fun t ht => hle t (Finset.mem_filter.mp ht).2).mp
          (le_antisymm (Finset.sum_le_sum fun t ht => hle t (Finset.mem_filter.mp ht).2) h1)
        exact fun t ht => h2 t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
      refine hx.2 (hKmax (y := insert x K) ⟨?_, ?_⟩ (Set.subset_insert x K) (Set.mem_insert x K))
      · rintro y (rfl | hy)
        · exact ⟨hxQ, heq⟩
        · exact hKQ y hy
      · rintro y (rfl | hy) z (rfl | hz) hyz
        · exact absurd rfl hyz
        · exact hall z hz
        · rw [hsymm]; exact hall y hy
        · exact hKd y hy z hz hyz
  exact hx0.1 (hmax hinv Set.subset_union_left (.inr hx0K))

/-- Every finite connected graph of diameter at most three has a terminal set. -/
theorem exists_isTerminal_of_dist_le_three {G : SimpleGraph V} (hG : G.Connected)
    (h : ∀ u v, G.dist u v ≤ 3) : ∃ S, IsTerminal G.dist S :=
  exists_isTerminal_of_le_three
    (fun _ _ h => (hG.pos_dist_of_ne h).ne') (fun _ _ => SimpleGraph.dist_comm)
    (fun _ _ _ => hG.dist_triangle) h

end Small

/-! ### Layers of Cartesian products -/

section Product

open SimpleGraph

variable {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}

lemma dist_prod (hG : G.Connected) (hH : H.Connected) (x y : α × β) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  have h := edist_boxProd (G := G) (H := H) x y
  rw [← (hG x.1 y.1).coe_dist_eq_edist, ← (hH x.2 y.2).coe_dist_eq_edist,
    ← ((hG.boxProd hH) x y).coe_dist_eq_edist] at h
  exact_mod_cast h

/-- The common argument for the two kinds of layers. Here `f` and `g` are the coordinates. -/
lemma isTerminal_of_layer {D : V → V → ℕ} (hG : G.Connected) (f : V → α) (g : V → β)
    (hinj : ∀ x y, f x = f y → g x = g y → x = y) (hsurj : ∀ a b, ∃ x, f x = a ∧ g x = b)
    (hD : ∀ x y, D x y = G.dist (f x) (f y) + H.dist (g x) (g y)) (hH : H.Connected)
    [Nontrivial β] {S : Set V} (hS : Maximal (GeneralPosition D) S) {b : β}
    (hb : ∀ x ∈ S, g x = b) : IsTerminal G.dist (f '' S) := by
  have hD0 : ∀ x ∈ S, ∀ y ∈ S, D x y = G.dist (f x) (f y) := fun x hx y hy => by
    rw [hD, hb x hx, hb y hy, dist_self, add_zero]
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h1 h2 h3
    rw [← hD0 x hx y hy, ← hD0 x hx z hz, ← hD0 y hy z hz]
    exact hS.1 x hx y hy z hz (fun h => h1 (h ▸ rfl)) (fun h => h2 (h ▸ rfl))
      (fun h => h3 (h ▸ rfl))
  · intro a ha
    obtain ⟨b', hb'⟩ := exists_ne b
    obtain ⟨w, hw1, hw2⟩ := hsurj a b'
    have hwS : w ∉ S := fun h => hb' (hw2 ▸ hb w h)
    have hpos := hH.pos_dist_of_ne hb'
    have hDw : ∀ x ∈ S, D w x = G.dist a (f x) + H.dist b' b := fun x hx => by
      rw [hD, hw1, hw2, hb x hx]
    have hDw' : ∀ x ∈ S, D x w = G.dist a (f x) + H.dist b' b := fun x hx => by
      rw [hD, hw1, hw2, hb x hx, dist_comm, H.dist_comm]
    by_contra hno
    refine hwS (hS.2 (y := insert w S) ?_ (Set.subset_insert w S) (Set.mem_insert w S))
    have first : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → D w z ≠ D w y + D y z := fun y hy z hz hyz he => by
      rw [hDw z hz, hDw y hy, hD0 y hy z hz] at he
      refine hno ⟨_, Set.mem_image_of_mem f hy, _, Set.mem_image_of_mem f hz, fun h => ?_, by omega⟩
      exact hyz (hinj y z h ((hb y hy).trans (hb z hz).symm))
    rintro x (rfl | hx) y (rfl | hy) z (rfl | hz) h1 h2 h3 he
    · exact h1 rfl
    · exact h1 rfl
    · exact h3 rfl
    · exact first y hy z hz h2 he
    · exact h2 rfl
    · rw [hD0 x hx z hz, hDw' x hx, hDw z hz] at he
      have := hG.dist_triangle (u := f x) (v := a) (w := f z)
      rw [G.dist_comm (u := f x) (v := a)] at this
      omega
    · refine first y hy x hx h1.symm ?_
      rw [hDw x hx, hDw y hy, hD0 y hy x hx]
      rw [hDw' x hx, hDw' y hy, hD0 x hx y hy, G.dist_comm (u := f x)] at he
      omega
    · exact hS.1 x hx y hy z hz h1 h2 h3 he

/-- **Layers and terminal sets.** Let `G` and `H` be connected with at least two vertices each.
The copy of `S` in a layer of `G □ H` is a maximal set in general position exactly when `S` is a
terminal set of `G`. -/
theorem maximal_layer_iff [Nontrivial α] [Nontrivial β] (hG : G.Connected) (hH : H.Connected)
    (S : Set α) (b : β) :
    Maximal (GeneralPosition (G □ H).dist) (S ×ˢ {b}) ↔ IsTerminal G.dist S := by
  constructor
  · intro h
    have := isTerminal_of_layer hG Prod.fst Prod.snd (fun x y h1 h2 => Prod.ext h1 h2)
      (fun a b => ⟨(a, b), rfl, rfl⟩) (dist_prod hG hH) hH h (b := b) (fun x hx => hx.2)
    rwa [Set.fst_image_prod S (Set.singleton_nonempty b)] at this
  · intro h
    constructor
    · rintro ⟨x, _⟩ ⟨hx, rfl⟩ ⟨y, _⟩ ⟨hy, rfl⟩ ⟨z, _⟩ ⟨hz, rfl⟩ h1 h2 h3
      simp only [dist_prod hG hH, dist_self, add_zero]
      exact h.1 x hx y hy z hz (fun h => h1 (h ▸ rfl)) (fun h => h2 (h ▸ rfl))
        (fun h => h3 (h ▸ rfl))
    · rintro T hT hST ⟨a, c⟩ hac
      by_contra hn
      by_cases ha : a ∈ S
      · have hcb : c ≠ b := fun h => hn ⟨ha, h⟩
        obtain ⟨z, hz, hza⟩ : ∃ z ∈ S, z ≠ a := by
          by_contra! hall
          obtain ⟨a', ha'⟩ := exists_ne a
          obtain ⟨y, hy, z, hz, hyz, -⟩ := h.2 a' fun h => ha' (hall a' h)
          exact hyz ((hall y hy).trans (hall z hz).symm)
        refine hT (a, c) hac (a, b) (hST ⟨ha, rfl⟩) (z, b) (hST ⟨hz, rfl⟩) ?_ ?_ ?_ ?_
        · simpa using hcb
        · simpa using hza.symm
        · simp [hza.symm]
        · simp [dist_prod hG hH, add_comm]
      · obtain ⟨y, hy, z, hz, hyz, he⟩ := h.2 a ha
        refine hT (a, c) hac (y, b) (hST ⟨hy, rfl⟩) (z, b) (hST ⟨hz, rfl⟩) ?_ ?_ ?_ ?_
        · intro h; exact ha ((show a = y from congrArg Prod.fst h) ▸ hy)
        · simpa using hyz
        · intro h; exact ha ((show a = z from congrArg Prod.fst h) ▸ hz)
        · simp only [dist_prod hG hH, dist_self, he]; omega

/-- If `G` is connected with at least two vertices and has no terminal set, then no maximal set in
general position of the Cartesian square of `G` lies in a single layer of either kind. -/
theorem no_maximal_in_layer [Nontrivial α] (hG : G.Connected)
    (hno : ∀ S : Set α, ¬ IsTerminal G.dist S) (S : Set (α × α))
    (hS : Maximal (GeneralPosition (G □ G).dist) S) (a : α) :
    ¬ (∀ x ∈ S, x.2 = a) ∧ ¬ (∀ x ∈ S, x.1 = a) := by
  constructor
  · intro h
    exact hno _ (isTerminal_of_layer hG Prod.fst Prod.snd (fun x y h1 h2 => Prod.ext h1 h2)
      (fun a b => ⟨(a, b), rfl, rfl⟩) (dist_prod hG hG) hG hS h)
  · intro h
    exact hno _ (isTerminal_of_layer hG Prod.snd Prod.fst (fun x y h1 h2 => Prod.ext h2 h1)
      (fun a b => ⟨(b, a), rfl, rfl⟩) (fun x y => (dist_prod hG hG x y).trans (add_comm _ _))
      hG hS h)

end Product

end WeltonKhudairiTuiteTerminalSet
