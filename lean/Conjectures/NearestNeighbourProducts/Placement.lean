import Conjectures.NearestNeighbourProducts.Geometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The points and the balls

This file places the vertices of `G_L` in Euclidean space.

* `layeredGraph_isContained_nnGraph`: for `k ≥ 2` every `k`-nearest-neighbour graph of the points
  contains `G_L`, however ties are broken.
* `isBallPacking_layered` and `ballGraph_layered`: Lemma 3, `G_L` is the touching graph of a family
  of balls with disjoint interiors, no three of which have a common point.
-/

namespace NearestNeighbourProducts

open SimpleGraph RawVertex
open scoped Classical

/-! ## Nearest-neighbour graphs and touching graphs -/

/-- Euclidean space of dimension `d`. -/
abbrev Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Every point `p` of the finite set `P` chooses a set `N p` of `k` closest other points of `P`.
Ties are broken in any way. -/
def IsNearestChoice {d : ℕ} (P : Finset (Space d)) (k : ℕ) (N : P → Finset P) : Prop :=
  ∀ p, p ∉ N p ∧ (N p).card = k ∧
    ∀ q ∈ N p, ∀ l, l ≠ p → l ∉ N p → dist (p : Space d) q ≤ dist (p : Space d) l

/-- The graph in which two different points are adjacent if at least one of them chooses the
other. -/
def nnGraph {d : ℕ} {P : Finset (Space d)} (N : P → Finset P) : SimpleGraph P where
  Adj p q := p ≠ q ∧ (q ∈ N p ∨ p ∈ N q)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph of a family of closed balls: two different balls are adjacent if they intersect. -/
def ballGraph {d : ℕ} {V : Type*} (c : V → Space d) (ρ : V → ℝ) : SimpleGraph V where
  Adj v w := v ≠ w ∧ (Metric.closedBall (c v) (ρ v) ∩ Metric.closedBall (c w) (ρ w)).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A family of balls of positive radius with disjoint interiors, no three of which have a common
point. -/
structure IsBallPacking {d : ℕ} {V : Type*} (c : V → Space d) (ρ : V → ℝ) : Prop where
  pos : ∀ v, 0 < ρ v
  disjoint : ∀ v w, v ≠ w → Disjoint (Metric.ball (c v) (ρ v)) (Metric.ball (c w) (ρ w))
  no_three : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → ∀ x, ¬ (x ∈ Metric.closedBall (c u) (ρ u) ∧
    x ∈ Metric.closedBall (c v) (ρ v) ∧ x ∈ Metric.closedBall (c w) (ρ w))

/-! ## The placement -/

/-- The point `(x, y, z, 0, …, 0)` of `ℝ^d`. -/
noncomputable def place (d : ℕ) (x y z : ℝ) : Space d :=
  WithLp.toLp 2 fun i => if i.1 = 0 then x else if i.1 = 1 then y else if i.1 = 2 then z else 0

lemma dist_place_sq {d : ℕ} (hd : 3 ≤ d) (x y z x' y' z' : ℝ) :
    dist (place d x y z) (place d x' y' z') ^ 2 = (x - x') ^ 2 + (y - y') ^ 2 + (z - z') ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h : ∑ i : Fin n, dist ((place (n + 3) x y z) i.succ.succ.succ)
      ((place (n + 3) x' y' z') i.succ.succ.succ) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [place, Fin.val_succ]
  rw [h]
  simp only [place, Fin.val_succ, Fin.val_zero, Real.dist_eq, sq_abs]
  norm_num
  ring

/-- The point of a vertex of `G_L`: the position in the plane has the coordinates
`((u + v) / 2, (u - v) / 2)`, and the height is `κ * 2 ^ level`. -/
noncomputable def point (d : ℕ) (κ : ℝ) (L : ℕ) (r : RawVertex) : Space d :=
  place d ((((gu r : ℝ) - 2 ^ L) + ((gv r : ℝ) - 2 ^ L)) / 2)
    ((((gu r : ℝ) - 2 ^ L) - ((gv r : ℝ) - 2 ^ L)) / 2) (κ * 2 ^ level r)

lemma dist_point_sq {d : ℕ} (hd : 3 ≤ d) (κ : ℝ) (L : ℕ) (r r' : RawVertex) :
    2 * dist (point d κ L r) (point d κ L r') ^ 2 = hor r r' + 2 * κ ^ 2 * (ver r r' : ℝ) ^ 2 := by
  unfold point
  rw [dist_place_sq hd]
  unfold hor ver
  push_cast
  ring

/-! ## Nearest neighbours -/

lemma dist_point_link {d : ℕ} (hd : 3 ≤ d) (L : ℕ) {s r : RawVertex} (h : Link s r) :
    2 * dist (point d 1 L s) (point d 1 L r) ^ 2 = linkValue s := by
  rw [dist_point_sq hd, ← link_value h]; push_cast; ring

lemma isSub_of_link {s r : RawVertex} (h : Link s r) : IsSub s := by cases h <;> trivial

/-- For each corner and each midpoint its neighbours in `G_L` are strictly closer to it than all
other points. -/
lemma dist_lt_of_link {d : ℕ} (hd : 3 ≤ d) (L : ℕ) {s r r' : RawVertex} (h : Link s r)
    (hr : r' ≠ s) (h' : ¬ Link s r') :
    dist (point d 1 L s) (point d 1 L r) < dist (point d 1 L s) (point d 1 L r') := by
  have h1 := linkValue_lt (isSub_of_link h) hr h'
  have h2 := dist_point_link hd L h
  have h3 := dist_point_sq hd 1 L s r'
  have h4 : ((linkValue s : ℤ) : ℝ) < ((hor s r' + 2 * ver s r' ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast h1
  push_cast at h4
  refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
  linarith

lemma hor_ver_pos {r r' : RawVertex} (h : r ≠ r') : 0 < hor r r' ∨ ver r r' ≠ 0 := by
  by_cases hm : IsMid r ∨ IsMid r'
  · wlog hr : IsMid r generalizing r r'
    · have := this h.symm hm.symm (hm.resolve_left hr)
      rw [hor_comm] at this
      refine this.imp id fun h' => ?_
      unfold ver at *; omega
    by_cases hl : level r' = 0
    · by_cases hlink : Link r r'
      · have h1 := link_value hlink
        have h2 : linkValue r = 1 := by
          rcases r with _ | _ | _ | _ <;> first | rfl | exact hr.elim
        by_cases h3 : ver r r' = 0
        · rw [h3] at h1; left; omega
        · exact Or.inr h3
      · exact Or.inl (by have := mid_hor hr hl h.symm hlink; omega)
    · right
      have h1 : level r = 0 := by rcases r with _ | _ | _ | _ <;> first | rfl | exact hr.elim
      have : (2 : ℤ) ^ 1 ≤ 2 ^ level r' := pow_le_pow_right₀ (by norm_num) (by omega)
      unfold ver; rw [h1]; omega
  · push Not at hm
    have h1 := (gap_spec hm.1 hm.2 h).1
    by_contra hc
    push Not at hc
    have h2 := hor_nonneg r r'
    have h3 : (0 : ℤ) < (2 ^ level r + 2 ^ level r') ^ 2 := by positivity
    unfold gap at h1
    rw [hc.2] at h1
    omega

lemma point_injective {d : ℕ} (hd : 3 ≤ d) {κ : ℝ} (hκ : κ ≠ 0) (L : ℕ) :
    Function.Injective (point d κ L) := by
  intro r r' h
  by_contra hne
  have h1 := dist_point_sq hd κ L r r'
  rw [h, _root_.dist_self] at h1
  have h2 : (0 : ℝ) ≤ hor r r' := by exact_mod_cast hor_nonneg r r'
  have h3 : 0 < κ ^ 2 := by positivity
  rcases hor_ver_pos hne with h4 | h4
  · have h4' : (0 : ℝ) < hor r r' := by exact_mod_cast h4
    nlinarith [mul_nonneg h3.le (sq_nonneg (ver r r' : ℝ))]
  · have h4' : (ver r r' : ℝ) ≠ 0 := by exact_mod_cast h4
    have : 0 < κ ^ 2 * (ver r r' : ℝ) ^ 2 := by positivity
    nlinarith

/-- The set of the points of Theorem 1. -/
noncomputable def layeredPoints (d L : ℕ) : Finset (Space d) :=
  (Set.finite_range fun x : Vertex L => point d 1 L x.1).toFinset

lemma mem_layeredPoints {d L : ℕ} (x : Vertex L) : point d 1 L x.1 ∈ layeredPoints d L := by
  simp [layeredPoints]

lemma card_layeredPoints {d : ℕ} (hd : 3 ≤ d) (L : ℕ) :
    (layeredPoints d L).card = Nat.card (Vertex L) := by
  rw [← Set.ncard_coe_finset, layeredPoints, Set.Finite.coe_toFinset]
  exact Set.ncard_range_of_injective
    ((point_injective hd one_ne_zero L).comp Subtype.val_injective)

lemma links_le_two (s : RawVertex) : ∃ n₁ n₂, ∀ r, Link s r → r = n₁ ∨ r = n₂ := by
  rcases s with ⟨j, a, b⟩ | ⟨j, a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨node 0 0 0, node 0 0 0, fun r h => by cases h⟩
  · exact ⟨_, _, fun r h => by cases h <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
  · exact ⟨_, _, fun r h => by cases h <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
  · exact ⟨_, _, fun r h => by cases h <;> [exact Or.inl rfl; exact Or.inr rfl]⟩

/-- For `k ≥ 2` every `k`-nearest-neighbour graph of the points contains `G_L`. -/
theorem layeredGraph_isContained_nnGraph {d k L : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k)
    {N : layeredPoints d L → Finset (layeredPoints d L)}
    (hN : IsNearestChoice (layeredPoints d L) k N) : (layeredGraph L).IsContained (nnGraph N) := by
  let e : Vertex L → layeredPoints d L := fun x => ⟨point d 1 L x.1, mem_layeredPoints x⟩
  have he : Function.Injective e := fun x y h =>
    Subtype.ext (point_injective hd one_ne_zero L (congrArg Subtype.val h))
  have hsurj : Function.Surjective e := by
    rintro ⟨p, hp⟩
    have : p ∈ Set.range fun x : Vertex L => point d 1 L x.1 := by
      simpa [layeredPoints] using hp
    obtain ⟨x, rfl⟩ := this
    exact ⟨x, rfl⟩
  have key : ∀ x y : Vertex L, Link x.1 y.1 → e y ∈ N (e x) := by
    intro x y h
    by_contra hy
    obtain ⟨h1, h2, h3⟩ := hN (e x)
    have hxy : e y ≠ e x := fun h' => (layeredGraph L).ne_of_adj (Or.inr h) (he h')
    have h4 : ∀ q ∈ N (e x), ∃ z : Vertex L, e z = q ∧ Link x.1 z.1 := by
      intro q hq
      obtain ⟨z, rfl⟩ := hsurj q
      refine ⟨z, rfl, ?_⟩
      by_contra hz
      have hzx : z.1 ≠ x.1 := fun h' => h1 (by rwa [show z = x from Subtype.ext h'] at hq)
      exact absurd (h3 _ hq _ hxy hy) (not_le.2 (dist_lt_of_link hd L h hzx hz))
    obtain ⟨n₁, n₂, hn⟩ := links_le_two x.1
    have h5 : ((N (e x)).card : ℕ) ≤ 1 := by
      rw [Finset.card_le_one]
      intro q hq q' hq'
      obtain ⟨z, rfl, hz⟩ := h4 q hq
      obtain ⟨z', rfl, hz'⟩ := h4 q' hq'
      have h6 : z.1 ≠ y.1 := fun h' => hy (by rwa [show z = y from Subtype.ext h'] at hq)
      have h7 : z'.1 ≠ y.1 := fun h' => hy (by rwa [show z' = y from Subtype.ext h'] at hq')
      have : z.1 = z'.1 := by
        rcases hn _ hz with a | a <;> rcases hn _ hz' with b | b <;> rcases hn _ h with c | c <;>
          simp_all
      rw [show z = z' from Subtype.ext this]
    omega
  refine ⟨⟨⟨e, ?_⟩, he⟩⟩
  intro x y h
  refine ⟨fun h' => (layeredGraph L).ne_of_adj h (he h'), ?_⟩
  exact h.imp (key x y) (key y x)

/-! ## Balls -/

/-- The radii of the balls: `2 ^ j / 4` for the nodes and corners of level `j`, and
`√2 / 2 - 1 / 4` for the midpoints. -/
noncomputable def radius (r : RawVertex) : ℝ :=
  if IsMid r then √2 / 2 - 1 / 4 else 2 ^ level r / 4

lemma sqrt_two_bounds : 1.41 < √2 ∧ √2 < 1.42 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

lemma radius_pos (r : RawVertex) : 0 < radius r := by
  unfold radius
  split_ifs
  · linarith [sqrt_two_bounds.1]
  · positivity

/-- The comparison of the distance of two centres with the sum of the radii, if one of the balls
belongs to a midpoint. -/
lemma contact_mid {d : ℕ} (hd : 3 ≤ d) (L : ℕ) {r r' : RawVertex} (hne : r ≠ r') (hr : IsMid r) :
    radius r + radius r' ≤ dist (point d (3 / 4) L r) (point d (3 / 4) L r') ∧
      (dist (point d (3 / 4) L r) (point d (3 / 4) L r') ≤ radius r + radius r' ↔ Link r r') := by
  obtain ⟨hs1, hs2⟩ := sqrt_two_bounds
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 := dist_point_sq hd (3 / 4) L r r'
  have hD : 0 ≤ dist (point d (3 / 4) L r) (point d (3 / 4) L r') := dist_nonneg
  generalize dist (point d (3 / 4) L r) (point d (3 / 4) L r') = D at *
  have hl : level r = 0 := by rcases r with _ | _ | _ | _ <;> first | rfl | exact hr.elim
  have hv : (ver r r' : ℝ) = 1 - 2 ^ level r' := by unfold ver; rw [hl]; push_cast; ring
  have h0 : (0 : ℝ) ≤ hor r r' := by exact_mod_cast hor_nonneg r r'
  rw [hv] at h1
  have strict : ¬ Link r r' → radius r + radius r' < D → radius r + radius r' ≤ D ∧
      (D ≤ radius r + radius r' ↔ Link r r') :=
    fun h h' => ⟨h'.le, fun h'' => absurd h'' (not_le.2 h'), fun h'' => absurd h'' h⟩
  have hρ : radius r = √2 / 2 - 1 / 4 := by simp [radius, hr]
  rcases Nat.eq_zero_or_pos (level r') with h2 | h2
  · rw [h2] at h1
    by_cases hlink : Link r r'
    · have h3 := link_value hlink
      have h4 : linkValue r = 1 := by
        rcases r with _ | _ | _ | _ <;> first | rfl | exact hr.elim
      have h5 : ver r r' = 0 := by unfold ver; rw [hl, h2]; norm_num
      rw [h4, h5] at h3
      have h6 : (hor r r' : ℝ) = 1 := by exact_mod_cast (by omega : hor r r' = 1)
      rw [h6] at h1
      have h7 : radius r' = 1 / 4 := by
        have : ¬ IsMid r' := by cases hlink <;> exact fun h => h
        simp [radius, this, h2]
      have h8 : D = √2 / 2 := by
        refine (sq_eq_sq₀ hD (by positivity)).1 ?_
        rw [div_pow, hs]; linarith
      rw [hρ, h7, h8]
      exact ⟨by linarith, fun _ => hlink, fun _ => by linarith⟩
    · refine strict hlink ?_
      have h3 : (2 : ℝ) ≤ hor r r' := by exact_mod_cast mid_hor hr h2 hne.symm hlink
      have h4 : 1 ≤ D := by
        by_contra hc
        push Not at hc
        nlinarith
      have h5 : radius r' ≤ √2 / 2 - 1 / 4 := by
        unfold radius
        split_ifs
        · exact le_rfl
        · rw [h2]; linarith
      linarith
  · have hnl : ¬ Link r r' := by
      intro h
      cases h <;> first | exact hr.elim | exact absurd h2 (lt_irrefl 0)
    refine strict hnl ?_
    have h3 : radius r' = 2 ^ level r' / 4 := by
      have : ¬ IsMid r' := by
        rcases r' with _ | _ | _ | _
        · exact fun h => h
        · exact fun h => h
        · exact absurd h2 (lt_irrefl 0)
        · exact absurd h2 (lt_irrefl 0)
      simp [radius, this]
    rw [hρ, h3]
    rcases (show level r' = 1 ∨ 2 ≤ level r' by omega) with h4 | h4
    · have h5 : (1 : ℝ) ≤ hor r r' := by exact_mod_cast one_le_hor_of_level_one hr h4
      rw [h4] at h1 ⊢
      have h6 : 1 < D := by
        by_contra hc
        push Not at hc
        nlinarith
      linarith
    · have h5 : (2 : ℝ) ^ 2 ≤ 2 ^ level r' := pow_le_pow_right₀ (by norm_num) h4
      generalize (2 : ℝ) ^ level r' = M at *
      have h6 : 3 / 4 * (M - 1) ≤ D := by
        refine le_of_sq_le_sq ?_ hD
        nlinarith
      linarith

/-- Two different balls have disjoint interiors, and they touch exactly if the vertices are
adjacent. -/
lemma contact {d : ℕ} (hd : 3 ≤ d) (L : ℕ) {r r' : RawVertex} (hne : r ≠ r') :
    radius r + radius r' ≤ dist (point d (3 / 4) L r) (point d (3 / 4) L r') ∧
      (dist (point d (3 / 4) L r) (point d (3 / 4) L r') ≤ radius r + radius r' ↔
        Link r r' ∨ Link r' r) := by
  have hnl : ∀ {r r'}, IsMid r → ¬ Link r' r := by
    intro r r' hr h
    cases h <;> exact hr
  by_cases hr : IsMid r
  · obtain ⟨h1, h2⟩ := contact_mid hd L hne hr
    exact ⟨h1, h2.trans (or_iff_left (hnl hr)).symm⟩
  by_cases hr' : IsMid r'
  · obtain ⟨h1, h2⟩ := contact_mid hd L hne.symm hr'
    rw [_root_.dist_comm, add_comm (radius r)]
    exact ⟨h1, h2.trans (or_iff_right (hnl hr')).symm⟩
  obtain ⟨h1, h2⟩ := gap_spec hr hr' hne
  have h3 := dist_point_sq hd (3 / 4) L r r'
  have hD : 0 ≤ dist (point d (3 / 4) L r) (point d (3 / 4) L r') := dist_nonneg
  generalize dist (point d (3 / 4) L r) (point d (3 / 4) L r') = D at *
  have h4 : (gap r r' : ℝ) = 16 * D ^ 2 - 16 * (radius r + radius r') ^ 2 := by
    simp only [radius, hr, hr', ite_false]
    unfold gap
    push_cast
    linear_combination -8 * h3
  have hR : 0 < radius r + radius r' := add_pos (radius_pos r) (radius_pos r')
  have h1' : (0 : ℝ) ≤ gap r r' := by exact_mod_cast h1
  have h5 : radius r + radius r' ≤ D := le_of_sq_le_sq (by linarith) hD
  refine ⟨h5, fun h => h2 ?_, fun h => ?_⟩
  · have : (gap r r' : ℝ) = 0 := by rw [h4, le_antisymm h h5]; ring
    exact_mod_cast this
  · have h6 : gap r r' = 0 := by
      rcases h with h | h
      · exact gap_link hr h
      · rw [gap_comm]; exact gap_link hr' h
    rw [h6, Int.cast_zero] at h4
    exact le_of_sq_le_sq (by linarith) hR.le

/-- If two balls have disjoint interiors, then the directions from a common point to the two centres
are opposite. -/
lemma inner_of_common {d : ℕ} {x c c' : Space d} {ρ ρ' : ℝ} (h : ρ + ρ' ≤ dist c c')
    (hx : dist x c ≤ ρ) (hx' : dist x c' ≤ ρ') :
    inner ℝ (c - x) (c' - x) = -(ρ * ρ') ∧ ‖c - x‖ = ρ := by
  have h1 := dist_triangle_left c c' x
  have h2 : dist x c = ρ := by linarith
  have h3 : dist x c' = ρ' := by linarith
  have h4 : dist c c' = ρ + ρ' := by linarith
  rw [_root_.dist_comm, dist_eq_norm] at h2 h3
  have h5 := norm_sub_sq_real (c - x) (c' - x)
  rw [sub_sub_sub_cancel_right, ← dist_eq_norm, h4, h2, h3] at h5
  exact ⟨by linarith, h2⟩

/-- The balls of Lemma 3 have disjoint interiors, and no three of them have a common point. -/
theorem isBallPacking_layered {d : ℕ} (hd : 3 ≤ d) (L : ℕ) :
    IsBallPacking (fun x : Vertex L => point d (3 / 4) L x.1) fun x => radius x.1 where
  pos x := radius_pos _
  disjoint x y h := Metric.ball_disjoint_ball (contact hd L fun e => h (Subtype.ext e)).1
  no_three u v w huv huw hvw x hx := by
    obtain ⟨hu, hv, hw⟩ := hx
    rw [Metric.mem_closedBall] at hu hv hw
    obtain ⟨h1, nu⟩ := inner_of_common (contact hd L fun e => huv (Subtype.ext e)).1 hu hv
    obtain ⟨h2, -⟩ := inner_of_common (contact hd L fun e => huw (Subtype.ext e)).1 hu hw
    obtain ⟨h3, nv⟩ := inner_of_common (contact hd L fun e => hvw (Subtype.ext e)).1 hv hw
    obtain ⟨-, nw⟩ := inner_of_common (contact hd L fun e => huw (Subtype.ext e.symm)).1 hw hu
    have pu := radius_pos u.1
    have pv := radius_pos v.1
    have pw := radius_pos w.1
    generalize radius u.1 = a at *
    generalize radius v.1 = b at *
    generalize radius w.1 = c at *
    generalize point d (3 / 4) L u.1 - x = A at *
    generalize point d (3 / 4) L v.1 - x = B at *
    generalize point d (3 / 4) L w.1 - x = C at *
    have h4 : ‖(b * c) • A + (a * c) • B + (a * b) • C‖ ^ 2 = -(3 * (a * b * c) ^ 2) := by
      rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
      simp only [real_inner_smul_left, real_inner_smul_right, norm_smul, h1, h2, h3, mul_pow, nu,
        nv, nw, Real.norm_eq_abs, sq_abs]
      ring
    have h5 : 0 < 3 * (a * b * c) ^ 2 := by positivity
    linarith [sq_nonneg ‖(b * c) • A + (a * c) • B + (a * b) • C‖]

/-- The touching graph of the balls of Lemma 3 is `G_L`. -/
theorem ballGraph_layered {d : ℕ} (hd : 3 ≤ d) (L : ℕ) :
    ballGraph (fun x : Vertex L => point d (3 / 4) L x.1) (fun x => radius x.1) =
      layeredGraph L := by
  ext x y
  constructor
  · rintro ⟨hne, z, hz, hz'⟩
    refine (contact hd L fun e => hne (Subtype.ext e)).2.1 ?_
    rw [Metric.mem_closedBall] at hz hz'
    exact (dist_triangle_left _ _ z).trans (add_le_add hz hz')
  · intro h
    have hne := (layeredGraph L).ne_of_adj h
    refine ⟨hne, ?_⟩
    have h1 := (contact hd L fun e => hne (Subtype.ext e)).2.2 h
    rw [add_comm] at h1
    obtain ⟨z, hz, hz'⟩ := exists_dist_le_le (radius_pos x.1).le (radius_pos y.1).le h1
    exact ⟨z, Metric.mem_closedBall'.2 hz, Metric.mem_closedBall.2 hz'⟩

/-- Lemma 3: for every `L ≥ 1` and `d ≥ 3` the graph `G_L` is the touching graph of a family of
balls in `ℝ^d` with disjoint interiors, no three of which have a common point. (The construction
also works for `L = 0`.) -/
theorem layeredGraph_eq_ballGraph {d : ℕ} (hd : 3 ≤ d) (L : ℕ) :
    ∃ (c : Vertex L → Space d) (ρ : Vertex L → ℝ), IsBallPacking c ρ ∧
      ballGraph c ρ = layeredGraph L :=
  ⟨_, _, isBallPacking_layered hd L, ballGraph_layered hd L⟩

end NearestNeighbourProducts
