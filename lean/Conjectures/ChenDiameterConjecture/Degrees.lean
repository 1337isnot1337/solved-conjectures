import Conjectures.ChenDiameterConjecture.Transport
import Mathlib.Algebra.Group.Nat.Even

/-!
# The regularity reduction

If some pair of vertices has distance `t+1` and `c ≥ 2`, then vertices at distance two have equal
degrees. The graph is regular unless `a = 0` and `t` is even. This replaces the appeal to
Terwilliger's lemma in the written proof. The file also computes the sizes of spheres and of their
branches from the degrees.
-/

namespace ChenDiameterConjecture

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- Vertices with a common neighbour have the same degree. -/
def SameDegreeAtTwo (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  ∀ u v w, G.Adj u v → G.Adj v w → G.degree u = G.degree w

omit [G.LocallyFinite] in
theorem exists_dist_eq (hc : G.Connected) {x z : V} {i : ℕ} (h : i ≤ G.dist x z) :
    ∃ w, G.dist x w = i := by
  induction hn : G.dist x z generalizing z with
  | zero => exact ⟨z, by omega⟩
  | succ n ih =>
    by_cases h1 : i = n + 1
    · exact ⟨z, by omega⟩
    · obtain ⟨p, _, hp⟩ := exists_parent hc (x := x) (u := z) (by omega)
      exact ih (z := p) (by omega) (by omega)

theorem SameDegreeAtTwo.degree_eq (hB : SameDegreeAtTwo G) (hc : G.Connected) {x y : V}
    (hxy : G.Adj x y) (u : V) :
    G.degree u = if Even (G.dist x u) then G.degree x else G.degree y := by
  induction hn : G.dist x u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [hc.dist_eq_zero_iff] at hn; subst hn; simp
    · rw [dist_eq_one_iff_adj] at hn
      simpa using hB u x y hn.symm hxy
    · obtain ⟨p, h1, h2⟩ := exists_parent hc (x := x) (u := u) (by omega)
      obtain ⟨q, h3, h4⟩ := exists_parent hc (x := x) (u := p) (by omega)
      rw [hB u p q h1 h3, ih n (by omega) q (by omega)]
      simp [Nat.even_add]

namespace Core

variable {t c a : ℕ} (C : Core G t c a)
include C

/-- If one vertex has a vertex at distance `t+1`, then all do. -/
theorem exists_far (hc2 : 2 ≤ c) {x₀ z₀ : V} (h : G.dist x₀ z₀ = t + 1) (x : V) :
    ∃ z, G.dist x z = t + 1 := by
  by_contra hne
  push Not at hne
  have hall : ∀ z, G.dist x z ≤ t := by
    intro z
    by_contra h1
    obtain ⟨w, hw⟩ := exists_dist_eq C.connected (x := x) (z := z) (i := t + 1) (by omega)
    exact hne w hw
  have h1 : ballSet G x₀ t ⊆ ballSet G x t := fun u _ => (mem_ballSet C.connected _ _ _).mpr (hall u)
  have h2 := eq_of_subset_of_card_le h1 (C.card_ball_eq hc2 x x₀).le
  have h3 : z₀ ∈ ballSet G x₀ t := by
    rw [h2]; exact (mem_ballSet C.connected _ _ _).mpr (hall z₀)
  rw [mem_ballSet C.connected] at h3
  omega

theorem le_degree (hc2 : 2 ≤ c) {x₀ z₀ : V} (h : G.dist x₀ z₀ = t + 1) (x : V) :
    c ≤ G.degree x := by
  obtain ⟨z, hz⟩ := C.exists_far hc2 h x
  rw [← C.count_c z x (by rw [dist_comm]; exact hz), ← card_neighborFinset_eq_degree]
  exact card_le_card (filter_subset _ _)

theorem exists_out (h2 : ∀ v, 2 ≤ G.degree v) {v v' : V} (hv : G.Adj v v') {i : ℕ} (hi : i + 1 ≤ t) :
    ∃ z, G.dist v z = i + 1 ∧ G.dist v' z = i := by
  induction i with
  | zero => exact ⟨v', dist_eq_one_iff_adj.mpr hv, SimpleGraph.dist_self⟩
  | succ i ih =>
    obtain ⟨z, h3, h4⟩ := ih (by omega)
    have h5 := C.card_children (x := v) (u := z) (by omega) (by omega)
    have h6 := h2 z
    obtain ⟨w, hw⟩ := card_pos.mp (by omega :
      0 < #{w ∈ G.neighborFinset z | G.dist v z ≤ G.dist v w})
    rw [mem_filter, mem_neighborFinset] at hw
    have h7 := C.step v hw.1
    have h8 := C.step v' hw.1
    have h9 := C.step' hv w
    have h10 : G.dist v z ≠ G.dist v w := fun e => by
      have := C.no_level v z w hw.1 e; omega
    exact ⟨w, by omega, by omega⟩

theorem sameDegree (hc2 : 2 ≤ c) {x₀ z₀ : V} (h : G.dist x₀ z₀ = t + 1) : SameDegreeAtTwo G := by
  intro u v w huv hvw
  have ht := C.pos
  by_cases h1 : t = 1
  · rw [C.degree_eq_of_dist hc2 (x := u) (y := v) (by rw [h1]; exact dist_eq_one_iff_adj.mpr huv),
      C.degree_eq_of_dist hc2 (x := v) (y := w) (by rw [h1]; exact dist_eq_one_iff_adj.mpr hvw)]
  have hd := C.le_degree hc2 h
  by_cases hv3 : G.degree v < 3
  · -- both neighbours of `v` are at distance `t` from a vertex at distance `t+1` from `v`
    obtain ⟨z, hz⟩ := C.exists_far hc2 h v
    have h3 := C.count_c z v (by rw [dist_comm]; exact hz)
    have h4 : {y ∈ G.neighborFinset v | G.dist z y = t} = G.neighborFinset v :=
      eq_of_subset_of_card_le (filter_subset _ _) (by
        rw [h3, card_neighborFinset_eq_degree]; omega)
    have h5 : ∀ y, G.Adj v y → G.degree z = G.degree y := by
      intro y hy
      have : y ∈ ({y ∈ G.neighborFinset v | G.dist z y = t} : Finset V) := by
        rw [h4]; simpa using hy
      exact C.degree_eq_of_dist hc2 (mem_filter.mp this).2
    rw [← h5 u huv.symm, ← h5 w hvw]
  have h3 : 0 < #(((G.neighborFinset v).erase u).erase w) := by
    have e1 := card_erase_add_one (by simpa using huv.symm : u ∈ G.neighborFinset v)
    have e2 := pred_card_le_card_erase (s := (G.neighborFinset v).erase u) (a := w)
    have := hd v
    rw [card_neighborFinset_eq_degree] at e1
    omega
  obtain ⟨v', hv'⟩ := card_pos.mp h3
  simp only [mem_erase, mem_neighborFinset] at hv'
  obtain ⟨z, hz1, hz2⟩ := C.exists_out (fun v => by have := hd v; omega) hv'.2.2
    (i := t - 2) (by omega)
  have key : ∀ u, G.Adj v u → u ≠ v' → G.dist u z = t := by
    intro u hu hne
    have h4 := C.step' hu z
    by_contra h5
    by_cases h6 : G.dist v z = G.dist u z
    · have := C.no_level' hu z h6; omega
    · exact hne (C.parent' (u := z) hu hv'.2.2 (by omega) (by omega) (by omega))
  rw [C.degree_eq_of_dist hc2 (key u huv.symm (Ne.symm hv'.2.1)),
    C.degree_eq_of_dist hc2 (key w hvw (Ne.symm hv'.1))]

/-- **Regularity reduction.** Either all degrees agree, or `a = 0`, `t = s-1` is even and adjacent
vertices have different degrees. -/
theorem regular_or (hc2 : 2 ≤ c) {x₀ z₀ : V} (h : G.dist x₀ z₀ = t + 1) :
    (∀ u v, G.degree u = G.degree v) ∨
      (a = 0 ∧ Even t ∧ ∀ u v, G.Adj u v → G.degree u ≠ G.degree v) := by
  have ht := C.pos
  have hB := C.sameDegree hc2 h
  -- one edge with equal degrees forces regularity
  have hedge : ∀ x y, G.Adj x y → G.degree x = G.degree y → ∀ u v, G.degree u = G.degree v := by
    intro x y hxy he u v
    rw [hB.degree_eq C.connected hxy u, hB.degree_eq C.connected hxy v, he, ite_self, ite_self]
  by_cases h0 : a = 0 ∧ Even t
  · by_cases h1 : ∀ u v, G.Adj u v → G.degree u ≠ G.degree v
    · exact Or.inr ⟨h0.1, h0.2, h1⟩
    · push Not at h1
      obtain ⟨x, y, hxy, he⟩ := h1
      exact Or.inl (hedge x y hxy he)
  left
  -- adjacent vertices have equal degrees
  have hadj : ∀ x y, G.Adj x y → G.degree x = G.degree y := by
    intro x y hxy
    obtain ⟨z', hz'⟩ := C.exists_far hc2 h x
    obtain ⟨z, hz⟩ := exists_dist_eq C.connected (x := x) (z := z') (i := t) (by omega)
    have h1 := C.degree_eq_of_dist hc2 hz
    by_cases he : Even t
    · have ha : 1 ≤ a := by
        by_contra ha; exact h0 ⟨by omega, he⟩
      rw [← C.count_a z x (by rw [dist_comm]; exact hz)] at ha
      obtain ⟨w, hw⟩ := card_pos.mp ha
      rw [mem_filter, mem_neighborFinset] at hw
      have h2 := C.degree_eq_of_dist hc2 hw.2
      rw [h1, h2]
      exact hB w x y hw.1.symm hxy
    · have h2 := hB.degree_eq C.connected hxy z
      rw [hz, ite_eq_right he] at h2
      rw [h1, h2]
  intro u v
  obtain ⟨w⟩ := C.connected.preconnected u v
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hadj _ _ h).trans ih

/-! ### Sphere sizes -/

omit C in
/-- The size of a sphere of radius `i` around a vertex of degree `p` with neighbours of degree
`q`. -/
def sphereSize (p q : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => p
  | i + 2 => sphereSize p q (i + 1) * ((if Even (i + 1) then p else q) - 1)

/-- Each vertex of the next sphere has one parent, each vertex of the present sphere has all its
other neighbours as children. -/
theorem card_children' {x u : V} {i : ℕ} (h1 : 1 ≤ i) (h2 : i < t) (hu : G.dist x u = i) :
    #{w ∈ G.neighborFinset u | G.dist x w = i + 1} = G.degree u - 1 := by
  have h := C.card_children (x := x) (u := u) (by omega) (by omega)
  have e : ({w ∈ G.neighborFinset u | G.dist x w = i + 1} : Finset V) =
      {w ∈ G.neighborFinset u | G.dist x u ≤ G.dist x w} := by
    refine filter_congr fun w hw => ?_
    rw [mem_neighborFinset] at hw
    have h3 := C.step x hw
    constructor
    · omega
    · intro h4
      by_contra h5
      have := C.no_level x u w hw (by omega); omega
  rw [e]; omega

theorem card_parents {x w : V} {i : ℕ} (h2 : i < t) (hw : G.dist x w = i + 1) :
    #{u ∈ G.neighborFinset w | G.dist x u = i} = 1 := by
  obtain ⟨p, hp, hpd⟩ := exists_parent C.connected (x := x) (u := w) (by omega)
  rw [card_eq_one]
  refine ⟨p, ?_⟩
  ext u
  simp only [mem_filter, mem_neighborFinset, mem_singleton]
  constructor
  · rintro ⟨h3, h4⟩; exact C.parent x w u p h3 hp (by omega) hpd (by omega)
  · rintro rfl; exact ⟨hp, by omega⟩

theorem card_sph (hB : SameDegreeAtTwo G) {x y : V} (hxy : G.Adj x y) {i : ℕ} (hi : i ≤ t) :
    #(sph G x i) = sphereSize (G.degree x) (G.degree y) i := by
  have hcn := C.connected
  induction i with
  | zero =>
    have : sph G x 0 = {x} := by
      ext u; rw [mem_sph hcn, hcn.dist_eq_zero_iff, mem_singleton, eq_comm]
    rw [this]; rfl
  | succ i ih =>
    rcases i with _ | i
    · have : sph G x 1 = G.neighborFinset x := by
        ext u; rw [mem_sph hcn, dist_eq_one_iff_adj, mem_neighborFinset]
      rw [this]; exact card_neighborFinset_eq_degree _ _
    · have h1 : ∑ w ∈ sph G x (i + 2), ∑ _u ∈ G.neighborFinset w with G.dist x _u = i + 1, 1 =
          ∑ u ∈ sph G x (i + 1), ∑ _w ∈ G.neighborFinset u with G.dist x _w = i + 2, 1 := by
        refine sum_comm' fun w u => ?_
        simp only [mem_sph hcn, mem_filter, mem_neighborFinset, G.adj_comm w u]
        tauto
      have h2 : ∑ w ∈ sph G x (i + 2), ∑ _u ∈ G.neighborFinset w with G.dist x _u = i + 1, 1 =
          #(sph G x (i + 2)) := by
        rw [card_eq_sum_ones]
        refine sum_congr rfl fun w hw => ?_
        rw [mem_sph hcn] at hw
        rw [sum_const, C.card_parents (by omega) hw, one_smul]
      have h3 : ∑ u ∈ sph G x (i + 1), ∑ _w ∈ G.neighborFinset u with G.dist x _w = i + 2, 1 =
          #(sph G x (i + 1)) * ((if Even (i + 1) then G.degree x else G.degree y) - 1) := by
        rw [← smul_eq_mul, ← sum_const]
        refine sum_congr rfl fun u hu => ?_
        rw [mem_sph hcn] at hu
        rw [sum_const, C.card_children' (by omega) (by omega) hu, smul_eq_mul, mul_one,
          hB.degree_eq hcn hxy u, hu]
      rw [← h2, h1, h3, ih (by omega), sphereSize]

omit C in
/-- The part of the sphere of radius `i` reached through the neighbour `y`. -/
noncomputable def _root_.ChenDiameterConjecture.branch (G : SimpleGraph V) [G.LocallyFinite]
    (x y : V) (i : ℕ) : Finset V :=
  {u ∈ sph G x i | G.dist y u + 1 = i}

/-- The branches of a sphere through different neighbours have the same size. -/
theorem card_branch (hB : SameDegreeAtTwo G) {x y y' : V} (hxy : G.Adj x y) (hxy' : G.Adj x y')
    {i : ℕ} (hi : i ≤ t) : #(branch G x y i) = #(branch G x y' i) := by
  have hcn := C.connected
  have hrec : ∀ {y : V}, G.Adj x y → ∀ i, i + 2 ≤ t → #(branch G x y (i + 2)) =
      #(branch G x y (i + 1)) * ((if Even (i + 1) then G.degree x else G.degree y) - 1) := by
    intro y hxy i hi
    have h1 : ∑ w ∈ branch G x y (i + 2), ∑ _u ∈ G.neighborFinset w with G.dist x _u = i + 1, 1 =
        ∑ u ∈ branch G x y (i + 1), ∑ _w ∈ G.neighborFinset u with G.dist x _w = i + 2, 1 := by
      refine sum_comm' fun w u => ?_
      simp only [branch, mem_sph hcn, mem_filter, mem_neighborFinset, G.adj_comm w u]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨⟨h3, h1⟩, h4, ?_⟩
        obtain ⟨p, h5, h6⟩ := exists_parent hcn (x := y) (u := w) (by omega)
        have h7 := C.step' hxy p
        have h8 := C.step x h5
        rw [C.parent x w u p h3.symm h5 (by omega) (by omega) (by omega)]
        omega
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        have h5 := C.step y h1
        have h6 := C.step' hxy w
        exact ⟨⟨h2, by omega⟩, h1, h3⟩
    have h2 : ∑ w ∈ branch G x y (i + 2), ∑ _u ∈ G.neighborFinset w with G.dist x _u = i + 1, 1 =
        #(branch G x y (i + 2)) := by
      rw [card_eq_sum_ones]
      refine sum_congr rfl fun w hw => ?_
      rw [branch, mem_filter, mem_sph hcn] at hw
      rw [sum_const, C.card_parents (by omega) hw.1, one_smul]
    have h3 : ∑ u ∈ branch G x y (i + 1), ∑ _w ∈ G.neighborFinset u with G.dist x _w = i + 2, 1 =
        #(branch G x y (i + 1)) * ((if Even (i + 1) then G.degree x else G.degree y) - 1) := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun u hu => ?_
      rw [branch, mem_filter, mem_sph hcn] at hu
      rw [sum_const, C.card_children' (by omega) (by omega) hu.1, smul_eq_mul, mul_one,
        hB.degree_eq hcn hxy u, hu.1]
    rw [← h2, h1, h3]
  have one : ∀ {y : V}, G.Adj x y → #(branch G x y 1) = 1 := by
    intro y hxy
    rw [card_eq_one]
    refine ⟨y, ?_⟩
    ext u
    simp only [branch, mem_filter, mem_sph hcn, mem_singleton, Nat.add_eq_right,
      hcn.dist_eq_zero_iff]
    constructor
    · rintro ⟨_, h⟩; exact h.symm
    · rintro rfl; exact ⟨dist_eq_one_iff_adj.mpr hxy, rfl⟩
  have zero : ∀ y : V, #(branch G x y 0) = 0 := by
    intro y; rw [branch, card_eq_zero, filter_eq_empty_iff]; intros; omega
  induction i with
  | zero => rw [zero, zero]
  | succ i ih =>
    rcases i with _ | i
    · rw [one hxy, one hxy']
    · rw [hrec hxy i hi, hrec hxy' i hi, ih (by omega), hB y x y' hxy.symm hxy']

omit C in
theorem _root_.ChenDiameterConjecture.mem_branch (hc : G.Connected) {x y u : V} {i : ℕ} :
    u ∈ branch G x y i ↔ G.dist x u = i ∧ G.dist y u + 1 = i := by
  rw [branch, mem_filter, mem_sph hc]

/-- A sphere splits into the part beyond the edge and the part on the other side. -/
theorem sph_split {x y : V} (hxy : G.Adj x y) {i : ℕ} (hi : i < t) (f : V → ℝ) :
    ∑ u ∈ sph G x i, f u = ∑ u ∈ branch G x y i, f u + ∑ u ∈ branch G y x (i + 1), f u := by
  have hcn := C.connected
  rw [← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext u
    rw [mem_union, mem_branch hcn, mem_branch hcn, mem_sph hcn]
    have h1 := C.step' hxy u
    constructor
    · intro h2
      by_cases h3 : G.dist x u = G.dist y u
      · have := C.no_level' hxy u h3; omega
      · omega
    · omega
  · rw [Finset.disjoint_left]
    intro u h1 h2
    rw [mem_branch hcn] at h1 h2; omega

end Core

end ChenDiameterConjecture
