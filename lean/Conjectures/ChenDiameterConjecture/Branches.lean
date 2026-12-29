import Conjectures.ChenDiameterConjecture.Degrees

/-!
# First-branch identities and squared transport coefficients

Fix a root `x` and numbers `h_y` on its neighbours with sum zero. This file proves the identities
(2), (3), (4), (5) and (6) of the written proof. They are stated without normalising `h` and with
the common degree `D` of the vertices on the outer sphere, so that they also apply to the graphs
with two degrees.
-/

namespace ChenDiameterConjecture

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- `T_u`, the value of `h` at the first neighbour on the path from `x` to `u`. -/
noncomputable def firstBranch (G : SimpleGraph V) [G.LocallyFinite] (t : ℕ) (x : V) (h : V → ℝ)
    (u : V) : ℝ :=
  ∑ y ∈ G.neighborFinset x with G.dist y u + 1 = t, h y

/-- `g_v`, the sum of `h` over the neighbours of `x` at distance `t` from `v`. -/
noncomputable def shell (G : SimpleGraph V) [G.LocallyFinite] (t : ℕ) (x : V) (h : V → ℝ)
    (v : V) : ℝ :=
  ∑ y ∈ G.neighborFinset x with G.dist y v = t, h y

/-- `L(u)`, the neighbours of `u` at distance at least `t` from `x`. -/
noncomputable def kids (G : SimpleGraph V) [G.LocallyFinite] (t : ℕ) (x u : V) : Finset V :=
  {v ∈ G.neighborFinset u | t ≤ G.dist x v}

namespace Core

variable {t c a : ℕ} (C : Core G t c a)
include C

theorem firstBranch_eq (h : V → ℝ) {x u : V} (hu : G.dist x u = t) :
    ∃ p, G.Adj x p ∧ G.dist p u + 1 = t ∧
      ({y ∈ G.neighborFinset x | G.dist y u + 1 = t} : Finset V) = {p} ∧
      firstBranch G t x h u = h p := by
  have ht := C.pos
  obtain ⟨p, hp, hpd⟩ := exists_parent C.connected (x := u) (u := x) (by rw [dist_comm]; omega)
  rw [dist_comm, dist_comm (u := u)] at hpd
  have e : ({y ∈ G.neighborFinset x | G.dist y u + 1 = t} : Finset V) = {p} := by
    ext y
    simp only [mem_filter, mem_neighborFinset, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact C.parent' h1 hp (by omega) hpd (by omega)
    · rintro rfl; exact ⟨hp, by omega⟩
  exact ⟨p, hp, by omega, e, by rw [firstBranch, e, sum_singleton]⟩

theorem firstBranch_sq (h : V → ℝ) {x u : V} (hu : G.dist x u = t) :
    firstBranch G t x h u ^ 2 = ∑ y ∈ G.neighborFinset x with G.dist y u + 1 = t, h y ^ 2 := by
  obtain ⟨p, _, _, e, e'⟩ := C.firstBranch_eq h hu
  rw [e', e, sum_singleton]

/-- The squared norm of `T` in terms of the branch sizes. -/
theorem norm_firstBranch (h : V → ℝ) (x : V) :
    ∑ u ∈ sph G x t, firstBranch G t x h u ^ 2 =
      ∑ y ∈ G.neighborFinset x, #(branch G x y t) * h y ^ 2 := by
  rw [sum_congr rfl fun u hu => C.firstBranch_sq h ((mem_sph C.connected).mp hu)]
  rw [sum_comm' (t' := G.neighborFinset x) (s' := fun y => branch G x y t)]
  · simp
  · intro u y
    simp only [branch, mem_filter, mem_neighborFinset]; tauto

/-- If `d(x,u) = t` and `v` is a neighbour of `u` no closer to `x`, then `v` is at distance `t`
from the first neighbour on the path to `u`. -/
theorem dist_first {x y u v : V} (hxy : G.Adj x y) (hyu : G.dist y u + 1 = t)
    (huv : G.Adj u v) (hv : t ≤ G.dist x v) : G.dist y v = t := by
  have h1 := C.step' hxy v
  have h2 := C.step y huv
  by_contra hne
  have := C.no_level y u v huv (by omega); omega

/-- The bijection behind the cross term: summing `T` over the neighbours on the sphere gives
`g`. -/
theorem sum_firstBranch (h : V → ℝ) {x v : V} (hv : t ≤ G.dist x v) :
    ∑ u ∈ G.neighborFinset v with G.dist x u = t, firstBranch G t x h u = shell G t x h v := by
  have ht := C.pos
  simp only [firstBranch, shell]
  rw [sum_comm' (t' := G.neighborFinset x)
    (s' := fun y => {u ∈ G.neighborFinset v | G.dist x u = t ∧ G.dist y u + 1 = t})
    (by intro u y; simp only [mem_filter, mem_neighborFinset]; tauto)]
  rw [sum_filter]
  refine sum_congr rfl fun y hy => ?_
  rw [mem_neighborFinset] at hy
  split_ifs with h1
  · obtain ⟨p, hp, hpd⟩ := exists_parent C.connected (x := y) (u := v) (by omega)
    have e : ({u ∈ G.neighborFinset v | G.dist x u = t ∧ G.dist y u + 1 = t} : Finset V) = {p} := by
      ext u
      simp only [mem_filter, mem_neighborFinset, mem_singleton]
      constructor
      · rintro ⟨h2, h3, h4⟩; exact C.parent y v u p h2 hp (by omega) hpd (by omega)
      · rintro rfl
        have h2 := C.step' hy u
        have h3 := C.step x hp
        refine ⟨hp, ?_, by omega⟩
        by_contra hne
        have := C.no_level' hy u (by omega); omega
    rw [e, sum_singleton]
  · have e : ({u ∈ G.neighborFinset v | G.dist x u = t ∧ G.dist y u + 1 = t} : Finset V) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro u hu ⟨h2, h3⟩
      rw [mem_neighborFinset] at hu
      exact h1 (C.dist_first hy h3 hu.symm hv)
    rw [e, sum_empty]

/-- The second identity in (2). -/
theorem sum_shell (h : V → ℝ) {x u : V} (h0 : ∑ y ∈ G.neighborFinset x, h y = 0)
    (hu : G.dist x u = t) :
    ∑ v ∈ kids G t x u, shell G t x h v =
      ((G.degree u : ℝ) - c) * firstBranch G t x h u + ((a : ℝ) - c) * shell G t x h u := by
  have ht := C.pos
  simp only [shell, kids]
  rw [sum_comm' (t' := G.neighborFinset x)
    (s' := fun y => {v ∈ G.neighborFinset u | G.dist y v = t ∧ t ≤ G.dist x v})
    (by intro v y; simp only [mem_filter, mem_neighborFinset]; tauto)]
  have key : ∀ y ∈ G.neighborFinset x,
      ∑ _v ∈ G.neighborFinset u with G.dist y _v = t ∧ t ≤ G.dist x _v, h y =
      ((c : ℝ) - 1) * h y + (if G.dist y u + 1 = t then ((G.degree u : ℝ) - c) * h y else 0) +
        (if G.dist y u = t then ((a : ℝ) - c) * h y else 0) := by
    intro y hy
    rw [mem_neighborFinset] at hy
    rw [sum_const, nsmul_eq_mul]
    by_cases h1 : G.dist y u + 1 = t
    · have e : ({v ∈ G.neighborFinset u | G.dist y v = t ∧ t ≤ G.dist x v} : Finset V) =
          {v ∈ G.neighborFinset u | G.dist x u ≤ G.dist x v} := by
        refine filter_congr fun v hv => ?_
        rw [mem_neighborFinset] at hv
        rw [hu]
        exact ⟨fun h => h.2, fun h => ⟨C.dist_first hy h1 hv h, h⟩⟩
      have h2 := C.card_children (x := x) (u := u) (by omega) (by omega)
      rw [e, ite_eq_left h1, ite_eq_right (by omega), ← h2]
      push_cast; ring
    · have h3 := C.step' hy u
      have h2 := C.card_row hy hu (by omega)
      rw [ite_eq_right h1]
      split_ifs at h2 ⊢ with h4
      · have : (#{v ∈ G.neighborFinset u | G.dist y v = t ∧ t ≤ G.dist x v} : ℝ) + 1 = a := by
          exact_mod_cast h2
        rw [← this]; ring
      · have : (#{v ∈ G.neighborFinset u | G.dist y v = t ∧ t ≤ G.dist x v} : ℝ) + 1 = c := by
          exact_mod_cast h2
        rw [← this]; ring
  rw [sum_congr rfl key, sum_add_distrib, sum_add_distrib, ← mul_sum, h0, ← sum_filter,
    ← sum_filter, ← mul_sum, ← mul_sum, firstBranch]
  ring

/-- Reindexing the pairs `u ∈ Z`, `v ∈ L(u)` by `v`. -/
theorem sum_pairs (x : V) (F : V → V → ℝ) :
    ∑ u ∈ sph G x t, ∑ v ∈ kids G t x u, F u v =
      ∑ v ∈ sph G x t, ∑ u ∈ G.neighborFinset v with G.dist x u = t, F u v +
      ∑ v ∈ sph G x (t + 1), ∑ u ∈ G.neighborFinset v with G.dist x u = t, F u v := by
  have hcn := C.connected
  have h1 : ∀ i, ∑ v ∈ sph G x i, ∑ u ∈ G.neighborFinset v with G.dist x u = t, F u v =
      ∑ u ∈ sph G x t, ∑ v ∈ G.neighborFinset u with G.dist x v = i, F u v := by
    intro i
    refine sum_comm' fun v u => ?_
    simp only [mem_sph hcn, mem_filter, mem_neighborFinset, G.adj_comm v u]; tauto
  rw [h1, h1, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_sph hcn] at hu
  rw [← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext v
    simp only [kids, mem_filter, mem_union, mem_neighborFinset]
    constructor
    · rintro ⟨h2, h3⟩
      have := C.step x h2
      by_cases h4 : G.dist x v = t
      · exact Or.inl ⟨h2, h4⟩
      · exact Or.inr ⟨h2, by omega⟩
    · rintro (⟨h2, h3⟩ | ⟨h2, h3⟩) <;> exact ⟨h2, by omega⟩
  · rw [disjoint_filter]; intros; omega

/-- A function of `v` alone is counted `a` times on the sphere and `c` times outside it. -/
theorem sum_pairs_right (x : V) (F : V → ℝ) :
    ∑ u ∈ sph G x t, ∑ v ∈ kids G t x u, F v =
      a * ∑ v ∈ sph G x t, F v + c * ∑ v ∈ sph G x (t + 1), F v := by
  rw [C.sum_pairs x fun _ v => F v, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun v hv => ?_
    rw [mem_sph C.connected] at hv
    rw [sum_const, C.count_a x v hv, nsmul_eq_mul]
  · refine sum_congr rfl fun v hv => ?_
    rw [mem_sph C.connected] at hv
    rw [sum_const, C.count_c x v hv, nsmul_eq_mul]

/-- The cross term: weighting by `T_u` and summing over `u` gives `g_v`. -/
theorem sum_pairs_cross (h : V → ℝ) (x : V) (F : V → ℝ) :
    ∑ u ∈ sph G x t, ∑ v ∈ kids G t x u, firstBranch G t x h u * F v =
      ∑ v ∈ sph G x t, shell G t x h v * F v + ∑ v ∈ sph G x (t + 1), shell G t x h v * F v := by
  rw [C.sum_pairs x fun u v => firstBranch G t x h u * F v]
  congr 1 <;>
  · refine sum_congr rfl fun v hv => ?_
    rw [mem_sph C.connected] at hv
    rw [← sum_mul, C.sum_firstBranch h (by omega)]

theorem card_kids {x u : V} (hu : G.dist x u = t) : (#(kids G t x u) : ℝ) = G.degree u - 1 := by
  have ht := C.pos
  have h := C.card_children (x := x) (u := u) (by omega) (by omega)
  rw [hu] at h
  rw [kids, ← h]; push_cast; ring

/-- The norm identity behind (3), before using the first identity in (2). -/
theorem norm_shell (h : V → ℝ) {x : V} (h0 : ∑ y ∈ G.neighborFinset x, h y = 0) {D : ℝ}
    (hD : ∀ u ∈ sph G x t, (G.degree u : ℝ) = D) :
    ∑ v ∈ sph G x t, shell G t x h v ^ 2 + ∑ v ∈ sph G x (t + 1), shell G t x h v ^ 2 =
      (D - c) * ∑ u ∈ sph G x t, firstBranch G t x h u ^ 2 +
        ((a : ℝ) - c) * ∑ u ∈ sph G x t, firstBranch G t x h u * shell G t x h u := by
  have h1 := C.sum_pairs_cross h x (shell G t x h)
  simp only [← pow_two] at h1
  rw [← h1, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [← mul_sum, C.sum_shell h h0 ((mem_sph C.connected).mp hu), hD u hu]
  ring

/-- The exact identity in (5) for the sum of squared coefficients `w_{uv} = g_v - T_u`. -/
theorem sum_sq_coeff (h : V → ℝ) {x : V} {D : ℝ}
    (hD : ∀ u ∈ sph G x t, (G.degree u : ℝ) = D) :
    ∑ u ∈ sph G x t, ∑ v ∈ kids G t x u, (shell G t x h v - firstBranch G t x h u) ^ 2 =
      ((a : ℝ) - 2) * ∑ v ∈ sph G x t, shell G t x h v ^ 2 +
        ((c : ℝ) - 2) * ∑ v ∈ sph G x (t + 1), shell G t x h v ^ 2 +
        (D - 1) * ∑ u ∈ sph G x t, firstBranch G t x h u ^ 2 := by
  have h1 := C.sum_pairs_cross h x (shell G t x h)
  have h2 := C.sum_pairs_right x fun v => shell G t x h v ^ 2
  have h3 : ∑ u ∈ sph G x t, ∑ _v ∈ kids G t x u, firstBranch G t x h u ^ 2 =
      (D - 1) * ∑ u ∈ sph G x t, firstBranch G t x h u ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [sum_const, nsmul_eq_mul, C.card_kids ((mem_sph C.connected).mp hu), hD u hu]
  have e : ∀ u v, (shell G t x h v - firstBranch G t x h u) ^ 2 =
      shell G t x h v ^ 2 - 2 * (firstBranch G t x h u * shell G t x h v) +
        firstBranch G t x h u ^ 2 := by intros; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp only [← mul_sum] at h1
  rw [h1, h2, h3]
  simp only [← pow_two]
  ring

/-- The row sums in (6). -/
theorem row_sum (h : V → ℝ) {x u : V} (h0 : ∑ y ∈ G.neighborFinset x, h y = 0)
    (hu : G.dist x u = t) :
    ∑ v ∈ kids G t x u, (shell G t x h v - firstBranch G t x h u) =
      -((c : ℝ) - 1) * firstBranch G t x h u - ((c : ℝ) - a) * shell G t x h u := by
  rw [sum_sub_distrib, C.sum_shell h h0 hu, sum_const, nsmul_eq_mul, C.card_kids hu]
  ring

/-- **The transport sum**, equation (4) before division. -/
theorem transport_sum (h : V → ℝ) (f : V → ℝ) (x : V) :
    ((c : ℝ) - 1) * ∑ y ∈ G.neighborFinset x, h y *
        (∑ u ∈ ballSet G y t, f u - ∑ u ∈ ballSet G x t, f u) =
      ∑ u ∈ sph G x t, ∑ v ∈ kids G t x u,
        (shell G t x h v - firstBranch G t x h u) * (f v - f u) := by
  have hcn := C.connected
  have h1 : ∀ y ∈ G.neighborFinset x, ((c : ℝ) - 1) * (h y *
      (∑ u ∈ ballSet G y t, f u - ∑ u ∈ ballSet G x t, f u)) =
      ∑ u ∈ sph G x t, ∑ v ∈ kids G t x u,
        (if t ≤ G.dist y u ∧ G.dist y v = t then h y else 0) * (f v - f u) := by
    intro y hy
    rw [mem_neighborFinset] at hy
    rw [C.ball_sub hy, mul_left_comm, C.transport hy, mul_sum, outer, sum_filter]
    refine sum_congr rfl fun u hu => ?_
    split_ifs with h2
    · rw [mul_sum, kids, ← sum_subset (s₁ := {v ∈ G.neighborFinset u | G.dist y v = t ∧
        t ≤ G.dist x v}) (s₂ := {v ∈ G.neighborFinset u | t ≤ G.dist x v})]
      · refine sum_congr rfl fun v hv => ?_
        rw [mem_filter] at hv
        rw [ite_eq_left ⟨h2, hv.2.1⟩]
      · intro v hv
        rw [mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.2⟩
      · intro v hv hv'
        rw [mem_filter] at hv hv'
        rw [ite_eq_right (fun h3 => hv' ⟨hv.1, h3.2, hv.2⟩), zero_mul]
    · symm
      refine sum_eq_zero fun v _ => ?_
      rw [ite_eq_right (fun h3 => h2 h3.1), zero_mul]
  rw [mul_sum, sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_sph hcn] at hu
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  rw [kids, mem_filter, mem_neighborFinset] at hv
  rw [← sum_mul]
  congr 1
  rw [shell, firstBranch, sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun y hy => ?_
  rw [mem_neighborFinset] at hy
  have h3 := C.step' hy u
  by_cases h4 : G.dist y u + 1 = t
  · rw [ite_eq_right (by omega), ite_eq_left (C.dist_first hy h4 hv.1 hv.2), ite_eq_left h4,
      sub_self]
  · rw [ite_eq_right h4, sub_zero]
    exact ite_congr (propext ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩) (fun _ => rfl) (fun _ => rfl)

/-- Summing over the children of each vertex `q` of the sphere of radius `t-1`, for `t ≥ 2`. Here
`D` is the degree on that sphere. The two conclusions are `(D-1)⟨T,g⟩ = -a‖T‖²` and
`(D-1)∑ g = -a ∑ T`. -/
theorem sum_children (ht2 : 2 ≤ t) (h : V → ℝ) {x : V}
    (h0 : ∑ y ∈ G.neighborFinset x, h y = 0) {D : ℝ}
    (hD : ∀ q ∈ sph G x (t - 1), (G.degree q : ℝ) = D) :
    (D - 1) * ∑ u ∈ sph G x t, firstBranch G t x h u * shell G t x h u =
      -a * ∑ u ∈ sph G x t, firstBranch G t x h u ^ 2 ∧
    (D - 1) * ∑ u ∈ sph G x t, shell G t x h u = -a * ∑ u ∈ sph G x t, firstBranch G t x h u := by
  have hcn := C.connected
  -- sum over the sphere by parents
  have by_parent : ∀ F : V → ℝ, ∑ u ∈ sph G x t, F u =
      ∑ q ∈ sph G x (t - 1), ∑ u ∈ G.neighborFinset q with G.dist x u = t, F u := by
    intro F
    rw [← sum_comm' (s := sph G x t)
      (t := fun u => {q ∈ G.neighborFinset u | G.dist x q = t - 1})]
    · refine sum_congr rfl fun u hu => ?_
      rw [mem_sph hcn] at hu
      rw [sum_const, C.card_parents (i := t - 1) (by omega) (by omega), one_smul]
    · intro u q
      simp only [mem_sph hcn, mem_filter, mem_neighborFinset, G.adj_comm u q]; tauto
  set T' : V → ℝ := fun q => ∑ y ∈ G.neighborFinset x with G.dist y q + 2 = t, h y with hT'
  have near : ∀ {y q : V}, G.Adj x y → G.dist x q = t - 1 → G.dist y q + 2 = t ∨ G.dist y q = t := by
    intro y q hy hq
    have h1 := C.step' hy q
    by_contra hne
    push Not at hne
    have := C.no_level' hy q (by omega); omega
  have hT : ∀ q ∈ sph G x (t - 1), ∀ u ∈ ({u ∈ G.neighborFinset q | G.dist x u = t} : Finset V),
      firstBranch G t x h u = T' q := by
    intro q hq u hu
    rw [mem_sph hcn] at hq
    rw [mem_filter, mem_neighborFinset] at hu
    rw [firstBranch, hT']
    refine sum_congr (filter_congr fun y hy => ?_) fun _ _ => rfl
    rw [mem_neighborFinset] at hy
    have h1 := near hy hq
    have h2 := C.step y hu.1
    have h3 := C.step' hy u
    constructor
    · intro h4
      rcases h1 with h1 | h1
      · exact h1
      · exfalso
        obtain ⟨p, hp, hpd⟩ := exists_parent hcn (x := y) (u := u) (by omega)
        have h5 := C.step' hy p
        have h6 := C.step x hp
        exact absurd (C.parent x u p q hp hu.1.symm (by omega) (by omega) (by omega))
          (by rintro rfl; omega)
    · intro h4; omega
  have hg : ∀ q ∈ sph G x (t - 1),
      ∑ u ∈ G.neighborFinset q with G.dist x u = t, shell G t x h u = -a * T' q := by
    intro q hq
    rw [mem_sph hcn] at hq
    simp only [shell]
    rw [sum_comm' (t' := G.neighborFinset x)
      (s' := fun y => {u ∈ G.neighborFinset q | G.dist x u = t ∧ G.dist y u = t})
      (by intro u y; simp only [mem_filter, mem_neighborFinset]; tauto)]
    have key : ∀ y ∈ G.neighborFinset x,
        ∑ _u ∈ G.neighborFinset q with G.dist x _u = t ∧ G.dist y _u = t, h y =
        a * h y - (if G.dist y q + 2 = t then a * h y else 0) := by
      intro y hy
      rw [mem_neighborFinset] at hy
      rw [sum_const, nsmul_eq_mul]
      split_ifs with h1
      · have : ({u ∈ G.neighborFinset q | G.dist x u = t ∧ G.dist y u = t} : Finset V) = ∅ := by
          rw [filter_eq_empty_iff]
          rintro u hu ⟨_, h2⟩
          have := C.step y ((mem_neighborFinset _ _ _).mp hu); omega
        rw [this]; simp
      · have h2 := (near hy hq).resolve_left h1
        have : ({u ∈ G.neighborFinset q | G.dist x u = t ∧ G.dist y u = t} : Finset V) =
            {u ∈ G.neighborFinset q | G.dist y u = t} := by
          refine filter_congr fun u hu => ?_
          rw [mem_neighborFinset] at hu
          have h3 := C.step x hu
          have h4 := C.step' hy u
          refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
          by_contra h5
          have := C.no_level x q u hu (by omega); omega
        rw [this, C.count_a y q h2, sub_zero]
    rw [sum_congr rfl key, sum_sub_distrib, ← mul_sum, h0, ← sum_filter, ← mul_sum]
    ring
  have card : ∀ q ∈ sph G x (t - 1),
      (#({u ∈ G.neighborFinset q | G.dist x u = t} : Finset V) : ℝ) = D - 1 := by
    intro q hq
    rw [← hD q hq]
    rw [mem_sph hcn] at hq
    have h3 := C.card_children' (x := x) (u := q) (i := t - 1) (by omega) (by omega) hq
    have h4 := C.card_children (x := x) (u := q) (by omega) (by omega)
    rw [show t - 1 + 1 = t by omega] at h3
    rw [h3, Nat.cast_sub (by omega)]; simp
  constructor
  · rw [by_parent, by_parent, mul_sum, mul_sum]
    refine sum_congr rfl fun q hq => ?_
    have h1 : ∑ u ∈ G.neighborFinset q with G.dist x u = t,
        firstBranch G t x h u * shell G t x h u = T' q * (-a * T' q) := by
      rw [← hg q hq, mul_sum]
      exact sum_congr rfl fun u hu => by rw [hT q hq u hu]
    have h2 : ∑ u ∈ G.neighborFinset q with G.dist x u = t, firstBranch G t x h u ^ 2 =
        (D - 1) * T' q ^ 2 := by
      rw [sum_congr rfl fun u hu => by rw [hT q hq u hu], sum_const, nsmul_eq_mul, card q hq]
    rw [h1, h2]; ring
  · rw [by_parent, by_parent, mul_sum, mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [hg q hq, sum_congr rfl fun u hu => hT q hq u hu, sum_const, nsmul_eq_mul, card q hq]
    ring

/-- `T` has sum zero when the branches at `x` have equal sizes. -/
theorem sum_firstBranch_eq_zero (hB : SameDegreeAtTwo G) (h : V → ℝ) {x : V}
    (h0 : ∑ y ∈ G.neighborFinset x, h y = 0) : ∑ u ∈ sph G x t, firstBranch G t x h u = 0 := by
  simp only [firstBranch]
  rw [sum_comm' (t' := G.neighborFinset x) (s' := fun y => branch G x y t)
    (by intro u y; simp only [branch, mem_filter]; tauto)]
  simp only [sum_const, nsmul_eq_mul]
  rcases (G.neighborFinset x).eq_empty_or_nonempty with he | ⟨y₀, hy₀⟩
  · rw [he, sum_empty]
  · rw [mem_neighborFinset] at hy₀
    rw [sum_congr rfl fun y hy => by
      rw [C.card_branch hB ((mem_neighborFinset _ _ _).mp hy) hy₀ le_rfl], ← mul_sum, h0, mul_zero]

/-- The norm of `T` when the branches at `x` have equal sizes. -/
theorem norm_firstBranch_eq (hB : SameDegreeAtTwo G) (h : V → ℝ) {x y₀ : V} (hy₀ : G.Adj x y₀) :
    ∑ u ∈ sph G x t, firstBranch G t x h u ^ 2 =
      #(branch G x y₀ t) * ∑ y ∈ G.neighborFinset x, h y ^ 2 := by
  rw [C.norm_firstBranch, mul_sum]
  exact sum_congr rfl fun y hy => by
    rw [C.card_branch hB ((mem_neighborFinset _ _ _).mp hy) hy₀ le_rfl]

/-- The sphere is the union of its branches. -/
theorem card_sph_eq_branch (hB : SameDegreeAtTwo G) {x y₀ : V} (hy₀ : G.Adj x y₀) :
    (#(sph G x t) : ℝ) = G.degree x * #(branch G x y₀ t) := by
  have h1 := C.norm_firstBranch_eq hB (fun _ => 1) hy₀
  rw [sum_congr rfl fun u hu => by
    obtain ⟨p, _, _, _, e⟩ := C.firstBranch_eq (fun _ => 1) ((mem_sph C.connected).mp hu)
    rw [e]] at h1
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree] at h1
  rw [h1, mul_comm]

end Core

end ChenDiameterConjecture
