import Conjectures.ChenDiameterConjecture.Variance

/-!
# Sphere averages when `a = 0`

This file replaces the appeal to a published logarithmic theorem for graphs with two degrees. When
`a = 0` the averages over the outer sets `U_{y|x}` have standard deviation at most `δ/√(c-1)` over
the neighbours `y` of `x`. For averages over spheres of even radius `t` the bound has the same form
as (7), with an extra term `7√(t/k) δ`.
-/

namespace ChenDiameterConjecture

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- The average of `f` over the sphere of radius `i`. -/
noncomputable def sphAvg (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ) (f : V → ℝ) (x : V) : ℝ :=
  (∑ u ∈ sph G x i, f u) / #(sph G x i)

/-- The numerical step in the bound for outer sums. -/
theorem scalar_outer {X c D β E δ : ℝ} (hc : 2 ≤ c) (hD : c ≤ D) (hE : 0 ≤ E)
    (h : ((D - 1) * c - (D - c)) ^ 2 * X ^ 2 ≤
      (D - 1) * (D - c) * (D * (c - 1)) * (β * E) * (D * β * (D * δ ^ 2))) :
    (c - 1) * X ^ 2 ≤ E * ((D - 1) * β) ^ 2 * D * δ ^ 2 := by
  have h1 : (D - 1) * c - (D - c) = D * (c - 1) := by ring
  rw [h1] at h
  have h2 : 0 < D * (c - 1) := mul_pos (by linarith) (by linarith)
  have h3 : D * (c - 1) * (D * ((c - 1) * X ^ 2)) ≤
      D * (c - 1) * (D * ((D - 1) * (D - c) * (β ^ 2 * E * D * δ ^ 2))) := by
    calc _ = (D * (c - 1)) ^ 2 * X ^ 2 := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have h4 := le_of_mul_le_mul_left (le_of_mul_le_mul_left h3 h2) (by linarith)
  refine h4.trans ?_
  have h5 : (D - 1) * (D - c) ≤ (D - 1) ^ 2 := by nlinarith
  calc _ ≤ (D - 1) ^ 2 * (β ^ 2 * E * D * δ ^ 2) :=
        mul_le_mul_of_nonneg_right h5 (by have : 0 ≤ D := by linarith
                                          positivity)
    _ = _ := by ring

namespace Core

variable {t c : ℕ} (C : Core G t c 0)
include C

theorem shell_eq_zero (h : V → ℝ) {x v : V} (hv : G.dist x v = t) : shell G t x h v = 0 := by
  have : ({y ∈ G.neighborFinset x | G.dist y v = t} : Finset V) = ∅ := by
    rw [filter_eq_empty_iff]
    intro y hy h9
    have := C.a_pos_of ((mem_neighborFinset _ _ _).mp hy) hv h9
    omega
  rw [shell, this, sum_empty]

theorem dist_outer {x y v : V} (hxy : G.Adj x y) (hv : v ∈ outer G t y x) :
    G.dist x v = t + 1 := by
  rw [mem_outer C.connected] at hv
  have h1 := C.step' hxy v
  by_contra h2
  have := C.a_pos_of hxy (u := v) (by omega) hv.1
  omega

/-- The size of the outer sets. -/
theorem card_outer_eq_branch (hB : SameDegreeAtTwo G) (hc2 : 2 ≤ c) {x y : V} (hxy : G.Adj x y) :
    (#(outer G t y x) : ℝ) = ((G.degree x : ℝ) - 1) * #(branch G x y t) := by
  rw [← C.card_outer_eq hc2 hxy]
  have h1 := C.card_sph_eq_branch hB hxy
  have h2 : #(sph G x t) = #(outer G t x y) + #(branch G x y t) := by
    rw [outer, branch, ← card_filter_add_card_filter_not (s := sph G x t) (fun u => t ≤ G.dist y u)]
    congr 2
    refine filter_congr fun u hu => ?_
    rw [mem_sph C.connected] at hu
    have := C.step' hxy u
    omega
  rw [h2] at h1
  push_cast at h1
  linarith

/-- **Outer sums.** Tested against a vector `h` of sum zero on the neighbours of `x`, the sums of
`f` over the sets `U_{y|x}` contract by the factor `1/√(c-1)`. -/
theorem outer_sum_le (hB : SameDegreeAtTwo G) (hc2 : 2 ≤ c) (hcd : ∀ v, c ≤ G.degree v)
    {f : V → ℝ} {δ : ℝ} (hf : LocalSD G f δ) (h : V → ℝ) {x y₀ : V} (hy₀ : G.Adj x y₀)
    (h0 : ∑ y ∈ G.neighborFinset x, h y = 0) :
    ((c : ℝ) - 1) * (∑ y ∈ G.neighborFinset x, h y * ∑ v ∈ outer G t y x, f v) ^ 2 ≤
      (∑ y ∈ G.neighborFinset x, h y ^ 2) * (#(outer G t y₀ x) : ℝ) ^ 2 * G.degree x * δ ^ 2 := by
  have hcn := C.connected
  have hd : ∀ v, 0 < G.degree v := fun v => by have := hcd v; omega
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc2
  set D : ℝ := (G.degree x : ℝ) with hD
  have hcD : (c : ℝ) ≤ D := by rw [hD]; exact_mod_cast hcd x
  have hDu : ∀ u ∈ sph G x t, (G.degree u : ℝ) = D := by
    intro u hu
    rw [mem_sph hcn] at hu
    rw [hD, C.degree_eq_of_dist hc2 hu]
  set E := ∑ y ∈ G.neighborFinset x, h y ^ 2 with hE
  have hE0 : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  rw [C.card_outer_eq_branch hB hc2 hy₀, ← hD]
  set β := (#(branch G x y₀ t) : ℝ) with hβ
  have hm : (#(sph G x t) : ℝ) = D * β := C.card_sph_eq_branch hB hy₀
  have hTT := C.norm_firstBranch_eq hB h hy₀
  rw [← hE, ← hβ] at hTT
  set X := ∑ y ∈ G.neighborFinset x, h y * ∑ v ∈ outer G t y x, f v with hX
  -- the sum over the next sphere
  have hXg : X = ∑ v ∈ sph G x (t + 1), shell G t x h v * f v := by
    simp only [hX, mul_sum, shell, sum_mul]
    refine sum_comm' fun y v => ?_
    simp only [mem_filter, mem_sph hcn, mem_neighborFinset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, ((mem_outer hcn).mp h2).1⟩, C.dist_outer h1 h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, (mem_outer hcn).mpr ⟨h2, by omega⟩⟩
  have hZ : ∀ F : V → ℝ, ∑ v ∈ sph G x t, shell G t x h v * F v = 0 := fun F =>
    sum_eq_zero fun v hv => by rw [C.shell_eq_zero h ((mem_sph hcn).mp hv), zero_mul]
  have hZ2 : ∑ v ∈ sph G x t, shell G t x h v ^ 2 = 0 :=
    sum_eq_zero fun v hv => by rw [C.shell_eq_zero h ((mem_sph hcn).mp hv)]; ring
  have hG := C.norm_shell h h0 hDu
  have hTg : ∑ u ∈ sph G x t, firstBranch G t x h u * shell G t x h u = 0 :=
    sum_eq_zero fun u hu => by rw [C.shell_eq_zero h ((mem_sph hcn).mp hu), mul_zero]
  rw [hZ2, hTT, zero_add, hTg, mul_zero, add_zero] at hG
  -- coefficients `(D-1) g_v - (D-c) T_u` have row sums zero
  have hrow : ∑ u ∈ sph G x t, ∑ v ∈ kids G t x u,
      ((D - 1) * shell G t x h v - (D - c) * firstBranch G t x h u) * (f v - walk G f u) =
      ((D - 1) * c - (D - c)) * X := by
    have h1 : ∀ u ∈ sph G x t, ∑ v ∈ kids G t x u,
        ((D - 1) * shell G t x h v - (D - c) * firstBranch G t x h u) * (f v - walk G f u) =
        (D - 1) * ∑ v ∈ kids G t x u, shell G t x h v * f v -
          (D - c) * ∑ v ∈ kids G t x u, firstBranch G t x h u * f v := by
      intro u hu
      have h2 := C.sum_shell h h0 ((mem_sph hcn).mp hu)
      rw [C.shell_eq_zero h ((mem_sph hcn).mp hu), mul_zero, add_zero, hDu u hu] at h2
      have h3 := C.card_kids ((mem_sph hcn).mp hu)
      rw [hDu u hu] at h3
      have h4 : ∑ v ∈ kids G t x u,
          ((D - 1) * shell G t x h v - (D - c) * firstBranch G t x h u) = 0 := by
        rw [sum_sub_distrib, ← mul_sum, h2, sum_const, nsmul_eq_mul, h3]; ring
      simp only [mul_sub _ _ (walk G f u), sum_sub_distrib]
      rw [← sum_mul _ _ (walk G f u), h4, mul_sum, mul_sum, ← sum_sub_distrib, zero_mul, sub_zero]
      exact sum_congr rfl fun v _ => by ring
    rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, ← mul_sum,
      C.sum_pairs_right x fun v => shell G t x h v * f v, C.sum_pairs_cross h x f, hZ, hXg]
    push_cast; ring
  have hsq : ∑ u ∈ sph G x t, ∑ v ∈ kids G t x u,
      ((D - 1) * shell G t x h v - (D - c) * firstBranch G t x h u) ^ 2 =
      (D - 1) * (D - c) * (D * (c - 1)) * (β * E) := by
    have h1 := C.sum_pairs_right x fun v => shell G t x h v ^ 2
    have h2 := C.sum_pairs_cross h x (shell G t x h)
    simp only [← pow_two] at h2
    have h3 : ∑ u ∈ sph G x t, ∑ _v ∈ kids G t x u, firstBranch G t x h u ^ 2 =
        (D - 1) * (β * E) := by
      rw [← hTT, mul_sum]
      refine sum_congr rfl fun u hu => ?_
      rw [sum_const, nsmul_eq_mul, C.card_kids ((mem_sph hcn).mp hu), hDu u hu]
    rw [hZ2, hG] at h1 h2
    have e : ∀ u v, ((D - 1) * shell G t x h v - (D - c) * firstBranch G t x h u) ^ 2 =
        (D - 1) ^ 2 * shell G t x h v ^ 2 -
          2 * (D - 1) * (D - c) * (firstBranch G t x h u * shell G t x h v) +
          (D - c) ^ 2 * firstBranch G t x h u ^ 2 := by intros; ring
    simp only [e, sum_add_distrib, sum_sub_distrib]
    simp only [← mul_sum] at h2 h3 ⊢
    rw [h1, h2, h3]; push_cast; ring
  have hvar : ∑ u ∈ sph G x t, ∑ v ∈ kids G t x u, (f v - walk G f u) ^ 2 ≤
      D * β * (D * δ ^ 2) := by
    rw [← hm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun u hu => ?_
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans ?_
    have := hf.sum_le (hd u)
    rwa [hDu u hu] at this
  have hcs := sum_sum_mul_sq_le (sph G x t) (kids G t x)
    (fun u v => (D - 1) * shell G t x h v - (D - c) * firstBranch G t x h u)
    (fun u v => f v - walk G f u)
  rw [hrow, hsq, mul_pow] at hcs
  refine scalar_outer hc' hcD hE0 (hcs.trans (mul_le_mul_of_nonneg_left hvar ?_))
  rw [← hsq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- Up to a term independent of `y`, the sum over a branch of even radius is minus the sum of the
smaller even sphere sums. -/
theorem branch_telescope (x : V) (f : V → ℝ) (i : ℕ) (hi : 2 * i ≤ t) :
    ∃ κ : ℝ, ∀ y, G.Adj x y → ∑ u ∈ branch G y x (2 * i), f u =
      κ - ∑ j ∈ range i, ∑ u ∈ sph G y (2 * j), f u := by
  induction i with
  | zero =>
    refine ⟨0, fun y _ => ?_⟩
    have : branch G y x (2 * 0) = ∅ := by
      rw [branch, filter_eq_empty_iff]; intros; omega
    rw [this]; simp
  | succ i ih =>
    obtain ⟨κ, hκ⟩ := ih (by omega)
    refine ⟨κ + ∑ u ∈ sph G x (2 * i + 1), f u, fun y hy => ?_⟩
    have h1 := C.sph_split hy (i := 2 * i + 1) (by omega) f
    have h2 := C.sph_split hy.symm (i := 2 * i) (by omega) f
    rw [sum_range_succ, show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
    have := hκ y hy
    linarith

/-- The full sphere of radius `t` around `y`, up to a term independent of `y`. -/
theorem sph_even (he : Even t) (x : V) (f : V → ℝ) :
    ∃ κ : ℝ, ∀ y, G.Adj x y → ∑ u ∈ sph G y t, f u =
      ∑ u ∈ outer G t y x, f u + κ - ∑ j ∈ range (t / 2), ∑ u ∈ sph G y (2 * j), f u := by
  have hcn := C.connected
  have h2 : 2 * (t / 2) = t := by obtain ⟨r, hr⟩ := he; omega
  obtain ⟨κ, hκ⟩ := C.branch_telescope x f (t / 2) (by omega)
  rw [h2] at hκ
  refine ⟨κ, fun y hy => ?_⟩
  rw [add_sub_assoc, ← hκ y hy, outer, branch,
    ← sum_filter_add_sum_filter_not (sph G y t) (fun u => t ≤ G.dist x u)]
  congr 1
  refine sum_congr (filter_congr fun u hu => ?_) fun _ _ => rfl
  rw [mem_sph hcn] at hu
  have := C.step' hy u
  omega

/-- A sphere of smaller even radius is smaller than that of radius `t` by a factor `k-1`. -/
theorem card_sph_even_le (hB : SameDegreeAtTwo G) (h2 : ∀ v, 2 ≤ G.degree v) {k : ℕ}
    (hk : ∃ v, G.degree v = k) (y : V) {i : ℕ} (hi : 2 * i ≤ t) {j : ℕ} (hj : j < i) :
    (k - 1) * #(sph G y (2 * j)) ≤ #(sph G y (2 * i)) := by
  have hcn := C.connected
  obtain ⟨z, hz⟩ := card_pos.mp (by
    rw [card_neighborFinset_eq_degree]; have := h2 y; omega : 0 < #(G.neighborFinset y))
  rw [mem_neighborFinset] at hz
  obtain ⟨v, hv⟩ := hk
  have hkk := hB.degree_eq hcn hz v
  have hy2 := h2 y
  have hz2 := h2 z
  set p := G.degree y
  set q := G.degree z
  have hpq : k - 1 ≤ (p - 1) * (q - 1) := by
    rw [hv] at hkk
    split_ifs at hkk
    · rw [hkk]; exact Nat.le_mul_of_pos_right _ (by omega)
    · rw [hkk]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hstep : ∀ i, 2 * (i + 1) ≤ t → (k - 1) * #(sph G y (2 * i)) ≤ #(sph G y (2 * (i + 1))) := by
    intro i hi
    rw [C.card_sph hB hz (by omega), C.card_sph hB hz hi]
    rcases i with _ | i
    · change (k - 1) * 1 ≤ p * ((if Even 1 then p else q) - 1)
      rw [ite_eq_right (by decide), mul_one]
      exact hpq.trans (Nat.mul_le_mul_right _ (by omega))
    · have e : sphereSize p q (2 * (i + 1 + 1)) =
          sphereSize p q (2 * (i + 1)) * ((p - 1) * (q - 1)) := by
        rw [show 2 * (i + 1 + 1) = 2 * i + 2 + 2 by ring, show 2 * (i + 1) = 2 * i + 2 by ring,
          sphereSize, show 2 * i + 2 + 1 = 2 * i + 1 + 2 by ring, sphereSize,
          ite_eq_left (by simp [parity_simps] : Even (2 * i + 1 + 1)),
          ite_eq_right (by simp [parity_simps] : ¬ Even (2 * i + 1 + 2))]
        ring
      rw [e, mul_comm]
      exact Nat.mul_le_mul_left _ hpq
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h1 : j = i
    · rw [h1]; exact hstep i hi
    · have h3 := ih (by omega) (by omega)
      refine h3.trans (le_trans ?_ (hstep i hi))
      have h4 : 1 ≤ k - 1 := by
        have := h2 v; omega
      exact Nat.le_mul_of_pos_left _ h4

/-- **The variance estimate for sphere averages** when `a = 0` and `t` is even. If the local
standard deviations of the averages of `f` over spheres of radii `0, 2, …, t-2` are at most `δ`,
then that of the average over the sphere of radius `t` is at most `(1/√(c-1) + 7√(t/k)) δ`. -/
theorem localSD_sphAvg (hB : SameDegreeAtTwo G) (hc2 : 2 ≤ c) (hcd : ∀ v, c ≤ G.degree v) {k : ℕ}
    (hk : ∃ v, G.degree v = k) (hkt : t + 1 ≤ k) (he : Even t) {f : V → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ j < t / 2, LocalSD G (sphAvg G (2 * j) f) δ) :
    LocalSD G (sphAvg G t f) ((1 / √((c : ℝ) - 1) + 7 * √((t : ℝ) / k)) * δ) := by
  intro x
  have hcn := C.connected
  have ht := C.pos
  have h2t : 2 * (t / 2) = t := by obtain ⟨r, hr⟩ := he; omega
  have hd : ∀ v, 0 < G.degree v := fun v => by have := hcd v; omega
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc2
  have hkt' : (t : ℝ) + 1 ≤ k := by exact_mod_cast hkt
  have ht1 : (2 : ℝ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
  have hf0 : LocalSD G f δ := by
    have h1 := hf 0 (by omega)
    have h3 : sphAvg G (2 * 0) f = f := by
      funext y
      have : sph G y (2 * 0) = {y} := by
        ext u; rw [mem_sph hcn, mul_zero, hcn.dist_eq_zero_iff, mem_singleton, eq_comm]
      rw [sphAvg, this]; simp
    rwa [h3] at h1
  refine localVar_le_of_test (hd x) (by positivity) fun h h0 => ?_
  obtain ⟨y₀, hy₀⟩ := card_pos.mp (by rw [card_neighborFinset_eq_degree]; exact hd x :
    0 < #(G.neighborFinset x))
  rw [mem_neighborFinset] at hy₀
  set E := ∑ y ∈ G.neighborFinset x, h y ^ 2 with hE
  have hE0 : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  set d := (G.degree x : ℝ) with hdx
  have hd0 : 0 < d := by rw [hdx]; exact_mod_cast hd x
  have hcardeq : ∀ i ≤ t, ∀ y ∈ G.neighborFinset x, #(sph G y i) = #(sph G y₀ i) := by
    intro i hi y hy
    rw [mem_neighborFinset] at hy
    rw [C.card_sph hB hy.symm hi, C.card_sph hB hy₀.symm hi, hB y x y₀ hy.symm hy₀]
  have hle : ∀ j < t / 2, (k - 1) * #(sph G y₀ (2 * j)) ≤ #(sph G y₀ t) := by
    intro j hj
    have := C.card_sph_even_le hB (fun v => hc2.trans (hcd v)) hk y₀ (i := t / 2) (by omega) hj
    rwa [h2t] at this
  set M := (#(sph G y₀ t) : ℝ) with hM
  have hsum : ∀ i ≤ t, ∑ y ∈ G.neighborFinset x, h y * ∑ u ∈ sph G y i, f u =
      #(sph G y₀ i) * ∑ y ∈ G.neighborFinset x, h y * sphAvg G i f y := by
    intro i hi
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [sphAvg, hcardeq i hi y hy]
    rcases (#(sph G y₀ i)).eq_zero_or_pos with h1 | h1
    · have h3 := hcardeq i hi y hy
      rw [h1, card_eq_zero] at h3
      rw [h1, h3]; simp
    · have : (0 : ℝ) < #(sph G y₀ i) := by exact_mod_cast h1
      field_simp
  have hMpos : 0 < M := by
    have h1 := hle 0 (by omega)
    have h3 : 0 < #(sph G y₀ (2 * 0)) := card_pos.mpr ⟨y₀, by
      rw [mem_sph hcn, SimpleGraph.dist_self]⟩
    rw [hM]; exact_mod_cast lt_of_lt_of_le (Nat.mul_pos (by omega) h3) h1
  obtain ⟨κ, hκ⟩ := C.sph_even he x f
  -- the outer part
  have hO : ∑ y ∈ G.neighborFinset x, h y * ∑ v ∈ outer G t y x, f v ≤
      M * (√E * (√d * (1 / √((c : ℝ) - 1) * δ))) := by
    have h1 := C.outer_sum_le hB hc2 hcd hf0 h hy₀ h0
    rw [← hE, ← hdx] at h1
    have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by linarith
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have h3 : (#(outer G t y₀ x) : ℝ) ≤ M := by
      rw [hM]; exact_mod_cast card_le_card (filter_subset _ _)
    have h4 : (M * (√E * (√d * (1 / √((c : ℝ) - 1) * δ)))) ^ 2 =
        E * M ^ 2 * d * δ ^ 2 / (c - 1) := by
      simp only [mul_pow, div_pow, Real.sq_sqrt hE0, Real.sq_sqrt hc1.le, Real.sq_sqrt hd0.le]
      field_simp
    rw [h4, le_div_iff₀ hc1, mul_comm]
    refine h1.trans ?_
    have h5 := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
    gcongr
  -- the smaller spheres
  have hS : ∀ j ∈ range (t / 2), -∑ y ∈ G.neighborFinset x, h y * ∑ u ∈ sph G y (2 * j), f u ≤
      M / (k - 1) * (√E * (√d * δ)) := by
    intro j hj
    rw [mem_range] at hj
    rw [hsum _ (by omega)]
    have h1 := (hf j hj).sum_le (hd x)
    have h3 : (∑ y ∈ G.neighborFinset x, h y * sphAvg G (2 * j) f y) ^ 2 ≤
        (√E * (√d * δ)) ^ 2 := by
      have h4 : ∑ y ∈ G.neighborFinset x, h y * sphAvg G (2 * j) f y =
          ∑ y ∈ G.neighborFinset x, h y *
            (sphAvg G (2 * j) f y - walk G (sphAvg G (2 * j) f) x) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, h0]; ring
      rw [h4]
      refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hE0, Real.sq_sqrt hd0.le]
      exact mul_le_mul_of_nonneg_left h1 hE0
    have h5 := (abs_le_of_sq_le_sq' h3 (by positivity)).1
    have h6 : (#(sph G y₀ (2 * j)) : ℝ) ≤ M / (k - 1) := by
      rw [le_div_iff₀ (by linarith), mul_comm]
      have h7 : (((k - 1) * #(sph G y₀ (2 * j)) : ℕ) : ℝ) ≤ M := by
        rw [hM]; exact_mod_cast hle j hj
      rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at h7
    calc _ = (#(sph G y₀ (2 * j)) : ℝ) *
          -∑ y ∈ G.neighborFinset x, h y * sphAvg G (2 * j) f y := by ring
      _ ≤ (#(sph G y₀ (2 * j)) : ℝ) * (√E * (√d * δ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 (by positivity)
  have htotal : M * ∑ y ∈ G.neighborFinset x, h y * sphAvg G t f y =
      ∑ y ∈ G.neighborFinset x, h y * ∑ v ∈ outer G t y x, f v +
        ∑ j ∈ range (t / 2), -∑ y ∈ G.neighborFinset x, h y * ∑ u ∈ sph G y (2 * j), f u := by
    rw [hM, ← hsum t le_rfl, sum_congr rfl fun y hy => by
      rw [hκ y ((mem_neighborFinset _ _ _).mp hy)]]
    simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, h0, sum_neg_distrib]
    simp only [mul_sum]
    rw [sum_comm (s := range (t / 2))]
    ring
  have herr : ((t / 2 : ℕ) : ℝ) * (1 / ((k : ℝ) - 1)) ≤ 7 * √((t : ℝ) / k) := by
    have h1 : ((t / 2 : ℕ) : ℝ) = t / 2 := by
      have : (2 : ℝ) * ((t / 2 : ℕ) : ℝ) = t := by exact_mod_cast h2t
      linarith
    have hk0 : (0 : ℝ) < k := by linarith
    have h3 : (t : ℝ) / k ≤ √((t : ℝ) / k) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h4 : (t : ℝ) / k ≤ 1 := by rw [div_le_one hk0]; linarith
      have h5 : (0 : ℝ) ≤ t / k := by positivity
      nlinarith
    have h4 : (t : ℝ) / 2 * (1 / ((k : ℝ) - 1)) ≤ t / k := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by linarith) hk0]
      nlinarith
    rw [h1]
    linarith [Real.sqrt_nonneg ((t : ℝ) / k)]
  refine le_of_mul_le_mul_left ?_ hMpos
  rw [htotal]
  calc _ ≤ M * (√E * (√d * (1 / √((c : ℝ) - 1) * δ))) +
        ∑ _j ∈ range (t / 2), M / (k - 1) * (√E * (√d * δ)) := add_le_add hO (sum_le_sum hS)
    _ = M * (√E * (√d * (1 / √((c : ℝ) - 1) * δ))) +
        ((t / 2 : ℕ) : ℝ) * (1 / ((k : ℝ) - 1)) * (M * (√E * (√d * δ))) := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ M * (√E * (√d * (1 / √((c : ℝ) - 1) * δ))) +
        7 * √((t : ℝ) / k) * (M * (√E * (√d * δ))) := by
          refine add_le_add_right (mul_le_mul_of_nonneg_right herr (by positivity)) _
    _ = _ := by ring

end Core

end ChenDiameterConjecture
