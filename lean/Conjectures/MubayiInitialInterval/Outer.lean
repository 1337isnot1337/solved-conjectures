import Conjectures.MubayiInitialInterval.Cycle

/-!
# Localization of the outer weights

For a long cycle, every normalized weighting whose value is at least the value of the test
weighting has nearly equal selector weights, and its gain is bounded by the asymptotic gain.
-/

open Finset

namespace MubayiInitialInterval

/-- Outer weights: the two cyclic lists, `c`, the total component weight `D`, and the second
vertex set. -/
structure Pt (n : ℕ) (J : Type) where
  a : Fin n → ℝ
  b : Fin n → ℝ
  c : ℝ
  D : ℝ
  w0 : ℝ
  w1 : ℝ
  v : ℝ
  u : J → ℝ

namespace Pt
variable {n : ℕ} {J : Type} [Fintype J]

/-- Nonnegative weights of total weight three on the core and two on the second set. -/
structure OK (z : Pt n J) : Prop where
  ha : ∀ i, 0 ≤ z.a i
  hb : ∀ i, 0 ≤ z.b i
  hc : 0 ≤ z.c
  hD : 0 ≤ z.D
  hw0 : 0 ≤ z.w0
  hw1 : 0 ≤ z.w1
  hv : 0 ≤ z.v
  hu : ∀ j, 0 ≤ z.u j
  core : (∑ i, z.a i) + (∑ i, z.b i) + z.c + z.D = 3
  sec : z.w0 + z.w1 + z.v + ∑ j, z.u j = 2

/-- The total weight of the list of selectors. -/
def U (z : Pt n J) : ℝ := ∑ j, z.u j

/-- The first cubic. -/
def C1 (z : Pt n J) : ℝ := ∑ i, z.a i * (z.c + z.b i) * ((∑ k, z.b k) - z.b i + z.D)
/-- The second cubic. -/
def C2 (z : Pt n J) : ℝ :=
  ∑ i, z.b i * (z.c + z.a (cyc i)) * ((∑ k, z.a k) - z.a (cyc i) + z.D)

/-- The selected triples. -/
def hh (ι : J → Fin n) (z : Pt n J) (j : J) : ℝ := z.a (ι j) * z.b (cyc (ι j)) * z.c

/-- The value without the component edges. -/
def base (ι : J → Fin n) (z : Pt n J) : ℝ :=
  (z.w0 + z.w1) * (z.U * z.C1 + z.v * z.C2)
    + ∑ j, z.hh ι j * ((z.w1 + z.u j) * (2 - (z.w1 + z.u j)) - (z.w0 + z.w1) * (z.v + z.U))

/-- The deficit of the two cubics, multiplied by the selector weight. -/
def Del (z : Pt n J) : ℝ := z.U * (1 - z.C1) + z.v * (1 - z.C2)

def xx (z : Pt n J) : ℝ := z.v + z.U - 1

theorem base_eq {z : Pt n J} (h : z.OK) (ι : J → Fin n) :
    z.base ι = 1 - z.xx ^ 2 * (1 - ∑ j, z.hh ι j) - (1 - z.xx) * z.Del
      - ∑ j, z.hh ι j * (z.w1 + z.u j - 1) ^ 2 := by
  have hs := h.sec
  have e1 : z.w0 + z.w1 = 2 - z.v - z.U := by unfold U; linarith
  have e2 : ∀ j, z.hh ι j * ((z.w1 + z.u j) * (2 - (z.w1 + z.u j)) - (z.w0 + z.w1) * (z.v + z.U))
      = z.xx ^ 2 * z.hh ι j - z.hh ι j * (z.w1 + z.u j - 1) ^ 2 := by
    intro j; rw [e1]; unfold xx; ring
  unfold base
  rw [sum_congr rfl fun j _ => e2 j, sum_sub_distrib, ← mul_sum, e1]
  unfold Del xx; ring

/-- Shorthand: the sum of the two size deviations. -/
def SS (z : Pt n J) : ℝ := |∑ i, z.a i - 1| + |∑ i, z.b i - 1|

/-- Shorthand: the energy at the centers of the completed squares. -/
noncomputable def EE (z : Pt n J) : ℝ := Eng z.a z.b (z.D + (∑ i, z.a i - 1) + (∑ i, z.b i - 1) / 2)
  (z.D + (∑ i, z.b i - 1) + (∑ i, z.a i - 1) / 2)

theorem EE_nonneg {z : Pt n J} (h : z.OK) : 0 ≤ z.EE := add_nonneg
    (sum_nonneg fun i _ => mul_nonneg (h.ha i) (sq_nonneg _))
    (sum_nonneg fun i _ => mul_nonneg (h.hb i) (sq_nonneg _))

theorem C1_eq {z : Pt n J} (h : z.OK) : 1 - z.C1 = (4 - ∑ i, z.a i) / 4 * (∑ i, z.a i - 1) ^ 2
    + ∑ i, z.a i * (z.b i - (z.D + (∑ i, z.b i - 1) + (∑ i, z.a i - 1) / 2)) ^ 2 := by
  have h1 := Erdos1075UniformityFour.sq_id1 z.a z.b z.c 0 z.D (by linarith [h.core])
  have h2 : Erdos1075UniformityFour.P1f z.a z.b z.c 0 z.D = z.C1 := by
    unfold Erdos1075UniformityFour.P1f C1
    exact sum_congr rfl fun i _ => by ring
  rw [h2] at h1
  rw [h1]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ => by ring

theorem C2_eq {z : Pt n J} (h : z.OK) : 1 - z.C2 = (4 - ∑ i, z.b i) / 4 * (∑ i, z.b i - 1) ^ 2
    + ∑ i, z.b i * (z.a (cyc i) - (z.D + (∑ i, z.a i - 1) + (∑ i, z.b i - 1) / 2)) ^ 2 := by
  have h1 := Erdos1075UniformityFour.sq_id2 (fun i => {cyc i}) z.a z.b z.c 0 z.D
    (by linarith [h.core])
  have h2 : Erdos1075UniformityFour.P2f (fun i => {cyc i}) z.a z.b z.c 0 z.D = z.C2 := by
    unfold Erdos1075UniformityFour.P2f C2
    exact sum_congr rfl fun i _ => by simp [Erdos1075UniformityFour.tT]
  rw [h2] at h1
  rw [h1]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ => by simp only [Erdos1075UniformityFour.tT, sum_singleton]; ring

theorem U_nonneg {z : Pt n J} (h : z.OK) : 0 ≤ z.U := sum_nonneg fun j _ => h.hu j

theorem sizes {z : Pt n J} (h : z.OK) : 0 ≤ ∑ i, z.a i ∧ 0 ≤ ∑ i, z.b i :=
  ⟨sum_nonneg fun i _ => h.ha i, sum_nonneg fun i _ => h.hb i⟩

theorem Del_nonneg {z : Pt n J} (h : z.OK) : 0 ≤ z.Del := by
  have hc := h.core
  obtain ⟨hA, hB⟩ := sizes h
  have h1 := h.hc
  have h2 := h.hD
  unfold Del
  rw [C1_eq h, C2_eq h]
  refine add_nonneg (mul_nonneg (U_nonneg h) (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
    (sum_nonneg fun i _ => mul_nonneg (h.ha i) (sq_nonneg _))))
    (mul_nonneg h.hv (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
    (sum_nonneg fun i _ => mul_nonneg (h.hb i) (sq_nonneg _))))

/-- Lower bound for the deficit in terms of the total deviations. -/
theorem Del_ge {z : Pt n J} (h : z.OK) {κ : ℝ} (hκ : 0 ≤ κ) (h1 : κ ≤ (4 - ∑ i, z.a i) / 4)
    (h2 : κ ≤ (4 - ∑ i, z.b i) / 4) :
    z.v * z.U * (κ * z.SS ^ 2 + z.EE) ≤ (z.v + z.U) * z.Del := by
  have hU := U_nonneg h
  have hv := h.hv
  unfold Del
  rw [C1_eq h, C2_eq h]
  unfold SS EE Eng
  set p := |∑ i, z.a i - 1| with hp
  set r := |∑ i, z.b i - 1| with hr
  rw [← sq_abs (∑ i, z.a i - 1), ← sq_abs (∑ i, z.b i - 1), ← hp, ← hr]
  set E1 := ∑ i, z.a i * (z.b i - (z.D + (∑ i, z.b i - 1) + (∑ i, z.a i - 1) / 2)) ^ 2 with hE1
  set E2 := ∑ i, z.b i * (z.a (cyc i) - (z.D + (∑ i, z.a i - 1) + (∑ i, z.b i - 1) / 2)) ^ 2
    with hE2
  have hE1' : 0 ≤ E1 := sum_nonneg fun i _ => mul_nonneg (h.ha i) (sq_nonneg _)
  have hE2' : 0 ≤ E2 := sum_nonneg fun i _ => mul_nonneg (h.hb i) (sq_nonneg _)
  have g1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg p)
  have g2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg r)
  have g3 := mul_le_mul_of_nonneg_left g1 (mul_nonneg (add_nonneg hv hU) hU)
  have g4 := mul_le_mul_of_nonneg_left g2 (mul_nonneg (add_nonneg hv hU) hv)
  have g5 : 0 ≤ κ * (z.U * p - z.v * r) ^ 2 := by positivity
  have g6 : 0 ≤ z.U ^ 2 * E1 := by positivity
  have g7 : 0 ≤ z.v ^ 2 * E2 := by positivity
  nlinarith

theorem hh_nonneg {z : Pt n J} (h : z.OK) (ι : J → Fin n) (j : J) : 0 ≤ z.hh ι j :=
  mul_nonneg (mul_nonneg (h.ha _) (h.hb _)) h.hc

/-- The selected triples have total weight at most `(1 - D/3)^3`. -/
theorem sum_hh_le {z : Pt n J} (h : z.OK) {ι : J → Fin n} (hι : Function.Injective ι) :
    ∑ j, z.hh ι j ≤ (1 - z.D / 3) ^ 3 := by
  classical
  obtain ⟨hA, hB⟩ := sizes h
  have hc := h.hc
  have h1 : ∑ j, z.a (ι j) * z.b (cyc (ι j)) ≤ (∑ i, z.a i) * ∑ i, z.b i := by
    calc ∑ j, z.a (ι j) * z.b (cyc (ι j)) = ∑ i ∈ univ.map ⟨ι, hι⟩, z.a i * z.b (cyc i) := by
          rw [sum_map]; rfl
      _ ≤ ∑ i, z.a i * z.b (cyc i) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun i _ _ => mul_nonneg (h.ha _) (h.hb _)
      _ ≤ ∑ i, z.a i * ∑ k, z.b k := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (single_le_sum (f := z.b) (fun k _ => h.hb k) (mem_univ _)) (h.ha i)
      _ = _ := by rw [sum_mul]
  have h2 : ∑ j, z.hh ι j ≤ (∑ i, z.a i) * (∑ i, z.b i) * z.c := by
    unfold hh; rw [← sum_mul]; exact mul_le_mul_of_nonneg_right h1 hc
  refine h2.trans ?_
  have e : 1 - z.D / 3 = ((∑ i, z.a i) + (∑ i, z.b i) + z.c) / 3 := by linarith [h.core]
  rw [e]
  set A := ∑ i, z.a i
  set B := ∑ i, z.b i
  nlinarith [mul_nonneg hA (sq_nonneg (B - z.c)), mul_nonneg hB (sq_nonneg (A - z.c)),
    mul_nonneg hc (sq_nonneg (A - B)), mul_nonneg hA (sq_nonneg (A - B)),
    mul_nonneg hA (sq_nonneg (A - z.c)), mul_nonneg hB (sq_nonneg (B - A)),
    mul_nonneg hB (sq_nonneg (B - z.c)), mul_nonneg hc (sq_nonneg (z.c - A)),
    mul_nonneg hc (sq_nonneg (z.c - B))]

theorem D_le {z : Pt n J} (h : z.OK) : z.D ≤ 3 := by
  obtain ⟨hA, hB⟩ := sizes h
  linarith [h.core, h.hc]

theorem q_bounds {z : Pt n J} (h : z.OK) : 0 ≤ z.v + z.U ∧ z.v + z.U ≤ 2 := by
  have := h.sec
  have := h.hw0
  have := h.hw1
  have := h.hv
  have := U_nonneg h
  unfold U at *
  constructor <;> linarith

theorem sum_hh_le_one {z : Pt n J} (h : z.OK) {ι : J → Fin n} (hι : Function.Injective ι) :
    ∑ j, z.hh ι j ≤ 1 := by
  refine (sum_hh_le h hι).trans ?_
  have h1 := h.hD
  have h2 := D_le h
  exact pow_le_one₀ (by linarith) (by linarith)

theorem base_le_one {z : Pt n J} (h : z.OK) {ι : J → Fin n} (hι : Function.Injective ι) :
    z.base ι ≤ 1 := by
  rw [base_eq h]
  obtain ⟨q0, q2⟩ := q_bounds h
  have h1 := sum_hh_le_one h hι
  have h2 : 0 ≤ z.xx ^ 2 * (1 - ∑ j, z.hh ι j) := mul_nonneg (sq_nonneg _) (by linarith)
  have h3 : 0 ≤ (1 - z.xx) * z.Del := mul_nonneg (by unfold xx; linarith) (Del_nonneg h)
  have h4 : 0 ≤ ∑ j, z.hh ι j * (z.w1 + z.u j - 1) ^ 2 :=
    sum_nonneg fun j _ => mul_nonneg (hh_nonneg h ι j) (sq_nonneg _)
  linarith

theorem vU_le {z : Pt n J} : z.v * z.U ≤ (1 + z.xx) ^ 2 / 4 := by
  unfold xx; nlinarith [sq_nonneg (z.v - z.U)]

/-- **Consequences of a value above one.** -/
theorem above_one {z : Pt n J} (h : z.OK) {ι : J → Fin n} (hι : Function.Injective ι) {R : ℝ}
    (hR : R ≤ z.v * z.U * (z.D / 3) ^ 3) (hF : 1 < z.base ι + R) :
    0 < z.D ∧ 0 < z.v * z.U ∧ |z.xx| < z.D ∧
      (∀ κ, 0 ≤ κ → κ ≤ (4 - ∑ i, z.a i) / 4 → κ ≤ (4 - ∑ i, z.b i) / 4 →
        κ * z.SS ^ 2 + z.EE < z.D ^ 3 / 10) ∧
      (∀ j, z.hh ι j * (z.w1 + z.u j - 1) ^ 2 < z.D ^ 3 / 27) := by
  obtain ⟨q0, q2⟩ := q_bounds h
  have hv := h.hv
  have hU := U_nonneg h
  have hDn := h.hD
  have hD3 := D_le h
  have hDel := Del_nonneg h
  have hvU0 : 0 ≤ z.v * z.U := mul_nonneg hv hU
  have hvU1 : z.v * z.U ≤ 1 := by nlinarith [sq_nonneg (z.v - z.U)]
  have hH := sum_hh_le h hι
  have hb := base_eq h ι
  set H := ∑ j, z.hh ι j
  set J0 := ∑ j, z.hh ι j * (z.w1 + z.u j - 1) ^ 2 with hJ0
  have hJ : 0 ≤ J0 := sum_nonneg fun j _ => mul_nonneg (hh_nonneg h ι j) (sq_nonneg _)
  set t := z.D / 3 with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by linarith
  have hHt : t ≤ 1 - H := by
    have : (1 - t) ^ 3 ≤ 1 - t := pow_le_of_le_one (by linarith) (by linarith) (by norm_num)
    linarith
  have hx1 : 0 ≤ 1 - z.xx := by unfold xx; linarith
  have hxq : 1 + z.xx = z.v + z.U := by unfold xx; ring
  have a1 : 0 ≤ (1 - z.xx) * z.Del := mul_nonneg hx1 hDel
  have a2 : 0 ≤ z.xx ^ 2 * (1 - H) := mul_nonneg (sq_nonneg _) (by linarith)
  have hRpos : 0 < R := by linarith
  have hprod : 0 < z.v * z.U * t ^ 3 := hRpos.trans_le hR
  have hvU : 0 < z.v * z.U := by
    rcases hvU0.eq_or_lt with h0 | h0
    · rw [← h0] at hprod; simp at hprod
    · exact h0
  have htp : 0 < t := by
    rcases ht0.eq_or_lt with h0 | h0
    · rw [← h0] at hprod; simp at hprod
    · exact h0
  have hDp : 0 < z.D := by linarith
  have t3 : 0 < t ^ 3 := by positivity
  have hR1 : R ≤ t ^ 3 := hR.trans (by nlinarith)
  have hx2 : z.xx ^ 2 < t ^ 2 := by
    have h1 : z.xx ^ 2 * t ≤ z.xx ^ 2 * (1 - H) := mul_le_mul_of_nonneg_left hHt (sq_nonneg _)
    have h2 : z.xx ^ 2 * t < t ^ 2 * t := by
      have : t ^ 2 * t = t ^ 3 := by ring
      linarith
    exact lt_of_mul_lt_mul_right h2 ht0
  have hxt : |z.xx| < t := abs_lt_of_sq_lt_sq hx2 ht0
  have hxabs := abs_lt.1 hxt
  have hqp : 0 < z.v + z.U := by linarith
  have hDel2 : (z.v + z.U) * z.Del < z.v * z.U * (z.D ^ 3 / 10) := by
    by_contra hcon
    push Not at hcon
    have e1 : z.D ^ 3 = 27 * t ^ 3 := by rw [ht]; ring
    rw [e1] at hcon
    have b1 : t ^ 3 ≤ 1 - H := (pow_le_of_le_one ht0 ht1 (by norm_num)).trans hHt
    have b2 : z.xx ^ 2 * t ^ 3 ≤ z.xx ^ 2 * (1 - H) := mul_le_mul_of_nonneg_left b1 (sq_nonneg _)
    have b3 : 0 < R - z.xx ^ 2 * t ^ 3 - (1 - z.xx) * z.Del := by linarith
    have b4 : 0 < (z.v + z.U) ^ 2 * (R - z.xx ^ 2 * t ^ 3 - (1 - z.xx) * z.Del) := by positivity
    have b5 := mul_le_mul_of_nonneg_left hR (sq_nonneg (z.v + z.U))
    have b6 := mul_le_mul_of_nonneg_left hcon (mul_nonneg hqp.le hx1)
    have b7 : z.xx ^ 2 * t ^ 3 * (4 * (z.v * z.U)) ≤ z.xx ^ 2 * t ^ 3 * (z.v + z.U) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (z.v - z.U)]) (by positivity)
    have b8 : 0 ≤ z.v * z.U * t ^ 3 * ((1 - z.xx) * (17 - 3 * z.xx)) :=
      mul_nonneg hprod.le (mul_nonneg hx1 (by linarith))
    rw [← hxq] at b4 b5 b6 b7
    nlinarith
  refine ⟨hDp, hvU, by linarith, fun κ h0 h1 h2 => ?_, fun j => ?_⟩
  · exact lt_of_mul_lt_mul_left ((Del_ge h h0 h1 h2).trans_lt hDel2) hvU0
  · have c1 : z.hh ι j * (z.w1 + z.u j - 1) ^ 2 ≤ J0 :=
      single_le_sum (f := fun j => z.hh ι j * (z.w1 + z.u j - 1) ^ 2)
        (fun j _ => mul_nonneg (hh_nonneg h ι j) (sq_nonneg _)) (mem_univ j)
    have c2 : J0 < R := by linarith
    have c3 : t ^ 3 = z.D ^ 3 / 27 := by rw [ht]; ring
    linarith

end Pt

end MubayiInitialInterval
