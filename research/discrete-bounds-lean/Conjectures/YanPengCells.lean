import Conjectures.YanPengLinearPerfection
import Mathlib.Analysis.Real.Sqrt

/-!
# Geometry of pair completion probabilities (`CELLS.md` Section 1)

Defines the pair link probability `pairLink r G u v x` (`h(u, v)`), proves the exact
marginal identity `∑ u, x u * pairLink r G u v x = link r G v x`, the scaled missing-mass
identity `∑ u, (t * x u) * (1 - pairLink r G u v x) = t * (1 - P)`, and the pseudometric
triangle inequality `√(h(u, w)) ≤ √(h(u, v)) + √(h(v, w))` directly from positive
semidefiniteness of `M(u, v) = 1 - h(u, v)` (no spectral theorem required).
-/

open Finset

namespace YanPengLinearPerfection

section PairLink

/-- Normalized one-vertex link in the same probability convention as lagPoly. -/
noncomputable def link {V : Type*} [DecidableEq V] (r : ℕ) (G : Finset (Finset V)) (i : V) (x : V → ℝ) : ℝ :=
  ((r - 1).factorial : ℝ) * ∑ e ∈ G.filter (fun e => i ∈ e), ∏ k ∈ e.erase i, x k

variable {V : Type*} [DecidableEq V]

/-- Pair link probability `h(u, v)`: the probability that `r - 2` independent draws from `x`
together with distinct `u, v` form an edge of `G`. Returns `0` when `u = v`. -/
noncomputable def pairLink (r : ℕ) (G : Finset (Finset V)) (u v : V) (x : V → ℝ) : ℝ :=
  if u = v then 0 else
    ((r - 2).factorial : ℝ) *
      ∑ e ∈ G.filter (fun e => u ∈ e ∧ v ∈ e), ∏ k ∈ (e.erase u).erase v, x k

theorem pairLink_self (r : ℕ) (G : Finset (Finset V)) (v : V) (x : V → ℝ) :
    pairLink r G v v x = 0 := by
  simp [pairLink]

theorem pairLink_symm (r : ℕ) (G : Finset (Finset V)) (u v : V) (x : V → ℝ) :
    pairLink r G u v x = pairLink r G v u x := by
  unfold pairLink
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ↓reduceIte]
    congr 1
    refine sum_congr ?_ fun e _ => ?_
    · ext e; simp [and_comm]
    · rw [erase_right_comm]

theorem pairLink_nonneg (r : ℕ) (G : Finset (Finset V)) (u v : V)
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ pairLink r G u v x := by
  unfold pairLink
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (sum_nonneg fun e _ => prod_nonneg fun k _ => hx k)

variable [Fintype V]

/-- Marginal identity: averaging `pairLink r G u v x` over `u` weighted by `x` recovers
`link r G v x`. -/
theorem sum_mul_pairLink {r : ℕ} (hr : 2 ≤ r) {G : Finset (Finset V)} (hG : IsUniform r G)
    (v : V) (x : V → ℝ) :
    ∑ u : V, x u * pairLink r G u v x = link r G v x := by
  unfold pairLink link
  have h1 : ∀ u : V, x u * (if u = v then 0 else ((r - 2).factorial : ℝ) *
      ∑ e ∈ G.filter (fun e => u ∈ e ∧ v ∈ e), ∏ k ∈ (e.erase u).erase v, x k)
      = ((r - 2).factorial : ℝ) *
          ∑ e ∈ G.filter (fun e => v ∈ e),
            if u ∈ e.erase v then ∏ k ∈ e.erase v, x k else 0 := by
    intro u
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, mul_zero, mem_erase, ne_eq, not_true_eq_false, false_and,
        sum_const_zero]
    · simp only [huv, ↓reduceIte]
      rw [mul_left_comm, mul_sum]
      congr 1
      rw [← sum_filter]
      refine sum_congr ?_ fun e he => ?_
      · ext e; simp only [mem_filter, mem_erase, huv, ne_eq]; tauto
      · simp only [mem_filter, mem_erase] at he
        have hmem : u ∈ e.erase v := mem_erase.mpr he.2
        rw [erase_right_comm, mul_prod_erase (e.erase v) x hmem]
  rw [sum_congr rfl fun u _ => h1 u, ← mul_sum, sum_comm]
  have hinner : ∀ e ∈ G.filter (fun e => v ∈ e),
      (∑ u : V, if u ∈ e.erase v then ∏ k ∈ e.erase v, x k else 0) =
        ((r - 1 : ℕ) : ℝ) * ∏ k ∈ e.erase v, x k := by
    intro e he
    simp only [mem_filter] at he
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
        card_erase_of_mem he.2, hG e he.1]
  rw [sum_congr rfl hinner, ← mul_sum, ← mul_assoc]
  congr 1
  have hfac : (r - 1).factorial = (r - 1) * (r - 2).factorial := by
    cases h : r - 1 with
    | zero => omega
    | succ k =>
      have hk : r - 2 = k := by omega
      rw [hk, Nat.factorial_succ]
  rw [hfac, Nat.cast_mul, mul_comm]

/-- Scaled missing-mass identity (`CELLS.md` eq. (1)):
if `x` is a probability vector with `link r G v x = P`, then
`∑ u, (t * x u) * (1 - pairLink r G u v x) = t * (1 - P)`. -/
theorem scaled_missing_mass_eq {r : ℕ} (hr : 2 ≤ r) {G : Finset (Finset V)} (hG : IsUniform r G)
    {x : V → ℝ} (hx : x ∈ simplex V) {v : V} {P t : ℝ} (hlink : link r G v x = P) :
    ∑ u : V, (t * x u) * (1 - pairLink r G u v x) = t * (1 - P) := by
  have hsplit : ∀ u : V, (t * x u) * (1 - pairLink r G u v x) =
      t * x u - t * (x u * pairLink r G u v x) := fun u => by ring
  rw [sum_congr rfl fun u _ => hsplit u, sum_sub_distrib, ← mul_sum, ← mul_sum,
      hx.2, sum_mul_pairLink hr hG v x, hlink]
  ring

end PairLink

section PsdMetric

variable {V : Type*} [Fintype V]

/-- A real matrix `M` on `V` is positive semidefinite. -/
def IsPsd (M : V → V → ℝ) : Prop :=
  ∀ c : V → ℝ, 0 ≤ ∑ u : V, ∑ v : V, c u * c v * M u v

/-- Bilinear form associated to `M`. -/
def bilin (M : V → V → ℝ) (a b : V → ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, a u * b v * M u v

theorem bilin_symm {M : V → V → ℝ} (hsym : ∀ u v, M u v = M v u) (a b : V → ℝ) :
    bilin M a b = bilin M b a := by
  unfold bilin
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [hsym v u]; ring

theorem bilin_add_left (M : V → V → ℝ) (a₁ a₂ b : V → ℝ) :
    bilin M (fun u => a₁ u + a₂ u) b = bilin M a₁ b + bilin M a₂ b := by
  unfold bilin
  simp_rw [add_mul, sum_add_distrib]

theorem bilin_smul_left (M : V → V → ℝ) (s : ℝ) (a b : V → ℝ) :
    bilin M (fun u => s * a u) b = s * bilin M a b := by
  unfold bilin
  simp_rw [mul_assoc, ← mul_sum]

/-- Cauchy–Schwarz for any symmetric PSD bilinear form. -/
theorem bilin_cauchy_schwarz {M : V → V → ℝ} (hsym : ∀ u v, M u v = M v u)
    (hpsd : IsPsd M) (a b : V → ℝ) :
    (bilin M a b) ^ 2 ≤ bilin M a a * bilin M b b := by
  have hquad : ∀ s : ℝ, 0 ≤ bilin M a a * s ^ 2 + 2 * bilin M a b * s + bilin M b b := by
    intro s
    have h0 := hpsd (fun u => s * a u + b u)
    have hexp : ∑ u : V, ∑ v : V, (s * a u + b u) * (s * a v + b v) * M u v =
        bilin M a a * s ^ 2 + 2 * bilin M a b * s + bilin M b b := by
      have hterm : ∀ u v : V, (s * a u + b u) * (s * a v + b v) * M u v =
          s ^ 2 * (a u * a v * M u v) + s * (a u * b v * M u v) +
          s * (b u * a v * M u v) + (b u * b v * M u v) := fun u v => by ring
      simp_rw [hterm, sum_add_distrib, ← mul_sum]
      change s ^ 2 * bilin M a a + s * bilin M a b + s * bilin M b a + bilin M b b = _
      rw [bilin_symm hsym b a]
      ring
    linarith
  by_cases ha : bilin M a a = 0
  · have hlin : ∀ s : ℝ, 0 ≤ 2 * bilin M a b * s + bilin M b b := by
      intro s; have := hquad s; rw [ha, zero_mul, zero_add] at this; exact this
    have hab : bilin M a b = 0 := by
      by_contra hne
      have h2ne : 2 * bilin M a b ≠ 0 := mul_ne_zero two_ne_zero hne
      have hbad := hlin (-(bilin M b b + 1) / (2 * bilin M a b))
      have hsimp : 2 * bilin M a b * (-(bilin M b b + 1) / (2 * bilin M a b)) + bilin M b b = -1 := by
        field_simp [h2ne]; ring
      linarith
    rw [hab, ha]; norm_num
  · have ha_pos : 0 < bilin M a a := lt_of_le_of_ne (hpsd a) (Ne.symm ha)
    have hmin := hquad (-(bilin M a b) / bilin M a a)
    have hsimp : bilin M a a * (-(bilin M a b) / bilin M a a) ^ 2 +
        2 * bilin M a b * (-(bilin M a b) / bilin M a a) + bilin M b b =
        (bilin M a a * bilin M b b - (bilin M a b) ^ 2) / bilin M a a := by
      field_simp [ha_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hneg⟩
    · linarith
    · linarith

/-- Subadditivity of the PSD seminorm `√(bilin M a a)`. -/
theorem sqrt_bilin_add_le {M : V → V → ℝ} (hsym : ∀ u v, M u v = M v u)
    (hpsd : IsPsd M) (a b : V → ℝ) :
    Real.sqrt (bilin M (fun u => a u + b u) (fun u => a u + b u)) ≤
      Real.sqrt (bilin M a a) + Real.sqrt (bilin M b b) := by
  have ha : 0 ≤ bilin M a a := hpsd a
  have hb : 0 ≤ bilin M b b := hpsd b
  have hcs := bilin_cauchy_schwarz hsym hpsd a b
  have hab_le : bilin M a b ≤ Real.sqrt (bilin M a a) * Real.sqrt (bilin M b b) := by
    calc bilin M a b ≤ |bilin M a b| := le_abs_self _
      _ = Real.sqrt ((bilin M a b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (bilin M a a * bilin M b b) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (bilin M a a) * Real.sqrt (bilin M b b) := Real.sqrt_mul ha _
  have hexp : bilin M (fun u => a u + b u) (fun u => a u + b u) =
      bilin M a a + 2 * bilin M a b + bilin M b b := by
    have hterm : ∀ u v : V, (a u + b u) * (a v + b v) * M u v =
        (a u * a v * M u v) + (a u * b v * M u v) + (b u * a v * M u v) + (b u * b v * M u v) :=
      fun u v => by ring
    unfold bilin
    simp_rw [hterm, sum_add_distrib]
    change bilin M a a + bilin M a b + bilin M b a + bilin M b b =
      bilin M a a + 2 * bilin M a b + bilin M b b
    rw [bilin_symm hsym b a]; ring
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [hexp]
  have hsq : (Real.sqrt (bilin M a a) + Real.sqrt (bilin M b b)) ^ 2 =
      bilin M a a + 2 * (Real.sqrt (bilin M a a) * Real.sqrt (bilin M b b)) + bilin M b b := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
  linarith

variable [DecidableEq V]

/-- Indicator basis vector `δ_u`. -/
def delta (u : V) : V → ℝ := fun x => if x = u then 1 else 0

theorem bilin_delta_sub {M : V → V → ℝ} (hsym : ∀ u v, M u v = M v u) (u v : V) :
    bilin M (fun x => delta u x - delta v x) (fun x => delta u x - delta v x) =
      M u u + M v v - 2 * M u v := by
  have ha (a b : V) : bilin M (delta a) (delta b) = M a b := by
    simp [bilin, delta, ite_mul, mul_ite]
  have hb : bilin M (fun x => delta u x - delta v x) (fun x => delta u x - delta v x) =
      (bilin M (delta u) (delta u) - bilin M (delta u) (delta v)) -
      (bilin M (delta v) (delta u) - bilin M (delta v) (delta v)) := by
    simp only [bilin, sub_mul, mul_sub, sum_sub_distrib]
    ring
  rw [hb, ha, ha, ha, ha, hsym v u]; ring

/-- **Pseudometric triangle inequality (`CELLS.md` Section 1):**
if `M(u, v) = 1 - h(u, v)` is symmetric positive semidefinite with `h(v, v) = 0`,
then `0 ≤ h(u, v)` and `√(h(u, w)) ≤ √(h(u, v)) + √(h(v, w))`. -/
theorem sqrt_pseudometric_nonneg {h : V → V → ℝ}
    (hsym : ∀ u v, h u v = h v u) (hdiag : ∀ v, h v v = 0)
    (hpsd : IsPsd (fun u v => 1 - h u v)) (u v : V) :
    0 ≤ h u v := by
  have hMsym : ∀ a b, (1 - h a b) = (1 - h b a) := fun a b => by rw [hsym a b]
  have h0 : 0 ≤ bilin (fun a b => 1 - h a b)
      (fun x => delta u x - delta v x) (fun x => delta u x - delta v x) :=
    hpsd (fun x => delta u x - delta v x)
  rw [bilin_delta_sub hMsym u v, hdiag u, hdiag v] at h0
  linarith

theorem sqrt_pseudometric_triangle {h : V → V → ℝ}
    (hsym : ∀ u v, h u v = h v u) (hdiag : ∀ v, h v v = 0)
    (hpsd : IsPsd (fun u v => 1 - h u v)) (u v w : V) :
    Real.sqrt (h u w) ≤ Real.sqrt (h u v) + Real.sqrt (h v w) := by
  let M : V → V → ℝ := fun a b => 1 - h a b
  have hMsym : ∀ a b, M a b = M b a := fun a b => by simp [M, hsym a b]
  have hsub := sqrt_bilin_add_le hMsym hpsd
    (fun x => delta u x - delta v x) (fun x => delta v x - delta w x)
  have hadd : (fun x => (delta u x - delta v x) + (delta v x - delta w x)) =
      (fun x => delta u x - delta w x) := by funext x; ring
  rw [hadd, bilin_delta_sub hMsym u w, bilin_delta_sub hMsym u v, bilin_delta_sub hMsym v w] at hsub
  simp only [M, hdiag u, hdiag v, hdiag w] at hsub
  have heq : ∀ a b, (1 - 0) + (1 - 0) - 2 * (1 - h a b) = 2 * h a b := fun a b => by ring
  rw [heq u w, heq u v, heq v w,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_add] at hsub
  exact le_of_mul_le_mul_left hsub (Real.sqrt_pos.mpr (by norm_num))

end PsdMetric

end YanPengLinearPerfection
