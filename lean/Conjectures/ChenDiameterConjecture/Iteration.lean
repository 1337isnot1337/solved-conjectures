import Conjectures.ChenDiameterConjecture.Variance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Iterating a variance contraction

An averaging operator `T` contracts the local standard deviation up to a commuting family of extra
operators, each of which moves a point by at most `t`. Iterating `T` about `16 log k / log (c-1)`
times produces a function whose values at distance two differ by at most one, which bounds all
distances. This is Section 4 of the written proof, in a form that serves both ball averages on
regular graphs and sphere averages on graphs with two degrees.
-/

namespace ChenDiameterConjecture

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- `T` moves any function near a 1-Lipschitz function `f₀` by at most `t` more. -/
def Moves (G : SimpleGraph V) (t : ℕ) (T : (V → ℝ) → V → ℝ) : Prop :=
  ∀ f₀ : V → ℝ, (∀ u v, G.Adj u v → |f₀ u - f₀ v| ≤ 1) → ∀ (f : V → ℝ) (r : ℝ),
    (∀ x, |f x - f₀ x| ≤ r) → ∀ x, |T f x - f₀ x| ≤ r + t

theorem localSD_of_near (hd : ∀ x, 0 < G.degree x) {f₀ f : V → ℝ} {r : ℝ}
    (h0 : ∀ u v, G.Adj u v → |f₀ u - f₀ v| ≤ 1) (hf : ∀ x, |f x - f₀ x| ≤ r) :
    LocalSD G f (r + 1) := by
  intro x
  refine localVar_le_of_sum (hd x) (m := f₀ x) ?_
  rw [← nsmul_eq_mul, ← card_neighborFinset_eq_degree, ← sum_const]
  refine sum_le_sum fun y hy => ?_
  rw [mem_neighborFinset] at hy
  have h1 := h0 y x hy.symm
  have h2 := hf y
  have h3 := abs_sub_le (f y) (f₀ y) (f₀ x)
  exact sq_le_sq' (by linarith [neg_abs_le (f y - f₀ x)]) (by linarith [le_abs_self (f y - f₀ x)])

/-- The bound for the `n`-th iterate. -/
theorem iterate_localSD (hd : ∀ x, 0 < G.degree x) {t : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {T : (V → ℝ) → V → ℝ} {W : Set ((V → ℝ) → V → ℝ)}
    (hcom : ∀ B ∈ W, ∀ f, T (B f) = B (T f)) (hmove : ∀ B ∈ W, Moves G t B)
    (hcon : ∀ f δ, 0 ≤ δ → (∀ B ∈ W, LocalSD G (B f) δ) → LocalSD G (T f) (ρ * δ))
    {f₀ : V → ℝ} (h0 : ∀ u v, G.Adj u v → |f₀ u - f₀ v| ≤ 1) (n : ℕ) :
    ∀ (f : V → ℝ) (r : ℝ), 0 ≤ r → (∀ x, |f x - f₀ x| ≤ r) →
      LocalSD G (T^[n] f) (ρ ^ n * (r + n * t + 1)) := by
  induction n with
  | zero =>
    intro f r hr hf
    simpa using localSD_of_near hd h0 hf
  | succ n ih =>
    intro f r hr hf
    have hc : ∀ B ∈ W, T^[n] (B f) = B (T^[n] f) := by
      intro B hB
      have h1 : Function.Commute T B := fun g => hcom B hB g
      exact (h1.iterate_left n) f
    rw [Function.iterate_succ_apply', pow_succ']
    have h1 := hcon (T^[n] f) (ρ ^ n * (r + t + n * t + 1)) (by positivity) fun B hB => by
      rw [← hc B hB]
      exact ih (B f) (r + t) (by positivity) (hmove B hB f₀ h0 f r hf)
    convert h1 using 1
    push_cast; ring

omit [G.LocallyFinite] in
theorem iterate_moves {t : ℕ} {T : (V → ℝ) → V → ℝ} (hT : Moves G t T) {f₀ : V → ℝ}
    (h0 : ∀ u v, G.Adj u v → |f₀ u - f₀ v| ≤ 1) (n : ℕ) (x : V) :
    |T^[n] f₀ x - f₀ x| ≤ n * t := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := hT f₀ h0 (T^[n] f₀) (n * t) ih x
    push_cast; linarith

/-- The value at a neighbour is within `√k δ` of the average. -/
theorem abs_sub_walk_le (hd : ∀ x, 0 < G.degree x) {k : ℕ} (hk : ∀ v, G.degree v ≤ k)
    {f : V → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : LocalSD G f δ) {x v : V} (hv : G.Adj v x) :
    |f x - walk G f v| ≤ √k * δ := by
  have h1 := h.sum_le (hd v)
  have h2 := single_le_sum (f := fun y => (f y - walk G f v) ^ 2) (fun _ _ => sq_nonneg _)
    (by simpa using hv : x ∈ G.neighborFinset v)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h3 : (G.degree v : ℝ) ≤ k := by exact_mod_cast hk v
  exact (h2.trans h1).trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))

omit [G.LocallyFinite] in
/-- A function whose values at distance two differ by at most one, and which is within `R` of the
distance function, forces the distance to be at most `4R+1`. -/
theorem dist_le_of_near (hc : G.Connected) {w : V → ℝ} {R : ℝ} {x : V}
    (hw : ∀ u v z, G.Adj u v → G.Adj v z → |w u - w z| ≤ 1)
    (hR : ∀ y, |w y - G.dist x y| ≤ R) (y : V) : (G.dist x y : ℝ) ≤ 4 * R + 1 := by
  have chain : ∀ q : ℕ, ∀ y, G.dist x y = 2 * q → |w x - w y| ≤ q := by
    intro q
    induction q with
    | zero =>
      intro y hy
      rw [mul_zero, hc.dist_eq_zero_iff] at hy
      rw [hy]; simp
    | succ q ih =>
      intro y hy
      obtain ⟨p, hp, hpd⟩ := exists_parent hc (x := x) (u := y) (by omega)
      obtain ⟨p', hp', hpd'⟩ := exists_parent hc (x := x) (u := p) (by omega)
      have h1 := ih p' (by omega)
      have h2 := hw p' p y hp'.symm hp.symm
      have h3 := abs_sub_le (w x) (w p') (w y)
      push_cast; linarith
  have even : ∀ q : ℕ, ∀ y, G.dist x y = 2 * q → (G.dist x y : ℝ) ≤ 4 * R := by
    intro q y hy
    have h1 := abs_le.mp (chain q y hy)
    have h2 := abs_le.mp (hR x)
    have h3 := abs_le.mp (hR y)
    have h4 : (G.dist x y : ℝ) = 2 * q := by exact_mod_cast hy
    rw [SimpleGraph.dist_self, Nat.cast_zero] at h2
    linarith [h1.1, h2.2, h3.1]
  rcases Nat.even_or_odd' (G.dist x y) with ⟨q, hq | hq⟩
  · linarith [even q y hq]
  · obtain ⟨p, _, hpd⟩ := exists_parent hc (x := x) (u := y) (by omega)
    have h1 := even q p (by omega)
    have h2 : (G.dist x p : ℝ) + 1 = G.dist x y := by exact_mod_cast hpd
    linarith

/-! ### Constants -/

/-- The contraction factor `(c-1)^{-1/4}`. -/
noncomputable def rate (c : ℕ) : ℝ := √(1 / √((c : ℝ) - 1))

theorem rate_sq (c : ℕ) : rate c ^ 2 = 1 / √((c : ℝ) - 1) :=
  Real.sq_sqrt (by positivity)

theorem rate_pow_four {c : ℕ} (hc : 3 ≤ c) : rate c ^ 4 = 1 / ((c : ℝ) - 1) := by
  have h : (3 : ℝ) ≤ c := by exact_mod_cast hc
  rw [show 4 = 2 * 2 by rfl, pow_mul, rate_sq, div_pow, Real.sq_sqrt (by linarith), one_pow]

theorem rate_nonneg (c : ℕ) : 0 ≤ rate c := Real.sqrt_nonneg _

/-- For `k ≥ 2^24 t²` the coefficient in (7) is at most `(c-1)^{-1/4}`. -/
theorem coeff_le_rate {t c k : ℕ} (hc : 3 ≤ c) (hck : c ≤ k) (hk : 2 ^ 24 * t ^ 2 ≤ k) :
    1 / √((c : ℝ) - 1) + 7 * √((t : ℝ) / k) ≤ rate c := by
  have hc' : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have hck' : (c : ℝ) ≤ k := by exact_mod_cast hck
  have hk' : (2 : ℝ) ^ 24 * t ^ 2 ≤ k := by exact_mod_cast hk
  have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by linarith
  have hu := rate_nonneg c
  have hu4 := rate_pow_four hc
  have h1 : rate c ≤ 57 / 64 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    rw [hu4, div_le_iff₀ hc1]
    norm_num; linarith
  have h2 : √((t : ℝ) / k) ≤ rate c / 64 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, rate_sq, div_div, div_le_div_iff₀ (by linarith)
      (mul_pos (Real.sqrt_pos.mpr hc1) (by norm_num)), one_mul]
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [mul_pow, mul_pow, Real.sq_sqrt hc1.le]
    have h3 : (2 : ℝ) ^ 24 * t ^ 2 * ((c : ℝ) - 1) ≤ k * k :=
      mul_le_mul hk' (by linarith) hc1.le (by linarith)
    linarith
  rw [← rate_sq]
  nlinarith

/-- The number of iterations. -/
noncomputable def steps (c k : ℕ) : ℕ := ⌈16 * Real.log k / Real.log ((c : ℝ) - 1)⌉₊

theorem log_sub_one_ge {c : ℕ} (hc : 3 ≤ c) : 0.69 ≤ Real.log ((c : ℝ) - 1) := by
  have h : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ (c : ℝ) - 1)
  have := Real.log_two_gt_d9
  norm_num at this ⊢; linarith

theorem steps_le {c k : ℕ} (hc : 3 ≤ c) (hck : c ≤ k) : (steps c k : ℝ) ≤ 25 * k := by
  have hl := log_sub_one_ge hc
  have hk : (3 : ℝ) ≤ k := by exact_mod_cast hc.trans hck
  have hk0 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ k)
  have h1 := (Nat.ceil_lt_add_one (by positivity :
    0 ≤ 16 * Real.log k / Real.log ((c : ℝ) - 1))).le
  have h2 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < k)
  have h3 : 16 * Real.log k / Real.log ((c : ℝ) - 1) ≤ 24 * k := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [steps]; linarith

theorem rate_pow_steps {c k : ℕ} (hc : 3 ≤ c) (hck : c ≤ k) :
    rate c ^ steps c k ≤ 1 / (k : ℝ) ^ 4 := by
  have hl := log_sub_one_ge hc
  have hc' : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have hk : (0 : ℝ) < k := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hc.trans hck
    linarith
  have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by linarith
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [← pow_mul, mul_comm, pow_mul, rate_pow_four hc, div_pow, div_pow, one_pow, one_pow,
    ← pow_mul]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h1 := Nat.le_ceil (16 * Real.log k / Real.log ((c : ℝ) - 1))
  rw [div_le_iff₀ (by linarith)] at h1
  rw [steps]; push_cast; linarith

/-- `log k / log c ≥ 1` for `k ≥ c ≥ 3`. -/
theorem one_le_log_div {c k : ℕ} (hc : 3 ≤ c) (hck : c ≤ k) :
    1 ≤ Real.log k / Real.log c := by
  have hc' : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have hck' : (c : ℝ) ≤ k := by exact_mod_cast hck
  rw [le_div_iff₀ (Real.log_pos (by linarith)), one_mul]
  exact Real.log_le_log (by linarith) hck'

theorem steps_bound {c k t : ℕ} (ht : 1 ≤ t) (hc : 3 ≤ c) (hck : c ≤ k) :
    4 * ((steps c k : ℝ) * t) + 1 ≤ 134 * t * (Real.log k / Real.log c) := by
  have hl := log_sub_one_ge hc
  have hc' : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have hk : (3 : ℝ) ≤ k := by exact_mod_cast hc.trans hck
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hk0 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ k)
  have hL := one_le_log_div hc hck
  have hlc : 0 < Real.log c := Real.log_pos (by linarith)
  have h1 := (Nat.ceil_lt_add_one (by positivity :
    0 ≤ 16 * Real.log k / Real.log ((c : ℝ) - 1))).le
  have h2 : Real.log c ≤ 2 * Real.log ((c : ℝ) - 1) := by
    have := Real.log_le_log (by linarith : (0 : ℝ) < c) (by nlinarith : (c : ℝ) ≤ (c - 1) ^ 2)
    rwa [Real.log_pow] at this
  have h3 : 16 * Real.log k / Real.log ((c : ℝ) - 1) ≤ 32 * (Real.log k / Real.log c) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) hlc]
    nlinarith
  have h4 : (steps c k : ℝ) ≤ 32 * (Real.log k / Real.log c) + 1 := by rw [steps]; linarith
  set L := Real.log k / Real.log c
  nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ t),
    mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ t)]

/-- **Iteration.** The logarithmic distance bound from a variance contraction with commuting
extra operators, for `k ≥ 2^24 t²`. -/
theorem dist_le_log_of_contraction (hconn : G.Connected) (hd : ∀ x, 0 < G.degree x) {t c k : ℕ}
    (ht : 1 ≤ t) (hc : 3 ≤ c) (hck : c ≤ k) (hk : ∀ v, G.degree v ≤ k) (hkt : 2 ^ 24 * t ^ 2 ≤ k)
    {T : (V → ℝ) → V → ℝ} {W : Set ((V → ℝ) → V → ℝ)}
    (hcom : ∀ B ∈ W, ∀ f, T (B f) = B (T f)) (hmove : ∀ B ∈ W, Moves G t B) (hT : Moves G t T)
    (hcon : ∀ f δ, 0 ≤ δ → (∀ B ∈ W, LocalSD G (B f) δ) →
      LocalSD G (T f) ((1 / √((c : ℝ) - 1) + 7 * √((t : ℝ) / k)) * δ)) (x y : V) :
    (G.dist x y : ℝ) ≤ 134 * t * (Real.log k / Real.log c) := by
  set f₀ : V → ℝ := fun u => G.dist x u with hf₀
  have h0 : ∀ u v, G.Adj u v → |f₀ u - f₀ v| ≤ 1 := by
    intro u v huv
    have h1 : (G.dist x v : ℝ) ≤ G.dist x u + 1 := by exact_mod_cast dist_adj_le hconn huv x
    have h2 : (G.dist x u : ℝ) ≤ G.dist x v + 1 := by exact_mod_cast dist_adj_le hconn huv.symm x
    rw [hf₀, abs_le]; constructor <;> simp only <;> linarith
  have hρ := coeff_le_rate hc hck hkt
  have hρ0 : 0 ≤ 1 / √((c : ℝ) - 1) + 7 * √((t : ℝ) / k) := by positivity
  have hsd := iterate_localSD hd hρ0 hcom hmove hcon h0 (steps c k) f₀ 0 le_rfl (by simp)
  set n := steps c k with hn
  set δ := (1 / √((c : ℝ) - 1) + 7 * √((t : ℝ) / k)) ^ n * (0 + n * t + 1) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hkR : (2 : ℝ) ^ 24 * t ^ 2 ≤ k := by exact_mod_cast hkt
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hk24 : (2 : ℝ) ^ 24 ≤ k := by nlinarith
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by norm_num) hk24
  have hδ1 : √k * δ ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (k : ℝ) ^ 4 * (26 * k ^ 2) := by
      refine mul_le_mul ((pow_le_pow_left₀ hρ0 hρ n).trans (rate_pow_steps hc hck)) ?_
        (by positivity) (by positivity)
      have h2 := steps_le hc hck
      have h3 : (t : ℝ) ≤ k := by nlinarith
      have h4 : (n : ℝ) * t ≤ 25 * k * k := mul_le_mul h2 h3 (by linarith) (by positivity)
      nlinarith
    have h2 : √(k : ℝ) ≤ k := by
      rw [Real.sqrt_le_iff]; exact ⟨hk0.le, by nlinarith⟩
    calc √k * δ ≤ k * (1 / (k : ℝ) ^ 4 * (26 * k ^ 2)) := mul_le_mul h2 h1 hδ0 hk0.le
      _ = 26 / k := by field_simp
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hk0 (by norm_num)]; linarith
  have h2 : ∀ u v z, G.Adj u v → G.Adj v z → |T^[n] f₀ u - T^[n] f₀ z| ≤ 1 := by
    intro u v z huv hvz
    have h3 := abs_sub_walk_le hd hk hδ0 hsd huv.symm
    have h4 := abs_sub_walk_le hd hk hδ0 hsd hvz
    rw [abs_sub_comm] at h4
    have := abs_sub_le (T^[n] f₀ u) (walk G (T^[n] f₀) v) (T^[n] f₀ z)
    linarith
  exact (dist_le_of_near hconn h2 (iterate_moves hT h0 n) y).trans (steps_bound ht hc hck)

end ChenDiameterConjecture
