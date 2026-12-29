import Conjectures.ChenDiameterConjecture.Branches
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The variance estimate on a regular graph

`walk` is the simple random-walk operator `P`. `LocalSD G f δ` says that at every vertex the
variance of `f` over a uniform neighbour is at most `δ²`. The main result is the estimate (7) of
the written proof: ball averages contract the local standard deviation up to an error that involves
at most `t` further walk steps.
-/

namespace ChenDiameterConjecture

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- The simple random-walk operator. -/
noncomputable def walk (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) : ℝ :=
  (∑ y ∈ G.neighborFinset x, f y) / G.degree x

/-- The variance `P(f²) - (Pf)²` over the neighbours of a vertex. -/
noncomputable def localVar (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) : ℝ :=
  walk G (fun y => f y ^ 2) x - walk G f x ^ 2

/-- Every local variance is at most `δ²`. -/
def LocalSD (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (δ : ℝ) : Prop :=
  ∀ x, localVar G f x ≤ δ ^ 2

theorem sum_eq_walk {x : V} (hd : 0 < G.degree x) (f : V → ℝ) :
    ∑ y ∈ G.neighborFinset x, f y = G.degree x * walk G f x := by
  have : (0 : ℝ) < G.degree x := by exact_mod_cast hd
  rw [walk]; field_simp

theorem sum_sq_sub {x : V} (hd : 0 < G.degree x) (f : V → ℝ) (m : ℝ) :
    ∑ y ∈ G.neighborFinset x, (f y - m) ^ 2 =
      G.degree x * (localVar G f x + (walk G f x - m) ^ 2) := by
  have e : ∀ y, (f y - m) ^ 2 = f y ^ 2 - 2 * m * f y + m ^ 2 := by intros; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    card_neighborFinset_eq_degree]
  rw [sum_eq_walk hd, sum_eq_walk hd, localVar]
  ring

theorem LocalSD.sum_le {f : V → ℝ} {δ : ℝ} (h : LocalSD G f δ) {x : V} (hd : 0 < G.degree x) :
    ∑ y ∈ G.neighborFinset x, (f y - walk G f x) ^ 2 ≤ G.degree x * δ ^ 2 := by
  rw [sum_sq_sub hd, sub_self]
  have := h x
  have h2 : (0 : ℝ) ≤ G.degree x := Nat.cast_nonneg _
  nlinarith

theorem localVar_le_of_sum {f : V → ℝ} {δ m : ℝ} {x : V} (hd : 0 < G.degree x)
    (h : ∑ y ∈ G.neighborFinset x, (f y - m) ^ 2 ≤ G.degree x * δ ^ 2) :
    localVar G f x ≤ δ ^ 2 := by
  rw [sum_sq_sub hd] at h
  have h2 : (0 : ℝ) < G.degree x := by exact_mod_cast hd
  have := le_of_mul_le_mul_left h h2
  nlinarith [sq_nonneg (walk G f x - m)]

/-- To bound the local variance of `F` it is enough to test against vectors of sum zero. -/
theorem localVar_le_of_test {F : V → ℝ} {δ : ℝ} {x : V} (hd : 0 < G.degree x) (hδ : 0 ≤ δ)
    (h : ∀ h : V → ℝ, ∑ y ∈ G.neighborFinset x, h y = 0 →
      ∑ y ∈ G.neighborFinset x, h y * F y ≤
        √(∑ y ∈ G.neighborFinset x, h y ^ 2) * (√(G.degree x) * δ)) :
    localVar G F x ≤ δ ^ 2 := by
  apply localVar_le_of_sum (m := walk G F x) hd
  have h0 : ∑ y ∈ G.neighborFinset x, (F y - walk G F x) = 0 := by
    rw [sum_sub_distrib, sum_eq_walk hd, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
    ring
  have h1 := h (fun y => F y - walk G F x) h0
  have h2 : ∑ y ∈ G.neighborFinset x, (F y - walk G F x) * F y =
      ∑ y ∈ G.neighborFinset x, (F y - walk G F x) ^ 2 := by
    have : ∀ y, (F y - walk G F x) ^ 2 =
        (F y - walk G F x) * F y - walk G F x * (F y - walk G F x) := by intros; ring
    simp only [this]
    rw [sum_sub_distrib, ← mul_sum, h0]; ring
  rw [h2] at h1
  set E := ∑ y ∈ G.neighborFinset x, (F y - walk G F x) ^ 2
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have h3 := Real.sq_sqrt hE
  have h4 : √E ≤ √(G.degree x) * δ := by
    rcases (Real.sqrt_nonneg E).eq_or_lt with h5 | h5
    · rw [← h5]; positivity
    · refine le_of_mul_le_mul_left ?_ h5
      rw [← pow_two, h3]; exact h1
  have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg E) h4 2
  rw [h3, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h5
  exact h5

theorem walk_mono {f g : V → ℝ} (h : ∀ x, f x ≤ g x) (x : V) : walk G f x ≤ walk G g x :=
  div_le_div_of_nonneg_right (sum_le_sum fun y _ => h y) (Nat.cast_nonneg _)

theorem walk_add_const (hd : ∀ x, 0 < G.degree x) (f : V → ℝ) (m : ℝ) (x : V) :
    walk G (fun y => f y + m) x = walk G f x + m := by
  have : (0 : ℝ) < G.degree x := by exact_mod_cast hd x
  rw [walk, walk, sum_add_distrib, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
  field_simp

theorem iter_mono {f g : V → ℝ} (h : ∀ x, f x ≤ g x) (n : ℕ) (x : V) :
    (walk G)^[n] f x ≤ (walk G)^[n] g x := by
  induction n generalizing f g with
  | zero => exact h x
  | succ n ih => exact ih (walk_mono h)

theorem iter_add_const (hd : ∀ x, 0 < G.degree x) (f : V → ℝ) (m : ℝ) (n : ℕ) (x : V) :
    (walk G)^[n] (fun y => f y + m) x = (walk G)^[n] f x + m := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    exact congrArg (fun F => (walk G)^[n] F x) (funext fun y => walk_add_const hd f m y)

/-- The variance of `f` at the end of an `n`-step walk is at most the sum of the local
variances. -/
theorem walk_variance (hd : ∀ x, 0 < G.degree x) {δ : ℝ} (n : ℕ) (f : V → ℝ)
    (h : ∀ i < n, LocalSD G ((walk G)^[i] f) δ) (x : V) :
    (walk G)^[n] (fun y => f y ^ 2) x ≤ (walk G)^[n] f x ^ 2 + n * δ ^ 2 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : ∀ y, walk G (fun y => f y ^ 2) y ≤ walk G f y ^ 2 + δ ^ 2 := by
      intro y
      have := h 0 (by omega) y
      rw [Function.iterate_zero, id, localVar] at this
      linarith
    refine (iter_mono h1 n x).trans ?_
    rw [iter_add_const hd]
    have h2 := ih (walk G f) (fun i hi => by
      have := h (i + 1) (by omega); rwa [Function.iterate_succ_apply] at this)
    push_cast; linarith

/-- Cauchy–Schwarz over a dependent pair of indices. -/
theorem sum_sum_mul_sq_le (s : Finset V) (r : V → Finset V) (w z : V → V → ℝ) :
    (∑ u ∈ s, ∑ v ∈ r u, w u v * z u v) ^ 2 ≤
      (∑ u ∈ s, ∑ v ∈ r u, w u v ^ 2) * ∑ u ∈ s, ∑ v ∈ r u, z u v ^ 2 := by
  rw [sum_sigma', sum_sigma', sum_sigma']
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- The numerical step for the centred part of (7). -/
theorem scalar_centred {b c k β E δ : ℝ} (hc : 2 ≤ c) (hk : 2 ≤ k) (hE : 0 ≤ E) (hβ : 0 ≤ β)
    (hb : k * β ≤ b) :
    (c - 1) * (k - 1) * (β * E) * (k * β * (k * δ ^ 2)) ≤
      (b * (c - 1) * (√E * (√k * (1 / √(c - 1) * δ)))) ^ 2 := by
  have h3 : (b * (c - 1) * (√E * (√k * (1 / √(c - 1) * δ)))) ^ 2 =
      b ^ 2 * (c - 1) * E * k * δ ^ 2 := by
    have h4 : 0 < c - 1 := by linarith
    simp only [mul_pow, div_pow, Real.sq_sqrt hE, Real.sq_sqrt h4.le,
      Real.sq_sqrt (by linarith : 0 ≤ k)]
    field_simp
  rw [h3]
  have h5 : (k - 1) * k * β ^ 2 ≤ b ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hb 2
    nlinarith [mul_nonneg (by linarith : 0 ≤ k) (sq_nonneg β)]
  have h6 : 0 ≤ (c - 1) * E * k * δ ^ 2 := by
    have : 0 ≤ c - 1 := by linarith
    positivity
  calc _ = (k - 1) * k * β ^ 2 * ((c - 1) * E * k * δ ^ 2) := by ring
    _ ≤ b ^ 2 * ((c - 1) * E * k * δ ^ 2) := mul_le_mul_of_nonneg_right h5 h6
    _ = _ := by ring

/-- The numerical step for the row sums in (7). -/
theorem scalar_row {b c k β E δ t : ℝ} (hk : 2 ≤ k) (ht : 0 ≤ t) (hE : 0 ≤ E) (hβ : 0 ≤ β)
    (hb : k * β ≤ b) :
    ((c - 1) * (1 + √(k - 1))) ^ 2 * (β * E) * (k * β * (12 * t * δ ^ 2)) ≤
      (b * (c - 1) * (√E * (√k * (7 * √(t / k) * δ)))) ^ 2 := by
  have h3 : (b * (c - 1) * (√E * (√k * (7 * √(t / k) * δ)))) ^ 2 =
      49 * b ^ 2 * (c - 1) ^ 2 * E * t * δ ^ 2 := by
    have hk0 : 0 < k := by linarith
    simp only [mul_pow, Real.sq_sqrt hE, Real.sq_sqrt hk0.le, Real.sq_sqrt (div_nonneg ht hk0.le)]
    field_simp; ring
  rw [h3]
  have h4 : (1 + √(k - 1)) ^ 2 ≤ 2 * k := by
    have := Real.sq_sqrt (by linarith : 0 ≤ k - 1)
    nlinarith [sq_nonneg (√(k - 1) - 1)]
  have h5 : (1 + √(k - 1)) ^ 2 * (12 * k * β ^ 2) ≤ 49 * b ^ 2 := by
    have h6 := pow_le_pow_left₀ (by positivity) hb 2
    have h7 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 12 * k * β ^ 2)
    nlinarith [sq_nonneg (k * β)]
  calc _ = (1 + √(k - 1)) ^ 2 * (12 * k * β ^ 2) * ((c - 1) ^ 2 * E * t * δ ^ 2) := by ring
    _ ≤ 49 * b ^ 2 * ((c - 1) ^ 2 * E * t * δ ^ 2) := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = _ := by ring

namespace Core

variable {t c a : ℕ} (C : Core G t c a)
include C

/-- The walk gives weight at least `k^{-i}` to every vertex of the sphere of radius `i`. -/
theorem sum_sph_le {k : ℕ} (hk : 0 < k) (hr : ∀ v, G.degree v = k) (i : ℕ) {F : V → ℝ}
    (hF : ∀ x, 0 ≤ F x) (x : V) :
    ∑ u ∈ sph G x i, F u ≤ (k : ℝ) ^ i * (walk G)^[i] F x := by
  have hcn := C.connected
  induction i generalizing x with
  | zero =>
    have : sph G x 0 = {x} := by
      ext u; rw [mem_sph hcn, hcn.dist_eq_zero_iff, mem_singleton, eq_comm]
    rw [this]; simp
  | succ i ih =>
    have h1 : ∑ u ∈ sph G x (i + 1), F u ≤
        ∑ u ∈ sph G x (i + 1), ∑ _y ∈ G.neighborFinset x with G.dist _y u = i, F u := by
      refine sum_le_sum fun u hu => ?_
      rw [mem_sph hcn, dist_comm] at hu
      obtain ⟨p, hp, hpd⟩ := exists_parent hcn (x := u) (u := x) (by omega)
      rw [dist_comm] at hpd
      refine single_le_sum (f := fun _ => F u) (fun _ _ => hF u) (a := p) ?_
      rw [mem_filter, mem_neighborFinset]
      exact ⟨hp, by omega⟩
    have h2 : ∑ u ∈ sph G x (i + 1), ∑ _y ∈ G.neighborFinset x with G.dist _y u = i, F u =
        ∑ y ∈ G.neighborFinset x, ∑ u ∈ sph G x (i + 1) with G.dist y u = i, F u := by
      refine sum_comm' fun u y => ?_
      simp only [mem_filter]; tauto
    have h3 : ∑ y ∈ G.neighborFinset x, ∑ u ∈ sph G x (i + 1) with G.dist y u = i, F u ≤
        ∑ y ∈ G.neighborFinset x, (k : ℝ) ^ i * (walk G)^[i] F y := by
      refine sum_le_sum fun y _ => ?_
      refine (sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => hF u).trans (ih y)
      rw [mem_filter] at hu
      exact (mem_sph hcn).mpr hu.2
    refine h1.trans (h2.le.trans (h3.trans (le_of_eq ?_)))
    rw [← mul_sum, sum_eq_walk (by rw [hr]; exact hk), hr, Function.iterate_succ_apply', pow_succ]
    ring

omit C in
theorem sphereSize_regular (k : ℕ) (i : ℕ) : sphereSize k k (i + 1) = k * (k - 1) ^ i := by
  induction i with
  | zero => simp [sphereSize]
  | succ i ih => rw [sphereSize, ih, ite_self, pow_succ, mul_assoc]

omit C in
theorem _root_.ChenDiameterConjecture.sameDegree_of_regular {k : ℕ} (hr : ∀ v, G.degree v = k) : SameDegreeAtTwo G := by
  intro u _ w _ _; rw [hr, hr]

theorem card_sph_regular {k : ℕ} (hr : ∀ v, G.degree v = k) (hk : 0 < k) (x : V) :
    #(sph G x t) = k * (k - 1) ^ (t - 1) := by
  have ht := C.pos
  obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_neighborFinset_eq_degree, hr]; exact hk :
    0 < #(G.neighborFinset x))
  rw [mem_neighborFinset] at hy
  rw [C.card_sph (sameDegree_of_regular hr) hy le_rfl, hr, hr]
  conv_lhs => rw [show t = t - 1 + 1 by omega]
  exact sphereSize_regular _ _

omit C in
/-- A walk of length `t` avoids backtracking with probability at least `1/3` if `k ≥ t+1`. -/
theorem pow_le_three {k t : ℕ} (ht : 1 ≤ t) (hk : t + 1 ≤ k) :
    (k : ℝ) ^ t ≤ 3 * (k * ((k : ℝ) - 1) ^ (t - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  have hr : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have h1 : (k : ℝ) ≤ ((k : ℝ) - 1) * Real.exp (1 / ((k : ℝ) - 1)) := by
    have := Real.add_one_le_exp (1 / ((k : ℝ) - 1))
    calc (k : ℝ) = ((k : ℝ) - 1) * (1 / ((k : ℝ) - 1) + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hr.le
  have h2 : (k : ℝ) ^ n ≤ ((k : ℝ) - 1) ^ n * 3 := by
    refine (pow_le_pow_left₀ hk0.le h1 n).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr.le n)
    have h3 : (n : ℝ) * (1 / ((k : ℝ) - 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one hr]
      have : ((n + 1 + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      push_cast at this; linarith
    have := Real.exp_one_lt_d9
    linarith [Real.exp_le_exp.mpr h3]
  rw [pow_succ, Nat.add_sub_cancel]
  nlinarith

/-- For the uniform law on the sphere, the variance of `Pf - f` is at most `12tδ²`. -/
theorem sphere_variance {k : ℕ} (hr : ∀ v, G.degree v = k) (hk : t + 1 ≤ k) {f : V → ℝ} {δ : ℝ}
    (h : ∀ i ≤ t, LocalSD G ((walk G)^[i] f) δ) (x : V) :
    ∃ μ : ℝ, ∑ u ∈ sph G x t, (walk G f u - f u - μ) ^ 2 ≤ #(sph G x t) * (12 * t * δ ^ 2) := by
  have ht := C.pos
  have hd : ∀ x, 0 < G.degree x := fun x => by rw [hr]; omega
  have key : ∀ ψ : V → ℝ, (∀ i < t, LocalSD G ((walk G)^[i] ψ) δ) →
      ∑ u ∈ sph G x t, (ψ u - (walk G)^[t] ψ x) ^ 2 ≤ 3 * #(sph G x t) * (t * δ ^ 2) := by
    intro ψ hψ
    set μ := (walk G)^[t] ψ x with hμ
    have shift : ∀ i, (walk G)^[i] (fun u => ψ u - μ) = fun u => (walk G)^[i] ψ u - μ := by
      intro i; funext u
      simpa only [sub_eq_add_neg] using iter_add_const hd ψ (-μ) i u
    have hsd : ∀ i < t, LocalSD G ((walk G)^[i] fun u => ψ u - μ) δ := by
      intro i hi u
      rw [shift]
      refine localVar_le_of_sum (hd u) (m := walk G ((walk G)^[i] ψ) u - μ) ?_
      refine le_trans (le_of_eq ?_) ((hψ i hi).sum_le (hd u))
      exact sum_congr rfl fun _ _ => by ring
    have h1 := walk_variance hd t (fun u => ψ u - μ) hsd x
    simp only [shift] at h1
    rw [← hμ, sub_self] at h1
    have h2 := C.sum_sph_le (by omega) hr t (F := fun u => (ψ u - μ) ^ 2) (fun _ => sq_nonneg _) x
    have h3 := pow_le_three ht hk
    have h4 : (#(sph G x t) : ℝ) = k * ((k : ℝ) - 1) ^ (t - 1) := by
      rw [C.card_sph_regular hr (by omega) x]
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; rfl
    rw [← h4] at h3
    have h5 : 0 ≤ (t : ℝ) * δ ^ 2 := by positivity
    calc _ ≤ (k : ℝ) ^ t * ((walk G)^[t] (fun u => (ψ u - μ) ^ 2) x) := h2
      _ ≤ (k : ℝ) ^ t * (t * δ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 h5
  have h0 := key f fun i hi => h i hi.le
  have h1 := key (walk G f) fun i hi => by
    have := h (i + 1) hi; rwa [Function.iterate_succ_apply] at this
  refine ⟨(walk G)^[t] (walk G f) x - (walk G)^[t] f x, ?_⟩
  calc _ ≤ ∑ u ∈ sph G x t, (2 * (walk G f u - (walk G)^[t] (walk G f) x) ^ 2 +
        2 * (f u - (walk G)^[t] f x) ^ 2) := by
        refine sum_le_sum fun u _ => ?_
        nlinarith [sq_nonneg ((walk G f u - (walk G)^[t] (walk G f) x) +
          (f u - (walk G)^[t] f x))]
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linarith

/-! ### The norms in (3), (5) and (6) on a regular graph -/

section Norms

variable {k : ℕ} (hr : ∀ v, G.degree v = k) (ht2 : 2 ≤ t) (hc2 : 2 ≤ c) (hck : c ≤ k)
  (hac : a ≤ c) {h : V → ℝ} {x : V} (h0 : ∑ y ∈ G.neighborFinset x, h y = 0)
include hr ht2 hc2 hck h0

/-- The first identity in (2). -/
theorem inner_regular :
    ∑ u ∈ sph G x t, firstBranch G t x h u * shell G t x h u =
      -(a / ((k : ℝ) - 1)) * ∑ u ∈ sph G x t, firstBranch G t x h u ^ 2 := by
  have h1 := (C.sum_children ht2 h h0 (D := k) fun q _ => by rw [hr]).1
  have : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hc2.trans hck
    linarith
  field_simp
  linarith

/-- The identity in (3). -/
theorem norm_shell_regular :
    ∑ v ∈ sph G x t, shell G t x h v ^ 2 + ∑ v ∈ sph G x (t + 1), shell G t x h v ^ 2 =
      ((k : ℝ) - c + a * (c - a) / (k - 1)) * ∑ u ∈ sph G x t, firstBranch G t x h u ^ 2 := by
  rw [C.norm_shell h h0 (D := k) fun u _ => by rw [hr], C.inner_regular hr ht2 hc2 hck h0]
  ring

/-- The inequality in (3). -/
theorem norm_shell_le :
    ∑ v ∈ sph G x t, shell G t x h v ^ 2 + ∑ v ∈ sph G x (t + 1), shell G t x h v ^ 2 ≤
      ((k : ℝ) - 1) * ∑ u ∈ sph G x t, firstBranch G t x h u ^ 2 := by
  rw [C.norm_shell_regular hr ht2 hc2 hck h0]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  have h1 : (2 : ℝ) ≤ c := by exact_mod_cast hc2
  have h2 : (c : ℝ) ≤ k := by exact_mod_cast hck
  have h3 : (a : ℝ) * (c - a) / (k - 1) ≤ c - 1 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg ((c : ℝ) - 2 * a), mul_nonneg (by linarith : (0 : ℝ) ≤ (c : ℝ) - 1)
      (by linarith : (0 : ℝ) ≤ (k : ℝ) - c)]
  linarith

include hac

/-- The inequality in (5). -/
theorem sum_sq_coeff_le :
    ∑ u ∈ sph G x t, ∑ v ∈ kids G t x u, (shell G t x h v - firstBranch G t x h u) ^ 2 ≤
      ((c : ℝ) - 1) * (k - 1) * ∑ u ∈ sph G x t, firstBranch G t x h u ^ 2 := by
  rw [C.sum_sq_coeff h (D := k) fun u _ => by rw [hr]]
  have h1 := C.norm_shell_le hr ht2 hc2 hck h0
  have h2 : (a : ℝ) ≤ c := by exact_mod_cast hac
  have h3 : (2 : ℝ) ≤ c := by exact_mod_cast hc2
  have h4 : (0 : ℝ) ≤ ∑ v ∈ sph G x t, shell G t x h v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ (c : ℝ) - 2),
    mul_nonneg h4 (by linarith : (0 : ℝ) ≤ (c : ℝ) - a)]

/-- The norm bound in (6). -/
theorem norm_row_sum_le :
    ∑ u ∈ sph G x t, (∑ v ∈ kids G t x u, (shell G t x h v - firstBranch G t x h u)) ^ 2 ≤
      (((c : ℝ) - 1) * (1 + √((k : ℝ) - 1))) ^ 2 *
        ∑ u ∈ sph G x t, firstBranch G t x h u ^ 2 := by
  have h2 : (a : ℝ) ≤ c := by exact_mod_cast hac
  have h3 : (2 : ℝ) ≤ c := by exact_mod_cast hc2
  have h3' : (c : ℝ) ≤ k := by exact_mod_cast hck
  set TT := ∑ u ∈ sph G x t, firstBranch G t x h u ^ 2 with hTT
  have hTT0 : 0 ≤ TT := sum_nonneg fun _ _ => sq_nonneg _
  set q := √((k : ℝ) - 1)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = (k : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have e : ∑ u ∈ sph G x t, (∑ v ∈ kids G t x u,
      (shell G t x h v - firstBranch G t x h u)) ^ 2 =
      ((c : ℝ) - 1) ^ 2 * TT + ((c : ℝ) - a) ^ 2 * ∑ v ∈ sph G x t, shell G t x h v ^ 2 +
        2 * ((c : ℝ) - 1) * (c - a) *
          ∑ u ∈ sph G x t, firstBranch G t x h u * shell G t x h u := by
    rw [hTT, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [C.row_sum h h0 ((mem_sph C.connected).mp hu)]; ring
  rw [e, C.inner_regular hr ht2 hc2 hck h0]
  have h7 : 0 ≤ (a : ℝ) / ((k : ℝ) - 1) * TT :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith)) hTT0
  have h8 : ((c : ℝ) - a) ^ 2 * ∑ v ∈ sph G x t, shell G t x h v ^ 2 ≤
      ((c : ℝ) - 1) ^ 2 * (q ^ 2 * TT) := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · have : ∑ v ∈ sph G x t, shell G t x h v ^ 2 = 0 := by
        refine sum_eq_zero fun v hv => ?_
        have : ({y ∈ G.neighborFinset x | G.dist y v = t} : Finset V) = ∅ := by
          rw [filter_eq_empty_iff]
          intro y hy h9
          have := C.a_pos_of ((mem_neighborFinset _ _ _).mp hy) ((mem_sph C.connected).mp hv) h9
          omega
        rw [shell, this]; simp
      rw [this]; simp; positivity
    · have h9 : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have h4 : (0 : ℝ) ≤ ∑ v ∈ sph G x (t + 1), shell G t x h v ^ 2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      have h5 := C.norm_shell_le hr ht2 hc2 hck h0
      rw [hq2]
      refine mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by linarith)
        (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have h9 : 0 ≤ ((c : ℝ) - 1) * (c - a) * (a / ((k : ℝ) - 1) * TT) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) h7
  have h10 : 0 ≤ ((c : ℝ) - 1) ^ 2 * (q * TT) := by positivity
  nlinarith

end Norms

section Contraction

variable {k : ℕ} (hr : ∀ v, G.degree v = k) (ht2 : 2 ≤ t) (hc2 : 2 ≤ c) (hck : c ≤ k)
include hr ht2 hc2 hck

/-- The row sums have total zero, as stated in (6). -/
theorem total_row_sum {h : V → ℝ} {x : V} (h0 : ∑ y ∈ G.neighborFinset x, h y = 0) :
    ∑ u ∈ sph G x t, ∑ v ∈ kids G t x u, (shell G t x h v - firstBranch G t x h u) = 0 := by
  have h1 := C.sum_firstBranch_eq_zero (sameDegree_of_regular hr) h h0
  have h2 := (C.sum_children ht2 h h0 (D := k) fun q _ => by rw [hr]).2
  have h3 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hc2.trans hck
    linarith
  rw [h1, mul_zero, mul_eq_zero] at h2
  rw [sum_congr rfl fun u hu => C.row_sum h h0 ((mem_sph C.connected).mp hu), sum_sub_distrib,
    ← mul_sum, ← mul_sum, h1, h2.resolve_left h3]
  ring

/-- **The variance estimate (7).** On a `k`-regular graph with `k ≥ t+1`, if the local standard
deviations of `f, Pf, …, P^t f` are at most `δ`, then that of the ball average is at most
`(1/√(c-1) + 7√(t/k)) δ`. -/
theorem localSD_ballAvg (hac : a ≤ c) (hk : t + 1 ≤ k) {f : V → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ i ≤ t, LocalSD G ((walk G)^[i] f) δ) :
    LocalSD G (ballAvg G t f) ((1 / √((c : ℝ) - 1) + 7 * √((t : ℝ) / k)) * δ) := by
  intro x
  have hcn := C.connected
  have hd : ∀ x, 0 < G.degree x := fun x => by rw [hr]; omega
  have hB := sameDegree_of_regular hr
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc2
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hc2.trans hck
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  refine localVar_le_of_test (hd x) (by positivity) fun h h0 => ?_
  obtain ⟨y₀, hy₀⟩ := card_pos.mp (by rw [card_neighborFinset_eq_degree]; exact hd x :
    0 < #(G.neighborFinset x))
  rw [mem_neighborFinset] at hy₀
  set E := ∑ y ∈ G.neighborFinset x, h y ^ 2 with hE
  have hE0 : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  set β := (#(branch G x y₀ t) : ℝ) with hβ
  have hβ0 : 0 ≤ β := Nat.cast_nonneg _
  have hm : (#(sph G x t) : ℝ) = k * β := by rw [C.card_sph_eq_branch hB hy₀, hr]
  set b := (#(ballSet G x t) : ℝ) with hb
  have hb0 : 0 < b := by rw [hb]; exact_mod_cast card_ballSet_pos hcn x t
  have hmb : k * β ≤ b := by
    rw [← hm, hb]
    exact_mod_cast card_le_card fun u hu => by
      rw [mem_sph hcn] at hu; rw [mem_ballSet hcn]; omega
  have hTT := C.norm_firstBranch_eq hB h hy₀
  rw [← hE, ← hβ] at hTT
  -- the left side in terms of ball sums
  have hS : b * ∑ y ∈ G.neighborFinset x, h y * ballAvg G t f y =
      ∑ y ∈ G.neighborFinset x, h y * (∑ u ∈ ballSet G y t, f u - ∑ u ∈ ballSet G x t, f u) := by
    have : ∑ y ∈ G.neighborFinset x, h y * (∑ u ∈ ballSet G y t, f u -
        ∑ u ∈ ballSet G x t, f u) = ∑ y ∈ G.neighborFinset x, h y * ∑ u ∈ ballSet G y t, f u := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, h0]; ring
    rw [this, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [ballAvg, C.card_ball_eq hc2 y x, ← hb]; field_simp
  have htr := C.transport_sum h f x
  rw [← hS] at htr
  obtain ⟨μ, hμ⟩ := C.sphere_variance hr hk hf x
  have hσ0 := C.total_row_sum hr ht2 hc2 hck h0
  -- split into a centred part and the row sums
  have hsplit : ∑ u ∈ sph G x t, ∑ v ∈ kids G t x u,
      (shell G t x h v - firstBranch G t x h u) * (f v - f u) =
      ∑ u ∈ sph G x t, ∑ v ∈ kids G t x u,
        (shell G t x h v - firstBranch G t x h u) * (f v - walk G f u) +
      ∑ u ∈ sph G x t, (∑ v ∈ kids G t x u, (shell G t x h v - firstBranch G t x h u)) *
        (walk G f u - f u - μ) := by
    have h1 : ∑ u ∈ sph G x t, (∑ v ∈ kids G t x u, (shell G t x h v - firstBranch G t x h u)) *
        (walk G f u - f u - μ) = ∑ u ∈ sph G x t,
          (∑ v ∈ kids G t x u, (shell G t x h v - firstBranch G t x h u)) *
          (walk G f u - f u) := by
      simp only [mul_sub _ _ μ, sum_sub_distrib, ← sum_mul] at hσ0 ⊢
      rw [hσ0]; ring
    rw [h1, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  -- the centred part
  have hA : (∑ u ∈ sph G x t, ∑ v ∈ kids G t x u,
      (shell G t x h v - firstBranch G t x h u) * (f v - walk G f u)) ≤
      b * (c - 1) * (√E * (√k * (1 / √((c : ℝ) - 1) * δ))) := by
    refine abs_le_of_sq_le_sq' ?_ (by
      have : (0 : ℝ) ≤ c - 1 := by linarith
      positivity) |>.2
    refine (sum_sum_mul_sq_le _ _ _ _).trans ?_
    have h1 := C.sum_sq_coeff_le hr ht2 hc2 hck hac h0
    rw [hTT] at h1
    have h2 : ∑ u ∈ sph G x t, ∑ v ∈ kids G t x u, (f v - walk G f u) ^ 2 ≤
        k * β * (k * δ ^ 2) := by
      rw [← hm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun u _ => ?_
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans ?_
      have := LocalSD.sum_le (hf 0 (by omega)) (hd u)
      rwa [hr] at this
    refine (mul_le_mul h1 h2 (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ?_).trans ?_
    · have h3 : (0 : ℝ) ≤ (c - 1) * (k - 1) := mul_nonneg (by linarith) (by linarith)
      positivity
    · exact scalar_centred hc' hk' hE0 hβ0 hmb
  -- the row sums
  have hR : (∑ u ∈ sph G x t, (∑ v ∈ kids G t x u,
      (shell G t x h v - firstBranch G t x h u)) * (walk G f u - f u - μ)) ≤
      b * (c - 1) * (√E * (√k * (7 * √((t : ℝ) / k) * δ))) := by
    refine abs_le_of_sq_le_sq' ?_ (by
      have : (0 : ℝ) ≤ c - 1 := by linarith
      positivity) |>.2
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have h1 := C.norm_row_sum_le hr ht2 hc2 hck hac h0
    rw [hTT] at h1
    rw [hm] at hμ
    refine (mul_le_mul h1 hμ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
    exact scalar_row hk' ht0 hE0 hβ0 hmb
  rw [hsplit] at htr
  have hfin : b * (c - 1) * ∑ y ∈ G.neighborFinset x, h y * ballAvg G t f y ≤
      b * (c - 1) * (√E * (√k * ((1 / √((c : ℝ) - 1) + 7 * √((t : ℝ) / k)) * δ))) := by
    calc _ = ((c : ℝ) - 1) * (b * ∑ y ∈ G.neighborFinset x, h y * ballAvg G t f y) := by ring
      _ ≤ _ := by rw [htr]; exact (add_le_add hA hR).trans (le_of_eq (by ring))
  rw [hr]
  exact le_of_mul_le_mul_left hfin (mul_pos hb0 (by linarith))

end Contraction

end Core

end ChenDiameterConjecture
