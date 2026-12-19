import Conjectures.CliqueFreePackingFlow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-!
# Iteration of the clique-free packing estimates

Fix a successful prefix of T steps. Track each surviving resource and each
rectangle of the final board along that same prefix. All bounds here are
finite consequences of (2), (3) and (4).
-/

namespace CliqueFreePacking.Iteration
open Finset Real
open scoped Classical
noncomputable section

variable {a Λ θ E k : ℝ} {T n : ℕ}

def survival (θ : ℝ) (n : ℕ) := (1 - θ) ^ n

theorem survival_sum (θ : ℝ) (n : ℕ) :
    ∑ t ∈ range n, θ * survival θ t = 1 - survival θ n := by
  induction n with
  | zero => simp [survival]
  | succ t ih =>
    rw [sum_range_succ, ih]
    simp only [survival, pow_succ]
    ring

/-- Sufficient finite thresholds for a successful prefix. -/
structure Parameters (a Λ θ E : ℝ) (T : ℕ) : Prop where
  a_nonneg : 0 ≤ a
  lambda_pos : 0 < Λ
  rate : 0 ≤ θ
  small : θ < 1
  error : 0 ≤ E
  drift : (1 + Λ/8) * E ≤ θ
  duration : T * E ≤ survival θ T / 100
  growth : 5 * exp a * T * θ ≤ Λ / 100

namespace Parameters

theorem survival_pos (h : Parameters a Λ θ E T) (t : ℕ) : 0 < survival θ t :=
  pow_pos (sub_pos.mpr h.small) _

theorem survival_le (h : Parameters a Λ θ E T) (t : ℕ) : survival θ t ≤ 1 :=
  pow_le_one₀ (sub_nonneg.mpr h.small.le) (sub_le_self _ h.rate)

theorem restrict (h : Parameters a Λ θ E T) (hn : n ≤ T) : Parameters a Λ θ E n := by
  refine {h with duration := ?_, growth := ?_}
  · have hp : survival θ T ≤ survival θ n :=
      pow_le_pow_of_le_one (sub_nonneg.mpr h.small.le) (sub_le_self _ h.rate) hn
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) h.error).trans
      (h.duration.trans (by linarith))
  · exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by positivity)) h.rate) h.growth

theorem total_error (h : Parameters a Λ θ E T) : (T : ℝ) * E ≤ 1/100 :=
  h.duration.trans (by linarith [h.survival_le T])

end Parameters

/-- One surviving resource, with the two inequalities of (2). -/
structure Resource (a Λ θ E : ℝ) (T : ℕ) (W F Y : ℕ → ℝ) : Prop where
  start : W 0 = 1
  initial : F 0 ≤ Λ / (1000 * exp a)
  nonneg : ∀ t ≤ T, 0 ≤ F t
  exposure : ∀ t < T, Y t ≤ F t
  step : ∀ t < T, W (t+1) ≤ W t + E ∧
    F (t+1) + (Λ/8) * (W t - W (t+1)) ≤
      F t + a * θ * survival θ t * Y t + 2 * θ * W t + E

private theorem accumulate {f : ℕ → ℝ} {e : ℝ}
    (step : ∀ t < n, f (t+1) ≤ f t + e) : f n ≤ f 0 + n * e := by
  induction n with
  | zero => simp
  | succ t ih =>
    have h := ih fun u hu => step u (Nat.lt_succ_of_lt hu)
    push_cast
    linarith [step t t.lt_succ_self]

variable {W F Y : ℕ → ℝ}

theorem Resource.upper (r : Resource a Λ θ E T W F Y) (hn : n ≤ T) :
    W n ≤ 1 + n * E := by
  rw [← r.start]
  exact accumulate (fun t ht => (r.step t (ht.trans_le hn)).1)

/-- Add a penalty for cumulative mass lost since the initial state. -/
def potential (Λ E : ℝ) (W F : ℕ → ℝ) (t : ℕ) : ℝ :=
  F t + Λ/8 * (1 + t*E - W t)

theorem potential_step (h : Parameters a Λ θ E T) (r : Resource a Λ θ E T W F Y)
    (hn : n < T) :
    potential Λ E W F (n+1) ≤
      (1 + a * θ * survival θ n) * potential Λ E W F n + 5 * θ := by
  have hu := r.upper hn.le
  have hw : W n ≤ 2 := by linarith [(h.restrict hn.le).total_error]
  have hL : Y n ≤ potential Λ E W F n :=
    (r.exposure n hn).trans (le_add_of_nonneg_right (mul_nonneg
      (div_nonneg h.lambda_pos.le (by norm_num)) (sub_nonneg.mpr hu)))
  have hY := mul_le_mul_of_nonneg_left hL
    (mul_nonneg (mul_nonneg h.a_nonneg h.rate) (h.survival_pos n).le)
  unfold potential at *
  push_cast
  linarith only [(r.step n hn).2, h.drift, hY, mul_le_mul_of_nonneg_left hw h.rate]

/-- Iterating the recurrence with 1+x ≤ exp x costs only exp a over the
whole prefix because its geometric budget is 1 − p_n. -/
theorem potential_bound (h : Parameters a Λ θ E T) (r : Resource a Λ θ E T W F Y)
    (hn : n ≤ T) :
    potential Λ E W F n ≤ exp (a * (1 - survival θ n)) *
      (Λ / (1000 * exp a) + 5 * n * θ) := by
  induction n with
  | zero => simpa [potential, survival, r.start] using r.initial
  | succ n ih =>
    have hl := Nat.lt_of_succ_le hn
    let x := a * θ * survival θ n
    let z := a * (1 - survival θ n)
    let B := Λ / (1000 * exp a) + 5 * n * θ
    have hx : 0 ≤ x := mul_nonneg (mul_nonneg h.a_nonneg h.rate) (h.survival_pos _).le
    have hz : 0 ≤ z := mul_nonneg h.a_nonneg (sub_nonneg.mpr (h.survival_le _))
    have hb : 0 ≤ B := add_nonneg (div_nonneg h.lambda_pos.le (by positivity))
      (mul_nonneg (by positivity) h.rate)
    have he : a * (1 - survival θ (n+1)) = x + z := by
      simp only [x, z, survival, pow_succ]
      ring
    calc
      _ ≤ (1+x) * potential Λ E W F n + 5 * θ := potential_step h r hl
      _ ≤ (1+x) * (exp z * B) + 5 * θ :=
        add_le_add_left (mul_le_mul_of_nonneg_left (ih hl.le) (by positivity)) _
      _ ≤ exp x * (exp z * B) + exp (x+z) * (5 * θ) := by
        refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) ?_
        · rw [add_comm]
          exact add_one_le_exp _
        exact le_mul_of_one_le_left (mul_nonneg (by norm_num) h.rate)
          (one_le_exp (add_nonneg hx hz))
      _ = _ := by
        rw [he, exp_add]
        unfold B
        push_cast
        ring

/-- Weight bounds throughout every successful prefix. -/
theorem resource_bounds (h : Parameters a Λ θ E T) (r : Resource a Λ θ E T W F Y)
    (hn : n ≤ T) :
    9/10 ≤ W n ∧ W n ≤ 1 + n * E ∧ potential Λ E W F n ≤ Λ/80 := by
  have he : exp (a * (1 - survival θ n)) ≤ exp a := exp_le_exp.mpr
    (mul_le_of_le_one_right h.a_nonneg (sub_le_self _ (h.survival_pos _).le))
  have hu : potential Λ E W F n ≤ Λ/80 := by
    refine (potential_bound h r hn).trans ?_
    refine (mul_le_mul_of_nonneg_right he (add_nonneg
      (div_nonneg h.lambda_pos.le (by positivity)) (mul_nonneg (by positivity) h.rate))).trans ?_
    have hcancel : exp a * (Λ / (1000 * exp a)) = Λ / 1000 := by
      field_simp
    rw [mul_add, hcancel]
    linarith [(h.restrict hn).growth, h.lambda_pos]
  refine ⟨?_, r.upper hn, hu⟩
  apply le_of_mul_le_mul_left _ h.lambda_pos
  unfold potential at hu
  linarith [r.nonneg n hn, mul_nonneg h.lambda_pos.le
    (mul_nonneg (Nat.cast_nonneg n) h.error)]

/-- Accumulating (3) controls the change of scale without any monotonicity
assumption on the successive normalized orders. -/
theorem order_error (f : ℕ → ℝ) (start : f 0 = 1)
    (step : ∀ t < T, |f (t+1) - f t| ≤ E) :
    |f T - 1| ≤ T * E := by
  have up := accumulate (f := f) (n := T) (e := E)
    (fun t ht => by linarith [(abs_le.mp (step t ht)).2])
  have low := accumulate (f := fun i => -f i) (n := T) (e := E)
    (fun t ht => by linarith [(abs_le.mp (step t ht)).1])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A surviving row or column of raw weight u. -/
def Supplied (a Λ θ E : ℝ) (T : ℕ) (u : ℝ) : Prop :=
  ∃ W F Y, Resource a Λ θ E T W F Y ∧ u = survival θ T * W T

/-- Size bounds for the final board of a prefix. -/
structure Scale (k m p : ℝ) : Prop where
  initial : 0 < k
  p_pos : 0 < p
  lower : (99/100) * (k*p) ≤ m
  upper : m ≤ (101/100) * (k*p)

namespace Scale
variable {m p : ℝ}

theorem pos (s : Scale k m p) : 0 < m :=
  lt_of_lt_of_le (mul_pos (by norm_num) (mul_pos s.initial s.p_pos)) s.lower

theorem of_steps (h : Parameters a Λ θ E T) (hk : 0 < k) (m : ℕ → ℝ)
    (start : m 0 = k)
    (steps : ∀ t < T, |m (t+1) / (k * survival θ (t+1)) - m t / (k * survival θ t)| ≤ E) :
    Scale k (m T) (survival θ T) := by
  have hp := h.survival_pos T
  have he := abs_le.mp (order_error (fun t => m t / (k * survival θ t))
    (by simp [start, survival, hk.ne']) steps)
  have lb : 99/100 ≤ m T / (k * survival θ T) := by linarith [h.total_error]
  have ub : m T / (k * survival θ T) ≤ 101/100 := by linarith [h.total_error]
  exact ⟨hk, hp, (le_div_iff₀ (mul_pos hk hp)).mp lb, (div_le_iff₀ (mul_pos hk hp)).mp ub⟩

theorem resource (h : Parameters a Λ θ E T) (s : Scale k m (survival θ T))
    {u : ℝ} (hu : Supplied a Λ θ E T u) :
    1 - 1/9 ≤ k / m * u ∧ k / m * u ≤ 2 := by
  obtain ⟨W,F,Y,r,rfl⟩ := hu
  obtain ⟨lo,hi,_⟩ := resource_bounds h r le_rfl
  have hp := mul_pos s.initial s.p_pos
  have hh : W T ≤ 101/100 := by linarith [h.total_error]
  rw [div_mul_eq_mul_div, le_div_iff₀ s.pos, div_le_iff₀ s.pos]
  constructor
  · linarith [s.upper, mul_le_mul_of_nonneg_left lo hp.le]
  · linarith [s.lower, mul_le_mul_of_nonneg_left hh hp.le]

theorem capacity (s : Scale k m p) {u v : ℝ} (hu : 0 ≤ u)
    (hv : (1-2*(1/9+1/72)) * v ≤ k / m * u) : v ≤ 2 * u / p := by
  have he : (4/3) * (k/m) ≤ 2/p := by
    rw [← mul_div_assoc, div_le_div_iff₀ s.pos s.p_pos]
    linarith [s.lower, mul_pos s.initial s.p_pos]
  rw [← div_mul_eq_mul_div]
  linarith [mul_le_mul_of_nonneg_right he hu]

end Scale

variable {I J : Type*} {R X : Finset I} {C Y' : Finset J}

/-- Accumulate (4) along the same sets of surviving rows and columns. -/
theorem rectangle_error (w : ℕ → I → J → ℝ)
    (start : ∀ i ∈ X, ∀ j ∈ Y', w 0 i j = 1/k)
    (step : ∀ t < T, mass (w (t+1)) X Y' ≤ mass (w t) X Y' +
      E * max (X.card : ℝ) Y'.card) :
    mass (w T) X Y' ≤ (X.card : ℝ)*Y'.card/k + T*E * max (X.card : ℝ) Y'.card := by
  have h0 : mass (w 0) X Y' = (X.card : ℝ)*Y'.card/k := by
    calc
      _ = ∑ _i ∈ X, ∑ _j ∈ Y', (1:ℝ)/k :=
        sum_congr rfl fun i hi => sum_congr rfl fun j hj => start i hi j hj
      _ = _ := by rw [sum_const, sum_const]; simp only [nsmul_eq_mul]; ring
  have h := accumulate (f := fun t => mass (w t) X Y') step
  rw [h0, ← mul_assoc] at h
  exact h

/-- Rescaling costs at most 1/72 times the longer side. -/
theorem scaled_rectangle (h : Parameters a Λ θ E T)
    (s : Scale k R.card (survival θ T)) (w : ℕ → I → J → ℝ)
    (start : ∀ i ∈ X, ∀ j ∈ Y', w 0 i j = 1/k)
    (step : ∀ t < T, mass (w (t+1)) X Y' ≤ mass (w t) X Y' +
      E * max (X.card : ℝ) Y'.card) :
    mass (fun i j => k / R.card * w T i j) X Y' ≤
      (X.card : ℝ)*Y'.card/R.card + 1/72 * max (X.card : ℝ) Y'.card := by
  have herr : k / R.card * (T * E) ≤ 1/72 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ s.pos]
    linarith [mul_le_mul_of_nonneg_left h.duration s.initial.le, s.lower,
      mul_pos s.initial s.p_pos]
  have hk := s.initial
  have hm := s.pos
  have he : k / R.card * ((X.card : ℝ)*Y'.card/k) = (X.card : ℝ)*Y'.card/R.card := by
    field_simp
  unfold mass
  simp_rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (rectangle_error w start step)
    (div_nonneg hk.le hm.le)).trans ?_
  rw [mul_add, he, ← mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_right herr (by positivity)) _

/-- At the end of any successful prefix, (2) on its surviving resources,
(3) on its orders and (4) on its surviving rectangles give the matrix
required for the next step and the lower bound (5) for completion. -/
theorem board_iteration (h : Parameters a Λ θ E T) (hk : 0 < k)
    (m : ℕ → ℝ) (w : ℕ → I → J → ℝ)
    (first : m 0 = k) (last : m T = R.card) (square : R.card = C.card)
    (orders : ∀ t < T, |m (t+1) / (k * survival θ (t+1)) - m t / (k * survival θ t)| ≤ E)
    (hw : ∀ i ∈ R, ∀ j ∈ C, 0 ≤ w T i j)
    (rows : ∀ i ∈ R, Supplied a Λ θ E T (∑ j ∈ C, w T i j))
    (cols : ∀ j ∈ C, Supplied a Λ θ E T (∑ i ∈ R, w T i j))
    (start : ∀ i ∈ R, ∀ j ∈ C, w 0 i j = 1/k)
    (step : ∀ X ⊆ R, ∀ Z ⊆ C, ∀ t < T, mass (w (t+1)) X Z ≤ mass (w t) X Z +
      E * max (X.card : ℝ) Z.card) :
    (∃ D : I → J → ℝ,
      (∀ i ∈ R, ∀ j ∈ C, 0 ≤ D i j ∧ D i j ≤ 2 * w T i j / survival θ T) ∧
      (∀ i ∈ R, ∑ j ∈ C, D i j = 1) ∧ (∀ j ∈ C, ∑ i ∈ R, D i j = 1)) ∧
    (∀ X ⊆ R, ∀ Z ⊆ C, R.card < X.card + Z.card →
      1/4 * min (X.card : ℝ) Z.card ≤ mass (fun i j => k / R.card * w T i j) X Z) := by
  have s := Scale.of_steps h hk m first orders
  rw [last] at s
  let u (i : I) (j : J) := k / R.card * w T i j
  have hu : ∀ i ∈ R, ∀ j ∈ C, 0 ≤ u i j :=
    fun i hi j hj => mul_nonneg (div_nonneg hk.le s.pos.le) (hw i hi j hj)
  have hr : ∀ i ∈ R, 1 - 1/9 ≤ ∑ j ∈ C, u i j := by
    intro i hi
    unfold u
    rw [← mul_sum]
    exact (s.resource h (rows i hi)).1
  have hc : ∀ j ∈ C, 1 - 1/9 ≤ ∑ i ∈ R, u i j := by
    intro j hj
    unfold u
    rw [← mul_sum]
    exact (s.resource h (cols j hj)).1
  have rect : ∀ X ⊆ R, ∀ Z ⊆ C, mass u X Z ≤
      (X.card : ℝ)*Z.card/R.card + 1/72 * max (X.card : ℝ) Z.card := by
    intro X hx Z hz
    exact scaled_rectangle h s w (fun i hi j hj => start i (hx hi) j (hz hj))
      (step X hx Z hz)
  constructor
  · obtain ⟨D,hd,h₁,h₂⟩ := fractional_matching (τ := 1/9) (ξ := 1/72)
      square (by norm_num) (by norm_num) hu hr hc rect
    exact ⟨D, fun i hi j hj => ⟨(hd i hi j hj).1,
      s.capacity (hw i hi j hj) (hd i hi j hj).2⟩, h₁, h₂⟩
  intro X hx Z hz big
  have hb := (rectangle_bounds u (τ := 1/9) (ξ := 1/72)
    square (by norm_num) (by norm_num) hr hc rect hx hz big).2
  refine le_trans ?_ hb
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end
end CliqueFreePacking.Iteration
