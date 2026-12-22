import Conjectures.WeetmanLocalFinite.Growth
import Mathlib.Algebra.Order.Chebyshev

/-!
# Positive curvature bounds the diameter

A pointwise inequality of Bakry–Émery type with a positive constant forces a connected graph of
bounded degree to be finite. This is the Bonnet–Myers theorem for graphs, without its numerical
diameter bound. The proof replaces the heat semigroup by finitely many small averaging steps
`f ↦ f + ε L f`.
-/

open Finset

noncomputable section

namespace WeetmanLocalFinite

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- The unnormalised graph Laplacian. -/
def lap (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ G.neighborFinset x, (f y - f x)

/-- The sum of squared differences along the edges at `x`. -/
def energy (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ G.neighborFinset x, (f y - f x) ^ 2

/-- Four times the iterated carré du champ `Γ₂` at `x`. -/
def curv (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ G.neighborFinset x, (energy G f y - energy G f x)
    - 2 * ∑ y ∈ G.neighborFinset x, (f y - f x) * (lap G f y - lap G f x)

theorem energy_nonneg (f : V → ℝ) (x : V) : 0 ≤ energy G f x := sum_nonneg fun _ _ => sq_nonneg _

theorem lap_sq_le {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) (f : V → ℝ) (x : V) :
    lap G f x ^ 2 ≤ v * energy G f x := by
  have := sq_sum_le_card_mul_sum_sq (s := G.neighborFinset x) (f := fun y => f y - f x)
  rwa [hdeg] at this

/-- One averaging step contracts a uniform bound for the energy. -/
theorem energy_step {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) {κ ε M : ℝ}
    (hκ : ∀ f x, κ * energy G f x ≤ curv G f x) (hε : 0 ≤ ε) (hε1 : ε * (κ + v) ≤ 1)
    (hε2 : 8 * v ^ 2 * ε ≤ κ) {f : V → ℝ} (hM : ∀ x, energy G f x ≤ M) (x : V) :
    energy G (fun y => f y + ε * lap G f y) x ≤ (1 - ε * κ / 2) * M := by
  have hM0 : 0 ≤ M := (energy_nonneg f x).trans (hM x)
  have hlap : ∀ y, lap G f y ^ 2 ≤ v * M := fun y =>
    (lap_sq_le hdeg f y).trans (mul_le_mul_of_nonneg_left (hM y) (Nat.cast_nonneg _))
  have h1 : energy G (fun y => f y + ε * lap G f y) x
      = energy G f x + ε * (2 * ∑ y ∈ G.neighborFinset x, (f y - f x) * (lap G f y - lap G f x))
        + ε ^ 2 * energy G (lap G f) x := by
    simp only [energy]
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  have h2 : energy G (lap G f) x ≤ 4 * v ^ 2 * M := by
    calc energy G (lap G f) x ≤ ∑ _y ∈ G.neighborFinset x, 4 * (v * M) :=
          sum_le_sum fun y _ => by
            nlinarith [hlap y, hlap x, sq_nonneg (lap G f y + lap G f x)]
      _ = _ := by rw [sum_const, hdeg, nsmul_eq_mul]; ring
  have h3 := hκ f x
  have h4 : ∑ y ∈ G.neighborFinset x, (energy G f y - energy G f x)
      ≤ v * M - v * energy G f x := by
    rw [sum_sub_distrib, sum_const, hdeg, nsmul_eq_mul]
    have := sum_le_sum fun y (_ : y ∈ G.neighborFinset x) => hM y
    rw [sum_const, hdeg, nsmul_eq_mul] at this
    linarith
  rw [curv] at h3
  rw [h1]
  have h5 : ε * (2 * ∑ y ∈ G.neighborFinset x, (f y - f x) * (lap G f y - lap G f x))
      ≤ ε * (v * M - v * energy G f x - κ * energy G f x) :=
    mul_le_mul_of_nonneg_left (by linarith) hε
  have h6 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)
  have h7 := mul_le_mul_of_nonneg_left (hM x) (sub_nonneg.2 hε1)
  have h8 := mul_le_mul_of_nonneg_right hε2 (mul_nonneg hε hM0)
  nlinarith

/-- **Finiteness from positive curvature.** -/
theorem finite_of_curv {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) (hc : G.Connected)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : ∀ f x, κ * energy G f x ≤ curv G f x) : Finite V := by
  obtain ⟨o⟩ := hc.nonempty
  set ε : ℝ := κ / (8 * v ^ 2 + κ * (κ + v)) with hε
  have hden : 0 < 8 * (v : ℝ) ^ 2 + κ * (κ + v) := by positivity
  have hε0 : 0 < ε := by positivity
  have hε1 : ε * (κ + v) ≤ 1 := by
    rw [hε, div_mul_eq_mul_div, div_le_one hden]; nlinarith [sq_nonneg (v : ℝ)]
  have hε2 : 8 * (v : ℝ) ^ 2 * ε ≤ κ := by
    rw [hε, ← mul_div_assoc, div_le_iff₀ hden]
    nlinarith [mul_pos hκ0 (by positivity : 0 < κ * (κ + v))]
  set r : ℝ := 1 - ε * κ / 2 with hr
  have hr1 : r < 1 := by rw [hr]; linarith [mul_pos hε0 hκ0]
  have hr0 : 0 ≤ r := by
    rw [hr]; nlinarith [mul_nonneg hε0.le (Nat.cast_nonneg v : (0 : ℝ) ≤ v), mul_pos hε0 hκ0]
  let F : ℕ → V → ℝ := fun n =>
    n.rec (fun x => (G.dist o x : ℝ)) fun _ f y => f y + ε * lap G f y
  have hFs : ∀ n x, F (n + 1) x = F n x + ε * lap G (F n) x := fun _ _ => rfl
  have h0 : ∀ x, energy G (F 0) x ≤ v := by
    intro x
    calc energy G (F 0) x ≤ ∑ _y ∈ G.neighborFinset x, (1 : ℝ) := by
          refine sum_le_sum fun y hy => ?_
          rw [SimpleGraph.mem_neighborFinset] at hy
          have e1 : (G.dist o y : ℝ) ≤ G.dist o x + 1 := by exact_mod_cast dist_le_succ hc o hy
          have e2 : (G.dist o x : ℝ) ≤ G.dist o y + 1 := by
            exact_mod_cast dist_le_succ hc o hy.symm
          change ((G.dist o y : ℝ) - G.dist o x) ^ 2 ≤ 1
          rw [sq_le_one_iff_abs_le_one, abs_le]
          constructor <;> linarith
      _ = v := by simp [hdeg]
  have hE : ∀ n x, energy G (F n) x ≤ r ^ n * v := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      intro x
      have := energy_step hdeg hκ hε0.le hε1 hε2 ih x
      rw [pow_succ']
      calc _ ≤ _ := this
        _ = _ := by rw [hr]; ring
  set s := Real.sqrt r with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = r := Real.sq_sqrt hr0
  have hs1 : s < 1 := by
    rw [hs, Real.sqrt_lt' one_pos]; simpa using hr1
  set C : ℝ := ε * v / (1 - s) with hC
  have hC0 : 0 ≤ C := div_nonneg (by positivity) (by linarith)
  have hstep : ∀ n x, |ε * lap G (F n) x| ≤ ε * v * s ^ n := by
    intro n x
    rw [abs_mul, abs_of_pos hε0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε0.le
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc lap G (F n) x ^ 2 ≤ v * energy G (F n) x := lap_sq_le hdeg _ _
      _ ≤ v * (r ^ n * v) := mul_le_mul_of_nonneg_left (hE n x) (by positivity)
      _ = (v * s ^ n) ^ 2 := by rw [← hs2]; ring
  have hdiff : ∀ n x, |F n x - F 0 x| ≤ C * (1 - s ^ n) := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      have e1 : F (n + 1) x - F 0 x = (F n x - F 0 x) + ε * lap G (F n) x := by rw [hFs]; ring
      rw [e1]
      refine (abs_add_le _ _).trans ((add_le_add ih (hstep n x)).trans (le_of_eq ?_))
      have : ε * v = C * (1 - s) := by rw [hC]; field_simp [(by linarith : (1 - s) ≠ 0)]
      rw [this, pow_succ]; ring
  have hadj : ∀ n x y, G.Adj x y → |F n y - F n x| ≤ s ^ n * v := by
    intro n x y hxy
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have hv1 : (1 : ℝ) ≤ v := by
      rw [← hdeg x]
      exact_mod_cast card_pos.2 ⟨y, by simpa using hxy⟩
    calc (F n y - F n x) ^ 2 ≤ energy G (F n) x :=
          single_le_sum (f := fun y => (F n y - F n x) ^ 2) (fun _ _ => sq_nonneg _)
            (by simpa using hxy)
      _ ≤ r ^ n * v := hE n x
      _ ≤ r ^ n * v ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = (s ^ n * v) ^ 2 := by rw [← hs2]; ring
  have hwalk : ∀ n x y (p : G.Walk x y), |F n y - F n x| ≤ p.length * (s ^ n * v) := by
    intro n x y p
    induction p with
    | nil => simp
    | @cons a b c h p ih =>
      rw [SimpleGraph.Walk.length_cons]; push_cast
      have := hadj n a b h
      have e : F n c - F n a = (F n c - F n b) + (F n b - F n a) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      linarith
  have hbound : ∀ x, (G.dist o x : ℝ) ≤ 2 * C := by
    intro x
    obtain ⟨p⟩ := hc.preconnected o x
    have hlim : Filter.Tendsto (fun n => 2 * C + p.length * (s ^ n * v)) Filter.atTop
        (nhds (2 * C + p.length * (0 * v))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).mul_const _).const_mul _ |>.const_add _
    rw [zero_mul, mul_zero, add_zero] at hlim
    refine ge_of_tendsto' hlim fun n => ?_
    have h1 := abs_le.1 (hdiff n x)
    have h2 := abs_le.1 (hdiff n o)
    have h3 := abs_le.1 (hwalk n o x p)
    have h4 : 0 ≤ C * s ^ n := by positivity
    have h5 : F 0 x = G.dist o x := rfl
    have h6 : F 0 o = 0 := by change (G.dist o o : ℝ) = 0; simp
    rw [h5] at h1; rw [h6] at h2
    linarith [h1.1, h2.2, h3.2]
  refine Set.finite_univ_iff.1 ((finite_ball hc o ⌈2 * C⌉₊).subset fun x _ => ?_)
  change G.dist o x ≤ ⌈2 * C⌉₊
  exact_mod_cast (hbound x).trans (Nat.le_ceil _)

end WeetmanLocalFinite
