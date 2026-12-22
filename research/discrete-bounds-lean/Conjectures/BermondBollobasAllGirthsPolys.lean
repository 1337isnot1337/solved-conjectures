import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Walk polynomials and logarithmic energy

Monicity and degree, tree estimates, and inequalities for a truncated
logarithmic kernel. These are ingredients in the arbitrary-girth proof.
-/

namespace BermondBollobasAllGirthsPolys

open Polynomial Finset

/-! ## 1. Nonbacktracking walk polynomials (`TREES.md`) -/

/-- Monic integer polynomials counting nonbacktracking walks of length `j` on a `d`-regular graph:
`W₀ = 1`, `W₁ = X`, `W₂ = X² - d`, and `Wⱼ = X Wⱼ₋₁ - (d - 1) Wⱼ₋₂` for `j ≥ 3`. -/
noncomputable def walkPoly (d : ℕ) : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => X
  | 2 => X ^ 2 - C (d : ℤ)
  | j + 3 => X * walkPoly d (j + 2) - C ((d : ℤ) - 1) * walkPoly d (j + 1)

lemma walkPoly_monic_and_degree (d : ℕ) :
    ∀ j : ℕ, (walkPoly d j).Monic ∧ (walkPoly d j).natDegree = j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 =>
      simp [walkPoly]
    | 1 =>
      simp [walkPoly]
    | 2 =>
      have hdeg : (C (d : ℤ) : Polynomial ℤ).degree < (X ^ 2 : Polynomial ℤ).degree := by
        calc
          (C (d : ℤ) : Polynomial ℤ).degree ≤ 0 := degree_C_le
          _ < (2 : WithBot ℕ) := by decide
          _ = (X ^ 2 : Polynomial ℤ).degree := by simp
      refine ⟨(monic_X_pow 2).sub_of_left hdeg, ?_⟩
      rw [walkPoly, natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp
    | j + 3 =>
      have h2 := ih (j + 2) (by omega)
      have h1 := ih (j + 1) (by omega)
      have hmonic_left : (X * walkPoly d (j + 2)).Monic := monic_X.mul h2.1
      have hdeg_left : (X * walkPoly d (j + 2)).natDegree = j + 3 := by
        rw [natDegree_X_mul h2.1.ne_zero, h2.2]
      have hdeg_right :
          (C ((d : ℤ) - 1) * walkPoly d (j + 1)).natDegree ≤ j + 1 := by
        calc
          (C ((d : ℤ) - 1) * walkPoly d (j + 1)).natDegree
              ≤ (C ((d : ℤ) - 1)).natDegree + (walkPoly d (j + 1)).natDegree := natDegree_mul_le
          _ = j + 1 := by rw [natDegree_C, zero_add, h1.2]
      have hlt :
          (C ((d : ℤ) - 1) * walkPoly d (j + 1)).natDegree <
            (X * walkPoly d (j + 2)).natDegree := by omega
      have hdeg_lt :
          (C ((d : ℤ) - 1) * walkPoly d (j + 1)).degree <
            (X * walkPoly d (j + 2)).degree :=
        degree_lt_degree hlt
      refine ⟨?_, ?_⟩
      · simpa [walkPoly] using hmonic_left.sub_of_left hdeg_lt
      · rw [walkPoly, natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg_left]

lemma walkPoly_monic (d j : ℕ) : (walkPoly d j).Monic :=
  (walkPoly_monic_and_degree d j).1

lemma walkPoly_natDegree (d j : ℕ) : (walkPoly d j).natDegree = j :=
  (walkPoly_monic_and_degree d j).2

lemma walkPoly_ne_zero (d j : ℕ) : walkPoly d j ≠ 0 :=
  (walkPoly_monic d j).ne_zero

/-! ## 2. Regular-tree sphere counts, harmonic maximum principle, odd-diameter exclusion (`TREES.md`) -/

/-- Number of vertices at distance `j` from the root in an infinite `d`-regular tree. -/
def sphereCard (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => d * (d - 1) ^ j

lemma sphereCard_ge_mul_two_pow {d j : ℕ} (hd : 3 ≤ d) (hj : 1 ≤ j) :
    d * 2 ^ (j - 1) ≤ sphereCard d j := by
  cases j with
  | zero => omega
  | succ k =>
    simp only [sphereCard, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_left d (Nat.pow_le_pow_left (by omega) k)

/-- Uniform range bound (`TREES.md` §3): if `d ≥ 3` and `sphereCard d j ≤ M^2` for `j ≥ 1`,
then `j ≤ M^2`. -/
lemma range_bound_of_sphereCard_le {d j M : ℕ} (hd : 3 ≤ d) (hj : 1 ≤ j)
    (h : sphereCard d j ≤ M ^ 2) : j ≤ M ^ 2 := by
  have h1 : d * 2 ^ (j - 1) ≤ M ^ 2 := le_trans (sphereCard_ge_mul_two_pow hd hj) h
  have h2 : j ≤ 2 ^ (j - 1) + 1 := by
    cases j with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hk : k < 2 ^ k := Nat.lt_two_pow_self
      omega
  have h3 : 2 ^ (j - 1) + 1 ≤ 3 * 2 ^ (j - 1) := by
    have hpos : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have h4 : 3 * 2 ^ (j - 1) ≤ d * 2 ^ (j - 1) := Nat.mul_le_mul_right _ hd
  omega

/-- Odd-diameter mass-transport exclusion (`TREES.md` §3): for `d ≥ 3` and `q : ℕ`,
`(d / 2) * q ≤ q` forces `q = 0`. -/
lemma odd_diameter_mass_transport_zero {d q : ℕ} (hd : 3 ≤ d)
    (h : ((d : ℝ) / 2) * (q : ℝ) ≤ (q : ℝ)) : q = 0 := by
  by_contra hq
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  have hdreal : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  nlinarith

/-- Discrete maximum principle for bounded integer harmonic functions (`TREES.md` §1):
if `f` attains a local upper bound `f x` on a nonempty neighborhood `N` and its sum over `N`
equals `N.card * f x`, then `f y = f x` for every `y ∈ N`. -/
lemma harmonic_eq_of_max {V : Type*} [DecidableEq V] (f : V → ℤ) (N : Finset V) (x : V)
    (hmax : ∀ y ∈ N, f y ≤ f x)
    (hharm : ∑ y ∈ N, f y = (N.card : ℤ) * f x) :
    ∀ y ∈ N, f y = f x := by
  intro y hy
  by_contra hne
  have hlt : f y < f x := lt_of_le_of_ne (hmax y hy) hne
  have hsum_lt : ∑ z ∈ N, f z < ∑ _z ∈ N, f x :=
    Finset.sum_lt_sum (fun z hz => hmax z hz) ⟨y, hy, hlt⟩
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum_lt
  omega

/-! ## 3. Circle parametrization and leading coefficient bound (`POLYNOMIALS.md` §2) -/

/-- Algebraic circle identity (`POLYNOMIALS.md` §2):
with `u = exp(i θ)` and `t = 2√z cos θ`, we have
`t - a = √z · u⁻¹ · (u² - (a / √z) u + 1)`. -/
lemma circle_linear_factor_identity {z : ℝ} (hz : 0 < z) (a : ℂ) (θ : ℝ) :
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let sz : ℂ := (Real.sqrt z : ℂ)
    (2 * sz * (Real.cos θ : ℂ)) - a =
      sz * u⁻¹ * (u ^ 2 - (a / sz) * u + 1) := by
  intro u sz
  have hsz : sz ≠ 0 := by
    unfold sz
    exact_mod_cast (Real.sqrt_pos.mpr hz).ne'
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  have hcos : (2 : ℂ) * (Real.cos θ : ℂ) = u + u⁻¹ := by
    rw [Complex.ofReal_cos, Complex.cos]
    have hneg : Complex.exp (-(↑θ * Complex.I)) = u⁻¹ := by
      rw [← Complex.exp_neg]
    rw [neg_mul, hneg]
    unfold u
    ring
  have h1 : 2 * sz * (Real.cos θ : ℂ) = sz * (u + u⁻¹) := by
    calc
      2 * sz * (Real.cos θ : ℂ) = sz * (2 * (Real.cos θ : ℂ)) := by ring
      _ = sz * (u + u⁻¹) := by rw [hcos]
  rw [h1]
  field_simp [hsz, hu]
  ring

/-- Modulus version of the circle factorization (`POLYNOMIALS.md` §2):
`‖2√z cos θ - a‖ = √z · ‖u² - (a / √z) u + 1‖`. -/
lemma norm_circle_linear_factor {z : ℝ} (hz : 0 < z) (a : ℂ) (θ : ℝ) :
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let sz : ℂ := (Real.sqrt z : ℂ)
    ‖(2 * sz * (Real.cos θ : ℂ)) - a‖ =
      Real.sqrt z * ‖u ^ 2 - (a / sz) * u + 1‖ := by
  intro u sz
  rw [circle_linear_factor_identity hz a θ]
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hsz_norm : ‖sz‖ = Real.sqrt z := by
    simp [sz, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg z)]
  rw [norm_mul, norm_mul, norm_inv, hu, inv_one, mul_one, hsz_norm]

/-- Every nonzero integer polynomial has `log |leadingCoeff| ≥ 0` (`POLYNOMIALS.md` §2). -/
lemma log_abs_leadingCoeff_nonneg {H : Polynomial ℤ} (hH : H ≠ 0) :
    0 ≤ Real.log |(H.leadingCoeff : ℝ)| := by
  have hlc : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hH
  have habs_int : (1 : ℤ) ≤ |H.leadingCoeff| := Int.one_le_abs hlc
  have habs : (1 : ℝ) ≤ |(H.leadingCoeff : ℝ)| := by exact_mod_cast habs_int
  exact Real.log_nonneg habs

/-! ## 4. Truncated logarithmic kernel, diagonal mass bound, and `B → ∞` vanishing (`POLYNOMIALS.md` §2) -/

/-- Truncated logarithmic kernel `K_B(y, y') = max(-B, log |y - y'|)` off the diagonal,
with value `-B` on the diagonal (`POLYNOMIALS.md` §2). -/
noncomputable def truncLogKernel (B y y' : ℝ) : ℝ :=
  if y = y' then -B else max (-B) (Real.log |y - y'|)

lemma truncLogKernel_diag (B y : ℝ) : truncLogKernel B y y = -B := by
  simp [truncLogKernel]

lemma truncLogKernel_ge_neg (B y y' : ℝ) : -B ≤ truncLogKernel B y y' := by
  unfold truncLogKernel
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

lemma log_abs_sub_le_truncLogKernel {B y y' : ℝ} (hne : y ≠ y') :
    Real.log |y - y'| ≤ truncLogKernel B y y' := by
  simp [truncLogKernel, hne]

/-- Upper bound `K_B(y, y') ≤ log(2C)` on `[-C, C]` for `C ≥ 1` and `B ≥ 0` (`POLYNOMIALS.md` §2). -/
lemma truncLogKernel_le_log_two_mul {B C y y' : ℝ} (hB : 0 ≤ B) (hC : 1 ≤ C)
    (hy : |y| ≤ C) (hy' : |y'| ≤ C) :
    truncLogKernel B y y' ≤ Real.log (2 * C) := by
  have hlog2C : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  unfold truncLogKernel
  split_ifs with h
  · linarith
  · refine max_le (by linarith) ?_
    have hpos : 0 < |y - y'| := abs_pos.mpr (sub_ne_zero.mpr h)
    have hdist : |y - y'| ≤ 2 * C := by
      calc
        |y - y'| ≤ |y| + |y'| := abs_sub y y'
        _ ≤ C + C := add_le_add hy hy'
        _ = 2 * C := by ring
    exact Real.log_le_log hpos hdist

/-- Diagonal mass bound (`POLYNOMIALS.md` §2):
if `n` eigenvalues `y : Fin n → ℝ` each occur with multiplicity at most `n / (D + 1)`
(written `(D + 1) * mult(y i) ≤ n`), then the diagonal mass of the empirical product measure
is at most `1 / (D + 1)`. -/
lemma empirical_diag_mass_le {n D : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    (hmult : ∀ i : Fin n, (D + 1) * (univ.filter fun j : Fin n => y j = y i).card ≤ n) :
    (((univ.filter fun p : Fin n × Fin n => y p.1 = y p.2).card : ℝ) / (n : ℝ) ^ 2)
      ≤ 1 / ((D : ℝ) + 1) := by
  have hcard :
      (univ.filter fun p : Fin n × Fin n => y p.1 = y p.2).card =
        ∑ i : Fin n, (univ.filter fun j : Fin n => y j = y i).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : y i = y j
    · simp [h]
    · simp [h, Ne.symm h]
  have hnat :
      (D + 1) * (univ.filter fun p : Fin n × Fin n => y p.1 = y p.2).card ≤ n * n := by
    rw [hcard, Finset.mul_sum]
    calc
      ∑ i : Fin n, (D + 1) * (univ.filter fun j : Fin n => y j = y i).card
          ≤ ∑ _i : Fin n, n := Finset.sum_le_sum fun i _ => hmult i
      _ = n * n := by simp
  have hreal :
      ((D : ℝ) + 1) * ((univ.filter fun p : Fin n × Fin n => y p.1 = y p.2).card : ℝ)
        ≤ (n : ℝ) ^ 2 := by
    have : (((D + 1) * (univ.filter fun p : Fin n × Fin n => y p.1 = y p.2).card : ℕ) : ℝ)
        ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hD_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hn_pos hD_pos]
  linarith

/-- Lower bound on the empirical truncated logarithmic energy (`POLYNOMIALS.md` §2):
splitting pairs into equal vs distinct eigenvalue values gives
`n⁻² ∑_{i,j} K_B(y i, y j) ≥ -B / (D + 1) + n⁻² ∑_{y i ≠ y j} log |y i - y j|`. -/
lemma empirical_truncLogKernel_lower_bound {n D : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B)
    (y : Fin n → ℝ)
    (hmult : ∀ i : Fin n, (D + 1) * (univ.filter fun j : Fin n => y j = y i).card ≤ n) :
    -B / ((D : ℝ) + 1) +
      (∑ p ∈ univ.filter (fun p : Fin n × Fin n => y p.1 ≠ y p.2), Real.log |y p.1 - y p.2|) /
        (n : ℝ) ^ 2
      ≤ (∑ p : Fin n × Fin n, truncLogKernel B (y p.1) (y p.2)) / (n : ℝ) ^ 2 := by
  have hsplit :
      ∑ p : Fin n × Fin n, truncLogKernel B (y p.1) (y p.2) =
        (∑ p ∈ univ.filter (fun p : Fin n × Fin n => y p.1 = y p.2),
            truncLogKernel B (y p.1) (y p.2)) +
        (∑ p ∈ univ.filter (fun p : Fin n × Fin n => y p.1 ≠ y p.2),
            truncLogKernel B (y p.1) (y p.2)) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun p : Fin n × Fin n => y p.1 = y p.2)]
  have hdiag :
      ∑ p ∈ univ.filter (fun p : Fin n × Fin n => y p.1 = y p.2),
          truncLogKernel B (y p.1) (y p.2) =
        -((univ.filter fun p : Fin n × Fin n => y p.1 = y p.2).card : ℝ) * B := by
    calc
      ∑ p ∈ univ.filter (fun p : Fin n × Fin n => y p.1 = y p.2),
          truncLogKernel B (y p.1) (y p.2)
          = ∑ _p ∈ univ.filter (fun p : Fin n × Fin n => y p.1 = y p.2), (-B) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpeq : y p.1 = y p.2 := (Finset.mem_filter.mp hp).2
            rw [hpeq, truncLogKernel_diag]
      _ = -((univ.filter fun p : Fin n × Fin n => y p.1 = y p.2).card : ℝ) * B := by
            simp [neg_mul]
  have hoff :
      ∑ p ∈ univ.filter (fun p : Fin n × Fin n => y p.1 ≠ y p.2), Real.log |y p.1 - y p.2|
        ≤ ∑ p ∈ univ.filter (fun p : Fin n × Fin n => y p.1 ≠ y p.2),
            truncLogKernel B (y p.1) (y p.2) := by
    refine Finset.sum_le_sum fun p hp => ?_
    exact log_abs_sub_le_truncLogKernel (Finset.mem_filter.mp hp).2
  have hmass := empirical_diag_mass_le hn y hmult
  have hdiag_bound :
      -B / ((D : ℝ) + 1) ≤
        (-((univ.filter fun p : Fin n × Fin n => y p.1 = y p.2).card : ℝ) * B) / (n : ℝ) ^ 2 := by
    have h1 :
        (((univ.filter fun p : Fin n × Fin n => y p.1 = y p.2).card : ℝ) / (n : ℝ) ^ 2) * B
          ≤ (1 / ((D : ℝ) + 1)) * B := mul_le_mul_of_nonneg_right hmass hB
    have h2 :
        -(((univ.filter fun p : Fin n × Fin n => y p.1 = y p.2).card : ℝ) / (n : ℝ) ^ 2 * B)
          = (-((univ.filter fun p : Fin n × Fin n => y p.1 = y p.2).card : ℝ) * B) / (n : ℝ) ^ 2 := by
      ring
    have h3 : -((1 / ((D : ℝ) + 1)) * B) = -B / ((D : ℝ) + 1) := by ring
    linarith
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  rw [hsplit, hdiag, add_div]
  exact add_le_add hdiag_bound (div_le_div_of_nonneg_right hoff hn_nonneg)

/-- Final `B → ∞` step (`POLYNOMIALS.md` §2):
if `m ≥ 0` satisfies `0 ≤ log(2C) - B · m` for all `B > 0`, then `m = 0`. -/
lemma diag_mass_eq_zero_of_forall_pos {C m : ℝ} (hm : 0 ≤ m)
    (h : ∀ B : ℝ, 0 < B → 0 ≤ Real.log (2 * C) - B * m) : m = 0 := by
  by_contra hne
  have hm_pos : 0 < m := lt_of_le_of_ne hm (Ne.symm hne)
  let B : ℝ := (|Real.log (2 * C)| + 1) / m
  have hB_pos : 0 < B := div_pos (by positivity) hm_pos
  have hle := h B hB_pos
  have hBm : B * m = |Real.log (2 * C)| + 1 := div_mul_cancel₀ _ hm_pos.ne'
  have hlog : Real.log (2 * C) ≤ |Real.log (2 * C)| := le_abs_self _
  linarith

end BermondBollobasAllGirthsPolys
