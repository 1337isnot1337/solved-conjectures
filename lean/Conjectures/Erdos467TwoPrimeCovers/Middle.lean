import Conjectures.Erdos467TwoPrimeCovers.SmoothSplit

/-!
# The middle-prime obstruction (`middle-interval.md`)

Notation of the written theorem: `T = log X`, `L = log T`, `U = L / log L`, `Z = X^δ`,
`H = exp(exp(c U))`.  For each colour `C` the classes of the primes of `C` in `(Z, X/H]` must be
the roots modulo `p` of one primitive form `a_C n + b_C` with `1 ≤ a_C ≤ B` and
`min_{1 ≤ n ≤ X} |a_C n + b_C| ≤ √X`; all other classes are arbitrary.  The theorem says that the
minimum number of missed colour hits on `[1,X]` using the primes up to `X` has order `XU/T`.

Formalized here:

* `MiddleRestricted`: the restriction, verbatim.
* `middle_upper`: **the upper bound** `≪ XU/T`, for every `B ≥ 1`, `δ > 0`, `c` (the written
  proof: the smooth split at `z = X^{1/(3U)}`), conditional on `SmoothNumberBound` only.
* `MiddleLowerBound`: the lower bound `≫ XU/T`, stated as a proposition.  Its written proof
  (fundamental lemma of the sieve, the multiplicative large sieve, the prime number theorem in
  progressions, Matomäki–Shao) is **not** formalized.
* `card_hits_le_one`: a prime `p > X` hits at most one point of `[1,X]`.

The consequences for the prime cutoff are in `Cutoff.lean`.
-/

namespace Erdos467TwoPrimeCovers

open Real Filter Finset

/-- `U(X) = log₂ X / log₃ X`. -/
noncomputable def Ufun (X : ℝ) : ℝ := Real.log (Real.log X) / Real.log (Real.log (Real.log X))

/-- The middle-band restriction of the written theorem, with parameters `B`, `δ`, `c`. -/
def MiddleRestricted (B X : ℕ) (δ c : ℝ) (S : System) : Prop :=
  ∀ col : Bool, ∃ a b : ℤ, 1 ≤ a ∧ a ≤ B ∧ IsCoprime a b ∧
    (∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧ |a * n + b| ≤ √(X : ℝ)) ∧
    ∀ p : ℕ, p.Prime → (X : ℝ) ^ δ < p →
      (p : ℝ) ≤ X / Real.exp (Real.exp (c * Ufun X)) → S.colour p = col →
        (p : ℤ) ∣ a * S.res p + b

/-- The lower bound of the written theorem (not formalized): for some `δ, c, κ > 0`, every
restricted system leaves at least `κ X U / T` missed colour hits on `[1,X]`, for all large `X`. -/
def MiddleLowerBound (B : ℕ) : Prop :=
  ∃ δ c κ : ℝ, 0 < δ ∧ 0 < c ∧ 0 < κ ∧ ∀ᶠ X : ℕ in atTop, ∀ S : System,
    MiddleRestricted B X δ c S → κ * X * Ufun X / Real.log X ≤ missCount S X X

/-- The split system satisfies the restriction once the blue primes lie below `X^δ`. -/
theorem splitSystem_restricted {B X z : ℕ} {δ c : ℝ} (r : ℕ → ℤ) (hB : 1 ≤ B) (hX : 1 ≤ X)
    (hz : (z : ℝ) ≤ (X : ℝ) ^ δ) : MiddleRestricted B X δ c (splitSystem z r) := by
  intro col
  refine ⟨1, 0, le_rfl, by exact_mod_cast hB, isCoprime_one_left, ⟨1, le_rfl, hX, ?_⟩, ?_⟩
  · simp only [Nat.cast_one, mul_one, add_zero, abs_one]
    have := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hX : (1 : ℝ) ≤ X)
    exact_mod_cast this
  · intro p hp hpZ _ hcol
    have hzp : z < p := by
      have : (z : ℝ) < p := lt_of_le_of_lt hz hpZ
      exact_mod_cast this
    have hnz : ¬ p ≤ z := by omega
    simp [splitSystem, hnz]

section core

variable {X L1 L2 L3 u : ℝ}

theorem mid_blue {z : ℝ} (hXp : 0 < X) (hL1p : 0 < L1) (hupos : 0 < u)
    (hu : u * L3 = 3 * L2) (hL3 : 0 < L3) (hlogz : L1 / (2 * u) ≤ Real.log z) :
    X * (Real.exp 1 / Real.log z) ≤ 17 * X * (L2 / L3) / L1 := by
  have hlz : 0 < Real.log z := lt_of_lt_of_le (div_pos hL1p (by linarith)) hlogz
  have hexp : Real.exp 1 < 2.72 := by have := Real.exp_one_lt_d9; linarith
  have hu' : u = 3 * (L2 / L3) := by field_simp; linarith
  calc X * (Real.exp 1 / Real.log z) ≤ X * (2.72 / (L1 / (2 * u))) := by
        apply mul_le_mul_of_nonneg_left _ hXp.le
        exact div_le_div₀ (by norm_num) hexp.le (div_pos hL1p (by linarith)) hlogz
    _ = 16.32 * X * (L2 / L3) / L1 := by rw [hu']; field_simp; ring
    _ ≤ 17 * X * (L2 / L3) / L1 := by
        have : 0 ≤ X * (L2 / L3) / L1 := by
          have : 0 ≤ L2 / L3 := by
            rw [hu'] at hupos; linarith
          positivity
        have e1 : 16.32 * X * (L2 / L3) / L1 = 16.32 * (X * (L2 / L3) / L1) := by ring
        have e2 : 17 * X * (L2 / L3) / L1 = 17 * (X * (L2 / L3) / L1) := by ring
        rw [e1, e2]; linarith

theorem mid_red (hXp : 0 < X) (hL1p : 0 < L1) (hL1e : L1 = Real.exp L2) (hL2 : 5 ≤ L2)
    (hL3d : L3 = Real.log L2) (hL3 : 1 ≤ L3) (hu : u = 3 * L2 / L3) (hupos : 0 < u)
    (huL3 : u * L3 = 3 * L2) (hU : 1 ≤ L2 / L3) :
    X * Real.exp (-(1 - 1 / 2) * (u * Real.log u)) ≤ X * (L2 / L3) / L1 := by
  have hL2p : 0 < L2 := by linarith
  have hlu : 0.85 * L3 ≤ Real.log (3 * L2 / L3) :=
    log_ratio_ge (a := 3) (t := L2) (L := L3) le_rfl hL3 hL3d hL2p
  rw [← hu] at hlu
  have h3 : 2.55 * L2 ≤ u * Real.log u := by
    have := mul_le_mul_of_nonneg_left hlu hupos.le
    have e : u * (0.85 * L3) = 2.55 * L2 := by rw [mul_left_comm, huL3]; ring
    linarith
  have h4 : Real.exp (-(1 - 1 / 2) * (u * Real.log u)) ≤ Real.exp (-L2) :=
    Real.exp_le_exp.2 (by linarith)
  have h5 : Real.exp (-L2) * L1 = 1 := by
    rw [hL1e, ← Real.exp_add]; simp
  rw [le_div_iff₀ hL1p]
  calc X * Real.exp (-(1 - 1 / 2) * (u * Real.log u)) * L1
      ≤ X * Real.exp (-L2) * L1 := by gcongr
    _ = X * (Real.exp (-L2) * L1) := by ring
    _ = X := by rw [h5, mul_one]
    _ ≤ X * (L2 / L3) := le_mul_of_one_le_right hXp.le hU

end core

/-- The deterministic core of the upper bound. -/
theorem middle_core (u₀ : ℝ)
    (hΨ : ∀ x u : ℝ, 1 ≤ x → u₀ ≤ u → 2 ≤ x ^ (1 / u) → Real.log x ^ 2 ≤ x ^ (1 / u) →
      (smoothCount x (x ^ (1 / u)) : ℝ) ≤ x * Real.exp (-(1 - 1 / 2) * (u * Real.log u)))
    {B : ℕ} (hB : 1 ≤ B) {δ c : ℝ} (X : ℕ)
    (hL3 : 1 ≤ Real.log (Real.log (Real.log X)))
    (hL2 : 5 ≤ Real.log (Real.log X))
    (hu0 : u₀ ≤ 3 * Real.log (Real.log X) / Real.log (Real.log (Real.log X)))
    (hδ : Real.log (Real.log (Real.log X)) / (3 * Real.log (Real.log X)) ≤ δ)
    (hc : 8 * Real.log (Real.log X) ^ 2 ≤ Real.log X) :
    ∃ r : ℕ → ℤ, MiddleRestricted B X δ c (splitSystem ⌊(X : ℝ) ^ (1 / (3 * Ufun X))⌋₊ r) ∧
      (missCount (splitSystem ⌊(X : ℝ) ^ (1 / (3 * Ufun X))⌋₊ r) X X : ℝ) ≤
        18 * X * Ufun X / Real.log X := by
  have hUd : 3 * Ufun X = 3 * Real.log (Real.log X) / Real.log (Real.log (Real.log X)) := by
    unfold Ufun; ring
  have hUd' : Ufun X = Real.log (Real.log X) / Real.log (Real.log (Real.log X)) := rfl
  rw [hUd, hUd']
  generalize hXd : (X : ℝ) = Xr at *
  generalize hL1d : Real.log Xr = L1 at *
  generalize hL2d : Real.log L1 = L2 at *
  generalize hL3d : Real.log L2 = L3 at *
  generalize hud : 3 * L2 / L3 = u at *
  obtain ⟨hL1p, hXp, hL1e, hL1big, hL21⟩ :=
    core_sizes (hXd ▸ Nat.cast_nonneg X) hL1d.symm hL2d.symm hL2 hc
  obtain ⟨hu2, hu4, huL3, hLu⟩ :=
    core_u (a := 3) le_rfl (by norm_num) hL3d.symm hL3 hL2 hc hud.symm
  have hupos : 0 < u := by linarith
  obtain ⟨hlogsq, hw4, hwsqrt, hz2, hlogz⟩ := core_w hXp hL1d.symm hL1p hL1e hL2 hu2 hLu
  have hL2p : 0 < L2 := by linarith
  have hL32 : L3 ≤ L2 := by have := Real.log_le_sub_one_of_pos hL2p; rw [← hL3d]; linarith
  have hU : 1 ≤ L2 / L3 := by rw [le_div_iff₀ (by linarith)]; linarith
  set w := Xr ^ (1 / u)
  set z := ⌊w⌋₊
  have hzw : (z : ℝ) ≤ w := Nat.floor_le (by linarith)
  have hX1 : (1 : ℝ) ≤ Xr := by nlinarith [Real.sq_sqrt hXp.le]
  have hzX : z ≤ X := by
    have : (z : ℝ) ≤ X := by
      rw [hXd]
      have : √Xr ≤ Xr := by
        have := Real.sqrt_le_sqrt (show Xr ≤ Xr ^ 2 by nlinarith)
        rwa [Real.sqrt_sq hXp.le] at this
      linarith
    exact_mod_cast this
  obtain ⟨r, hS⟩ := exists_split z X X hz2 hzX le_rfl
  refine ⟨r, ?_, ?_⟩
  · apply splitSystem_restricted r hB (by exact_mod_cast (hXd ▸ hX1 : (1 : ℝ) ≤ X))
    rw [hXd]
    refine hzw.trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
    rw [← hud, one_div_div]; exact hδ
  · have hblue := mid_blue hXp hL1p hupos huL3 (by linarith) hlogz
    have hred : (smoothCount X z : ℝ) ≤ Xr * (L2 / L3) / L1 := by
      have h1 : smoothCount X z ≤ smoothCount Xr w := smoothCount_mono (by rw [hXd]) hzw
      have h2 := hΨ Xr u hX1 (hud ▸ hu0) (by linarith) hlogsq
      have h3 := mid_red hXp hL1p hL1e hL2 hL3d.symm hL3 hud.symm hupos huL3 hU
      have h1' : (smoothCount X z : ℝ) ≤ smoothCount Xr w := by exact_mod_cast h1
      linarith
    unfold missCount
    rw [hXd] at hS hred
    have e1 : 17 * Xr * (L2 / L3) / L1 + Xr * (L2 / L3) / L1 = 18 * Xr * (L2 / L3) / L1 := by
      ring
    linarith

/-- **Upper bound of the middle-prime theorem**, conditional on `SmoothNumberBound`: for every
`B ≥ 1`, `δ > 0` and `c`, for all large `X` some system obeying the restriction leaves at most
`18 X U / T` missed colour hits on `[1,X]` using the primes up to `X`. -/
theorem middle_upper (hΨ : SmoothNumberBound) {B : ℕ} (hB : 1 ≤ B) {δ : ℝ} (hδ : 0 < δ)
    (c : ℝ) : ∀ᶠ X : ℕ in atTop, ∃ S : System, MiddleRestricted B X δ c S ∧
      (missCount S X X : ℝ) ≤ 18 * X * Ufun X / Real.log X := by
  obtain ⟨u₀, hu₀⟩ := hΨ (1 / 2) (by norm_num)
  filter_upwards [tendsto_L3.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_L2.eventually (eventually_ge_atTop (5 : ℝ)),
    eventually_ratio (max (u₀ / 3) (1 / (3 * δ))), eventually_sq8] with X h1 h2 h3 h4
  have hL3p : 0 < Real.log (Real.log (Real.log X)) := by linarith
  obtain ⟨r, hr1, hr2⟩ := middle_core u₀ (fun x u h1 h2 h3 h4 => hu₀ x u h1 h2 h3 h4) hB (δ := δ) (c := c) X
    h1 h2 (by rw [mul_div_assoc]; linarith [le_max_left (u₀ / 3) (1 / (3 * δ))]) (by
      have h5 := (le_max_right (u₀ / 3) (1 / (3 * δ))).trans h3
      have hL2p : 0 < Real.log (Real.log X) := by linarith
      rw [div_le_div_iff₀ (by positivity) hL3p] at h5
      rw [div_le_iff₀ (by positivity)]
      linarith) h4
  exact ⟨_, hr1, hr2⟩

/-- A prime `p > X` hits at most one integer of `[1,X]`. -/
theorem card_hits_le_one {p X : ℕ} (hpX : X < p) (a : ℤ) :
    ((Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD p])).card ≤ 1 := by
  classical
  rw [card_le_one]
  intro m hm n hn
  simp only [mem_filter, mem_Icc] at hm hn
  have h := (hm.2.trans hn.2.symm)
  have hd := (Int.modEq_iff_dvd.1 h)
  have h1 : ((n : ℤ) - m).natAbs < p := by omega
  have h2 := Int.eq_zero_of_abs_lt_dvd hd (by
    rw [abs_lt]; constructor <;> omega)
  omega

end Erdos467TwoPrimeCovers
