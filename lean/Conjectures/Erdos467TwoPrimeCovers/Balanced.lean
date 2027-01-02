import Conjectures.Erdos467TwoPrimeCovers.Admissible
import Conjectures.Erdos467TwoPrimeCovers.Asymp
import Conjectures.Erdos467TwoPrimeCovers.Defs
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Balanced partitions and the diameter of admissible tuples (`balanced-partitions.md`)

Along a set `𝒳` of cutoffs `X`, `red X` is the set of red primes (blue is the complement).
Condition (1) (`BalancedOne`): each colour receives asymptotically half of the reciprocal prime
mass on every fixed power interval `(X^α, X^β]`.  Condition (2) (`BalancedTwo θ`):
`V_C(y) / V_C(X) ≪ (log X / log 2y)^θ` uniformly for `1 ≤ y ≤ X`.

The tradeoff theorem (3) is recorded as the proposition `TradeoffInequality`; its proof
(half-dimensional sieve with moving prime sets, the comparison argument for the errors, the
accounting of the final primes) is **not** formalized.  `K = limsup D(h) log h / h` is encoded
through its eventual upper bounds `κ`: (3) for every such `κ` is equivalent to (3) for `K`.

Proved here:

* `K_ge_of_covers`: (3) and vanishing normalized misses along the family force `K ≥ 4/π`;
* `diam_of_K_ge`: `K ≥ 4/π` implies `liminf A(k) / (k log k) ≤ π/4`;
* `K_le_one_of_diam`: `A(k) ≥ (1 - o(1)) k log k` implies `K ≤ 1`;
* `misses_of_K_le_one`: (3), (1), (2) and `K ≤ 1` force `≫ X / (log X)^θ` missed colour hits.
-/

namespace Erdos467TwoPrimeCovers

open Real Filter Finset

/-- `V_C(y) = ∏_{p ≤ y, p ∈ C} (1 - 1/p)`. -/
noncomputable def Vprod (C : ℕ → Prop) (y : ℝ) : ℝ := by
  classical exact ∏ p ∈ (Nat.primesLE ⌊y⌋₊).filter C, (1 - 1 / (p : ℝ))

/-- `b = 2 √(e^γ / π)`. -/
noncomputable def bConst : ℝ := 2 * √(Real.exp eulerMascheroniConstant / π)

/-- `J = log (1 + √2)`. -/
noncomputable def JConst : ℝ := Real.log (1 + √2)

/-- The primes of colour `col` in the partition for `X` (`true` is red). -/
def colourSet (red : ℕ → ℕ → Prop) (X : ℕ) (col : Bool) : ℕ → Prop :=
  fun p => if col then red X p else ¬ red X p

/-- The system for `X`: the partition `red X` with the residues `res X`. -/
noncomputable def sysOf (red : ℕ → ℕ → Prop) (res : ℕ → ℕ → ℤ) (X : ℕ) : System := by
  classical exact ⟨fun p => decide (red X p), res X⟩

/-- `E_R / (X V_R(X)) + E_B / (X V_B(X))`, with `E_C` the integers of `[1,X]` missed by `C`. -/
noncomputable def normMiss (red : ℕ → ℕ → Prop) (res : ℕ → ℕ → ℤ) (X : ℕ) : ℝ :=
  ((missSet (sysOf red res X) (Nat.primesLE X) true X).card : ℝ) /
      (X * Vprod (colourSet red X true) X) +
    ((missSet (sysOf red res X) (Nat.primesLE X) false X).card : ℝ) /
      (X * Vprod (colourSet red X false) X)

/-- The reciprocal mass `∑ 1/p` of the primes of colour `col` in `(X^α, X^β]`. -/
noncomputable def colourMass (red : ℕ → ℕ → Prop) (X : ℕ) (col : Bool) (α β : ℝ) : ℝ := by
  classical exact ∑ p ∈ ((Nat.primesLE X).filter fun p : ℕ =>
    (X : ℝ) ^ α < p ∧ (p : ℝ) ≤ (X : ℝ) ^ β ∧ colourSet red X col p), 1 / (p : ℝ)

/-- Condition (1) along `𝒳`. -/
def BalancedOne (𝒳 : Set ℕ) (red : ℕ → ℕ → Prop) : Prop :=
  ∀ α β : ℝ, 0 < α → α < β → β ≤ 1 → ∀ col : Bool,
    Tendsto (fun X : ℕ => colourMass red X col α β) (atTop ⊓ 𝓟 𝒳)
      (nhds (1 / 2 * Real.log (β / α)))

/-- Condition (2) along `𝒳` with exponent `θ`.  It fails when `1 ∈ 𝒳` and `θ ≠ 0`, so a family
should exclude `0` and `1`; all conclusions are eventual. -/
def BalancedTwo (𝒳 : Set ℕ) (red : ℕ → ℕ → Prop) (θ : ℝ) : Prop :=
  ∃ K₀ : ℝ, ∀ X ∈ 𝒳, ∀ col : Bool, ∀ y : ℝ, 1 ≤ y → y ≤ X →
    Vprod (colourSet red X col) y / Vprod (colourSet red X col) X ≤
      K₀ * (Real.log X / Real.log (2 * y)) ^ θ

/-- **The tradeoff theorem (3)** of `balanced-partitions.md`, as a proposition (not proved
here): under (1) and (2), for every choice of residues and every eventual upper bound `κ` of
`D(h) log h / h`, `liminf (E_R / (X V_R) + E_B / (X V_B)) ≥ b J max(0, 1 - π κ / 4)`. -/
def TradeoffInequality : Prop :=
  ∀ (𝒳 : Set ℕ) (red : ℕ → ℕ → Prop), BalancedOne 𝒳 red → (∃ θ < 1, BalancedTwo 𝒳 red θ) →
    ∀ (res : ℕ → ℕ → ℤ) (κ : ℝ),
      (∀ᶠ h : ℕ in atTop, (Dmax h : ℝ) * Real.log h / h ≤ κ) →
      ∀ ε > 0, ∀ᶠ X in atTop ⊓ 𝓟 𝒳,
        bConst * JConst * max 0 (1 - π * κ / 4) - ε ≤ normMiss red res X

theorem bConst_pos : 0 < bConst := by
  unfold bConst
  have : 0 < Real.exp eulerMascheroniConstant / π := div_pos (Real.exp_pos _) Real.pi_pos
  positivity

theorem JConst_pos : 0 < JConst := by
  unfold JConst
  apply Real.log_pos
  have : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  linarith

/-- **`K ≥ 4/π`** (`balanced-partitions.md`, consequence of (3)): if along the family the
normalized misses have lower limit zero (for instance, two full covers for arbitrarily large
`X`), then no `κ < 4/π` is an eventual upper bound for `D(h) log h / h`. -/
theorem K_ge_of_covers (hT : TradeoffInequality) {𝒳 : Set ℕ} {red : ℕ → ℕ → Prop}
    (h1 : BalancedOne 𝒳 red) (h2 : ∃ θ < 1, BalancedTwo 𝒳 red θ) (res : ℕ → ℕ → ℤ)
    (hsmall : ∀ ε > 0, ∃ᶠ X in atTop ⊓ 𝓟 𝒳, normMiss red res X ≤ ε) :
    ∀ κ < 4 / π, ¬ ∀ᶠ h : ℕ in atTop, (Dmax h : ℝ) * Real.log h / h ≤ κ := by
  intro κ hκ hev
  set δ := bConst * JConst * (1 - π * κ / 4)
  have hpos : 0 < 1 - π * κ / 4 := by
    have := Real.pi_pos
    rw [lt_div_iff₀ this] at hκ
    linarith
  have hδ : 0 < δ := mul_pos (mul_pos bConst_pos JConst_pos) hpos
  have hmax : max 0 (1 - π * κ / 4) = 1 - π * κ / 4 := max_eq_right hpos.le
  have hev' := hT 𝒳 red h1 h2 res κ hev (δ / 3) (by positivity)
  obtain ⟨X, hX1, hX2⟩ := ((hsmall (δ / 3) (by positivity)).and_eventually hev').exists
  rw [hmax] at hX2
  have e : bConst * JConst * (1 - π * κ / 4) = δ := rfl
  rw [e] at hX2
  linarith

/-- **The diameter bound**: if no `κ < 4/π` eventually bounds `D(h) log h / h`, then for every
`ε > 0` there are arbitrarily large `k` with `A(k) ≤ (π/4 + ε) k log k`, that is,
`liminf A(k) / (k log k) ≤ π/4`. -/
theorem diam_of_K_ge (hK : ∀ κ < 4 / π, ¬ ∀ᶠ h : ℕ in atTop, (Dmax h : ℝ) * Real.log h / h ≤ κ) :
    ∀ ε > 0, ∃ᶠ k : ℕ in atTop, (Adiam k : ℝ) ≤ (π / 4 + ε) * k * Real.log k := by
  intro ε hε
  -- reduce to small `ε`
  set e := min ε (1 / 5) with he
  have he0 : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 1 / 5 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hpi3 := Real.pi_lt_d2
  set q := π / 4 + e with hq
  have hq0 : 0 < q := by positivity
  set κ := (1 + 2 * e / π) / q with hκd
  have hκ4 : κ < 4 / π := by
    rw [hκd, div_lt_div_iff₀ hq0 (by positivity)]
    have : π * (1 + 2 * e / π) = π + 2 * e := by field_simp
    nlinarith
  have hκ1 : 1 ≤ κ := by
    rw [hκd, le_div_iff₀ hq0]
    have : 2 * e / π ≥ 2 * e / 4 := div_le_div_of_nonneg_left (by positivity) (by positivity)
      hpi4.le
    rw [hq]
    linarith
  set η := 2 * e / π with hηd
  have hη : 0 < η := by positivity
  have hκq : κ * q = 1 + η := by rw [hκd]; field_simp
  have hfreq : ∃ᶠ h : ℕ in atTop, κ < (Dmax h : ℝ) * Real.log h / h := by
    have := hK κ hκ4
    rw [not_eventually] at this
    exact this.mono fun h hh => lt_of_not_ge hh
  rw [frequently_atTop]
  intro N
  -- eventual facts in `h`
  have hX := (tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop)
  have hA : ∀ᶠ h : ℕ in atTop, (1 + η) / η * Real.log (Real.log h) ≤ Real.log h :=
    tendsto_L1.eventually (ev_mul_log_le _)
  have hB : ∀ᶠ h : ℕ in atTop, (N + 3 : ℝ) * Real.log h ≤ h := hX.eventually (ev_mul_log_le _)
  have hC : ∀ᶠ h : ℕ in atTop, (3 : ℝ) ≤ Real.log h :=
    tendsto_L1.eventually (eventually_ge_atTop 3)
  obtain ⟨h, hh, hA, hB, hC⟩ := (hfreq.and_eventually (hA.and (hB.and hC))).exists
  set k := Dmax h
  have hL0 : 0 < Real.log h := by linarith
  have hh0 : (0 : ℝ) < h := by
    by_contra h0
    have : (h : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg h)
    rw [this, Real.log_zero] at hC; linarith
  have hk : κ * h / Real.log h < k := by
    rw [div_lt_iff₀ hL0]
    rw [lt_div_iff₀ hh0] at hh
    linarith
  have hkh : (h : ℝ) / Real.log h ≤ κ * h / Real.log h :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left hh0.le hκ1) hL0.le
  have hkN : (N + 3 : ℝ) ≤ k := by
    have : (N + 3 : ℝ) ≤ h / Real.log h := by rw [le_div_iff₀ hL0]; exact hB
    linarith
  refine ⟨k, by exact_mod_cast (by linarith : (N : ℝ) ≤ k), ?_⟩
  have hk0 : (0 : ℝ) < k := by linarith
  -- `A(k) ≤ h - 1`
  have hh1 : 1 ≤ h := by exact_mod_cast (show (1 : ℝ) ≤ h by
    by_contra h1; push Not at h1
    have : Real.log h ≤ 0 := Real.log_nonpos hh0.le h1.le
    linarith)
  have hAk : Adiam k ≤ h - 1 := (adiam_le_iff hh1).2 le_rfl
  have hAk' : (Adiam k : ℝ) ≤ h := by
    have : Adiam k ≤ h := hAk.trans (Nat.sub_le _ _)
    exact_mod_cast this
  -- `log h ≤ (1 + η) log k`
  have hlogk : Real.log h - Real.log (Real.log h) ≤ Real.log k := by
    have h1 : h / Real.log h ≤ (k : ℝ) := by linarith
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_div hh0.ne' hL0.ne'] at this
  have hlog2 : Real.log h ≤ (1 + η) * Real.log k := by
    have h1 : (1 + η) * Real.log (Real.log h) ≤ η * Real.log h := by
      have := mul_le_mul_of_nonneg_left hA hη.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hη.ne'] at this
    nlinarith
  -- conclude
  have hkey : (h : ℝ) ≤ q * k * Real.log k := by
    have h1 : κ * h < k * Real.log h := by
      rw [div_lt_iff₀ hL0] at hk; linarith
    have h2 : k * Real.log h ≤ k * ((1 + η) * Real.log k) :=
      mul_le_mul_of_nonneg_left hlog2 hk0.le
    rw [← hκq] at h2
    have h3 : κ * h ≤ κ * (q * k * Real.log k) := by nlinarith
    exact le_of_mul_le_mul_left h3 (by linarith)
  have hlk : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  calc (Adiam k : ℝ) ≤ h := hAk'
    _ ≤ q * k * Real.log k := hkey
    _ ≤ (π / 4 + ε) * k * Real.log k := by
        apply mul_le_mul_of_nonneg_right _ hlk
        apply mul_le_mul_of_nonneg_right _ hk0.le
        linarith

/-- **`A(k) ≥ (1 - o(1)) k log k` implies `K ≤ 1`**: every `κ > 1` is an eventual upper bound
for `D(h) log h / h`.  (One half of the equivalence `A(k) ∼ k log k ⟺ K = 1`.) -/
theorem K_le_one_of_diam
    (hA : ∀ ε > 0, ∀ᶠ k : ℕ in atTop, (1 - ε) * k * Real.log k ≤ Adiam k) :
    ∀ κ > 1, ∀ᶠ h : ℕ in atTop, (Dmax h : ℝ) * Real.log h / h ≤ κ := by
  intro κ hκ
  set ε := (1 - 1 / κ) / 2 with hεd
  have hκ0 : 0 < κ := by linarith
  have hinv : 1 / κ < 1 := by rw [div_lt_one hκ0]; exact hκ
  have hinv0 : 0 < 1 / κ := by positivity
  have hε0 : 0 < ε := by rw [hεd]; linarith
  have hε1 : ε < 1 / 2 := by rw [hεd]; linarith
  have hsq : 1 ≤ κ * (1 - ε) ^ 2 := by
    have h1 : 1 / κ ≤ (1 - ε) ^ 2 := by nlinarith
    rw [div_le_iff₀ hκ0] at h1; linarith
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hA ε hε0)
  have hX := (tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop)
  filter_upwards [tendsto_L1.eventually (ev_mul_log_le (2 / ε)),
    hX.eventually (ev_mul_log_le (k₀ / κ)),
    tendsto_L1.eventually (eventually_ge_atTop (1 : ℝ))] with h hA1 hA2 hL1
  set L := Real.log h
  set k := Dmax h
  have hh0 : (0 : ℝ) < h := by
    by_contra h0
    have : (h : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg h)
    have : L = 0 := by simp only [L, this, Real.log_zero]
    linarith
  have hh1 : 1 ≤ h := by exact_mod_cast (show (1 : ℝ) ≤ h by
    by_contra h1; push Not at h1
    have : L ≤ 0 := Real.log_nonpos hh0.le h1.le
    linarith)
  have hL0 : 0 < L := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [div_le_iff₀ hh0]
  rcases lt_or_ge k k₀ with hk | hk
  · have : (k : ℝ) ≤ k₀ := by exact_mod_cast hk.le
    have h2 : (k₀ : ℝ) * L ≤ κ * h := by
      have := mul_le_mul_of_nonneg_left hA2 hκ0.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hκ0.ne'] at this
    nlinarith
  · have hAk : Adiam k ≤ h - 1 := (adiam_le_iff hh1).2 le_rfl
    have hAk' : (Adiam k : ℝ) ≤ h := by
      have : Adiam k ≤ h := hAk.trans (Nat.sub_le _ _)
      exact_mod_cast this
    have hmain := (hk₀ k hk).trans hAk'
    rcases le_or_gt ((k : ℝ) * L ^ 2) h with hsm | hbig
    · have : (k : ℝ) * L ≤ k * L ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hk0; nlinarith
      nlinarith
    · have hkpos : (0 : ℝ) < k := by
        by_contra h0
        have : (k : ℝ) = 0 := le_antisymm (not_lt.1 h0) hk0
        rw [this] at hbig; simp at hbig; linarith
      have hlogk : (1 - ε) * L ≤ Real.log k := by
        have h1 : h / L ^ 2 < (k : ℝ) := by rw [div_lt_iff₀ (by positivity)]; exact hbig
        have h2 := Real.log_le_log (by positivity) h1.le
        rw [Real.log_div hh0.ne' (by positivity), Real.log_pow] at h2
        have h3 : 2 * Real.log L ≤ ε * L := by
          have := mul_le_mul_of_nonneg_left hA1 hε0.le
          rw [← mul_assoc, mul_div_cancel₀ _ hε0.ne'] at this
          push_cast at h2
          linarith
        push_cast at h2
        linarith
      have h4 : (1 - ε) * k * ((1 - ε) * L) ≤ (1 - ε) * k * Real.log k :=
        mul_le_mul_of_nonneg_left hlogk (by nlinarith)
      have h5 : (1 - ε) ^ 2 * (k * L) ≤ h := by nlinarith
      have h6 : κ * ((1 - ε) ^ 2 * (k * L)) ≤ κ * h := mul_le_mul_of_nonneg_left h5 hκ0.le
      have h7 : k * L ≤ κ * (1 - ε) ^ 2 * (k * L) :=
        le_mul_of_one_le_left (by positivity) hsq
      nlinarith

theorem Vprod_pos (C : ℕ → Prop) (y : ℝ) : 0 < Vprod C y := by
  classical
  unfold Vprod
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by
    have := (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2.two_le
    exact_mod_cast this
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

theorem Vprod_one (C : ℕ → Prop) : Vprod C 1 = 1 := by
  classical
  unfold Vprod
  have : (Nat.primesLE ⌊(1 : ℝ)⌋₊).filter C = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    have := Nat.mem_primesLE.1 (mem_filter.1 hp).1
    rw [Nat.floor_one] at this
    exact this.2.one_lt.not_ge this.1
  rw [this, prod_empty]

/-- **Many misses if `K ≤ 1`** (`balanced-partitions.md`): under (3), (1) and (2) with
exponent `θ < 1`, if every `κ > 1` eventually bounds `D(h) log h / h` (for instance if
`A(k) ∼ k log k`, see `K_le_one_of_diam`), then every choice of residues misses
`≫ X / (log X)^θ` colour hits. -/
theorem misses_of_K_le_one (hT : TradeoffInequality) {𝒳 : Set ℕ} {red : ℕ → ℕ → Prop}
    (h1 : BalancedOne 𝒳 red) {θ : ℝ} (hθ : θ < 1) (h2 : BalancedTwo 𝒳 red θ)
    (hK : ∀ κ > 1, ∀ᶠ h : ℕ in atTop, (Dmax h : ℝ) * Real.log h / h ≤ κ) :
    ∃ c > 0, ∀ res : ℕ → ℕ → ℤ, ∀ᶠ X : ℕ in atTop ⊓ 𝓟 𝒳,
      c * X / Real.log X ^ θ ≤
        ((missSet (sysOf red res X) (Nat.primesLE X) true X).card : ℝ) +
          (missSet (sysOf red res X) (Nat.primesLE X) false X).card := by
  obtain ⟨K₀, hK₀⟩ := h2
  set κ : ℝ := 11 / 10
  have hpi := Real.pi_lt_d2
  set m := bConst * JConst * (1 - π * κ / 4) with hmd
  have hm0 : 0 < m := by
    apply mul_pos (mul_pos bConst_pos JConst_pos)
    simp only [κ]; linarith
  have hmax : max 0 (1 - π * κ / 4) = 1 - π * κ / 4 :=
    max_eq_right (by simp only [κ]; linarith)
  -- `K₀ > 0` from (2) at `y = 1`, once `𝒳` is nonempty; we take `K₁ = max K₀ 1`
  set K₁ := max K₀ 1
  have hK₁ : 0 < K₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨m / 2 * Real.log 2 ^ θ / K₁, by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity, fun res => ?_⟩
  have hev := hT 𝒳 red h1 ⟨θ, hθ, K₀, hK₀⟩ res κ (hK κ (by norm_num)) (m / 2) (by positivity)
  have hX := (tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop)
  filter_upwards [hev, (hX.eventually (eventually_ge_atTop (2 : ℝ))).filter_mono inf_le_left,
    mem_inf_of_right (mem_principal_self 𝒳)] with X hX1 hX2 hX3
  rw [hmax, ← hmd] at hX1
  set ER := ((missSet (sysOf red res X) (Nat.primesLE X) true X).card : ℝ)
  set EB := ((missSet (sysOf red res X) (Nat.primesLE X) false X).card : ℝ)
  set VR := Vprod (colourSet red X true) X
  set VB := Vprod (colourSet red X false) X
  have hXp : (0 : ℝ) < X := by linarith
  have hT0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- lower bounds for `V_R(X)` and `V_B(X)` from (2) at `y = 1`
  have hVlow : ∀ col, Real.log 2 ^ θ / (K₁ * Real.log X ^ θ) ≤
      Vprod (colourSet red X col) X := by
    intro col
    have h := hK₀ X hX3 col 1 le_rfl (by linarith)
    rw [Vprod_one, mul_one] at h
    have hV := Vprod_pos (colourSet red X col) X
    have h3 : 1 ≤ K₀ * (Real.log X / Real.log 2) ^ θ * Vprod (colourSet red X col) X := by
      rwa [div_le_iff₀ hV] at h
    have h4 : K₀ * (Real.log X / Real.log 2) ^ θ ≤ K₁ * (Real.log X / Real.log 2) ^ θ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h7 : 1 ≤ K₁ * (Real.log X / Real.log 2) ^ θ * Vprod (colourSet red X col) X :=
      h3.trans (mul_le_mul_of_nonneg_right h4 hV.le)
    rw [Real.div_rpow hT0.le hl2.le] at h7
    have hl2t : 0 < Real.log 2 ^ θ := by positivity
    rw [div_le_iff₀ (by positivity)]
    have e : K₁ * (Real.log X ^ θ / Real.log 2 ^ θ) * Vprod (colourSet red X col) X =
        Vprod (colourSet red X col) X * (K₁ * Real.log X ^ θ) / Real.log 2 ^ θ := by ring
    rwa [e, le_div_iff₀ hl2t, one_mul] at h7
  set v := Real.log 2 ^ θ / (K₁ * Real.log X ^ θ)
  have hv0 : 0 < v := by positivity
  have hR := hVlow true
  have hB := hVlow false
  have hER : ER / (X * VR) ≤ ER / (X * v) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hR hXp.le)
  have hEB : EB / (X * VB) ≤ EB / (X * v) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hB hXp.le)
  have hsum : m / 2 ≤ (ER + EB) / (X * v) := by
    have : normMiss red res X = ER / (X * VR) + EB / (X * VB) := rfl
    rw [add_div]; linarith
  rw [le_div_iff₀ (by positivity)] at hsum
  have e : m / 2 * Real.log 2 ^ θ / K₁ * X / Real.log X ^ θ = m / 2 * (X * v) := by
    simp only [v]; field_simp
  rw [e]; linarith

end Erdos467TwoPrimeCovers
