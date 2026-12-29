import Conjectures.ChowYuIndependentBases.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Log

/-!
# Chow–Yu in independent bases: valuations and Matveev's bound (`DIGITS.md` §2)

In `DIGITS.md` §2 the leading-digit argument needs two facts about the number
`W = (A/F) p^{r-T} q^{T-s}`:

* `W ≠ 1` once `r - T` and `s - T` are large compared with `T`: "two rows of the matrix of prime
  valuations of `p, q` are linearly independent over the rationals.  If `W = 1`, the two
  valuation equations would imply `r - T, s - T = O(T)`."  This is `exists_two_primes_det_ne_zero`
  and `pow_eq_bound` (with `log₂ A, log₂ F = O(T)`).
* Matveev's lower bound for `|W - 1|`, cited from Bugeaud, Mignotte and Siksek, *Annals of Math.*
  163 (2006), Theorem 9.4, over the rational field.  It is a published theorem that is not
  proved here; it is the explicit hypothesis `MatveevRational`.  `matveev_three` specializes it to
  the three numbers `p`, `q`, `A/F` as in `DIGITS.md`.
-/

namespace ChowYuIndependentBases

/-- Two primes whose valuation rows `(v_r(p), v_r(q))` are linearly independent. -/
theorem exists_two_primes_det_ne_zero {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hind : MulIndep p q) :
    ∃ r₁ r₂ : ℕ, ((p.factorization r₁ : ℤ) * q.factorization r₂ -
      (p.factorization r₂ : ℤ) * q.factorization r₁) ≠ 0 := by
  by_contra h
  push Not at h
  set r₀ := p.minFac with hr₀
  have hr₀p : r₀.Prime := Nat.minFac_prime (by omega)
  have ha₀ : 0 < p.factorization r₀ :=
    hr₀p.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd p)
  have hrow : ∀ r, (p.factorization r₀ : ℤ) * q.factorization r =
      (p.factorization r : ℤ) * q.factorization r₀ := fun r => by
    have := h r₀ r; linarith
  by_cases hb₀ : q.factorization r₀ = 0
  · -- then `q` has no prime factors
    have hq0 : q.factorization = 0 := by
      ext r
      have := hrow r
      rw [hb₀] at this
      simp only [Nat.cast_zero, mul_zero] at this
      have := (mul_eq_zero.mp this).resolve_left (by exact_mod_cast ha₀.ne')
      simpa using this
    rcases (Nat.factorization_eq_zero_iff' q).mp hq0 with h0 | h1 <;> omega
  · apply hind (q.factorization r₀) (p.factorization r₀) (Nat.pos_of_ne_zero hb₀) ha₀
    apply Nat.eq_of_factorization_eq (by positivity) (by positivity)
    intro r
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have := hrow r
    have : (q.factorization r₀ * p.factorization r : ℤ) = p.factorization r₀ * q.factorization r := by
      linarith
    exact_mod_cast this

lemma factorization_le_log {A r : ℕ} (hA : A ≠ 0) (hr : 2 ≤ r) :
    A.factorization r ≤ Nat.log 2 A := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ A.factorization r ≤ r ^ A.factorization r := Nat.pow_le_pow_left hr _
    _ ≤ A := Nat.le_of_dvd (Nat.pos_of_ne_zero hA) (Nat.ordProj_dvd A r)

/-- "`W = 1` forces `r - T, s - T = O(T)`": for multiplicatively independent `p, q ≥ 2` there is
`C` such that `A p^u = F q^v` with `A, F ≥ 1` implies `u + v ≤ C (log₂ A + log₂ F)`. -/
theorem pow_eq_bound {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hind : MulIndep p q) :
    ∃ C : ℕ, ∀ A F u v : ℕ, A ≠ 0 → F ≠ 0 → A * p ^ u = F * q ^ v →
      u + v ≤ C * (Nat.log 2 A + Nat.log 2 F) := by
  obtain ⟨r₁, r₂, hdet⟩ := exists_two_primes_det_ne_zero hp hq hind
  set a₁ := p.factorization r₁
  set a₂ := p.factorization r₂
  set b₁ := q.factorization r₁
  set b₂ := q.factorization r₂
  refine ⟨a₁ + a₂ + b₁ + b₂, fun A F u v hA hF heq => ?_⟩
  have hp0 : p ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  have hval : ∀ r, (A.factorization r : ℤ) + u * p.factorization r =
      F.factorization r + v * q.factorization r := by
    intro r
    have := congrArg (fun n => n.factorization r) heq
    simp only [Nat.factorization_mul hA (pow_ne_zero _ hp0), Nat.factorization_mul hF
      (pow_ne_zero _ hq0), Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul] at this
    exact_mod_cast this
  set L : ℕ := Nat.log 2 A + Nat.log 2 F
  -- bounds on the valuations of `A` and `F` at primes (the valuation at a non-prime is zero)
  have hvb : ∀ r, (A.factorization r : ℤ) ≤ L ∧ (F.factorization r : ℤ) ≤ L := by
    intro r
    by_cases hr : r.Prime
    · have h1 := factorization_le_log hA hr.two_le
      have h2 := factorization_le_log hF hr.two_le
      constructor <;> push_cast [L] <;> omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
  have e₁ := hval r₁
  have e₂ := hval r₂
  obtain ⟨hA₁, hF₁⟩ := hvb r₁
  obtain ⟨hA₂, hF₂⟩ := hvb r₂
  have hA₁' : (0 : ℤ) ≤ A.factorization r₁ := by positivity
  have hA₂' : (0 : ℤ) ≤ A.factorization r₂ := by positivity
  have hF₁' : (0 : ℤ) ≤ F.factorization r₁ := by positivity
  have hF₂' : (0 : ℤ) ≤ F.factorization r₂ := by positivity
  set D : ℤ := (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ with hD
  -- Cramer's rule
  have hu : D * u = b₂ * ((F.factorization r₁ : ℤ) - A.factorization r₁) -
      b₁ * ((F.factorization r₂ : ℤ) - A.factorization r₂) := by
    simp only [hD]; linear_combination (b₂ : ℤ) * e₁ - (b₁ : ℤ) * e₂
  have hv : D * v = a₂ * ((F.factorization r₁ : ℤ) - A.factorization r₁) -
      a₁ * ((F.factorization r₂ : ℤ) - A.factorization r₂) := by
    simp only [hD]; linear_combination (a₂ : ℤ) * e₁ - (a₁ : ℤ) * e₂
  have hD1 : 1 ≤ |D| := Int.one_le_abs hdet
  have hb : ∀ (x y : ℤ) (c₁ c₂ : ℤ), 0 ≤ x → 0 ≤ y → |c₁| ≤ L → |c₂| ≤ L →
      |x * c₁ - y * c₂| ≤ (x + y) * L := by
    intro x y c₁ c₂ hx hy h1 h2
    calc |x * c₁ - y * c₂| ≤ |x * c₁| + |y * c₂| := abs_sub _ _
      _ = x * |c₁| + y * |c₂| := by rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
      _ ≤ x * L + y * L := by gcongr
      _ = (x + y) * L := by ring
  have hc₁ : |(F.factorization r₁ : ℤ) - A.factorization r₁| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc₂ : |(F.factorization r₂ : ℤ) - A.factorization r₂| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
  have hU := hb b₂ b₁ _ _ (by positivity) (by positivity) hc₁ hc₂
  have hV := hb a₂ a₁ _ _ (by positivity) (by positivity) hc₁ hc₂
  rw [← hu] at hU
  rw [← hv] at hV
  have hu0 : (0 : ℤ) ≤ u := by positivity
  have hv0 : (0 : ℤ) ≤ v := by positivity
  have hU' : (u : ℤ) ≤ (b₂ + b₁) * L := by
    rw [abs_mul, abs_of_nonneg hu0] at hU; nlinarith
  have hV' : (v : ℤ) ≤ (a₂ + a₁) * L := by
    rw [abs_mul, abs_of_nonneg hv0] at hV; nlinarith
  have : (u : ℤ) + v ≤ ((a₁ + a₂ + b₁ + b₂ : ℕ) : ℤ) * (L : ℤ) := by push_cast; nlinarith
  exact_mod_cast this

/-- The absolute logarithmic height `h(x) = log max(|a|, b)` of a rational `x = a / b` in lowest
terms. -/
noncomputable def ratHeight (x : ℚ) : ℝ := Real.log (max |(x.num : ℝ)| (x.den : ℝ))

/-- **Matveev's theorem** over the rational field (`D = 1`), in the form of Bugeaud, Mignotte and
Siksek, *Classical and modular approaches to exponential Diophantine equations I*, Ann. of Math.
163 (2006), Theorem 9.4: for positive rationals `α₁, …, αₙ` and integers `b₁, …, bₙ` with
`Λ = α₁^{b₁} ⋯ αₙ^{bₙ} - 1 ≠ 0`,
`log |Λ| > -1.4 · 30^{n+3} · n^{4.5} · (1 + log B) · A₁ ⋯ Aₙ`
whenever `B ≥ max |bᵢ|` and `Aᵢ ≥ max(h(αᵢ), |log αᵢ|, 0.16)`.
This published theorem is assumed, not proved. -/
def MatveevRational : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℚ) (b : Fin n → ℤ) (B : ℝ) (Aw : Fin n → ℝ),
    (∀ i, 0 < α i) → (∀ i, (|b i| : ℝ) ≤ B) →
    (∀ i, max (ratHeight (α i)) (max |Real.log (α i)| 0.16) ≤ Aw i) →
    ∏ i, ((α i : ℝ)) ^ (b i) - 1 ≠ 0 →
    -1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * (1 + Real.log B) * ∏ i, Aw i <
      Real.log |∏ i, ((α i : ℝ)) ^ (b i) - 1|

lemma ratHeight_natCast (n : ℕ) (hn : 1 ≤ n) : ratHeight n = Real.log n := by
  unfold ratHeight
  simp only [Rat.num_natCast, Rat.den_natCast, Int.cast_natCast, Nat.cast_one]
  rw [abs_of_nonneg (Nat.cast_nonneg _), max_eq_left (by exact_mod_cast hn)]

lemma ratHeight_div_le (A F : ℕ) (hA : 1 ≤ A) (hF : 1 ≤ F) :
    ratHeight ((A : ℚ) / F) ≤ Real.log (max A F) := by
  unfold ratHeight
  have hF0 : (F : ℤ) ≠ 0 := by exact_mod_cast (show F ≠ 0 by omega)
  rw [Rat.natCast_div_eq_divInt]
  have hnum := Rat.num_dvd (A : ℤ) hF0
  have hden := Rat.den_dvd (A : ℤ) (F : ℤ)
  have h1 : |((Rat.divInt (A : ℤ) (F : ℤ)).num : ℤ)| ≤ A := by
    have := Int.le_of_dvd (by exact_mod_cast (show 0 < A by omega)) ((abs_dvd _ _).mpr hnum)
    exact this
  have h2 : ((Rat.divInt (A : ℤ) (F : ℤ)).den : ℤ) ≤ F :=
    Int.le_of_dvd (by exact_mod_cast (show 0 < F by omega)) hden
  have hpos : (0 : ℝ) < max |(((Rat.divInt (A : ℤ) (F : ℤ)).num : ℤ) : ℝ)|
      (((Rat.divInt (A : ℤ) (F : ℤ)).den : ℕ) : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast Rat.den_pos _) (le_max_right _ _)
  apply Real.log_le_log hpos
  apply max_le_max
  · rw [← Int.cast_abs]; exact_mod_cast h1
  · exact_mod_cast h2

/-- Matveev's bound for the three numbers `p, q, A/F` of `DIGITS.md` §2: there is `C₁` with
`log |(A/F) p^u q^{-v} - 1| > -C₁ (1 + log B) (1 + log max(A, F))` whenever this number is not
zero and `B ≥ max(u, v, 1)`. -/
theorem matveev_three (hM : MatveevRational) {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (A F u v : ℕ) (B : ℝ), 1 ≤ A → 1 ≤ F → (u : ℝ) ≤ B → (v : ℝ) ≤ B →
      1 ≤ B → (A : ℝ) / F * (p : ℝ) ^ u * ((q : ℝ) ^ v)⁻¹ - 1 ≠ 0 →
      -C₁ * (1 + Real.log B) * (1 + Real.log (max A F)) <
        Real.log |(A : ℝ) / F * (p : ℝ) ^ u * ((q : ℝ) ^ v)⁻¹ - 1| := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlp : 0 < Real.log p := Real.log_pos hpR
  have hlq : 0 < Real.log q := Real.log_pos hqR
  set K : ℝ := 1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K * ((Real.log p + 1) * (Real.log q + 1)), by positivity,
    fun A F u v B hA hF hu hv hB hne => ?_⟩
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hFR : (1 : ℝ) ≤ F := by exact_mod_cast hF
  have hmax : (1 : ℝ) ≤ max (A : ℝ) F := le_max_of_le_left hAR
  have hlogmax : 0 ≤ Real.log (max (A : ℝ) F) := Real.log_nonneg hmax
  set α : Fin 3 → ℚ := ![(p : ℚ), (q : ℚ), (A : ℚ) / F] with hα
  set b : Fin 3 → ℤ := ![(u : ℤ), -(v : ℤ), 1] with hb
  set Aw : Fin 3 → ℝ := ![Real.log p + 1, Real.log q + 1, 1 + Real.log (max (A : ℝ) F)] with hAw
  have hprod : ∏ i, ((α i : ℝ)) ^ (b i) = (A : ℝ) / F * (p : ℝ) ^ u * ((q : ℝ) ^ v)⁻¹ := by
    simp only [hα, hb, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Rat.cast_natCast, Rat.cast_div,
      zpow_natCast, zpow_neg, zpow_one]
    ring
  have hpos : ∀ i, 0 < α i := by
    intro i; fin_cases i <;> simp [hα] <;> positivity
  have hbB : ∀ i, (|b i| : ℝ) ≤ B := by
    intro i; fin_cases i <;> simp [hb] <;> linarith
  have hl3 : |Real.log ((A : ℝ) / F)| ≤ Real.log (max (A : ℝ) F) := by
    rw [Real.log_div (by positivity) (by positivity), abs_le]
    have h1 := Real.log_le_log (by positivity) (le_max_left (A : ℝ) F)
    have h2 := Real.log_le_log (by positivity) (le_max_right (A : ℝ) F)
    have h3 := Real.log_nonneg hAR
    have h4 := Real.log_nonneg hFR
    constructor <;> linarith
  have hh3 := ratHeight_div_le A F hA hF
  have hAwi : ∀ i, max (ratHeight (α i)) (max |Real.log (α i)| 0.16) ≤ Aw i := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · simp only [hα, hAw, Matrix.cons_val_zero, Rat.cast_natCast]
      rw [ratHeight_natCast p (by omega), abs_of_pos hlp]
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    · simp only [hα, hAw, Matrix.cons_val_succ, Matrix.cons_val_zero, Rat.cast_natCast]
      rw [ratHeight_natCast q (by omega), abs_of_pos hlq]
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    · simp only [hα, hAw, Matrix.cons_val_succ, Matrix.cons_val_zero, Rat.cast_div,
        Rat.cast_natCast]
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have h := hM 3 α b B Aw hpos hbB hAwi (by rw [hprod]; exact hne)
  rw [hprod] at h
  have hAwp : ∏ i, Aw i = (Real.log p + 1) * (Real.log q + 1) * (1 + Real.log (max (A : ℝ) F)) := by
    simp [hAw, Fin.prod_univ_three]
  rw [hAwp] at h
  have hn : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [hn] at h
  calc -(K * ((Real.log p + 1) * (Real.log q + 1))) * (1 + Real.log B) *
        (1 + Real.log (max (A : ℝ) F))
      = -1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (1 + Real.log B) *
          ((Real.log p + 1) * (Real.log q + 1) * (1 + Real.log (max (A : ℝ) F))) := by
        rw [hK]; ring
    _ < _ := h

end ChowYuIndependentBases
