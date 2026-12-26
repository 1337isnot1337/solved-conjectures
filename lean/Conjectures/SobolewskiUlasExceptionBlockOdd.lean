module

public import Conjectures.SobolewskiUlasExceptionBlockScale

@[expose] public section
namespace SobolewskiUlasException

/-- Eventual exact scaling and divisibility at every admissible block scale
force the base to have trivial odd part. -/
theorem recursion_forces_power_two (m M : ℕ) (hm : 2 ≤ m) (D : ℕ → ℕ)
    (hbound : ∀ k : ℕ, 0 < D k ∧ D k ≤ M*m^k)
    (hdvd : ∀ k r : ℕ, 12 * 4^r ≤ m^k → 4^r ∣ D k)
    (hrec : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → D (k+1) = m * D k) :
    ∃ e : ℕ, m = 2^e := by
  obtain ⟨e, u, hu, he⟩ := twoPower_odd_part m (by omega)
  by_cases hu1 : u = 1
  · exact ⟨e, by simpa only [hu1, mul_one] using he⟩
  have hu2 : 2 ≤ u := by omega
  obtain ⟨K, hstep⟩ := hrec
  have hiter (j : ℕ) : D (K+j) = m^j * D K := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, hstep (K+j) (by omega), ih, pow_succ', mul_assoc]
  obtain ⟨j, hgrow⟩ := block_power_grows u (48*M) hu2
  have hlarge : 48*M < u^j := by
    have hle : 48*M ≤ 48*M*(j+1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact lt_of_le_of_lt hle (hgrow j le_rfl)
  obtain ⟨r, hr, hscale⟩ := select_block_scale (m^(K+j))
  have hfour : 4^r ∣ D (K+j) := by
    rcases hscale with hr0 | hrle
    · rw [hr0, pow_zero]
      exact one_dvd _
    · exact hdvd (K+j) r hrle
  have hodd : u^j % 2 = 1 := by
    rw [Nat.pow_mod, hu, one_pow]
    decide
  have hcop : Nat.Coprime 2 (u^j) := by
    change Nat.gcd 2 (u^j) = 1
    rw [Nat.gcd_rec 2 (u^j), hodd]
    decide
  have hcop4 : Nat.Coprime (4^r) (u^j) := by
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul]
    exact hcop.pow_left (2*r)
  have hoddD : u^j ∣ D (K+j) := by
    rw [hiter, he, mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hprod : 4^r * u^j ∣ D (K+j) :=
    hcop4.mul_dvd_of_dvd_of_dvd hfour hoddD
  obtain ⟨hpos, hupper⟩ := hbound (K+j)
  have hlower := Nat.le_of_dvd hpos hprod
  have hlt : D (K+j) < 4^r * u^j := by
    calc
      D (K+j) ≤ M*m^(K+j) := hupper
      _ ≤ M*(48*4^r) := Nat.mul_le_mul_left M hr.le
      _ = 4^r * (48*M) := by ring
      _ < 4^r * u^j := Nat.mul_lt_mul_of_pos_left hlarge (by positivity)
  exact False.elim ((Nat.not_lt_of_ge hlower) hlt)

end SobolewskiUlasException
