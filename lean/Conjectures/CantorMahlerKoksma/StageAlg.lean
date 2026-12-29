import Conjectures.CantorMahlerKoksma.Mobius

/-!
# The algebraic numbers used in one stage

At scale `X = b^x` a stage starts with a rational `r = P/(M b^t)` with `P` prime to `b`. In degree
`k ≥ 2` we use `Y = b^y`, `B = 1 + b^z`, `Z = (Y^k + a)^(1/k)` and one of
`r + c B (Z - Y)/X` and `r + c/(X - B Z)`. Both have splitting data with constants that do not depend
on the stage.
-/

namespace CantorMahlerKoksma

open Polynomial Filter Topology

noncomputable section

/-- The integers of one stage, with rounding errors at most `L`. -/
structure StageData (b k M : ℕ) (L u δ : ℝ) (x y z t P : ℕ) : Prop where
  hy : |(y : ℝ) - δ / k * x| ≤ L
  hz : |(z : ℝ) - (1 - 1 / k) * δ * x| ≤ L
  ht : |(t : ℝ) - u * x| ≤ L
  cop : P.Coprime b
  le : P ≤ M * b ^ t

/-- The rational number at the start of a stage. -/
def startRat (b M t P : ℕ) : ℝ := (P : ℝ) / (M * (b : ℝ) ^ t)

/-- `Z = (Y^k + a)^(1/k)` for `Y = b^y`. -/
def rootZ (b k a y : ℕ) : ℝ := (b : ℝ) ^ y * radical k a (((b : ℝ) ^ y) ^ k)

/-- The algebraic number of the first row. -/
def alphaOne (b k a c M x y z t P : ℕ) : ℝ :=
  startRat b M t P + c * (1 + (b : ℝ) ^ z) * (rootZ b k a y - (b : ℝ) ^ y) / (b : ℝ) ^ x

/-- The algebraic number of the second row. -/
def alphaTwo (b k a c M x y z t P : ℕ) : ℝ :=
  startRat b M t P + c / ((b : ℝ) ^ x - (1 + (b : ℝ) ^ z) * rootZ b k a y)

theorem startRat_mem {b M t P : ℕ} (h : P ≤ M * b ^ t) :
    0 ≤ startRat b M t P ∧ startRat b M t P ≤ 1 := by
  refine ⟨by unfold startRat; positivity, div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)⟩

theorem rootZ_pow {b k a y : ℕ} (hb : 0 < b) (hk : 0 < k) :
    rootZ b k a y ^ k = (((b ^ y) ^ k + a : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [rootZ, mul_pow, radical_pow hk a (by positivity)]
  push_cast; field_simp

theorem rootZ_bounds {b k a y : ℕ} (hb : 0 < b) (hk : 0 < k) :
    (b : ℝ) ^ y ≤ rootZ b k a y ∧ rootZ b k a y ≤ (1 + a) * (b : ℝ) ^ y := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : (1 : ℝ) ≤ ((b : ℝ) ^ y) ^ k := one_le_pow₀ (one_le_pow₀ hb')
  constructor
  · exact le_mul_of_one_le_right (by positivity) (one_le_radical a (by positivity))
  · rw [rootZ, mul_comm]
    exact mul_le_mul_of_nonneg_right (radical_le hk a h1) (by positivity)

/-- The size of `B Z`. -/
theorem size_BZ {b k a : ℕ} (hb : 2 ≤ b) (hk : 0 < k) (δ L : ℝ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ {M x y z t P : ℕ} {u : ℝ}, StageData b k M L u δ x y z t P →
      (b : ℝ) ^ (δ * x - κ) ≤ (1 + (b : ℝ) ^ z) * rootZ b k a y ∧
        (1 + (b : ℝ) ^ z) * rootZ b k a y ≤ (b : ℝ) ^ (δ * x + κ) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  obtain ⟨κ1, h0, h1⟩ := exists_rpow_ge hb1 (2 * (1 + a))
  refine ⟨κ1 + 2 * |L|, by positivity, fun {M x y z t P u} h => ?_⟩
  obtain ⟨z1, z2⟩ := rootZ_bounds (a := a) (y := y) (by omega : 0 < b) hk
  have hyz : |(y : ℝ) + z - δ * x| ≤ 2 * |L| := by
    have e : (y : ℝ) + z - δ * x = (y - δ / k * x) + (z - (1 - 1 / k) * δ * x) := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith [h.hy, h.hz, le_abs_self L]
  rw [abs_le] at hyz
  constructor
  · calc (b : ℝ) ^ (δ * x - (κ1 + 2 * |L|)) ≤ (b : ℝ) ^ ((z : ℝ) + y) :=
        Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith)
      _ = (b : ℝ) ^ z * (b : ℝ) ^ y := by rw [Real.rpow_add hb0, Real.rpow_natCast, Real.rpow_natCast]
      _ ≤ _ := by gcongr; linarith
  · have h2 : (1 : ℝ) ≤ (b : ℝ) ^ z := one_le_pow₀ hb1.le
    have h3 : 0 ≤ rootZ b k a y := le_trans (by positivity) z1
    calc _ ≤ (2 * (b : ℝ) ^ z) * ((1 + a) * (b : ℝ) ^ y) :=
          mul_le_mul (by linarith) z2 h3 (by positivity)
      _ = 2 * (1 + a) * ((b : ℝ) ^ z * (b : ℝ) ^ y) := by ring
      _ ≤ (b : ℝ) ^ κ1 * (b : ℝ) ^ ((z : ℝ) + y) := by
          rw [Real.rpow_add hb0, Real.rpow_natCast, Real.rpow_natCast]; gcongr
      _ = (b : ℝ) ^ (κ1 + (z + y)) := (Real.rpow_add hb0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith)

/-- Nontrivial roots of unity stay away from `1`. -/
theorem unity_gap {b : ℝ} (hb : 1 < b) {k : ℕ} (hk : 0 < k) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ ζ : ℂ, ζ ^ k = 1 → ‖ζ‖ = 1 ∧ (ζ ≠ 1 → b ^ (-κ) ≤ ‖ζ - 1‖) := by
  have hfin : {ζ : ℂ | ζ ^ k = 1}.Finite := by
    refine (nthRootsFinset k (1 : ℂ)).finite_toSet.subset fun ζ hζ => ?_
    exact (mem_nthRootsFinset hk 1).2 hζ
  obtain ⟨κ, h0, h1⟩ := exists_rpow_ge hb (∑ ζ ∈ hfin.toFinset, ‖ζ - 1‖⁻¹)
  refine ⟨κ, h0, fun ζ hζ => ⟨?_, fun hne => ?_⟩⟩
  · exact Complex.norm_eq_one_of_pow_eq_one hζ hk.ne'
  · have h2 : 0 < ‖ζ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have h3 : ‖ζ - 1‖⁻¹ ≤ b ^ κ := (Finset.single_le_sum (f := fun ζ : ℂ => ‖ζ - 1‖⁻¹)
      (fun _ _ => by positivity) (hfin.mem_toFinset.2 hζ)).trans h1
    rw [Real.rpow_neg (by linarith)]
    exact inv_le_of_inv_le₀ h2 h3

theorem coprime_one_add_pow {b z : ℕ} (hz : z ≠ 0) : (1 + b ^ z).Coprime b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
  rw [pow_succ, Nat.coprime_add_mul_right_left]; simp

/-- Common divisors of the constant coefficient and a power of `b` divide `a`. -/
theorem local_const {b k a τ y : ℕ} (hk : 0 < k) {p0 p1 : ℤ} {q0 q1 : ℤ} (h0 : (b : ℤ) ^ τ ∣ p0)
    (hy : τ ≤ y) (hp1 : p1.natAbs.Coprime b) {h : ℕ} (hb : h ∣ b ^ τ)
    (hc : (C (h : ℤ)) ∣ mobPoly k (((b ^ y) ^ k + a : ℕ) : ℤ) p0 p1 q0 q1) : h ∣ a := by
  have h1 : (h : ℤ) ∣ (-p0) ^ k - (((b ^ y) ^ k + a : ℕ) : ℤ) * p1 ^ k := by
    have := (C_dvd_iff_dvd_coeff _ _).1 hc 0
    rw [coeff_zero_eq_eval_zero, mobPoly] at this
    simpa using this
  have hbZ : (h : ℤ) ∣ (b : ℤ) ^ τ := by exact_mod_cast hb
  have h2 : (h : ℤ) ∣ (-p0) ^ k := by
    refine dvd_pow ?_ hk.ne'
    exact (dvd_neg.2 (hbZ.trans h0))
  have h3 : (h : ℤ) ∣ (((b ^ y) ^ k + a : ℕ) : ℤ) * p1 ^ k := by
    have := dvd_sub h2 h1; simpa using this
  have h4 : (h : ℤ) ∣ ((b : ℤ) ^ y) ^ k * p1 ^ k :=
    Dvd.dvd.mul_right (dvd_pow (hbZ.trans (pow_dvd_pow _ hy)) hk.ne') _
  have h5 : (h : ℤ) ∣ (a : ℤ) * p1 ^ k := by
    have := dvd_sub h3 h4
    have e : (((b ^ y) ^ k + a : ℕ) : ℤ) * p1 ^ k - ((b : ℤ) ^ y) ^ k * p1 ^ k = a * p1 ^ k := by
      push_cast; ring
    rwa [e] at this
  have h6 : h.Coprime (p1 ^ k).natAbs := by
    rw [Int.natAbs_pow]
    exact Nat.Coprime.coprime_dvd_left hb (Nat.Coprime.pow _ _ hp1.symm)
  have h7 := Int.natAbs_dvd_natAbs.2 h5
  rw [Int.natAbs_mul] at h7
  simp only [Int.natAbs_natCast] at h7
  exact h6.dvd_of_dvd_mul_right h7

/-- Large multiples of a positive slope. -/
theorem slope_ge {ε : ℝ} (hε : 0 < ε) (C : ℝ) : ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x → C ≤ ε * x := by
  obtain ⟨n, hn⟩ := exists_nat_ge (C / ε)
  refine ⟨n, fun x hx => ?_⟩
  have : (n : ℝ) ≤ x := by exact_mod_cast hx
  rw [div_le_iff₀ hε] at hn
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **First row.** Height exponent `k` and separation exponent `1 - δ`. -/
theorem split_one {b k a c M : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) (ha : 0 < a) (hc : c.Coprime b)
    (hc0 : 0 < c) (hM : M.Coprime b) (hM0 : 0 < M) {L u δ : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∃ x0 : ℕ, ∀ x y z t P : ℕ, x0 ≤ x → StageData b k M L u δ x y z t P →
      (∃ p : ℕ, p.Prime ∧ p ∣ (b ^ y) ^ k + a ∧ ¬ p ^ 2 ∣ (b ^ y) ^ k + a) →
      ∃ Z D N g, Split b k k (1 - δ) κ x (alphaOne b k a c M x y z t P)
        (intMinpoly (alphaOne b k a c M x y z t P)) Z D N g := by
  have hk0 : 0 < k := by omega
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc0
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  obtain ⟨κ1, k10, hsize⟩ := size_BZ (a := a) hb hk0 δ L
  obtain ⟨κ2, k20, hgap⟩ := unity_gap hb1 hk0
  obtain ⟨κ3, k30, hκ3⟩ := exists_rpow_ge hb1 (M : ℝ)
  obtain ⟨κ4, k40, hκ4⟩ := exists_rpow_ge hb1 (2 * c : ℝ)
  obtain ⟨κ5, k50, hκ5⟩ := exists_rpow_ge hb1 (1 + 2 * c * (b : ℝ) ^ κ1 : ℝ)
  obtain ⟨κ6, k60, hκ6⟩ := exists_rpow_ge hb1 ((M ^ k * a : ℕ) : ℝ)
  obtain ⟨x1, hx1⟩ := slope_ge (ε := 1 / 2) (by norm_num) (L + a + 1)
  obtain ⟨x2, hx2⟩ := slope_ge (ε := δ / k) (by positivity) (L + a + 1)
  refine ⟨κ1 + κ2 + κ3 + κ4 + κ5 + κ6, by positivity, max x1 x2,
    fun x y z t P hx h ⟨p, hp, hp1, hp2⟩ => ?_⟩
  set κ := κ1 + κ2 + κ3 + κ4 + κ5 + κ6 with hκ
  have mono : ∀ {r s : ℝ}, r ≤ s → (b : ℝ) ^ r ≤ (b : ℝ) ^ s := fun h =>
    Real.rpow_le_rpow_of_exponent_le hb1.le h
  have hL1 := hx1 x (by omega)
  have hL2 := hx2 x (by omega)
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have hxt : t + a + 1 ≤ x := by
    have := (abs_le.1 h.ht).2
    have h2 : (t : ℝ) + a + 1 ≤ x := by nlinarith
    exact_mod_cast h2
  have hya : a + 1 ≤ y := by
    have := (abs_le.1 h.hy).1
    have h2 : (a : ℝ) + 1 ≤ y := by linarith
    exact_mod_cast h2
  have hz0 : z ≠ 0 := by
    have := (abs_le.1 h.hz).1
    have h3 : (1 : ℝ) / k ≤ 1 / 2 := by gcongr
    have h4 : δ / k * x ≤ (1 - 1 / k) * δ * x := by
      have : δ / k ≤ (1 - 1 / k) * δ := by
        rw [div_eq_mul_one_div]; nlinarith
      gcongr
    have h2 : (1 : ℝ) ≤ z := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    intro h0; rw [h0] at h2; norm_num at h2
  set Z := rootZ b k a y with hZdef
  set B : ℝ := 1 + (b : ℝ) ^ z with hB
  set X : ℝ := (b : ℝ) ^ x with hX
  have hXr : X = (b : ℝ) ^ (x : ℝ) := (Real.rpow_natCast _ _).symm
  have hX0 : 0 < X := by positivity
  have hB0 : 0 < B := by positivity
  obtain ⟨zb1, zb2⟩ := rootZ_bounds (a := a) (y := y) (by omega : 0 < b) hk0
  have hY0 : 0 < (b : ℝ) ^ y := by positivity
  have hZ0 : 0 < Z := hY0.trans_le zb1
  obtain ⟨s1, s2⟩ := hsize h
  set α := alphaOne b k a c M x y z t P with hα
  let p0 : ℤ := P * b ^ (x - t) - M * c * (1 + b ^ z) * b ^ y
  let p1 : ℤ := M * c * (1 + b ^ z)
  let q0 : ℤ := M * b ^ x
  have ep0 : (p0 : ℝ) = M * X * startRat b M t P - M * c * B * (b : ℝ) ^ y := by
    have : (b : ℝ) ^ x = (b : ℝ) ^ (x - t) * (b : ℝ) ^ t := by rw [← pow_add]; congr 1; omega
    simp only [p0, startRat, hX, hB]
    push_cast
    rw [this]; field_simp
  have ep1 : (p1 : ℝ) = M * c * B := by simp [p1, hB]
  have eq0 : (q0 : ℝ) = M * X := by simp [q0, hX]
  have hrel : α * ((q0 : ℝ) + ((0 : ℤ) : ℝ) * Z) = p0 + p1 * Z := by
    rw [ep0, ep1, eq0, hα, alphaOne]
    simp only [Int.cast_zero, zero_mul, add_zero]
    rw [← hB, ← hX, ← hZdef]; field_simp; ring
  have hn := rootZ_pow (a := a) (y := y) (by omega : 0 < b) hk0
  have hirr := irreducible_pow_sub hk0 hp hp1 hp2
  obtain ⟨halg, hdeg⟩ := algDegree_mobius hirr hk0 hn (p0 := p0) (p1 := p1) (q0 := q0) (q1 := 0)
    (by
      simp only [mul_zero, sub_zero]
      have h1 : (0 : ℤ) < p1 := by simp only [p1]; positivity
      have h2 : (0 : ℤ) < q0 := by simp only [q0]; positivity
      positivity) (by rw [eq0]; simp; constructor <;> positivity) hrel
  have hBn : (1 + b ^ z).Coprime b := coprime_one_add_pow hz0
  have hp1c : p1.natAbs.Coprime b := by
    have : p1.natAbs = M * c * (1 + b ^ z) := by
      have : p1 = ((M * c * (1 + b ^ z) : ℕ) : ℤ) := by simp only [p1]; push_cast; ring
      rw [this, Int.natAbs_natCast]
    rw [this]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left hM hc) hBn
  have hdiff : ∀ ζ : ℂ, ((p0 : ℂ) + ζ * Z * p1) / ((q0 : ℂ) + ζ * Z * (0 : ℤ)) - α =
      ((c * (B * Z) / X : ℝ) : ℂ) * (ζ - 1) := by
    intro ζ
    have h1 : (p0 : ℂ) = ((M * X * startRat b M t P - M * c * B * (b : ℝ) ^ y : ℝ) : ℂ) := by
      rw [← ep0]; simp
    have h2 : (p1 : ℂ) = ((M * c * B : ℝ) : ℂ) := by rw [← ep1]; simp
    have h3 : (q0 : ℂ) = ((M * X : ℝ) : ℂ) := by rw [← eq0]; simp
    have hXC : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
    have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
    rw [h1, h2, h3, hα, alphaOne, ← hB, ← hX, ← hZdef]
    push_cast
    field_simp
    ring
  have hwX1 : (b : ℝ) ^ (-(1 - δ) * x - κ1) ≤ B * Z / X := by
    rw [le_div_iff₀ hX0, hXr, ← Real.rpow_add hb0]
    refine le_trans (le_of_eq ?_) s1; congr 1; ring
  have hwX2 : B * Z / X ≤ (b : ℝ) ^ (-(1 - δ) * x + κ1) := by
    rw [div_le_iff₀ hX0, hXr, ← Real.rpow_add hb0]
    refine s2.trans (le_of_eq ?_); congr 1; ring
  have hnormD : ∀ ζ : ℂ, ‖(q0 : ℂ) + ζ * Z * (0 : ℤ)‖ = M * X := by
    intro ζ
    have : (q0 : ℂ) = ((M * X : ℝ) : ℂ) := by rw [← eq0]; simp
    rw [this, Int.cast_zero, mul_zero, add_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hAk : (k : ℝ) / k * x = x := by field_simp
  suffices H : ∃ g, Split b k k (1 - δ) κ x α (intMinpoly α) (nthRootsFinset k (1 : ℂ))
      (fun ζ => (q0 : ℂ) + ζ * Z * (0 : ℤ)) (fun ζ => (p0 : ℂ) + ζ * Z * p1) g from
    ⟨_, _, _, H⟩
  refine split_mobius hb1 hk0 (n := (b ^ y) ^ k + a) hn hrel halg hdeg (γ := M ^ k * a) ?_
    (by positivity) (hκ6.trans (mono (by linarith))) ?_ ?_ ?_ ?_
  · intro g hg
    refine dvd_of_local (E := x * k) (τ := a) (b := b) ha ?_ (fun h' h1 h2 => ?_) Nat.lt_two_pow_self
    · have h1 := (C_dvd_iff_dvd_coeff _ _).1 hg k
      rw [mobPoly_coeff_top hk0] at h1
      have h3 := Int.natAbs_dvd_natAbs.2 h1
      have h4 : (q0 ^ k).natAbs = M ^ k * b ^ (x * k) := by
        have : q0 = ((M * b ^ x : ℕ) : ℤ) := by simp [q0]
        rw [this, Int.natAbs_pow, Int.natAbs_natCast, mul_pow, pow_mul]
      rwa [h4] at h3
    · refine local_const hk0 (q0 := q0) (q1 := 0) (p0 := p0) (p1 := p1) (y := y) ?_ (by omega) hp1c h2 ?_
      · refine dvd_sub (Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _)
          (Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _)
      · refine (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_
        have h5 := (C_dvd_iff_dvd_coeff _ _).1 hg i
        exact (Int.natCast_dvd.2 h1).trans h5
  · intro ζ _
    rw [hnormD, hAk, hXr]
    refine (mono (by linarith : (x : ℝ) - κ ≤ x)).trans (le_mul_of_one_le_left (by positivity) hMR)
  · intro ζ _
    rw [hnormD, hAk, hXr, Real.rpow_add hb0, mul_comm]
    gcongr
    exact hκ3.trans (mono (by linarith))
  · intro ζ hζ
    have h1 := hnormD ζ
    have hne : (q0 : ℂ) + ζ * Z * (0 : ℤ) ≠ 0 := by
      rw [← norm_pos_iff, h1]; positivity
    rw [← div_le_iff₀ (norm_pos_iff.2 hne), ← norm_div]
    have h2 : ((p0 : ℂ) + ζ * Z * p1) / ((q0 : ℂ) + ζ * Z * (0 : ℤ)) =
        ((startRat b M t P : ℝ) : ℂ) + ((c * (B * Z) / X : ℝ) : ℂ) * ζ -
          ((c * B * (b : ℝ) ^ y / X : ℝ) : ℂ) := by
      have := hdiff ζ
      rw [sub_eq_iff_eq_add] at this
      rw [this, hα, alphaOne, ← hB, ← hX, ← hZdef]; push_cast; ring
    obtain ⟨r0, r1⟩ := startRat_mem h.le
    have h3 : B * Z / X ≤ (b : ℝ) ^ κ1 := hwX2.trans (mono (by nlinarith))
    have h4 : c * B * (b : ℝ) ^ y / X ≤ c * (B * Z) / X := by
      rw [← mul_assoc]; gcongr
    rw [h2]
    calc _ ≤ ‖((startRat b M t P : ℝ) : ℂ)‖ + ‖((c * (B * Z) / X : ℝ) : ℂ) * ζ‖ +
          ‖((c * B * (b : ℝ) ^ y / X : ℝ) : ℂ)‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ = startRat b M t P + c * (B * Z) / X + c * B * (b : ℝ) ^ y / X := by
          rw [norm_mul, (hgap ζ hζ).1, mul_one, Complex.norm_real, Complex.norm_real,
            Complex.norm_real, Real.norm_of_nonneg r0, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity)]
      _ ≤ 1 + 2 * c * (B * Z / X) := by
          have h5 : c * (B * Z) / X = c * (B * Z / X) := mul_div_assoc _ _ _
          rw [h5] at h4 ⊢; linarith
      _ ≤ 1 + 2 * c * (b : ℝ) ^ κ1 := by gcongr
      _ ≤ _ := hκ5.trans (mono (by linarith))
  · intro ζ hζ hne
    obtain ⟨g1, g2⟩ := hgap ζ hζ
    have hc' : 0 ≤ c * (B * Z) / X := by positivity
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc', mul_div_assoc]
    constructor
    · calc _ ≤ (b : ℝ) ^ (-(1 - δ) * x - κ1) * (b : ℝ) ^ (-κ2) := by
            rw [← Real.rpow_add hb0]; exact mono (by linarith)
        _ ≤ (c * (B * Z / X)) * ‖ζ - 1‖ := by
            gcongr
            · exact hwX1.trans (le_mul_of_one_le_left (by positivity) hcR)
            · exact g2 hne
    · have : ‖ζ - 1‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_; rw [g1, norm_one]; norm_num
      calc _ ≤ (c * (b : ℝ) ^ (-(1 - δ) * x + κ1)) * 2 := by gcongr
        _ = (2 * c) * (b : ℝ) ^ (-(1 - δ) * x + κ1) := by ring
        _ ≤ (b : ℝ) ^ κ4 * (b : ℝ) ^ (-(1 - δ) * x + κ1) := by gcongr
        _ = (b : ℝ) ^ (κ4 + (-(1 - δ) * x + κ1)) := (Real.rpow_add hb0 _ _).symm
        _ ≤ _ := mono (by linarith)

end

end CantorMahlerKoksma
