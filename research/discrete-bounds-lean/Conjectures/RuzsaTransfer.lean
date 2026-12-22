import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Digit bins and quotient transfers

The congruence for neighboring digits uses the quotient correction of `near.md`.
-/

namespace RuzsaSlowBases

/-! ### 1. Digit bins determine outgoing carries (`setup.md` §3) -/

/-- Equal three-bin indices for each addend and equal residues after adding a common
carry determine the quotient by the base. -/
theorem bin_determines_carry {p x y x' y' inc : ℕ}
    (hp : 0 < p)
    (hbx : 3 * x / p = 3 * x' / p)
    (hby : 3 * y / p = 3 * y' / p)
    (hmod : (x + y + inc) % p = (x' + y' + inc) % p) :
    (x + y + inc) / p = (x' + y' + inc) / p := by
  have hbd : ∀ a b : ℕ, 3 * a / p = 3 * b / p →
      (-(p : ℤ) < 3 * ((a : ℤ) - (b : ℤ)) ∧ 3 * ((a : ℤ) - (b : ℤ)) < (p : ℤ)) := by
    intro a b hab
    have ha1 : (3 * a / p : ℤ) * p ≤ 3 * a := by
      exact_mod_cast Nat.div_mul_le_self (3 * a) p
    have ha2 : (3 * a : ℤ) < ((3 * a / p : ℤ) + 1) * p := by
      have h1 := Nat.div_add_mod (3 * a) p
      have h2 := Nat.mod_lt (3 * a) hp
      zify at h1 h2
      nlinarith
    have hb1 : (3 * b / p : ℤ) * p ≤ 3 * b := by
      exact_mod_cast Nat.div_mul_le_self (3 * b) p
    have hb2 : (3 * b : ℤ) < ((3 * b / p : ℤ) + 1) * p := by
      have h1 := Nat.div_add_mod (3 * b) p
      have h2 := Nat.mod_lt (3 * b) hp
      zify at h1 h2
      nlinarith
    have hq : (3 * a / p : ℤ) = (3 * b / p : ℤ) := by exact_mod_cast hab
    rw [hq] at ha1 ha2
    constructor <;> nlinarith
  obtain ⟨hx1, hx2⟩ := hbd x x' hbx
  obtain ⟨hy1, hy2⟩ := hbd y y' hby
  have hd1 := Nat.div_add_mod (x + y + inc) p
  have hd2 := Nat.div_add_mod (x' + y' + inc) p
  zify at hd1 hd2 hmod hp
  set q1 : ℤ := ((x : ℤ) + y + inc) / p
  set q2 : ℤ := ((x' : ℤ) + y' + inc) / p
  have hdiff : (x : ℤ) - x' + ((y : ℤ) - y') = p * (q1 - q2) := by linarith
  have hlo : -2 * (p : ℤ) < 3 * p * (q1 - q2) := by linarith
  have hhi : 3 * p * (q1 - q2) < 2 * (p : ℤ) := by linarith
  have hqeq : q1 = q2 := by nlinarith
  zify
  exact hqeq

/-! ### 2. Quotient correction and modulus transfer (`schedule.md` §5, `near.md` §3) -/

/-- Exact integer carry identity for splitting a modulus `L = ℓ * U`:
`a / ℓ + b / ℓ + f = (a + b) % L / ℓ + ((a + b) / L) * U`,
where `f = (a % ℓ + b % ℓ) / ℓ`. -/
theorem quotient_carry_identity {ℓ U a b : ℕ} (hℓ : 0 < ℓ) :
    a / ℓ + b / ℓ + (a % ℓ + b % ℓ) / ℓ =
      ((a + b) % (ℓ * U)) / ℓ + ((a + b) / (ℓ * U)) * U := by
  set L := ℓ * U
  have ha := Nat.div_add_mod a ℓ
  have hb := Nat.div_add_mod b ℓ
  have hf := Nat.div_add_mod (a % ℓ + b % ℓ) ℓ
  have hL := Nat.div_add_mod (a + b) L
  have ht := Nat.div_add_mod ((a + b) % L) ℓ
  have hmod_eq : (a % ℓ + b % ℓ) % ℓ = ((a + b) % L) % ℓ := by
    have h1 : (a + b) % L % ℓ = (a + b) % ℓ := Nat.mod_mod_of_dvd (a + b) (dvd_mul_right ℓ U)
    rw [h1, ← Nat.add_mod]
  have hmul : ℓ * (a / ℓ + b / ℓ + (a % ℓ + b % ℓ) / ℓ) =
      ℓ * (((a + b) % L) / ℓ + ((a + b) / L) * U) := by
    have hsum1 : a + b = ℓ * (a / ℓ + b / ℓ + (a % ℓ + b % ℓ) / ℓ) + (a % ℓ + b % ℓ) % ℓ := by
      linarith
    have hsum2 : a + b = ℓ * (((a + b) % L) / ℓ + ((a + b) / L) * U) + ((a + b) % L) % ℓ := by
      calc a + b = L * ((a + b) / L) + (a + b) % L := hL.symm
        _ = ℓ * U * ((a + b) / L) + (ℓ * (((a + b) % L) / ℓ) + ((a + b) % L) % ℓ) := by
            rw [ht]
        _ = ℓ * (((a + b) % L) / ℓ + ((a + b) / L) * U) + ((a + b) % L) % ℓ := by ring
    omega
  exact Nat.eq_of_mul_eq_mul_left hℓ hmul

/-- Deterministic quotient correction `C(l) = (inv * (l / ℓ)) % P` from `schedule.md` §5. -/
def qCorr (ℓ P inv l : ℕ) : ℕ := (inv * (l / ℓ)) % P

/-- Equation (4) of `near.md`:
`C(a) + C(b) + inv * f ≡ inv * (target / ℓ + e * U) [MOD P]`. -/
theorem transfer_congruence {ℓ U P inv a b : ℕ} (hℓ : 0 < ℓ) :
    (qCorr ℓ P inv a + qCorr ℓ P inv b + inv * ((a % ℓ + b % ℓ) / ℓ)) ≡
      inv * (((a + b) % (ℓ * U)) / ℓ + ((a + b) / (ℓ * U)) * U) [MOD P] := by
  have hid := quotient_carry_identity (ℓ := ℓ) (U := U) (a := a) (b := b) hℓ
  have hC1 : qCorr ℓ P inv a ≡ inv * (a / ℓ) [MOD P] := Nat.mod_modEq _ P
  have hC2 : qCorr ℓ P inv b ≡ inv * (b / ℓ) [MOD P] := Nat.mod_modEq _ P
  calc qCorr ℓ P inv a + qCorr ℓ P inv b + inv * ((a % ℓ + b % ℓ) / ℓ)
      ≡ inv * (a / ℓ) + inv * (b / ℓ) + inv * ((a % ℓ + b % ℓ) / ℓ) [MOD P] :=
        (hC1.add hC2).add_right _
    _ = inv * (a / ℓ + b / ℓ + (a % ℓ + b % ℓ) / ℓ) := by ring
    _ = inv * (((a + b) % (ℓ * U)) / ℓ + ((a + b) / (ℓ * U)) * U) := by rw [hid]

/-- Lifting identity (`schedule.md` §5): for `second = b + L * (extra + P * h_b)` with
`L = ℓ * U`, `b < L`, `extra < P`, and `inv * U ≡ 1 [MOD P]`, the new digit `z = (second / ℓ) % P`
satisfies `inv * z ≡ C(b) + extra [MOD P]`, recovering `extra` from `z` and `C(b)`. -/
theorem transfer_lift_digit {ℓ U P inv b extra h_b : ℕ}
    (hℓ : 0 < ℓ) (hinv : inv * U ≡ 1 [MOD P]) :
    inv * (((b + (ℓ * U) * (extra + P * h_b)) / ℓ) % P) ≡
      qCorr ℓ P inv b + extra [MOD P] := by
  have hdiv : (b + (ℓ * U) * (extra + P * h_b)) / ℓ = b / ℓ + U * (extra + P * h_b) := by
    have : b + (ℓ * U) * (extra + P * h_b) = b + ℓ * (U * (extra + P * h_b)) := by ring
    rw [this, Nat.add_mul_div_left _ _ hℓ]
  rw [hdiv]
  have h1 : inv * ((b / ℓ + U * (extra + P * h_b)) % P) ≡
      inv * (b / ℓ + U * (extra + P * h_b)) [MOD P] :=
    Nat.ModEq.mul_left inv (Nat.mod_modEq _ P)
  have h2 : inv * (b / ℓ + U * (extra + P * h_b)) =
      inv * (b / ℓ) + (inv * U) * extra + (inv * U * h_b) * P := by ring
  have h3 : inv * (b / ℓ) + (inv * U) * extra + (inv * U * h_b) * P ≡
      qCorr ℓ P inv b + 1 * extra + 0 [MOD P] := by
    have hC : inv * (b / ℓ) ≡ qCorr ℓ P inv b [MOD P] := (Nat.mod_modEq _ P).symm
    have hE : (inv * U) * extra ≡ 1 * extra [MOD P] := hinv.mul_right extra
    have hP : (inv * U * h_b) * P ≡ 0 [MOD P] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact dvd_mul_left P _
    exact (hC.add hE).add hP
  rw [h2] at h1
  simpa only [one_mul, add_zero] using h1.trans h3

/-- High-index transfer equation (3) of `near.md`:
for `first = a + L * h_a`, `second = b + L * (extra + P * h_b)`, `n = first + second`,
`e = (a + b) / L`, `w_a = h_a + C(a)`, `w_b = h_b`, we have
`w_a + P * w_b + extra + e = n / L + C(a)`. -/
theorem transfer_high_equation {L P a b h_a extra h_b C_a : ℕ} (hL : 0 < L) :
    let first := a + L * h_a
    let second := b + L * (extra + P * h_b)
    let n := first + second
    (h_a + C_a) + P * h_b + extra + (a + b) / L = n / L + C_a := by
  intro first second n
  have hn : n = (a + b) + L * (h_a + extra + P * h_b) := by
    dsimp [n, first, second]; ring
  rw [hn, Nat.add_mul_div_left _ _ hL]
  ring

/-- Neighbor recovery at a modulus transfer (`near.md` §3, `check.py:transfer`):
given `w_a = h_a + C(a)`, `n = first + second`, and the common target `target = n % L`,
the extra digit `z = (second / ℓ) % P` satisfies
`z + f ≡ U * (n / L - w_a) + target / ℓ [ZMOD P]` where `f ∈ {0, 1}`.
Thus for a fixed vertex on the smaller side (fixing `w_a`), at most 2 values of `z mod P`
are possible! -/
theorem transfer_neighbor_congruence {ℓ U P inv a b h_a extra h_b : ℕ}
    (hℓ : 0 < ℓ) (hU : 0 < U) (hinv : inv * U ≡ 1 [MOD P]) :
    let L := ℓ * U
    let first := a + L * h_a
    let second := b + L * (extra + P * h_b)
    let n := first + second
    let w_a := h_a + qCorr ℓ P inv a
    let z := (second / ℓ) % P
    let f := (a % ℓ + b % ℓ) / ℓ
    ((z : ℤ) + (f : ℤ) + (U : ℤ) * (w_a : ℤ)) ≡
      (U : ℤ) * ((n / L : ℕ) : ℤ) + (((n % L) / ℓ : ℕ) : ℤ) [ZMOD (P : ℤ)] := by
  intro L first second n w_a z f
  have hL : 0 < L := Nat.mul_pos hℓ hU
  have hn_mod : n % L = (a + b) % L := by
    have : n = (a + b) + L * (h_a + extra + P * h_b) := by dsimp [n, first, second]; ring
    rw [this, Nat.add_mul_mod_self_left]
  have hhigh := transfer_high_equation (L := L) (P := P) (a := a) (b := b)
    (h_a := h_a) (extra := extra) (h_b := h_b) (C_a := qCorr ℓ P inv a) hL
  have hlft := transfer_lift_digit (ℓ := ℓ) (U := U) (P := P) (inv := inv)
    (b := b) (extra := extra) (h_b := h_b) hℓ hinv
  have hcong := transfer_congruence (ℓ := ℓ) (U := U) (P := P) (inv := inv) (a := a) (b := b) hℓ
  -- Multiply both congruences by U (using U * inv ≡ 1 [MOD P]).
  have hUinv : ((U : ℤ) * (inv : ℤ)) ≡ 1 [ZMOD (P : ℤ)] := by
    have h1 : U * inv ≡ 1 [MOD P] := by simpa [mul_comm] using hinv
    exact_mod_cast h1
  have hzlift : (z : ℤ) ≡ (U : ℤ) * ((qCorr ℓ P inv b : ℤ) + (extra : ℤ)) [ZMOD (P : ℤ)] := by
    have h1 : ((U : ℤ) * (inv : ℤ)) * (z : ℤ) ≡ 1 * (z : ℤ) [ZMOD (P : ℤ)] :=
      hUinv.mul_right (z : ℤ)
    have h2 : (inv : ℤ) * (z : ℤ) ≡ (qCorr ℓ P inv b : ℤ) + (extra : ℤ) [ZMOD (P : ℤ)] := by
      exact_mod_cast hlft
    have h3 : (U : ℤ) * ((inv : ℤ) * (z : ℤ)) ≡
        (U : ℤ) * ((qCorr ℓ P inv b : ℤ) + (extra : ℤ)) [ZMOD (P : ℤ)] :=
      h2.mul_left (U : ℤ)
    simpa [mul_assoc] using h1.symm.trans (by simpa [mul_assoc] using h3)
  have hCsum : (U : ℤ) * ((qCorr ℓ P inv a : ℤ) + (qCorr ℓ P inv b : ℤ)) + (f : ℤ) ≡
      (((a + b) % L / ℓ : ℕ) : ℤ) + (U : ℤ) * (((a + b) / L : ℕ) : ℤ) [ZMOD (P : ℤ)] := by
    have h1 : (qCorr ℓ P inv a : ℤ) + (qCorr ℓ P inv b : ℤ) + (inv : ℤ) * (f : ℤ) ≡
        (inv : ℤ) * ((((a + b) % L / ℓ : ℕ) : ℤ) + (((a + b) / L : ℕ) : ℤ) * (U : ℤ))
        [ZMOD (P : ℤ)] := by exact_mod_cast hcong
    have h2 := h1.mul_left (U : ℤ)
    have h3 : (U : ℤ) * ((qCorr ℓ P inv a : ℤ) + (qCorr ℓ P inv b : ℤ) + (inv : ℤ) * (f : ℤ)) =
        (U : ℤ) * ((qCorr ℓ P inv a : ℤ) + (qCorr ℓ P inv b : ℤ)) +
        ((U : ℤ) * (inv : ℤ)) * (f : ℤ) := by ring
    have h4 : (U : ℤ) * ((inv : ℤ) * ((((a + b) % L / ℓ : ℕ) : ℤ) +
        (((a + b) / L : ℕ) : ℤ) * (U : ℤ))) =
        ((U : ℤ) * (inv : ℤ)) * ((((a + b) % L / ℓ : ℕ) : ℤ) +
        (U : ℤ) * (((a + b) / L : ℕ) : ℤ)) := by ring
    rw [h3, h4] at h2
    have hL1 := (Int.ModEq.refl ((U : ℤ) * ((qCorr ℓ P inv a : ℤ) + (qCorr ℓ P inv b : ℤ)))).add (hUinv.mul_right (f : ℤ))
    have hR1 := hUinv.mul_right ((((a + b) % L / ℓ : ℕ) : ℤ) + (U : ℤ) * (((a + b) / L : ℕ) : ℤ))
    simpa using (hL1.symm.trans h2).trans hR1
  have hhighZ : (w_a : ℤ) + (P : ℤ) * (h_b : ℤ) + (extra : ℤ) + (((a + b) / L : ℕ) : ℤ) =
      ((n / L : ℕ) : ℤ) + (qCorr ℓ P inv a : ℤ) := by
    dsimp [w_a, n, first, second] at hhigh ⊢
    exact_mod_cast hhigh
  have hP0 : (U : ℤ) * ((P : ℤ) * (h_b : ℤ)) ≡ 0 [ZMOD (P : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]
    exact ⟨(U : ℤ) * (h_b : ℤ), by ring⟩
  -- Combine: z + f + U*w_a ≡ U*(C_b + extra) + f + U*w_a
  --         = U*(C_a + C_b) + f + U*(w_a + extra - C_a)
  --         ≡ target/ℓ + U*e + U*(n/L - e - P*h_b) ≡ target/ℓ + U*(n/L) [ZMOD P]
  have hstep1 : (z : ℤ) + (f : ℤ) + (U : ℤ) * (w_a : ℤ) ≡
      ((U : ℤ) * ((qCorr ℓ P inv a : ℤ) + (qCorr ℓ P inv b : ℤ)) + (f : ℤ)) +
      (U : ℤ) * ((w_a : ℤ) + (extra : ℤ) - (qCorr ℓ P inv a : ℤ)) [ZMOD (P : ℤ)] := by
    have := (hzlift.add_right (f : ℤ)).add_right ((U : ℤ) * (w_a : ℤ))
    convert this using 1
    ring
  have hstep2 : ((U : ℤ) * ((qCorr ℓ P inv a : ℤ) + (qCorr ℓ P inv b : ℤ)) + (f : ℤ)) +
      (U : ℤ) * ((w_a : ℤ) + (extra : ℤ) - (qCorr ℓ P inv a : ℤ)) ≡
      ((((a + b) % L / ℓ : ℕ) : ℤ) + (U : ℤ) * (((a + b) / L : ℕ) : ℤ)) +
      (U : ℤ) * ((w_a : ℤ) + (extra : ℤ) - (qCorr ℓ P inv a : ℤ)) [ZMOD (P : ℤ)] :=
    hCsum.add_right _
  have halg : ((((a + b) % L / ℓ : ℕ) : ℤ) + (U : ℤ) * (((a + b) / L : ℕ) : ℤ)) +
      (U : ℤ) * ((w_a : ℤ) + (extra : ℤ) - (qCorr ℓ P inv a : ℤ)) +
      (U : ℤ) * ((P : ℤ) * (h_b : ℤ)) =
      (U : ℤ) * ((n / L : ℕ) : ℤ) + (((n % L) / ℓ : ℕ) : ℤ) := by
    rw [hn_mod]
    linarith [congrArg (fun t => (U : ℤ) * t) hhighZ]
  have hstep3 : ((((a + b) % L / ℓ : ℕ) : ℤ) + (U : ℤ) * (((a + b) / L : ℕ) : ℤ)) +
      (U : ℤ) * ((w_a : ℤ) + (extra : ℤ) - (qCorr ℓ P inv a : ℤ)) ≡
      (U : ℤ) * ((n / L : ℕ) : ℤ) + (((n % L) / ℓ : ℕ) : ℤ) [ZMOD (P : ℤ)] := by
    rw [← halg]
    exact (show _ ≡ _ [ZMOD (P : ℤ)] from by
      simpa only [add_zero] using hP0.symm.add_left
        (((((a + b) % L / ℓ : ℕ) : ℤ) + (U : ℤ) * (((a + b) / L : ℕ) : ℤ)) +
          (U : ℤ) * ((w_a : ℤ) + (extra : ℤ) - (qCorr ℓ P inv a : ℤ))))
  exact (hstep1.trans hstep2).trans hstep3

/-! ### 3. Orbit difference reduction (`lists.md` §2–3, `check.py:reduce_differences`) -/

/-- Exact decoding of ordinary-representative differences along an orbit:
given `m > 0`, `first : ℕ`, and modular offset `d = v % m`, the integer difference
`((first + v) % m : ℤ) - (first % m : ℤ)` equals `d - m` if `d ≥ m - first % m` and `d` otherwise. -/
theorem reduce_difference_eq {m : ℕ} (hm : 0 < m) (first v : ℕ) :
    (((first + v) % m : ℕ) : ℤ) - ((first % m : ℕ) : ℤ) =
      if m - first % m ≤ v % m then ((v % m : ℕ) : ℤ) - (m : ℤ) else ((v % m : ℕ) : ℤ) := by
  have h1 : first % m < m := Nat.mod_lt first hm
  have h2 : v % m < m := Nat.mod_lt v hm
  have hadd : (first + v) % m = (first % m + v % m) % m := Nat.add_mod first v m
  rw [hadd]
  split_ifs with hge
  · have hsum : first % m + v % m = m + (first % m + v % m - m) := by omega
    have hlt : first % m + v % m - m < m := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
    omega
  · have hlt : first % m + v % m < m := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

end RuzsaSlowBases
