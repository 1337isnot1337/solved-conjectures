import Conjectures.GilbreathPrimeWindowSieve.Defs

/-!
# Arbitrarily large exact lacunary windows

From Theorem 1 of Banks–Freiberg–Turnage-Butterbaugh (the hypothesis
`BFTConsecutivePrimesInTuples`) applied to the offsets `L B^j`, we obtain, for every `m ≥ 2`,
`q ≥ 1` and threshold `A`, infinitely many strings of `m + 1` consecutive odd primes whose
normalized gap triangle has all entries `≥ A`, all positive-depth entries divisible by `q`, and
every positive-depth absolute difference equal to right parent minus left parent.
-/

namespace GilbreathPrimeWindowSieve

open Finset

/-- Signed forward differences `Δ_d z_u`. -/
def fwd (z : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, u => z u
  | d + 1, u => fwd z d (u + 1) - fwd z d u

theorem dvd_fwd {z : ℕ → ℤ} {c : ℤ} (h : ∀ u, c ∣ z u) : ∀ d u, c ∣ fwd z d u := by
  intro d
  induction d with
  | zero => exact h
  | succ d ih => intro u; exact dvd_sub (ih _) (ih _)

/-- For a lacunary list (`B z_u ≤ z_{u+1}`), `B |Δ_d z_u - z_{u+d}| ≤ (2^d - 1) z_{u+d}`. -/
theorem fwd_bound {z : ℕ → ℤ} {B : ℤ} {m : ℕ} (hB : 1 ≤ B) (hz : ∀ u, 0 ≤ z u)
    (hlac : ∀ u, u < m → B * z u ≤ z (u + 1)) :
    ∀ d u, u + d ≤ m → B * |fwd z d u - z (u + d)| ≤ (2 ^ d - 1) * z (u + d) := by
  intro d
  induction d with
  | zero => intro u _; simp [fwd]
  | succ d ih =>
    intro u hu
    have h1 := ih (u + 1) (by omega)
    have h2 := ih u (by omega)
    have hl := hlac (u + d) (by omega)
    have e : u + 1 + d = u + (d + 1) := by omega
    have e2 : u + d + 1 = u + (d + 1) := by omega
    rw [e] at h1
    rw [e2] at hl
    have hzd := hz (u + d)
    simp only [fwd]
    set x := fwd z d (u + 1) - z (u + (d + 1))
    set y := fwd z d u - z (u + d)
    have tri : |fwd z d (u + 1) - fwd z d u - z (u + (d + 1))| ≤ |x| + |y| + z (u + d) := by
      have hxy : fwd z d (u + 1) - fwd z d u - z (u + (d + 1)) = x - y - z (u + d) := by
        simp only [x, y]; ring
      rw [hxy]
      have a1 := abs_sub (x - y) (z (u + d))
      have a2 := abs_sub x y
      rw [abs_of_nonneg hzd] at a1
      linarith
    have hpos : (1 : ℤ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have hB0 : 0 ≤ B := by linarith
    have s1 : (2 ^ d - 1) * z (u + d) ≤ (2 ^ d - 1) * (B * z (u + d)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have s2 : 2 ^ d * (B * z (u + d)) ≤ 2 ^ d * z (u + (d + 1)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    have hp : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
    calc B * |fwd z d (u + 1) - fwd z d u - z (u + (d + 1))|
        ≤ B * (|x| + |y| + z (u + d)) := mul_le_mul_of_nonneg_left tri hB0
      _ = B * |x| + B * |y| + B * z (u + d) := by ring
      _ ≤ (2 ^ d - 1) * z (u + (d + 1)) + (2 ^ d - 1) * z (u + d) + B * z (u + d) := by
          linarith
      _ ≤ (2 ^ (d + 1) - 1) * z (u + (d + 1)) := by rw [hp]; nlinarith

/-- Positivity of the signed differences: `z_{u+d} ≤ 2 Δ_d z_u` when `B ≥ 2^{d+1}`. -/
theorem fwd_lower {z : ℕ → ℤ} {B : ℤ} {m : ℕ} (hz : ∀ u, 0 ≤ z u)
    (hlac : ∀ u, u < m → B * z u ≤ z (u + 1)) {d u : ℕ} (hud : u + d ≤ m)
    (hB2 : 2 ^ (d + 1) ≤ B) : z (u + d) ≤ 2 * fwd z d u := by
  have hpos : (1 : ℤ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hp : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
  have hB : 1 ≤ B := by linarith
  have h := fwd_bound hB hz hlac d u hud
  have h' : B * (z (u + d) - fwd z d u) ≤ (2 ^ d - 1) * z (u + d) := by
    have : z (u + d) - fwd z d u ≤ |fwd z d u - z (u + d)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    nlinarith
  have hzd := hz (u + d)
  by_contra hc
  push Not at hc
  nlinarith

/-- The pigeonhole admissibility of offsets all divisible by the primes `≤ k`. -/
theorem admissible_of_dvd {k L : ℕ} (b : Fin k → ℤ) (hbL : ∀ j, (L : ℤ) ∣ b j)
    (hL : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ L) : Admissible b := by
  intro p hp
  by_cases hpL : p ∣ L
  · refine ⟨1, fun j hj => ?_⟩
    have h1 : (p : ℤ) ∣ b j := dvd_trans (Int.natCast_dvd_natCast.2 hpL) (hbL j)
    have h2 : (p : ℤ) ∣ 1 := by
      have := dvd_sub hj h1
      simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) h2
    have := hp.one_lt
    omega
  · have hkp : k < p := by
      by_contra hle; push Not at hle; exact hpL (hL p hp hle)
    have : Fact p.Prime := ⟨hp⟩
    set T : Finset (ZMod p) := univ.image fun j : Fin k => -((b j : ℤ) : ZMod p)
    have hT : T.card < Fintype.card (ZMod p) := by
      rw [ZMod.card]
      calc T.card ≤ (univ : Finset (Fin k)).card := card_image_le
        _ = k := by simp
        _ < p := hkp
    obtain ⟨c, hc⟩ : ∃ c : ZMod p, c ∉ T := by
      by_contra hall
      push Not at hall
      have : T = univ := eq_univ_of_forall hall
      rw [this, card_univ] at hT
      exact lt_irrefl _ hT
    refine ⟨(c.val : ℤ), fun j hj => hc ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hj
    push_cast at hj
    rw [ZMod.natCast_zmod_val] at hj
    exact mem_image.2 ⟨j, mem_univ _, by linear_combination -hj⟩

/-- **Arbitrarily large exact lacunary windows** (second theorem of the written proof).
Assuming Theorem 1 of Banks–Freiberg–Turnage-Butterbaugh: for every `m ≥ 2`, `q ≥ 1` and
threshold `A`, there are infinitely many starts `i ≥ 1` (so `p_i, …, p_{i+m}` are `m + 1`
consecutive odd primes) such that every entry `arr r (i + j)` of the normalized gap triangle
of the window (`r + j < m`) is at least `A`, every positive-depth entry is divisible by `q`,
and every positive-depth absolute difference equals right parent minus left parent. -/
theorem lacunary_windows (hBFT : BFTConsecutivePrimesInTuples) (m q : ℕ) (A : ℤ)
    (hm : 2 ≤ m) (hq : 1 ≤ q) :
    ∀ N : ℕ, ∃ i : ℕ, N ≤ i ∧ 1 ≤ i ∧
      (∀ r j, r + j < m → A ≤ arr r (i + j)) ∧
      (∀ r j, 1 ≤ r → r + j < m → (q : ℤ) ∣ arr r (i + j)) ∧
      (∀ r j, r + 1 + j < m → arr (r + 1) (i + j) = arr r (i + j + 1) - arr r (i + j)) := by
  obtain ⟨km, hkm⟩ := hBFT (m + 1) (by omega)
  set k := max km (m + 1) with hk
  set L : ℕ := 2 * q * (4 * (A.toNat + 1) * k.factorial) with hL
  set B : ℕ := 2 ^ (m + 2) with hB
  have hfac : 1 ≤ k.factorial := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
  have hLA : 8 * (A.toNat + 1) ≤ L := by
    simp only [hL]
    calc 8 * (A.toNat + 1) = 2 * 1 * (4 * (A.toNat + 1) * 1) := by ring
      _ ≤ 2 * q * (4 * (A.toNat + 1) * k.factorial) := by gcongr
  have hLpos : 0 < L := by omega
  have hB2 : 2 ≤ B := by
    simp only [hB]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let b : Fin k → ℤ := fun j => ((L * B ^ (j.val + 1) : ℕ) : ℤ)
  have hinj : Function.Injective b := by
    intro j1 j2 h
    simp only [b, Nat.cast_inj] at h
    have h' := Nat.eq_of_mul_eq_mul_left hLpos h
    have := Nat.pow_right_injective hB2 h'
    exact Fin.ext (by omega)
  have hadm : Admissible b := by
    refine admissible_of_dvd (L := L) b (fun j => ?_) (fun p hp hpk => ?_)
    · exact ⟨(B ^ (j.val + 1) : ℕ), by simp [b]⟩
    · exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Nat.dvd_factorial hp.pos hpk) _) _
  have hgcd : Int.gcd ((1 : ℕ) : ℤ) (∏ j, b j) = 1 := by simp
  obtain ⟨S, hScard, hS⟩ := hkm k (le_max_left _ _) b hinj hadm 1 one_pos hgcd
  intro N
  obtain ⟨n, hn, hcons⟩ := hS (nthPrime (N + 1))
  set e := S.orderEmbOfFin hScard
  let ex : ℕ → ℕ := fun u => if h : u < m + 1 then (e ⟨u, h⟩).val + 1 else 0
  let z : ℕ → ℕ := fun u => L * B ^ (ex u)
  have hex_lt : ∀ u v, u < v → v ≤ m → ex u < ex v := by
    intro u v huv hv
    have hu' : u < m + 1 := by omega
    have hv' : v < m + 1 := by omega
    simp only [ex, hu', hv', dite_true]
    have : e ⟨u, hu'⟩ < e ⟨v, hv'⟩ := e.strictMono (Fin.mk_lt_mk.2 huv)
    have : (e ⟨u, hu'⟩).val < (e ⟨v, hv'⟩).val := this
    omega
  have hex_pos : ∀ u, u ≤ m → 1 ≤ ex u := by
    intro u hu
    have hu' : u < m + 1 := by omega
    simp only [ex, hu', dite_true]; omega
  have hz_lt : ∀ u v, u < v → v ≤ m → z u < z v := by
    intro u v huv hv
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hB2 (hex_lt u v huv hv)) hLpos
  have hz_lac : ∀ u, u < m → B * z u ≤ z (u + 1) := by
    intro u hu
    have h := hex_lt u (u + 1) (by omega) (by omega)
    calc B * z u = L * B ^ (ex u + 1) := by simp only [z]; ring
      _ ≤ L * B ^ (ex (u + 1)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have hzL : ∀ u, u ≤ m → L ≤ z u := by
    intro u hu
    have : 1 ≤ B ^ ex u := Nat.one_le_pow _ _ (by omega)
    calc L = L * 1 := by ring
      _ ≤ z u := Nat.mul_le_mul_left _ this
  have hz_dvd : ∀ u, (2 * q : ℤ) ∣ (z u : ℤ) := by
    intro u
    exact ⟨((4 * (A.toNat + 1) * k.factorial) * B ^ ex u : ℕ), by simp [z, hL]; ring⟩
  -- the primes of the string
  set P : ℕ → ℕ := fun u => n + z u with hP
  have hmemS : ∀ u : Fin (m + 1), e u ∈ S := fun u => S.orderEmbOfFin_mem hScard u
  have hbz : ∀ u, u ≤ m → ∃ j ∈ S, b j = (P u : ℤ) - n := by
    intro u hu
    have hu' : u < m + 1 := by omega
    refine ⟨e ⟨u, hu'⟩, hmemS _, ?_⟩
    simp only [b, P, z, ex, hu', dite_true]
    push_cast; ring
  have hmem : ∀ u, u ≤ m → ((P u : ℕ) : ℤ) ∈ S.image fun j => ((1 : ℕ) : ℤ) * n + b j := by
    intro u hu
    obtain ⟨j, hj, hjb⟩ := hbz u hu
    exact mem_image.2 ⟨j, hj, by rw [hjb]; push_cast; ring⟩
  have hPprime : ∀ u, u ≤ m → (P u).Prime := by
    intro u hu
    obtain ⟨p, hp, hpe⟩ := hcons.1 _ (hmem u hu)
    have : P u = p := by exact_mod_cast hpe
    rw [this]; exact hp
  have hrange : ∀ j ∈ S, ∃ u, u ≤ m ∧ ((1 : ℕ) : ℤ) * n + b j = (P u : ℤ) := by
    intro j hj
    have : j ∈ Set.range e := by
      rw [show e = S.orderEmbOfFin hScard from rfl, Finset.range_orderEmbOfFin]; exact hj
    obtain ⟨⟨u, hu⟩, rfl⟩ := this
    refine ⟨u, by omega, ?_⟩
    simp only [b, P, z, ex, hu, dite_true]
    push_cast; ring
  have hbetween : ∀ p : ℕ, p.Prime → P 0 ≤ p → p ≤ P m → ∃ u, u ≤ m ∧ p = P u := by
    intro p hp h0 hm'
    have := hcons.2 p hp _ (hmem 0 (by omega)) _ (hmem m le_rfl) (by exact_mod_cast h0)
      (by exact_mod_cast hm')
    obtain ⟨j, hj, hje⟩ := mem_image.1 this
    obtain ⟨u, hu, hue⟩ := hrange j hj
    exact ⟨u, hu, by rw [hje] at hue; exact_mod_cast hue⟩
  have hP_lt : ∀ u v, u < v → v ≤ m → P u < P v := by
    intro u v huv hv; simp only [P]; have := hz_lt u v huv hv; omega
  set i0 := Nat.count Nat.Prime (P 0) with hi0
  have hPi : ∀ u, u ≤ m → nthPrime (i0 + u) = P u := by
    intro u
    induction u with
    | zero => intro _; exact nthPrime_count (hPprime 0 (by omega))
    | succ u ih =>
      intro hu
      have ih' := ih (by omega)
      rw [← Nat.add_assoc]
      have hlt : nthPrime (i0 + u) < P (u + 1) := by
        rw [ih']; exact hP_lt u (u + 1) (by omega) hu
      refine nthPrime_succ_eq (hPprime (u + 1) hu) hlt ?_
      intro p hp h1 h2
      rw [ih'] at h1
      have h0 : P 0 ≤ p := by
        rcases Nat.eq_zero_or_pos u with h | h
        · subst h; omega
        · have := hP_lt 0 u h (by omega); omega
      have hmm : p ≤ P m := by
        rcases (show u + 1 ≤ m from hu).lt_or_eq with h | h
        · have := hP_lt (u + 1) m h le_rfl; omega
        · rw [← h]; omega
      obtain ⟨v, hv, rfl⟩ := hbetween p hp h0 hmm
      rcases lt_trichotomy v u with h | h | h
      · have := hP_lt v u h (by omega); omega
      · subst h; omega
      · rcases lt_trichotomy v (u + 1) with h' | h' | h'
        · omega
        · subst h'; omega
        · have := hP_lt (u + 1) v h' hv; omega
  have hNi : N + 1 < i0 := by
    have h1 : nthPrime (N + 1) < nthPrime i0 := by
      have h0 := hPi 0 (by omega)
      rw [Nat.add_zero] at h0
      rw [h0]
      have := hzL 0 (by omega)
      simp only [P]; omega
    exact nthPrime_lt_iff.1 h1
  -- the normalized triangle
  let zz : ℕ → ℤ := fun u => (z u : ℤ)
  have hzz0 : ∀ u, 0 ≤ zz u := fun u => by positivity
  have hzz_lac : ∀ u, u < m → (B : ℤ) * zz u ≤ zz (u + 1) := by
    intro u hu; simp only [zz]; exact_mod_cast hz_lac u hu
  have hlow : ∀ d u, 1 ≤ d → u + d ≤ m → (L : ℤ) ≤ 2 * fwd zz d u := by
    intro d u hd hud
    have hB2d : (2 : ℤ) ^ (d + 1) ≤ (B : ℤ) := by
      simp only [hB]; push_cast
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have := fwd_lower hzz0 hzz_lac hud hB2d
    have h2 : (L : ℤ) ≤ zz (u + d) := by simp only [zz]; exact_mod_cast hzL (u + d) hud
    linarith
  have hdvd : ∀ d u, (2 * q : ℤ) ∣ fwd zz d u := dvd_fwd hz_dvd
  have hgap : ∀ u, u < m → gap (i0 + u) = fwd zz 1 u / 2 - 1 := by
    intro u hu
    unfold gap
    rw [show i0 + u + 1 = i0 + (u + 1) by omega, hPi u (by omega), hPi (u + 1) (by omega)]
    simp only [fwd, zz, P]
    push_cast
    ring_nf
  have hhalf : ∀ d u, fwd zz d u / 2 * 2 = fwd zz d u := by
    intro d u
    exact Int.ediv_mul_cancel (dvd_trans ⟨q, by ring⟩ (hdvd d u))
  have harr : ∀ r u, r + u < m →
      arr r (i0 + u) = fwd zz (r + 1) u / 2 - if r = 0 then 1 else 0 := by
    intro r
    induction r with
    | zero => intro u hu; simp only [ite_true]; exact hgap u (by omega)
    | succ r ih =>
      intro u hu
      have e1 := ih (u + 1) (by omega)
      have e2 := ih u (by omega)
      have hstep : arr (r + 1) (i0 + u) = |arr r (i0 + u + 1) - arr r (i0 + u)| := rfl
      rw [hstep, show i0 + u + 1 = i0 + (u + 1) by omega, e1, e2]
      have hl := hlow (r + 1 + 1) u (by omega) (by omega)
      have h1 := hhalf (r + 1) (u + 1)
      have h2 := hhalf (r + 1) u
      have h3 := hhalf (r + 1 + 1) u
      have hf : fwd zz (r + 1 + 1) u = fwd zz (r + 1) (u + 1) - fwd zz (r + 1) u := rfl
      simp only [show r + 1 ≠ 0 from by omega, ite_false]
      have hL0 : (0 : ℤ) ≤ L := by positivity
      rw [abs_of_nonneg (by omega)]
      omega
  refine ⟨i0, by omega, by omega, ?_, ?_, ?_⟩
  · intro r j hrj
    rw [harr r j hrj]
    have hl := hlow (r + 1) j (by omega) (by omega)
    have h := hhalf (r + 1) j
    have hLA' : (8 * (A.toNat + 1) : ℤ) ≤ L := by exact_mod_cast hLA
    have hA : A ≤ (A.toNat : ℤ) := Int.self_le_toNat A
    split_ifs <;> omega
  · intro r j hr hrj
    rw [harr r j hrj]
    simp only [show r ≠ 0 from by omega, ite_false, sub_zero]
    obtain ⟨c, hc⟩ := hdvd (r + 1) j
    rw [hc, show (2 * q : ℤ) * c = 2 * (q * c) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
    exact dvd_mul_right _ _
  · intro r j hrj
    have e1 := harr r (j + 1) (by omega)
    have e2 := harr r j (by omega)
    have e3 := harr (r + 1) j (by omega)
    rw [show i0 + j + 1 = i0 + (j + 1) by omega, e1, e2, e3]
    have h1 := hhalf (r + 1) (j + 1)
    have h2 := hhalf (r + 1) j
    have h3 := hhalf (r + 1 + 1) j
    have hf : fwd zz (r + 1 + 1) j = fwd zz (r + 1) (j + 1) - fwd zz (r + 1) j := rfl
    simp only [show r + 1 ≠ 0 from by omega, ite_false]
    omega

end GilbreathPrimeWindowSieve
