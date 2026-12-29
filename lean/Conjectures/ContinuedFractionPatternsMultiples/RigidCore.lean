import Conjectures.ContinuedFractionPatternsMultiples.System
import Conjectures.ContinuedFractionPatternsMultiples.Circle
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Rigidity at a horizontal vector: the chosen rows

The first half of Section 4 of the proof. For a pair `(U x, C)` in the limiting set, choose at
every prime a row of `C p` whose first entry is a unit, and write it as a unit times
`(1, -u_p)`. Imposing these rows modulo all prime powers of `n` gives the pairs with real
matrix `U ((x + u*_n) / n)`; Section 3 then shows that all `u_p` equal one ordinary integer.
-/

namespace ContinuedFractionPatternsMultiples

open Set Filter Topology Matrix

/-- The `p`-adic norm of a product of prime powers. -/
theorem norm_prod_pow (p : Nat.Primes) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (E : ℕ → ℕ)
    (hE : (p : ℕ) ∉ S → E p = 0) :
    ‖((∏ q ∈ S, q ^ E q : ℕ) : ℚ_[p])‖ = (p : ℝ) ^ (-(E p : ℤ)) := by
  have hq : ∀ q ∈ S, q ≠ (p : ℕ) → ‖((q : ℚ_[p]) ^ E q)‖ = 1 := by
    intro q hqS hqp
    rw [norm_pow, (Padic.norm_natCast_eq_one_iff).2
      ((Nat.coprime_primes p.2 (hS q hqS)).2 (Ne.symm hqp)), one_pow]
  push_cast
  rw [norm_prod]
  by_cases hp : (p : ℕ) ∈ S
  · rw [Finset.prod_eq_single (p : ℕ) (fun q hqS hqp => hq q hqS hqp)
      (fun h => absurd hp h), Padic.norm_p_pow]
  · rw [hE hp, Finset.prod_eq_one (fun _q hqS => hq _q hqS (fun e => hp (e ▸ hqS)))]
    simp

theorem mul_toP_apply {p : Nat.Primes} (C : QM p) (R : ZM) (i j : Fin 2) :
    (C * toP R p) i j = C i 0 * R 0 j + C i 1 * R 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, toP]

theorem zpow_neg_le_one (p : Nat.Primes) (e : ℕ) : (p : ℝ) ^ (-(e : ℤ)) ≤ 1 := by
  have : (1 : ℝ) ≤ p := by exact_mod_cast p.2.one_lt.le
  exact zpow_le_one_of_nonpos₀ this (by omega)

theorem zpow_neg_anti (p : Nat.Primes) {e f : ℕ} (h : e ≤ f) :
    (p : ℝ) ^ (-(f : ℤ)) ≤ (p : ℝ) ^ (-(e : ℤ)) := by
  have : (1 : ℝ) ≤ p := by exact_mod_cast p.2.one_lt.le
  exact zpow_le_zpow_right₀ this (by omega)

/-- A `p`-adic number of norm at most `p^{-e}` for every `e` vanishes. -/
theorem eq_zero_of_norm_le {p : Nat.Primes} {x : ℚ_[p]} (h : ∀ e : ℕ, ‖x‖ ≤ (p : ℝ) ^ (-(e : ℤ))) :
    x = 0 := by
  by_contra hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hp : (1 : ℝ) < p := by exact_mod_cast p.2.one_lt
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one hpos (inv_lt_one_of_one_lt₀ hp)
  have := h e
  rw [zpow_neg, zpow_natCast, ← inv_pow] at this
  linarith

/-- Integral approximation of `p`-adic integers simultaneously at the primes dividing `n`
(Chinese remainder theorem). -/
theorem exists_approx (u : ∀ p : Nat.Primes, ℚ_[p]) (hu : ∀ p, ‖u p‖ ≤ 1) (n : ℕ) :
    ∃ v : ℤ, ∀ p : Nat.Primes, ‖(v : ℚ_[p]) - u p‖ ≤ (p : ℝ) ^ (-(n.factorization p : ℤ)) := by
  classical
  let a : ℕ → ℕ := fun q => if hq : q.Prime then
    @PadicInt.appr q ⟨hq⟩ ⟨u ⟨q, hq⟩, hu ⟨q, hq⟩⟩ (n.factorization q) else 0
  let s : ℕ → ℕ := fun q => q ^ n.factorization q
  have hs : ∀ q ∈ n.primeFactors, s q ≠ 0 := fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
  have pp : Set.Pairwise (n.primeFactors : Set ℕ) (Function.onFun Nat.Coprime s) := by
    intro q hq r hr hqr
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hq)
      (Nat.prime_of_mem_primeFactors hr) hqr
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a s n.primeFactors hs pp
  refine ⟨k, fun p => ?_⟩
  by_cases hp : (p : ℕ) ∈ n.primeFactors
  · have h1 := hk p hp
    have hap : a p = PadicInt.appr (⟨u p, hu p⟩ : ℤ_[p]) (n.factorization p) := by
      show (if hq : (p : ℕ).Prime then _ else 0) = _
      simp only [p.2, ↓reduceDIte]
      rfl
    rw [hap] at h1
    set e := n.factorization p
    set m := PadicInt.appr (⟨u p, hu p⟩ : ℤ_[p]) e
    have d1 : ((p : ℤ) ^ e) ∣ (k : ℤ) - m := by
      have := (Nat.ModEq.dvd h1.symm)
      simpa [s] using this
    have n1 : ‖(((k : ℤ) - m : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(e : ℤ)) :=
      (Padic.norm_int_le_pow_iff_dvd _ _).2 d1
    have n2 : ‖((m : ℚ_[p]) - u p)‖ ≤ (p : ℝ) ^ (-(e : ℤ)) := by
      have := (PadicInt.norm_le_pow_iff_mem_span_pow _ e).2 (PadicInt.appr_spec e ⟨u p, hu p⟩)
      have e2 : ‖(m : ℚ_[p]) - u p‖ = ‖((show ℤ_[p] from ⟨u p, hu p⟩) - (m : ℤ_[p]))‖ := by
        rw [← norm_neg, neg_sub]; rfl
      rw [e2]; exact this
    have e3 : (k : ℚ_[p]) - u p = (((k : ℤ) - m : ℤ) : ℚ_[p]) + ((m : ℚ_[p]) - u p) := by
      push_cast; ring
    have : ((k : ℤ) : ℚ_[p]) = (k : ℚ_[p]) := by push_cast; rfl
    rw [this, e3]
    exact norm_add_le_of_le n1 n2
  · have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.1 (by
      rwa [Nat.support_factorization])
    rw [h0, Nat.cast_zero, neg_zero, zpow_zero]
    exact norm_sub_le_of_le (by simpa using norm_intCast_le_one p k) (hu p)

/-- The excluded interval for upper unipotent pairs of the limiting set. -/
theorem Zset_avoidU {Q : ℕ → Set Pair} (hav : Avoid Q) :
    ∃ c d : ℝ, c < d ∧ ∀ (y : ℝ) (C : PM), (U y, C) ∈ Zset Q → ∀ k : ℤ, y + k ∉ Ioo c d := by
  obtain ⟨V, hVo, hV, c, d, hcd, hU⟩ := hav
  refine ⟨c, d, hcd, fun y C hz k hk => ?_⟩
  have := hU _ hk (-k)
  rw [show y + k + ((-k : ℤ) : ℝ) = y by push_cast; ring] at this
  exact Zset_avoid hVo hV hz this

/-- The exponent of a prime in the factor of `n` assigned to row `i`. -/
def rowExp (ch : ℕ → Fin 2) (n : ℕ) (i : Fin 2) (q : ℕ) : ℕ :=
  if ch q = i then n.factorization q else 0

/-- The factor of `n` assigned to row `i`. -/
def rowFac (ch : ℕ → Fin 2) (n : ℕ) (i : Fin 2) : ℕ :=
  ∏ q ∈ n.primeFactors, q ^ rowExp ch n i q

theorem rowFac_mul (ch : ℕ → Fin 2) {n : ℕ} (hn : n ≠ 0) :
    rowFac ch n 1 * rowFac ch n 0 = n := by
  rw [rowFac, rowFac, ← Finset.prod_mul_distrib]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← pow_add]
  congr 1
  simp only [rowExp]
  rcases Fin.exists_fin_two.1 ⟨ch q, rfl⟩ with h | h <;> simp [h]

theorem rowFac_pos (ch : ℕ → Fin 2) (n : ℕ) (i : Fin 2) : 0 < rowFac ch n i :=
  Finset.prod_pos fun _ hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _

theorem norm_rowFac (ch : ℕ → Fin 2) (n : ℕ) (i : Fin 2) (p : Nat.Primes) :
    ‖((rowFac ch n i : ℕ) : ℚ_[p])‖ = (p : ℝ) ^ (-(rowExp ch n i p : ℤ)) := by
  refine norm_prod_pow p _ (fun q hq => Nat.prime_of_mem_primeFactors hq) _ fun hp => ?_
  have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.1 (by
    rwa [Nat.support_factorization])
  simp [rowExp, h0]

theorem dv_rowFac (ch : ℕ → Fin 2) (n : ℕ) (i : Fin 2) :
    (![rowFac ch n 0, rowFac ch n 1] i : ℕ) = rowFac ch n i := by
  fin_cases i <;> rfl

theorem norm_natCast_eq' (p : Nat.Primes) {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℚ_[p])‖ = (p : ℝ) ^ (-(n.factorization p : ℤ)) := by
  rw [norm_natCast_eq p n hn, Nat.factorization_def n p.2]

/-- **The chosen rows.** For a pair `(U x, C)` of the limiting set and any choice of rows with a
unit first entry, all the parameters `u_p` equal one ordinary integer `b`. -/
theorem chosen_rows {Q : ℕ → Set Pair} (hQ : Ops Q) {c d : ℝ} (hcd : c < d)
    (havoid : ∀ (y : ℝ) (C : PM), (U y, C) ∈ Zset Q → ∀ k : ℤ, y + k ∉ Ioo c d)
    {x : ℝ} {C : PM} (hz : (U x, C) ∈ Zset Q) (ch : ℕ → Fin 2)
    (hch : ∀ p : Nat.Primes, ‖C p (ch p) 0‖ = 1) :
    ∃ b : ℤ, ∀ p : Nat.Primes, C p (ch p) 1 = -(b : ℚ_[p]) * C p (ch p) 0 := by
  classical
  have hint := Zset_integral hQ hz
  set u : ∀ p : Nat.Primes, ℚ_[p] := fun p => -(C p (ch p) 1) / C p (ch p) 0 with hu
  have hu1 : ∀ p, ‖u p‖ ≤ 1 := by
    intro p
    rw [hu, norm_div, norm_neg, hch p, div_one]
    exact (hint p).1 _ _
  have hne : ∀ p : Nat.Primes, C p (ch p) 0 ≠ 0 := fun p h => by
    have := hch p; rw [h, norm_zero] at this; exact zero_ne_one this
  have hrow : ∀ p : Nat.Primes, C p (ch p) 1 = -u p * C p (ch p) 0 := by
    intro p; rw [hu]; field_simp [hne p]
  choose v hvspec' using exists_approx u hu1
  have hvspec : ∀ n, n ≠ 0 → ∀ p : Nat.Primes,
      ‖(v n : ℚ_[p]) - u p‖ ≤ (p : ℝ) ^ (-(n.factorization p : ℤ)) := fun n _ => hvspec' n
  -- the pairs for the rows imposed modulo `n`
  set xs : ℕ → ℝ := fun n => (x + v n) / n with hxs
  have hpair : ∀ n, 0 < n → ∀ k : ℤ, xs n + k ∉ Ioo c d := by
    intro n hn
    have hn0 : n ≠ 0 := hn.ne'
    set A := rowFac ch n 1
    set B := rowFac ch n 0
    have hA : 0 < A := rowFac_pos _ _ _
    have hB : 0 < B := rowFac_pos _ _ _
    have hAB : A * B = n := rowFac_mul ch hn0
    set R : ZM := !![(n : ℤ), v n; 0, 1]
    have hdet : R.det = A * B ∨ R.det = -(A * B) := Or.inl (by
      simp [R, Matrix.det_fin_two_of]; exact_mod_cast hAB.symm)
    have hc : Cond C A B R := by
      intro p i j
      have hb : ‖((![B, A] i : ℕ) : ℚ_[p])‖ = (p : ℝ) ^ (-(rowExp ch n i p : ℤ)) := by
        rw [← norm_rowFac]; fin_cases i <;> rfl
      rw [hb, mul_toP_apply]
      by_cases hi : ch p = i
      · have he : rowExp ch n i p = n.factorization p := by simp [rowExp, hi]
        rw [he]
        subst hi
        fin_cases j
        · simp only [R, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
            Int.cast_zero, mul_zero, add_zero, Fin.zero_eta, Fin.isValue]
          rw [norm_mul, hch p, one_mul, Int.cast_natCast, norm_natCast_eq' p hn0]
        · simp only [R, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
            Int.cast_one, mul_one, Fin.mk_one, Fin.isValue]
          rw [hrow p, show C p (ch p) 0 * (v n : ℚ_[p]) + -u p * C p (ch p) 0 =
            C p (ch p) 0 * ((v n : ℚ_[p]) - u p) by ring, norm_mul, hch p, one_mul]
          exact hvspec n hn0 p
      · have he : rowExp ch n i p = 0 := by simp [rowExp, hi]
        rw [he, Nat.cast_zero, neg_zero, zpow_zero, ← mul_toP_apply]
        exact norm_mul_toP_le (hint p).1 R i j
    have hz' := Zset_op hQ hz hA hB hdet hc (-Real.log A)
    have hreal : opR A B (-Real.log A) R (U x) = U (xs n) := by
      have hA' : (A : ℝ) ≠ 0 := by positivity
      have hB' : (B : ℝ) ≠ 0 := by positivity
      have hn' : (n : ℝ) = A * B := by exact_mod_cast hAB.symm
      have e1 : Real.exp (-Real.log A) = (A : ℝ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
      have e2 : Real.exp (-(-Real.log A)) = A := by
        rw [neg_neg, Real.exp_log (by positivity)]
      simp only [opR, e1, e2, hxs]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, R, toR, Matrix.mul_apply, Fin.sum_univ_two, hn'] <;> (try field_simp) <;> (try ring_nf)
      exact hA.ne'
    have hz'' : (U (xs n), opP A B R C) ∈ Zset Q := by
      rw [← hreal]; exact hz'
    exact havoid _ _ hz''
  -- compatibility
  have hcomp : ∀ m n : ℕ, 0 < m → 0 < n → ∃ k : ℤ, (m : ℝ) * xs (m * n) - xs n = k := by
    intro m n hm hn
    have hmn : m * n ≠ 0 := (Nat.mul_pos hm hn).ne'
    have hdvd : (n : ℤ) ∣ v (m * n) - v n := by
      refine dvd_of_norm_le hn.ne' fun p => ?_
      rw [norm_natCast_eq' p hn.ne']
      have h1 := hvspec (m * n) hmn p
      have h2 := hvspec n hn.ne' p
      have hle : n.factorization p ≤ (m * n).factorization p :=
        (Nat.factorization_le_iff_dvd hn.ne' hmn).2 (dvd_mul_left n m) p
      have e : ((v (m * n) - v n : ℤ) : ℚ_[p]) =
          ((v (m * n) : ℚ_[p]) - u p) - ((v n : ℚ_[p]) - u p) := by push_cast; ring
      rw [e]
      exact norm_sub_le_of_le (h1.trans (zpow_neg_anti p hle)) h2
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    simp only [hxs]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have hm' : (m : ℝ) ≠ 0 := by positivity
    have hk' : ((v (m * n) : ℤ) : ℝ) - v n = n * k := by exact_mod_cast hk
    have e1 : (m : ℝ) * ((x + v (m * n)) / ((m * n : ℕ) : ℝ)) = (x + v (m * n)) / n := by
      push_cast; field_simp
    rw [e1, div_sub_div_same, div_eq_iff hn']
    linarith
  obtain ⟨s, hs⟩ := circle_division xs hcomp hcd hpair
  obtain ⟨k1, hk1⟩ := hs 1 one_pos
  refine ⟨v 1 - k1, fun p => ?_⟩
  rw [hrow p]
  congr 1
  congr 1
  refine (sub_eq_zero.1 (eq_zero_of_norm_le fun e => ?_))
  -- compare at `n = p ^ e`
  have hn : (p : ℕ) ^ e ≠ 0 := pow_ne_zero _ p.2.ne_zero
  obtain ⟨k, hk⟩ := hs ((p : ℕ) ^ e) (Nat.pos_of_ne_zero hn)
  have hfac : ((p : ℕ) ^ e).factorization p = e := by
    rw [Nat.Prime.factorization_pow p.2]; simp
  have h1 := hvspec _ hn p
  rw [hfac] at h1
  have hk1' : x + v 1 - s = k1 := by simp only [hxs] at hk1; simpa using hk1
  have hreal : ((v ((p : ℕ) ^ e) : ℝ)) - ((v 1 - k1 : ℤ) : ℝ) = ((p : ℕ) ^ e : ℕ) * k := by
    simp only [hxs] at hk
    have hpe : (((p : ℕ) ^ e : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp at hk
    push_cast at hk ⊢
    linarith
  have hint' : v ((p : ℕ) ^ e) - (v 1 - k1) = ((p : ℕ) ^ e : ℕ) * k := by exact_mod_cast hreal
  have h2 : ‖((v ((p : ℕ) ^ e) - (v 1 - k1) : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(e : ℤ)) := by
    rw [hint']
    push_cast
    rw [norm_mul, ← Nat.cast_pow, norm_natCast_eq' p hn, hfac]
    exact mul_le_of_le_one_right (by positivity) (norm_intCast_le_one p k)
  have e3 : u p - ((v 1 - k1 : ℤ) : ℚ_[p]) =
      ((v ((p : ℕ) ^ e) - (v 1 - k1) : ℤ) : ℚ_[p]) - ((v ((p : ℕ) ^ e) : ℚ_[p]) - u p) := by
    push_cast; ring
  rw [e3]
  exact norm_sub_le_of_le h2 h1

end ContinuedFractionPatternsMultiples
