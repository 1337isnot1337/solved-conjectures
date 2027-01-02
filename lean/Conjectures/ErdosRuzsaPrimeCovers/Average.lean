import Conjectures.ErdosRuzsaPrimeCovers.Products
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Filling the omitted primes with uniform classes

Section 1 of the written proof.  Choosing independent uniform classes at the omitted primes
multiplies every count by the exact factor `∏ (1 - 1/q)` (`average_count`).  For a complete
choice of classes at all primes below `z`, the Chinese remainder theorem identifies the
survivors with the integers of a translated interval having no prime factor below `z`
(`count_eq_roughCount`).  With Iwaniec's theorem this gives the cube-root bounds
`sieve_bounds`.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

theorem card_range_not_modEq (n : ℤ) {q : ℕ} (hq : 0 < q) :
    ((range q).filter (fun j : ℕ => ¬ n ≡ (j : ℤ) [ZMOD q])).card = q - 1 := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  set j0 : ℕ := (n % q).toNat
  have hj0 : ((j0 : ℕ) : ℤ) = n % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
  have hj0lt : j0 < q := by
    have := Int.emod_lt_of_pos n hq'
    omega
  have hfilt : (range q).filter (fun j : ℕ => ¬ n ≡ (j : ℤ) [ZMOD q]) = (range q).erase j0 := by
    ext j
    simp only [mem_filter, mem_range, mem_erase]
    constructor
    · rintro ⟨hj, hne⟩
      refine ⟨?_, hj⟩
      rintro rfl
      apply hne
      rw [hj0]; exact (Int.mod_modEq n q).symm
    · rintro ⟨hne, hj⟩
      refine ⟨hj, fun h => hne ?_⟩
      have h1 : (j : ℤ) % q = n % q := h.symm
      have h2 : (j : ℤ) % q = j := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj)
      have : (j : ℤ) = j0 := by rw [hj0, ← h1, h2]
      exact_mod_cast this
  rw [hfilt, card_erase_of_mem (mem_range.2 hj0lt), card_range]

/-- The average over uniform classes at the primes of `Mis` of the indicator that `n` avoids
all of them. -/
theorem sum_pi_indicator (Mis : Finset ℕ) (hMis : ∀ q ∈ Mis, q.Prime) (n : ℤ) :
    ∑ e ∈ Mis.pi (fun q => range q),
        (∏ x ∈ Mis.attach, (if ¬ n ≡ ((e x.1 x.2 : ℕ) : ℤ) [ZMOD x.1] then (1 : ℝ) else 0)) =
      ∏ q ∈ Mis, ((q : ℝ) - 1) := by
  refine (Finset.prod_sum Mis (fun q => range q)
    (fun q (j : ℕ) => if ¬ n ≡ (j : ℤ) [ZMOD q] then (1 : ℝ) else 0)).symm.trans ?_
  apply prod_congr rfl
  intro q hq
  rw [← Finset.sum_filter, sum_const, card_range_not_modEq n (hMis q hq).pos, nsmul_eq_mul,
    mul_one, Nat.cast_sub (hMis q hq).one_lt.le, Nat.cast_one]

/-- **Averaging over the omitted primes.** If for every complete choice of classes at the primes
of `T` the survivors in `I` are between `lo` and `hi`, then the survivors of the selected classes
alone, multiplied by `∏_{q ∈ T, q ∉ P} (1 - 1/q)`, are between `lo` and `hi`. -/
theorem average_count (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (P : Finset ℕ) (r : ℕ → ℤ)
    (I : Finset ℤ) (lo hi : ℝ)
    (h : ∀ ρ : ℕ → ℤ, lo ≤ ((I.filter (fun n => ∀ q ∈ T, ¬ n ≡ ρ q [ZMOD q])).card : ℝ) ∧
      ((I.filter (fun n => ∀ q ∈ T, ¬ n ≡ ρ q [ZMOD q])).card : ℝ) ≤ hi) :
    lo ≤ ((I.filter (fun n => ∀ q ∈ T, q ∈ P → ¬ n ≡ r q [ZMOD q])).card : ℝ) *
        ∏ q ∈ T.filter (· ∉ P), (1 - 1 / (q : ℝ)) ∧
      ((I.filter (fun n => ∀ q ∈ T, q ∈ P → ¬ n ≡ r q [ZMOD q])).card : ℝ) *
        ∏ q ∈ T.filter (· ∉ P), (1 - 1 / (q : ℝ)) ≤ hi := by
  classical
  set Mis := T.filter (· ∉ P) with hMisdef
  have hMis : ∀ q ∈ Mis, q.Prime := fun q hq => hT q (mem_filter.1 hq).1
  set E := Mis.pi (fun q => range q)
  -- the complete assignment attached to `e`
  let ρ : (∀ q ∈ Mis, ℕ) → ℕ → ℤ := fun e q => if hq : q ∈ Mis then ((e q hq : ℕ) : ℤ) else r q
  set A := I.filter (fun n => ∀ q ∈ T, q ∈ P → ¬ n ≡ r q [ZMOD q])
  have hcount : ∀ e : (∀ q ∈ Mis, ℕ),
      ((I.filter (fun n => ∀ q ∈ T, ¬ n ≡ ρ e q [ZMOD q])).card : ℝ) =
        ∑ n ∈ A, ∏ x ∈ Mis.attach,
          (if ¬ n ≡ ((e x.1 x.2 : ℕ) : ℤ) [ZMOD x.1] then (1 : ℝ) else 0) := by
    intro e
    simp_rw [prod_boole]
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter]
    have hAI : A ⊆ I := filter_subset _ _
    rw [← sum_subset hAI]
    · apply sum_congr rfl
      intro n hn
      have hnA := (mem_filter.1 hn).2
      have key : (∀ q ∈ T, ¬ n ≡ ρ e q [ZMOD q]) ↔
          ∀ x ∈ Mis.attach, ¬ n ≡ ((e x.1 x.2 : ℕ) : ℤ) [ZMOD x.1] := by
        constructor
        · intro hcon x _
          have := hcon x.1 (mem_filter.1 x.2).1
          simpa [ρ, x.2] using this
        · intro hall q hqT
          by_cases hqP : q ∈ P
          · have : q ∉ Mis := by simp [hMisdef, hqP]
            simpa [ρ, this] using hnA q hqT hqP
          · have hqM : q ∈ Mis := by simp [hMisdef, hqT, hqP]
            simpa [ρ, hqM] using hall ⟨q, hqM⟩ (mem_attach _ _)
      by_cases hc : ∀ q ∈ T, ¬ n ≡ ρ e q [ZMOD q]
      · simp only [eq_true hc, eq_true (key.1 hc), ↓reduceIte]
      · simp only [eq_false hc, eq_false (fun h => hc (key.2 h)), ↓reduceIte]
    · intro n hnI hnA
      rw [ite_eq_right_iff]
      intro hcon
      exfalso
      apply hnA
      refine mem_filter.2 ⟨hnI, fun q hqT hqP => ?_⟩
      have : q ∉ Mis := by simp [hMisdef, hqP]
      simpa [ρ, this] using hcon q hqT
  have htotal : ∑ e ∈ E, ((I.filter (fun n => ∀ q ∈ T, ¬ n ≡ ρ e q [ZMOD q])).card : ℝ) =
      (A.card : ℝ) * ∏ q ∈ Mis, ((q : ℝ) - 1) := by
    simp_rw [hcount]
    rw [sum_comm]
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_mul, one_mul]
    apply sum_congr rfl
    intro n _
    exact sum_pi_indicator Mis hMis n
  have hcardE : (E.card : ℝ) = ∏ q ∈ Mis, (q : ℝ) := by
    simp only [E, card_pi, card_range, Nat.cast_prod]
  have hprodpos : 0 < ∏ q ∈ Mis, (q : ℝ) :=
    prod_pos fun q hq => by exact_mod_cast (hMis q hq).pos
  have hfactor : (A.card : ℝ) * ∏ q ∈ Mis, (1 - 1 / (q : ℝ)) =
      ((A.card : ℝ) * ∏ q ∈ Mis, ((q : ℝ) - 1)) / ∏ q ∈ Mis, (q : ℝ) := by
    rw [mul_div_assoc, ← prod_div_distrib]
    congr 1
    apply prod_congr rfl
    intro q hq
    have : (q : ℝ) ≠ 0 := by exact_mod_cast (hMis q hq).pos.ne'
    field_simp
  rw [hfactor, ← htotal, ← hcardE]
  have hEpos : (0 : ℝ) < E.card := by rw [hcardE]; exact hprodpos
  constructor
  · rw [le_div_iff₀ hEpos, mul_comm, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun e _ => (h (ρ e)).1
  · rw [div_le_iff₀ hEpos, mul_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun e _ => (h (ρ e)).2

/-- The Chinese remainder theorem with a shift below any bound. -/
theorem crt_shift (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (ρ : ℕ → ℤ) (a : ℤ) :
    ∃ m : ℤ, m ≤ a ∧ ∀ q ∈ T, m ≡ ρ q [ZMOD q] := by
  have hs : ∀ i ∈ T, (fun q : ℕ => q) i ≠ 0 := fun i hi => (hT i hi).ne_zero
  have pp : Set.Pairwise (T : Set ℕ) (Function.onFun Nat.Coprime fun q : ℕ => q) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (hT i hi) (hT j hj)).2 hij
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset (fun q => (ρ q % q).toNat) (fun q => q) T hs pp
  set Pm : ℕ := ∏ q ∈ T, q
  have hPm : 1 ≤ Pm := Nat.one_le_iff_ne_zero.2 (prod_ne_zero_iff.2 hs)
  set t : ℕ := ((k : ℤ) - a).toNat
  refine ⟨(k : ℤ) - (Pm : ℤ) * t, ?_, fun q hq => ?_⟩
  · have h1 : (k : ℤ) - a ≤ t := Int.self_le_toNat _
    have h2 : (t : ℤ) ≤ (Pm : ℤ) * t := by
      have : (1 : ℤ) ≤ Pm := by exact_mod_cast hPm
      nlinarith [Int.natCast_nonneg t]
    linarith
  · have hq0 : (0 : ℤ) < q := by exact_mod_cast (hT q hq).pos
    have h1 : (k : ℤ) ≡ ρ q [ZMOD q] := by
      have h2 : (((ρ q % q).toNat : ℕ) : ℤ) = ρ q % q :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne')
      have h3 : (k : ℤ) ≡ (((ρ q % q).toNat : ℕ) : ℤ) [ZMOD q] := by
        exact (Int.natCast_modEq_iff.2 (hk q hq))
      rw [h2] at h3
      exact h3.trans (Int.mod_modEq _ _)
    have h4 : (q : ℤ) ∣ (Pm : ℤ) * t := by
      apply Dvd.dvd.mul_right
      exact_mod_cast dvd_prod_of_mem (fun q : ℕ => q) hq
    have : (k : ℤ) - (Pm : ℤ) * t ≡ k [ZMOD q] :=
      (Int.modEq_iff_dvd.2 (by simpa using h4)).symm
    exact this.trans h1

/-- After a complete choice of classes below `z`, the survivors are the integers of a translated
interval with no prime factor below `z`. -/
theorem count_eq_roughCount (z : ℝ) (ρ : ℕ → ℤ) (a : ℤ) (y : ℕ) :
    ∃ x : ℕ, ((Ioc a (a + y)).filter
        (fun n => ∀ q ∈ Nat.primesBelow ⌈z⌉₊, ¬ n ≡ ρ q [ZMOD q])).card = roughCount x y z := by
  classical
  obtain ⟨m, hma, hm⟩ := crt_shift (Nat.primesBelow ⌈z⌉₊)
    (fun q hq => Nat.prime_of_mem_primesBelow hq) ρ a
  refine ⟨(a - m).toNat, ?_⟩
  have hx : (((a - m).toNat : ℕ) : ℤ) = a - m := Int.toNat_of_nonneg (by linarith)
  unfold roughCount
  have key : ∀ n : ℤ, (∀ q ∈ Nat.primesBelow ⌈z⌉₊, ¬ n ≡ ρ q [ZMOD q]) ↔
      ∀ q ∈ Nat.primesBelow ⌈z⌉₊, ¬ (q : ℤ) ∣ n - m := by
    intro n
    apply forall₂_congr
    intro q hq
    rw [not_iff_not]
    constructor
    · intro h; exact Int.ModEq.dvd ((hm q hq).trans h.symm)
    · intro h; exact ((Int.modEq_iff_dvd.2 h).symm.trans (hm q hq))
  apply Finset.card_nbij' (fun n => (n - m).toNat) (fun k => (k : ℤ) + m)
  · intro n hn
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc] at hn ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    have hnm : (((n - m).toNat : ℕ) : ℤ) = n - m := Int.toNat_of_nonneg (by linarith)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : ((a - m).toNat : ℤ) < ((n - m).toNat : ℤ) := by rw [hx, hnm]; linarith
      exact_mod_cast this
    · have : ((n - m).toNat : ℤ) ≤ ((a - m).toNat : ℤ) + y := by rw [hx, hnm]; linarith
      exact_mod_cast this
    · intro p hp hpz hdvd
      have := (key n).1 h3 p (mem_primesBelow_ceil.2 ⟨hp, hpz⟩)
      apply this
      rw [← hnm]; exact_mod_cast hdvd
  · intro k hk
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc] at hk ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hk
    have h1' : ((a - m).toNat : ℤ) < k := by exact_mod_cast h1
    have h2' : (k : ℤ) ≤ ((a - m).toNat : ℤ) + y := by exact_mod_cast h2
    rw [hx] at h1' h2'
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [key]
    intro q hq hdvd
    obtain ⟨hqp, hqz⟩ := mem_primesBelow_ceil.1 hq
    apply h3 q hqp hqz
    have : (q : ℤ) ∣ (k : ℤ) := by simpa using hdvd
    exact_mod_cast this
  · intro n hn
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc] at hn
    have : (((n - m).toNat : ℕ) : ℤ) = n - m := Int.toNat_of_nonneg (by linarith [hn.1.1])
    simp only [this]; ring
  · intro k _
    simp

/-- The linear sieve at the cube root for arbitrary classes, after averaging out the omitted
primes: the survivors of the selected classes below `y^{1/3}` in any interval of length `y`,
multiplied by the product over the omitted primes, lie between `y V(z)(f(3) - O(1/log y))`
and `y V(z)(F(3) + O(1/log y))`. -/
theorem sieve_bounds (hI : IwaniecLinearSieveCubeRoot) :
    ∃ C y₀ : ℝ, ∀ y : ℕ, y₀ ≤ y → ∀ (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ),
      (y : ℝ) * Vb ((y : ℝ) ^ (1 / 3 : ℝ)) *
          (2 * Real.exp eulerMascheroniConstant * Real.log 2 / 3 - C / Real.log y) ≤
        (((Ioc a (a + y)).filter (fun n => ∀ q ∈ Nat.primesBelow ⌈(y : ℝ) ^ (1 / 3 : ℝ)⌉₊,
            q ∈ P → ¬ n ≡ r q [ZMOD q])).card : ℝ) *
          ∏ q ∈ (Nat.primesBelow ⌈(y : ℝ) ^ (1 / 3 : ℝ)⌉₊).filter (· ∉ P), (1 - 1 / (q : ℝ)) ∧
      (((Ioc a (a + y)).filter (fun n => ∀ q ∈ Nat.primesBelow ⌈(y : ℝ) ^ (1 / 3 : ℝ)⌉₊,
            q ∈ P → ¬ n ≡ r q [ZMOD q])).card : ℝ) *
          ∏ q ∈ (Nat.primesBelow ⌈(y : ℝ) ^ (1 / 3 : ℝ)⌉₊).filter (· ∉ P), (1 - 1 / (q : ℝ)) ≤
        (y : ℝ) * Vb ((y : ℝ) ^ (1 / 3 : ℝ)) *
          (2 * Real.exp eulerMascheroniConstant / 3 + C / Real.log y) := by
  obtain ⟨C, y₀, h⟩ := hI
  refine ⟨C, y₀, fun y hy a P r => ?_⟩
  apply average_count _ (fun q hq => Nat.prime_of_mem_primesBelow hq)
  intro ρ
  obtain ⟨x, hx⟩ := count_eq_roughCount ((y : ℝ) ^ (1 / 3 : ℝ)) ρ a y
  rw [hx]
  exact h x y hy

end ErdosRuzsaPrimeCovers
