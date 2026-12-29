import Conjectures.HallTenenbaumMinimum.UpperCut

/-!
# Hall–Tenenbaum minimum: the conditions at the first successful cutoff

For an integer `n` that survives the discard, `record_conditions` checks at the cutoff
`Y = cut x U (jIdx …)` all hypotheses of `block_bound`: the cutoff is at least `P`, the record
has modulus at most `x ^ (5 η)`, the pointwise bound (6) and the saving (8) of `SIEVE.md`.
-/

namespace HallTenenbaumMinimum

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

theorem cut_ge_P {h : ι → ℕ} {P : ℕ} (hP : 2 ≤ P) {x U η : ℝ} (hx : 1 ≤ x) (hU : 1 ≤ U)
    (hη : 0 ≤ η) (hY0P : (P : ℝ) ≤ cut x U 0) {n : ℕ}
    (hkept : smoothPart h (Nat.primesLE (P ^ 2)) n ≤ x ^ η) :
    (P : ℝ) ≤ cut x U (jIdx h P x U η n) := by
  obtain ⟨-, hmin⟩ := jIdx_spec hP hx hU hη h n
  rcases hj : jIdx h P x U η n with _ | j
  · exact hY0P
  · by_contra hlt
    push Not at hlt
    have h1 := hmin j (by omega)
    have hY0 : 0 ≤ cut x U (j + 1) := (Real.exp_pos _).le
    have hsub : pool P (cut x U j) ⊆ Nat.primesLE (P ^ 2) := by
      intro p hp
      obtain ⟨hp1, -, hp3⟩ := (mem_pool (Real.exp_pos _).le).1 hp
      rw [← cut, ← cut_succ_sq] at hp3
      have h2 : (p : ℝ) < (P : ℝ) ^ 2 := lt_of_le_of_lt hp3 (by nlinarith)
      exact Nat.mem_primesLE.2 ⟨by exact_mod_cast h2.le, hp1⟩
    have h3 := smoothPart_mono h hsub (fun p hp => (Nat.mem_primesLE.1 hp).2.one_lt.le) n
    have h4 : x ^ η ≤ x ^ (2 * η) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    linarith

/-- The modulus of the record: primes up to `P`, the pool and the window. -/
theorem prod_cexp_le (h : ι → ℕ) {P : ℕ} {x η Y : ℝ} (hPY : (P : ℝ) ≤ Y) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ (p : ℝ) ≤ Y ^ 2) (a : ℕ → ℕ) (n : ℕ)
    (hA : smoothPart h (Nat.primesLE (P ^ 2)) n ≤ x ^ η)
    (hS : smoothPart h (pool P Y) n ≤ x ^ (2 * η))
    (hW : ∏ p ∈ window Y, (p : ℝ) ^ a p ≤ x ^ (2 * η)) (hWQ : window Y ⊆ Q) :
    ∏ p ∈ Q, (p : ℝ) ^ cexp h Y a n p ≤ x ^ η * x ^ (2 * η) * x ^ (2 * η) := by
  have hY0 : 0 ≤ Y := le_trans (by positivity) hPY
  rw [← prod_filter_mul_prod_filter_not Q (fun p : ℕ => (p : ℝ) ≤ Y),
    ← prod_filter_mul_prod_filter_not (Q.filter (fun p : ℕ => (p : ℝ) ≤ Y)) (fun p => p ≤ P)]
  have h1 : ∏ p ∈ (Q.filter (fun p : ℕ => (p : ℝ) ≤ Y)).filter (fun p => p ≤ P),
      (p : ℝ) ^ cexp h Y a n p ≤ x ^ η := by
    refine le_trans ?_ hA
    unfold smoothPart
    refine le_trans (le_of_eq (prod_congr rfl fun p hp => ?_))
      (prod_le_prod_of_subset_of_one_le₀ (s := (Q.filter (fun p : ℕ => (p : ℝ) ≤ Y)).filter
        (fun p => p ≤ P)) ?_ (fun _ _ => by positivity) (fun p hp _ =>
          one_le_pow₀ (by exact_mod_cast (Nat.mem_primesLE.1 hp).2.one_lt.le)))
    · simp only [mem_filter] at hp
      simp only [cexp, ite_eq_left hp.1.2]
    · intro p hp
      simp only [mem_filter] at hp
      exact Nat.mem_primesLE.2 ⟨le_trans hp.2 (Nat.le_self_pow (by norm_num) P), (hQ p hp.1.1).1⟩
  have h2 : ∏ p ∈ (Q.filter (fun p : ℕ => (p : ℝ) ≤ Y)).filter (fun p => ¬ p ≤ P),
      (p : ℝ) ^ cexp h Y a n p ≤ x ^ (2 * η) := by
    refine le_trans ?_ hS
    unfold smoothPart
    refine le_trans (le_of_eq (prod_congr rfl fun p hp => ?_))
      (prod_le_prod_of_subset_of_one_le₀ (s := (Q.filter (fun p : ℕ => (p : ℝ) ≤ Y)).filter
        (fun p => ¬ p ≤ P)) ?_ (fun _ _ => by positivity) (fun p hp _ =>
          one_le_pow₀ (by exact_mod_cast ((mem_pool hY0).1 hp).1.one_lt.le)))
    · simp only [mem_filter] at hp
      simp only [cexp, ite_eq_left hp.1.2]
    · intro p hp
      simp only [mem_filter] at hp
      exact (mem_pool hY0).2 ⟨(hQ p hp.1.1).1, by omega, hp.1.2⟩
  have h3 : ∏ p ∈ Q.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Y), (p : ℝ) ^ cexp h Y a n p ≤
      x ^ (2 * η) := by
    refine le_trans (le_of_eq ?_) hW
    have e : Q.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Y) = window Y := by
      ext p
      simp only [mem_filter, window, not_le]
      constructor
      · rintro ⟨hp, hpY⟩
        exact ⟨Nat.mem_primesLE.2 ⟨Nat.le_floor (hQ p hp).2, (hQ p hp).1⟩, hpY⟩
      · rintro hp
        exact ⟨hWQ (mem_filter.2 hp), hp.2⟩
    rw [e]
    refine prod_congr rfl fun p hp => ?_
    have : ¬ (p : ℝ) ≤ Y := not_le.2 (mem_filter.1 hp).2
    simp only [cexp, ite_eq_right this]
  have hxη : 0 ≤ x ^ η := by
    by_cases hx : 0 ≤ x
    · exact Real.rpow_nonneg hx _
    · exact le_trans (prod_nonneg fun _ _ => by positivity) hA
  have hx2 : 0 ≤ x ^ (2 * η) := le_trans (prod_nonneg fun _ _ => by positivity) hS
  have h0 : ∀ S : Finset ℕ, 0 ≤ ∏ p ∈ S, (p : ℝ) ^ cexp h Y a n p :=
    fun S => prod_nonneg fun _ _ => by positivity
  calc _ ≤ x ^ η * x ^ (2 * η) * x ^ (2 * η) :=
        mul_le_mul (mul_le_mul h1 h2 (h0 _) hxη) h3 (h0 _) (by positivity)

/-- **The conditions of one record.** -/
theorem record_conditions [Nonempty ι] {f : ι → ArithmeticFunction ℝ} {b : ι → ℝ} {B : ℝ}
    (hf : MultData f b B) {K : ℕ} (hK : ∀ i, ∀ p : ℕ, p.Prime → ∀ ν : ℕ,
      1 ≤ f i (p ^ ν) ∧ f i (p ^ ν) ≤ ((ν : ℝ) + 1) ^ K) {h : ι → ℕ}
    (hh : Function.Injective h) {P : ℕ} (hP16 : 16 ≤ P) (hPh : ∀ i, h i < P)
    {F : (ι → ℝ) → ℝ} {D : ℝ} (hF : TestFunction F D) {ℓ : ℕ} (hD : D ≤ 2 ^ ℓ) {x U η H : ℝ}
    (hx : 1 < x) (hU : 1 ≤ U) (hη : 0 < η) (hH : 0 ≤ H) (hY0P : (P : ℝ) ≤ cut x U 0)
    (hY0η : cut x U 0 ^ 2 ≤ x ^ η) {u v n : ℕ} (hn : n ∈ Ioc u v)
    (hnx : ∀ i, ((n + h i : ℕ) : ℝ) ≤ x ^ 2) (Emax : ℕ) (hE : ∀ i, n + h i ≤ Emax)
    (hkept : smoothPart h (Nat.primesLE (P ^ 2)) n ≤ x ^ η) {j : ℕ}
    (hj : jIdx h P x U η n = j) :
    (P : ℝ) ≤ cut x U j ∧
    (∀ p ∉ Nat.primesLE ⌊cut x U j ^ 2⌋₊,
      recOf h (cut x U j) (winExp h P x η (cut x U j) j n) n p = none) ∧
    (∀ p ∈ Nat.primesLE ⌊cut x U j ^ 2⌋₊,
      recOf h (cut x U j) (winExp h P x η (cut x U j) j n) n p ∈ states Emax) ∧
    n ∈ recordSet h (Nat.primesLE ⌊cut x U j ^ 2⌋₊) (pool P (cut x U j))
      (recOf h (cut x U j) (winExp h P x η (cut x U j) j n) n) u v ∧
    (∏ p ∈ Nat.primesLE ⌊cut x U j ^ 2⌋₊,
      (modOf p (recOf h (cut x U j) (winExp h P x η (cut x U j) j n) n p) : ℝ)) ≤ x ^ (5 * η) ∧
    F (fun i => f i (n + h i)) ≤ (2 ^ ℓ * Real.exp (((K * ℓ : ℕ) : ℝ) * (2 * (2 ^ j * U)))) *
      (∏ p ∈ Nat.primesLE ⌊cut x U j ^ 2⌋₊,
        wt P (cut x U j) (K * ℓ) p (recOf h (cut x U j) (winExp h P x η (cut x U j) j n) n p)) *
      powFn F b (marks (markOf P (cut x U j)) (Nat.primesLE ⌊cut x U j ^ 2⌋₊)
        (recOf h (cut x U j) (winExp h P x η (cut x U j) j n) n)) ∧
    1 ≤ (Real.exp (η * H * U) * Real.exp (-(η * H * (2 ^ j * U)))) *
      ∏ p ∈ Nat.primesLE ⌊cut x U j ^ 2⌋₊, sv P (H / Real.log (cut x U j)) p
        (recOf h (cut x U j) (winExp h P x η (cut x U j) j n) n p) := by
  set Y := cut x U j with hYdef
  set V := 2 ^ j * U with hV
  set a := winExp h P x η Y j n with ha
  set Q := Nat.primesLE ⌊Y ^ 2⌋₊ with hQ
  have hx1 : 1 ≤ x := hx.le
  have hP2 : 2 ≤ P := by omega
  have hn1 : 1 ≤ n := by have := (mem_Ioc.1 hn).1; omega
  have hYP : (P : ℝ) ≤ Y := by rw [hYdef, ← hj]; exact cut_ge_P hP2 hx1 hU hη.le hY0P hkept
  have hY16 : (16 : ℝ) ≤ Y := le_trans (by exact_mod_cast hP16) hYP
  have hY1 : 1 < Y := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hV0 : 0 < V := by positivity
  have hlY : Real.log Y = Real.log x / V := by rw [hYdef, cut, Real.log_exp]
  have hlY0 : 0 < Real.log Y := Real.log_pos hY1
  obtain ⟨ha1, ha2⟩ := winExp_le h P x η Y j n
  have ha3 : ∀ p, a p ≠ 0 → p.Prime ∧ Y < p ∧ (p : ℝ) ≤ Y ^ 2 := by
    intro p hp
    have h1 : p ∈ window Y := by
      by_contra h2; exact hp (ha2 p h2)
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    exact ⟨(Nat.mem_primesLE.1 h3).2, h4,
      (Nat.le_floor_iff (by positivity)).1 (Nat.mem_primesLE.1 h3).1⟩
  obtain ⟨hSj, hmin⟩ := jIdx_spec hP2 hx1 hU hη.le h n
  rw [hj] at hSj hmin
  -- cutoffs are decreasing
  have hYY0 : Y ≤ cut x U 0 := by
    rw [hYdef]; unfold cut
    apply Real.exp_le_exp.2
    apply div_le_div_of_nonneg_left hlx.le (by positivity)
    simp only [pow_zero, one_mul]
    nlinarith [show (1 : ℝ) ≤ 2 ^ j from one_le_pow₀ (by norm_num)]
  have hY2 : Y ^ 2 ≤ x ^ η := le_trans (pow_le_pow_left₀ hY0 hYY0 2) hY0η
  refine ⟨hYP, recOf_support hY1.le ha3, fun p _ => recOf_states ha1 hn1 Emax hE p,
    recOf_mem_recordSet hY0 ha1 hn Q, ?_, ?_, ?_⟩
  · -- the modulus
    rw [prod_modOf_recOf]
    have hWQ : window Y ⊆ Q := filter_subset _ _
    have hQ' : ∀ p ∈ Q, p.Prime ∧ (p : ℝ) ≤ Y ^ 2 := fun p hp =>
      ⟨(Nat.mem_primesLE.1 hp).2, (Nat.le_floor_iff (by positivity)).1 (Nat.mem_primesLE.1 hp).1⟩
    have hxη1 : 1 ≤ x ^ η := Real.one_le_rpow hx1 hη.le
    have hW : ∏ p ∈ window Y, (p : ℝ) ^ a p ≤ x ^ (2 * η) := by
      refine (winExp_prod_le h P hx1 hη.le hY1.le j n).trans ?_
      rw [two_mul, Real.rpow_add (by linarith)]
      exact mul_le_mul_of_nonneg_left hY2 (by linarith)
    refine (prod_cexp_le h hYP Q hQ' a n hkept hSj hW hWQ).trans (le_of_eq ?_)
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    ring_nf
  · exact pointwise_recOf hf hK hh hPh hF hD hY1 (by linarith) (by rw [hlY]; field_simp; rfl)
      hn1 hnx
  · -- the saving
    rw [prod_sv_recOf]
    set T := ∏ p ∈ Q.filter (fun p => P < p), (p : ℝ) ^ cexp h Y a n p with hT
    have hT1 : 1 ≤ T := one_le_prod₀ fun p hp => one_le_pow₀
      (by exact_mod_cast (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2.one_lt.le)
    have hρ0 : 0 ≤ H / Real.log Y := div_nonneg hH hlY0.le
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      have hV1 : V = U := by rw [hV]; simp
      rw [hV1, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      exact Real.one_le_rpow hT1 hρ0
    · -- some product above `x ^ η`
      have hTx : x ^ η ≤ T := by
        have hsubP : pool P Y ⊆ Q.filter (fun p => P < p) := by
          intro p hp
          obtain ⟨hp1, hp2, hp3⟩ := (mem_pool hY0).1 hp
          refine mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨Nat.le_floor ?_, hp1⟩, hp2⟩
          nlinarith [show (1 : ℝ) ≤ p by exact_mod_cast hp1.one_lt.le]
        have hsubW : window Y ⊆ Q.filter (fun p => P < p) := by
          intro p hp
          obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
          exact mem_filter.2 ⟨hp1, Nat.cast_lt.1 (lt_of_le_of_lt hYP hp2)⟩
        have hone : ∀ p ∈ Q.filter (fun p => P < p), (1 : ℝ) ≤ (p : ℝ) ^ cexp h Y a n p :=
          fun p hp => one_le_pow₀
            (by exact_mod_cast (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2.one_lt.le)
        by_cases hSη : smoothPart h (pool P Y) n ≤ x ^ η
        · have hprev := hmin (j - 1) (by omega)
          have hY' : cut x U (j - 1) = Y ^ 2 := by
            rw [hYdef, ← cut_succ_sq x U (j - 1), Nat.sub_add_cancel hj0]
          rw [hY'] at hprev
          have hw := winExp_spec h hx1 hη.le hYP hY1.le (by omega : j ≠ 0) hSη hprev
          refine hw.le.trans ?_
          refine le_trans (le_of_eq (prod_congr rfl fun p hp => ?_))
            (prod_le_prod_of_subset_of_one_le₀ hsubW (fun _ _ => by positivity)
              (fun p hp _ => hone p hp))
          have : ¬ (p : ℝ) ≤ Y := not_le.2 (mem_filter.1 hp).2
          simp only [cexp, ite_eq_right this, ha]
        · push Not at hSη
          refine hSη.le.trans ?_
          unfold smoothPart
          refine le_trans (le_of_eq (prod_congr rfl fun p hp => ?_))
            (prod_le_prod_of_subset_of_one_le₀ hsubP (fun _ _ => by positivity)
              (fun p hp _ => hone p hp))
          simp only [cexp, ite_eq_left ((mem_pool hY0).1 hp).2.2]
      have hTρ : x ^ (η * (H / Real.log Y)) ≤ T ^ (H / Real.log Y) := by
        rw [Real.rpow_mul (by linarith)]
        exact Real.rpow_le_rpow (by positivity) hTx hρ0
      have hxe : x ^ (η * (H / Real.log Y)) = Real.exp (η * H * V) := by
        rw [Real.rpow_def_of_pos (by linarith), hlY]
        congr 1
        field_simp
      rw [hxe] at hTρ
      have hU' : 0 ≤ η * H * U := by positivity
      calc (1 : ℝ) = Real.exp (-(η * H * V)) * Real.exp (η * H * V) := by
            rw [← Real.exp_add]; simp
        _ ≤ (Real.exp (η * H * U) * Real.exp (-(η * H * V))) * T ^ (H / Real.log Y) := by
            have h1 : 1 ≤ Real.exp (η * H * U) := Real.one_le_exp hU'
            have h2 : 0 ≤ Real.exp (-(η * H * V)) := (Real.exp_pos _).le
            have h3 : Real.exp (-(η * H * V)) * Real.exp (η * H * V) ≤
                Real.exp (-(η * H * V)) * T ^ (H / Real.log Y) :=
              mul_le_mul_of_nonneg_left hTρ h2
            have h4 : 0 ≤ Real.exp (-(η * H * V)) * T ^ (H / Real.log Y) := by positivity
            nlinarith

end HallTenenbaumMinimum
