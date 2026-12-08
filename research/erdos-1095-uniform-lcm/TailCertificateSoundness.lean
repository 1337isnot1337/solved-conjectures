import TailBaseCatalogue
import IntervalWitnesses

set_option autoImplicit false

namespace ErdosSelfridgeInterval.Tail

private theorem prime_rejects_factor {p : Nat} (hp : p.Prime) (d : Nat) :
    Compact.isProperFactor p d = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨hd1, hdp, hmod⟩ : 1 < d ∧ d < p ∧ p % d = 0 := of_decide_eq_true h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr hmod) with h | h <;> omega

private theorem retainedBases_has_prime {p start : Nat} {factors : List Nat}
    (hp : p.Prime) (hlo : start ≤ p) (hhi : p < start + factors.length) :
    p ∈ retainedBases start factors := by
  induction factors generalizing start with
  | nil => simp at hhi; omega
  | cons d ds ih =>
    by_cases heq : start = p
    · subst start
      simp [retainedBases, prime_rejects_factor hp]
    · have ht : p ∈ retainedBases (start + 1) ds :=
        ih (by omega) (by simp only [List.length_cons] at hhi; omega)
      unfold retainedBases
      split
      · exact ht
      · exact List.mem_cons_of_mem _ ht

private theorem checkPages_has_prime {p start stop : Nat} {pages : List BasePage}
    (h : checkPages stop start pages = true) (hp : p.Prime)
    (hlo : start ≤ p) (hhi : p < stop) :
    p ∈ candidateBases pages := by
  induction pages generalizing start with
  | nil =>
    have hs : start = stop := by simpa [checkPages] using h
    omega
  | cons page rest ih =>
    simp only [checkPages, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hk : p < start + page.factors.length
    · have hm : p ∈ page.candidates := by
        rw [h.1.2]
        exact retainedBases_has_prime hp (by omega) (by omega)
      simp [candidateBases, hm]
    · have hm : p ∈ candidateBases rest := ih h.2 (by omega)
      simp [candidateBases] at hm ⊢
      exact Or.inr hm

/-- The shared catalogue retains every prime up to the end of the witness file. -/
theorem tailBases_has_prime {p : Nat} (hp : p.Prime) (hhi : p ≤ 100000) :
    p ∈ tailBases := by
  rw [tailBases_eq]
  exact checkPages_has_prime tailPages_checked hp hp.two_le (by omega)

private theorem divisor_dvd_LCM {a d : Nat} (hd : 1 ≤ d ∧ d ≤ a) :
    d ∣ witnessLCM a :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr hd)

private theorem fold_bound_dvd_LCM {a acc : Nat} {ds : List Nat}
    (hacc : acc ∣ witnessLCM a) (hd : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ a) :
    ds.foldl multiplyCoprime acc ∣ witnessLCM a := by
  induction ds generalizing acc with
  | nil => exact hacc
  | cons d ds ih =>
    simp only [List.foldl_cons]
    apply ih _ (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    unfold multiplyCoprime
    split
    next hg =>
      have hc : Nat.Coprime acc d := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm acc d, Nat.gcd_rec d acc]
        exact hg
      exact hc.mul_dvd_of_dvd_of_dvd hacc (divisor_dvd_LCM (hd d List.mem_cons_self))
    next => exact hacc

private theorem checkDigits_sound {p fuel a b n : Nat} (hab : a ≤ b)
    (hcheck : Compact.checkDigits p fuel a b n = true) (j : Nat) :
    intervalResidueUpper p (a / p ^ j) (b / p ^ j) ≤ (n / p ^ j) % p := by
  induction fuel generalizing a b n j with
  | zero =>
    have hb : b = 0 := by simpa [Compact.checkDigits] using hcheck
    have ha : a = 0 := by omega
    simp [ha, hb, intervalResidueUpper]
  | succ fuel ih =>
    by_cases hb : b = 0
    · have ha : a = 0 := by omega
      simp [ha, hb, intervalResidueUpper]
    simp [Compact.checkDigits, hb, Bool.and_eq_true] at hcheck
    cases j with
    | zero => simpa using hcheck.1
    | succ j =>
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using
        ih (Nat.div_le_div_right hab) hcheck.2 j

private theorem checkRow_sound {row : CheckedRow} {k : Nat} {bases : List Nat}
    (cover : ∀ p : Nat, p.Prime → p ≤ row.upper → p ∈ bases)
    (h : checkRow bases row = true) (hlo : row.lower ≤ k) (hhi : k ≤ row.upper) :
    IsWitness k row.witness := by
  simp only [checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hdiv : boundFromDivisors row.divisors ∣ witnessLCM row.lower :=
    fold_bound_dvd_LCM (Nat.one_dvd _) h.1.2
  have hpos : 0 < witnessLCM row.lower := by
    unfold witnessLCM
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun x hx =>
      Nat.ne_of_gt (Finset.mem_Icc.mp hx).1)
  apply isWitness_of_intervalDigits hlo hhi h.1.1.1
    (h.1.1.2.trans_le (Nat.le_of_dvd hpos hdiv))
  intro p hp hpb j
  have hbase : checkPrimeDigits row p = true := by
    have ht := h.2 p (cover p hp hpb)
    simpa only [Nat.not_lt.mpr hpb, decide_false, Bool.false_or] using ht
  exact (checkDigits_sound (max_le (hlo.trans hhi) hpb) hbase j).trans
    (truncatedDigit_le row.witness p _ j hp.pos)

private theorem checkRows_sound {rows : List CheckedRow} {start stop k : Nat}
    (h : checkRows tailBases stop start rows = true)
    (hstop : stop ≤ 100001) (hlo : start ≤ k) (hhi : k < stop) :
    ∃ n, IsWitness k n := by
  induction rows generalizing start with
  | nil =>
    have heq : start = stop := by simpa [checkRows] using h
    omega
  | cons row rest ih =>
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hk : k ≤ row.upper
    · refine ⟨row.witness, checkRow_sound ?_ h.1.2 (h.1.1.1.trans_le hlo) hk⟩
      intro p hp hpb
      have hupper := h.1.1.2.2
      exact tailBases_has_prime hp (by omega)
    · exact ih h.2 (by omega)

/-- Accepted rows using the shared prime catalogue produce binomial witnesses. -/
theorem tailWitnesses {rows : List CheckedRow} {start stop k : Nat}
    (h : checkRows tailBases stop start rows = true)
    (hstop : stop ≤ 100001) (hlo : start ≤ k) (hhi : k < stop) :
    ∃ n, IsWitness k n :=
  checkRows_sound h hstop hlo hhi

end ErdosSelfridgeInterval.Tail
