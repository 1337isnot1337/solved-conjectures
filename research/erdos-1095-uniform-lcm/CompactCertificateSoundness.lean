import CompactRows
import SmallIndices

set_option autoImplicit false

namespace ErdosSelfridgeInterval.Compact

private theorem checkDigits_sound {p fuel a b n : Nat} (hab : a ≤ b)
    (hcheck : checkDigits p fuel a b n = true) (j : Nat) :
    intervalResidueUpper p (a / p ^ j) (b / p ^ j) ≤ (n / p ^ j) % p := by
  induction fuel generalizing a b n j with
  | zero =>
    have hb : b = 0 := by simpa [checkDigits] using hcheck
    have ha : a = 0 := by omega
    simp [ha, hb, intervalResidueUpper]
  | succ fuel ih =>
    by_cases hb : b = 0
    · have ha : a = 0 := by omega
      simp [ha, hb, intervalResidueUpper]
    simp [checkDigits, hb, Bool.and_eq_true] at hcheck
    cases j with
    | zero => simpa using hcheck.1
    | succ j =>
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using
        ih (Nat.div_le_div_right hab) hcheck.2 j

private theorem foldl_lcm_dvd_iff (values : List Nat) (initial m : Nat) :
    values.foldl Nat.lcm initial ∣ m ↔ initial ∣ m ∧ ∀ x ∈ values, x ∣ m := by
  induction values generalizing initial with
  | nil => simp
  | cons n values ih =>
    simp only [List.foldl_cons, ih, Nat.lcm_dvd_iff, List.forall_mem_cons, and_assoc]

private theorem computeLCM_eq (k : Nat) : computeLCM k = witnessLCM k := by
  have spec (m : Nat) : computeLCM k ∣ m ↔ witnessLCM k ∣ m := by
    rw [computeLCM, foldl_lcm_dvd_iff, witnessLCM, Finset.lcm_dvd_iff]
    simp only [one_dvd, true_and, id_eq]
    have mem (x : Nat) : x ∈ List.range' 1 k ↔ x ∈ Finset.Icc 1 k := by
      rw [List.mem_range', Finset.mem_Icc]
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp only [one_mul]
        omega
      · rintro ⟨h₁, h₂⟩
        refine ⟨x - 1, by omega, ?_⟩
        simp only [one_mul]
        omega
    simp only [mem]
  exact Nat.dvd_antisymm ((spec _).2 (dvd_refl _)) ((spec _).1 (dvd_refl _))

private theorem prime_rejects_factor {p : Nat} (hp : p.Prime) (d : Nat) :
    isProperFactor p d = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨hd1, hdp, hmod⟩ : 1 < d ∧ d < p ∧ p % d = 0 :=
    of_decide_eq_true h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr hmod) with h | h <;> omega

private theorem checkBases_sound {row : WitnessRow} {start p : Nat} {hints : List Nat}
    (h : checkBases row start hints = true) (hp : p.Prime)
    (hlo : start ≤ p) (hhi : p ≤ row.upper) :
    checkBase row p = true := by
  induction hints generalizing start with
  | nil =>
    simp [checkBases] at h
    omega
  | cons d ds ih =>
    have hbound : ¬ row.upper < start := by omega
    simp only [checkBases, hbound, decide_false, Bool.false_or, Bool.and_eq_true] at h
    by_cases heq : start = p
    · simpa only [heq, prime_rejects_factor hp, Bool.false_or] using h.1
    · exact ih h.2 (by omega)

private theorem checkRow_sound {hints : List Nat} {row : WitnessRow} {k : Nat}
    (h : checkRow hints row = true) (hlo : row.lower ≤ k) (hhi : k ≤ row.upper) :
    IsWitness k row.witness := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at h
  apply isWitness_of_intervalDigits hlo hhi h.1.1
    (by simpa only [computeLCM_eq] using h.1.2)
  intro p hp hpb j
  have hbase := checkBases_sound h.2 hp hp.two_le hpb
  have hdigit := checkDigits_sound (max_le (hlo.trans hhi) hpb) hbase j
  exact hdigit.trans (truncatedDigit_le row.witness p (row.upper.log2 + 1) j hp.pos)

private theorem checkRows_sound {hints : List Nat} {stop start k : Nat}
    {rows : List WitnessRow}
    (h : checkRows hints stop start rows = true) (hstart : start ≤ k) (hstop : k < stop) :
    ∃ n, IsWitness k n := by
  induction rows generalizing start with
  | nil =>
    have heq : start = stop := by simpa [checkRows] using h
    omega
  | cons row rest ih =>
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hk : k ≤ row.upper
    · exact ⟨row.witness, checkRow_sound h.1.2 (h.1.1.1.trans_le hstart) hk⟩
    · exact ih h.2 (by omega)

/-- Every accepted compact batch gives an actual binomial witness at each covered index. -/
theorem checkBatch_sound {start stop k : Nat} {data : Batch}
    (h : checkBatch start stop data = true) (hlo : start ≤ k) (hhi : k < stop) :
    ∃ n, IsWitness k n :=
  checkRows_sound h hlo hhi

/-- The original witness file gives a witness at every index from 528 through 912. -/
theorem witness_from_528_through_912 {k : Nat} (hlo : 528 ≤ k) (hhi : k ≤ 912) :
    ∃ n, IsWitness k n := by
  by_cases h₁ : k < 612
  · exact checkBatch_sound rows65To68_check hlo h₁
  by_cases h₂ : k < 704
  · exact checkBatch_sound rows69To72_check (by omega) h₂
  by_cases h₃ : k < 804
  · exact checkBatch_sound rows73To76_check (by omega) h₃
  exact checkBatch_sound rows77To80_check (by omega) (by omega)

/-- The exceptions to the strict bound from 2 through 912 are exactly 2, 3 and 6. -/
theorem witness_through_912_iff {k : Nat} (hlo : 2 ≤ k) (hhi : k ≤ 912) :
    (∃ n, IsWitness k n) ↔ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 6 := by
  by_cases hk : k ≤ 527
  · exact witness_through_527_iff hlo hk
  constructor
  · intro _
    omega
  · intro _
    exact witness_from_528_through_912 (by omega) hhi

end ErdosSelfridgeInterval.Compact
