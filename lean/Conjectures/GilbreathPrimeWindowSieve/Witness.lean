import Conjectures.GilbreathPrimeWindowSieve.WitnessTriangle2

/-!
# The README witness: 969 consecutive primes with depth-968 entry 4

The interval `[1693182318736717, 1693182318771707]` contains exactly the 969 primes listed in
`WitnessData1`–`WitnessData5` (each certified by a Lucas certificate; every other integer of
the interval has a certified divisor), so they are consecutive primes `p_i, …, p_{i+968}`.
Their iterated absolute differences (raw prime array, depth `0` = the primes) end in `4` at
depth `968`; equivalently the normalized array has `a^{(967)} = 2` there.
-/

namespace GilbreathPrimeWindowSieve

/-- Left endpoint of the witness interval. -/
def witLo : ℕ := 1693182318736717

/-- Right endpoint of the witness interval. -/
def witHi : ℕ := 1693182318771707

theorem witPrimes_length : witPrimes.length = 969 := by decide +kernel

theorem witPrimes_incB : incB witPrimes = true := by decide +kernel

theorem witPrimes_head : witPrimes.getD 0 0 = witLo := by decide +kernel

theorem witPrimes_last : witPrimes.getD 968 0 = witHi := by decide +kernel

theorem witPrimes_prime : ∀ p ∈ witPrimes, p.Prime := by
  intro p hp
  simp only [witPrimes, List.mem_append] at hp
  rcases hp with (((h | h) | h) | h) | h
  · exact witPrimes1_prime p h
  · exact witPrimes2_prime p h
  · exact witPrimes3_prime p h
  · exact witPrimes4_prime p h
  · exact witPrimes5_prime p h

theorem witPrimes_complete : ∀ n, witLo ≤ n → n ≤ witHi → n.Prime → n ∈ witPrimes := by
  intro n h1 h2 hn
  simp only [witPrimes, List.mem_append]
  unfold witLo at h1; unfold witHi at h2
  by_cases a1 : n < 1693182318743233
  · exact Or.inl (Or.inl (Or.inl (Or.inl (witPrimes1_complete n h1 a1 hn))))
  by_cases a2 : n < 1693182318751513
  · exact Or.inl (Or.inl (Or.inl (Or.inr (witPrimes2_complete n (by omega) a2 hn))))
  by_cases a3 : n < 1693182318758783
  · exact Or.inl (Or.inl (Or.inr (witPrimes3_complete n (by omega) a3 hn)))
  by_cases a4 : n < 1693182318765533
  · exact Or.inl (Or.inr (witPrimes4_complete n (by omega) a4 hn))
  · exact Or.inr (witPrimes5_complete n (by omega) (by omega) hn)

/-- A strictly increasing list of primes containing every prime between its first and last
entries lists consecutive primes. -/
theorem nthPrime_of_list (L : List ℕ) (n : ℕ) (hlen : L.length = n + 1) (hinc : incB L = true)
    (hprime : ∀ p ∈ L, p.Prime)
    (hcomp : ∀ p, L.getD 0 0 ≤ p → p ≤ L.getD n 0 → p.Prime → p ∈ L) :
    ∀ t, t ≤ n → nthPrime (Nat.count Nat.Prime (L.getD 0 0) + t) = L.getD t 0 := by
  have hmem : ∀ t, t ≤ n → L.getD t 0 ∈ L := by
    intro t ht
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have hs := incB_strict hinc
  intro t
  induction t with
  | zero => intro _; rw [Nat.add_zero]; exact nthPrime_count (hprime _ (hmem 0 (by omega)))
  | succ t ih =>
    intro ht
    rw [← Nat.add_assoc]
    refine nthPrime_succ_eq (hprime _ (hmem _ ht)) ?_ ?_
    · rw [ih (by omega)]; exact hs t (t + 1) (by omega) (by omega)
    · intro p hp h1 h2
      rw [ih (by omega)] at h1
      have hlo : L.getD 0 0 ≤ p := by
        rcases Nat.eq_zero_or_pos t with rfl | h0
        · omega
        · have := hs 0 t h0 (by omega); omega
      have hhi : p ≤ L.getD n 0 := by
        rcases (show t + 1 = n ∨ t + 1 < n by omega) with h | h
        · rw [← h]; omega
        · have := hs (t + 1) n h (by omega); omega
      obtain ⟨u, hu, hpu⟩ := List.getElem_of_mem (hcomp p hlo hhi hp)
      rw [← List.getD_eq_getElem _ 0 hu] at hpu
      rw [← hpu] at h1 h2
      rcases lt_trichotomy u t with h | h | h
      · exact absurd h1 (not_lt.2 (le_of_lt (hs u t h (by omega))))
      · subst h; exact lt_irrefl _ h1
      · rcases lt_trichotomy u (t + 1) with h' | h' | h'
        · omega
        · subst h'; exact lt_irrefl _ h2
        · exact absurd h2 (not_lt.2 (le_of_lt (hs (t + 1) u h' (by omega))))

/-- The listed primes are `p_i, p_{i+1}, …, p_{i+968}` with `i = π(witLo) - 1`. -/
theorem nthPrime_witness (t : ℕ) (ht : t < 969) :
    nthPrime (Nat.count Nat.Prime witLo + t) = witPrimes.getD t 0 := by
  have := nthPrime_of_list witPrimes 968 witPrimes_length witPrimes_incB witPrimes_prime
    (by rw [witPrimes_head, witPrimes_last]; exact witPrimes_complete) t (by omega)
  rwa [witPrimes_head] at this

theorem diffsIter_witPrimes : diffsIter 968 witPrimes = witRow968 := by
  rw [show 968 = 100 + 100 + 100 + 100 + 100 + 100 + 100 + 100 + 100 + 68 by norm_num]
  simp only [diffsIter_add, witRow100_eq, witRow200_eq, witRow300_eq, witRow400_eq,
    witRow500_eq, witRow600_eq, witRow700_eq, witRow800_eq, witRow900_eq, witRow968_eq]

/-- The raw prime array in terms of the normalized array: for `i ≥ 1` and `r ≥ 1`,
`absDiff (p_{i+·}) (r+1) j = 2 a^{(r)}_{i+j}`. -/
theorem rawDiff_eq_two_mul_arr {i : ℕ} (hi : 1 ≤ i) :
    ∀ r, 1 ≤ r → ∀ j, absDiff (fun t => (nthPrime (i + t) : ℤ)) (r + 1) j = 2 * arr r (i + j) := by
  have h1 : ∀ j, absDiff (fun t => (nthPrime (i + t) : ℤ)) 1 j = 2 * (gap (i + j) + 1) := by
    intro j
    simp only [absDiff]
    rw [show i + (j + 1) = i + j + 1 by omega, (gap_spec (show 1 ≤ i + j by omega)).1,
      abs_of_nonneg (by have := (gap_spec (show 1 ≤ i + j by omega)).2; omega)]
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    intro j
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · show |absDiff _ 1 (j + 1) - absDiff _ 1 j| = 2 * |gap (i + (j + 1)) - gap (i + j)|
      rw [h1, h1, show 2 * (gap (i + (j + 1)) + 1) - 2 * (gap (i + j) + 1) =
        2 * (gap (i + (j + 1)) - gap (i + j)) by ring, abs_mul]
      norm_num
    · show |absDiff _ (r + 1) (j + 1) - absDiff _ (r + 1) j| = 2 * arr (r + 1) (i + j)
      rw [ih hr0, ih hr0, ← mul_sub, abs_mul, show arr (r + 1) (i + j) =
        |arr r (i + j + 1) - arr r (i + j)| from rfl, Nat.add_assoc]
      norm_num

/-- **README witness check.** The primes `p_i, …, p_{i+968}` starting at
`p_i = 1693182318736717` end at `p_{i+968} = 1693182318771707`, and the entry of depth `968`
of their iterated absolute differences (depth `0` = the primes) is `4`; in the normalized
array this is `a^{(967)}_i = 2`. -/
theorem readme_witness :
    ∃ i : ℕ, 1 ≤ i ∧ nthPrime i = 1693182318736717 ∧ nthPrime (i + 968) = 1693182318771707 ∧
      absDiff (fun t => (nthPrime (i + t) : ℤ)) 968 0 = 4 ∧ arr 967 i = 2 := by
  have hdiff : absDiff (fun t => (nthPrime (Nat.count Nat.Prime witLo + t) : ℤ)) 968 0 = 4 := by
    rw [absDiff_congr (g := fun t => ((witPrimes.getD t 0 : ℕ) : ℤ)) 968 0
      (fun t _ h => by rw [nthPrime_witness t (by omega)]),
      ← diffsIter_getD 968 witPrimes 0 (by rw [witPrimes_length]; norm_num), diffsIter_witPrimes]
    decide
  have hi1 : 1 ≤ Nat.count Nat.Prime witLo := by
    have h0 := nthPrime_witness 0 (by norm_num)
    rw [Nat.add_zero, witPrimes_head] at h0
    rcases Nat.eq_zero_or_pos (Nat.count Nat.Prime witLo) with h | h
    · rw [h, nthPrime_zero] at h0; unfold witLo at h0; omega
    · exact h
  refine ⟨Nat.count Nat.Prime witLo, hi1, ?_, ?_, hdiff, ?_⟩
  · have := nthPrime_witness 0 (by norm_num); rwa [Nat.add_zero, witPrimes_head] at this
  · have := nthPrime_witness 968 (by norm_num); rwa [witPrimes_last] at this
  · have := rawDiff_eq_two_mul_arr hi1 967 (by norm_num) 0
    rw [hdiff, Nat.add_zero] at this
    omega

end GilbreathPrimeWindowSieve
