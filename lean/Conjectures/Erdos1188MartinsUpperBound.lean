import Conjectures.Erdos1188CoveringSystems.Main
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Erdős 1188: Martins's upper bounds and the two limits without hypothesis

`Erdos1188CoveringSystems.main_theorem` derives the two limits
`log F(x) / (x log x) → 1 - log 2` and `k(x) / x → 1 - log 2` from the lower bounds
(`Erdos1188CoveringSystems.lower_bound`, proved there) and one hypothesis, `MartinsUpper`.  This
module proves `MartinsUpper` (`martinsUpper`), following Section 1 of the written proof, and
states the two limits with no hypothesis (`limits`, `tendsto_log_F`, `tendsto_k`).  Here `F x`
counts the minimal covering systems with distinct moduli in `[2,x]`, with their residues, and
`k x` is their largest number of classes (definitions in `Erdos1188CoveringSystems.Basic`).

* Finite facts.  Let `S` be a minimal covering system with distinct moduli in `[2,x]`.  If a prime
  `p` divides one of its moduli, then at least `p` of its moduli are multiples of `p`
  (`prime_le_card_multiples`), so `p² ≤ x` (`prime_sq_le`).  So every modulus of `S` lies in the
  set `eligible x` of integers in `[2,x]` all of whose prime factors `p` satisfy `p² ≤ x`.  Writing
  `E(x)` for its size, `S` has at most `E(x)` classes (`numClasses_le`, `k_le_card_eligible`) and
  `F(x) ≤ (x + 1)^{E(x)}` (`F_le_pow`).
* Counting the eligible moduli (here every sum over `p` runs over primes).
  `E(x) + ∑_{√x < p ≤ x} ⌊x/p⌋ ≤ x` (`card_eligible_add_sum_le`).
  The lower Mertens tail `∑_{Z < p ≤ x} 1/p ≥ log log (x+1) - log log (Z+1) - (log 4 + 3)/log Z`
  for `2 ≤ Z ≤ x` (`tail_bound_lower`) follows by partial summation from the estimates `Sm_ge` and
  `Sm_le` of `Erdos1188CoveringSystems.Mertens`.  With Mathlib's Chebyshev bound for the rounding
  loss, `E(x) ≤ (1 - log 2) x + 24 x / log x` for `x ≥ 2` (`card_eligible_le`).
* Upper bounds.  For `x ≥ 2`, `k(x) ≤ (1 - log 2) x + 24 x / log x` (`k_le_explicit`) and
  `log F(x) ≤ (1 - log 2) x log x + 25 x` (`log_F_le_explicit`).  These give `martinsUpper`.
* Section 7 of the written proof.  For every real `ε` and every `δ > 0`, for all large `x`, at most
  a proportion `exp((-ε + δ) x log x)` of the `F(x)` systems omit at least `ε x` eligible moduli
  (`proportion_omitting_le`).  The number `H(x)` of different sets of moduli of these systems is at
  most `2^{E(x)}` (`H_le_two_pow`), so for every `δ > 0`, `log₂ H(x) ≤ (1 - log 2 + δ) x` for all
  large `x` (`logb_H_le`).  This is only the upper half of the formula
  `log₂ H(x) = (1 - log 2 + o(1)) x` of the written proof; the lower half, which prescribes subsets
  of a large set of moduli, is not proved here.
-/

namespace Erdos1188MartinsUpperBound

open Finset Filter Topology Erdos1188CoveringSystems

/-! ### Martins's smoothness argument -/

/-- The set of moduli of the classes of `S`. -/
def usedModuli {x : ℕ} (S : Sys x) : Finset ℕ :=
  (univ.filter fun m => (S m).isSome).map (Function.Embedding.subtype _)

theorem mem_usedModuli {x : ℕ} {S : Sys x} {n : ℕ} :
    n ∈ usedModuli S ↔ ∃ (m : Modulus x) (a : ZMod m), S m = some a ∧ (m : ℕ) = n := by
  simp only [usedModuli, Finset.mem_map, mem_filter, mem_univ, true_and, Option.isSome_iff_exists,
    Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨m, ⟨a, ha⟩, rfl⟩; exact ⟨m, a, ha, rfl⟩
  · rintro ⟨m, a, ha, rfl⟩; exact ⟨m, ⟨a, ha⟩, rfl⟩

theorem card_usedModuli {x : ℕ} (S : Sys x) : (usedModuli S).card = numClasses S :=
  card_map _

theorem usedModuli_subset_Icc {x : ℕ} (S : Sys x) : usedModuli S ⊆ Icc 2 x := by
  intro n hn
  obtain ⟨m, a, -, rfl⟩ := mem_usedModuli.1 hn
  exact m.2

/-- **Martins's counting fact.**  Let `S` be a covering system and let `a₀ (mod m₀)` be a residue
class with a private integer in `S` (`HasPrivate`: an integer of the class that lies in no class of
`S` with a modulus other than `m₀`).  If `p` is a prime factor of `m₀`, then at least `p` of the
moduli of `S` are multiples of `p`. -/
theorem prime_le_card_multiples_of_hasPrivate {x : ℕ} {S : Sys x} (hcov : IsCovering S)
    {m₀ : Modulus x} {a₀ : ZMod m₀} (hpriv : HasPrivate S m₀ a₀) {p : ℕ} (hp : p.Prime)
    (hpm : p ∣ (m₀ : ℕ)) : p ≤ ((usedModuli S).filter (p ∣ ·)).card := by
  classical
  obtain ⟨z, -, hz⟩ := hpriv
  -- the `p`-free part of `x!`
  set L : ℕ := ordCompl[p] (Nat.factorial x) with hL
  have hLp : p.Coprime L := Nat.coprime_ordCompl hp (Nat.factorial_ne_zero x)
  -- the class `a j (mod m j)` of `S` contains `z + L j`
  choose m a hma hza using fun j : ℕ => hcov (z + (L : ℤ) * j)
  -- `p ∣ m j`: otherwise `m j ∣ L`, so the class also contains `z`, and `m j = m₀` since `z` is
  -- private
  have hdvd : ∀ j, p ∣ (m j : ℕ) := by
    intro j
    by_contra hnd
    have hmem := Finset.mem_Icc.1 (m j).2
    have hmL : (m j : ℕ) ∣ L :=
      Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_factorial (by omega) hmem.2) hnd
    have h0 : ((L : ℤ) : ZMod (m j)) = 0 := by
      rw [Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 hmL
    have hzj : (z : ZMod (m j)) = a j := by
      rw [← hza j, Int.cast_add, Int.cast_mul, h0, zero_mul, add_zero]
    exact hnd (hz (m j) (a j) (hma j) hzj ▸ hpm)
  -- distinct `j < p` give distinct moduli: two integers `z + L i`, `z + L j` in the same class
  -- agree modulo `p`, and `L` is a unit modulo `p`
  have hinj : Set.InjOn (fun j => (m j : ℕ)) (range p : Set ℕ) := by
    intro i hi j hj hij
    rw [coe_range, Set.mem_Iio] at hi hj
    have hmij : m i = m j := Subtype.ext hij
    have hcong : z + (L : ℤ) * i ≡ z + (L : ℤ) * j [ZMOD (m j : ℕ)] := by
      have h1 := hza i
      have h3 := hma i
      revert h1 h3
      generalize a i = ai
      generalize m i = mi at *
      subst hmij
      intro h1 h3
      rw [← ZMod.intCast_eq_intCast_iff, h1, hza j,
        Option.some_injective _ (h3.symm.trans (hma j))]
    have hp1 : (L : ℤ) * i ≡ (L : ℤ) * j [ZMOD p] :=
      Int.ModEq.add_left_cancel' z (hcong.of_dvd (Int.natCast_dvd_natCast.2 (hdvd j)))
    have hp2 : L * i ≡ L * j [MOD p] := by
      rw [← Int.natCast_modEq_iff]; push_cast; exact hp1
    exact (Nat.ModEq.cancel_left_of_coprime hLp hp2).eq_of_lt_of_lt hi hj
  calc p = (range p).card := (card_range p).symm
    _ ≤ ((usedModuli S).filter (p ∣ ·)).card :=
        card_le_card_of_injOn _ (fun j _ => by
          simp only [coe_filter, Set.mem_ofPred_eq]
          exact ⟨mem_usedModuli.2 ⟨m j, a j, hma j, rfl⟩, hdvd j⟩) hinj

/-- In a minimal covering system, a prime `p` dividing one of the moduli divides at least `p` of
them. -/
theorem prime_le_card_multiples {x : ℕ} {S : Sys x} (hcov : IsCovering S) (hmin : IsMinimal S)
    {p n : ℕ} (hp : p.Prime) (hn : n ∈ usedModuli S) (hpn : p ∣ n) :
    p ≤ ((usedModuli S).filter (p ∣ ·)).card := by
  obtain ⟨m, a, hma, rfl⟩ := mem_usedModuli.1 hn
  exact prime_le_card_multiples_of_hasPrivate hcov (hmin m a hma) hp hpn

/-- In a minimal covering system with distinct moduli in `[2,x]`, every prime factor `p` of a
modulus satisfies `p² ≤ x`. -/
theorem prime_sq_le {x : ℕ} {S : Sys x} (hcov : IsCovering S) (hmin : IsMinimal S)
    {p n : ℕ} (hp : p.Prime) (hn : n ∈ usedModuli S) (hpn : p ∣ n) : p ^ 2 ≤ x := by
  have h1 := prime_le_card_multiples hcov hmin hp hn hpn
  have h2 : ((usedModuli S).filter (p ∣ ·)).card ≤ x / p := by
    refine le_trans (card_le_card (filter_subset_filter _ ?_)) (card_multiples_le x p)
    exact (usedModuli_subset_Icc S).trans (Icc_subset_Icc_left (by norm_num))
  rw [sq]
  exact (Nat.le_div_iff_mul_le hp.pos).1 (h1.trans h2)

/-! ### Eligible moduli -/

/-- The eligible moduli: the integers in `[2,x]` all of whose prime factors `p` satisfy
`p² ≤ x`. -/
def eligible (x : ℕ) : Finset ℕ :=
  (Icc 2 x).filter fun n => ∀ p ∈ n.primeFactors, p ^ 2 ≤ x

theorem mem_eligible {x n : ℕ} :
    n ∈ eligible x ↔ (2 ≤ n ∧ n ≤ x) ∧ ∀ p, p.Prime → p ∣ n → p ^ 2 ≤ x := by
  rw [eligible, mem_filter, mem_Icc]
  refine and_congr_right fun hn => ⟨fun h p hp hpn => ?_, fun h p hp => ?_⟩
  · exact h p (Nat.mem_primeFactors.2 ⟨hp, hpn, by omega⟩)
  · exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

/-- The moduli of a minimal covering system are eligible. -/
theorem usedModuli_subset_eligible {x : ℕ} {S : Sys x} (hcov : IsCovering S)
    (hmin : IsMinimal S) : usedModuli S ⊆ eligible x := fun _ hn =>
  mem_eligible.2 ⟨mem_Icc.1 (usedModuli_subset_Icc S hn),
    fun _ hp hpn => prime_sq_le hcov hmin hp hn hpn⟩

/-- A minimal covering system with distinct moduli in `[2,x]` has at most `E(x)` classes. -/
theorem numClasses_le {x : ℕ} {S : Sys x} (hcov : IsCovering S) (hmin : IsMinimal S) :
    numClasses S ≤ (eligible x).card := by
  rw [← card_usedModuli]
  exact card_le_card (usedModuli_subset_eligible hcov hmin)

/-- `k(x) ≤ E(x)`. -/
theorem k_le_card_eligible (x : ℕ) : k x ≤ (eligible x).card := by
  classical
  unfold k
  refine Finset.sup_le fun S hS => ?_
  exact numClasses_le (mem_filter.1 hS).2.1 (mem_filter.1 hS).2.2

/-- `F(x) ≤ ∏ (n + 1)` over the eligible moduli `n`: each eligible modulus is unused or has one
of `n` residues, and no other modulus occurs. -/
theorem F_le_prod (x : ℕ) : F x ≤ ∏ n ∈ eligible x, (n + 1) := by
  classical
  have hsub : ∀ n ∈ eligible x, n ∈ Icc 2 x := fun n hn => (mem_filter.1 hn).1
  let toMod : eligible x → Modulus x := fun n => ⟨n, hsub n n.2⟩
  let φ : {S : Sys x // IsCovering S ∧ IsMinimal S} → ((n : eligible x) → Option (ZMod (toMod n))) :=
    fun S n => S.1 (toMod n)
  have hφ : Function.Injective φ := by
    rintro ⟨S, hS⟩ ⟨S', hS'⟩ h
    refine Subtype.ext (funext fun m => ?_)
    by_cases hm : (m : ℕ) ∈ eligible x
    · exact congrFun h ⟨m, hm⟩
    · have key : ∀ T : Sys x, IsCovering T ∧ IsMinimal T → T m = none := by
        intro T hT
        by_contra hne
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hne
        exact hm (usedModuli_subset_eligible hT.1 hT.2 (mem_usedModuli.2 ⟨m, a, ha, rfl⟩))
      exact (key S hS).trans (key S' hS').symm
  calc F x ≤ Nat.card ((n : eligible x) → Option (ZMod (toMod n))) :=
        Nat.card_le_card_of_injective φ hφ
    _ = ∏ n : eligible x, ((n : ℕ) + 1) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_pi]
        exact prod_congr rfl fun n _ => by rw [Fintype.card_option, ZMod.card]
    _ = ∏ n ∈ eligible x, (n + 1) := prod_coe_sort (eligible x) (fun n => n + 1)

/-- `F(x) ≤ (x + 1)^{E(x)}`. -/
theorem F_le_pow (x : ℕ) : F x ≤ (x + 1) ^ (eligible x).card :=
  (F_le_prod x).trans (prod_le_pow_card _ _ _ fun n hn => by
    have := (mem_eligible.1 hn).1.2; omega)

/-- An integer up to `x` has at most one prime factor exceeding `√x`, so
`E(x) + ∑_{√x < p ≤ x} ⌊x/p⌋ ≤ x`, the sum running over the primes `p` in `(√x, x]`. -/
theorem card_eligible_add_sum_le (x : ℕ) :
    (eligible x).card + ∑ p ∈ (Ioc (Nat.sqrt x) x).filter Nat.Prime, x / p ≤ x := by
  classical
  set P := (Ioc (Nat.sqrt x) x).filter Nat.Prime with hP
  let M : ℕ → Finset ℕ := fun p => (Ioc 0 x).filter (p ∣ ·)
  have hPx : ∀ p ∈ P, p.Prime ∧ x < p * p := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact ⟨h2, Nat.sqrt_lt.1 (mem_Ioc.1 h1).1⟩
  have hdisj : (P : Set ℕ).PairwiseDisjoint M := by
    intro p hp q hq hne
    obtain ⟨hpp, hpx⟩ := hPx p hp
    obtain ⟨hqp, hqx⟩ := hPx q hq
    refine disjoint_left.2 fun n hn hn' => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hn
    obtain ⟨-, h3⟩ := mem_filter.1 hn'
    have h4 := Nat.le_of_dvd (mem_Ioc.1 h1).1
      (((Nat.coprime_primes hpp hqp).2 hne).mul_dvd_of_dvd_of_dvd h2 h3)
    have h5 := (mem_Ioc.1 h1).2
    rcases le_total p q with h | h
    · have := Nat.mul_le_mul_left p h; omega
    · have := Nat.mul_le_mul_right q h; omega
  have hsum : ∑ p ∈ P, x / p = (P.biUnion M).card := by
    rw [card_biUnion hdisj]
    exact sum_congr rfl fun p _ => (Nat.Ioc_filter_dvd_card_eq_div x p).symm
  have hd : Disjoint (eligible x) (P.biUnion M) := by
    refine disjoint_left.2 fun n hn hn' => ?_
    obtain ⟨p, hp, hn'⟩ := mem_biUnion.1 hn'
    have h1 := (mem_eligible.1 hn).2 p (hPx p hp).1 (mem_filter.1 hn').2
    have h2 := (hPx p hp).2
    rw [sq] at h1
    omega
  rw [hsum, ← card_union_of_disjoint hd]
  calc (eligible x ∪ P.biUnion M).card ≤ (Ioc 0 x).card := by
        refine card_le_card (union_subset (fun n hn => ?_) (biUnion_subset.2 fun p _ => ?_))
        · have := (mem_eligible.1 hn).1
          exact mem_Ioc.2 ⟨by omega, this.2⟩
        · exact filter_subset _ _
    _ = x := by simp

/-! ### The lower Mertens tail -/

/-- Discrete partial summation, from below, for the sum of `1/p` over the primes `p` in `(Z, x]`. -/
theorem tail_partial_lower (Z : ℕ) (hZ : 2 ≤ Z) :
    ∀ x, Z ≤ x →
      Sm x / Real.log x - Sm Z / Real.log Z + Real.log (Real.log ((x : ℝ) + 1)) -
          Real.log (Real.log ((Z : ℝ) + 1)) - 3 * (1 / Real.log Z - 1 / Real.log x) ≤
        ∑ p ∈ (Ioc Z x).filter Nat.Prime, (1 : ℝ) / p := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    rw [sum_filter, sum_Ioc_succ_top hx, ← sum_filter]
    have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hZ.trans hx
    push_cast
    set L0 := Real.log (x : ℝ) with hL0
    set L1 := Real.log ((x : ℝ) + 1) with hL1
    set L2 := Real.log ((x : ℝ) + 1 + 1) with hL2
    have hL0p : 0 < L0 := Real.log_pos (by linarith)
    have hL01 : L0 ≤ L1 := Real.log_le_log (by linarith) (by linarith)
    have hL1p : 0 < L1 := lt_of_lt_of_le hL0p hL01
    have hL2p : 0 < L2 := Real.log_pos (by linarith)
    -- concavity of the logarithm
    have hconc : L2 + L0 ≤ 2 * L1 := by
      rw [hL0, hL1, hL2, ← Real.log_mul (by positivity) (by positivity), two_mul,
        ← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) (by nlinarith)
    have hSm : Sm (x + 1) = Sm x + aP (x + 1) := by
      unfold Sm; rw [sum_range_succ]
    have hterm : (if (x + 1).Prime then (1 : ℝ) / ((x : ℝ) + 1) else 0) = aP (x + 1) / L1 := by
      unfold aP
      split_ifs
      · push_cast
        rw [← hL1, div_right_comm, div_self hL1p.ne']
      · simp
    rw [hterm, hSm, add_div]
    have hS := Sm_ge x (by omega)
    have hd : 0 ≤ 1 / L0 - 1 / L1 := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le hL0p hL01
    have hll : Real.log L2 - Real.log L1 ≤ 1 - L0 / L1 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < L2 / L1 by positivity)
      rw [Real.log_div hL2p.ne' hL1p.ne'] at h1
      have h2 : L2 / L1 + L0 / L1 ≤ 2 := by
        rw [← add_div, div_le_iff₀ hL1p]; exact hconc
      linarith
    have hkey : L0 * (1 / L0 - 1 / L1) ≤ (Sm x + 3) * (1 / L0 - 1 / L1) :=
      mul_le_mul_of_nonneg_right (by linarith) hd
    have e1 : L0 * (1 / L0 - 1 / L1) = 1 - L0 / L1 := by field_simp
    have e2 : (Sm x + 3) * (1 / L0 - 1 / L1) = Sm x / L0 - Sm x / L1 + 3 * (1 / L0 - 1 / L1) := by
      ring
    linarith

/-- **Lower Mertens tail**, uniform in `2 ≤ Z ≤ x`: the sum of `1/p` over the primes `p` in `(Z, x]`
is at least `log log (x+1) - log log (Z+1) - (log 4 + 3) / log Z`. -/
theorem tail_bound_lower (Z x : ℕ) (hZ : 2 ≤ Z) (hZx : Z ≤ x) :
    Real.log (Real.log ((x : ℝ) + 1)) - Real.log (Real.log ((Z : ℝ) + 1)) -
        (Real.log 4 + 3) / Real.log Z ≤
      ∑ p ∈ (Ioc Z x).filter Nat.Prime, (1 : ℝ) / p := by
  have h := tail_partial_lower Z hZ x hZx
  have hZr : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hZ.trans hZx
  have hLZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : 1 - 3 / Real.log x ≤ Sm x / Real.log x := by
    rw [le_div_iff₀ hLx, sub_mul, one_mul, div_mul_cancel₀ _ hLx.ne']
    have := Sm_ge x (by omega); linarith
  have h2 : Sm Z / Real.log Z ≤ 1 + Real.log 4 / Real.log Z := by
    rw [div_le_iff₀ hLZ, add_mul, one_mul, div_mul_cancel₀ _ hLZ.ne']
    have := Sm_le Z (by omega); linarith
  have e1 : 3 * (1 / Real.log Z - 1 / Real.log x) = 3 / Real.log Z - 3 / Real.log x := by ring
  have e2 : (Real.log 4 + 3) / Real.log Z = Real.log 4 / Real.log Z + 3 / Real.log Z :=
    add_div _ _ _
  linarith

/-- For `x ≥ 4`, the sum of `1/p` over the primes `p` in `(√x, x]` is at least
`log 2 - (9 log 2 + 12) / log x`. -/
theorem sum_inv_prime_sqrt_ge (x : ℕ) (hx : 4 ≤ x) :
    Real.log 2 - (9 * Real.log 2 + 12) / Real.log x ≤
      ∑ p ∈ (Ioc (Nat.sqrt x) x).filter Nat.Prime, (1 : ℝ) / p := by
  set s := Nat.sqrt x with hs
  have hs2 : 2 ≤ s := Nat.le_sqrt.2 (by omega)
  have hs1 : s * s ≤ x := Nat.sqrt_le x
  have hs3 : x < (s + 1) * (s + 1) := Nat.lt_succ_sqrt x
  have hxr : (4 : ℝ) ≤ x := by exact_mod_cast hx
  have hsr : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have hs1r : (s : ℝ) * s ≤ x := by exact_mod_cast hs1
  have hs3r : (x : ℝ) < (s + 1) * (s + 1) := by exact_mod_cast hs3
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have hLs : 0 < Real.log s := Real.log_pos (by linarith)
  have hLs1 : 0 < Real.log ((s : ℝ) + 1) := Real.log_pos (by linarith)
  have hLx1 : Real.log x ≤ Real.log ((x : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  have hLx1p : 0 < Real.log ((x : ℝ) + 1) := lt_of_lt_of_le hLx hLx1
  have htail := tail_bound_lower s x hs2 (Nat.sqrt_le_self x)
  -- the main term
  have h1 : 2 * Real.log ((s : ℝ) + 1) ≤ Real.log 2 + Real.log ((x : ℝ) + 1) := by
    rw [two_mul, ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith [sq_nonneg ((s : ℝ) - 1)])
  have h2 : Real.log 2 - Real.log 2 / Real.log x ≤
      Real.log (Real.log ((x : ℝ) + 1)) - Real.log (Real.log ((s : ℝ) + 1)) := by
    have h3 := Real.one_sub_inv_le_log_of_pos
      (show 0 < Real.log ((x : ℝ) + 1) / (2 * Real.log ((s : ℝ) + 1)) by positivity)
    rw [Real.log_div hLx1p.ne' (by positivity), Real.log_mul (by norm_num) hLs1.ne', inv_div] at h3
    have h4 : 2 * Real.log ((s : ℝ) + 1) / Real.log ((x : ℝ) + 1) ≤
        1 + Real.log 2 / Real.log ((x : ℝ) + 1) := by
      rw [div_le_iff₀ hLx1p, add_mul, div_mul_cancel₀ _ hLx1p.ne']
      linarith
    have h5 : Real.log 2 / Real.log ((x : ℝ) + 1) ≤ Real.log 2 / Real.log x :=
      div_le_div_of_nonneg_left hl2.le hLx hLx1
    linarith
  -- the error term
  have h6 : Real.log x ≤ 4 * Real.log s := by
    have h7 : (x : ℝ) ≤ (s : ℝ) ^ 4 := by
      have h8 : (s : ℝ) + 1 ≤ s ^ 2 := by nlinarith
      calc (x : ℝ) ≤ (s + 1) * (s + 1) := hs3r.le
        _ ≤ s ^ 2 * s ^ 2 := mul_le_mul h8 h8 (by positivity) (by positivity)
        _ = s ^ 4 := by ring
    have h9 := Real.log_le_log (by linarith) h7
    rw [Real.log_pow] at h9
    exact_mod_cast h9
  have h10 : (Real.log 4 + 3) / Real.log s ≤ (8 * Real.log 2 + 12) / Real.log x := by
    rw [hl4, div_le_div_iff₀ hLs hLx]
    nlinarith
  have h11 : (9 * Real.log 2 + 12) / Real.log x =
      Real.log 2 / Real.log x + (8 * Real.log 2 + 12) / Real.log x := by
    rw [← add_div]; ring
  linarith

/-- Chebyshev's bound in the form `π(x) ≤ (4 log 2 + 2) x / log x` for `x ≥ 2`. -/
theorem primeCounting_le (x : ℕ) (hx : 2 ≤ x) :
    (x.primeCounting : ℝ) ≤ (4 * Real.log 2 + 2) * x / Real.log x := by
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have h := Chebyshev.pi_le_log4_mul_div (x := (x : ℝ)) (by linarith)
  rw [Nat.floor_natCast] at h
  have hs : Real.log √(x : ℝ) = Real.log x / 2 := Real.log_sqrt (by linarith)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hsq : √(x : ℝ) * √(x : ℝ) = x := Real.mul_self_sqrt (by linarith)
  have hsp : 0 < √(x : ℝ) := Real.sqrt_pos.2 (by linarith)
  have h1 : √(x : ℝ) ≤ 2 * x / Real.log x := by
    rw [le_div_iff₀ hLx]
    have h2 := Real.log_le_sub_one_of_pos hsp
    rw [hs] at h2
    nlinarith
  have h3 : Real.log 4 * x / Real.log √(x : ℝ) = 4 * Real.log 2 * x / Real.log x := by
    rw [hs, hl4]; field_simp; ring
  rw [h3] at h
  calc (x.primeCounting : ℝ) ≤ 4 * Real.log 2 * x / Real.log x + 2 * x / Real.log x := by linarith
    _ = (4 * Real.log 2 + 2) * x / Real.log x := by ring

/-- **The number of eligible moduli.**  `E(x) ≤ (1 - log 2) x + 24 x / log x` for `x ≥ 2`. -/
theorem card_eligible_le (x : ℕ) (hx : 2 ≤ x) :
    ((eligible x).card : ℝ) ≤ (1 - Real.log 2) * x + 24 * x / Real.log x := by
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hcount := card_eligible_add_sum_le x
  rcases Nat.lt_or_ge x 4 with hx4 | hx4
  · have h1 : ((eligible x).card : ℝ) ≤ x := by exact_mod_cast (by omega : (eligible x).card ≤ x)
    have h2 : Real.log x ≤ 24 := by
      have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x by linarith)
      have h4 : (x : ℝ) < 4 := by exact_mod_cast hx4
      linarith
    have h5 : (x : ℝ) ≤ 24 * x / Real.log x := by
      rw [le_div_iff₀ hLx]; nlinarith
    have h6 : 0 ≤ (1 - Real.log 2) * x := mul_nonneg (by linarith) (by linarith)
    linarith
  · set P := (Ioc (Nat.sqrt x) x).filter Nat.Prime with hP
    have h1 : ∑ p ∈ P, ((x : ℝ) / p - 1) ≤ ((∑ p ∈ P, x / p : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun p hp => real_div_sub_one_le (mem_filter.1 hp).2.pos x
    have h2 : ∑ p ∈ P, ((x : ℝ) / p - 1) = x * ∑ p ∈ P, (1 : ℝ) / p - P.card := by
      rw [sum_sub_distrib, mul_sum, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      exact sum_congr rfl fun p _ => by ring
    have h3 : (P.card : ℝ) ≤ x.primeCounting := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast card_le_card fun p hp => by
        obtain ⟨h4, h5⟩ := mem_filter.1 hp
        exact Nat.mem_primesLE.2 ⟨(mem_Ioc.1 h4).2, h5⟩
    have h4 := primeCounting_le x hx
    have h5 := mul_le_mul_of_nonneg_left (sum_inv_prime_sqrt_ge x hx4) (Nat.cast_nonneg (α := ℝ) x)
    have h6 : ((eligible x).card : ℝ) + ((∑ p ∈ P, x / p : ℕ) : ℝ) ≤ x := by exact_mod_cast hcount
    have h7 : (x : ℝ) * ((9 * Real.log 2 + 12) / Real.log x) + (4 * Real.log 2 + 2) * x / Real.log x
        ≤ 24 * x / Real.log x := by
      rw [← mul_div_assoc, ← add_div]
      gcongr
      nlinarith
    rw [mul_sub] at h5
    linarith

/-! ### The upper bounds and the two limits -/

/-- `log (x + 1) ≤ log x + 1/x` for `x ≥ 1`. -/
theorem log_succ_le (x : ℕ) (hx : 1 ≤ x) : Real.log ((x : ℝ) + 1) ≤ Real.log x + 1 / x := by
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (x + 1) / x by positivity)
  rw [Real.log_div (by positivity) hxr.ne', add_div, div_self hxr.ne'] at h
  linarith

/-- **Upper bound for `k(x)`**: `k(x) ≤ (1 - log 2) x + 24 x / log x` for `x ≥ 2`. -/
theorem k_le_explicit (x : ℕ) (hx : 2 ≤ x) :
    (k x : ℝ) ≤ (1 - Real.log 2) * x + 24 * x / Real.log x :=
  le_trans (by exact_mod_cast k_le_card_eligible x) (card_eligible_le x hx)

/-- **Upper bound for `log F(x)`**: `log F(x) ≤ (1 - log 2) x log x + 25 x` for `x ≥ 2`. -/
theorem log_F_le_explicit (x : ℕ) (hx : 2 ≤ x) :
    Real.log (F x) ≤ (1 - Real.log 2) * (x * Real.log x) + 25 * x := by
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hEx : ((eligible x).card : ℝ) ≤ x := by
    exact_mod_cast (Nat.le_add_right _ _).trans (card_eligible_add_sum_le x)
  have hE := card_eligible_le x hx
  rcases Nat.eq_zero_or_pos (F x) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    have : 0 ≤ (1 - Real.log 2) * (x * Real.log x) :=
      mul_nonneg (by linarith) (by positivity)
    positivity
  have h1 : Real.log (F x) ≤ (eligible x).card * Real.log ((x : ℝ) + 1) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast F_le_pow x)
  have h2 : ((eligible x).card : ℝ) * Real.log ((x : ℝ) + 1) ≤
      (eligible x).card * (Real.log x + 1 / x) :=
    mul_le_mul_of_nonneg_left (log_succ_le x (by omega)) (Nat.cast_nonneg _)
  have h3 : ((eligible x).card : ℝ) * (1 / x) ≤ 1 := by
    rw [mul_one_div, div_le_one hx0]; exact hEx
  have h4 : ((eligible x).card : ℝ) * Real.log x ≤
      ((1 - Real.log 2) * x + 24 * x / Real.log x) * Real.log x :=
    mul_le_mul_of_nonneg_right hE hLx.le
  have h5 : ((1 - Real.log 2) * x + 24 * x / Real.log x) * Real.log x =
      (1 - Real.log 2) * (x * Real.log x) + 24 * x := by
    field_simp
  linarith

/-- **Martins's upper bounds** (`MartinsUpper`): for every `ε > 0`, eventually
`k(x) ≤ (1 - log 2 + ε) x` and `log F(x) ≤ (1 - log 2 + ε) x log x`. -/
theorem martinsUpper : Erdos1188CoveringSystems.MartinsUpper := by
  intro ε hε
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (25 / ε)] with x hx hxε
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : 25 ≤ ε * Real.log x := by
    rw [div_le_iff₀ hε] at hxε; linarith
  constructor
  · have h2 : 24 * x / Real.log x ≤ ε * x := by
      rw [div_le_iff₀ hLx]; nlinarith
    have := k_le_explicit x hx
    linarith
  · have h2 : 25 * (x : ℝ) ≤ ε * (x * Real.log x) := by nlinarith
    have := log_F_le_explicit x hx
    linarith

/-- **The two limits (Martins's Question 6.7), with no hypothesis.**
`log F(x) / (x log x) → 1 - log 2` and `k(x) / x → 1 - log 2`. -/
theorem limits :
    Tendsto (fun x : ℕ => Real.log (F x) / (x * Real.log x)) atTop (𝓝 (1 - Real.log 2)) ∧
      Tendsto (fun x : ℕ => (k x : ℝ) / x) atTop (𝓝 (1 - Real.log 2)) :=
  main_theorem martinsUpper

/-- **The first limit.**  `log F(x) / (x log x) → 1 - log 2`, with no hypothesis. -/
theorem tendsto_log_F :
    Tendsto (fun x : ℕ => Real.log (F x) / (x * Real.log x)) atTop (𝓝 (1 - Real.log 2)) :=
  limits.1

/-- **The second limit.**  `k(x) / x → 1 - log 2`, with no hypothesis. -/
theorem tendsto_k : Tendsto (fun x : ℕ => (k x : ℝ) / x) atTop (𝓝 (1 - Real.log 2)) :=
  limits.2

/-! ### Typical systems (Section 7) -/

/-- `S` is a minimal covering system that omits at least `t` of the eligible moduli. -/
def Omits (x : ℕ) (t : ℝ) (S : Sys x) : Prop :=
  IsCovering S ∧ IsMinimal S ∧ t ≤ ((eligible x \ usedModuli S).card : ℝ)

/-- The number of minimal covering systems with distinct moduli in `[2,x]` that omit at least `t`
of the eligible moduli. -/
noncomputable def numOmitting (x : ℕ) (t : ℝ) : ℕ := Nat.card {S : Sys x // Omits x t S}

theorem numOmitting_le_F (x : ℕ) (t : ℝ) : numOmitting x t ≤ F x := by
  refine Nat.card_le_card_of_injective (fun S => ⟨S.1, S.2.1, S.2.2.1⟩) fun S S' h => ?_
  have h' := congrArg Subtype.val h
  exact Subtype.ext h'

/-- The weight of the entry `o` of a system at the modulus `m`: `1` if `m` is unused
(`o = none`), `1/x` if `m` is used and eligible, and `0` if `m` is used and not eligible. -/
noncomputable def wt (x : ℕ) (m : Modulus x) (o : Option (ZMod m)) : ℝ :=
  o.elim 1 fun _ => if (m : ℕ) ∈ eligible x then (x : ℝ)⁻¹ else 0

theorem wt_nonneg (x : ℕ) (m : Modulus x) (o : Option (ZMod m)) : 0 ≤ wt x m o := by
  rcases o with _ | a
  · simp [wt]
  · simp only [wt, Option.elim]
    split_ifs
    · positivity
    · exact le_rfl

/-- The total weight of all systems: `∑_S ∏_m wt(S m) ≤ 2^{E(x)}`. -/
theorem sum_prod_wt_le (x : ℕ) :
    ∑ S : Sys x, ∏ m, wt x m (S m) ≤ (2 : ℝ) ^ (eligible x).card := by
  classical
  rw [← Fintype.prod_sum]
  have hterm : ∀ m : Modulus x, ∑ o : Option (ZMod m), wt x m o ≤
      if (m : ℕ) ∈ eligible x then 2 else 1 := by
    intro m
    rw [Fintype.sum_option]
    simp only [wt, Option.elim, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    split_ifs with hm
    · have h1 : (m : ℝ) ≤ x := by exact_mod_cast (mem_Icc.1 m.2).2
      have h2 : (0 : ℝ) < x := by have := (mem_Icc.1 m.2); exact_mod_cast (by omega : 0 < x)
      have : (m : ℝ) * (x : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one h2]; exact h1
      linarith
    · simp
  calc ∏ m : Modulus x, ∑ o : Option (ZMod m), wt x m o
      ≤ ∏ m : Modulus x, (if (m : ℕ) ∈ eligible x then (2 : ℝ) else 1) :=
        Finset.prod_le_prod₀ (fun m _ => sum_nonneg fun o _ => wt_nonneg x m o) fun m _ => hterm m
    _ = ∏ n ∈ Icc 2 x, (if n ∈ eligible x then (2 : ℝ) else 1) :=
        prod_coe_sort (Icc 2 x) (fun n => if n ∈ eligible x then (2 : ℝ) else 1)
    _ = (2 : ℝ) ^ (eligible x).card := by
        rw [prod_ite_mem, inter_eq_right.2 (show eligible x ⊆ Icc 2 x from filter_subset _ _),
          prod_const]

/-- The weight of a minimal covering system is `x^{-(number of classes)}`. -/
theorem prod_wt_eq {x : ℕ} {S : Sys x} (hcov : IsCovering S) (hmin : IsMinimal S) :
    ∏ m, wt x m (S m) = ((x : ℝ)⁻¹) ^ numClasses S := by
  classical
  have hterm : ∀ m : Modulus x, wt x m (S m) = if (S m).isSome then (x : ℝ)⁻¹ else 1 := by
    intro m
    rcases hSm : S m with _ | a
    · simp [wt]
    · have hel : (m : ℕ) ∈ eligible x :=
        usedModuli_subset_eligible hcov hmin (mem_usedModuli.2 ⟨m, a, hSm, rfl⟩)
      simp [wt, hel]
  rw [prod_congr rfl fun m _ => hterm m, prod_ite, prod_const_one, mul_one, prod_const, numClasses]

/-- **Counting the systems with many omissions.**  For `x ≥ 1` and every real `t`, at most
`2^{E(x)} x^{E(x) - t}` minimal covering systems omit at least `t` eligible moduli. -/
theorem numOmitting_le (x : ℕ) (hx : 1 ≤ x) (t : ℝ) :
    (numOmitting x t : ℝ) ≤
      (2 : ℝ) ^ (eligible x).card * Real.exp (((eligible x).card - t) * Real.log x) := by
  classical
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hLx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  set K := Real.exp (((eligible x).card - t) * Real.log x) with hK
  have hcard : (numOmitting x t : ℝ) = ((univ.filter (Omits x t)).card : ℝ) := by
    rw [numOmitting, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hone : ∀ S ∈ univ.filter (Omits x t), (1 : ℝ) ≤ K * ∏ m, wt x m (S m) := by
    intro S hS
    obtain ⟨hcov, hmin, ht⟩ := (mem_filter.1 hS).2
    rw [prod_wt_eq hcov hmin, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
    have hsub := usedModuli_subset_eligible hcov hmin
    have h1 : ((eligible x \ usedModuli S).card : ℝ) = (eligible x).card - numClasses S := by
      rw [card_sdiff_of_subset hsub, card_usedModuli, Nat.cast_sub (card_usedModuli S ▸ card_le_card hsub)]
    rw [h1] at ht
    calc (x : ℝ) ^ numClasses S = Real.exp (numClasses S * Real.log x) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ K := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hLx)
  calc (numOmitting x t : ℝ) = ∑ S ∈ univ.filter (Omits x t), (1 : ℝ) := by
        rw [hcard, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ S ∈ univ.filter (Omits x t), K * ∏ m, wt x m (S m) := sum_le_sum hone
    _ ≤ ∑ S : Sys x, K * ∏ m, wt x m (S m) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
          mul_nonneg (Real.exp_pos _).le (prod_nonneg fun m _ => wt_nonneg x m (S m))
    _ = K * ∑ S : Sys x, ∏ m, wt x m (S m) := by rw [mul_sum]
    _ ≤ K * (2 : ℝ) ^ (eligible x).card :=
        mul_le_mul_of_nonneg_left (sum_prod_wt_le x) (Real.exp_pos _).le
    _ = _ := mul_comm _ _

/-- **Typical systems (Section 7).**  For every real `ε` and every `δ > 0`, for all large `x`, the
number of minimal covering systems with distinct moduli in `[2,x]` that omit at least `ε x` of the
eligible moduli is at most `exp((-ε + δ) x log x) · F(x)`.  (For `ε ≤ 0` this is trivial.) -/
theorem numOmitting_le_exp_mul_F (ε δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop,
      (numOmitting x (ε * x) : ℝ) ≤ Real.exp ((-ε + δ) * (x * Real.log x)) * F x := by
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, lower_bound (δ / 2) (by positivity),
    hlog.eventually_ge_atTop (2 * (Real.log 2 + 24) / δ)] with x hx hL hxδ
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos (F x) with h0 | hpos
  · have : numOmitting x (ε * x) = 0 := by have := numOmitting_le_F x (ε * x); omega
    rw [this, h0]; simp
  have hF : Real.exp ((1 - Real.log 2 - δ / 2) * (x * Real.log x)) ≤ F x := by
    rw [← Real.exp_log (show (0 : ℝ) < F x by exact_mod_cast hpos)]
    exact Real.exp_le_exp.2 hL.2
  have hcount := numOmitting_le x (by omega) (ε * x)
  have hE := card_eligible_le x hx
  have hEx : ((eligible x).card : ℝ) ≤ x := by
    exact_mod_cast (Nat.le_add_right _ _).trans (card_eligible_add_sum_le x)
  have h1 : (2 : ℝ) ^ (eligible x).card = Real.exp ((eligible x).card * Real.log 2) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [h1, ← Real.exp_add] at hcount
  have h2 : (Real.log 2 + 24) * 2 ≤ δ * Real.log x := by
    rw [div_le_iff₀ hδ] at hxδ; linarith
  have h3 : ((eligible x).card : ℝ) * Real.log 2 + ((eligible x).card - ε * x) * Real.log x ≤
      (-ε + δ) * (x * Real.log x) + (1 - Real.log 2 - δ / 2) * (x * Real.log x) := by
    have h4 : ((eligible x).card : ℝ) * Real.log 2 ≤ x * Real.log 2 :=
      mul_le_mul_of_nonneg_right hEx hl2.le
    have h5 : ((eligible x).card : ℝ) * Real.log x ≤
        ((1 - Real.log 2) * x + 24 * x / Real.log x) * Real.log x :=
      mul_le_mul_of_nonneg_right hE hLx.le
    have h6 : ((1 - Real.log 2) * x + 24 * x / Real.log x) * Real.log x =
        (1 - Real.log 2) * (x * Real.log x) + 24 * x := by
      field_simp
    have h7 : (Real.log 2 + 24) * x * 2 ≤ δ * Real.log x * x := by nlinarith
    nlinarith
  calc (numOmitting x (ε * x) : ℝ)
      ≤ Real.exp ((eligible x).card * Real.log 2 + ((eligible x).card - ε * x) * Real.log x) :=
        hcount
    _ ≤ Real.exp ((-ε + δ) * (x * Real.log x) + (1 - Real.log 2 - δ / 2) * (x * Real.log x)) :=
        Real.exp_le_exp.2 h3
    _ = Real.exp ((-ε + δ) * (x * Real.log x)) *
          Real.exp ((1 - Real.log 2 - δ / 2) * (x * Real.log x)) := Real.exp_add _ _
    _ ≤ Real.exp ((-ε + δ) * (x * Real.log x)) * F x :=
        mul_le_mul_of_nonneg_left hF (Real.exp_pos _).le

/-- **Typical systems, as a proportion.**  For every real `ε` and every `δ > 0`, for all large `x`,
the proportion of the `F(x)` systems that omit at least `ε x` eligible moduli is at most
`exp((-ε + δ) x log x)`. -/
theorem proportion_omitting_le (ε δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop,
      (numOmitting x (ε * x) : ℝ) / F x ≤ Real.exp ((-ε + δ) * (x * Real.log x)) := by
  filter_upwards [numOmitting_le_exp_mul_F ε δ hδ] with x hx
  rcases Nat.eq_zero_or_pos (F x) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]; exact (Real.exp_pos _).le
  · rwa [div_le_iff₀ (by exact_mod_cast hpos)]

/-! ### Sets of moduli (Section 7, upper half only) -/

/-- `H(x)`: the number of different sets of moduli of the systems counted by `F(x)`. -/
noncomputable def H (x : ℕ) : ℕ :=
  Nat.card (Set.range fun S : {S : Sys x // IsCovering S ∧ IsMinimal S} => usedModuli S.1)

/-- `H(x) ≤ 2^{E(x)}`: every set of moduli of a minimal covering system is a set of eligible
moduli. -/
theorem H_le_two_pow (x : ℕ) : H x ≤ 2 ^ (eligible x).card := by
  rw [← card_powerset, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective
    (fun T => ⟨T.1, mem_powerset.2 ?_⟩) fun T T' h => Subtype.ext ?_
  · obtain ⟨S, hS⟩ := T.2
    rw [← hS]
    exact usedModuli_subset_eligible S.2.1 S.2.2
  · have h' := congrArg Subtype.val h
    exact h'

/-- **Upper half of the formula for `H(x)`.**  For every `δ > 0`, for all large `x`,
`log₂ H(x) ≤ (1 - log 2 + δ) x`. -/
theorem logb_H_le (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, Real.logb 2 (H x) ≤ (1 - Real.log 2 + δ) * x := by
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (24 / δ)] with x hx hxδ
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : 24 * x / Real.log x ≤ δ * x := by
    rw [div_le_iff₀ hδ] at hxδ
    rw [div_le_iff₀ hLx]; nlinarith
  have hE := card_eligible_le x hx
  rcases Nat.eq_zero_or_pos (H x) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.logb_zero]
    have : 0 ≤ ((eligible x).card : ℝ) := Nat.cast_nonneg _
    linarith
  have h2 : Real.logb 2 (H x) ≤ (eligible x).card := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hpos), Real.rpow_natCast]
    exact_mod_cast H_le_two_pow x
  linarith

end Erdos1188MartinsUpperBound
