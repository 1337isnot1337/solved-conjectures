import Conjectures.HallTenenbaumMinimum.UpperBlock
import Conjectures.HallTenenbaumMinimum.Data

/-!
# Hall–Tenenbaum minimum: the record of an integer

For the cutoff `Y` the record of `n` keeps, at each prime `p ≤ Y`, the largest exponent of `p`
in the shifts together with a shift attaining it, and at the primes of `(Y, Y ^ 2]` prescribed
sub-exponents `a p`. This file checks the conditions of `block_abstract` for it, including the
pointwise bound (6) of `SIEVE.md`.
-/

namespace HallTenenbaumMinimum

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- The largest exponent of `p` in the shifts of `n`. -/
noncomputable def emax (h : ι → ℕ) (n p : ℕ) : ℕ := univ.sup (fun i => (n + h i).factorization p)

/-- A shift attaining the largest exponent. -/
noncomputable def imax [Nonempty ι] (h : ι → ℕ) (n p : ℕ) : ι :=
  Classical.choose (exists_max_image univ (fun i => (n + h i).factorization p) univ_nonempty)

theorem le_emax (h : ι → ℕ) (n p : ℕ) (i : ι) : (n + h i).factorization p ≤ emax h n p :=
  le_sup (f := fun i => (n + h i).factorization p) (mem_univ i)

theorem emax_eq [Nonempty ι] (h : ι → ℕ) (n p : ℕ) :
    emax h n p = (n + h (imax h n p)).factorization p := by
  have := Classical.choose_spec
    (exists_max_image univ (fun i => (n + h i).factorization p) univ_nonempty)
  exact le_antisymm (Finset.sup_le fun i _ => this.2 i (mem_univ i)) (le_emax h n p _)

theorem emax_eq_zero_of_not_prime (h : ι → ℕ) (n : ℕ) {p : ℕ} (hp : ¬ p.Prime) :
    emax h n p = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Finset.sup_le fun i _ => by rw [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The record of `n` at the cutoff `Y` with sub-exponents `a` above `Y`. -/
noncomputable def recOf [Nonempty ι] (h : ι → ℕ) (Y : ℝ) (a : ℕ → ℕ) (n p : ℕ) :
    Option (ι × ℕ) :=
  if (p : ℝ) ≤ Y then (if emax h n p = 0 then none else some (imax h n p, emax h n p))
  else if a p = 0 then none else some (imax h n p, a p)

/-- The exponent recorded at `p`. -/
noncomputable def cexp (h : ι → ℕ) (Y : ℝ) (a : ℕ → ℕ) (n p : ℕ) : ℕ :=
  if (p : ℝ) ≤ Y then emax h n p else a p

theorem modOf_recOf [Nonempty ι] (h : ι → ℕ) (Y : ℝ) (a : ℕ → ℕ) (n p : ℕ) :
    modOf p (recOf h Y a n p) = p ^ cexp h Y a n p := by
  unfold recOf cexp
  split_ifs with h1 h2 h3 <;> simp [modOf, *]

theorem sv_recOf [Nonempty ι] (h : ι → ℕ) (Y : ℝ) (a : ℕ → ℕ) (n p P : ℕ) (ρ : ℝ) :
    sv P ρ p (recOf h Y a n p) = if P < p then ((p : ℝ) ^ ρ) ^ cexp h Y a n p else 1 := by
  unfold recOf cexp
  split_ifs <;> simp_all [sv]

section
variable [Nonempty ι] {h : ι → ℕ} {Y : ℝ} {a : ℕ → ℕ} {n : ℕ}

theorem recOf_support (hY : 1 ≤ Y)
    (ha : ∀ p, a p ≠ 0 → p.Prime ∧ Y < p ∧ (p : ℝ) ≤ Y ^ 2) (p : ℕ)
    (hp : p ∉ Nat.primesLE ⌊Y ^ 2⌋₊) : recOf h Y a n p = none := by
  have hY2 : Y ≤ Y ^ 2 := by nlinarith
  unfold recOf
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    apply h2
    apply emax_eq_zero_of_not_prime
    intro hpr
    exact hp (Nat.mem_primesLE.2 ⟨Nat.le_floor (by linarith), hpr⟩)
  · rfl
  · exfalso
    obtain ⟨h4, -, h6⟩ := ha p h3
    exact hp (Nat.mem_primesLE.2 ⟨Nat.le_floor h6, h4⟩)

theorem recOf_states (ha : ∀ p, a p ≤ emax h n p) (hn : 1 ≤ n) (Emax : ℕ)
    (hE : ∀ i, n + h i ≤ Emax) (p : ℕ) : recOf h Y a n p ∈ states Emax := by
  have hle : emax h n p ≤ Emax := by
    rw [emax_eq]
    exact ((Nat.factorization_lt _ (by omega)).le).trans (hE _)
  unfold recOf states
  split_ifs with h1 h2 h3
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_image.2 ⟨(imax h n p, emax h n p),
      mem_product.2 ⟨mem_univ _, mem_Icc.2 ⟨by omega, hle⟩⟩, rfl⟩)
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_image.2 ⟨(imax h n p, a p),
      mem_product.2 ⟨mem_univ _, mem_Icc.2 ⟨by omega, (ha p).trans hle⟩⟩, rfl⟩)

theorem recOf_mem_recordSet {P : ℕ} (hY : 0 ≤ Y) (ha : ∀ p, a p ≤ emax h n p) {u v : ℕ}
    (hn : n ∈ Ioc u v) (Q : Finset ℕ) :
    n ∈ recordSet h Q (pool P Y) (recOf h Y a n) u v := by
  have hn1 : 1 ≤ n := by have := (mem_Ioc.1 hn).1; omega
  have hdvd : ∀ p e, e ≤ emax h n p → p ^ e ∣ n + h (imax h n p) := by
    intro p e he
    rw [emax_eq] at he
    exact (pow_dvd_pow p he).trans (Nat.ordProj_dvd _ _)
  refine mem_filter.2 ⟨hn, fun p _ ie hie => ?_, fun p hp => ?_⟩
  · unfold recOf at hie
    split_ifs at hie with h1 h2 h3
    · simp at hie
    · rw [Option.mem_def, Option.some.injEq] at hie
      rw [← hie]; exact hdvd p _ le_rfl
    · simp at hie
    · rw [Option.mem_def, Option.some.injEq] at hie
      rw [← hie]; exact hdvd p _ (ha p)
  · obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    obtain ⟨hpr, -, hpY⟩ := (mem_pool hY).1 hp1
    have h0 : emax h n p = 0 := by
      unfold recOf at hp2
      rw [ite_eq_left hpY] at hp2
      split_ifs at hp2 with h3
      exact h3
    rintro ⟨i, hi⟩
    have h4 := le_emax h n p i
    rw [h0] at h4
    have h5 := (hpr.dvd_iff_one_le_factorization (by omega)).1 hi
    omega

theorem prod_modOf_recOf (Q : Finset ℕ) :
    ∏ p ∈ Q, (modOf p (recOf h Y a n p) : ℝ) = ∏ p ∈ Q, (p : ℝ) ^ cexp h Y a n p :=
  prod_congr rfl fun p _ => by rw [modOf_recOf]; push_cast; rfl

theorem prod_sv_recOf (P : ℕ) {ρ : ℝ} (Q : Finset ℕ) :
    ∏ p ∈ Q, sv P ρ p (recOf h Y a n p) =
      (∏ p ∈ Q.filter (fun p => P < p), (p : ℝ) ^ cexp h Y a n p) ^ ρ := by
  rw [prod_congr rfl fun p _ => sv_recOf h Y a n p P ρ, ← prod_filter,
    ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
  apply prod_congr rfl
  intro p _
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), mul_comm]

/-- The marks of the record count the primes of the pool dividing a shift exactly once. -/
theorem marks_recOf {P : ℕ} (hh : Function.Injective h) (hPh : ∀ i, h i < P) (hY : 1 ≤ Y)
    (hn : 1 ≤ n) (i : ι) :
    marks (markOf P Y) (Nat.primesLE ⌊Y ^ 2⌋₊) (recOf h Y a n) i =
      ((pool P Y).filter (fun p => (n + h i).factorization p = 1)).card := by
  have hY0 : 0 ≤ Y := by linarith
  have hY2 : Y ≤ Y ^ 2 := by nlinarith
  unfold marks
  congr 1
  ext p
  simp only [mem_filter, Nat.mem_primesLE, mem_pool hY0]
  constructor
  · rintro ⟨⟨-, hpr⟩, hm⟩
    unfold markOf at hm
    split_ifs at hm with h1
    · unfold recOf at hm
      rw [ite_eq_left h1.2] at hm
      split_ifs at hm with h2
      · simp at hm
      · simp only [Option.bind_some] at hm
        split_ifs at hm with h3
        · simp only [Option.some.injEq] at hm
          refine ⟨⟨hpr, h1⟩, ?_⟩
          rw [← hm, ← emax_eq, h3]
  · rintro ⟨⟨hpr, hPp, hpY⟩, h1⟩
    have hp' : ∀ j, h j < p := fun j => (hPh j).trans hPp
    have hdi : p ∣ n + h i := by
      exact (hpr.dvd_iff_one_le_factorization (by omega)).2 (by rw [h1])
    have hother : ∀ j, (n + h j).factorization p ≤ 1 := by
      intro j
      by_cases hj : j = i
      · rw [hj, h1]
      · have : ¬ p ∣ n + h j := fun hd => hj (shift_unique hh hp' hd hdi)
        rw [Nat.factorization_eq_zero_of_not_dvd this]; omega
    have hem : emax h n p = 1 :=
      le_antisymm (Finset.sup_le fun j _ => hother j) (h1 ▸ le_emax h n p i)
    have him : imax h n p = i := by
      have h2 := emax_eq h n p
      rw [hem] at h2
      have h3 : p ∣ n + h (imax h n p) :=
        (hpr.dvd_iff_one_le_factorization (by omega)).2 (by omega)
      exact shift_unique hh hp' h3 hdi
    refine ⟨⟨Nat.le_floor (by linarith), hpr⟩, ?_⟩
    unfold markOf recOf
    rw [ite_eq_left ⟨hPp, hpY⟩, ite_eq_left hpY, ite_eq_right (by omega), hem, him]
    simp

theorem prod_wt_recOf {P κ : ℕ} (hY : 1 ≤ Y) :
    ∏ p ∈ Nat.primesLE ⌊Y ^ 2⌋₊, wt P Y κ p (recOf h Y a n p) =
      ∏ p ∈ Nat.primesLE ⌊Y⌋₊, (if p ≤ P ∨ 2 ≤ emax h n p then (emax h n p : ℝ) + 1 else 1) ^ κ := by
  have hY0 : 0 ≤ Y := by linarith
  have hY2 : Y ≤ Y ^ 2 := by nlinarith
  have hsub : Nat.primesLE ⌊Y⌋₊ ⊆ Nat.primesLE ⌊Y ^ 2⌋₊ := by
    intro p hp
    obtain ⟨h1, h2⟩ := Nat.mem_primesLE.1 hp
    exact Nat.mem_primesLE.2 ⟨h1.trans (Nat.floor_le_floor hY2), h2⟩
  rw [← prod_subset hsub]
  · apply prod_congr rfl
    intro p hp
    have hpY : (p : ℝ) ≤ Y := (Nat.le_floor_iff hY0).1 (Nat.mem_primesLE.1 hp).1
    unfold recOf
    rw [ite_eq_left hpY]
    split_ifs with h1 h2 h2
    · simp [wt, h1]
    · simp [wt]
    · simp only [wt, Option.elim]
      rw [ite_eq_left ⟨hpY, h2⟩]; rfl
    · simp only [wt, Option.elim]
      rw [ite_eq_right (fun h3 => h2 h3.2), one_pow]
  · intro p hp hp'
    have hpY : ¬ (p : ℝ) ≤ Y := fun hpY => hp' (Nat.mem_primesLE.2
      ⟨Nat.le_floor hpY, (Nat.mem_primesLE.1 hp).2⟩)
    unfold recOf
    rw [ite_eq_right hpY]
    split_ifs
    · simp [wt]
    · simp only [wt, Option.elim]
      rw [ite_eq_right (fun h3 => hpY h3.1)]

/-- **The pointwise bound** (6) of `SIEVE.md`. -/
theorem pointwise_recOf {f : ι → ArithmeticFunction ℝ} {b : ι → ℝ} {B : ℝ} (hf : MultData f b B)
    {K : ℕ} (hK : ∀ i, ∀ p : ℕ, p.Prime → ∀ ν : ℕ,
      1 ≤ f i (p ^ ν) ∧ f i (p ^ ν) ≤ ((ν : ℝ) + 1) ^ K)
    (hh : Function.Injective h) {P : ℕ} (hPh : ∀ i, h i < P) {F : (ι → ℝ) → ℝ} {D : ℝ}
    (hF : TestFunction F D) {ℓ : ℕ} (hD : D ≤ 2 ^ ℓ) {x V : ℝ} (hY : 1 < Y) (hx : 0 < x)
    (hxV : Real.log x ≤ V * Real.log Y) (hn : 1 ≤ n) (hnx : ∀ i, ((n + h i : ℕ) : ℝ) ≤ x ^ 2) :
    F (fun i => f i (n + h i)) ≤ (2 ^ ℓ * Real.exp (((K * ℓ : ℕ) : ℝ) * (2 * V))) *
      (∏ p ∈ Nat.primesLE ⌊Y ^ 2⌋₊, wt P Y (K * ℓ) p (recOf h Y a n p)) *
      powFn F b (marks (markOf P Y) (Nat.primesLE ⌊Y ^ 2⌋₊) (recOf h Y a n)) := by
  set ω : ℕ → ℝ := fun p => if p ≤ P ∨ 2 ≤ emax h n p then (emax h n p : ℝ) + 1 else 1 with hω
  have hω1 : ∀ p, 1 ≤ ω p := by
    intro p; simp only [hω]; split_ifs
    · have : (0 : ℝ) ≤ emax h n p := by positivity
      linarith
    · exact le_rfl
  set c := Real.exp (K * (2 * V)) * ∏ p ∈ Nat.primesLE ⌊Y⌋₊, ω p ^ K with hc
  have hc1 : 1 ≤ c := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by
      have hlY : 0 < Real.log Y := Real.log_pos hY
      have hV : 0 ≤ V := by
        by_contra hV
        push Not at hV
        have : V * Real.log Y < 0 := mul_neg_of_neg_of_pos hV hlY
        have h2 := hnx (Classical.arbitrary ι)
        have h3 : (1 : ℝ) ≤ ((n + h (Classical.arbitrary ι) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ n + h (Classical.arbitrary ι))
        have h4 : 1 ≤ x ^ 2 := h3.trans h2
        have h5 : 0 ≤ Real.log x := by
          by_contra h6
          push Not at h6
          have : x < 1 := (Real.log_neg_iff hx).1 h6
          nlinarith
        linarith
      positivity))
    (one_le_prod₀ fun p _ => one_le_pow₀ (hω1 p))
  have hfi : ∀ i, f i (n + h i) ≤ c * b i ^ (marks (markOf P Y) (Nat.primesLE ⌊Y ^ 2⌋₊)
      (recOf h Y a n) i) := by
    intro i
    have hN : n + h i ≠ 0 := by omega
    have hN1 : (0 : ℝ) < ((n + h i : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hNV : Real.log ((n + h i : ℕ) : ℝ) ≤ 2 * V * Real.log Y := by
      calc Real.log ((n + h i : ℕ) : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log hN1 (hnx i)
        _ = 2 * Real.log x := by rw [Real.log_pow]; push_cast; ring
        _ ≤ _ := by linarith
    have h1 := hf.upper hK i hN hY hNV ω hω1 (fun p _ hp => by
      simp only [hω]
      have h2 := le_emax h n p i
      rw [ite_eq_left (hp.imp_right fun h3 => h3.trans h2)]
      exact_mod_cast Nat.add_le_add_right h2 1)
    rw [marks_recOf hh hPh hY.le (by omega) i]
    convert h1 using 2
  have hb1 : ∀ i, 1 ≤ b i ^ (marks (markOf P Y) (Nat.primesLE ⌊Y ^ 2⌋₊) (recOf h Y a n) i) :=
    fun i => one_le_pow₀ (hf.one_lt i).le
  calc F (fun i => f i (n + h i))
      ≤ F (fun i => c * b i ^ (marks (markOf P Y) (Nat.primesLE ⌊Y ^ 2⌋₊) (recOf h Y a n) i)) :=
        hF.mono _ _ (fun i => hf.one_le i (by omega)) hfi
    _ ≤ (2 * c) ^ ℓ * powFn F b (marks (markOf P Y) (Nat.primesLE ⌊Y ^ 2⌋₊) (recOf h Y a n)) :=
        hF.scale hD hc1 hb1
    _ = _ := by
        have e : (2 * c) ^ ℓ = 2 ^ ℓ * Real.exp (((K * ℓ : ℕ) : ℝ) * (2 * V)) *
            ∏ p ∈ Nat.primesLE ⌊Y⌋₊, ω p ^ (K * ℓ) := by
          rw [hc, mul_pow, mul_pow, ← Real.exp_nat_mul, ← prod_pow]
          simp_rw [← pow_mul]
          push_cast
          ring_nf
        rw [e, prod_wt_recOf hY.le]

end

end HallTenenbaumMinimum
