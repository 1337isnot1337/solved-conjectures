import Conjectures.Erdos450DivisorWindows.LocalBound

/-!
# Stopping at the first prime that makes the smooth part too large

`marked_subset` splits the marked integers of a window `(u, u+y]` into three families
(§3 of the note), for a prime cutoff `P` and real thresholds `A₀ ≥ 1`, `B₀ ≥ 1`, with
`T₁ = ⌊A₀ B₀⌋`:

* the integers divisible by `q^{j_q}` for a prime `q ≤ P`, where `q^{j_q}` is the least power
  of `q` that is at least `A₀` (`exceptional`);
* the marked `m` whose `P`-smooth part `a` is at most `T₁` (counted by `localSet P a`);
* the remaining marked `m`: stopping at the first prime `p` with `sm p m > T₁` gives
  `sm p m = b p^e` with `1 ≤ e ≤ T₁`, `p^e < A₀`, `b ≤ T₁`, `b` `p`-smooth and `b > B₀`.

`card_marked_le` turns this into a bound by sums of the local counts.
-/

namespace Erdos450DivisorWindows

open Finset

/-- The marked integers of `(u, u+y]` whose `z`-smooth part is `a`, as counted in (6). -/
noncomputable def localSet (n u y z a : ℕ) : Finset ℕ :=
  (Finset.Ioc u (u + y)).filter (fun m => Marked n m ∧ sm z m = a)

theorem exists_pow_ge (A0 : ℝ) (q : ℕ) : ∃ j : ℕ, A0 ≤ ((max q 2 : ℕ) : ℝ) ^ j := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt A0 (show (1 : ℝ) < ((max q 2 : ℕ) : ℝ) by
    exact_mod_cast (show 1 < max q 2 by omega))
  exact ⟨j, hj.le⟩

open Classical in
/-- The least exponent `j` with `A₀ ≤ q^j` (for `q ≥ 2`). -/
noncomputable def powExp (A0 : ℝ) (q : ℕ) : ℕ := Nat.find (exists_pow_ge A0 q)

theorem le_pow_powExp {A0 : ℝ} {q : ℕ} (hq : 2 ≤ q) : A0 ≤ (q : ℝ) ^ powExp A0 q := by
  classical
  have h := Nat.find_spec (exists_pow_ge A0 q)
  have e : ((max q 2 : ℕ) : ℝ) = q := by exact_mod_cast max_eq_left hq
  calc A0 ≤ ((max q 2 : ℕ) : ℝ) ^ powExp A0 q := h
    _ = (q : ℝ) ^ powExp A0 q := by rw [e]

theorem pow_lt_of_lt_powExp {A0 : ℝ} {q j : ℕ} (hq : 2 ≤ q) (hj : j < powExp A0 q) :
    (q : ℝ) ^ j < A0 := by
  classical
  have h := Nat.find_min (exists_pow_ge A0 q) hj
  have e : ((max q 2 : ℕ) : ℝ) = q := by exact_mod_cast max_eq_left hq
  rw [e] at h
  exact lt_of_not_ge h

/-- The integers of `(u, u+y]` divisible by `q^{j_q}` for some prime `q ≤ P`. -/
noncomputable def exceptional (u y P : ℕ) (A0 : ℝ) : Finset ℕ :=
  (Nat.primesLE P).biUnion (fun q => (Finset.Ioc u (u + y)).filter (q ^ powExp A0 q ∣ ·))

theorem card_exceptional_le (u y P : ℕ) {A0 : ℝ} (hA0 : 0 < A0) :
    ((exceptional u y P A0).card : ℝ) ≤ (P + 1) * ((y : ℝ) / A0 + 1) := by
  classical
  calc ((exceptional u y P A0).card : ℝ)
      ≤ ∑ q ∈ Nat.primesLE P, (((Finset.Ioc u (u + y)).filter (q ^ powExp A0 q ∣ ·)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ q ∈ Nat.primesLE P, ((y : ℝ) / A0 + 1) := by
        apply Finset.sum_le_sum
        intro q hq
        have hq2 := (Nat.prime_of_mem_primesLE hq).two_le
        have hQ : 0 < q ^ powExp A0 q := pow_pos (by omega) _
        refine (card_multiples_le u y _ hQ).trans ?_
        have hle := le_pow_powExp (A0 := A0) hq2
        gcongr
        push_cast; exact hle
    _ = ((Nat.primesLE P).card : ℝ) * ((y : ℝ) / A0 + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P + 1) * ((y : ℝ) / A0 + 1) := by
        gcongr
        have : (Nat.primesLE P).card ≤ P + 1 := by
          calc (Nat.primesLE P).card ≤ (Finset.range (P + 1)).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = P + 1 := Finset.card_range _
        exact_mod_cast this

open Classical in
/-- The smooth parts used in the first case. -/
noncomputable def caseOneSet (P T1 : ℕ) : Finset ℕ :=
  (Finset.Icc 1 T1).filter (IsSmooth P)

open Classical in
/-- The stopped products `b` used in the second case. -/
noncomputable def caseTwoSet (p T1 : ℕ) (B0 : ℝ) : Finset ℕ :=
  (Finset.Icc 1 T1).filter (fun b => IsSmooth p b ∧ B0 < (b : ℝ))

open Classical in
/-- The exponents `e` used in the second case: `1 ≤ e ≤ T₁` and `p^e < A₀`. -/
noncomputable def expSet (p T1 : ℕ) (A0 : ℝ) : Finset ℕ :=
  (Finset.Icc 1 T1).filter (fun e => (p : ℝ) ^ e < A0)

theorem marked_subset (n u y P : ℕ) {A0 B0 : ℝ} (hA0 : 1 ≤ A0) (hB0 : 1 ≤ B0) :
    (Finset.Ioc u (u + y)).filter (Marked n) ⊆
      exceptional u y P A0 ∪
      (caseOneSet P ⌊A0 * B0⌋₊).biUnion (fun a => localSet n u y P a) ∪
      (Nat.primesLE P).biUnion (fun p => (expSet p ⌊A0 * B0⌋₊ A0).biUnion (fun e =>
        (caseTwoSet p ⌊A0 * B0⌋₊ B0).biUnion (fun b => localSet n u y p (b * p ^ e)))) := by
  classical
  set T1 := ⌊A0 * B0⌋₊ with hT1
  have hT1pos : 1 ≤ T1 := Nat.le_floor (by push_cast; nlinarith)
  intro m hm
  rw [Finset.mem_filter] at hm
  obtain ⟨hmI, hmk⟩ := hm
  have hm0 : m ≠ 0 := by rw [Finset.mem_Ioc] at hmI; omega
  rw [Finset.mem_union, Finset.mem_union]
  by_cases hE : m ∈ exceptional u y P A0
  · exact Or.inl (Or.inl hE)
  have hne : ∀ q ∈ Nat.primesLE P, (q : ℝ) ^ m.factorization q < A0 := by
    intro q hq
    have hq2 := (Nat.prime_of_mem_primesLE hq).two_le
    by_contra hc
    have hle : powExp A0 q ≤ m.factorization q := by
      by_contra hlt
      exact hc (pow_lt_of_lt_powExp hq2 (lt_of_not_ge hlt))
    apply hE
    rw [exceptional, Finset.mem_biUnion]
    refine ⟨q, hq, Finset.mem_filter.2 ⟨hmI, ?_⟩⟩
    exact (Nat.pow_dvd_pow q hle).trans (Nat.ordProj_dvd m q)
  by_cases h1 : sm P m ≤ T1
  · refine Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨sm P m, ?_, ?_⟩))
    · rw [caseOneSet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨sm_pos P m, h1⟩, smooth_sm P m⟩
    · rw [localSet, Finset.mem_filter]
      exact ⟨hmI, hmk, rfl⟩
  · right
    have hex : ∃ p, T1 < sm p m := ⟨P, lt_of_not_ge h1⟩
    set p := Nat.find hex with hp
    have hpspec : T1 < sm p m := Nat.find_spec hex
    have hpmin : ∀ k < p, sm k m ≤ T1 := fun k hk => le_of_not_gt (Nat.find_min hex hk)
    have hpP : p ≤ P := Nat.find_min' hex (lt_of_not_ge h1)
    have hp2 : 2 ≤ p := by
      by_contra hc
      interval_cases hpv : p
      · rw [sm_zero_left] at hpspec; omega
      · rw [sm_one] at hpspec; omega
    have hpprime : p.Prime := by
      by_contra hc
      have := sm_not_prime hc (by omega) m
      have h' := hpmin (p - 1) (by omega)
      omega
    set e := m.factorization p with he
    set b := sm (p - 1) m with hb
    have hstep : sm p m = b * p ^ e := sm_prime_step hpprime m
    have hbT : b ≤ T1 := hpmin (p - 1) (by omega)
    have hpP' : p ∈ Nat.primesLE P := Nat.mem_primesLE.2 ⟨hpP, hpprime⟩
    have hpe : (p : ℝ) ^ e < A0 := hne p hpP'
    have he1 : 1 ≤ e := by
      by_contra hc
      have : e = 0 := by omega
      rw [this, pow_zero, mul_one] at hstep
      omega
    have heT : e ≤ T1 := by
      have h1' : e < p ^ e := Nat.lt_pow_self hpprime.one_lt
      have h1'' : (e : ℝ) < (p : ℝ) ^ e := by exact_mod_cast h1'
      have h2' : (e : ℝ) < A0 := lt_trans h1'' hpe
      apply Nat.le_floor
      nlinarith
    have hbB : B0 < (b : ℝ) := by
      by_contra hc
      have hc' : (b : ℝ) ≤ B0 := le_of_not_gt hc
      have hlt : A0 * B0 < ((b * p ^ e : ℕ) : ℝ) := by
        rw [← hstep]
        have := Nat.lt_floor_add_one (A0 * B0)
        have h3 : ((T1 + 1 : ℕ) : ℝ) ≤ (sm p m : ℝ) := by exact_mod_cast hpspec
        push_cast at h3
        linarith
      push_cast at hlt
      have : (b : ℝ) * (p : ℝ) ^ e ≤ B0 * A0 :=
        mul_le_mul hc' hpe.le (by positivity) (by linarith)
      linarith
    rw [Finset.mem_biUnion]
    have heS : e ∈ expSet p T1 A0 := by
      rw [expSet, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨he1, heT⟩, hpe⟩
    refine ⟨p, hpP', Finset.mem_biUnion.2 ⟨e, heS,
      Finset.mem_biUnion.2 ⟨b, ?_, ?_⟩⟩⟩
    · rw [caseTwoSet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨sm_pos _ m, hbT⟩, (smooth_sm (p - 1) m).mono (by omega), hbB⟩
    · rw [localSet, Finset.mem_filter]
      exact ⟨hmI, hmk, hstep⟩

/-- The counting form of `marked_subset`. -/
theorem card_marked_le (n u y P : ℕ) {A0 B0 : ℝ} (hA0 : 1 ≤ A0) (hB0 : 1 ≤ B0) :
    ((((Finset.Ioc u (u + y)).filter (Marked n)).card : ℕ) : ℝ) ≤
      (P + 1) * ((y : ℝ) / A0 + 1) +
      ∑ a ∈ caseOneSet P ⌊A0 * B0⌋₊, ((localSet n u y P a).card : ℝ) +
      ∑ p ∈ Nat.primesLE P, ∑ e ∈ expSet p ⌊A0 * B0⌋₊ A0,
        ∑ b ∈ caseTwoSet p ⌊A0 * B0⌋₊ B0, ((localSet n u y p (b * p ^ e)).card : ℝ) := by
  classical
  have h := Finset.card_le_card (marked_subset n u y P hA0 hB0)
  have h1 := Finset.card_union_le (exceptional u y P A0 ∪
      (caseOneSet P ⌊A0 * B0⌋₊).biUnion (fun a => localSet n u y P a))
    ((Nat.primesLE P).biUnion (fun p => (expSet p ⌊A0 * B0⌋₊ A0).biUnion (fun e =>
        (caseTwoSet p ⌊A0 * B0⌋₊ B0).biUnion (fun b => localSet n u y p (b * p ^ e)))))
  have h2 := Finset.card_union_le (exceptional u y P A0)
      ((caseOneSet P ⌊A0 * B0⌋₊).biUnion (fun a => localSet n u y P a))
  have h3 := Finset.card_biUnion_le (s := caseOneSet P ⌊A0 * B0⌋₊)
    (t := fun a => localSet n u y P a)
  have h4 : ((Nat.primesLE P).biUnion (fun p => (expSet p ⌊A0 * B0⌋₊ A0).biUnion (fun e =>
        (caseTwoSet p ⌊A0 * B0⌋₊ B0).biUnion (fun b => localSet n u y p (b * p ^ e))))).card ≤
      ∑ p ∈ Nat.primesLE P, ∑ e ∈ expSet p ⌊A0 * B0⌋₊ A0,
        ∑ b ∈ caseTwoSet p ⌊A0 * B0⌋₊ B0, (localSet n u y p (b * p ^ e)).card := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => ?_)
    exact Finset.card_biUnion_le
  have hE := card_exceptional_le u y P (show (0 : ℝ) < A0 by linarith)
  have htot : (((Finset.Ioc u (u + y)).filter (Marked n)).card : ℝ) ≤
      ((exceptional u y P A0).card : ℝ) +
      ((∑ a ∈ caseOneSet P ⌊A0 * B0⌋₊, (localSet n u y P a).card : ℕ) : ℝ) +
      ((∑ p ∈ Nat.primesLE P, ∑ e ∈ expSet p ⌊A0 * B0⌋₊ A0,
        ∑ b ∈ caseTwoSet p ⌊A0 * B0⌋₊ B0, (localSet n u y p (b * p ^ e)).card : ℕ) : ℝ) := by
    exact_mod_cast (h.trans (h1.trans (add_le_add (h2.trans (add_le_add le_rfl h3)) h4)))
  push_cast at htot
  linarith

end Erdos450DivisorWindows
