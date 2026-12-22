import Conjectures.Erdos789SimultaneousCongruences.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.Pigeonhole

/-!
# Erdős 789: the single-prime (Korsky) counting bound, finite form

Section 3 of `results/erdos-789-simultaneous-congruences/PROOF.md`.
-/

namespace Erdos789SimultaneousCongruences

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- `p`-adic valuation of a nonzero integer label. -/
def vp (p : ℕ) (x : ℤ) : ℕ := x.natAbs.factorization p

theorem certFails_pos {b : ι → ℤ} {k : ℕ} (hk : CertFails b k) : 0 < k :=
  lt_of_le_of_lt (Nat.zero_le _) (hk ∅ (hasCertificate_empty b))

theorem pow_vp_dvd (p : ℕ) (x : ℤ) : ((p ^ vp p x : ℕ) : ℤ) ∣ x :=
  Int.natCast_dvd.2 (Nat.ordProj_dvd _ _)

/-- **Level bound.** If no selection of size `k` is certified, then for a prime `p > k`
each valuation level `v_p(b) = v` contains at most `(p-1)(k-1)` positions. -/
theorem level_card_le {b : ι → ℤ} {k : ℕ} (hk : CertFails b k) {p : ℕ} (hp : p.Prime)
    (hkp : k < p) (v : ℕ) (T : Finset ι) (hT : ∀ i ∈ T, b i ≠ 0 ∧ vp p (b i) = v) :
    T.card ≤ (p - 1) * (k - 1) := by
  have := Fact.mk hp
  have hk0 := certFails_pos hk
  by_contra hcon
  push Not at hcon
  set w : ι → ℤ := fun i => b i / ((p ^ v : ℕ) : ℤ) with hw
  have hbw : ∀ i ∈ T, b i = ((p ^ v : ℕ) : ℤ) * w i := by
    intro i hi
    have h := pow_vp_dvd p (b i)
    rw [(hT i hi).2] at h
    exact (Int.mul_ediv_cancel' h).symm
  have hwnd : ∀ i ∈ T, ¬ (p : ℤ) ∣ w i := by
    intro i hi hd
    obtain ⟨hb0, hv⟩ := hT i hi
    have : ((p ^ (v + 1) : ℕ) : ℤ) ∣ b i := by
      rw [hbw i hi, pow_succ, Nat.cast_mul]; exact mul_dvd_mul_left _ hd
    have h2 : p ^ (v + 1) ∣ (b i).natAbs := Int.natCast_dvd.1 this
    have h3 := (Nat.Prime.pow_dvd_iff_le_factorization hp (Int.natAbs_ne_zero.2 hb0)).1 h2
    simp only [vp] at hv; omega
  let f : ι → ZMod p := fun i => (w i : ZMod p)
  have hmaps : ∀ i ∈ T, f i ∈ (Finset.univ.erase (0 : ZMod p)) := by
    intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, f]
    intro h0
    exact hwnd i hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0)
  have hcard : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  obtain ⟨y, hy, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps
    (n := k - 1) (by rw [hcard]; exact hcon)
  obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq (s := {x ∈ T | f x = y})
    (n := k) (by omega)
  have hFne : F ≠ ∅ := by
    intro h; rw [h] at hFcard; simp at hFcard; omega
  obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.2 hFne
  have hFT : ∀ i ∈ F, i ∈ T ∧ f i = y := fun i hi => Finset.mem_filter.1 (hFsub hi)
  have hcert : HasCertificate b F := by
    refine ⟨Finpartition.indiscrete hFne, fun _ => p ^ (v + 1), fun _ => b i0, ?_⟩
    refine { two_le := ?_, cong := ?_, card_lt := ?_, dvd_out := ?_ }
    · intro G _
      calc 2 ≤ p := hp.two_le
        _ ≤ p ^ (v + 1) := Nat.le_self_pow (by omega) _
    · intro G hG i hi
      simp only [Finpartition.indiscrete_parts, Finset.mem_singleton] at hG
      subst hG
      obtain ⟨hiT, hfi⟩ := hFT i hi
      obtain ⟨hi0T, hfi0⟩ := hFT i0 hi0
      have hd : (p : ℤ) ∣ w i0 - w i := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        simp only [f] at hfi hfi0; rw [hfi, hfi0]
      rw [Int.modEq_iff_dvd, hbw i0 hi0T, hbw i hiT, ← mul_sub, pow_succ, Nat.cast_mul]
      exact mul_dvd_mul_left _ hd
    · intro G hG
      simp only [Finpartition.indiscrete_parts, Finset.mem_singleton] at hG
      subst hG
      rw [hFcard]
      have hi0T := (hFT i0 hi0).1
      have hg : Int.gcd ((p ^ (v + 1) : ℕ) : ℤ) (b i0) = p ^ v := by
        rw [hbw i0 hi0T, pow_succ, Nat.cast_mul, Int.gcd_mul_left]
        have : Int.gcd (p : ℤ) (w i0) = 1 := by
          have hnd : ¬ p ∣ (w i0).natAbs := fun h => hwnd i0 hi0T (Int.natCast_dvd.2 h)
          exact (Nat.Prime.coprime_iff_not_dvd hp).2 hnd
        rw [this]; simp
      rw [resOrder, hg, pow_succ, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
      exact hkp
    · intro G hG j hj hjG
      simp only [Finpartition.indiscrete_parts, Finset.mem_singleton] at hG
      subst hG; exact absurd hj hjG
  have := hk F hcert
  omega


/-- Positions of valuation below `V` number at most `V (p-1)(k-1)`, so the valuations sum to
at least `V (|S| - V (p-1)(k-1))`. -/
theorem sum_vp_ge {b : ι → ℤ} {k : ℕ} (hk : CertFails b k) (S : Finset ι)
    (hS : ∀ i ∈ S, b i ≠ 0) {p : ℕ} (hp : p.Prime) (hkp : k < p) (V : ℕ) :
    V * (S.card - V * ((p - 1) * (k - 1))) ≤ ∑ i ∈ S, vp p (b i) := by
  obtain ⟨low, hlow⟩ : ∃ low, low = S.filter (fun i => vp p (b i) < V) := ⟨_, rfl⟩
  have hlowcard : low.card ≤ V * ((p - 1) * (k - 1)) := by
    have hsub : low ⊆ (Finset.range V).biUnion
        (fun u => S.filter (fun i => vp p (b i) = u)) := by
      intro i hi
      rw [hlow, Finset.mem_filter] at hi
      rw [Finset.mem_biUnion]
      exact ⟨vp p (b i), Finset.mem_range.2 hi.2, Finset.mem_filter.2 ⟨hi.1, rfl⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ u ∈ Finset.range V, (S.filter (fun i => vp p (b i) = u)).card
        ≤ ∑ _u ∈ Finset.range V, (p - 1) * (k - 1) := by
          refine Finset.sum_le_sum fun u _ => level_card_le hk hp hkp u _ ?_
          intro i hi; rw [Finset.mem_filter] at hi; exact ⟨hS i hi.1, hi.2⟩
      _ = V * ((p - 1) * (k - 1)) := by simp
  have hhigh : ∀ i ∈ S \ low, V ≤ vp p (b i) := by
    intro i hi
    rw [Finset.mem_sdiff, hlow, Finset.mem_filter] at hi
    push Not at hi; exact hi.2 hi.1
  calc V * (S.card - V * ((p - 1) * (k - 1))) ≤ V * (S \ low).card := by
        have hsd : (S \ low).card = S.card - low.card :=
          Finset.card_sdiff_of_subset (hlow ▸ Finset.filter_subset _ _)
        rw [hsd]
        exact Nat.mul_le_mul_left _ (by omega)
    _ = ∑ _i ∈ S \ low, V := by simp [mul_comm]
    _ ≤ ∑ i ∈ S \ low, vp p (b i) := Finset.sum_le_sum hhigh
    _ ≤ ∑ i ∈ S, vp p (b i) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)

/-- For a finite set of primes `P`, the product of the `p`-parts of `m` over `p ∈ P`
divides `m`. -/
theorem prod_ordProj_dvd (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m : ℕ) :
    ∏ p ∈ P, p ^ m.factorization p ∣ m := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime (a ^ m.factorization a) (∏ p ∈ P, p ^ m.factorization p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact Nat.coprime_pow_primes _ _ (hP a (Finset.mem_insert_self _ _))
        (hP p (Finset.mem_insert_of_mem hp)) (fun h => ha (h ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd _ _)
      (ih fun p hp => hP p (Finset.mem_insert_of_mem hp))

/-- **Finite form of the single-prime bound** (Section 3). Let `b` be a list of `N` nonzero
integers of absolute value at most `X`, with no certified selection of size `k` (`ρ < k`).
Then for every finite set `P` of primes exceeding `k`,
`∏_{p ∈ P} p ^ ⌊N / (2 k p)⌋ ≤ X ^ 2`. -/
theorem korsky_finite {N : ℕ} (b : Fin N → ℤ) (hb0 : ∀ i, b i ≠ 0) (X : ℕ) (hX1 : 1 ≤ X)
    (hX : ∀ i, (b i).natAbs ≤ X) {k : ℕ} (hk : CertFails b k) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ k < p) :
    ∏ p ∈ P, p ^ (N / (2 * k * p)) ≤ X ^ 2 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp only [Nat.zero_div, pow_zero, Finset.prod_const_one]
    exact Nat.one_le_pow _ _ hX1
  set E : ℕ → ℕ := fun p => ∑ i, vp p (b i) with hE
  -- (1) valuation sums
  have hval : ∀ p ∈ P, (N / (2 * k * p)) * N ≤ 2 * E p := by
    intro p hp
    obtain ⟨hpp, hkp⟩ := hP p hp
    set V := N / (2 * k * p)
    have h1 := sum_vp_ge hk Finset.univ (fun i _ => hb0 i) hpp hkp V
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have hc : (p - 1) * (k - 1) ≤ k * p := by
      calc (p - 1) * (k - 1) ≤ p * k := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
        _ = k * p := mul_comm _ _
    have hV : V * (2 * k * p) ≤ N := Nat.div_mul_le_self _ _
    have h2 : 2 * (V * ((p - 1) * (k - 1))) ≤ N := by
      calc 2 * (V * ((p - 1) * (k - 1))) ≤ 2 * (V * (k * p)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
        _ = V * (2 * k * p) := by ring
        _ ≤ N := hV
    have h3 : N ≤ 2 * (N - V * ((p - 1) * (k - 1))) := by omega
    calc V * N ≤ V * (2 * (N - V * ((p - 1) * (k - 1)))) := Nat.mul_le_mul_left _ h3
      _ = 2 * (V * (N - V * ((p - 1) * (k - 1)))) := by ring
      _ ≤ 2 * E p := Nat.mul_le_mul_left _ h1
  -- (2) product of prime parts
  have hprod : ∏ p ∈ P, p ^ E p ≤ X ^ N := by
    have : ∏ p ∈ P, p ^ E p = ∏ i, ∏ p ∈ P, p ^ vp p (b i) := by
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun p _ => (Finset.prod_pow_eq_pow_sum _ _ _).symm
    rw [this]
    calc ∏ i, ∏ p ∈ P, p ^ vp p (b i) ≤ ∏ _i : Fin N, X := by
          refine Finset.prod_le_prod fun i _ => ?_
          exact (Nat.le_of_dvd (Int.natAbs_pos.2 (hb0 i))
            (prod_ordProj_dvd P (fun p hp => (hP p hp).1) _)).trans (hX i)
      _ = X ^ N := by simp
  -- (3) combine
  have hmain : (∏ p ∈ P, p ^ (N / (2 * k * p))) ^ N ≤ (X ^ 2) ^ N := by
    calc (∏ p ∈ P, p ^ (N / (2 * k * p))) ^ N = ∏ p ∈ P, p ^ ((N / (2 * k * p)) * N) := by
          rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun p _ => (pow_mul _ _ _).symm
      _ ≤ ∏ p ∈ P, p ^ (2 * E p) := by
          refine Finset.prod_le_prod fun p hp => ?_
          exact Nat.pow_le_pow_right (hP p hp).1.pos (hval p hp)
      _ = (∏ p ∈ P, p ^ E p) ^ 2 := by
          rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun p _ => by ring
      _ ≤ (X ^ N) ^ 2 := Nat.pow_le_pow_left hprod _
      _ = (X ^ 2) ^ N := by ring
  exact (Nat.pow_le_pow_iff_left hN.ne').1 hmain

end Erdos789SimultaneousCongruences
