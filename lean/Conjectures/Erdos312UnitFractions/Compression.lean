import Conjectures.Erdos312UnitFractions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Prime.Basic

/-!
# Compression and the optimal remainder (Erdős–Graham problem 312)

The finite combinatorics of `frequency-count.md`, section "Consequences for the question":
remove an optimal subsum, then repeatedly replace `p` copies of `n` (with `p` a prime
dividing `n`) by one copy of `n / p`.
-/

namespace Erdos312UnitFractions

open Real

/-- A multiset is *compressed* when no move is possible: for every prime `p ∣ n`, the value
`n` occurs fewer than `p` times. -/
def Compressed (R : Multiset ℕ) : Prop :=
  ∀ n p : ℕ, p.Prime → p ∣ n → R.count n < p

lemma Compressed.count_lt_minFac {R : Multiset ℕ} (h : Compressed R) {n : ℕ} (hn : 2 ≤ n) :
    R.count n < n.minFac :=
  h n _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)

/-- One compression move: it preserves mass, lowers the number of terms, and every subsum of
the new multiset lifts to a subsum of the old one with the same value. -/
theorem compress_step {A : Multiset ℕ} {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hn : 0 < n)
    (hc : p ≤ A.count n) :
    mass ((n / p) ::ₘ (A - Multiset.replicate p n)) = mass A ∧
    Multiset.card ((n / p) ::ₘ (A - Multiset.replicate p n)) < Multiset.card A ∧
    ∀ S ≤ (n / p) ::ₘ (A - Multiset.replicate p n), ∃ S' ≤ A, mass S' = mass S := by
  have hrep : Multiset.replicate p n ≤ A := Multiset.le_count_iff_replicate_le.1 hc
  have hA : A - Multiset.replicate p n + Multiset.replicate p n = A := tsub_add_cancel_of_le hrep
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hkey : (((n / p : ℕ) : ℝ))⁻¹ = p * ((n : ℝ))⁻¹ := by
    obtain ⟨q, rfl⟩ := hpn
    have hq : q ≠ 0 := by rintro rfl; simp at hn
    rw [Nat.mul_div_cancel_left q hp.pos]
    push_cast
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · conv_rhs => rw [← hA]
    rw [mass_cons, mass_add, mass_replicate, hkey]; ring
  · rw [Multiset.card_cons, Multiset.card_sub hrep, Multiset.card_replicate]
    have : p ≤ Multiset.card A := by
      have := Multiset.card_le_card hrep; simpa using this
    have := hp.two_le
    omega
  · intro S hS
    by_cases hm : n / p ∈ S
    · refine ⟨S.erase (n / p) + Multiset.replicate p n, ?_, ?_⟩
      · have h1 : S.erase (n / p) ≤ A - Multiset.replicate p n := by
          have := Multiset.erase_le_erase (n / p) hS
          simpa using this
        calc S.erase (n / p) + Multiset.replicate p n
            ≤ A - Multiset.replicate p n + Multiset.replicate p n := add_le_add h1 le_rfl
          _ = A := hA
      · conv_rhs => rw [← Multiset.cons_erase hm]
        rw [mass_add, mass_replicate, mass_cons, hkey]; ring
    · exact ⟨S, ((Multiset.le_cons_of_notMem hm).1 hS).trans tsub_le_self, rfl⟩

/-- Every multiset of positive integers compresses to a compressed multiset of the same mass,
whose subsums lift to subsums of the original, and whose members divide original members. -/
theorem exists_compression :
    ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) → ∃ R : Multiset ℕ, mass R = mass A ∧ Compressed R ∧
      (∀ S ≤ R, ∃ S' ≤ A, mass S' = mass S) ∧ ∀ n ∈ R, 0 < n ∧ ∃ m ∈ A, n ∣ m := by
  intro A
  induction h : Multiset.card A using Nat.strong_induction_on generalizing A with
  | _ k ih =>
    intro hA
    by_cases hc : Compressed A
    · exact ⟨A, rfl, hc, fun S hS => ⟨S, hS, rfl⟩, fun n hn => ⟨hA n hn, n, hn, dvd_rfl⟩⟩
    · simp only [Compressed, not_forall, not_lt] at hc
      obtain ⟨n, p, hp, hpn, hcn⟩ := hc
      have hnA : n ∈ A := Multiset.count_pos.1 (lt_of_lt_of_le hp.pos hcn)
      have hn : 0 < n := hA n hnA
      obtain ⟨hmass, hcard, hlift⟩ := compress_step hp hpn hn hcn
      set A' := (n / p) ::ₘ (A - Multiset.replicate p n)
      have hsub : ∀ m ∈ A - Multiset.replicate p n, m ∈ A :=
        fun m hm => Multiset.mem_of_le tsub_le_self hm
      have hA' : ∀ m ∈ A', 0 < m := by
        intro m hm
        rcases Multiset.mem_cons.1 hm with rfl | hm
        · exact Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
        · exact hA m (hsub m hm)
      obtain ⟨R, hR1, hR2, hR3, hR4⟩ := ih _ (h ▸ hcard) A' rfl hA'
      refine ⟨R, hR1.trans hmass, hR2, ?_, ?_⟩
      · intro S hS
        obtain ⟨S1, hS1, hm1⟩ := hR3 S hS
        obtain ⟨S2, hS2, hm2⟩ := hlift S1 hS1
        exact ⟨S2, hS2, hm2.trans hm1⟩
      · intro m hm
        obtain ⟨hm0, m', hm', hdvd⟩ := hR4 m hm
        refine ⟨hm0, ?_⟩
        rcases Multiset.mem_cons.1 hm' with rfl | hm'
        · exact ⟨n, hnA, hdvd.trans (Nat.div_dvd_of_dvd hpn)⟩
        · exact ⟨m', hsub m' hm', hdvd⟩

/-- Removing an optimal subsum: the remainder `R` has `M(A) = best A + M(R)`, and every
remaining denominator satisfies `1/n > Δ(A)` (it would otherwise fit into the gap). -/
theorem exists_remainder {A : Multiset ℕ} (hA : ∀ n ∈ A, 0 < n) :
    ∃ R ≤ A, mass A = best A + mass R ∧ ∀ n ∈ R, gap A < ((n : ℝ))⁻¹ := by
  obtain ⟨S, hS, hm, h1⟩ := best_attained A
  have hSR : S + (A - S) = A := add_tsub_cancel_of_le hS
  refine ⟨A - S, tsub_le_self, ?_, ?_⟩
  · conv_lhs => rw [← hSR]
    rw [mass_add, hm]
  · intro n hn
    have hn0 : 0 < n := hA n (Multiset.mem_of_le tsub_le_self hn)
    by_contra hle
    rw [not_lt] at hle
    have hle' : S + {n} ≤ A := by
      calc S + {n} ≤ S + (A - S) := add_le_add le_rfl (Multiset.singleton_le.2 hn)
        _ = A := hSR
    have hb := le_best hle' (by rw [mass_add, mass_singleton, hm]; unfold gap at hle; linarith)
    rw [mass_add, mass_singleton, hm] at hb
    have : (0 : ℝ) < ((n : ℝ))⁻¹ := by positivity
    linarith

/-- If `exp (-x) ≤ Δ(A)`, no subsum of `A` lies in `(1 - e^{-x}, 1]`. -/
lemma no_subsum_of_le_gap {A : Multiset ℕ} {x : ℝ} (hx : Real.exp (-x) ≤ gap A) :
    ∀ S ≤ A, ¬ (1 - Real.exp (-x) < mass S ∧ mass S ≤ 1) := by
  rintro S hS ⟨h1, h2⟩
  have := not_mem_gap hS (by linarith)
  linarith

lemma exp_neg_le_gap {A : Multiset ℕ} (hg : 0 < gap A) {x : ℝ} (hx : Real.log (gap A)⁻¹ ≤ x) :
    Real.exp (-x) ≤ gap A := by
  have : Real.exp (-x) ≤ Real.exp (-Real.log (gap A)⁻¹) := Real.exp_le_exp.2 (by linarith)
  rwa [Real.log_inv, neg_neg, Real.exp_log hg] at this

/-- The compressed remainder (`frequency-count.md`, "Consequences for the question"): if
`Δ(A) > 0` and `x ≥ log (1/Δ(A))`, there is a compressed multiset `R` with
`M(A) ≤ 1 + M(R)`, all members in `[2, e^x)` dividing members of `A`, and no subsum in
`(1 - e^{-x}, 1]`. -/
theorem compressed_remainder {A : Multiset ℕ} (hA : ∀ n ∈ A, 0 < n) (hg : 0 < gap A) {x : ℝ}
    (hx : Real.log (gap A)⁻¹ ≤ x) :
    ∃ R : Multiset ℕ, mass A ≤ 1 + mass R ∧ Compressed R ∧
      (∀ n ∈ R, 2 ≤ n ∧ (n : ℝ) < Real.exp x ∧ ∃ m ∈ A, n ∣ m) ∧
      ∀ S ≤ R, ¬ (1 - Real.exp (-x) < mass S ∧ mass S ≤ 1) := by
  obtain ⟨R0, hR0, hm0, hlt⟩ := exists_remainder hA
  have hR0pos : ∀ n ∈ R0, 0 < n := fun n hn => hA n (Multiset.mem_of_le hR0 hn)
  obtain ⟨R, hRm, hRc, hRl, hRd⟩ := exists_compression R0 hR0pos
  have hex := exp_neg_le_gap hg hx
  have hno : ∀ S ≤ R, ¬ (1 - Real.exp (-x) < mass S ∧ mass S ≤ 1) := by
    intro S hS
    obtain ⟨S', hS', hm'⟩ := hRl S hS
    rw [← hm']
    exact no_subsum_of_le_gap hex S' (hS'.trans hR0)
  refine ⟨R, ?_, hRc, ?_, hno⟩
  · rw [hm0, hRm]; linarith [best_le_one A]
  · intro n hn
    obtain ⟨hn0, m, hm, hdvd⟩ := hRd n hn
    refine ⟨?_, ?_, m, Multiset.mem_of_le hR0 hm, hdvd⟩
    · by_contra h2
      obtain rfl : n = 1 := by omega
      apply hno {1} (Multiset.singleton_le.2 hn)
      simp only [mass_singleton, Nat.cast_one, inv_one]
      exact ⟨by linarith [Real.exp_pos (-x)], le_rfl⟩
    · have hmpos := hR0pos m hm
      have hnm : (n : ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hmpos hdvd
      have h1 := hlt m hm
      have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
      have h2 : (m : ℝ) < (gap A)⁻¹ := by
        rw [lt_inv_comm₀ hmR hg]; exact h1
      have h3 : (gap A)⁻¹ ≤ Real.exp x := by
        rw [← Real.exp_log (inv_pos.2 hg)]; exact Real.exp_le_exp.2 hx
      linarith

end Erdos312UnitFractions
