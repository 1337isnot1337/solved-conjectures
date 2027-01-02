import Conjectures.BscReliability.Basic
import Conjectures.BscReliability.Pair
import Conjectures.BscReliability.Binom
import Conjectures.BscReliability.Consts
import Conjectures.BscReliability.Upper
import Conjectures.BscReliability.Tie
import Conjectures.BscReliability.OneBit
import Conjectures.BscReliability.Rates

/-!
# Decoding and error detection below the critical rate (partial formalization)

Lean companion to `results/bsc-reliability`.  Binary symmetric channel with crossover
`0 < p < 1/2`, codes are finsets of distinct binary words, decoders are arbitrary deterministic
maps `Word n → Word n`, and `IsML` singles out maximum-likelihood decoders.

Proved here (see `results/bsc-reliability/FORMALIZATION.md` for the full map):
* `BscReliability.thm1_upper`: the upper half `P ≤ c₂ S(C)/√n` of Theorem 1;
* `BscReliability.thm2_upper`: the upper half `P_n* ≤ c₄ S_n*/√n` of Theorem 2 for
  `0 < R < R_c`, at the same blocklength and message count;
* `BscReliability.optDet_eq`: `U_n* = (1+z)^{-n} S_n*` (pure detection at crossover `q`);
* `BscReliability.Bratio_le_one`, `BscReliability.Bratio_eq_det`,
  `BscReliability.optErr_order_upper`: the upper half of Theorem 3, the identity
  `S*/(M 2^{-na}) = U*/(M 2^{-n})` and `P_n* = O(n^{-1/2} 2^{-n(a-R)})` for `0 < R < R_c`;
* `BscReliability.one_bit`: inequality (1); `BscReliability.chargedTie_le_avgErr`:
  inequality (2); `BscReliability.tieMass_ge`: `T ≥ S(C)/√(2n)` for even-distance codes;
  `BscReliability.shell_triple`: the counting identity behind (3);
* the pair bound, the Bhattacharyya identity, the random subset bound, the exact binomial
  tie and tail probabilities, the central binomial estimates, and `E_c = a - R_c`.

Not formalized: the lower half of Theorem 1 (Sections 3–4), hence the lower half of Theorem 2
and its exponent identities for `R < R_c`; the separate critical endpoint `R = R_c`; the lower bounds of Theorem 3
(stopped random walk and bridge maximum), and the conditional Section 7.
-/

namespace BscReliability
open Finset Real
variable {n : ℕ}

/-- `P*` is attained by a maximum-likelihood decoder, so `optErr` is also the minimum of the
average error over codes of exactly `M` words under ML decoding. -/
theorem exists_isML_optErr {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {M : ℕ} (hM1 : 1 ≤ M)
    (hM : M ≤ 2 ^ n) : ∃ (C : Finset (Word n)) (dec : Word n → Word n),
      C.card = M ∧ IsML p C dec ∧ avgErr p C dec = optErr n p M := by
  have hfin : {e | ∃ (C : Finset (Word n)) (dec : Word n → Word n),
      C.card = M ∧ avgErr p C dec = e}.Finite := by
    refine (Set.finite_range
      (fun c : Finset (Word n) × (Word n → Word n) => avgErr p c.1 c.2)).subset ?_
    rintro e ⟨C, dec, _, h⟩
    exact ⟨(C, dec), h⟩
  obtain ⟨C₀, hC₀⟩ := exists_code (n := n) hM
  have hleast := fun hne => isLeast_sInf hne hfin
  obtain ⟨⟨C, dec, hC, he⟩, _⟩ := hleast ⟨avgErr p C₀ id, C₀, id, hC₀, rfl⟩
  obtain ⟨dec', hML⟩ := exists_isML p (card_pos.1 (by omega) : C.Nonempty)
  refine ⟨C, dec', hC, hML, le_antisymm ?_ (optErr_le hp0 hp1 hC dec')⟩
  exact (avgErr_ML_le hp0 hp1 hML dec).trans he.le

/-- Deleting the word of largest conditional error, with the same decoder, does not increase the
average error. -/
theorem exists_erase_avgErr_le (p : ℝ) {C : Finset (Word n)} (hC : 2 ≤ C.card)
    (dec : Word n → Word n) : ∃ x ∈ C, avgErr p (C.erase x) dec ≤ avgErr p C dec := by
  obtain ⟨x, hx, hmax⟩ := exists_max_image C (fun x => condErr p dec x) (card_pos.1 (by omega))
  refine ⟨x, hx, ?_⟩
  have hsum := add_sum_erase C (fun x => condErr p dec x) hx
  have hcard : ((C.erase x).card : ℝ) + 1 = C.card := by
    exact_mod_cast card_erase_add_one hx
  have hpos : (0 : ℝ) < (C.erase x).card := by
    have := card_erase_add_one hx
    exact_mod_cast (by omega : 0 < (C.erase x).card)
  have hle : ∑ c ∈ C.erase x, condErr p dec c ≤ (C.erase x).card * condErr p dec x := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun c hc => hmax c (mem_of_mem_erase hc)
  unfold avgErr
  rw [div_le_div_iff₀ hpos (by linarith), ← hsum, ← hcard]
  nlinarith

/-- More codewords cannot help: `P*` is monotone in the message count.  Hence minimizing over
codes of at least `M` words gives the same value as over codes of exactly `M` words. -/
theorem optErr_le_avgErr_of_card_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {M : ℕ} (hM1 : 1 ≤ M)
    {C : Finset (Word n)} (hC : M ≤ C.card) (dec : Word n → Word n) :
    optErr n p M ≤ avgErr p C dec := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hC
  induction k generalizing C with
  | zero => exact optErr_le hp0 hp1 (by omega) dec
  | succ k ih =>
    obtain ⟨x, hx, hle⟩ := exists_erase_avgErr_le p (by omega : 2 ≤ C.card) dec
    have hcard := card_erase_add_one hx
    exact (ih (by omega) (by omega)).trans hle

lemma z_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < z p :=
  mul_pos two_pos (Real.sqrt_pos.2 (mul_pos hp0 (by linarith)))

/-- The minimum pair sum is positive when there are at least two messages. -/
theorem optEnergy_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {M : ℕ} (hM2 : 2 ≤ M)
    (hM : M ≤ 2 ^ n) : 0 < optEnergy n p M := by
  obtain ⟨⟨C, hC, hE⟩, _⟩ := optEnergy_isLeast (n := n) p hM
  rw [← hE]
  have hz := z_pos hp0 hp1
  have hne : C.Nonempty := card_pos.1 (by omega)
  refine div_pos (sum_pos (fun x hx => ?_) hne) (by exact_mod_cast card_pos.2 hne)
  exact sum_pos (fun _ _ => pow_pos hz _)
    (card_pos.1 (by rw [card_erase_of_mem hx]; omega))

/-- At every blocklength the normalized exponent of `U*` is that of `S*` plus `log₂(1+z)`. -/
theorem optDet_exponent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hn : 1 ≤ n) {M : ℕ} (hM2 : 2 ≤ M)
    (hM : M ≤ 2 ^ n) :
    -logb 2 (optDet n (qq p) M) / n = -logb 2 (optEnergy n p M) / n + logb 2 (1 + z p) := by
  have h1 : 0 < 1 + z p := by linarith [z_nonneg p]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [qq, optDet_eq, logb_div (optEnergy_pos hp0 hp1 hM2 hM).ne' (pow_pos h1 n).ne', logb_pow]
  field_simp
  ring

end BscReliability
