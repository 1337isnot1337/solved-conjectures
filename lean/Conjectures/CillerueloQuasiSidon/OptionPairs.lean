import Conjectures.CillerueloQuasiSidon.StageOptions
import Conjectures.CillerueloQuasiSidon.OptionAssignment
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Two labels of an options position

Inside one stage the options of two different labels `i ≠ j` are `optDigit q λ a_i ·` and
`optDigit q λ a_j ·`. `option_pair_decode`: if `a_i / a_j` modulo `q` is not among the at most
`(2R)^2` ratios `e / d` with `|d|, |e| < R`, the sum of a digit of each determines both parameters.
`option_hinc`: for steps that are distinct modulo `q`, the number of labels `j` for which this
fails against a fixed label is at most `(2R)^2`, so the proportion `η = (2R)^2 / n` of
`Stage.addOptPos` is available.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The ratios `e / d`, `|d|, |e| < R`, that make two options collide. -/
def ratioSet (q R : ℕ) : Finset (ZMod q) :=
  ((Ioo (-(R : ℤ)) R ×ˢ Ioo (-(R : ℤ)) R).image
    fun de : ℤ × ℤ => ((de.2 : ℤ) : ZMod q) * ((de.1 : ℤ) : ZMod q)⁻¹)

lemma card_ratioSet (q R : ℕ) : (ratioSet q R).card ≤ (2 * R) ^ 2 := by
  refine le_trans card_image_le ?_
  rw [card_product]
  have : (Ioo (-(R : ℤ)) R).card ≤ 2 * R := by
    rw [Int.card_Ioo]; omega
  calc _ ≤ (2 * R) * (2 * R) := Nat.mul_le_mul this this
    _ = _ := by ring

lemma natCast_inj_of_lt {q x x' : ℕ} [NeZero q] (hx : x < q) (hx' : x' < q)
    (h : (x : ZMod q) = (x' : ZMod q)) : x = x' := by
  have := (ZMod.natCast_eq_natCast_iff' x x' q).1 h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at this

theorem option_pair_decode (q : ℕ) [hq : Fact q.Prime] {lam : ZMod q} (hlam : lam ≠ 0) {a a' : ℕ}
    (ha' : (a' : ZMod q) ≠ 0) {R : ℕ} (hR : R ≤ q)
    (hnot : (a : ZMod q) * ((a' : ZMod q))⁻¹ ∉ ratioSet q R) {x x' y y' : ℕ} (hx : x < R)
    (hx' : x' < R) (hy : y < R) (hy' : y' < R)
    (h : optDigit q lam a x + optDigit q lam a' y = optDigit q lam a x' + optDigit q lam a' y') :
    x = x' ∧ y = y' := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hz : lam * a * (x : ZMod q) + lam * a' * y = lam * a * x' + lam * a' * y' := by
    have := congrArg (fun m : ℕ => (m : ZMod q)) h
    simpa [optDigit] using this
  have key : (a : ZMod q) * ((x : ZMod q) - x') = (a' : ZMod q) * ((y' : ZMod q) - y) := by
    have : lam * ((a : ZMod q) * ((x : ZMod q) - x') - (a' : ZMod q) * ((y' : ZMod q) - y)) = 0 := by
      linear_combination hz
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hlam
    · exact sub_eq_zero.1 h0
  by_cases hxx : x = x'
  · subst hxx
    refine ⟨rfl, ?_⟩
    have : (a' : ZMod q) * ((y' : ZMod q) - y) = 0 := by rw [← key]; ring
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 ha'
    · exact (natCast_inj_of_lt (by omega) (by omega) (sub_eq_zero.1 h0).symm)
  · exfalso
    have hd : ((x : ZMod q) - x') ≠ 0 := fun h0 =>
      hxx (natCast_inj_of_lt (by omega) (by omega) (sub_eq_zero.1 h0))
    apply hnot
    refine mem_image.2 ⟨((x : ℤ) - x', (y' : ℤ) - y), ?_, ?_⟩
    · simp only [mem_product, mem_Ioo]
      omega
    · push_cast
      field_simp
      linear_combination -key

/-- The labels whose options cannot be decoded against those of `i` are few. -/
theorem option_hinc (q : ℕ) [hq : Fact q.Prime] {lam : ZMod q} (hlam : lam ≠ 0) (R n : ℕ)
    (hR : R ≤ q) (hn : 0 < n) (a : ℕ → ℕ) (hunit : ∀ j < n, (a j : ZMod q) ≠ 0)
    (hinj : ∀ i < n, ∀ j < n, (a i : ZMod q) = (a j : ZMod q) → i = j) :
    ∀ i < n, (Nat.card {j : ℕ // j < n ∧ ¬ ∀ c₁ < R, ∀ c₂ < R, ∀ c₁' < R, ∀ c₂' < R,
      optDigit q lam (a i) c₁ + optDigit q lam (a j) c₂ =
        optDigit q lam (a i) c₁' + optDigit q lam (a j) c₂' →
      optDigit q lam (a i) c₁ = optDigit q lam (a i) c₁' ∧
        optDigit q lam (a j) c₂ = optDigit q lam (a j) c₂'} : ℝ) ≤
      ((2 * R) ^ 2 / n : ℝ) * n := by
  intro i hi
  have hfin : Finite {j : ℕ // j < n ∧ ¬ ∀ c₁ < R, ∀ c₂ < R, ∀ c₁' < R, ∀ c₂' < R,
      optDigit q lam (a i) c₁ + optDigit q lam (a j) c₂ =
        optDigit q lam (a i) c₁' + optDigit q lam (a j) c₂' →
      optDigit q lam (a i) c₁ = optDigit q lam (a i) c₁' ∧
        optDigit q lam (a j) c₂ = optDigit q lam (a j) c₂'} :=
    Finite.of_injective (fun s => (⟨s.1, s.2.1⟩ : Fin n)) fun s t h =>
      Subtype.ext (by simpa using congrArg Fin.val h)
  have hcard : Nat.card {j : ℕ // j < n ∧ ¬ ∀ c₁ < R, ∀ c₂ < R, ∀ c₁' < R, ∀ c₂' < R,
      optDigit q lam (a i) c₁ + optDigit q lam (a j) c₂ =
        optDigit q lam (a i) c₁' + optDigit q lam (a j) c₂' →
      optDigit q lam (a i) c₁ = optDigit q lam (a i) c₁' ∧
        optDigit q lam (a j) c₂ = optDigit q lam (a j) c₂'} ≤ (2 * R) ^ 2 := by
    refine le_trans (Nat.card_le_card_of_injective
      (fun s => (⟨(a i : ZMod q) * ((a s.1 : ZMod q))⁻¹, ?_⟩ : ratioSet q R)) ?_)
      (le_trans (by simp) (card_ratioSet q R))
    · by_contra hnot
      obtain ⟨j, hj, hbad⟩ := s
      apply hbad
      intro c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h
      obtain ⟨e1, e2⟩ := option_pair_decode q hlam (hunit j hj) hR hnot hc₁ hc₁' hc₂ hc₂' h
      rw [e1, e2]
      exact ⟨rfl, rfl⟩
    · intro s t hst
      have h1 : (a i : ZMod q) * ((a s.1 : ZMod q))⁻¹ = (a i : ZMod q) * ((a t.1 : ZMod q))⁻¹ :=
        congrArg Subtype.val hst
      have hs := hunit s.1 s.2.1
      have ht := hunit t.1 t.2.1
      have hi' := hunit i hi
      have h2 : (a s.1 : ZMod q) = (a t.1 : ZMod q) := by
        have := mul_left_cancel₀ hi' h1
        exact inv_injective this
      exact Subtype.ext (hinj _ s.2.1 _ t.2.1 h2)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hn']
  exact_mod_cast hcard

/-- **Options of two coprime steps decode** when no integer carries occur: if `a`, `a'` are coprime,
`R ≤ a`, `R ≤ a'` and `(a + a') R < q`, a digit of each option is determined by the sum. -/
theorem option_pair_decode_coprime (q : ℕ) [hq : Fact q.Prime] {lam : ZMod q} (hlam : lam ≠ 0)
    {a a' R : ℕ} (hco : Nat.Coprime a a') (ha : R ≤ a) (ha' : R ≤ a') (hq' : (a + a') * R < q)
    {x x' y y' : ℕ} (hx : x < R) (hx' : x' < R) (hy : y < R) (hy' : y' < R)
    (h : optDigit q lam a x + optDigit q lam a' y = optDigit q lam a x' + optDigit q lam a' y') :
    x = x' ∧ y = y' := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hz : lam * a * (x : ZMod q) + lam * a' * y = lam * a * x' + lam * a' * y' := by
    have := congrArg (fun m : ℕ => (m : ZMod q)) h
    simpa [optDigit] using this
  have key : (((a : ℤ) * ((x : ℤ) - x') - a' * ((y' : ℤ) - y) : ℤ) : ZMod q) = 0 := by
    have : lam * (((a : ℤ) * ((x : ℤ) - x') - a' * ((y' : ℤ) - y) : ℤ) : ZMod q) = 0 := by
      push_cast
      linear_combination hz
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hlam
    · exact h0
  have hdvd : (q : ℤ) ∣ (a : ℤ) * ((x : ℤ) - x') - a' * ((y' : ℤ) - y) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 key
  have hbound : |(a : ℤ) * ((x : ℤ) - x') - a' * ((y' : ℤ) - y)| < q := by
    have h1 : (a : ℤ) * ((x : ℤ) - x') ≤ a * R := by
      have : (x : ℤ) - x' ≤ R := by omega
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h1' : -((a : ℤ) * R) ≤ (a : ℤ) * ((x : ℤ) - x') := by
      have : -(R : ℤ) ≤ (x : ℤ) - x' := by omega
      nlinarith [(by positivity : (0 : ℤ) ≤ a)]
    have h2 : (a' : ℤ) * ((y' : ℤ) - y) ≤ a' * R := by
      have : (y' : ℤ) - y ≤ R := by omega
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h2' : -((a' : ℤ) * R) ≤ (a' : ℤ) * ((y' : ℤ) - y) := by
      have : -(R : ℤ) ≤ (y' : ℤ) - y := by omega
      nlinarith [(by positivity : (0 : ℤ) ≤ a')]
    have h3 : ((a : ℤ) + a') * R < q := by exact_mod_cast hq'
    rw [abs_lt]
    constructor <;> nlinarith
  have heq := Int.eq_zero_of_abs_lt_dvd hdvd hbound
  have h1 : (a : ℤ) ∣ (a' : ℤ) * ((y' : ℤ) - y) := ⟨(x : ℤ) - x', by linarith⟩
  have hcoZ : IsCoprime (a : ℤ) (a' : ℤ) := Nat.isCoprime_iff_coprime.2 hco
  have h2 : (a : ℤ) ∣ (y' : ℤ) - y := hcoZ.dvd_of_dvd_mul_left h1
  have hy0 : (y' : ℤ) - y = 0 :=
    Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> omega)
  have hapos : (a : ℤ) ≠ 0 := by
    have : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · exfalso
        subst h0
        have : R = 0 := by omega
        omega
      · exact h0
    exact_mod_cast this.ne'
  rw [hy0, mul_zero, sub_zero] at heq
  have hx0 : (x : ℤ) - x' = 0 := by
    rcases mul_eq_zero.1 heq with h0 | h0
    · exact absurd h0 hapos
    · exact h0
  omega

/-- With the options assigned evenly (`a i = A (i % k)` for pairwise coprime steps `A r ≥ R` of
`r < k`), the labels whose options cannot be decoded against those of `i` are those of its own
class: at most `n / k + 1`. -/
theorem option_hinc_assigned (q : ℕ) [hq : Fact q.Prime] {lam : ZMod q} (hlam : lam ≠ 0)
    (R n k : ℕ) (hk : 0 < k) (A : ℕ → ℕ) (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q) :
    ∀ i < n, (Nat.card {j : ℕ // j < n ∧ ¬ ∀ c₁ < R, ∀ c₂ < R, ∀ c₁' < R, ∀ c₂' < R,
      optDigit q lam (A (i % k)) c₁ + optDigit q lam (A (j % k)) c₂ =
        optDigit q lam (A (i % k)) c₁' + optDigit q lam (A (j % k)) c₂' →
      optDigit q lam (A (i % k)) c₁ = optDigit q lam (A (i % k)) c₁' ∧
        optDigit q lam (A (j % k)) c₂ = optDigit q lam (A (j % k)) c₂'} : ℝ) ≤
      ((n / k + 1 : ℕ) : ℝ) := by
  intro i hi
  classical
  rw [card_subtype_lt]
  have hsub : ((range n).filter fun j => ¬ ∀ c₁ < R, ∀ c₂ < R, ∀ c₁' < R, ∀ c₂' < R,
      optDigit q lam (A (i % k)) c₁ + optDigit q lam (A (j % k)) c₂ =
        optDigit q lam (A (i % k)) c₁' + optDigit q lam (A (j % k)) c₂' →
      optDigit q lam (A (i % k)) c₁ = optDigit q lam (A (i % k)) c₁' ∧
        optDigit q lam (A (j % k)) c₂ = optDigit q lam (A (j % k)) c₂') ⊆
      (range n).filter fun j => j % k = i % k := by
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    by_contra hne
    apply hj.2
    intro c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h
    have hi' : i % k < k := Nat.mod_lt _ hk
    have hj' : j % k < k := Nat.mod_lt _ hk
    obtain ⟨e1, e2⟩ := option_pair_decode_coprime q hlam (hco _ hi' _ hj' (Ne.symm hne))
      (hAR _ hi') (hAR _ hj') (hAq _ hi' _ hj') hc₁ hc₁' hc₂ hc₂' h
    rw [e1, e2]
    exact ⟨rfl, rfl⟩
  exact_mod_cast le_trans (card_le_card hsub) (card_assigned_le n k (i % k))

end CillerueloQuasiSidon
