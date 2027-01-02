import Conjectures.Erdos124Powers.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Colex
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Arithmetic facts about labelled sums of powers

* `cofinite_of_two_mem` — README, "When two is a base": if `2 ∈ D` and `gcd(D) = 1`, then
  `P(D)` contains every sufficiently large integer, at every cutoff `s`.
* `labelSums_two`, `labelSums_dvd_of_powers_of_two` — `two-parts.md`: powers of two from
  exponent `s` give exactly the multiples of `2^s`, and a part made of powers of two gives no
  other residue.
* `single_base_sigma` — `two-parts.md`: if all bases are powers `g^k` (`k ≥ 1`) of one integer
  `g ≥ 2` and `σ ≥ 1`, then `g = 2` and `2 ∈ D`.
* `not_banachNull_of_gcd_ne_one` — failure of `gcd(D) = 1` leaves an omitted residue class.
-/

namespace Erdos124Powers

open Finset

/-! ## Binary expansions at cutoff `s` -/

/-- Every multiple of `2^s` is a sum of distinct powers `2^j` with `j ≥ s`. -/
lemma mul_two_pow_eq_sum (s q : ℕ) :
    ∑ b ∈ q.bitIndices.toFinset, 2 ^ (s + b) = 2 ^ s * q := by
  simp_rw [pow_add]
  rw [← mul_sum, sum_toFinset_bitIndices_two_pow]

/-- The labels `(2, s + b)` for the binary digits `b` of `q`. -/
def binLabels (s q : ℕ) : Finset (ℕ × ℕ) := q.bitIndices.toFinset.image fun b => (2, s + b)

lemma sum_binLabels (s q : ℕ) : ∑ p ∈ binLabels s q, p.1 ^ p.2 = 2 ^ s * q := by
  rw [binLabels, sum_image (fun b _ b' _ h => by simpa using h)]
  exact mul_two_pow_eq_sum s q

lemma binLabels_label {D : Finset ℕ} {s q : ℕ} (h2 : 2 ∈ D) : IsLabelSet D s (binLabels s q) := by
  intro p hp
  obtain ⟨b, _, rfl⟩ := mem_image.1 hp
  exact ⟨h2, by simp⟩

/-- Powers of `2` with exponent at least `s` give exactly the multiples of `2^s`. -/
theorem labelSums_two (s : ℕ) : labelSums {2} s = {n | 2 ^ s ∣ n} := by
  ext n
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine dvd_sum fun p hp => ?_
    obtain ⟨h1, h2⟩ := hF p hp
    rw [mem_singleton.1 h1]
    exact pow_dvd_pow 2 h2
  · rintro ⟨q, rfl⟩
    exact ⟨binLabels s q, binLabels_label (mem_singleton_self 2), sum_binLabels s q⟩

/-- If every base is a power `2^k` with `k ≥ 1`, all labelled sums are multiples of `2^s`. -/
theorem labelSums_dvd_of_powers_of_two (D : Finset ℕ) (s : ℕ)
    (hD : ∀ d ∈ D, ∃ k, 1 ≤ k ∧ d = 2 ^ k) : labelSums D s ⊆ {n | 2 ^ s ∣ n} := by
  rintro n ⟨F, hF, rfl⟩
  refine dvd_sum fun p hp => ?_
  obtain ⟨h1, h2⟩ := hF p hp
  obtain ⟨k, hk, hd⟩ := hD p.1 h1
  rw [hd, ← pow_mul]
  exact pow_dvd_pow 2 (h2.trans (Nat.le_mul_of_pos_left _ hk))

/-! ## When two is a base -/

lemma two_pow_dvd_odd_pow_sub_one {d : ℤ} (hd : Odd d) :
    ∀ k : ℕ, (2 : ℤ) ^ (k + 1) ∣ d ^ (2 ^ k) - 1 := by
  intro k
  induction k with
  | zero => simpa using hd.sub_odd odd_one |>.two_dvd
  | succ k ih =>
    have h2 : (2 : ℤ) ∣ d ^ (2 ^ k) + 1 := (hd.pow.add_odd odd_one).two_dvd
    have e : d ^ (2 ^ (k + 1)) - 1 = (d ^ (2 ^ k) - 1) * (d ^ (2 ^ k) + 1) := by ring
    rw [e, pow_succ]
    exact mul_dvd_mul ih h2

/-- **When two is a base** (README). If `2 ∈ D` and `gcd(D) = 1`, then every sufficiently large
integer is a sum of distinct labels `d^j`, `d ∈ D`, `j ≥ s`. -/
theorem cofinite_of_two_mem (D : Finset ℕ) (s : ℕ) (h2 : 2 ∈ D) (hg : D.gcd id = 1) :
    ∃ N : ℕ, ∀ n, N ≤ n → n ∈ labelSums D s := by
  -- an odd base
  obtain ⟨d, hdD, hdodd⟩ : ∃ d ∈ D, ¬ 2 ∣ d := by
    by_contra h
    push Not at h
    have : 2 ∣ D.gcd id := dvd_gcd fun b hb => h b hb
    rw [hg] at this
    omega
  have hdodd' : Odd d := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hdodd)
  set M := 2 ^ s with hM
  have : NeZero M := ⟨by positivity⟩
  set e := 2 ^ s with he
  have hd2 : d ≠ 2 := fun h => hdodd (by subst h; exact dvd_refl 2)
  -- `d^e = 1` in `ZMod M`
  have hde : (d : ZMod M) ^ e = 1 := by
    have h := two_pow_dvd_odd_pow_sub_one (d := (d : ℤ)) (by exact_mod_cast hdodd') s
    have h' : ((M : ℕ) : ℤ) ∣ (d : ℤ) ^ e - 1 :=
      (by rw [hM]; exact pow_dvd_pow 2 (Nat.le_succ s) : ((M : ℕ) : ℤ) ∣ 2 ^ (s + 1)).trans h
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 h'
    push_cast at this
    exact sub_eq_zero.1 this
  -- the labels `(d, s + k e)`
  let R : ℕ → ℕ := fun i => ∑ k ∈ range i, d ^ (s + k * e)
  have hR : ∀ i, (R i : ZMod M) = i * (d : ZMod M) ^ s := by
    intro i
    simp only [R]
    push_cast
    rw [sum_congr rfl fun k _ => by rw [pow_add, pow_mul', hde, one_pow, mul_one]]
    simp
  have hRmono : ∀ i j, i ≤ j → R i ≤ R j := fun i j hij =>
    sum_le_sum_of_subset (range_subset_range.2 hij)
  have hcop : Nat.Coprime (d ^ s) M := by
    rw [hM]; exact Nat.Coprime.pow _ _ (Nat.coprime_two_right.2 hdodd')
  refine ⟨R M, fun n hn => ?_⟩
  set i := ((n : ZMod M) * ((d ^ s : ℕ) : ZMod M)⁻¹).val with hi
  have hiM : i < M := ZMod.val_lt _
  have hin : (i : ZMod M) * (d : ZMod M) ^ s = n := by
    have h1 := ZMod.coe_mul_inv_eq_one _ hcop
    rw [hi, ZMod.natCast_zmod_val, show ((d : ZMod M)) ^ s = ((d ^ s : ℕ) : ZMod M) by push_cast; rfl,
      mul_assoc, mul_comm _ ((d ^ s : ℕ) : ZMod M), h1, mul_one]
  have hRn : R i ≤ n := (hRmono i M hiM.le).trans hn
  have hdvd : M ∣ n - R i := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [hRn]
    rw [hR, hin, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  let G : Finset (ℕ × ℕ) := (range i).image fun k => (d, s + k * e)
  have hGsum : ∑ p ∈ G, p.1 ^ p.2 = R i := by
    rw [sum_image]
    intro k₁ _ k₂ _ h
    simp only [Prod.mk.injEq, add_right_inj] at h
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h.2
  have hdisj : Disjoint (binLabels s q) G := by
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨b, _, rfl⟩ := mem_image.1 hp
    obtain ⟨k, _, hk⟩ := mem_image.1 hp'
    simp only [Prod.mk.injEq] at hk
    exact hd2 hk.1
  refine ⟨binLabels s q ∪ G, ?_, ?_⟩
  · intro p hp
    rcases mem_union.1 hp with hp | hp
    · exact binLabels_label h2 p hp
    · obtain ⟨k, _, rfl⟩ := mem_image.1 hp
      exact ⟨hdD, by simp⟩
  · rw [sum_union hdisj, sum_binLabels, hGsum]
    have h' : 2 ^ s * q = n - R i := hq.symm
    omega

/-! ## Bases that are powers of a single integer -/

/-- **A single geometric family** (`two-parts.md`). If every base in `D` is a power `g^k` with
`k ≥ 1` of a fixed `g ≥ 2` and `σ(D) ≥ 1`, then `g = 2` and `2 ∈ D`. -/
theorem single_base_sigma (D : Finset ℕ) (g : ℕ) (hg : 2 ≤ g)
    (hD : ∀ d ∈ D, ∃ k, 1 ≤ k ∧ d = g ^ k) (hσ : 1 ≤ sigma D) : g = 2 ∧ 2 ∈ D := by
  -- exponent set
  set M := D.sup id + 1
  let K := (range M).filter fun k => g ^ k ∈ D
  have hpowinj : Function.Injective (fun k : ℕ => g ^ k) := Nat.pow_right_injective hg
  have hDK : D = (K.filter fun k => 1 ≤ k).image fun k => g ^ k := by
    ext d
    simp only [mem_image, mem_filter, mem_range, K]
    constructor
    · intro hd
      obtain ⟨k, hk, rfl⟩ := hD d hd
      have hle : g ^ k ≤ D.sup id := le_sup (f := id) hd
      have : k < g ^ k := Nat.lt_pow_self (by omega)
      exact ⟨k, ⟨⟨by omega, hd⟩, hk⟩, rfl⟩
    · rintro ⟨k, ⟨⟨_, hk⟩, _⟩, rfl⟩; exact hk
  have hσK : sigma D = ∑ k ∈ K.filter (fun k => 1 ≤ k), 1 / ((g : ℚ) ^ k - 1) := by
    rw [sigma, hDK, sum_image (fun x _ y _ h => hpowinj h)]
    simp
  have hg1 : (1 : ℚ) < g := by exact_mod_cast hg
  have hr0 : (0 : ℚ) ≤ 1 / g := by positivity
  have hr1 : (1 : ℚ) / g < 1 := by rw [div_lt_one (by linarith)]; exact hg1
  have hgeom : ∀ m, ∑ k ∈ (K.filter fun k => m ≤ k), ((1 : ℚ) / g) ^ k ≤
      ((1 : ℚ) / g) ^ m / (1 - 1 / g) := by
    intro m
    calc ∑ k ∈ (K.filter fun k => m ≤ k), ((1 : ℚ) / g) ^ k
        ≤ ∑ k ∈ Ico m M, ((1 : ℚ) / g) ^ k := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [mem_filter, mem_range, K] at hk; simp; omega
          · intros; positivity
      _ ≤ _ := geom_sum_Ico_le_of_lt_one hr0 hr1
  by_cases hg2 : g = 2
  · refine ⟨hg2, ?_⟩
    by_contra h2
    subst hg2
    have hsub : K.filter (fun k => 1 ≤ k) = K.filter (fun k => 2 ≤ k) := by
      ext k
      simp only [mem_filter, mem_range, K]
      constructor
      · rintro ⟨⟨h1, h3⟩, h4⟩
        refine ⟨⟨h1, h3⟩, ?_⟩
        by_contra h5
        have : k = 1 := by omega
        subst this; exact h2 (by simpa using h3)
      · rintro ⟨h, h4⟩; exact ⟨h, by omega⟩
    have hbound : sigma D ≤ 2 / 3 := by
      rw [hσK, hsub]
      calc ∑ k ∈ K.filter (fun k => 2 ≤ k), 1 / (((2 : ℕ) : ℚ) ^ k - 1)
          ≤ ∑ k ∈ K.filter (fun k => 2 ≤ k), (4 / 3 : ℚ) * ((1 : ℚ) / (2 : ℕ)) ^ k := by
            apply sum_le_sum
            intro k hk
            have hk2 : 2 ≤ k := (mem_filter.1 hk).2
            have h4 : (4 : ℚ) ≤ 2 ^ k := by
              have : (2 : ℚ) ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk2
              linarith [show (2 : ℚ) ^ 2 = 4 by norm_num]
            push_cast
            rw [div_pow, one_pow, div_le_iff₀ (by linarith)]
            field_simp
            linarith
        _ = (4 / 3 : ℚ) * ∑ k ∈ K.filter (fun k => 2 ≤ k), ((1 : ℚ) / (2 : ℕ)) ^ k := by
            rw [mul_sum]
        _ ≤ (4 / 3 : ℚ) * (((1 : ℚ) / (2 : ℕ)) ^ 2 / (1 - 1 / (2 : ℕ))) := by
            gcongr; exact hgeom 2
        _ = 2 / 3 := by norm_num
    linarith
  · exfalso
    have hg3 : (3 : ℚ) ≤ g := by exact_mod_cast (by omega : 3 ≤ g)
    have hbound : sigma D ≤ 3 / 4 := by
      rw [hσK]
      calc ∑ k ∈ K.filter (fun k => 1 ≤ k), 1 / ((g : ℚ) ^ k - 1)
          ≤ ∑ k ∈ K.filter (fun k => 1 ≤ k), (3 / 2 : ℚ) * ((1 : ℚ) / g) ^ k := by
            apply sum_le_sum
            intro k hk
            have hk1 : 1 ≤ k := (mem_filter.1 hk).2
            have h3 : (3 : ℚ) ≤ (g : ℚ) ^ k :=
              hg3.trans (by simpa using pow_le_pow_right₀ hg1.le hk1)
            rw [div_pow, one_pow, div_le_iff₀ (by linarith)]
            field_simp
            linarith
        _ = (3 / 2 : ℚ) * ∑ k ∈ K.filter (fun k => 1 ≤ k), ((1 : ℚ) / g) ^ k := by
            rw [mul_sum]
        _ ≤ (3 / 2 : ℚ) * (((1 : ℚ) / g) ^ 1 / (1 - 1 / g)) := by
            gcongr; exact hgeom 1
        _ ≤ 3 / 4 := by
            have e : ((1 : ℚ) / g) ^ 1 / (1 - 1 / g) = 1 / (g - 1) := by
              field_simp
            rw [e, mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
    linarith

end Erdos124Powers
