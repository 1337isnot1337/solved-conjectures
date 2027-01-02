import Conjectures.Erdos84CycleSets.Count
import Conjectures.Erdos84CycleSets.Scales

/-!
# Few sets contain certificates, and sets that avoid patterns

The first exceptional class in Section 1 of `POWER.md`, and the count by blocks in Section 3.
-/

set_option linter.style.header false

open Finset Filter

namespace Erdos84CycleSets

/-- At most `2 ^ (n - q + δ q)` subsets of `{1, …, n}` contain a certificate at `q` with at least
`q` elements, for every `δ > 0`, all large `n` and all `q` with `n ^ ε ≤ q ≤ n`. -/
theorem few_certificates {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ q : ℕ,
    (n : ℝ) ^ ε ≤ q → q ≤ n → ∃ 𝒜 : Finset (Finset ℕ),
      (∀ S ⊆ Icc 1 n, ¬ NoCertificate n q (Nat.clog 2 n) (S : Set ℕ) → S ∈ 𝒜) ∧
        (#𝒜 : ℝ) ≤ 2 ^ ((n : ℝ) - q + δ * q) := by
  classical
  filter_upwards [tendsto_clog.eventually_ge_atTop (max 1 ⌈24 / δ⌉₊), eventually_ge_atTop 2,
    eventually_clog_pow_le_rpow ((38 / δ) ^ 2 + 12 / δ + 1) 2 hε] with n hL hn2 hlog
  intro q hq hqn
  set L := Nat.clog 2 n with hLdef
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL2 : 24 / δ ≤ L := Nat.ceil_le.1 ((le_max_right _ _).trans hL)
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  obtain ⟨𝒞, h1, h2⟩ := exists_certificates n q L hL1
  let φ : Set ℕ → Finset ℕ := fun C => (Icc 1 n).filter (· ∈ C)
  refine ⟨(Icc 1 n).powerset.filter fun S => ¬ NoCertificate n q L (S : Set ℕ), fun S hS hc =>
    mem_filter.2 ⟨mem_powerset.2 hS, hc⟩, ?_⟩
  have h3 := card_supersets (U := Icc 1 n) (𝒞 := 𝒞.image φ) (q := q)
    (𝒮 := (Icc 1 n).powerset.filter fun S => ¬ NoCertificate n q L (S : Set ℕ))
    (fun S hS => mem_powerset.1 (mem_filter.1 hS).1) fun S hS => by
      obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
      rw [mem_powerset] at hS1
      unfold NoCertificate at hS2
      push Not at hS2
      obtain ⟨C, hC1, hC2, hC3⟩ := hS2
      have h4 : (φ C : Set ℕ) = C := by
        ext x
        simp only [φ, coe_filter, Set.mem_ofPred_eq]
        exact ⟨fun h => h.2, fun h => ⟨hS1 (hC1 h), h⟩⟩
      refine ⟨φ C, mem_image_of_mem _ (h1 C hC2), ?_, ?_⟩
      · rw [← coe_subset, h4]; exact hC1
      · rw [← Set.ncard_coe_finset, h4]; exact hC3
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hqL : ((38 / δ) ^ 2 + 12 / δ + 1) * (L : ℝ) ^ 2 ≤ q := hlog.trans hq
  have hn1 : n + 1 ≤ 2 ^ (2 * L) := by
    have h5 : n ≤ 2 ^ L := le_two_pow_clog n
    have h6 : 2 ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [← pow_add]; congr 1; ring
    have h7 : 2 ≤ 2 ^ L := by omega
    nlinarith
  have hbits : ∀ e : ℕ, 2 * L * e + 1 ≤ δ * q → ((n + 1) ^ e : ℝ) ≤ 2 ^ (δ * q) / 2 := by
    intro e he
    rw [le_div_iff₀ (by norm_num)]
    have h5 : (n + 1) ^ e * 2 ≤ 2 ^ (2 * L * e + 1) := by
      rw [pow_succ, pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn1 _)
    calc ((n + 1) ^ e * 2 : ℝ) ≤ (2 : ℝ) ^ (2 * L * e + 1 : ℕ) := by exact_mod_cast h5
      _ = 2 ^ ((2 * L * e + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact he)
  have hLL : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hLq : 12 * (L : ℝ) ≤ δ * q := by
    have h5 : 12 / δ * (L : ℝ) ≤ q := by
      refine le_trans ?_ hqL
      have h6 : 12 / δ * (L : ℝ) ≤ 12 / δ * (L : ℝ) ^ 2 := by gcongr
      have h7 : 0 ≤ ((38 / δ) ^ 2 + 1) * (L : ℝ) ^ 2 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left h5 hδ.le
    calc 12 * (L : ℝ) = δ * (12 / δ * L) := by field_simp
      _ ≤ _ := this
  have hcard : ((#(𝒞.image φ) : ℕ) : ℝ) ≤ 2 ^ (δ * q) := by
    have h5 : ((#(𝒞.image φ) : ℕ) : ℝ) ≤
        ((n + 1) ^ (3 * (q / L ^ 2) + 1) + (n + 1) ^ (2 * ⌈3 * √(q : ℝ)⌉₊ + 1) : ℝ) := by
      exact_mod_cast card_image_le.trans h2
    have e1 := hbits (3 * (q / L ^ 2) + 1) (by
      have h6 : ((q / L ^ 2 : ℕ) : ℝ) ≤ q / (L : ℝ) ^ 2 := by exact_mod_cast Nat.cast_div_le
      have h7 : L * (q / (L : ℝ) ^ 2) = q / L := by field_simp
      have h8 : (q : ℝ) / L ≤ δ * q / 24 := by
        rw [div_le_iff₀ (by linarith)]
        have h9 := mul_le_mul_of_nonneg_left hL2 hδ.le
        have h10 : δ * (24 / δ) = 24 := by field_simp
        nlinarith
      have h9 := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ L)
      push_cast
      nlinarith)
    have e2 := hbits (2 * ⌈3 * √(q : ℝ)⌉₊ + 1) (by
      set y := √(q : ℝ) with hy
      have hy2 : y ^ 2 = q := Real.sq_sqrt hq0
      have hy0 : 0 ≤ y := Real.sqrt_nonneg _
      have hc : (⌈3 * y⌉₊ : ℝ) ≤ 3 * y + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hyl : 38 / δ * L ≤ y := by
        refine Real.le_sqrt_of_sq_le (le_trans ?_ hqL)
        have h7 : 0 ≤ (12 / δ + 1) * (L : ℝ) ^ 2 := by positivity
        nlinarith
      have hyl' : 38 * L ≤ δ * y := by
        have := mul_le_mul_of_nonneg_left hyl hδ.le
        calc 38 * (L : ℝ) = δ * (38 / δ * L) := by field_simp
          _ ≤ _ := this
      have hy1 : 1 ≤ y := by
        refine Real.one_le_sqrt.2 (le_trans ?_ hqL)
        have h7 : 0 ≤ ((38 / δ) ^ 2 + 12 / δ) * (L : ℝ) ^ 2 := by positivity
        nlinarith
      have hLy : 1 ≤ L * y := one_le_mul_of_one_le_of_one_le hL1' hy1
      have hLy' : (L : ℝ) ≤ L * y := le_mul_of_one_le_right (by linarith) hy1
      have h8 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ L)
      have h9 := mul_le_mul_of_nonneg_right hyl' hy0
      push_cast
      nlinarith)
    linarith
  have h6 : ((#((Icc 1 n).powerset.filter fun S : Finset ℕ => ¬ NoCertificate n q L (S : Set ℕ)) : ℕ) : ℝ) ≤
      (#(𝒞.image φ) : ℝ) * 2 ^ (n - q) := by
    have := h3
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact_mod_cast this
  calc _ ≤ (#(𝒞.image φ) : ℝ) * 2 ^ (n - q) := h6
    _ ≤ 2 ^ (δ * q) * 2 ^ ((n : ℝ) - q) := by
        rw [← Nat.cast_sub hqn, Real.rpow_natCast]; gcongr
    _ = 2 ^ ((n : ℝ) - q + δ * q) := by rw [← Real.rpow_add (by norm_num), add_comm]

/-- The count by blocks of length `w`. In every block whose first position is outside `R`, one
pattern is forbidden: the empty one if the first position is in `S₀`, and otherwise the one
consisting of the first position alone. -/
lemma card_blocks {n w : ℕ} (hw : 1 ≤ w) (S₀ R : Finset ℕ) :
    (#((Icc 1 n).powerset.filter fun S => ∀ i < n / w, i * w + 1 ∉ R →
        (i * w + 1 ∈ S₀ → (S ∩ Icc (i * w + 1) (i * w + w)).Nonempty) ∧
        (i * w + 1 ∉ S₀ → S ∩ Icc (i * w + 1) (i * w + w) ≠ {i * w + 1})) : ℝ) ≤
      2 ^ ((n : ℝ) - ((n / w : ℕ) - #R) / 2 ^ w) := by
  classical
  set I := (range (n / w)).filter fun i => i * w + 1 ∉ R with hI
  have hIc : n / w ≤ #I + #R := by
    have h1 : #((range (n / w)).filter fun i => ¬ i * w + 1 ∉ R) ≤ #R := by
      refine card_le_card_of_injOn (fun i => i * w + 1) (fun i hi => ?_) fun i _ j _ hij => ?_
      · exact not_not.1 (mem_filter.1 hi).2
      · exact Nat.eq_of_mul_eq_mul_right hw (Nat.succ_injective hij)
    have h2 : #I + #((range (n / w)).filter fun i => ¬ i * w + 1 ∉ R) = n / w := by
      rw [hI]
      convert card_filter_add_card_filter_not (s := range (n / w)) fun i => i * w + 1 ∉ R
      rw [card_range]
    omega
  have hmain := card_avoiding I (fun i => Icc (i * w + 1) (i * w + w))
    (fun i => if i * w + 1 ∈ S₀ then ∅ else {i * w + 1}) (w := w) (fun i _ => by
      split_ifs
      · exact empty_subset _
      · rw [singleton_subset_iff, mem_Icc]; omega) (fun i _ => by rw [Nat.card_Icc]; omega)
    (fun i _ j _ hij => disjoint_left.2 fun x hx hy => by
      rw [mem_Icc] at hx hy
      rcases lt_or_gt_of_ne hij with h | h
      · have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this; omega
      · have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this; omega) (Icc 1 n) (fun i hi x hx => by
      have h1 := mem_range.1 (mem_filter.1 hi).1
      have h2 := Nat.mul_le_mul_right w (Nat.succ_le_of_lt h1)
      have h3 := Nat.div_mul_le_self n w
      rw [Nat.succ_mul] at h2
      rw [mem_Icc] at hx ⊢
      omega)
  set 𝒬 := (Icc 1 n).powerset.filter fun S => ∀ i ∈ I, S ∩ Icc (i * w + 1) (i * w + w) ≠
    if i * w + 1 ∈ S₀ then ∅ else {i * w + 1} with h𝒬
  have hsub : ((Icc 1 n).powerset.filter fun S => ∀ i < n / w, i * w + 1 ∉ R →
      (i * w + 1 ∈ S₀ → (S ∩ Icc (i * w + 1) (i * w + w)).Nonempty) ∧
      (i * w + 1 ∉ S₀ → S ∩ Icc (i * w + 1) (i * w + w) ≠ {i * w + 1})) ⊆ 𝒬 := by
    intro S hS
    obtain ⟨h1, h2⟩ := mem_filter.1 hS
    refine mem_filter.2 ⟨h1, fun i hi => ?_⟩
    obtain ⟨h3, h4⟩ := mem_filter.1 hi
    have h5 := h2 i (mem_range.1 h3) h4
    split_ifs with h6
    · exact (h5.1 h6).ne_empty
    · exact h5.2 h6
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hmain
  have hP : (0 : ℝ) < 2 ^ w := by positivity
  have h1 : (#𝒬 : ℝ) ≤ 2 ^ n * (1 - 1 / 2 ^ w) ^ #I := by
    have h2 : (#𝒬 : ℝ) * (2 ^ w) ^ #I ≤ 2 ^ n * (2 ^ w - 1) ^ #I := by
      have h3 : ((#𝒬 * 2 ^ (w * #I) : ℕ) : ℝ) ≤ ((2 ^ n * (2 ^ w - 1) ^ #I : ℕ) : ℝ) := by
        exact_mod_cast hmain
      push_cast [Nat.one_le_two_pow] at h3
      rwa [pow_mul] at h3
    have h3 : (1 - 1 / 2 ^ w : ℝ) = (2 ^ w - 1) / 2 ^ w := by field_simp
    rw [h3, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact h2
  have h2 : (1 - 1 / 2 ^ w : ℝ) ≤ 2 ^ (-(1 / 2 ^ w) : ℝ) := by
    have h3 := Real.add_one_le_exp (-(1 / 2 ^ w) : ℝ)
    have h4 : Real.exp (-(1 / 2 ^ w) : ℝ) ≤ 2 ^ (-(1 / 2 ^ w) : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 ?_
      have h5 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
      have h6 : (0 : ℝ) < 1 / 2 ^ w := by positivity
      nlinarith
    linarith
  have h3 : (0 : ℝ) ≤ 1 - 1 / 2 ^ w := by
    rw [sub_nonneg, div_le_one hP]; exact one_le_pow₀ (by norm_num)
  calc _ ≤ (#𝒬 : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ 2 ^ n * (1 - 1 / 2 ^ w) ^ #I := h1
    _ ≤ 2 ^ n * (2 ^ (-(1 / 2 ^ w) : ℝ)) ^ #I := by gcongr
    _ = 2 ^ ((n : ℝ) - #I / 2 ^ w) := by
        rw [← Real.rpow_natCast 2 n, ← Real.rpow_natCast _ #I, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; ring
    _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_sub_left ?_ _)
        have : ((n / w : ℕ) : ℝ) ≤ #I + #R := by exact_mod_cast hIc
        gcongr
        linarith

end Erdos84CycleSets
