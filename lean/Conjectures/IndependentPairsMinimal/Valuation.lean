import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exponent of two modulo `k`

The sequence `theta k n = v(n) mod k`, where `v(n)` is the exponent of `2` in `n` and `v(0) = 0`.
Its restrictions to translates of a set of `m` integers take at most `k * m ^ 2` values
(`theta_pattern`, part 3 of Lemma 2 of the written proof). This gives the count
`card_le_of_all_patterns` that is used in part 2 of the theorem.
-/

namespace IndependentPairsMinimal

/-- The exponent of `2` in the integer `n`, modulo `k`. The value at `0` is `0`. -/
def theta (k : ℕ) (n : ℤ) : ZMod k := (padicValInt 2 n : ZMod k)

lemma two_pow_dvd_iff {j : ℕ} {n : ℤ} (hn : n ≠ 0) : (2 : ℤ) ^ j ∣ n ↔ j ≤ padicValInt 2 n := by
  have := padicValInt_dvd_iff (p := 2) j n
  simpa [hn] using this

lemma padicValInt_eq {j : ℕ} {n : ℤ} (h1 : (2 : ℤ) ^ j ∣ n) (h2 : ¬ (2 : ℤ) ^ (j + 1) ∣ n) :
    padicValInt 2 n = j := by
  have hn : n ≠ 0 := by rintro rfl; exact h2 (dvd_zero _)
  rw [two_pow_dvd_iff hn] at h1 h2
  omega

lemma padicValInt_add {M : ℕ} {p n : ℤ} (hp : (2 : ℤ) ^ M ∣ p) (hn : n ≠ 0)
    (hv : padicValInt 2 n < M) : padicValInt 2 (p + n) = padicValInt 2 n := by
  have h : (2 : ℤ) ^ (padicValInt 2 n + 1) ∣ p := (pow_dvd_pow 2 hv).trans hp
  refine padicValInt_eq (dvd_add ((pow_dvd_pow 2 (Nat.le_succ _)).trans h)
    ((two_pow_dvd_iff hn).2 le_rfl)) fun h' => ?_
  have := (two_pow_dvd_iff hn).1 ((dvd_add_right h).1 h')
  omega

lemma padicValInt_lt {M : ℕ} {n : ℤ} (hn : n ≠ 0) (h : |n| < 2 ^ M) : padicValInt 2 n < M := by
  by_contra hcon
  have h1 := (two_pow_dvd_iff hn).2 (not_lt.1 hcon)
  have h2 := Int.le_of_dvd (abs_pos.2 hn) ((dvd_abs _ _).2 h1)
  omega

/-- Around a position `p ≡ 2 ^ M` modulo `2 ^ (M + 1)` the sequence `theta` looks as it does around
`0`, except that the value at the centre is `M mod k`. -/
lemma theta_near {k M : ℕ} {p : ℤ} (hp : p ≡ 2 ^ M [ZMOD 2 ^ (M + 1)]) :
    theta k p = M ∧ ∀ n : ℤ, n ≠ 0 → |n| < 2 ^ M → theta k (p + n) = theta k n := by
  have hd : (2 : ℤ) ^ (M + 1) ∣ 2 ^ M - p := hp.dvd
  have h1 : (2 : ℤ) ^ M ∣ p := by
    have := (pow_dvd_pow (2 : ℤ) (Nat.le_succ M)).trans hd
    exact (dvd_sub_right dvd_rfl).1 this
  refine ⟨?_, fun n hn hnM => ?_⟩
  · rw [theta, padicValInt_eq h1]
    intro h
    have h2 : (2 : ℤ) ^ (M + 1) ∣ 2 ^ M := (dvd_sub_left h).1 hd
    have := Int.le_of_dvd (by positivity) h2
    rw [pow_succ] at this
    have h3 : (0 : ℤ) < 2 ^ M := by positivity
    omega
  · rw [theta, theta, padicValInt_add h1 hn (padicValInt_lt hn hnM)]

/-- The possible restrictions of translates of `theta`. -/
def pattern (k : ℕ) (n₁ n₂ : ℤ) (r : ZMod k) (n : ℤ) : ZMod k :=
  if n ≠ n₁ ∧ (n₂ = n₁ ∨ padicValInt 2 (n - n₁) < padicValInt 2 (n₂ - n₁)) then
    (padicValInt 2 (n - n₁) : ZMod k)
  else r

/-- Part 3 of Lemma 2 of the written proof: along a finite set `I`, every translate of `theta` is
given by two elements of `I` and one residue. -/
lemma theta_pattern (k : ℕ) {I : Finset ℤ} (hI : I.Nonempty) (q : ℤ) :
    ∃ n₁ ∈ I, ∃ n₂ ∈ I, ∃ r : ZMod k, ∀ n ∈ I, theta k (q + n) = pattern k n₁ n₂ r n := by
  classical
  by_cases h0 : ∃ n₀ ∈ I, q + n₀ = 0
  · obtain ⟨n₀, hn₀, h⟩ := h0
    refine ⟨n₀, hn₀, n₀, hn₀, theta k 0, fun n _ => ?_⟩
    have hq : q = -n₀ := by omega
    by_cases hn : n = n₀
    · subst hn; simp [pattern, h]
    · have e : q + n = n - n₀ := by omega
      simp [pattern, hn, theta, e]
  · push Not at h0
    obtain ⟨n₁, hn₁, hmax⟩ := I.exists_max_image (fun n => padicValInt 2 (q + n)) hI
    set e := padicValInt 2 (q + n₁) with he
    have hdvd : (2 : ℤ) ^ e ∣ q + n₁ := (two_pow_dvd_iff (h0 n₁ hn₁)).2 le_rfl
    have hlow : ∀ n : ℤ, n ≠ n₁ → padicValInt 2 (n - n₁) < e →
        padicValInt 2 (q + n) = padicValInt 2 (n - n₁) := by
      intro n hn hlt
      have := padicValInt_add hdvd (sub_ne_zero.2 hn) hlt
      rwa [show q + n₁ + (n - n₁) = q + n by ring] at this
    have hhigh : ∀ n ∈ I, n ≠ n₁ → e ≤ padicValInt 2 (n - n₁) → padicValInt 2 (q + n) = e := by
      intro n hn hne hle
      refine le_antisymm (hmax n hn) ?_
      rw [← two_pow_dvd_iff (h0 n hn)]
      have := dvd_add hdvd ((two_pow_dvd_iff (sub_ne_zero.2 hne)).2 hle)
      rwa [show q + n₁ + (n - n₁) = q + n by ring] at this
    by_cases hC : (I.filter fun n => n ≠ n₁ ∧ e ≤ padicValInt 2 (n - n₁)).Nonempty
    · obtain ⟨n₂, hn₂, hmin⟩ := Finset.exists_min_image _ (fun n => padicValInt 2 (n - n₁)) hC
      simp only [Finset.mem_filter, and_imp] at hn₂ hmin
      refine ⟨n₁, hn₁, n₂, hn₂.1, e, fun n hn => ?_⟩
      by_cases hne : n = n₁
      · subst hne; simp [pattern, theta, he]
      by_cases hlt : padicValInt 2 (n - n₁) < padicValInt 2 (n₂ - n₁)
      · have h1 : padicValInt 2 (n - n₁) < e := by
          by_contra hcon
          have := hmin n hn hne (not_lt.1 hcon)
          omega
        simp [pattern, theta, hne, hlt, hlow n hne h1]
      · simp [pattern, theta, hlt, hn₂.2.1, hhigh n hn hne (hn₂.2.2.trans (not_lt.1 hlt))]
    · refine ⟨n₁, hn₁, n₁, hn₁, e, fun n hn => ?_⟩
      by_cases hne : n = n₁
      · subst hne; simp [pattern, theta, he]
      have h1 : padicValInt 2 (n - n₁) < e := by
        by_contra hcon
        exact hC ⟨n, Finset.mem_filter.2 ⟨hn, hne, not_lt.1 hcon⟩⟩
      simp [pattern, theta, hne, hlow n hne h1]

/-- If every map on a set of `m` integers avoids some translate of `theta` at every place, then
`k ^ m ≤ k * m ^ 2 * (k - 1) ^ m`. -/
theorem card_le_of_all_patterns {k : ℕ} [NeZero k] {I : Finset ℤ} (hI : I.Nonempty)
    (h : ∀ φ : I → ZMod k, ∃ q : ℤ, ∀ s : I, φ s ≠ theta k (q + s)) :
    k ^ I.card ≤ k * I.card ^ 2 * (k - 1) ^ I.card := by
  classical
  let S : I × I × ZMod k → Finset (I → ZMod k) := fun p =>
    Fintype.piFinset fun s : I => Finset.univ.erase (pattern k p.1 p.2.1 p.2.2 s)
  have hS : ∀ p, (S p).card = (k - 1) ^ I.card := by
    intro p
    simp [S, Fintype.card_piFinset, Finset.card_erase_of_mem, ZMod.card]
  have hcover : (Finset.univ : Finset (I → ZMod k)) ⊆ Finset.univ.biUnion S := by
    intro φ _
    obtain ⟨q, hq⟩ := h φ
    obtain ⟨n₁, h₁, n₂, h₂, r, hr⟩ := theta_pattern k hI q
    refine Finset.mem_biUnion.2 ⟨(⟨n₁, h₁⟩, ⟨n₂, h₂⟩, r), Finset.mem_univ _, ?_⟩
    simp only [S, Fintype.mem_piFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    intro s
    rw [← hr s s.2]
    exact hq s
  have h1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  simp only [hS, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    ZMod.card, Fintype.card_coe, smul_eq_mul] at h1
  calc k ^ I.card ≤ _ := h1
    _ = _ := by ring

end IndependentPairsMinimal
