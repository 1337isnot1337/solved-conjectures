import Conjectures.UnitriangularCliques.Deficiency
import Conjectures.UnitriangularCliques.Asymptotic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The deficiency in odd order

For all sufficiently large odd `q`, the deficiency `δ(q) = q² + 1 - μ(q)` is at least
`q^(9/8) / 32`.
-/

namespace UnitriangularCliques

open Finset

universe u

theorem two_ne_zero_of_odd {F : Type*} [Field F] [Fintype F] (h : Odd (Fintype.card F)) :
    (2 : F) ≠ 0 := by
  intro h2
  have hc : ringChar F = 2 := by
    have h3 := (CharP.cast_eq_zero_iff F (ringChar F) 2).1 (by exact_mod_cast h2)
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ h3 with h1 | h1
    · exact absurd h1 (CharP.ringChar_ne_one)
    · exact h1
  have := FiniteField.even_card_iff_char_two.1 hc
  rw [Nat.odd_iff] at h
  omega

/-- A partial ovoid gives a pairwise nonorthogonal set of nonzero vectors of the same size. -/
theorem exists_vectors (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∃ I : Finset (Fin 4 → F), (I : Set (Fin 4 → F)).Pairwise (fun a b => symp a b ≠ 0) ∧
      (∀ v ∈ I, v ≠ 0) ∧ I.card = ovoidNumber F := by
  obtain ⟨O, hO, hc⟩ := exists_pairMax
    fun p q : Projectivization F (Fin 4 → F) => symp p.rep q.rep ≠ 0
  have hinj : Set.InjOn (fun p : Projectivization F (Fin 4 → F) => p.rep) O := by
    intro p _ p' _ e
    rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep p']
    simp only at e
    simp only [e]
  refine ⟨O.image fun p => p.rep, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 ha)
    obtain ⟨p', hp', rfl⟩ := mem_image.1 (mem_coe.1 hb)
    exact hO hp hp' fun e => hab (by rw [e])
  · intro v hv
    obtain ⟨p, -, rfl⟩ := mem_image.1 hv
    exact p.rep_nonzero
  · rw [card_image_of_injOn hinj]; exact hc

/-- **The superlinear deficiency in odd order**: `δ(q) ≥ q^(9/8) / 32` for all sufficiently large
odd `q`. -/
theorem deficiency_lower_bound : ∃ Q : ℕ, ∀ (F : Type u) [Field F] [Fintype F],
    Odd (Fintype.card F) → Q ≤ Fintype.card F →
    (1 / 32 : ℝ) * (Fintype.card F : ℝ) ^ ((9 : ℝ) / 8) ≤ deficiency F := by
  obtain ⟨Q₁, hQ₁⟩ := core_contradiction.{u}
  refine ⟨max Q₁ (10 ^ 8), fun F _ _ hodd hq => ?_⟩
  classical
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨I, hI, hI0, hIc⟩ := exists_vectors F
  have hn : I.card ≤ Fintype.card F ^ 2 + 1 := by
    rw [hIc, ovoidNumber_eq]; have := chartNumber_le (F := F); omega
  obtain ⟨b, hb⟩ : ∃ b, I.card + b = Fintype.card F ^ 2 + 1 := ⟨Fintype.card F ^ 2 + 1 - I.card, by omega⟩
  have hdef : deficiency F = b := by
    rw [deficiency, ← hIc]
    have : ((I.card + b : ℕ) : ℝ) = ((Fintype.card F ^ 2 + 1 : ℕ) : ℝ) := by rw [hb]
    push_cast at this; linarith
  rw [hdef] at hlt
  -- the eighth root of `Fintype.card F`
  have hq0 : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  set s : ℝ := (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) with hsdef
  have hs0 : 0 ≤ s := Real.rpow_nonneg hq0 _
  have hs8 : s ^ 8 = Fintype.card F := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hq0]; norm_num
  have hs9 : (Fintype.card F : ℝ) ^ ((9 : ℝ) / 8) = s ^ 9 := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hq0]; norm_num
  rw [hs9] at hlt
  have hs10 : 10 ≤ s := by
    refine le_of_not_gt fun h => ?_
    have h1 : s ^ 8 < 10 ^ 8 := pow_lt_pow_left₀ h hs0 (by norm_num)
    have h3 : ((10 ^ 8 : ℕ) : ℝ) ≤ Fintype.card F := by exact_mod_cast (le_max_right _ _).trans hq
    rw [hs8] at h1
    push_cast at h3
    linarith
  set T := ⌊s / 4⌋₊ with hTdef
  have hT1 : (T : ℝ) ≤ s / 4 := Nat.floor_le (by positivity)
  have hT2 : s / 4 < T + 1 := Nat.lt_floor_add_one _
  have hT : (4 * T) ^ 8 ≤ Fintype.card F := by
    have h1 : ((4 * T : ℕ) : ℝ) ^ 8 ≤ s ^ 8 :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 8
    rw [hs8] at h1
    exact_mod_cast h1
  have hB0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hB : (b : ℝ) ≤ s ^ 9 / 32 := by linarith
  have hbt : 8 * (Fintype.card F ^ 2 * b * (2 * Fintype.card F + b)) ≤ (T + 1) ^ 2 * Fintype.card F ^ 4 := by
    have h1 : 8 * ((Fintype.card F : ℝ) ^ 2 * b * (2 * Fintype.card F + b)) ≤ ((T : ℝ) + 1) ^ 2 * (Fintype.card F : ℝ) ^ 4 := by
      rw [← hs8]
      calc 8 * ((s ^ 8) ^ 2 * b * (2 * s ^ 8 + b))
          ≤ 8 * ((s ^ 8) ^ 2 * (s ^ 9 / 32) * (2 * s ^ 8 + s ^ 9 / 32)) := by gcongr
        _ = s ^ 33 / 2 + s ^ 34 / 128 := by ring
        _ ≤ (s / 4) ^ 2 * (s ^ 8) ^ 4 := by
          have h3 : 0 ≤ s ^ 33 := by positivity
          nlinarith
        _ ≤ ((T : ℝ) + 1) ^ 2 * (s ^ 8) ^ 4 := by gcongr
    exact_mod_cast h1
  have hbn : 1600 * b ^ 2 ≤ Fintype.card F ^ 3 := by
    have h1 : 1600 * (b : ℝ) ^ 2 ≤ (Fintype.card F : ℝ) ^ 3 := by
      rw [← hs8]
      calc 1600 * (b : ℝ) ^ 2 ≤ 1600 * (s ^ 9 / 32) ^ 2 := by gcongr
        _ = 1600 / 1024 * s ^ 18 := by ring
        _ ≤ s ^ 6 * s ^ 18 := by
          have h3 : (10 : ℝ) ^ 6 ≤ s ^ 6 := pow_le_pow_left₀ (by norm_num) hs10 6
          have h4 : 0 ≤ s ^ 18 := by positivity
          nlinarith
        _ = (s ^ 8) ^ 3 := by ring
    exact_mod_cast h1
  exact hQ₁ F (two_ne_zero_of_odd hodd) ((le_max_left _ _).trans hq) I T b hI hI0 hb hT hbt hbn

end UnitriangularCliques
