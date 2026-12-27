-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeThirdLargestTerminalAvoidance.Proof_explicit_leading_term.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 and Claude Opus 5.5 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeThirdLargestTerminalAvoidance

open Prove2MeThirdLargestTerminalAvoidance

open scoped BigOperators

namespace Prove2MeThirdLargestTerminalAvoidance.Proof_explicit_leading_term

def extF {n : ℕ} (v : Fin (n+1)) (σ : Equiv.Perm (Fin n)) : Fin (n+1) → Fin (n+1) :=
  fun i => Fin.lastCases v (fun j => v.succAbove (σ j)) i

theorem extF_inj {n : ℕ} (v : Fin (n+1)) (σ : Equiv.Perm (Fin n)) : Function.Injective (extF v σ) := by
  intro a b h
  unfold extF at h
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rfl
    | cast j =>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact absurd h.symm (Fin.succAbove_ne _ _)
  | cast i =>
    induction b using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact absurd h (Fin.succAbove_ne _ _)
    | cast j =>
      simp only [Fin.lastCases_castSucc] at h
      have := σ.injective (Fin.succAbove_right_injective h)
      rw [this]

noncomputable def extP {n : ℕ} (v : Fin (n+1)) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (extF v σ) ((Finite.injective_iff_bijective).mp (extF_inj v σ))

theorem extP_castSucc {n : ℕ} (v : Fin (n+1)) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    extP v σ j.castSucc = v.succAbove (σ j) := by
  simp [extP, extF]

theorem extP_last {n : ℕ} (v : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    extP v σ (Fin.last n) = v := by
  simp [extP, extF]

theorem extP_inj {n : ℕ} : Function.Injective (fun x : Fin (n+1) × Equiv.Perm (Fin n) => extP x.1 x.2) := by
  rintro ⟨v, σ⟩ ⟨w, τ⟩ h
  simp only at h
  have hv : v = w := by
    have := congrArg (fun p => p (Fin.last n)) h
    simpa [extP_last] using this
  subst hv
  have : σ = τ := by
    ext j
    have := congrArg (fun p => p j.castSucc) h
    simp only [extP_castSucc] at this
    rw [Fin.succAbove_right_injective this]
  rw [this]

theorem extP_allowed {n : ℕ} (v : Fin (n+1)) (σ : Equiv.Perm (Fin n))
    (hσ : ¬ ∃ pos : Fin (3+1) ↪o Fin n, StrictMono (fun i => σ (pos i))) :
    Allowed (extP v σ) 4 3 := by
  intro pos hmono
  exfalso
  apply hσ
  have hlt : ∀ i : Fin 4, (pos i.castSucc).val < n := by
    intro i
    have h1 : pos i.castSucc < pos (Fin.last 4) := pos.strictMono (Fin.castSucc_lt_last i)
    have h2 := (pos (Fin.last 4)).isLt
    have : (pos i.castSucc).val < (pos (Fin.last 4)).val := h1
    omega
  let q : Fin 4 → Fin n := fun i => ⟨(pos i.castSucc).val, hlt i⟩
  have hq : ∀ i, (q i).castSucc = pos i.castSucc := fun i => Fin.ext rfl
  have qmono : StrictMono q := by
    intro a b hab
    have : pos a.castSucc < pos b.castSucc := pos.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hab)
    exact this
  refine ⟨OrderEmbedding.ofStrictMono q qmono, ?_⟩
  intro a b hab
  have h := hmono hab
  simp only [← hq, extP_castSucc] at h
  exact (Fin.strictMono_succAbove v).lt_iff_lt.mp h

/-- Lower bound: (n+1) f_n ≤ a_{n+1}. -/
theorem lower_count (n : ℕ) : (n+1) * increasingAvoidance n 3 ≤ avoidanceCount (n+1) 4 3 := by
  classical
  unfold increasingAvoidance avoidanceCount
  have h := Finset.card_le_card_of_injOn (fun x : Fin (n+1) × Equiv.Perm (Fin n) => extP x.1 x.2)
    (s := (Finset.univ : Finset (Fin (n+1))) ×ˢ (Finset.univ.filter (fun p : Perm n =>
      ¬ ∃ pos : Fin (3+1) ↪o Fin n, StrictMono (fun i => p (pos i)))))
    (t := Finset.univ.filter (fun p : Perm (n+1) => Allowed p 4 3))
    (by
      intro x hx
      have hx' := (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      exact extP_allowed x.1 x.2 hx')
    (extP_inj.injOn)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
  convert h

theorem ne_last_val {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (j : Fin n) :
    p j.castSucc ≠ p (Fin.last n) := fun h => (Fin.castSucc_lt_last j).ne (p.injective h)

noncomputable def stdG {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (j : Fin n) : Fin n :=
  Classical.choose (Fin.exists_succAbove_eq (ne_last_val p j))

theorem stdG_spec {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (j : Fin n) :
    (p (Fin.last n)).succAbove (stdG p j) = p j.castSucc :=
  Classical.choose_spec (Fin.exists_succAbove_eq (ne_last_val p j))

theorem stdG_inj {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : Function.Injective (stdG p) := by
  intro a b h
  have := congrArg (p (Fin.last n)).succAbove h
  rw [stdG_spec, stdG_spec] at this
  exact Fin.castSucc_injective _ (p.injective this)

noncomputable def stdP {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (stdG p) ((Finite.injective_iff_bijective).mp (stdG_inj p))

theorem extP_stdP {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : extP (p (Fin.last n)) (stdP p) = p := by
  ext i
  induction i using Fin.lastCases with
  | last => rw [extP_last]
  | cast j =>
    rw [extP_castSucc]
    simp only [stdP, Equiv.ofBijective_apply]
    rw [stdG_spec]

theorem stdP_avoid {n : ℕ} (p : Equiv.Perm (Fin (n+1)))
    (h : ¬ ∃ pos : Fin 4 ↪o Fin n, StrictMono (fun i => p (pos i).castSucc)) :
    ¬ ∃ pos : Fin (3+1) ↪o Fin n, StrictMono (fun i => stdP p (pos i)) := by
  rintro ⟨pos, hpos⟩
  apply h
  refine ⟨pos, ?_⟩
  intro a b hab
  have := (Fin.strictMono_succAbove (p (Fin.last n))) (hpos hab)
  simp only [stdP, Equiv.ofBijective_apply, stdG_spec] at this
  exact this

/-- Allowed perms of length n+1 whose first n entries contain 1234 (tails of length ≥ 2). -/
noncomputable def badCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Perm (n+1) => Allowed p 4 3 ∧
    ∃ pos : Fin 4 ↪o Fin n, StrictMono (fun i => p (pos i).castSucc))).card

theorem upper_decomp (n : ℕ) :
    avoidanceCount (n+1) 4 3 ≤ (n+1) * increasingAvoidance n 3 + badCount n := by
  classical
  unfold avoidanceCount increasingAvoidance badCount
  set S := (Finset.univ : Finset (Fin (n+1))) ×ˢ (Finset.univ.filter (fun p : Perm n =>
      ¬ ∃ pos : Fin (3+1) ↪o Fin n, StrictMono (fun i => p (pos i))))
  have hsub : Finset.univ.filter (fun p : Perm (n+1) => Allowed p 4 3) ⊆
      S.image (fun x => extP x.1 x.2) ∪ Finset.univ.filter (fun p : Perm (n+1) => Allowed p 4 3 ∧
        ∃ pos : Fin 4 ↪o Fin n, StrictMono (fun i => p (pos i).castSucc)) := by
    intro p hp
    have hA := (Finset.mem_filter.mp hp).2
    by_cases hb : ∃ pos : Fin 4 ↪o Fin n, StrictMono (fun i => p (pos i).castSucc)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hb⟩)
    · apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨(p (Fin.last n), stdP p), ?_, extP_stdP p⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, stdP_avoid p hb⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (S.image (fun x => extP x.1 x.2)) (Finset.univ.filter (fun p : Perm (n+1) => Allowed p 4 3 ∧
        ∃ pos : Fin 4 ↪o Fin n, StrictMono (fun i => p (pos i).castSucc)))
  have h3 := Finset.card_image_le (s := S) (f := fun x => extP x.1 x.2)
  have h4 : S.card = (n+1) * (Finset.univ.filter (fun p : Perm n =>
      ¬ ∃ pos : Fin (3+1) ↪o Fin n, StrictMono (fun i => p (pos i)))).card := by
    simp [S, Finset.card_product]
  have h5 := le_trans h1 (le_trans h2 (Nat.add_le_add_right h3 _))
  rw [h4] at h5
  convert h5 using 2

theorem poly_geom_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ S : ℝ, ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k:ℝ)+1)^4 * x^k ≤ S := by
  have hs1 : Summable (fun k : ℕ => (k:ℝ)^4 * x^k) :=
    summable_pow_mul_geometric_of_norm_lt_one 4 (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)
  have hs2 : Summable (fun k : ℕ => x^k) := summable_geometric_of_lt_one hx0 hx1
  have hs : Summable (fun k : ℕ => 16 * ((k:ℝ)^4 * x^k) + x^k) := (hs1.mul_left 16).add hs2
  refine ⟨∑' k : ℕ, (16 * ((k:ℝ)^4 * x^k) + x^k), fun N => ?_⟩
  calc ∑ k ∈ Finset.range N, ((k:ℝ)+1)^4 * x^k
      ≤ ∑ k ∈ Finset.range N, (16 * ((k:ℝ)^4 * x^k) + x^k) := by
        apply Finset.sum_le_sum
        intro k _
        have hxk : 0 ≤ x^k := pow_nonneg hx0 k
        have : ((k:ℝ)+1)^4 ≤ 16 * (k:ℝ)^4 + 1 := by
          rcases Nat.eq_zero_or_pos k with h | h
          · subst h; norm_num
          · have hk : (1:ℝ) ≤ k := by exact_mod_cast h
            have h2 : (k:ℝ) + 1 ≤ 2 * k := by linarith
            have : ((k:ℝ)+1)^4 ≤ (2 * k)^4 := pow_le_pow_left₀ (by positivity) h2 4
            nlinarith
        nlinarith
    _ ≤ _ := hs.sum_le_tsum _ (fun k _ => by positivity)

/-- Convolution of 9^m (m+1)^-4 with a geometric sequence of ratio ρ < 9 is O(9^n (n+1)^-4). -/
theorem conv_bound (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < 9) :
    ∃ K : ℝ, ∀ n : ℕ, ∑ m ∈ Finset.range n, (9:ℝ)^m / ((m:ℝ)+1)^4 * ρ^(n-m)
      ≤ K * ((9:ℝ)^n / ((n:ℝ)+1)^4) := by
  obtain ⟨S, hS⟩ := poly_geom_bound (ρ/9) (by positivity) (by rw [div_lt_one (by norm_num)]; exact hρ)
  refine ⟨S, fun n => ?_⟩
  have key : ∀ m ∈ Finset.range (n+1), (9:ℝ)^m / ((m:ℝ)+1)^4 * ρ^(n-m) ≤
      (9:ℝ)^n / ((n:ℝ)+1)^4 * ((((n-m:ℕ):ℝ)+1)^4 * (ρ/9)^(n-m)) := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hcast : ((n-m:ℕ):ℝ) = (n:ℝ) - m := by rw [Nat.cast_sub hmn]
    rw [hcast, div_pow, show (9:ℝ)^n = 9^m * 9^(n-m) by rw [← pow_add]; congr 1; omega]
    have hineq : ((n:ℝ)+1) ≤ ((n:ℝ) - m + 1) * ((m:ℝ)+1) := by
      have : (m:ℝ) ≤ n := by exact_mod_cast hmn
      nlinarith
    have hineq4 : ((n:ℝ)+1)^4 ≤ ((n:ℝ) - m + 1)^4 * ((m:ℝ)+1)^4 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hineq 4
    have e : (9:ℝ) ^ m * 9 ^ (n - m) / (↑n + 1) ^ 4 * (((n:ℝ) - ↑m + 1) ^ 4 * (ρ ^ (n - m) / 9 ^ (n - m)))
        = 9^m * ρ^(n-m) * ((n:ℝ) - ↑m + 1) ^ 4 / (↑n + 1) ^ 4 := by
      field_simp
    rw [e, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hρk : 0 ≤ ρ^(n-m) := pow_nonneg hρ0 _
    have h9m : (0:ℝ) < 9^m := by positivity
    have := mul_le_mul_of_nonneg_left hineq4 (mul_nonneg h9m.le hρk)
    nlinarith
  calc ∑ m ∈ Finset.range n, (9:ℝ)^m / ((m:ℝ)+1)^4 * ρ^(n-m)
      ≤ ∑ m ∈ Finset.range (n+1), (9:ℝ)^m / ((m:ℝ)+1)^4 * ρ^(n-m) := by
        rw [Finset.sum_range_succ]; have : 0 ≤ (9:ℝ)^n / ((n:ℝ)+1)^4 * ρ^(n-n) := by positivity
        linarith
    _ ≤ ∑ m ∈ Finset.range (n+1), (9:ℝ)^n / ((n:ℝ)+1)^4 * ((((n-m:ℕ):ℝ)+1)^4 * (ρ/9)^(n-m)) :=
        Finset.sum_le_sum key
    _ = (9:ℝ)^n / ((n:ℝ)+1)^4 * ∑ k ∈ Finset.range (n+1), (((k:ℕ):ℝ)+1)^4 * (ρ/9)^k := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_range_reflect (fun k => (((k:ℕ):ℝ)+1)^4 * (ρ/9)^k) (n+1)
    _ ≤ (9:ℝ)^n / ((n:ℝ)+1)^4 * S := by
        apply mul_le_mul_of_nonneg_left (hS _) (by positivity)
    _ = S * ((9:ℝ)^n / ((n:ℝ)+1)^4) := by ring

/-- the 1234-avoiding permutations of length m -/
noncomputable def avS (m : ℕ) : Finset (Perm m) := by
  classical
  exact Finset.univ.filter (fun σ : Perm m =>
      ¬ ∃ pos : Fin (3+1) ↪o Fin m, StrictMono (fun i => σ (pos i)))

theorem avS_card (m : ℕ) : (avS m).card = increasingAvoidance m 3 := rfl

/-- no increasing triple of σ has all its values in [a, a+g) -/
def noTri {m : ℕ} (σ : Perm m) (a g : ℕ) : Prop :=
  ¬ ∃ i j k : Fin m, i < j ∧ j < k ∧ σ i < σ j ∧ σ j < σ k ∧ a ≤ (σ i : ℕ) ∧ (σ k : ℕ) < a + g

noncomputable def ntCount (m a g : ℕ) : ℕ := by
  classical
  exact ((avS m).filter (fun σ => noTri σ a g)).card

abbrev MM := (ℕ × ℕ × ℕ) →₀ ℝ
noncomputable def ee (a b c : ℕ) : MM := Finsupp.single (a,b,c) 1
noncomputable def upv : ℕ × ℕ × ℕ → MM
  | (a,b,c) => ee (a+1) b c + (match a with | 0 => 0 | a+1 => ee a (b+1) c) + (match b with | 0 => 0 | b+1 => ee a b (c+1))
noncomputable def up2v : ℕ × ℕ × ℕ → MM
  | (a,b,c) => ee (a+1) b c + (match a with | 0 => 0 | a+1 => ee a (b+1) c)
noncomputable def dnv : ℕ × ℕ × ℕ → MM
  | (a,b,c) => (match a with | 0 => 0 | a+1 => ee a b c) + (match b with | 0 => 0 | b+1 => ee (a+1) b c) + (match c with | 0 => 0 | c+1 => ee a (b+1) c)
noncomputable def pi2v : ℕ × ℕ × ℕ → MM
  | (a,b,c) => match c with | 0 => ee a b 0 | _+1 => 0
noncomputable def pi1v : ℕ × ℕ × ℕ → MM
  | (a,b,c) => match b, c with | 0, 0 => ee a 0 0 | _, _ => 0
noncomputable def UU : MM →ₗ[ℝ] MM := Finsupp.linearCombination ℝ upv
noncomputable def U2 : MM →ₗ[ℝ] MM := Finsupp.linearCombination ℝ up2v
noncomputable def DD : MM →ₗ[ℝ] MM := Finsupp.linearCombination ℝ dnv
noncomputable def P2 : MM →ₗ[ℝ] MM := Finsupp.linearCombination ℝ pi2v
noncomputable def P1 : MM →ₗ[ℝ] MM := Finsupp.linearCombination ℝ pi1v
noncomputable def BB : MM →ₗ[ℝ] MM →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun c => Finsupp.lapply c)
theorem UU_ee (a b c : ℕ) : UU (ee a b c) = upv (a,b,c) := by simp [UU, ee]
theorem U2_ee (a b c : ℕ) : U2 (ee a b c) = up2v (a,b,c) := by simp [U2, ee]
theorem DD_ee (a b c : ℕ) : DD (ee a b c) = dnv (a,b,c) := by simp [DD, ee]
theorem P2_ee (a b c : ℕ) : P2 (ee a b c) = pi2v (a,b,c) := by simp [P2, ee]
theorem P1_ee (a b c : ℕ) : P1 (ee a b c) = pi1v (a,b,c) := by simp [P1, ee]
theorem BB_ee (a b c : ℕ) (y : MM) : BB (ee a b c) y = y (a,b,c) := by simp [BB, ee]
theorem ee_app (a b c a' b' c' : ℕ) : ee a b c (a',b',c') = if a = a' ∧ b = b' ∧ c = c' then 1 else 0 := by
  simp [ee, Finsupp.single_apply]
theorem MM_ext {N : Type*} [AddCommMonoid N] [Module ℝ N] (f g : MM →ₗ[ℝ] N) (h : ∀ a b c, f (ee a b c) = g (ee a b c)) : f = g := by
  apply Finsupp.lhom_ext'
  rintro ⟨a,b,c⟩
  apply LinearMap.ext_ring
  exact h a b c
theorem DU_comm : DD ∘ₗ UU = UU ∘ₗ DD + P2 := by
  apply MM_ext
  intro a b c
  rcases a with _|a <;> rcases b with _|b <;> rcases c with _|c <;>
    simp [UU_ee, DD_ee, P2_ee, upv, dnv, pi2v] <;> abel
theorem P2U : P2 ∘ₗ UU = U2 ∘ₗ P2 := by
  apply MM_ext
  intro a b c
  rcases a with _|a <;> rcases b with _|b <;> rcases c with _|c <;>
    simp [UU_ee, U2_ee, P2_ee, upv, up2v, pi2v]
theorem DU2_comm : DD ∘ₗ U2 ∘ₗ P2 = U2 ∘ₗ DD ∘ₗ P2 + P1 := by
  apply MM_ext
  intro a b c
  rcases a with _|a <;> rcases b with _|b <;> rcases c with _|c <;>
    simp [U2_ee, DD_ee, P2_ee, P1_ee, up2v, dnv, pi2v, pi1v] <;> abel
theorem P2U2 : P2 ∘ₗ U2 = U2 ∘ₗ P2 := by
  apply MM_ext
  intro a b c
  rcases a with _|a <;> rcases b with _|b <;> rcases c with _|c <;>
    simp [U2_ee, P2_ee, up2v, pi2v]
theorem BB_adj (x y : MM) : BB (UU x) y = BB x (DD y) := by
  have : BB ∘ₗ UU = (LinearMap.lcomp ℝ ℝ DD) ∘ₗ BB := by
    apply MM_ext
    intro a b c
    apply MM_ext
    intro a' b' c'
    simp only [LinearMap.comp_apply, LinearMap.lcomp_apply, UU_ee, DD_ee, BB_ee]
    rcases a with _|a <;> rcases b with _|b <;> rcases a' with _|a' <;> rcases b' with _|b' <;> rcases c' with _|c' <;>
      simp only [upv, dnv, map_add, map_zero, LinearMap.add_apply, LinearMap.zero_apply, BB_ee, Finsupp.add_apply, Finsupp.zero_apply, ee_app, true_and, and_true, false_and, and_false, if_false, if_true, reduceCtorEq] <;>
      (try split_ifs) <;> first | omega | (norm_num; done) | (exfalso; omega)
  exact LinearMap.congr_fun₂ this x y
noncomputable def T1 : MM →ₗ[ℝ] MM := Finsupp.linearCombination ℝ (fun c => ee (c.1+1) c.2.1 c.2.2)
theorem T1_ee (a b c : ℕ) : T1 (ee a b c) = ee (a+1) b c := by simp [T1, ee]
theorem P1U2 : P1 ∘ₗ U2 = T1 ∘ₗ P1 := by
  apply MM_ext
  intro a b c
  rcases a with _|a <;> rcases b with _|b <;> rcases c with _|c <;>
    simp [U2_ee, P1_ee, T1_ee, up2v, pi1v]
theorem P2_iter (i : ℕ) (x : MM) : P2 ((UU^i) x) = (U2^i) (P2 x) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; exact LinearMap.congr_fun P2U _
theorem P2_iter2 (i : ℕ) (x : MM) : P2 ((U2^i) x) = (U2^i) (P2 x) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; exact LinearMap.congr_fun P2U2 _
theorem P1_iter (i p : ℕ) : P1 ((U2^i) (ee p 0 0)) = ee (p+i) 0 0 := by
  induction i with
  | zero => simp [P1_ee, pi1v]
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := LinearMap.congr_fun P1U2 ((U2^i) (ee p 0 0))
    simp only [LinearMap.comp_apply] at this
    rw [this, ih, T1_ee, add_assoc]
theorem D_iter (k : ℕ) (x : MM) : DD ((UU^k) x) = (UU^k) (DD x) +
    ∑ i ∈ Finset.range k, (UU^(k-1-i)) (P2 ((UU^i) x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    have := LinearMap.congr_fun DU_comm ((UU^k) x)
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at this
    rw [this, ih, map_add, map_sum, Finset.sum_range_succ, add_assoc]
    congr 1
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hi := Finset.mem_range.mp hi
      rw [show k+1-1-i = (k-1-i)+1 by omega, pow_succ', Module.End.mul_apply]
    · simp
theorem D_iter2 (k p : ℕ) : DD ((U2^k) (ee p 0 0)) = (U2^k) (DD (ee p 0 0)) +
    ∑ i ∈ Finset.range k, (U2^(k-1-i)) (ee (p+i) 0 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    have := LinearMap.congr_fun DU2_comm ((U2^k) (ee p 0 0))
    have hp : P2 (ee p 0 0) = ee p 0 0 := by simp [P2_ee, pi2v]
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at this
    rw [P2_iter2, hp] at this
    rw [this, ih, map_add, map_sum, Finset.sum_range_succ, add_assoc, P1_iter]
    congr 1
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hi := Finset.mem_range.mp hi
      rw [show k+1-1-i = (k-1-i)+1 by omega, pow_succ', Module.End.mul_apply]
    · simp
noncomputable def RR (n p q : ℕ) : MM := (UU^(n-q)) ((U2^(q-p)) (ee p 0 0))
theorem DD_RR (n p q : ℕ) (hpq : p ≤ q) (hq : q ≤ n+1) : DD (RR (n+1) p q) =
    (if 1 ≤ p then RR n (p-1) (q-1) else 0) + ∑ x ∈ Finset.Ico p q, RR n x (q-1)
      + ∑ y ∈ Finset.Ico q (n+1), RR n p y := by
  unfold RR
  rw [D_iter, D_iter2, map_add, map_sum, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  congr 1
  · congr 1
    · split_ifs with h
      · obtain ⟨p, rfl⟩ : ∃ r, p = r+1 := ⟨p-1, by omega⟩
        rw [show n - (q-1) = n+1-q by omega, show q - 1 - (p+1-1) = q-(p+1) by omega]
        simp [DD_ee, dnv]
      · obtain rfl : p = 0 := by omega
        simp [DD_ee, dnv]
    · apply Finset.sum_congr rfl
      intro i hi
      have hi := Finset.mem_range.mp hi
      rw [show n - (q-1) = n+1-q by omega, show q - 1 - (p+i) = q-p-1-i by omega]
  · apply Finset.sum_congr rfl
    intro i hi
    have hi := Finset.mem_range.mp hi
    have hp : P2 (ee p 0 0) = ee p 0 0 := by simp [P2_ee, pi2v]
    rw [P2_iter, P2_iter2, hp, show n - (q+i) = n+1-q-1-i by omega, show q+i-p = i+(q-p) by omega, pow_add, Module.End.mul_apply]
def Pr2 {n : ℕ} (σ : Perm n) (p : ℕ) : Prop := ∃ i j : Fin n, i < j ∧ (σ i : ℕ) < σ j ∧ (σ j : ℕ) < p
def Pr3 {n : ℕ} (σ : Perm n) (p : ℕ) : Prop := ∃ i j k : Fin n, i < j ∧ j < k ∧ (σ i : ℕ) < σ j ∧ (σ j : ℕ) < σ k ∧ (σ k : ℕ) < p
def Pr4 {n : ℕ} (σ : Perm n) : Prop := ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ (σ i : ℕ) < σ j ∧ (σ j : ℕ) < σ k ∧ (σ k : ℕ) < σ l
theorem Pr2_mono {n : ℕ} (σ : Perm n) {p q : ℕ} (h : p ≤ q) : Pr2 σ p → Pr2 σ q := by
  rintro ⟨i,j,a,b,c⟩; exact ⟨i,j,a,b,by omega⟩
theorem Pr3_mono {n : ℕ} (σ : Perm n) {p q : ℕ} (h : p ≤ q) : Pr3 σ p → Pr3 σ q := by
  rintro ⟨i,j,k,a,b,c,d,e⟩; exact ⟨i,j,k,a,b,c,d,by omega⟩
theorem Pr3_Pr2 {n : ℕ} (σ : Perm n) {p : ℕ} : Pr3 σ p → Pr2 σ p := by
  rintro ⟨i,j,k,a,b,c,d,e⟩; exact ⟨i,j,a,c,by omega⟩
theorem ext_val {n : ℕ} (v : Fin (n+1)) (σ : Perm n) (j : Fin n) :
    ((σ j : ℕ) < v ∧ (extP v σ j.castSucc : ℕ) = σ j) ∨ ((v : ℕ) ≤ σ j ∧ (extP v σ j.castSucc : ℕ) = σ j + 1) := by
  rw [extP_castSucc]
  rcases lt_or_ge (σ j : ℕ) (v : ℕ) with h | h
  · left; refine ⟨h, ?_⟩
    rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simpa using h)]; simp
  · right; refine ⟨h, ?_⟩
    rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simpa using h)]; simp
theorem Pr2_ext {n : ℕ} (v : Fin (n+1)) (σ : Perm n) (p : ℕ) :
    Pr2 (extP v σ) p ↔ Pr2 σ (if (v:ℕ) < p then p-1 else p) ∨ ((v:ℕ) < p ∧ 1 ≤ (v:ℕ)) := by
  constructor
  · rintro ⟨i, j, h1, h2, h3⟩
    induction i using Fin.lastCases with
    | last => exact absurd h1 (not_lt.mpr (Fin.le_last _))
    | cast i =>
      induction j using Fin.lastCases with
      | last => rw [extP_last] at h2 h3; right; omega
      | cast j =>
        left
        have a := ext_val v σ i
        have b := ext_val v σ j
        refine ⟨i, j, by simpa using h1, by omega, ?_⟩
        split_ifs <;> omega
  · rintro (⟨i, j, h1, h2, h3⟩ | ⟨h1, h2⟩)
    · have a := ext_val v σ i
      have b := ext_val v σ j
      refine ⟨i.castSucc, j.castSucc, by simpa using h1, by omega, ?_⟩
      split_ifs at h3 <;> omega
    · have hn : 0 < n := by have := v.isLt; omega
      refine ⟨(σ.symm ⟨0, hn⟩).castSucc, Fin.last n, Fin.castSucc_lt_last _, ?_, ?_⟩
      · have a := ext_val v σ (σ.symm ⟨0, hn⟩)
        rw [extP_last]
        simp only [Equiv.apply_symm_apply] at a
        omega
      · rw [extP_last]; exact h1
theorem Pr3_ext {n : ℕ} (v : Fin (n+1)) (σ : Perm n) (p : ℕ) :
    Pr3 (extP v σ) p ↔ Pr3 σ (if (v:ℕ) < p then p-1 else p) ∨ ((v:ℕ) < p ∧ Pr2 σ v) := by
  constructor
  · rintro ⟨i, j, k, h1, h1', h2, h2', h3⟩
    induction j using Fin.lastCases with
    | last => exact absurd h1' (not_lt.mpr (Fin.le_last _))
    | cast j =>
    induction i using Fin.lastCases with
    | last => exact absurd h1 (not_lt.mpr (Fin.le_last _))
    | cast i =>
      have a := ext_val v σ i
      have b := ext_val v σ j
      induction k using Fin.lastCases with
      | last => rw [extP_last] at h2' h3; right; exact ⟨h3, i, j, by simpa using h1, by omega, by omega⟩
      | cast k =>
        left
        have c := ext_val v σ k
        refine ⟨i, j, k, by simpa using h1, by simpa using h1', by omega, by omega, ?_⟩
        split_ifs <;> omega
  · rintro (⟨i, j, k, h1, h1', h2, h2', h3⟩ | ⟨h1, i, j, h2, h3, h4⟩)
    · have a := ext_val v σ i
      have b := ext_val v σ j
      have c := ext_val v σ k
      refine ⟨i.castSucc, j.castSucc, k.castSucc, by simpa using h1, by simpa using h1', by omega, by omega, ?_⟩
      split_ifs at h3 <;> omega
    · have a := ext_val v σ i
      have b := ext_val v σ j
      refine ⟨i.castSucc, j.castSucc, Fin.last n, by simpa using h2, Fin.castSucc_lt_last _, by omega, ?_, ?_⟩
      · rw [extP_last]; omega
      · rw [extP_last]; exact h1
theorem Pr4_ext {n : ℕ} (v : Fin (n+1)) (σ : Perm n) :
    Pr4 (extP v σ) ↔ Pr4 σ ∨ Pr3 σ v := by
  constructor
  · rintro ⟨i, j, k, l, h1, h1', h1'', h2, h2', h2''⟩
    induction k using Fin.lastCases with
    | last => exact absurd h1'' (not_lt.mpr (Fin.le_last _))
    | cast k =>
    induction j using Fin.lastCases with
    | last => exact absurd h1' (not_lt.mpr (Fin.le_last _))
    | cast j =>
    induction i using Fin.lastCases with
    | last => exact absurd h1 (not_lt.mpr (Fin.le_last _))
    | cast i =>
      have a := ext_val v σ i
      have b := ext_val v σ j
      have c := ext_val v σ k
      induction l using Fin.lastCases with
      | last => rw [extP_last] at h2''; right; exact ⟨i, j, k, by simpa using h1, by simpa using h1', by omega, by omega, by omega⟩
      | cast l =>
        left
        have d := ext_val v σ l
        exact ⟨i, j, k, l, by simpa using h1, by simpa using h1', by simpa using h1'', by omega, by omega, by omega⟩
  · rintro (⟨i, j, k, l, h1, h1', h1'', h2, h2', h2''⟩ | ⟨i, j, k, h1, h1', h2, h3, h4⟩)
    · have a := ext_val v σ i
      have b := ext_val v σ j
      have c := ext_val v σ k
      have d := ext_val v σ l
      exact ⟨i.castSucc, j.castSucc, k.castSucc, l.castSucc, by simpa using h1, by simpa using h1', by simpa using h1'', by omega, by omega, by omega⟩
    · have a := ext_val v σ i
      have b := ext_val v σ j
      have c := ext_val v σ k
      refine ⟨i.castSucc, j.castSucc, k.castSucc, Fin.last n, by simpa using h1, by simpa using h1', Fin.castSucc_lt_last _, by omega, by omega, ?_⟩
      rw [extP_last]; omega
def Gd {n : ℕ} (σ : Perm n) (p q : ℕ) : Prop := ¬ Pr4 σ ∧ ¬ Pr3 σ q ∧ ¬ Pr2 σ p
theorem Gd_low {n : ℕ} (v : Fin (n+1)) (σ : Perm n) (p q : ℕ) (hpq : p ≤ q) (hv : (v:ℕ) < q) :
    Gd (extP v σ) p q ↔ (((v:ℕ) = 0 ∨ p ≤ v) ∧ Gd σ (if (v:ℕ) = 0 then p-1 else v) (q-1)) := by
  unfold Gd
  rw [Pr4_ext, Pr3_ext, Pr2_ext, if_pos hv]
  have m1 := @Pr3_Pr2 n σ v
  have hz : (v:ℕ) = 0 → ¬ Pr2 σ v := by
    intro h; rintro ⟨i,j,a,b,c⟩; omega
  by_cases h0 : (v:ℕ) = 0
  · rw [if_pos h0]
    have hz := hz h0
    by_cases hp : (v:ℕ) < p
    · rw [if_pos hp]
      have : ¬ (1 ≤ (v:ℕ)) := by omega
      tauto
    · rw [if_neg hp, show p - 1 = p by omega]; tauto
  · rw [if_neg h0]
    by_cases hp : (v:ℕ) < p
    · have : 1 ≤ (v:ℕ) := by omega
      have : ¬ (p ≤ (v:ℕ)) := by omega
      tauto
    · rw [if_neg hp]
      have m2 := @Pr2_mono n σ p v (by omega)
      have : p ≤ (v:ℕ) := by omega
      tauto
theorem Gd_high {n : ℕ} (v : Fin (n+1)) (σ : Perm n) (p q : ℕ) (hpq : p ≤ q) (hv : q ≤ (v:ℕ)) :
    Gd (extP v σ) p q ↔ Gd σ p v := by
  unfold Gd
  rw [Pr4_ext, Pr3_ext, Pr2_ext, if_neg (by omega), if_neg (by omega)]
  have m1 := @Pr3_mono n σ q v hv
  have h1 : ¬ ((v:ℕ) < q) := by omega
  have h2 : ¬ ((v:ℕ) < p) := by omega
  tauto
noncomputable def cG (n p q : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun σ : Perm n => Gd σ p q)).card
theorem cG_split (n p q : ℕ) : cG (n+1) p q = ∑ v : Fin (n+1), (by
    classical exact (Finset.univ.filter (fun σ : Perm n => Gd (extP v σ) p q)).card) := by
  classical
  unfold cG
  let e : Fin (n+1) × Perm n → Perm (n+1) := fun x => extP x.1 x.2
  have he : Function.Injective e := extP_inj
  have hs : Function.Surjective e := fun p => ⟨(p (Fin.last n), stdP p), extP_stdP p⟩
  have : (Finset.univ.filter (fun σ : Perm (n+1) => Gd σ p q)) = (Finset.univ.filter (fun x : Fin (n+1) × Perm n => Gd (e x) p q)).image e := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; obtain ⟨x, rfl⟩ := hs σ; exact ⟨x, h, rfl⟩
    · rintro ⟨x, h, rfl⟩; exact h
  rw [this, Finset.card_image_of_injective _ he]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (n+1) × Perm n => x.1) (t := Finset.univ) (by intro x _; simp)]
  apply Finset.sum_congr rfl
  intro v _
  symm
  apply Finset.card_bij (fun σ _ => (v, σ))
  · intro σ h; simpa [e] using h
  · intro a _ b _ h; simpa using h
  · rintro ⟨w, σ⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨σ, by simpa [e] using h1, rfl⟩
theorem cG_rec (n p q : ℕ) (hpq : p ≤ q) (hq : q ≤ n+1) : cG (n+1) p q =
    (if 1 ≤ p then cG n (p-1) (q-1) else 0) + ∑ x ∈ Finset.Ico p q, cG n x (q-1) + ∑ y ∈ Finset.Ico q (n+1), cG n p y := by
  classical
  rw [cG_split]
  have h1 : ∀ v : Fin (n+1), (Finset.univ.filter (fun σ : Perm n => Gd (extP v σ) p q)).card =
      (fun v : ℕ => if v < q then (if v = 0 ∨ p ≤ v then cG n (if v = 0 then p-1 else v) (q-1) else 0) else cG n p v) (v:ℕ) := by
    intro v
    simp only
    split_ifs with a b c <;> (try unfold cG)
    · congr 1; apply Finset.filter_congr; intro σ _
      rw [Gd_low v σ p q hpq a, if_pos c]; tauto
    · congr 1; apply Finset.filter_congr; intro σ _
      rw [Gd_low v σ p q hpq a, if_neg c]; tauto
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _
      rw [Gd_low v σ p q hpq a]; tauto
    · congr 1; apply Finset.filter_congr; intro σ _
      rw [Gd_high v σ p q hpq (by omega)]
  have h2 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (n+1))) = Finset.univ) (fun v _ => h1 v)
  refine Eq.trans ?_ (h2.trans ?_)
  · apply Finset.sum_congr rfl; intro v _; congr!
  rw [Fin.sum_univ_eq_sum_range (fun v : ℕ => if v < q then (if v = 0 ∨ p ≤ v then cG n (if v = 0 then p-1 else v) (q-1) else 0) else cG n p v),
    Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le q) hq]
  congr 1
  · rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0
      simp only [show ¬ (1 ≤ 0) by omega, if_false, zero_add]
      apply Finset.sum_congr rfl
      intro x hx
      have hx := Finset.mem_Ico.mp hx
      rw [if_pos hx.2, if_pos (by omega)]
      split_ifs with h <;> simp_all
    · rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le p) hpq, if_pos (show 1 ≤ p from h0)]
      congr 1
      · rw [Finset.sum_eq_single 0]
        · rw [if_pos (by omega)]; simp
        · intro b hb hb0
          have hb := Finset.mem_Ico.mp hb
          rw [if_pos (by omega), if_neg (by omega)]
        · intro h; exact absurd (Finset.mem_Ico.mpr ⟨le_refl 0, h0⟩) h
      · apply Finset.sum_congr rfl
        intro x hx
        have hx := Finset.mem_Ico.mp hx
        rw [if_pos hx.2, if_pos (by omega), if_neg (by omega)]
  · apply Finset.sum_congr rfl
    intro x hx
    have hx := Finset.mem_Ico.mp hx
    rw [if_neg (by omega)]
theorem cG_main (n : ℕ) : ∀ p q : ℕ, p ≤ q → q ≤ n → (cG n p q : ℝ) = BB ((UU^n) (ee 0 0 0)) (RR n p q) := by
  induction n with
  | zero =>
    intro p q h1 h2
    obtain rfl : q = 0 := by omega
    obtain rfl : p = 0 := by omega
    have : cG 0 0 0 = 1 := by
      classical
      unfold cG
      rw [Finset.filter_true_of_mem]
      · simp
      · intro σ _
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨i, _⟩; exact i.elim0
        · rintro ⟨i, _⟩; exact i.elim0
        · rintro ⟨i, _⟩; exact i.elim0
    rw [this]
    simp [RR, BB_ee, ee_app]
  | succ n ih =>
    intro p q h1 h2
    rw [pow_succ', Module.End.mul_apply, BB_adj, DD_RR n p q h1 h2, cG_rec n p q h1 h2, map_add, map_add, map_sum, map_sum]
    push_cast
    congr 1
    · congr 1
      · split_ifs with h
        · exact ih _ _ (by omega) (by omega)
        · simp
      · apply Finset.sum_congr rfl
        intro x hx
        have hx := Finset.mem_Ico.mp hx
        exact ih _ _ (by omega) (by omega)
    · apply Finset.sum_congr rfl
      intro x hx
      have hx := Finset.mem_Ico.mp hx
      exact ih _ _ (by omega) (by omega)
theorem mom_int (b : ℝ) (hb : 0 < b) (k : ℕ) : MeasureTheory.Integrable (fun x : ℝ => x^k * Real.exp (-b * x^2)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have := integrable_rpow_mul_exp_neg_mul_sq hb (s := (k:ℝ)) (by linarith)
  simpa [Real.rpow_natCast] using this
theorem mom_rec (b : ℝ) (hb : 0 < b) (k : ℕ) : ∫ x : ℝ, x^(k+2) * Real.exp (-b * x^2) =
    ((k:ℝ)+1)/(2*b) * ∫ x : ℝ, x^k * Real.exp (-b * x^2) := by
  have h := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x : ℝ => x^(k+1) * Real.exp (-b*x^2))
    (f' := fun x : ℝ => ((k:ℝ)+1) * (x^k * Real.exp (-b*x^2)) - (2*b) * (x^(k+2) * Real.exp (-b*x^2)))
    (by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => x^(k+1)) (((k+1:ℕ):ℝ) * x^k) x := by simpa using hasDerivAt_pow (k+1) x
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-b*x^2)) (Real.exp (-b*x^2) * (-b * (2*x))) x := by
        have := ((hasDerivAt_pow 2 x).const_mul (-b)).exp
        simpa using this
      exact (h1.mul h2).congr_deriv (by push_cast; ring))
    (((mom_int b hb k).const_mul _).sub ((mom_int b hb (k+2)).const_mul _)) (mom_int b hb (k+1))
  rw [MeasureTheory.integral_sub ((mom_int b hb k).const_mul _) ((mom_int b hb (k+2)).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h
  have hb' := hb.ne'
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith
theorem lin3 (f g h : ℝ → ℝ) (a b c : ℝ) (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g) (hh : MeasureTheory.Integrable h) :
    ∫ x, (a * f x - b * g x + c * h x) = a * (∫ x, f x) - b * (∫ x, g x) + c * ∫ x, h x := by
  have h1 := MeasureTheory.integral_add ((hf.const_mul a).sub (hg.const_mul b)) (hh.const_mul c)
  have h2 := MeasureTheory.integral_sub (hf.const_mul a) (hg.const_mul b)
  simp only [Pi.sub_apply] at h1
  rw [h1, h2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
theorem mom0 (b : ℝ) : ∫ x : ℝ, x^0 * Real.exp (-b * x^2) = Real.sqrt (Real.pi / b) := by
  simpa using integral_gaussian b
noncomputable def LL (p : ℝ × ℝ) : ℝ := Real.exp (-(p.1^2+p.2^2+(p.1-p.2)^2)/9) * (p.1^2*p.2^2*(p.1-p.2)^2)
noncomputable def bdd (c : ℝ) (p : ℝ × ℝ) : ℝ := Real.exp (-c*(p.1^2+p.2^2)) * (p.1^2*p.2^2*(p.1-p.2)^2)
theorem bdd_int (c : ℝ) (hc : 0 < c) : MeasureTheory.Integrable (bdd c) := by
  have h1 := (mom_int c hc 4).mul_prod (mom_int c hc 2)
  have h2 := (mom_int c hc 3).mul_prod (mom_int c hc 3)
  have h3 := (mom_int c hc 2).mul_prod (mom_int c hc 4)
  have := (h1.sub (h2.const_mul 2)).add h3
  apply this.congr
  filter_upwards with p
  simp only [Pi.add_apply, Pi.sub_apply, bdd]
  rw [show -c*(p.1^2+p.2^2) = -c*p.1^2 + -c*p.2^2 by ring, Real.exp_add]
  ring
theorem LL_int : MeasureTheory.Integrable LL := by
  apply (bdd_int (1/9) (by norm_num)).mono' (by unfold LL; fun_prop)
  filter_upwards with p
  unfold LL bdd
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (p.1-p.2)]
theorem LL_val : ∫ p : ℝ × ℝ, LL p = 243 * Real.sqrt 3 * Real.pi / 2 := by
  have h := MeasureTheory.integral_prod_symm (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (ν := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) LL LL_int
  rw [← MeasureTheory.Measure.volume_eq_prod] at h
  rw [h]
  have h2 : ∀ y : ℝ, ∫ x : ℝ, LL (x,y) = ∫ u : ℝ, LL (u + y/2, y) := fun y =>
    (MeasureTheory.integral_add_right_eq_self (fun x : ℝ => LL (x,y)) (y/2)).symm
  have hb : (0:ℝ) < 2/9 := by norm_num
  have hb' : (0:ℝ) < 1/6 := by norm_num
  set M0 := ∫ x : ℝ, x^0 * Real.exp (-(2/9:ℝ) * x^2) with hM0
  set m0 := ∫ x : ℝ, x^0 * Real.exp (-(1/6:ℝ) * x^2) with hm0
  have h3 : ∀ y : ℝ, ∫ u : ℝ, LL (u + y/2, y) = (243/16 * M0) * (y^2 * Real.exp (-(1/6:ℝ) * y^2))
      - (9/8 * M0) * (y^4 * Real.exp (-(1/6:ℝ) * y^2)) + (1/16 * M0) * (y^6 * Real.exp (-(1/6:ℝ) * y^2)) := by
    intro y
    have e : ∀ u : ℝ, LL (u + y/2, y) = (y^2 * Real.exp (-(1/6:ℝ) * y^2)) * (u^4 * Real.exp (-(2/9:ℝ) * u^2))
      - (y^4/2 * Real.exp (-(1/6:ℝ) * y^2)) * (u^2 * Real.exp (-(2/9:ℝ) * u^2))
      + (y^6/16 * Real.exp (-(1/6:ℝ) * y^2)) * (u^0 * Real.exp (-(2/9:ℝ) * u^2)) := by
      intro u
      unfold LL
      simp only
      rw [show -((u+y/2)^2+y^2+(u+y/2-y)^2)/9 = -(1/6:ℝ) * y^2 + -(2/9:ℝ) * u^2 by ring, Real.exp_add]
      ring
    simp_rw [e]
    rw [lin3 _ _ _ _ _ _ (mom_int _ hb 4) (mom_int _ hb 2) (mom_int _ hb 0)]
    have M2' : ∫ x : ℝ, x^2 * Real.exp (-(2/9:ℝ) * x^2) = 9/4 * M0 := by
      have := mom_rec (2/9) hb 0
      rw [this, hM0]; norm_num
    have M4' : ∫ x : ℝ, x^4 * Real.exp (-(2/9:ℝ) * x^2) = 243/16 * M0 := by
      have := mom_rec (2/9) hb 2
      rw [this, M2']; push_cast; ring
    rw [M2', M4', ← hM0]
    ring
  simp_rw [h2, h3]
  rw [lin3 _ _ _ _ _ _ (mom_int _ hb' 2) (mom_int _ hb' 4) (mom_int _ hb' 6)]
  have m2' : ∫ x : ℝ, x^2 * Real.exp (-(1/6:ℝ) * x^2) = 3 * m0 := by
    have := mom_rec (1/6) hb' 0
    rw [this, hm0]; norm_num
  have m4' : ∫ x : ℝ, x^4 * Real.exp (-(1/6:ℝ) * x^2) = 27 * m0 := by
    have := mom_rec (1/6) hb' 2
    rw [this, m2']; push_cast; ring
  have m6' : ∫ x : ℝ, x^6 * Real.exp (-(1/6:ℝ) * x^2) = 405 * m0 := by
    have := mom_rec (1/6) hb' 4
    rw [this, m4']; push_cast; ring
  rw [m2', m4', m6']
  have hp : M0 * m0 = 3 * Real.sqrt 3 * Real.pi := by
    rw [hM0, hm0, mom0, mom0, ← Real.sqrt_mul (by positivity)]
    rw [show Real.pi / (2/9) * (Real.pi / (1/6)) = 3 * (3*Real.pi)^2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by positivity)]
    ring
  linear_combination (81/2) * hp
noncomputable def GG (p : ℝ × ℝ) : ℝ := 3 + 2*Real.cos p.1 + 2*Real.cos p.2 + 2*Real.cos (p.1-p.2)
noncomputable def VV (p : ℝ × ℝ) : ℝ := (2-2*Real.cos p.1)*(2-2*Real.cos p.2)*(2-2*Real.cos (p.1-p.2))
def SQ : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi
noncomputable def JJ (n : ℕ) : ℝ := ∫ p in SQ, GG p ^ n * VV p
theorem two_cos_le (x : ℝ) : 2 - 2*Real.cos x ≤ x^2 := by
  have := @Real.one_sub_sq_div_two_le_cos x
  linarith
theorem two_cos_nn (x : ℝ) : 0 ≤ 2 - 2*Real.cos x := by
  have := Real.cos_le_one x
  linarith
theorem VV_nn (p : ℝ × ℝ) : 0 ≤ VV p := mul_nonneg (mul_nonneg (two_cos_nn _) (two_cos_nn _)) (two_cos_nn _)
theorem VV_le (p : ℝ × ℝ) : VV p ≤ p.1^2*p.2^2*(p.1-p.2)^2 := by
  unfold VV
  exact mul_le_mul (mul_le_mul (two_cos_le _) (two_cos_le _) (two_cos_nn _) (by positivity)) (two_cos_le _) (two_cos_nn _) (by positivity)
theorem GG_nn (p : ℝ × ℝ) : 0 ≤ GG p := by
  unfold GG
  rw [Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq p.1
  have h2 := Real.sin_sq_add_cos_sq p.2
  nlinarith [sq_nonneg (1 + Real.cos p.1 + Real.cos p.2), sq_nonneg (Real.sin p.1 + Real.sin p.2)]
theorem GG_le (p : ℝ × ℝ) (hp : p ∈ SQ) : GG p / 9 ≤ Real.exp (-(4/(9*Real.pi^2)) * (p.1^2+p.2^2)) := by
  obtain ⟨h1, h2⟩ := hp
  have c1 := Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr h1)
  have c2 := Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr h2)
  have c3 := Real.cos_le_one (p.1-p.2)
  refine le_trans ?_ (Real.add_one_le_exp _)
  unfold GG
  have e : -(4/(9*Real.pi^2)) * (p.1^2+p.2^2) = -(2/9) * (2/Real.pi^2*p.1^2) - (2/9) * (2/Real.pi^2*p.2^2) := by
    have := Real.pi_pos
    field_simp
    ring
  rw [e]
  linarith
noncomputable def FF (n : ℕ) (p : ℝ × ℝ) : ℝ := SQ.indicator (fun p => (GG p / 9)^n * VV p) p
theorem SQ_meas : MeasurableSet SQ := measurableSet_Icc.prod measurableSet_Icc
theorem scaled_eq (n : ℕ) (hn : 1 ≤ n) : (n:ℝ)^4 * JJ n / 9^n =
    ∫ p : ℝ × ℝ, (n:ℝ)^3 * FF n ((1/Real.sqrt n) • p) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [MeasureTheory.integral_const_mul, MeasureTheory.Measure.integral_comp_smul]
  have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [h2]
  have h3 : |((1/Real.sqrt (n:ℝ))^2)⁻¹| = (n:ℝ) := by
    rw [div_pow, Real.sq_sqrt hn0.le]; simp
  have h4 : ∫ p : ℝ × ℝ, FF n p = JJ n / 9^n := by
    unfold FF JJ
    rw [MeasureTheory.integral_indicator SQ_meas, ← MeasureTheory.integral_div]
    congr 1
    ext p
    rw [div_pow]; ring
  rw [h3, h4, smul_eq_mul]
  ring
theorem cos_lim (t : ℝ) : Filter.Tendsto (fun n : ℕ => (n:ℝ) * (2 - 2*Real.cos (1/Real.sqrt n * t))) Filter.atTop (nhds (t^2)) := by
  have h0 : Filter.Tendsto (fun n : ℕ => 1/Real.sqrt (n:ℝ)) Filter.atTop (nhds 0) := by
    apply Filter.Tendsto.div_atTop tendsto_const_nhds
    exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Filter.Tendsto (fun n : ℕ => t^2 - (5/48) * t^4 * (1/Real.sqrt (n:ℝ))^2) Filter.atTop (nhds (t^2)) := by
    simpa using (((h0.pow 2).const_mul ((5/48) * t^4)).const_sub (t^2))
  have hsm : ∀ᶠ n : ℕ in Filter.atTop, |1/Real.sqrt (n:ℝ) * t| < 1 := by
    have : Filter.Tendsto (fun n : ℕ => |1/Real.sqrt (n:ℝ) * t|) Filter.atTop (nhds 0) := by
      simpa using (h0.mul_const t).abs
    exact this.eventually (gt_mem_nhds (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [Filter.eventually_ge_atTop 1, hsm] with n hn hs
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hq : (1/Real.sqrt (n:ℝ))^2 = 1/n := by rw [div_pow, Real.sq_sqrt hn0.le]; simp
    have hb := Real.cos_bound hs.le
    set x := 1/Real.sqrt (n:ℝ) * t with hx
    have hx2 : x^2 = t^2/n := by rw [hx, mul_pow, hq]; ring
    have hx4 : |x|^4 = t^4/n^2 := by
      rw [show |x|^4 = (|x|^2)^2 by ring, sq_abs, hx2]; ring
    rw [hx4, hx2] at hb
    have hb := (abs_le.mp hb).2
    have h1 : (n:ℝ) * (2 - 2*Real.cos x) ≥ n * (2 - 2*(1 - t^2/n/2 + t^4/n^2*(5/96))) := by
      apply mul_le_mul_of_nonneg_left _ hn0.le
      linarith
    refine le_trans (le_of_eq ?_) h1
    rw [hq]; field_simp; ring
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hq : (1/Real.sqrt (n:ℝ))^2 = 1/n := by rw [div_pow, Real.sq_sqrt hn0.le]; simp
    have := mul_le_mul_of_nonneg_left (two_cos_le (1/Real.sqrt n * t)) hn0.le
    refine this.trans (le_of_eq ?_)
    rw [mul_pow, hq]; field_simp
theorem JJ_lim : Filter.Tendsto (fun n : ℕ => (n:ℝ)^4 * JJ n / 9^n) Filter.atTop (nhds (∫ p, LL p)) := by
  have hpi := Real.pi_pos
  have hc : 0 < 4/(9*Real.pi^2) := by positivity
  have key : Filter.Tendsto (fun n : ℕ => ∫ p : ℝ × ℝ, (n:ℝ)^3 * FF n ((1/Real.sqrt n) • p)) Filter.atTop (nhds (∫ p, LL p)) := by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (bdd (4/(9*Real.pi^2))) _ (bdd_int _ hc)
    · intro n
      filter_upwards with p
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0
        simp only [Nat.cast_zero]
        norm_num
        unfold bdd; positivity
      have hn0 : (0:ℝ) < n := by exact_mod_cast hn
      have hq : (1/Real.sqrt (n:ℝ))^2 = 1/n := by rw [div_pow, Real.sq_sqrt hn0.le]; simp
      set r := 1/Real.sqrt (n:ℝ) with hr
      unfold FF
      by_cases hm : r • p ∈ SQ
      · rw [Set.indicator_of_mem hm]
        have hG := GG_nn (r • p)
        have hV := VV_nn (r • p)
        rw [Real.norm_of_nonneg (by positivity)]
        have g1 := pow_le_pow_left₀ (by positivity) (GG_le _ hm) n
        have g2 := VV_le (r • p)
        rw [← Real.exp_nat_mul] at g1
        have e1 : (n:ℝ) * (-(4/(9*Real.pi^2)) * ((r • p).1^2+(r • p).2^2)) = -(4/(9*Real.pi^2)) * (p.1^2+p.2^2) := by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, hq]
          field_simp
        have e2 : (r • p).1^2*(r • p).2^2*((r • p).1-(r • p).2)^2 = (1/(n:ℝ))^3 * (p.1^2*p.2^2*(p.1-p.2)^2) := by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          rw [← hq]; ring
        rw [e1] at g1
        rw [e2] at g2
        have g3 := mul_le_mul g1 g2 hV (Real.exp_pos _).le
        have g4 := mul_le_mul_of_nonneg_left g3 (show (0:ℝ) ≤ (n:ℝ)^3 by positivity)
        refine g4.trans (le_of_eq ?_)
        unfold bdd
        field_simp
      · rw [Set.indicator_of_notMem hm]
        simp only [mul_zero, norm_zero]
        unfold bdd; positivity
    · filter_upwards with p
      have h1 := cos_lim p.1
      have h2 := cos_lim p.2
      have h3 := cos_lim (p.1-p.2)
      have hV := (h1.mul h2).mul h3
      have hE := Real.tendsto_one_add_pow_exp_of_tendsto (g := fun n : ℕ => -((2 - 2*Real.cos (1/Real.sqrt n * p.1)) + (2 - 2*Real.cos (1/Real.sqrt n * p.2)) + (2 - 2*Real.cos (1/Real.sqrt n * (p.1-p.2))))/9)
        (t := -(p.1^2+p.2^2+(p.1-p.2)^2)/9) (by
          have := (((h1.add h2).add h3).neg).div_const 9
          refine this.congr (fun n => ?_)
          ring)
      have hall := hE.mul hV
      unfold LL
      refine hall.congr' ?_
      have h0 : Filter.Tendsto (fun n : ℕ => 1/Real.sqrt (n:ℝ)) Filter.atTop (nhds 0) := by
        apply Filter.Tendsto.div_atTop tendsto_const_nhds
        exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have s : ∀ t : ℝ, ∀ᶠ n : ℕ in Filter.atTop, |1/Real.sqrt (n:ℝ) * t| < Real.pi := by
        intro t
        have : Filter.Tendsto (fun n : ℕ => |1/Real.sqrt (n:ℝ) * t|) Filter.atTop (nhds 0) := by
          simpa using (h0.mul_const t).abs
        exact this.eventually (gt_mem_nhds hpi)
      filter_upwards [s p.1, s p.2] with n s1 s2
      have hm : (1/Real.sqrt (n:ℝ)) • p ∈ SQ := ⟨abs_le.mp s1.le, abs_le.mp s2.le⟩
      unfold FF
      rw [Set.indicator_of_mem hm]
      unfold GG VV
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [← mul_sub]
      ring
    · intro n
      apply MeasureTheory.AEStronglyMeasurable.const_mul
      apply Measurable.aestronglyMeasurable
      unfold FF
      apply Measurable.comp (g := SQ.indicator (fun p => (GG p / 9)^n * VV p)) _ (by fun_prop)
      apply Measurable.indicator _ SQ_meas
      unfold GG VV
      fun_prop
  apply key.congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (scaled_eq n hn).symm
noncomputable def zz (a : ℝ) : ℂ := Complex.exp (a * Complex.I)
theorem zz_norm (a : ℝ) : ‖zz a‖ = 1 := by unfold zz; exact Complex.norm_exp_ofReal_mul_I a
theorem zz_cont : Continuous zz := by unfold zz; fun_prop
theorem zz_re (a : ℝ) : (zz a).re = Real.cos a := by unfold zz; exact Complex.exp_ofReal_mul_I_re a
theorem zz_im (a : ℝ) : (zz a).im = Real.sin a := by unfold zz; exact Complex.exp_ofReal_mul_I_im a
def AA (z w : ℂ) (i j k : ℕ) : ℂ := z^i*w^j - z^j*w^i + z^j*w^k - z^k*w^j + z^k*w^i - z^i*w^k
noncomputable def Ev (z w : ℂ) : MM →ₗ[ℝ] ℂ := Finsupp.linearCombination ℝ (fun c => AA z w (c.1+c.2.1+c.2.2+2) (c.2.1+c.2.2+1) c.2.2)
theorem Ev_ee (z w : ℂ) (a b c : ℕ) : Ev z w (ee a b c) = AA z w (a+b+c+2) (b+c+1) c := by simp [Ev, ee]
theorem Ev_UU (z w : ℂ) (x : MM) : Ev z w (UU x) = (z+w+1) * Ev z w x := by
  have : Ev z w ∘ₗ UU = (LinearMap.mulLeft ℝ (z+w+1)) ∘ₗ Ev z w := by
    apply MM_ext
    intro a b c
    rcases a with _|a <;> rcases b with _|b <;>
      simp only [LinearMap.comp_apply, UU_ee, upv, map_add, map_zero, Ev_ee, LinearMap.mulLeft_apply, AA] <;> ring
  exact LinearMap.congr_fun this x
theorem Ev_iter (z w : ℂ) (n : ℕ) (x : MM) : Ev z w ((UU^n) x) = (z+w+1)^n * Ev z w x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, Ev_UU, ih]; ring
theorem AA_del (z w : ℂ) : AA z w 2 1 0 = (z-w)*(z-1)*(w-1) := by unfold AA; ring
theorem e1_sq (p : ℝ × ℝ) : ‖zz p.1 + zz p.2 + 1‖^2 = GG p := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, zz_re, zz_im, Complex.one_re, Complex.one_im]
  unfold GG
  rw [Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq p.1 + Real.sin_sq_add_cos_sq p.2
theorem del_sq (p : ℝ × ℝ) : ‖AA (zz p.1) (zz p.2) 2 1 0‖^2 = VV p := by
  rw [AA_del, norm_mul, norm_mul, mul_pow, mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, zz_re, zz_im, Complex.one_re, Complex.one_im]
  unfold VV
  rw [Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq p.1
  have h2 := Real.sin_sq_add_cos_sq p.2
  have a1 : (Real.cos p.1 - 1) * (Real.cos p.1 - 1) + (Real.sin p.1 - 0) * (Real.sin p.1 - 0) = 2 - 2*Real.cos p.1 := by linear_combination h1
  have a2 : (Real.cos p.2 - 1) * (Real.cos p.2 - 1) + (Real.sin p.2 - 0) * (Real.sin p.2 - 0) = 2 - 2*Real.cos p.2 := by linear_combination h2
  have a3 : (Real.cos p.1 - Real.cos p.2) * (Real.cos p.1 - Real.cos p.2) + (Real.sin p.1 - Real.sin p.2) * (Real.sin p.1 - Real.sin p.2) = 2 - 2*(Real.cos p.1*Real.cos p.2 + Real.sin p.1*Real.sin p.2) := by linear_combination h1 + h2
  rw [a1, a2, a3]; ring
theorem F1 (i j : ℕ) : ∫ a in Set.Icc (-Real.pi) Real.pi, (starRingEnd ℂ) (zz a^i) * zz a^j = if i = j then 2*(Real.pi:ℂ) else 0 := by
  have hpi := Real.pi_pos
  have e : ∀ a : ℝ, (starRingEnd ℂ) (zz a^i) * zz a^j = Complex.exp ((((j:ℂ)-i)*Complex.I) * a) := by
    intro a
    unfold zz
    rw [map_pow, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  simp_rw [e]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with h
  · subst h; simp; ring
  · have hne : ((j:ℂ)-i) ≠ 0 := by
      intro h0; apply h; have : (j:ℂ) = i := sub_eq_zero.mp h0
      exact_mod_cast this.symm
    rw [integral_exp_mul_complex (mul_ne_zero hne Complex.I_ne_zero)]
    rw [div_eq_zero_iff]; left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨(j:ℤ)-i, ?_⟩
    push_cast; ring
theorem SQ_int (f : ℝ × ℝ → ℂ) (hf : Continuous f) : MeasureTheory.IntegrableOn f SQ :=
  hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
theorem F2 (i k j m : ℕ) : ∫ p in SQ, (starRingEnd ℂ) (zz p.1^i * zz p.2^k) * (zz p.1^j * zz p.2^m) = if i = j ∧ k = m then 4*(Real.pi:ℂ)^2 else 0 := by
  have h := MeasureTheory.setIntegral_prod_mul (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (ν := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (fun a : ℝ => (starRingEnd ℂ) (zz a^i) * zz a^j) (fun a : ℝ => (starRingEnd ℂ) (zz a^k) * zz a^m) (Set.Icc (-Real.pi) Real.pi) (Set.Icc (-Real.pi) Real.pi)
  rw [F1, F1, ← MeasureTheory.Measure.volume_eq_prod] at h
  unfold SQ
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1; ext p; simp only [map_mul]; ring
  · split_ifs <;> first | (exfalso; omega) | (simp; done) | ring
def sg : Fin 6 → ℂ := ![1,-1,1,-1,1,-1]
def XX (i j k : ℕ) : Fin 6 → ℕ := ![i,j,j,k,k,i]
def YY (i j k : ℕ) : Fin 6 → ℕ := ![j,i,k,j,i,k]
theorem AA_sum (z w : ℂ) (i j k : ℕ) : AA z w i j k = ∑ s : Fin 6, sg s * (z^(XX i j k s) * w^(YY i j k s)) := by
  rw [Fin.sum_univ_six]; simp [sg, XX, YY, AA]; ring
theorem sg_conj (s : Fin 6) : (starRingEnd ℂ) (sg s) = sg s := by fin_cases s <;> simp [sg]
theorem F3 (i j k i' j' k' : ℕ) : ∫ p in SQ, (starRingEnd ℂ) (AA (zz p.1) (zz p.2) i j k) * AA (zz p.1) (zz p.2) i' j' k' =
    ∑ s : Fin 6, ∑ t : Fin 6, sg s * sg t * (if XX i j k s = XX i' j' k' t ∧ YY i j k s = YY i' j' k' t then 4*(Real.pi:ℂ)^2 else 0) := by
  have e : ∀ p : ℝ × ℝ, (starRingEnd ℂ) (AA (zz p.1) (zz p.2) i j k) * AA (zz p.1) (zz p.2) i' j' k' =
      ∑ s : Fin 6, ∑ t : Fin 6, sg s * sg t * ((starRingEnd ℂ) (zz p.1^(XX i j k s) * zz p.2^(YY i j k s)) * (zz p.1^(XX i' j' k' t) * zz p.2^(YY i' j' k' t))) := by
    intro p
    rw [AA_sum, AA_sum, map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro t _
    rw [map_mul (starRingEnd ℂ) (sg s), sg_conj]; ring
  have hc : ∀ s t : Fin 6, Continuous (fun p : ℝ × ℝ => sg s * sg t * ((starRingEnd ℂ) (zz p.1^(XX i j k s) * zz p.2^(YY i j k s)) * (zz p.1^(XX i' j' k' t) * zz p.2^(YY i' j' k' t)))) := by
    intro s t
    have h1 := zz_cont.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    have h2 := zz_cont.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
    exact continuous_const.mul ((Complex.continuous_conj.comp ((h1.pow _).mul (h2.pow _))).mul ((h1.pow _).mul (h2.pow _)))
  simp_rw [e]
  rw [MeasureTheory.integral_finset_sum _ (fun s _ => SQ_int _ (continuous_finset_sum _ (fun t _ => hc s t)))]
  apply Finset.sum_congr rfl; intro s _
  rw [MeasureTheory.integral_finset_sum _ (fun t _ => SQ_int _ (hc s t))]
  apply Finset.sum_congr rfl; intro t _
  rw [MeasureTheory.integral_const_mul, F2]
theorem F4 (a b c a' b' c' : ℕ) (h : a+2*b+3*c = a'+2*b'+3*c') :
    ∫ p in SQ, (starRingEnd ℂ) (Ev (zz p.1) (zz p.2) (ee a b c)) * Ev (zz p.1) (zz p.2) (ee a' b' c') =
      24*(Real.pi:ℂ)^2 * ((BB (ee a b c) (ee a' b' c') : ℝ) : ℂ) := by
  simp_rw [Ev_ee]
  rw [F3, BB_ee, ee_app]
  by_cases hh : a' = a ∧ b' = b ∧ c' = c
  · obtain ⟨rfl, rfl, rfl⟩ := hh
    have e1 : a'+b'+c'+2 ≠ b'+c'+1 := by omega
    have e2 : a'+b'+c'+2 ≠ c' := by omega
    have e3 : b'+c'+1 ≠ c' := by omega
    generalize a'+b'+c'+2 = u at *
    generalize b'+c'+1 = v at *
    simp [Fin.sum_univ_six, sg, XX, YY, e1, e2, e3, e1.symm, e2.symm, e3.symm]
    ring
  · rw [if_neg hh]
    simp only [Complex.ofReal_zero, mul_zero]
    apply Finset.sum_eq_zero; intro s _
    apply Finset.sum_eq_zero; intro t _
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    apply hh
    fin_cases s <;> fin_cases t <;> simp [XX, YY] at h1 h2 <;> omega
noncomputable def HH (n : ℕ) : Submodule ℝ MM := Submodule.span ℝ {m | ∃ a b c, a+2*b+3*c = n ∧ m = ee a b c}
theorem Ev_cont (x : MM) : Continuous (fun p : ℝ × ℝ => Ev (zz p.1) (zz p.2) x) := by
  have h1 := zz_cont.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  have h2 := zz_cont.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
  simp only [Function.comp_def] at h1 h2
  unfold Ev AA
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  apply continuous_finset_sum
  intro c _
  apply Continuous.const_smul
  fun_prop
theorem orth (n : ℕ) (x y : MM) (hx : x ∈ HH n) (hy : y ∈ HH n) :
    ∫ p in SQ, (starRingEnd ℂ) (Ev (zz p.1) (zz p.2) x) * Ev (zz p.1) (zz p.2) y = 24*(Real.pi:ℂ)^2 * ((BB x y : ℝ) : ℂ) := by
  have hci : ∀ x y : MM, MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => (starRingEnd ℂ) (Ev (zz p.1) (zz p.2) x) * Ev (zz p.1) (zz p.2) y) SQ := fun x y =>
    SQ_int _ ((Complex.continuous_conj.comp (Ev_cont x)).mul (Ev_cont y))
  unfold HH at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, c, h, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a', b', c', h', rfl⟩ := hy
      exact F4 _ _ _ _ _ _ (by omega)
    | zero => simp
    | add y z _ _ h1 h2 =>
      simp only [map_add, mul_add]
      rw [MeasureTheory.integral_add (hci _ _) (hci _ _), h1, h2]
      push_cast; ring
    | smul r y _ h1 =>
      simp only [map_smul, mul_smul_comm]
      rw [MeasureTheory.integral_smul, h1]
      simp only [Complex.real_smul, smul_eq_mul]
      push_cast; ring
  | zero => simp
  | add x z _ _ h1 h2 =>
    simp only [map_add, add_mul, LinearMap.add_apply]
    rw [MeasureTheory.integral_add (hci _ _) (hci _ _), h1, h2]
    push_cast; ring
  | smul r x _ h1 =>
    simp only [map_smul, LinearMap.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc]
    rw [MeasureTheory.integral_const_mul, h1]
    simp only [smul_eq_mul]
    push_cast; ring
theorem ee_HH (a b c n : ℕ) (h : a+2*b+3*c = n) : ee a b c ∈ HH n := Submodule.subset_span ⟨a, b, c, h, rfl⟩
theorem UU_HH (n : ℕ) (x : MM) (hx : x ∈ HH n) : UU x ∈ HH (n+1) := by
  unfold HH at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, c, h, rfl⟩ := hx
    rw [UU_ee]
    rcases a with _|a <;> rcases b with _|b <;> simp only [upv] <;>
      refine Submodule.add_mem _ (Submodule.add_mem _ (ee_HH _ _ _ _ (by omega)) ?_) ?_ <;>
      first | exact Submodule.zero_mem _ | exact ee_HH _ _ _ _ (by omega)
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul r x _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
theorem U2_HH (n : ℕ) (x : MM) (hx : x ∈ HH n) : U2 x ∈ HH (n+1) := by
  unfold HH at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, c, h, rfl⟩ := hx
    rw [U2_ee]
    rcases a with _|a <;> simp only [up2v] <;>
      refine Submodule.add_mem _ (ee_HH _ _ _ _ (by omega)) ?_ <;>
      first | exact Submodule.zero_mem _ | exact ee_HH _ _ _ _ (by omega)
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul r x _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
theorem UU_it_HH (k n : ℕ) (x : MM) (hx : x ∈ HH n) : (UU^k) x ∈ HH (n+k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact UU_HH _ _ ih
theorem U2_it_HH (k n : ℕ) (x : MM) (hx : x ∈ HH n) : (U2^k) x ∈ HH (n+k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact U2_HH _ _ ih
theorem JJ_BB (m : ℕ) : JJ m = 24*Real.pi^2 * BB ((UU^m) (ee 0 0 0)) ((UU^m) (ee 0 0 0)) := by
  have h0 := UU_it_HH m 0 _ (ee_HH 0 0 0 0 rfl)
  have h := orth _ _ _ h0 h0
  have e : ∀ p : ℝ × ℝ, (starRingEnd ℂ) (Ev (zz p.1) (zz p.2) ((UU^m) (ee 0 0 0))) * Ev (zz p.1) (zz p.2) ((UU^m) (ee 0 0 0)) = ((GG p^m * VV p : ℝ) : ℂ) := by
    intro p
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
    congr 1
    rw [Ev_iter, Ev_ee, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm m 2, pow_mul, e1_sq]
    simp only [zero_add]
    rw [del_sq]
  simp_rw [e] at h
  rw [integral_complex_ofReal] at h
  unfold JJ
  exact_mod_cast h
theorem pow_diff (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (i : ℕ) : ‖z^i - w^i‖ ≤ i * ‖z-w‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show z^(i+1) - w^(i+1) = z * (z^i - w^i) + (z-w)*w^i by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, hz, hw]
    push_cast; linarith [ih, one_pow (M := ℝ) i, mul_one ‖z-w‖, show ‖z-w‖ * 1^i = ‖z-w‖ by rw [one_pow, mul_one]]
noncomputable def SS (z : ℂ) (n : ℕ) : ℂ := ∑ i ∈ Finset.range n, z^i
theorem SS_norm (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) : ‖SS z n‖ ≤ n := by
  unfold SS
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, hz]
theorem SS_diff (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (n : ℕ) : ‖SS z n - SS w n‖ ≤ n * n * ‖z-w‖ := by
  unfold SS
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ Finset.range n, ‖z^i - w^i‖ ≤ n * ‖z-w‖ := by
    intro i hi
    have hi : (i:ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hi).le
    exact (pow_diff z w hz hw i).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_assoc]
theorem AA_bound (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (A B : ℕ) :
    ‖AA z w A B 0‖ ≤ (A*B*(A+B) : ℝ) * ‖AA z w 2 1 0‖ := by
  have g1 : ∀ (x : ℂ) (n : ℕ), x^n - 1 = SS x n * (x-1) := fun x n => (geom_sum_mul x n).symm
  have e : AA z w A B 0 = ((z-1)*(w-1)) * (SS z A * (SS w B - SS z B) + SS z B * (SS z A - SS w A)) := by
    have : AA z w A B 0 = (z^A-1)*(w^B-1) - (z^B-1)*(w^A-1) := by unfold AA; ring
    rw [this, g1, g1, g1, g1]; ring
  rw [e, AA_del, norm_mul]
  have h1 := SS_norm z hz A
  have h2 := SS_norm z hz B
  have h3 := SS_diff w z hw hz B
  have h4 := SS_diff z w hz hw A
  rw [norm_sub_rev w z] at h3
  have h5 : ‖SS z A * (SS w B - SS z B) + SS z B * (SS z A - SS w A)‖ ≤ A * (B*B*‖z-w‖) + B * (A*A*‖z-w‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul h1 h3 (norm_nonneg _) (by positivity)) (mul_le_mul h2 h4 (norm_nonneg _) (by positivity))
  refine (mul_le_mul_of_nonneg_left h5 (norm_nonneg _)).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_mul]; ring
theorem U2_bound (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (k : ℕ) : ∀ a b : ℕ,
    ‖Ev z w ((U2^k) (ee a b 0))‖ ≤ 2^k * (2*((a:ℝ)+2*b+k+2)^3) * ‖AA z w 2 1 0‖ := by
  induction k with
  | zero =>
    intro a b
    rw [pow_zero, Module.End.one_apply, Ev_ee]
    refine (AA_bound z w hz hw _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    push_cast
    have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
    have hb : (0:ℝ) ≤ b := Nat.cast_nonneg b
    have h1 : ((a:ℝ)+b+0+2)*(b+0+1) ≤ ((a:ℝ)+2*b+0+2)*((a:ℝ)+2*b+0+2) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 := mul_le_mul h1 (show ((a:ℝ)+b+0+2)+(b+0+1) ≤ 2*((a:ℝ)+2*b+0+2) by linarith) (by positivity) (by positivity)
    refine h2.trans (le_of_eq ?_)
    ring
  | succ k ih =>
    intro a b
    rw [pow_succ, Module.End.mul_apply, U2_ee]
    have h2 : ‖Ev z w ((U2^k) (match a with | 0 => 0 | a+1 => ee a (b+1) 0))‖ ≤ 2^k * (2*((a:ℝ)+2*b+(k+1:ℕ)+2)^3) * ‖AA z w 2 1 0‖ := by
      rcases a with _|a
      · simp only [map_zero, norm_zero]; positivity
      · have := ih a (b+1)
        rw [show (a:ℝ)+2*(b+1:ℕ)+k+2 = (a+1:ℕ)+2*b+(k+1:ℕ)+2 by push_cast; ring] at this
        exact this
    have h1 := ih (a+1) b
    rw [show ((a+1:ℕ):ℝ)+2*b+k+2 = (a:ℝ)+2*b+(k+1:ℕ)+2 by push_cast; ring] at h1
    simp only [up2v, map_add]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    ring
theorem init_BB (m g : ℕ) (hg : g ≤ m) : BB ((UU^m) (ee 0 0 0)) ((UU^(m-g)) ((U2^g) (ee 0 0 0))) ≤
    6 * (2^g * ((g:ℝ)+2)^3) * BB ((UU^((2*m-g)/2)) (ee 0 0 0)) ((UU^((2*m-g)/2)) (ee 0 0 0)) := by
  have h0 := UU_it_HH m 0 _ (ee_HH 0 0 0 0 rfl)
  have h1 := UU_it_HH (m-g) _ _ (U2_it_HH g 0 _ (ee_HH 0 0 0 0 rfl))
  rw [show 0+g+(m-g) = 0+m by omega] at h1
  have h := orth _ _ _ h0 h1
  set k := (2*m-g)/2 with hk
  have hpi := Real.pi_pos
  have hJ := JJ_BB k
  have hn := congrArg norm h
  have hb : ‖∫ p in SQ, (starRingEnd ℂ) (Ev (zz p.1) (zz p.2) ((UU^m) (ee 0 0 0))) * Ev (zz p.1) (zz p.2) ((UU^(m-g)) ((U2^g) (ee 0 0 0)))‖
      ≤ ∫ p in SQ, (6 * (2^g * ((g:ℝ)+2)^3)) * (GG p^k * VV p) := by
    apply MeasureTheory.norm_integral_le_of_norm_le
    · have hc : Continuous (fun p : ℝ × ℝ => (6 * (2^g * ((g:ℝ)+2)^3)) * (GG p^k * VV p)) := by
        unfold GG VV; fun_prop
      exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    · filter_upwards with p
      have hz := zz_norm p.1
      have hw := zz_norm p.2
      have hu := U2_bound _ _ hz hw g 0 0
      rw [norm_mul, RCLike.norm_conj, Ev_iter, Ev_iter, norm_mul, norm_mul, norm_pow, norm_pow, Ev_ee]
      simp only [zero_add]
      have hd := del_sq p
      have he := e1_sq p
      have h3 : ‖zz p.1 + zz p.2 + 1‖ ≤ 3 := by
        refine (norm_add_le _ _).trans ?_
        have := norm_add_le (zz p.1) (zz p.2)
        rw [hz, hw] at this
        rw [norm_one]; linarith
      set E := ‖zz p.1 + zz p.2 + 1‖
      set N := ‖AA (zz p.1) (zz p.2) 2 1 0‖
      have hE : 0 ≤ E := norm_nonneg _
      have hN : 0 ≤ N := norm_nonneg _
      have hp : E^m * E^(m-g) ≤ 3 * GG p^k := by
        rw [← pow_add, ← he, ← pow_mul]
        rcases Nat.even_or_odd' (2*m-g) with ⟨r, hr | hr⟩
        · rw [show m + (m-g) = 2*k by omega]
          have : 0 ≤ E^(2*k) := by positivity
          linarith
        · rw [show m + (m-g) = 2*k+1 by omega, pow_succ]
          have : 0 ≤ E^(2*k) := by positivity
          nlinarith
      have hu' : ‖Ev (zz p.1) (zz p.2) ((U2^g) (ee 0 0 0))‖ ≤ 2^g * (2*((g:ℝ)+2)^3) * N := by
        refine hu.trans (le_of_eq ?_)
        push_cast; ring
      calc E^m * N * (E^(m-g) * ‖Ev (zz p.1) (zz p.2) ((U2^g) (ee 0 0 0))‖) ≤ E^m * N * (E^(m-g) * (2^g * (2*((g:ℝ)+2)^3) * N)) := by gcongr
        _ = (E^m * E^(m-g)) * ((2^g * (2*((g:ℝ)+2)^3)) * N^2) := by ring
        _ ≤ (3 * GG p^k) * ((2^g * (2*((g:ℝ)+2)^3)) * N^2) := by gcongr
        _ = _ := by rw [hd]; ring
  rw [hn, MeasureTheory.integral_const_mul] at hb
  change _ ≤ _ * JJ k at hb
  rw [hJ, norm_mul, Complex.norm_real] at hb
  have hh : ‖24*(Real.pi:ℂ)^2‖ = 24*Real.pi^2 := by
    rw [show 24*(Real.pi:ℂ)^2 = ((24*Real.pi^2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hh] at hb
  have hf := Real.le_norm_self (BB ((UU^m) (ee 0 0 0)) ((UU^(m-g)) ((U2^g) (ee 0 0 0))))
  have hpp : 0 < 24*Real.pi^2 := by positivity
  refine le_of_mul_le_mul_left ?_ hpp
  refine (mul_le_mul_of_nonneg_left hf hpp.le).trans (hb.trans (le_of_eq ?_))
  ring
theorem mem_avS {m : ℕ} (σ : Perm m) : σ ∈ avS m ↔ ¬ Pr4 σ := by
  classical
  unfold avS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply not_congr
  constructor
  · rintro ⟨pos, h⟩
    have a : (0:Fin 4) < 1 := by decide
    have b : (1:Fin 4) < 2 := by decide
    have c : (2:Fin 4) < 3 := by decide
    exact ⟨pos 0, pos 1, pos 2, pos 3, pos.strictMono a, pos.strictMono b, pos.strictMono c, h a, h b, h c⟩
  · rintro ⟨i, j, k, l, h1, h2, h3, h4, h5, h6⟩
    have hs : StrictMono (![i,j,k,l] : Fin 4 → Fin m) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t; fin_cases t
      · exact h1
      · exact h2
      · exact h3
    refine ⟨OrderEmbedding.ofStrictMono _ hs, ?_⟩
    apply Fin.strictMono_iff_lt_succ.mpr
    intro t; fin_cases t
    · exact h4
    · exact h5
    · exact h6
theorem noTri_iff {m : ℕ} (σ : Perm m) (g : ℕ) : noTri σ 0 g ↔ ¬ Pr3 σ g := by
  unfold noTri Pr3
  apply not_congr
  constructor
  · rintro ⟨i,j,k,a,b,c,d,e,f⟩; exact ⟨i,j,k,a,b,c,d,by omega⟩
  · rintro ⟨i,j,k,a,b,c,d,e⟩; exact ⟨i,j,k,a,b,c,d,by omega,by omega⟩
theorem nt_cG (m g : ℕ) : ntCount m 0 g = cG m 0 g := by
  classical
  unfold ntCount cG
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_avS, noTri_iff]
  unfold Gd
  have : ¬ Pr2 σ 0 := by rintro ⟨i,j,a,b,c⟩; omega
  tauto
theorem f_cG (m : ℕ) : increasingAvoidance m 3 = cG m 0 0 := by
  classical
  rw [← avS_card]
  unfold cG
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_avS]
  unfold Gd
  have : ¬ Pr2 σ 0 := by rintro ⟨i,j,a,b,c⟩; omega
  have : ¬ Pr3 σ 0 := by rintro ⟨i,j,k,a,b,c,d,e⟩; omega
  tauto
theorem f_pos (m : ℕ) : 1 ≤ increasingAvoidance m 3 := by
  rw [← avS_card]
  apply Finset.card_pos.mpr
  refine ⟨Fin.revPerm, ?_⟩
  rw [mem_avS]
  rintro ⟨i,j,k,l,a,b,c,d,e,f⟩
  have : (Fin.revPerm j : Fin m) < Fin.revPerm i := by simpa using a
  have : ((Fin.revPerm j : Fin m) : ℕ) < (Fin.revPerm i : Fin m) := this
  omega
theorem dl_ne {m : ℕ} (σ : Perm (m+1)) (j : Fin m) : σ ((σ.symm 0).succAbove j) ≠ 0 := by
  intro h
  have : (σ.symm 0).succAbove j = σ.symm 0 := (σ.symm_apply_apply _).symm.trans (congrArg σ.symm h)
  exact Fin.succAbove_ne _ _ this
noncomputable def dl {m : ℕ} (σ : Perm (m+1)) : Perm m :=
  Equiv.ofBijective (fun j => (σ ((σ.symm 0).succAbove j)).pred (dl_ne σ j)) ((Finite.injective_iff_bijective).mp (by
    intro a b h
    have h := Fin.pred_inj.mp h
    exact Fin.succAbove_right_injective (σ.injective h)))
theorem dl_val {m : ℕ} (σ : Perm (m+1)) (j : Fin m) : (σ ((σ.symm 0).succAbove j) : ℕ) = dl σ j + 1 := by
  unfold dl
  have := dl_ne σ j
  have h2 : (σ ((σ.symm 0).succAbove j) : ℕ) ≠ 0 := fun h => this (Fin.ext h)
  simp only [Equiv.ofBijective_apply, Fin.val_pred]
  omega
theorem dl_inj {m : ℕ} : Function.Injective (fun σ : Perm (m+1) => (σ.symm 0, dl σ)) := by
  intro σ τ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  ext x
  by_cases hx : x = σ.symm 0
  · have e1 : σ x = 0 := by rw [hx]; simp
    have e2 : τ x = 0 := by rw [hx, h1]; simp
    rw [e1, e2]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx
    rw [dl_val σ j, h1, dl_val τ j, h2]
theorem nt_step (m a g : ℕ) : ntCount (m+1) (a+1) g ≤ (m+1) * ntCount m a g := by
  classical
  unfold ntCount
  have : ((Finset.univ : Finset (Fin (m+1))) ×ˢ ((avS m).filter (fun σ => noTri σ a g))).card = (m+1) * ((avS m).filter (fun σ => noTri σ a g)).card := by
    rw [Finset.card_product]; simp
  rw [← this]
  apply Finset.card_le_card_of_injOn (fun σ : Perm (m+1) => (σ.symm 0, dl σ)) _ dl_inj.injOn
  intro σ hσ
  have hσ := Finset.mem_filter.mp (Finset.mem_coe.mp hσ)
  apply Finset.mem_coe.mpr
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · change dl σ ∈ avS m
    rw [mem_avS]
    have h1 := (mem_avS σ).mp hσ.1
    rintro ⟨i,j,k,l,a,b,c,d,e,f⟩
    apply h1
    have vi := dl_val σ i
    have vj := dl_val σ j
    have vk := dl_val σ k
    have vl := dl_val σ l
    exact ⟨_, _, _, _, Fin.strictMono_succAbove (σ.symm 0) a, Fin.strictMono_succAbove (σ.symm 0) b, Fin.strictMono_succAbove (σ.symm 0) c, by omega, by omega, by omega⟩
  · change noTri (dl σ) a g
    rintro ⟨i,j,k,b,c,d,e,f,h⟩
    apply hσ.2
    have vi := dl_val σ i
    have vj := dl_val σ j
    have vk := dl_val σ k
    have d' : (dl σ i : ℕ) < dl σ j := d
    have e' : (dl σ j : ℕ) < dl σ k := e
    refine ⟨_, _, _, Fin.strictMono_succAbove (σ.symm 0) b, Fin.strictMono_succAbove (σ.symm 0) c, ?_, ?_, by omega, by omega⟩
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
theorem nt_steps (a : ℕ) : ∀ m g : ℕ, a ≤ m → ntCount m a g ≤ (m+1)^a * ntCount (m-a) 0 g := by
  induction a with
  | zero => intro m g _; simp
  | succ a ih =>
    intro m g h
    obtain ⟨m, rfl⟩ : ∃ r, m = r+1 := ⟨m-1, by omega⟩
    have h1 := nt_step m a g
    have h2 := ih m g (by omega)
    rw [show m+1-(a+1) = m-a by omega]
    calc ntCount (m+1) (a+1) g ≤ (m+1) * ((m+1)^a * ntCount (m-a) 0 g) := h1.trans (Nat.mul_le_mul_left _ h2)
      _ = (m+1)^(a+1) * ntCount (m-a) 0 g := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
theorem f_BB (m : ℕ) : (increasingAvoidance m 3 : ℝ) = BB ((UU^m) (ee 0 0 0)) ((UU^m) (ee 0 0 0)) := by
  rw [f_cG, cG_main m 0 0 (le_refl 0) (Nat.zero_le m)]
  simp [RR]
theorem f_JJ (m : ℕ) : JJ m = 24*Real.pi^2 * (increasingAvoidance m 3 : ℝ) := by rw [f_BB, JJ_BB]
theorem regev_d3 :
    Filter.Tendsto (fun n : ℕ => (increasingAvoidance n 3 : ℝ) /
      scale (81*Real.sqrt 3/(16*Real.pi)) 9 4 n) Filter.atTop (nhds 1) := by
  have hA := JJ_lim
  rw [LL_val] at hA
  have hpi := Real.pi_pos
  have h3 : (0:ℝ) < Real.sqrt 3 := by positivity
  have h := hA.div_const (243 * Real.sqrt 3 * Real.pi / 2)
  rw [div_self (by positivity)] at h
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs : scale (81*Real.sqrt 3/(16*Real.pi)) 9 4 n = 81*Real.sqrt 3/(16*Real.pi) * 9^n / (n:ℝ)^4 := by
    unfold scale
    rw [Real.rpow_neg hn0.le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  rw [f_JJ, hs]
  field_simp
  try ring
theorem regev_lower : ∃ K : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
    (9:ℝ)^n / ((n:ℝ)+1)^4 ≤ K * (increasingAvoidance n 3 : ℝ) := by
  set c := 81*Real.sqrt 3/(16*Real.pi) with hc
  have hc0 : 0 < c := by
    have : (0:ℝ) < Real.sqrt 3 := by positivity
    have := Real.pi_pos
    positivity
  refine ⟨2 / c, ?_⟩
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (1/2:ℝ) < (increasingAvoidance n 3 : ℝ) / scale c 9 4 n :=
    regev_d3.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hn1
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hs : scale c 9 4 n = c * 9^n / (n:ℝ)^4 := by
    unfold scale
    rw [Real.rpow_neg (by linarith), show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    field_simp
  rw [hs] at hn
  have hpos : (0:ℝ) < c * 9^n / (n:ℝ)^4 := by positivity
  rw [lt_div_iff₀ hpos] at hn
  have h1 : (9:ℝ)^n / ((n:ℝ)+1)^4 ≤ 9^n / (n:ℝ)^4 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h2 : (9:ℝ)^n / (n:ℝ)^4 = (2/c) * (1/2 * (c * 9^n / (n:ℝ)^4)) := by
    field_simp
  rw [h2] at h1
  have h3 : (0:ℝ) ≤ 2/c := by positivity
  nlinarith

theorem regev_upper : ∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ,
    (increasingAvoidance m 3 : ℝ) ≤ A * ((9:ℝ)^m / ((m:ℝ)+1)^4) := by
  set c := 81*Real.sqrt 3/(16*Real.pi) with hc
  have hc0 : 0 < c := by
    have : (0:ℝ) < Real.sqrt 3 := by positivity
    have := Real.pi_pos
    positivity
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (increasingAvoidance n 3 : ℝ) / scale c 9 4 n < 2 :=
    regev_d3.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop 1))
  set A0 := ∑ m ∈ Finset.range N, (increasingAvoidance m 3 : ℝ) / ((9:ℝ)^m / ((m:ℝ)+1)^4)
  have hA0 : 0 ≤ A0 := Finset.sum_nonneg (fun m _ => by positivity)
  refine ⟨A0 + 32 * c, by positivity, fun m => ?_⟩
  have hX : (0:ℝ) < (9:ℝ)^m / ((m:ℝ)+1)^4 := by positivity
  rcases lt_or_ge m N with hm | hm
  · have : (increasingAvoidance m 3 : ℝ) / ((9:ℝ)^m / ((m:ℝ)+1)^4) ≤ A0 :=
      Finset.single_le_sum (f := fun m => (increasingAvoidance m 3 : ℝ) / ((9:ℝ)^m / ((m:ℝ)+1)^4))
        (fun m _ => by positivity) (Finset.mem_range.mpr hm)
    rw [div_le_iff₀ hX] at this
    nlinarith
  · obtain ⟨h1, h2⟩ := hN m hm
    have hn' : (1:ℝ) ≤ m := by exact_mod_cast h2
    have hs : scale c 9 4 m = c * 9^m / (m:ℝ)^4 := by
      unfold scale
      rw [Real.rpow_neg (by linarith), show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    rw [hs] at h1
    have hpos : (0:ℝ) < c * 9^m / (m:ℝ)^4 := by positivity
    rw [div_lt_iff₀ hpos] at h1
    have h3 : c * 9^m / (m:ℝ)^4 ≤ 16 * c * ((9:ℝ)^m / ((m:ℝ)+1)^4) := by
      have hm4 : ((m:ℝ)+1)^4 ≤ 16 * (m:ℝ)^4 := by
        have : (m:ℝ) + 1 ≤ 2 * m := by linarith
        have := pow_le_pow_left₀ (by positivity) this 4
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      have e : 16 * c * ((9:ℝ)^m / ((m:ℝ)+1)^4) * (m:ℝ)^4 = c * 9^m * (16 * (m:ℝ)^4 / ((m:ℝ)+1)^4) := by
        field_simp
      rw [e]
      have : 1 ≤ 16 * (m:ℝ)^4 / ((m:ℝ)+1)^4 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h9 : 0 < c * 9^m := by positivity
      nlinarith
    nlinarith

theorem allowed_no_inc5 {n : ℕ} (p : Perm n) (hp : Allowed p 4 3) :
    ¬ ∃ pos : Fin 5 ↪o Fin n, StrictMono (fun i => p (pos i)) := by
  rintro ⟨pos, hpos⟩
  have h := hp pos (fun a b hab => hpos (Fin.castSucc_lt_castSucc_iff.mpr hab))
  have : (Finset.univ.filter (fun i : Fin 5 => p (pos i) < p (pos (Fin.last 4)))) =
      Finset.univ.filter (fun i : Fin 5 => i < Fin.last 4) := by
    ext i; simp [hpos.lt_iff_lt]
  rw [this] at h
  revert h; decide

/-- the first k entries of p contain 1234 -/
def PC {N : ℕ} (p : Perm N) (k : ℕ) : Prop :=
  ∃ pos : Fin 4 ↪o Fin N, StrictMono (fun i => p (pos i)) ∧ ∀ i, (pos i : ℕ) < k

/-- WRITTEN_PROOF §2: after a witness (a,b,c) and the rank-4 entry d, every later entry e lies
strictly between the 2nd and 3rd witness values. -/
theorem allowed_band {N : ℕ} (p : Perm N) (hp : Allowed p 4 3) (a b c d e : Fin N)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (v1 : p a < p b) (v2 : p b < p c) (v3 : p c < p d) :
    p b < p e ∧ p e < p c := by
  let f : Fin 5 → Fin N := ![a, b, c, d, e]
  have hf : StrictMono f := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
    · exact hde
  have h0 := hp (OrderEmbedding.ofStrictMono f hf) (by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact v1
    · exact v2
    · exact v3)
  have h : (Finset.univ.filter (fun i : Fin 5 => p (f i) < p (f (Fin.last 4)))).card + 1 = 3 := by
    convert h0 <;> rfl
  have hne : ∀ x, x ≠ e → p x ≠ p e := fun x hx h => hx (p.injective h)
  constructor
  · by_contra hlt
    rw [not_lt] at hlt
    have hlt' : p e < p b := lt_of_le_of_ne hlt (hne b (ne_of_lt (hbc.trans (hcd.trans hde)))).symm
    have hsub : (Finset.univ.filter (fun i : Fin 5 => p (f i) < p (f (Fin.last 4)))) ⊆ {0} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      fin_cases i
      · simp
      · exact absurd hi (not_lt.mpr hlt'.le)
      · exact absurd hi (not_lt.mpr (hlt'.trans v2).le)
      · exact absurd hi (not_lt.mpr ((hlt'.trans v2).trans v3).le)
      · exact absurd hi (lt_irrefl _)
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  · by_contra hlt
    rw [not_lt] at hlt
    have hlt' : p c < p e := lt_of_le_of_ne hlt (hne c (ne_of_lt (hcd.trans hde)))
    have hsub : ({0, 1, 2} : Finset (Fin 5)) ⊆ (Finset.univ.filter (fun i : Fin 5 => p (f i) < p (f (Fin.last 4)))) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact (v1.trans v2).trans hlt'
      · exact v2.trans hlt'
      · exact hlt'
    have := Finset.card_le_card hsub
    have h3 : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
    rw [h3] at this
    omega

/-- WRITTEN_PROOF §2: the later tail avoids 123 and 132: after an increasing pair, every later
entry is below the first entry of the pair. -/
theorem allowed_tail {N : ℕ} (p : Perm N) (hp : Allowed p 4 3) (a b c d t1 t2 t3 : Fin N)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd1 : d < t1) (h12 : t1 < t2) (h23 : t2 < t3)
    (v1 : p a < p b) (v2 : p b < p c) (v3 : p c < p d) (w : p t1 < p t2) :
    p t3 < p t1 := by
  have hb1 := (allowed_band p hp a b c d t1 hab hbc hcd hd1 v1 v2 v3).1
  exact (allowed_band p hp a b t1 t2 t3 hab (hbc.trans (hcd.trans hd1)) h12 h23 v1 hb1 w).2

theorem cut_witness {N : ℕ} (p : Perm N) (m : ℕ) (h1 : ¬ PC p m) (h2 : PC p (m+1)) :
    ∃ pos : Fin 4 ↪o Fin N, StrictMono (fun i => p (pos i)) ∧ (∀ i, (pos i : ℕ) ≤ m) ∧
      (pos 3 : ℕ) = m := by
  obtain ⟨pos, hpos, hlt⟩ := h2
  refine ⟨pos, hpos, fun i => Nat.lt_succ_iff.mp (hlt i), ?_⟩
  have h3 := Nat.lt_succ_iff.mp (hlt 3)
  by_contra hne
  apply h1
  refine ⟨pos, hpos, fun i => ?_⟩
  have : pos i ≤ pos 3 := pos.monotone (Fin.le_last i)
  have : (pos i : ℕ) ≤ pos 3 := this
  omega

/-- allowed perms of length n+1 whose first rank-4 entry is at position m (front length m) -/
noncomputable def cutCount (n m : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Perm (n+1) => Allowed p 4 3 ∧ ¬ PC p m ∧ PC p (m+1))).card

theorem bad_le_cut_sum (n : ℕ) : badCount n ≤ ∑ m ∈ Finset.range n, cutCount n m := by
  classical
  unfold badCount cutCount
  refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
  intro p hp
  obtain ⟨hA, pos, hpos⟩ := (Finset.mem_filter.mp hp).2
  have hex : ∃ k, PC p k := ⟨n, pos.trans Fin.castSuccOrderEmb, hpos, fun i => (pos i).isLt⟩
  have hn : PC p n := ⟨pos.trans Fin.castSuccOrderEmb, hpos, fun i => (pos i).isLt⟩
  have h0 : ¬ PC p 0 := by
    rintro ⟨q, _, hq⟩; exact absurd (hq 0) (Nat.not_lt_zero _)
  have hle : Nat.find hex ≤ n := Nat.find_min' hex hn
  have hspec : PC p (Nat.find hex) := Nat.find_spec hex
  have hpos0 : Nat.find hex ≠ 0 := by
    intro h; rw [h] at hspec; exact h0 hspec
  rw [Finset.mem_biUnion]
  refine ⟨Nat.find hex - 1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, hA, ?_, ?_⟩
  · exact Nat.find_min hex (by omega)
  · rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]; exact hspec

/-- standardization of the first m entries of p -/
noncomputable def frontG {N : ℕ} (p : Perm N) (m : ℕ) (hm : m ≤ N) (j : Fin m) : Fin m :=
  ⟨(Finset.univ.filter (fun i : Fin m => p (Fin.castLE hm i) < p (Fin.castLE hm j))).card, by
    calc _ < (Finset.univ : Finset (Fin m)).card := by
          apply Finset.card_lt_card
          refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
          have := h (Finset.mem_univ j)
          simp at this
      _ = m := by simp⟩

theorem frontG_lt {N : ℕ} (p : Perm N) (m : ℕ) (hm : m ≤ N) (a b : Fin m)
    (h : p (Fin.castLE hm a) < p (Fin.castLE hm b)) : frontG p m hm a < frontG p m hm b := by
  show (Finset.univ.filter (fun i : Fin m => p (Fin.castLE hm i) < p (Fin.castLE hm a))).card <
    (Finset.univ.filter (fun i : Fin m => p (Fin.castLE hm i) < p (Fin.castLE hm b))).card
  apply Finset.card_lt_card
  refine ⟨?_, fun hs => ?_⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_trans hi h
  · have : a ∈ Finset.univ.filter (fun i : Fin m => p (Fin.castLE hm i) < p (Fin.castLE hm b)) := by
      simp [h]
    have := hs this
    simp at this

theorem frontG_lt_iff {N : ℕ} (p : Perm N) (m : ℕ) (hm : m ≤ N) (a b : Fin m) :
    frontG p m hm a < frontG p m hm b ↔ p (Fin.castLE hm a) < p (Fin.castLE hm b) := by
  constructor
  · intro h
    rcases lt_trichotomy (p (Fin.castLE hm a)) (p (Fin.castLE hm b)) with h1 | h1 | h1
    · exact h1
    · have : a = b := Fin.castLE_injective hm (p.injective h1)
      subst this; exact absurd h (lt_irrefl _)
    · exact absurd (frontG_lt p m hm b a h1) (not_lt.mpr h.le)
  · exact frontG_lt p m hm a b

theorem frontG_inj {N : ℕ} (p : Perm N) (m : ℕ) (hm : m ≤ N) : Function.Injective (frontG p m hm) := by
  intro a b h
  by_contra hne
  rcases lt_or_gt_of_ne (fun e => hne (Fin.castLE_injective hm (p.injective e))) with h1 | h1
  · exact absurd h (frontG_lt p m hm a b h1).ne
  · exact absurd h (frontG_lt p m hm b a h1).ne'

noncomputable def frontP {N : ℕ} (p : Perm N) (m : ℕ) (hm : m ≤ N) : Perm m :=
  Equiv.ofBijective (frontG p m hm) ((Finite.injective_iff_bijective).mp (frontG_inj p m hm))

theorem frontP_avoid {N : ℕ} (p : Perm N) (m : ℕ) (hm : m ≤ N) (h : ¬ PC p m) :
    ¬ ∃ pos : Fin (3+1) ↪o Fin m, StrictMono (fun i => frontP p m hm (pos i)) := by
  rintro ⟨pos, hpos⟩
  apply h
  refine ⟨pos.trans (Fin.castLEOrderEmb hm), ?_, fun i => (pos i).isLt⟩
  intro a b hab
  have := hpos hab
  simp only [frontP, Equiv.ofBijective_apply] at this
  exact (frontG_lt_iff p m hm _ _).mp this

theorem frontP_apply {N : ℕ} (p : Perm N) (m : ℕ) (hm : m ≤ N) (j : Fin m) :
    frontP p m hm j = frontG p m hm j := rfl

theorem frontSet_rank {N : ℕ} (p : Perm N) (m : ℕ) (hm : m ≤ N) (i : Fin m) :
    (((Finset.univ : Finset (Fin m)).image (fun j => p (Fin.castLE hm j))).filter
      (fun v => v < p (Fin.castLE hm i))).card = (frontP p m hm i : ℕ) := by
  rw [frontP_apply]
  show _ = (Finset.univ.filter (fun j : Fin m => p (Fin.castLE hm j) < p (Fin.castLE hm i))).card
  rw [Finset.filter_image]
  apply Finset.card_image_of_injective
  intro a b h
  exact Fin.castLE_injective hm (p.injective h)

theorem rank_inj {N : ℕ} (S : Finset (Fin N)) (v w : Fin N) (hv : v ∈ S) (hw : w ∈ S)
    (h : (S.filter (fun x => x < v)).card = (S.filter (fun x => x < w)).card) : v = w := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : (S.filter (fun x => x < v)).card < (S.filter (fun x => x < w)).card := by
      apply Finset.card_lt_card
      refine ⟨fun x hx => ?_, fun hs => ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hlt⟩
      · have := hs (Finset.mem_filter.mpr ⟨hv, hlt⟩); simp at this
    omega
  · have : (S.filter (fun x => x < w)).card < (S.filter (fun x => x < v)).card := by
      apply Finset.card_lt_card
      refine ⟨fun x hx => ?_, fun hs => ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hlt⟩
      · have := hs (Finset.mem_filter.mpr ⟨hw, hlt⟩); simp at this
    omega

theorem frontSet_sub {N : ℕ} (p q : Perm N) (m : ℕ) (hm : m ≤ N)
    (ht : ∀ j : Fin N, m ≤ (j : ℕ) → p j = q j) :
    (Finset.univ : Finset (Fin m)).image (fun j => p (Fin.castLE hm j)) ⊆
      (Finset.univ : Finset (Fin m)).image (fun j => q (Fin.castLE hm j)) := by
  intro v hv
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  rw [Finset.mem_image]
  by_cases hk : ((q.symm (p (Fin.castLE hm j)) : Fin N) : ℕ) < m
  · refine ⟨⟨_, hk⟩, Finset.mem_univ _, ?_⟩
    have : Fin.castLE hm ⟨_, hk⟩ = q.symm (p (Fin.castLE hm j)) := Fin.ext rfl
    rw [this, Equiv.apply_symm_apply]
  · exfalso
    have h1 := ht _ (not_lt.mp hk)
    rw [Equiv.apply_symm_apply] at h1
    have h2 := p.injective h1
    have : ((Fin.castLE hm j : Fin N) : ℕ) < m := j.isLt
    rw [← h2] at this
    exact hk this

/-- a permutation is determined by its standardized front and its tail values -/
theorem fiber_determined {N : ℕ} (p q : Perm N) (m : ℕ) (hm : m ≤ N)
    (hf : frontP p m hm = frontP q m hm) (ht : ∀ j : Fin N, m ≤ (j : ℕ) → p j = q j) : p = q := by
  have hS := le_antisymm (frontSet_sub p q m hm ht)
    (frontSet_sub q p m hm (fun j hj => (ht j hj).symm))
  ext x
  by_cases hx : (x : ℕ) < m
  · have hxe : x = Fin.castLE hm ⟨x, hx⟩ := Fin.ext rfl
    rw [hxe]
    set S := (Finset.univ : Finset (Fin m)).image (fun j => p (Fin.castLE hm j))
    have h1 := frontSet_rank p m hm ⟨x, hx⟩
    have h2 := frontSet_rank q m hm ⟨x, hx⟩
    rw [← hS] at h2
    rw [hf] at h1
    have := rank_inj S _ _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      (by rw [hS]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) (h1.trans h2.symm)
    rw [this]
  · exact congrArg Fin.val (ht x (not_lt.mp hx))

/-- number of allowed completions (length n+1, cut at m) of a given front σ -/
noncomputable def fiberCount (n m : ℕ) (hm : m ≤ n+1) (σ : Perm m) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Perm (n+1) => (Allowed p 4 3 ∧ ¬ PC p m ∧ PC p (m+1)) ∧
    frontP p m hm = σ)).card

/-- tail values of p from position m on -/
def tailVals {N : ℕ} (p : Perm N) (m : ℕ) : Fin (N - m) → Fin N :=
  fun t => p ⟨m + t, by omega⟩

/-- step b reduction: fiberCount is at most the number of possible tail-value sequences -/
theorem fiberCount_le (n m : ℕ) (hm : m ≤ n+1) (σ : Perm m)
    (T : Finset (Fin (n+1-m) → Fin (n+1)))
    (hT : ∀ p : Perm (n+1), (Allowed p 4 3 ∧ ¬ PC p m ∧ PC p (m+1)) → frontP p m hm = σ →
      tailVals p m ∈ T) :
    fiberCount n m hm σ ≤ T.card := by
  classical
  unfold fiberCount
  apply Finset.card_le_card_of_injOn (fun p => tailVals p m)
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    exact hT p hp'.1 hp'.2
  · intro p hp q hq h
    have hp' := (Finset.mem_filter.mp hp).2.2
    have hq' := (Finset.mem_filter.mp hq).2.2
    apply fiber_determined p q m hm (hp'.trans hq'.symm)
    intro j hj
    have := congrFun h ⟨j - m, by omega⟩
    simp only [tailVals] at this
    have e : (⟨m + (j - m), by omega⟩ : Fin (n+1)) = j := Fin.ext (by simp; omega)
    rw [e] at this
    exact this

theorem cut_eq_fiber_sum (n m : ℕ) (hm : m ≤ n+1) :
    cutCount n m = ∑ σ ∈ (Finset.univ.filter (fun σ : Perm m =>
      ¬ ∃ pos : Fin (3+1) ↪o Fin m, StrictMono (fun i => σ (pos i)))), fiberCount n m hm σ := by
  classical
  unfold cutCount fiberCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => frontP p m hm)]
  · apply Finset.sum_congr rfl
    intro σ _
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · intro p hp
    have := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, frontP_avoid p m hm this.2.1⟩

theorem perm_eq_of_cmp {N : ℕ} (p q : Perm N) (h : ∀ i j, p i < p j → q i < q j) : p = q := by
  have hf : StrictMono (fun x => q (p.symm x)) := by
    intro a b hab
    apply h
    simpa using hab
  have h1 : (fun x => q (p.symm x)) = id := by
    apply (StrictMono.range_inj hf strictMono_id).mp
    rw [Set.range_id]
    exact (p.symm.trans q).surjective.range_eq
  ext i
  have := congrFun h1 (p i)
  simp only [Equiv.symm_apply_apply, id] at this
  rw [this]

theorem card_sym_le (B : Finset ℕ) (k : ℕ) : (B.sym k).card ≤ Nat.multichoose B.card k := by
  classical
  have h1 : B.sym k ⊆ (Finset.univ : Finset (Sym {x // x ∈ B} k)).image (Sym.map Subtype.val) := by
    intro s hs
    rw [Finset.mem_sym_iff] at hs
    rw [Finset.mem_image]
    refine ⟨s.attach.map (fun x => ⟨x.1, hs _ x.2⟩), Finset.mem_univ _, ?_⟩
    rw [Sym.map_map]
    exact Sym.attach_map_coe s
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Sym.card_sym_eq_multichoose, Fintype.card_coe]

theorem tail_bits {k N : ℕ} (w : Fin k → Fin N) (hinj : Function.Injective w)
    (hw : ∀ t1 t2 t3, t1 < t2 → t2 < t3 → w t1 < w t2 → w t3 < w t1) (t1 t2 : Fin k) (h12 : t1 < t2) :
    w t1 < w t2 ↔ ((∃ t, t1 < t ∧ w t1 < w t) ∧ (¬ ∃ t, t2 < t ∧ w t2 < w t) ∧
      ∀ t, t1 < t → t < t2 → ∃ t', t < t' ∧ w t < w t') := by
  have fwd : ∀ t1 t2, t1 < t2 → w t1 < w t2 → ((¬ ∃ t, t2 < t ∧ w t2 < w t) ∧
      ∀ t, t1 < t → t < t2 → ∃ t', t < t' ∧ w t < w t') := by
    intro t1 t2 h12 h
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, hwt⟩
      exact absurd (hw t1 t2 t h12 ht h) (not_lt.mpr (h.trans hwt).le)
    · intro t h1 h2
      refine ⟨t2, h2, ?_⟩
      rcases lt_trichotomy (w t1) (w t) with h3 | h3 | h3
      · exact absurd (hw t1 t t2 h1 h2 h3) (not_lt.mpr h.le)
      · exact absurd (hinj h3) h1.ne
      · exact h3.trans h
  constructor
  · intro h
    exact ⟨⟨t2, h12, h⟩, fwd t1 t2 h12 h⟩
  · rintro ⟨⟨t, ht, hwt⟩, hb2, hb⟩
    obtain ⟨g1, g2⟩ := fwd t1 t ht hwt
    rcases lt_trichotomy t t2 with h | h | h
    · exact absurd (hb t ht h) g1
    · rw [← h]; exact hwt
    · exact absurd (g2 t2 h12 h) hb2

theorem mono_multiset_eq {k N : ℕ} (w w' : Fin k → Fin N) (H H' : Fin k → ℕ)
    (hww : ∀ a b, w a < w b ↔ w' a < w' b)
    (hH : ∀ a b, H a < H b → w a < w b) (hH' : ∀ a b, H' a < H' b → w' a < w' b)
    (hm : Multiset.map H Finset.univ.val = Multiset.map H' Finset.univ.val) : H = H' := by
  have hc : ∀ v, (Finset.univ.filter (fun t => H t ≤ v)).card = (Finset.univ.filter (fun t => H' t ≤ v)).card := by
    intro v
    have h := congrArg (Multiset.countP (fun x => x ≤ v)) hm
    rw [Multiset.countP_map, Multiset.countP_map] at h
    exact h
  have key : ∀ v, (Finset.univ.filter (fun t => H t ≤ v)) = (Finset.univ.filter (fun t => H' t ≤ v)) := by
    intro v
    by_cases hs : (Finset.univ.filter (fun t => H t ≤ v)) ⊆ (Finset.univ.filter (fun t => H' t ≤ v))
    · exact Finset.eq_of_subset_of_card_le hs (hc v).ge
    · symm
      apply Finset.eq_of_subset_of_card_le _ (hc v).le
      obtain ⟨a, ha, ha'⟩ := Finset.not_subset.mp hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha ha'
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      by_contra hlt
      have h1 := hH a b (by omega)
      have h2 := (hww b a).mpr (hH' b a (by omega))
      exact absurd h1 (not_lt.mpr h2.le)
  funext t
  apply le_antisymm
  · have : t ∈ (Finset.univ.filter (fun x => H' x ≤ H' t)) := by simp
    rw [← key] at this
    simpa using this
  · have : t ∈ (Finset.univ.filter (fun x => H x ≤ H t)) := by simp
    rw [key] at this
    simpa using this

/-- number of front values below p e -/
def hgt {N : ℕ} (p : Perm N) (m : ℕ) (hm : m ≤ N) (e : Fin N) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => p (Fin.castLE hm j) < p e)).card

theorem hgt_iff {N : ℕ} (p : Perm N) (m : ℕ) (hm : m ≤ N) (e : Fin N) (j : Fin m) :
    p (Fin.castLE hm j) < p e ↔ ((frontP p m hm j : Fin m) : ℕ) < hgt p m hm e := by
  rw [frontP_apply]
  show _ ↔ (Finset.univ.filter (fun i : Fin m => p (Fin.castLE hm i) < p (Fin.castLE hm j))).card <
    (Finset.univ.filter (fun i : Fin m => p (Fin.castLE hm i) < p e)).card
  constructor
  · intro h
    apply Finset.card_lt_card
    refine ⟨fun i hi => ?_, fun hs => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans h
    · have := hs (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      simp at this
  · intro h
    by_contra hle
    rw [not_lt] at hle
    apply absurd h (not_lt.mpr _)
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans_le hle

theorem hgt_lt {N : ℕ} (p : Perm N) (m : ℕ) (hm : m ≤ N) (e e' : Fin N)
    (h : hgt p m hm e < hgt p m hm e') : p e < p e' := by
  by_contra hle
  rw [not_lt] at hle
  apply absurd h (not_lt.mpr _)
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans_le hle

theorem hgt_le {N : ℕ} (p : Perm N) (m : ℕ) (hm : m ≤ N) (e : Fin N) : hgt p m hm e ≤ m := by
  unfold hgt
  exact (Finset.card_le_univ _).trans (by simp)

/-- increasing triple of σ with all (0-indexed) values below s -/
def Wit {m : ℕ} (σ : Perm m) (s : ℕ) (a b c : Fin m) : Prop :=
  a < b ∧ b < c ∧ σ a < σ b ∧ σ b < σ c ∧ (σ c : ℕ) < s

/-- admissible heights: the common band (L_s, U_s]; it has g_s + 1 elements when s is viable -/
noncomputable def band {m : ℕ} (σ : Perm m) (s : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (m+1)).filter (fun h => ∀ a b c, Wit σ s a b c → (σ b : ℕ) < h ∧ h ≤ (σ c : ℕ))

/-- cuts s that admit a witness -/
noncomputable def cuts {m : ℕ} (σ : Perm m) : Finset ℕ := by
  classical
  exact (Finset.range (m+1)).filter (fun s => ∃ a b c, Wit σ s a b c)

theorem wit_lift {N m : ℕ} (p : Perm N) (hm : m ≤ N) (e : Fin N) (a b c : Fin m)
    (h : Wit (frontP p m hm) (hgt p m hm e) a b c) :
    p (Fin.castLE hm a) < p (Fin.castLE hm b) ∧ p (Fin.castLE hm b) < p (Fin.castLE hm c) ∧
      p (Fin.castLE hm c) < p e :=
  ⟨(frontG_lt_iff p m hm a b).mp h.2.2.1, (frontG_lt_iff p m hm b c).mp h.2.2.2.1,
    (hgt_iff p m hm e c).mpr h.2.2.2.2⟩

/-- position of the t-th later tail entry -/
def tpos {n m : ℕ} (t : Fin (n-m)) : Fin (n+1) := ⟨m+1+t, by omega⟩

def xpos {n m : ℕ} (hm : m < n) : Fin (n+1) := ⟨m, by omega⟩

theorem cut_wit {n m : ℕ} (hm : m < n) (p : Perm (n+1)) (h1 : ¬ PC p m) (h2 : PC p (m+1)) :
    ∃ a b c, Wit (frontP p m (by omega)) (hgt p m (by omega) (xpos hm)) a b c := by
  obtain ⟨pos, hpos, hle, h3⟩ := cut_witness p m h1 h2
  have hlt : ∀ i : Fin 4, i < 3 → (pos i : ℕ) < m := by
    intro i hi
    have : (pos i : ℕ) < pos 3 := pos.strictMono hi
    omega
  have hx : pos 3 = xpos hm := Fin.ext h3
  refine ⟨⟨pos 0, hlt 0 (by decide)⟩, ⟨pos 1, hlt 1 (by decide)⟩, ⟨pos 2, hlt 2 (by decide)⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact pos.strictMono (show (0 : Fin 4) < 1 by decide)
  · exact pos.strictMono (show (1 : Fin 4) < 2 by decide)
  · apply (frontG_lt_iff p m _ _ _).mpr
    exact hpos (show (0 : Fin 4) < 1 by decide)
  · apply (frontG_lt_iff p m _ _ _).mpr
    exact hpos (show (1 : Fin 4) < 2 by decide)
  · apply (hgt_iff p m _ _ _).mp
    rw [← hx]
    exact hpos (show (2 : Fin 4) < 3 by decide)

theorem tail_facts {n m : ℕ} (hm : m < n) (p : Perm (n+1)) (hA : Allowed p 4 3)
    (h1 : ¬ PC p m) (h2 : PC p (m+1)) :
    (∀ t : Fin (n-m), hgt p m (by omega) (tpos t) ∈
        band (frontP p m (by omega)) (hgt p m (by omega) (xpos hm))) ∧
    (∀ t : Fin (n-m), p (tpos t) < p (xpos hm)) ∧
    (∀ t1 t2 t3 : Fin (n-m), t1 < t2 → t2 < t3 → p (tpos t1) < p (tpos t2) →
      p (tpos t3) < p (tpos t1)) := by
  classical
  have hm' : m ≤ n+1 := by omega
  have hcx : ∀ c : Fin m, Fin.castLE hm' c < xpos hm := fun c => c.isLt
  have hxt : ∀ t : Fin (n-m), xpos hm < tpos t := by
    intro t; show m < m+1+(t:ℕ); omega
  obtain ⟨a, b, c, hw⟩ := cut_wit hm p h1 h2
  have hl := wit_lift p hm' _ a b c hw
  refine ⟨?_, ?_, ?_⟩
  · intro t
    unfold band
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hgt_le _ _ _ _)), ?_⟩
    intro a b c hw
    have hl := wit_lift p hm' _ a b c hw
    have hb := allowed_band p hA _ _ _ _ (tpos t) (show Fin.castLE hm' a < Fin.castLE hm' b from hw.1)
      (show Fin.castLE hm' b < Fin.castLE hm' c from hw.2.1) (hcx c) (hxt t) hl.1 hl.2.1 hl.2.2
    refine ⟨(hgt_iff p m hm' _ _).mp hb.1, ?_⟩
    by_contra hlt
    exact absurd ((hgt_iff p m hm' _ _).mpr (not_le.mp hlt)) (not_lt.mpr hb.2.le)
  · intro t
    have hb := allowed_band p hA _ _ _ _ (tpos t) (show Fin.castLE hm' a < Fin.castLE hm' b from hw.1)
      (show Fin.castLE hm' b < Fin.castLE hm' c from hw.2.1) (hcx c) (hxt t) hl.1 hl.2.1 hl.2.2
    exact hb.2.trans hl.2.2
  · intro t1 t2 t3 h12 h23 hv
    have e12 : (tpos t1 : Fin (n+1)) < tpos t2 := by
      show m+1+(t1:ℕ) < m+1+(t2:ℕ); have : (t1:ℕ) < t2 := h12; omega
    have e23 : (tpos t2 : Fin (n+1)) < tpos t3 := by
      show m+1+(t2:ℕ) < m+1+(t3:ℕ); have : (t2:ℕ) < t3 := h23; omega
    exact allowed_tail p hA _ _ _ _ _ _ _ (show Fin.castLE hm' a < Fin.castLE hm' b from hw.1)
      (show Fin.castLE hm' b < Fin.castLE hm' c from hw.2.1) (hcx c) (hxt t1) e12 e23
      hl.1 hl.2.1 hl.2.2 hv

/-- bits recording whether some later tail entry is larger; they determine the order of the later tail -/
noncomputable def tbits {n m : ℕ} (p : Perm (n+1)) : Fin (n-m) → Bool := by
  classical
  exact fun t => decide (∃ t' : Fin (n-m), t < t' ∧ p (tpos t) < p (tpos t'))

theorem tpos_inj {n m : ℕ} : Function.Injective (tpos : Fin (n-m) → Fin (n+1)) := by
  intro a b h
  have : m+1+(a:ℕ) = m+1+(b:ℕ) := congrArg Fin.val h
  exact Fin.ext (by omega)

theorem pos_cases {n m : ℕ} (hm : m < n) (i : Fin (n+1)) :
    (∃ j : Fin m, i = Fin.castLE (by omega) j) ∨ i = xpos hm ∨ ∃ t : Fin (n-m), i = tpos t := by
  rcases lt_trichotomy (i:ℕ) m with h | h | h
  · exact Or.inl ⟨⟨i, h⟩, Fin.ext rfl⟩
  · exact Or.inr (Or.inl (Fin.ext h))
  · refine Or.inr (Or.inr ⟨⟨i - (m+1), by omega⟩, Fin.ext ?_⟩)
    show (i:ℕ) = m+1+(i-(m+1)); omega

/-- completions are determined by front, cut, multiset of heights and tail bits -/
theorem encode_inj {n m : ℕ} (hm : m < n) (p q : Perm (n+1)) (hAp : Allowed p 4 3)
    (hp1 : ¬ PC p m) (hp2 : PC p (m+1)) (hAq : Allowed q 4 3) (hq1 : ¬ PC q m) (hq2 : PC q (m+1))
    (hf : frontP p m (by omega) = frontP q m (by omega))
    (hs : hgt p m (by omega) (xpos hm) = hgt q m (by omega) (xpos hm))
    (hH : Multiset.map (fun t : Fin (n-m) => hgt p m (by omega) (tpos t)) Finset.univ.val =
      Multiset.map (fun t : Fin (n-m) => hgt q m (by omega) (tpos t)) Finset.univ.val)
    (hb : (tbits p : Fin (n-m) → Bool) = tbits q) : p = q := by
  classical
  have hm' : m ≤ n+1 := by omega
  obtain ⟨-, px, pt⟩ := tail_facts hm p hAp hp1 hp2
  obtain ⟨-, qx, qt⟩ := tail_facts hm q hAq hq1 hq2
  have hbit : ∀ t : Fin (n-m), (∃ t' : Fin (n-m), t < t' ∧ p (tpos t) < p (tpos t')) ↔
      (∃ t' : Fin (n-m), t < t' ∧ q (tpos t) < q (tpos t')) := by
    intro t
    have := congrFun hb t
    unfold tbits at this
    exact decide_eq_decide.mp this
  have hlt : ∀ t1 t2 : Fin (n-m), t1 < t2 → (p (tpos t1) < p (tpos t2) ↔ q (tpos t1) < q (tpos t2)) := by
    intro t1 t2 h12
    rw [tail_bits (fun t => p (tpos t)) (p.injective.comp tpos_inj) pt t1 t2 h12,
      tail_bits (fun t => q (tpos t)) (q.injective.comp tpos_inj) qt t1 t2 h12]
    simp only [hbit]
  have hww : ∀ t1 t2 : Fin (n-m), p (tpos t1) < p (tpos t2) ↔ q (tpos t1) < q (tpos t2) := by
    intro t1 t2
    rcases lt_trichotomy t1 t2 with h | h | h
    · exact hlt t1 t2 h
    · subst h; simp
    · have h' := hlt t2 t1 h
      have n1 : p (tpos t1) ≠ p (tpos t2) := fun e => h.ne' (tpos_inj (p.injective e))
      have n2 : q (tpos t1) ≠ q (tpos t2) := fun e => h.ne' (tpos_inj (q.injective e))
      rw [← not_le, ← not_le, not_iff_not, le_iff_lt_or_eq, le_iff_lt_or_eq, h']
      simp [n1.symm, n2.symm]
  have hHe := mono_multiset_eq (fun t => p (tpos t)) (fun t => q (tpos t)) _ _ hww
    (fun a b h => hgt_lt p m hm' _ _ h) (fun a b h => hgt_lt q m hm' _ _ h) hH
  have hHt : ∀ t : Fin (n-m), hgt p m hm' (tpos t) = hgt q m hm' (tpos t) := fun t => congrFun hHe t
  have up : ∀ (e : Fin (n+1)) (j : Fin m), hgt p m hm' e = hgt q m hm' e →
      (p (Fin.castLE hm' j) < p e ↔ q (Fin.castLE hm' j) < q e) := by
    intro e j h
    rw [hgt_iff, hgt_iff, h, hf]
  have dn : ∀ (e : Fin (n+1)) (j : Fin m), m ≤ (e:ℕ) → hgt p m hm' e = hgt q m hm' e →
      p e < p (Fin.castLE hm' j) → q e < q (Fin.castLE hm' j) := by
    intro e j he h hlt
    have h1 := mt (up e j h).mpr (not_lt.mpr hlt.le)
    refine lt_of_le_of_ne (not_lt.mp h1) (fun h2 => ?_)
    have h3 : (e:ℕ) = j := congrArg Fin.val (q.injective h2)
    have := j.isLt
    omega
  apply perm_eq_of_cmp
  intro i j hij
  rcases pos_cases hm i with ⟨a, rfl⟩ | rfl | ⟨t, rfl⟩ <;>
    rcases pos_cases hm j with ⟨b, rfl⟩ | rfl | ⟨u, rfl⟩
  · have := (frontG_lt_iff p m hm' a b).mpr hij
    rw [← frontP_apply, ← frontP_apply, hf] at this
    exact (frontG_lt_iff q m hm' a b).mp this
  · exact (up _ a hs).mp hij
  · exact (up _ a (hHt u)).mp hij
  · exact dn _ b (le_refl m) hs hij
  · exact absurd hij (lt_irrefl _)
  · exact absurd hij (not_lt.mpr (px u).le)
  · exact dn _ b (by show m ≤ m+1+(t:ℕ); omega) (hHt t) hij
  · exact qx t
  · exact (hww t u).mp hij

/-- Step b: per-front count of completions. -/
theorem fiberCount_le_band (n m : ℕ) (hm : m < n) (σ : Perm m) :
    fiberCount n m (by omega) σ ≤
      ∑ s ∈ cuts σ, Nat.multichoose (band σ s).card (n-m) * 2^(n-m) := by
  classical
  have hm' : m ≤ n+1 := by omega
  let T : Finset (Σ _ : ℕ, Sym ℕ (n-m) × (Fin (n-m) → Bool)) :=
    (cuts σ).sigma (fun s => (band σ s).sym (n-m) ×ˢ (Finset.univ : Finset (Fin (n-m) → Bool)))
  have hT : T.card ≤ ∑ s ∈ cuts σ, Nat.multichoose (band σ s).card (n-m) * 2^(n-m) := by
    rw [Finset.card_sigma]
    apply Finset.sum_le_sum
    intro s _
    rw [Finset.card_product]
    apply Nat.mul_le_mul (card_sym_le _ _)
    simp
  refine le_trans ?_ hT
  unfold fiberCount
  apply Finset.card_le_card_of_injOn (fun p => (⟨hgt p m hm' (xpos hm),
    (⟨Multiset.map (fun t : Fin (n-m) => hgt p m hm' (tpos t)) Finset.univ.val, by simp⟩,
      tbits p)⟩ : Σ _ : ℕ, Sym ℕ (n-m) × (Fin (n-m) → Bool)))
  · intro p hp
    obtain ⟨⟨hA, h1, h2⟩, hf⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨hB, -, -⟩ := tail_facts hm p hA h1 h2
    have hw := cut_wit hm p h1 h2
    rw [hf] at hB hw
    rw [Finset.mem_coe, Finset.mem_sigma]
    refine ⟨?_, Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩
    · unfold cuts
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hgt_le _ _ _ _)), hw⟩
    · rw [Finset.mem_sym_iff]
      intro v hv
      have hv' : v ∈ Multiset.map (fun t : Fin (n-m) => hgt p m hm' (tpos t)) Finset.univ.val := hv
      obtain ⟨t, -, rfl⟩ := Multiset.mem_map.mp hv'
      exact hB t
  · intro p hp q hq h
    obtain ⟨⟨hA, h1, h2⟩, hf⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨⟨hA', h1', h2'⟩, hf'⟩ := (Finset.mem_filter.mp hq).2
    exact encode_inj hm p q hA h1 h2 hA' h1' h2' (hf.trans hf'.symm) (congrArg Sigma.fst h)
      (congrArg (fun z : (Σ _ : ℕ, Sym ℕ (n-m) × (Fin (n-m) → Bool)) => (z.2.1 : Multiset ℕ)) h)
      (congrArg (fun z : (Σ _ : ℕ, Sym ℕ (n-m) × (Fin (n-m) → Bool)) => z.2.2) h)

theorem viab {m : ℕ} (σ : Perm m) (s : ℕ) (hs : s ∈ cuts σ) (hb : (band σ s).Nonempty) :
    ∃ g, g < s ∧ g ≤ m ∧ noTri σ 0 g ∧ (band σ s).card ≤ g ∧ noTri σ g (s-g) := by
  classical
  unfold cuts at hs
  obtain ⟨hsm, a, b, c, hw⟩ := Finset.mem_filter.mp hs
  have hsm := Finset.mem_range.mp hsm
  have hex : ∃ g : ℕ, ∃ a b c : Fin m, a < b ∧ b < c ∧ σ a < σ b ∧ σ b < σ c ∧ (σ c : ℕ) = g :=
    ⟨σ c, a, b, c, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, rfl⟩
  have hmin : ∀ x, _ → Nat.find hex ≤ x := fun x hx => Nat.find_min' hex hx
  have hle := hmin (σ c) ⟨a, b, c, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, rfl⟩
  have hlt := hw.2.2.2.2
  obtain ⟨a', b', c', w1, w2, w3, w4, w5⟩ := Nat.find_spec hex
  set g := Nat.find hex
  have hW : Wit σ s a' b' c' := ⟨w1, w2, w3, w4, by omega⟩
  refine ⟨g, by omega, by omega, ?_, ?_, ?_⟩
  · rintro ⟨i,j,k,q1,q2,q3,q4,q5,q6⟩
    have := hmin (σ k) ⟨i,j,k,q1,q2,q3,q4,rfl⟩
    omega
  · have : band σ s ⊆ Finset.Icc 1 g := by
      intro x hx
      unfold band at hx
      have hx := (Finset.mem_filter.mp hx).2 a' b' c' hW
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simpa using Finset.card_le_card this
  · rintro ⟨i,j,k,q1,q2,q3,q4,q5,q6⟩
    obtain ⟨x, hx⟩ := hb
    unfold band at hx
    have hx := (Finset.mem_filter.mp hx).2
    have h1 := (hx a' b' c' hW).2
    have h2 := (hx i j k ⟨q1,q2,q3,q4,by omega⟩).1
    have q3' : (σ i : ℕ) < σ j := q3
    omega
theorem lower_all : ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, (9:ℝ)^m / ((m:ℝ)+1)^4 ≤ K * (increasingAvoidance m 3 : ℝ) := by
  obtain ⟨K, hK⟩ := regev_lower
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hK
  refine ⟨|K| + 9^N, by positivity, fun m => ?_⟩
  have hf : (1:ℝ) ≤ (increasingAvoidance m 3 : ℝ) := by exact_mod_cast f_pos m
  have h9 : (0:ℝ) < 9^N := by positivity
  have hK' := le_abs_self K
  have hK0 := abs_nonneg K
  rcases le_or_gt N m with h | h
  · have := hN m h
    nlinarith
  · have hx : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (9:ℝ)^m / ((m:ℝ)+1)^4 ≤ 9^m := div_le_self (by positivity) (one_le_pow₀ (by linarith))
    have h2 : (9:ℝ)^m ≤ 9^N := pow_le_pow_right₀ (by norm_num) h.le
    nlinarith
theorem initial_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ m g : ℕ, g ≤ m →
    (ntCount m 0 g : ℝ) ≤ C * (7/10)^g * (increasingAvoidance m 3 : ℝ) := by
  obtain ⟨A, hA, hfA⟩ := regev_upper
  obtain ⟨K, hK, hfK⟩ := lower_all
  obtain ⟨S, hS⟩ := poly_geom_bound (20/21) (by norm_num) (by norm_num)
  have hS0 : 0 ≤ S := by simpa using hS 0
  refine ⟨6 * 8 * S * A * 16 * K, by positivity, fun m g hg => ?_⟩
  have h1 := init_BB m g hg
  have e : (ntCount m 0 g : ℝ) = BB ((UU^m) (ee 0 0 0)) ((UU^(m-g)) ((U2^g) (ee 0 0 0))) := by
    rw [nt_cG, cG_main m 0 g (Nat.zero_le g) hg]
    simp [RR]
  rw [← e, ← f_BB] at h1
  set k := (2*m-g)/2 with hk
  have h2 := hfA k
  have h3 : (9:ℝ)^k * 3^g ≤ 9^m := by
    rw [show (9:ℝ) = 3^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : ((m:ℝ)+1)^4 ≤ 16 * ((k:ℝ)+1)^4 := by
    have : (m:ℝ)+1 ≤ 2 * ((k:ℝ)+1) := by
      have : m + 1 ≤ 2 * (k+1) := by omega
      exact_mod_cast this
    have := pow_le_pow_left₀ (by positivity) this 4
    refine this.trans (le_of_eq (by ring))
  have h5 : (9:ℝ)^k / ((k:ℝ)+1)^4 ≤ 16 * (1/3)^g * (9^m / ((m:ℝ)+1)^4) := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : 16 * (1/3:ℝ)^g * (9^m / ((m:ℝ)+1)^4) * ((k:ℝ)+1)^4 = (9^m * (1/3)^g) * ((16 * ((k:ℝ)+1)^4) / ((m:ℝ)+1)^4) := by ring
    rw [e1]
    have e2 : 1 ≤ (16 * ((k:ℝ)+1)^4) / ((m:ℝ)+1)^4 := by rw [le_div_iff₀ (by positivity)]; linarith
    have e3 : (9:ℝ)^k ≤ 9^m * (1/3)^g := by
      have := mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ (1/3)^g by positivity)
      rw [mul_assoc, ← mul_pow] at this
      norm_num at this ⊢
      exact this
    exact e3.trans (le_mul_of_one_le_right (by positivity) e2)
  have h6 : ((g:ℝ)+2)^3 * (20/21)^g ≤ 8 * S := by
    have a1 := Finset.single_le_sum (f := fun k : ℕ => ((k:ℝ)+1)^4 * (20/21:ℝ)^k) (fun k _ => by positivity) (Finset.self_mem_range_succ g)
    have a2 := a1.trans (hS (g+1))
    have g0 : (0:ℝ) ≤ g := Nat.cast_nonneg g
    have a3 : ((g:ℝ)+2)^3 ≤ 8 * ((g:ℝ)+1)^4 := by
      have b1 : ((g:ℝ)+2)^3 ≤ (2*((g:ℝ)+1))^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      have b2 : ((g:ℝ)+1)^3 ≤ ((g:ℝ)+1)^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      refine b1.trans ?_
      rw [mul_pow]; linarith
    have a4 := mul_le_mul_of_nonneg_right a3 (show (0:ℝ) ≤ (20/21)^g by positivity)
    linarith
  have h7 : (2:ℝ)^g * (1/3)^g = (7/10)^g * (20/21)^g := by rw [← mul_pow, ← mul_pow]; norm_num
  have hF := hfK m
  calc (ntCount m 0 g : ℝ) ≤ 6 * (2^g * ((g:ℝ)+2)^3) * (increasingAvoidance k 3 : ℝ) := h1
    _ ≤ 6 * (2^g * ((g:ℝ)+2)^3) * (A * (16 * (1/3)^g * (K * (increasingAvoidance m 3 : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ hA)
        exact h5.trans (mul_le_mul_of_nonneg_left hF (by positivity))
    _ = (6 * A * 16 * K * (increasingAvoidance m 3 : ℝ)) * ((2^g * (1/3)^g) * ((g:ℝ)+2)^3) := by ring
    _ = (6 * A * 16 * K * (increasingAvoidance m 3 : ℝ) * (7/10)^g) * (((g:ℝ)+2)^3 * (20/21)^g) := by rw [h7]; ring
    _ ≤ (6 * A * 16 * K * (increasingAvoidance m 3 : ℝ) * (7/10)^g) * (8 * S) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring
theorem multichoose_bound (n k : ℕ) :
    (Nat.multichoose n k : ℝ) * (1/4)^k * (3/4)^n ≤ 1 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.multichoose_zero_succ]
  | succ n ih =>
    induction k with
    | zero =>
      simp only [Nat.multichoose_zero_right, Nat.cast_one, pow_zero, one_mul]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    | succ k ihk =>
      rw [Nat.multichoose_succ_succ]
      push_cast
      have h1 := ih (k+1)
      have e : ((Nat.multichoose n (k+1) : ℝ) + (Nat.multichoose (n+1) k : ℝ)) * (1/4)^(k+1) * (3/4)^(n+1)
        = (3/4) * ((Nat.multichoose n (k+1) : ℝ) * (1/4)^(k+1) * (3/4)^n) +
          (1/4) * ((Nat.multichoose (n+1) k : ℝ) * (1/4)^k * (3/4)^(n+1)) := by ring
      rw [e]; linarith

theorem sum_ite_nt (m a g : ℕ) (β : ℝ) (inst : DecidablePred (fun σ : Perm m => noTri σ a g)) :
    ∑ σ ∈ avS m, (if noTri σ a g then β else 0) = (ntCount m a g : ℝ) * β := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold ntCount
  congr!
theorem poly_exp_bd (P d : ℕ) (hd : 1 ≤ d) : ∃ R : ℝ, 0 ≤ R ∧ ∀ m : ℕ, ((m:ℝ)+1)^P * (7/10:ℝ)^((m+1)/d) ≤ R := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one P (r := (7/10:ℝ)) (by rw [abs_of_pos] <;> norm_num)
  obtain ⟨S, hS⟩ := h.bddAbove_range
  have hS' : ∀ n : ℕ, (n:ℝ)^P * (7/10:ℝ)^n ≤ S := fun n => hS ⟨n, rfl⟩
  have hS0 : 0 ≤ S := le_trans (by positivity) (hS' 1)
  refine ⟨(d:ℝ)^P * S * (10/7), by positivity, fun m => ?_⟩
  set q := (m+1)/d with hq
  have h1 : m + 1 ≤ d * (q+1) := (Nat.lt_mul_div_succ (m+1) (by omega)).le
  have h1' : (m:ℝ) + 1 ≤ d * ((q+1:ℕ):ℝ) := by exact_mod_cast h1
  have h2 := pow_le_pow_left₀ (by positivity) h1' P
  have h3 := hS' (q+1)
  calc ((m:ℝ)+1)^P * (7/10:ℝ)^q ≤ (d * ((q+1:ℕ):ℝ))^P * (7/10:ℝ)^q := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (d:ℝ)^P * (((q+1:ℕ):ℝ)^P * (7/10:ℝ)^(q+1)) * (10/7) := by rw [mul_pow, pow_succ]; ring
    _ ≤ _ := by gcongr
theorem third_bd (C A K : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hI : ∀ m g : ℕ, g ≤ m → (ntCount m 0 g : ℝ) ≤ C * (7/10)^g * (increasingAvoidance m 3 : ℝ))
    (hfA : ∀ m : ℕ, (increasingAvoidance m 3 : ℝ) ≤ A * ((9:ℝ)^m / ((m:ℝ)+1)^4))
    (hfK : ∀ m : ℕ, (9:ℝ)^m / ((m:ℝ)+1)^4 ≤ K * (increasingAvoidance m 3 : ℝ))
    (t0 s0 m s g : ℕ) (hg : g < t0) (hs0 : s0 ≤ s) (hgs : g ≤ s) (hsm : s ≤ m) :
    (ntCount m g (s-g) : ℝ) ≤ (C * A * K * (10/7)^t0) * (((m:ℝ)+1)^(t0+4) * (7/10:ℝ)^s0) * (increasingAvoidance m 3 : ℝ) := by
  have h1 : (ntCount m g (s-g) : ℝ) ≤ ((m:ℝ)+1)^g * (ntCount (m-g) 0 (s-g) : ℝ) := by
    exact_mod_cast nt_steps g m (s-g) (by omega)
  have h2 := hI (m-g) (s-g) (by omega)
  have h3 : (increasingAvoidance (m-g) 3 : ℝ) ≤ A * 9^m := by
    refine (hfA (m-g)).trans (mul_le_mul_of_nonneg_left ?_ hA)
    have hx : (0:ℝ) ≤ ((m-g:ℕ):ℝ) := Nat.cast_nonneg _
    calc (9:ℝ)^(m-g) / (((m-g:ℕ):ℝ)+1)^4 ≤ 9^(m-g) := div_le_self (by positivity) (one_le_pow₀ (by linarith))
      _ ≤ 9^m := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : (7/10:ℝ)^(s-g) ≤ (7/10)^s0 * (10/7)^t0 := by
    have e : (7/10:ℝ)^(s-g) = (7/10)^s * (10/7)^g := by
      rw [show s = (s-g)+g by omega, pow_add, Nat.add_sub_cancel, mul_assoc, ← mul_pow]; norm_num
    rw [e]
    exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hs0) (pow_le_pow_right₀ (by norm_num) hg.le) (by positivity) (by positivity)
  have h5 : (9:ℝ)^m ≤ ((m:ℝ)+1)^4 * (K * (increasingAvoidance m 3 : ℝ)) := by
    have := hfK m
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hm1 : (1:ℝ) ≤ (m:ℝ)+1 := by linarith
  calc (ntCount m g (s-g) : ℝ) ≤ ((m:ℝ)+1)^g * (ntCount (m-g) 0 (s-g) : ℝ) := h1
    _ ≤ ((m:ℝ)+1)^t0 * (C * ((7/10)^s0 * (10/7)^t0) * (A * (((m:ℝ)+1)^4 * (K * (increasingAvoidance m 3 : ℝ))))) := by
        apply mul_le_mul (pow_le_pow_right₀ hm1 hg.le) _ (Nat.cast_nonneg _) (by positivity)
        refine h2.trans ?_
        apply mul_le_mul (mul_le_mul_of_nonneg_left h4 hC) (h3.trans (mul_le_mul_of_nonneg_left h5 hA)) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring
theorem W_bound (C A K : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hI : ∀ m g : ℕ, g ≤ m → (ntCount m 0 g : ℝ) ≤ C * (7/10)^g * (increasingAvoidance m 3 : ℝ))
    (hfA : ∀ m : ℕ, (increasingAvoidance m 3 : ℝ) ≤ A * ((9:ℝ)^m / ((m:ℝ)+1)^4))
    (hfK : ∀ m : ℕ, (9:ℝ)^m / ((m:ℝ)+1)^4 ≤ K * (increasingAvoidance m 3 : ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (m : ℕ) (inst : ∀ s, DecidablePred (fun σ : Perm m => s ∈ cuts σ ∧ (band σ s).Nonempty)),
      ∑ σ ∈ avS m, ∑ s ∈ Finset.range (m+1), (if s ∈ cuts σ ∧ (band σ s).Nonempty then (4/3:ℝ)^(band σ s).card else 0) ≤
      (ε * ((m:ℝ)+1) + Q) * (increasingAvoidance m 3 : ℝ) := by
  classical
  obtain ⟨t0, ht0⟩ : ∃ t0 : ℕ, C * 15 * (14/15:ℝ)^t0 ≤ ε/2 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (14/15:ℝ)) (by norm_num) (by norm_num)).const_mul (C*15)
    rw [mul_zero] at h
    exact (h.eventually (ge_mem_nhds (show (0:ℝ) < ε/2 by linarith))).exists
  set B := (4/3:ℝ)^t0 with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨d, hd⟩ := exists_nat_gt (B/(ε/2))
  have hd0 : (0:ℝ) < d := lt_trans (by positivity) hd
  have hd1 : 1 ≤ d := by exact_mod_cast hd0
  have hBd : B ≤ ε/2 * d := by
    rw [div_lt_iff₀ (by linarith)] at hd; linarith
  obtain ⟨R, hR0, hR⟩ := poly_exp_bd (t0+5) d hd1
  refine ⟨t0 * (B * (C * A * K * (10/7)^t0 * R)), by positivity, fun m inst => ?_⟩
  set f := (increasingAvoidance m 3 : ℝ) with hf
  have hf0 : 0 ≤ f := Nat.cast_nonneg _
  set s0 := (m+1)/d with hs0
  have hpt : ∀ s ∈ Finset.range (m+1), ∀ σ ∈ avS m, (if s ∈ cuts σ ∧ (band σ s).Nonempty then (4/3:ℝ)^(band σ s).card else 0) ≤
      ∑ g ∈ Finset.Ico t0 (m+1), (if noTri σ 0 g then (4/3:ℝ)^g else 0) + (if s < s0 then B else 0) +
      ∑ g ∈ Finset.range t0, (if s0 ≤ s ∧ g ≤ s then (if noTri σ g (s-g) then B else 0) else 0) := by
    intro s _ σ _
    have n1 : 0 ≤ ∑ g ∈ Finset.Ico t0 (m+1), (if noTri σ 0 g then (4/3:ℝ)^g else 0) :=
      Finset.sum_nonneg (fun g _ => by split_ifs <;> positivity)
    have n2 : 0 ≤ (if s < s0 then B else 0) := by split_ifs <;> positivity
    have n3 : 0 ≤ ∑ g ∈ Finset.range t0, (if s0 ≤ s ∧ g ≤ s then (if noTri σ g (s-g) then B else 0) else 0) :=
      Finset.sum_nonneg (fun g _ => by split_ifs <;> positivity)
    by_cases hv : s ∈ cuts σ ∧ (band σ s).Nonempty
    swap
    · rw [if_neg hv]; linarith
    rw [if_pos hv]
    obtain ⟨g, g1, g2, g3, g4, g5⟩ := viab σ s hv.1 hv.2
    have hc : (4/3:ℝ)^(band σ s).card ≤ (4/3)^g := pow_le_pow_right₀ (by norm_num) g4
    rcases lt_or_ge g t0 with hg | hg
    · have hgB : (4/3:ℝ)^g ≤ B := pow_le_pow_right₀ (by norm_num) hg.le
      by_cases hs : s < s0
      · rw [if_pos hs] at n2 ⊢; linarith
      · have := Finset.single_le_sum (f := fun g => (if s0 ≤ s ∧ g ≤ s then (if noTri σ g (s-g) then B else 0) else 0))
            (fun g _ => by split_ifs <;> positivity) (Finset.mem_range.mpr hg)
        simp only [if_pos g5, if_pos (show s0 ≤ s ∧ g ≤ s from ⟨by omega, g1.le⟩)] at this
        linarith
    · have := Finset.single_le_sum (f := fun g => (if noTri σ 0 g then (4/3:ℝ)^g else 0))
          (fun g _ => by split_ifs <;> positivity) (Finset.mem_Ico.mpr ⟨hg, Nat.lt_succ_of_le g2⟩)
      simp only [if_pos g3] at this
      linarith
  rw [Finset.sum_comm]
  have hI1 : ∀ s ∈ Finset.range (m+1), ∑ σ ∈ avS m, (if s ∈ cuts σ ∧ (band σ s).Nonempty then (4/3:ℝ)^(band σ s).card else 0) ≤
      ε/2 * f + (if s < s0 then B else 0) * f + t0 * (B * ((C * A * K * (10/7)^t0) * (((m:ℝ)+1)^(t0+4) * (7/10:ℝ)^s0) * f)) := by
    intro s hs
    have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    refine (Finset.sum_le_sum (hpt s hs)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [Finset.sum_comm]
      have : ∀ g ∈ Finset.Ico t0 (m+1), ∑ σ ∈ avS m, (if noTri σ 0 g then (4/3:ℝ)^g else 0) ≤ C * f * (14/15)^g := by
        intro g hg
        have hg := Finset.mem_Ico.mp hg
        rw [sum_ite_nt]
        refine (mul_le_mul_of_nonneg_right (hI m g (by omega)) (by positivity)).trans (le_of_eq ?_)
        rw [show (14/15:ℝ) = 7/10 * (4/3) by norm_num, mul_pow]; ring
      refine (Finset.sum_le_sum this).trans ?_
      rw [← Finset.mul_sum]
      have hgeo := geom_sum_Ico_le_of_lt_one (m := t0) (n := m+1) (x := (14/15:ℝ)) (by norm_num) (by norm_num)
      refine (mul_le_mul_of_nonneg_left hgeo (by positivity)).trans ?_
      have := mul_le_mul_of_nonneg_right ht0 hf0
      refine le_trans (le_of_eq ?_) this
      rw [show (1:ℝ) - 14/15 = 1/15 by norm_num]; ring
    · rw [Finset.sum_const, nsmul_eq_mul, avS_card]; exact le_of_eq (mul_comm _ _)
    · rw [Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul _ _ (B * ((C * A * K * (10/7)^t0) * (((m:ℝ)+1)^(t0+4) * (7/10:ℝ)^s0) * f)) ?_).trans ?_
      · intro g hg
        have hg := Finset.mem_range.mp hg
        by_cases hc : s0 ≤ s ∧ g ≤ s
        · simp only [if_pos hc]
          rw [sum_ite_nt, mul_comm]
          exact mul_le_mul_of_nonneg_left (third_bd C A K hC hA hI hfA hfK t0 s0 m s g hg hc.1 hc.2 hsm) hB0.le
        · simp only [if_neg hc, Finset.sum_const_zero]; positivity
      · rw [Finset.card_range, nsmul_eq_mul]
  refine (Finset.sum_le_sum hI1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.sum_mul]
  have k1 : ∑ s ∈ Finset.range (m+1), (if s < s0 then B else 0) ≤ ε/2 * ((m:ℝ)+1) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have c1 : ((Finset.range (m+1)).filter (fun s => s < s0)).card ≤ s0 := by
      have : (Finset.range (m+1)).filter (fun s => s < s0) ⊆ Finset.range s0 := by
        intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      simpa using Finset.card_le_card this
    have c2 : (((Finset.range (m+1)).filter (fun s => s < s0)).card : ℝ) ≤ s0 := by exact_mod_cast c1
    have c3 : (s0:ℝ) * d ≤ (m:ℝ)+1 := by exact_mod_cast Nat.div_mul_le_self (m+1) d
    calc _ ≤ (s0:ℝ) * (ε/2 * d) := mul_le_mul c2 hBd hB0.le (Nat.cast_nonneg _)
      _ = ε/2 * ((s0:ℝ) * d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left c3 (by linarith)
  have k2 := mul_le_mul_of_nonneg_right k1 hf0
  have k3 : ((m+1:ℕ):ℝ) * (t0 * (B * ((C * A * K * (10/7)^t0) * (((m:ℝ)+1)^(t0+4) * (7/10:ℝ)^s0) * f))) ≤
      t0 * (B * (C * A * K * (10/7)^t0 * R)) * f := by
    have := mul_le_mul_of_nonneg_left (hR m) (show 0 ≤ t0 * (B * (C * A * K * (10/7)^t0)) * f by positivity)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · push_cast; ring
    · ring
  have k4 : ((m+1:ℕ):ℝ) * (ε/2*f) = ε/2 * ((m:ℝ)+1) * f := by push_cast; ring
  rw [k4]
  refine (add_le_add (add_le_add le_rfl k2) k3).trans (le_of_eq ?_)
  ring
theorem band_sum_bound (ε : ℝ) (hε : 0 < ε) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ m k : ℕ, 1 ≤ k →
    (∑ σ ∈ (Finset.univ.filter (fun σ : Perm m =>
      ¬ ∃ pos : Fin (3+1) ↪o Fin m, StrictMono (fun i => σ (pos i)))),
        ∑ s ∈ cuts σ, (Nat.multichoose (band σ s).card k : ℝ)) ≤
      (ε * ((m:ℝ)+1) + Q) * ((increasingAvoidance m 3 : ℝ) * 4^k) := by
  classical
  obtain ⟨C, hC, hI⟩ := initial_bound
  obtain ⟨A, hA, hfA⟩ := regev_upper
  obtain ⟨K, hK, hfK⟩ := lower_all
  obtain ⟨Q, hQ, hW⟩ := W_bound C A K hC hA hK hI hfA hfK ε hε
  refine ⟨Q, hQ, fun m k hk => ?_⟩
  have hav : (Finset.univ.filter (fun σ : Perm m =>
      ¬ ∃ pos : Fin (3+1) ↪o Fin m, StrictMono (fun i => σ (pos i)))) = avS m := by
    unfold avS; congr!
  rw [hav]
  have h4 : (0:ℝ) < 4^k := by positivity
  have p1 : ∀ σ ∈ avS m, ∑ s ∈ cuts σ, (Nat.multichoose (band σ s).card k : ℝ) ≤
      ∑ s ∈ Finset.range (m+1), 4^k *
        (if s ∈ cuts σ ∧ (band σ s).Nonempty then (4/3:ℝ)^(band σ s).card else 0) := by
    intro σ _
    have hsub : cuts σ ⊆ Finset.range (m+1) := by unfold cuts; exact Finset.filter_subset _ _
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · intro s hs
      rcases Finset.eq_empty_or_nonempty (band σ s) with he | hne
      · obtain ⟨k', rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
        rw [he]; simp [Nat.multichoose_zero_succ]
      · rw [if_pos ⟨hs, hne⟩]
        have hb := multichoose_bound (band σ s).card k
        have e1 : (4:ℝ)^k * (1/4)^k = 1 := by rw [← mul_pow]; norm_num
        have e2 : (4/3:ℝ)^(band σ s).card * (3/4)^(band σ s).card = 1 := by rw [← mul_pow]; norm_num
        have := mul_le_mul_of_nonneg_left hb
          (show (0:ℝ) ≤ 4^k * (4/3)^(band σ s).card by positivity)
        calc (Nat.multichoose (band σ s).card k : ℝ)
            = (Nat.multichoose (band σ s).card k : ℝ) * ((4:ℝ)^k * (1/4)^k) *
              ((4/3:ℝ)^(band σ s).card * (3/4)^(band σ s).card) := by rw [e1, e2]; ring
          _ = 4^k * (4/3)^(band σ s).card *
              ((Nat.multichoose (band σ s).card k : ℝ) * (1/4)^k * (3/4)^(band σ s).card) := by ring
          _ ≤ _ := by linarith
    · intro s _ _
      split_ifs <;> positivity
  refine (Finset.sum_le_sum p1).trans ?_
  simp_rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hW m _) h4.le).trans (le_of_eq ?_)
  ring
theorem bad_bound (ε : ℝ) (hε : 0 < ε) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ n : ℕ,
    (badCount n : ℝ) ≤ (ε * ((n:ℝ)+1) + Q) * (increasingAvoidance n 3 : ℝ) := by
  classical
  obtain ⟨A, hA, hfA⟩ := regev_upper
  obtain ⟨K, hK, hfK⟩ := lower_all
  obtain ⟨S, hS⟩ := conv_bound 8 (by norm_num) (by norm_num)
  set M := A * |S| * K + 1 with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨Q, hQ, hB⟩ := band_sum_bound (ε/M) (by positivity)
  refine ⟨Q * M, by positivity, fun n => ?_⟩
  have h1 : (badCount n : ℝ) ≤ ∑ m ∈ Finset.range n, (cutCount n m : ℝ) := by
    exact_mod_cast bad_le_cut_sum n
  have hf0 : (0:ℝ) ≤ (increasingAvoidance n 3 : ℝ) := Nat.cast_nonneg _
  have hc : ∀ m ∈ Finset.range n, (cutCount n m : ℝ) ≤ (ε/M * ((n:ℝ)+1) + Q) * (A * ((9:ℝ)^m / ((m:ℝ)+1)^4 * 8^(n-m))) := by
    intro m hm
    have hm := Finset.mem_range.mp hm
    rw [cut_eq_fiber_sum n m (by omega)]
    push_cast
    have h := mul_le_mul_of_nonneg_right (hB m (n-m) (by omega)) (show (0:ℝ) ≤ 2^(n-m) by positivity)
    have h2 : (∑ σ ∈ (Finset.univ.filter (fun σ : Perm m =>
      ¬ ∃ pos : Fin (3+1) ↪o Fin m, StrictMono (fun i => σ (pos i)))),
        (fiberCount n m (by omega) σ : ℝ)) ≤ (∑ σ ∈ (Finset.univ.filter (fun σ : Perm m =>
      ¬ ∃ pos : Fin (3+1) ↪o Fin m, StrictMono (fun i => σ (pos i)))),
        ∑ s ∈ cuts σ, (Nat.multichoose (band σ s).card (n-m) : ℝ)) * 2^(n-m) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro σ _
      rw [Finset.sum_mul]
      exact_mod_cast fiberCount_le_band n m hm σ
    refine h2.trans (h.trans ?_)
    have e8 : (4:ℝ)^(n-m) * 2^(n-m) = 8^(n-m) := by rw [← mul_pow]; norm_num
    have hmn : (m:ℝ) ≤ n := by exact_mod_cast hm.le
    have hfac : ε/M * ((m:ℝ)+1) + Q ≤ ε/M * ((n:ℝ)+1) + Q := by
      have : 0 < ε/M := by positivity
      nlinarith
    calc (ε/M * ((m:ℝ)+1) + Q) * ((increasingAvoidance m 3 : ℝ) * 4^(n-m)) * 2^(n-m)
        = (ε/M * ((m:ℝ)+1) + Q) * ((increasingAvoidance m 3 : ℝ) * (4^(n-m) * 2^(n-m))) := by ring
      _ ≤ (ε/M * ((n:ℝ)+1) + Q) * ((A * ((9:ℝ)^m / ((m:ℝ)+1)^4)) * (4^(n-m) * 2^(n-m))) := by
          apply mul_le_mul hfac _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (hfA m) (by positivity)
      _ = _ := by rw [e8]; ring
  refine h1.trans ((Finset.sum_le_sum hc).trans ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hX : (0:ℝ) ≤ (9:ℝ)^n / ((n:ℝ)+1)^4 := by positivity
  have h3 : A * ∑ m ∈ Finset.range n, (9:ℝ)^m / ((m:ℝ)+1)^4 * 8^(n-m) ≤ M * (increasingAvoidance n 3 : ℝ) := by
    calc _ ≤ A * (|S| * (K * (increasingAvoidance n 3 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hA
          refine (hS n).trans ?_
          exact mul_le_mul (le_abs_self S) (hfK n) hX (abs_nonneg S)
      _ ≤ _ := by rw [hM]; nlinarith
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  field_simp
theorem upper_count (ε : ℝ) (hε : 0 < ε) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ n : ℕ,
    (avoidanceCount (n+1) 4 3 : ℝ) ≤ ((1+ε) * ((n:ℝ)+1) + Q) * (increasingAvoidance n 3 : ℝ) := by
  obtain ⟨Q, hQ, hb⟩ := bad_bound ε hε
  refine ⟨Q, hQ, fun n => ?_⟩
  have h' : (avoidanceCount (n+1) 4 3 : ℝ) ≤ ((n:ℝ)+1) * (increasingAvoidance n 3 : ℝ) +
      (badCount n : ℝ) := by exact_mod_cast upper_decomp n
  have := hb n
  linarith
theorem main_asymp :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n 4 3 : ℝ) /
      ((n:ℝ) * (increasingAvoidance (n-1) 3 : ℝ))) Filter.atTop (nhds 1) := by
  have hshift : Filter.Tendsto (fun m : ℕ => (avoidanceCount (m+1) 4 3 : ℝ) /
      (((m+1:ℕ):ℝ) * (increasingAvoidance (m+1-1) 3 : ℝ))) Filter.atTop (nhds 1) := by
    simp only [Nat.add_sub_cancel]
    have hD : ∀ m : ℕ, (0:ℝ) < ((m+1:ℕ):ℝ) * (increasingAvoidance m 3 : ℝ) := by
      intro m
      have : (0:ℝ) < (increasingAvoidance m 3 : ℝ) := by exact_mod_cast f_pos m
      positivity
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards with m
      refine lt_of_lt_of_le ha ?_
      rw [le_div_iff₀ (hD m), one_mul]
      exact_mod_cast lower_count m
    · intro a ha
      obtain ⟨Q, hQ, hu⟩ := upper_count ((a-1)/2) (by linarith)
      obtain ⟨N, hN⟩ := exists_nat_gt (Q / ((a-1)/2))
      filter_upwards [Filter.eventually_ge_atTop N] with m hm
      rw [div_lt_iff₀ (hD m)]
      refine lt_of_le_of_lt (hu m) ?_
      have hf : (0:ℝ) < (increasingAvoidance m 3 : ℝ) := by exact_mod_cast f_pos m
      rw [← mul_assoc]
      apply mul_lt_mul_of_pos_right _ hf
      rw [div_lt_iff₀ (by linarith)] at hN
      have hm' : (N:ℝ) ≤ m := by exact_mod_cast hm
      push_cast
      nlinarith
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift

theorem scale_ratio_tendsto :
    Filter.Tendsto (fun n : ℕ => ((n:ℝ) / ((n:ℝ) - 1)) ^ 4) Filter.atTop (nhds 1) := by
  have h : Filter.Tendsto (fun n : ℕ => (n:ℝ) / ((n:ℝ) - 1)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ => 1 / (1 - 1 / (n:ℝ))) Filter.atTop (nhds (1 / (1 - 0))) := by
      apply Filter.Tendsto.div tendsto_const_nhds
      · exact tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
      · norm_num
    rw [show (1:ℝ) / (1 - 0) = 1 by norm_num] at h1
    apply h1.congr'
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have : (n:ℝ) ≥ 2 := by exact_mod_cast hn
    field_simp
  simpa using h.pow 4

end Prove2MeThirdLargestTerminalAvoidance.Proof_explicit_leading_term

open Prove2MeThirdLargestTerminalAvoidance.Proof_explicit_leading_term

theorem Prove2MeThirdLargestTerminalAvoidance.explicit_leading_term :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n 4 3 : ℝ) /
      scale (9*Real.sqrt 3/(16*Real.pi)) 9 3 n) Filter.atTop (nhds 1) := by
  have hR := regev_d3
  have hR' : Filter.Tendsto (fun n : ℕ => (increasingAvoidance (n-1) 3 : ℝ) /
      scale (81*Real.sqrt 3/(16*Real.pi)) 9 4 (n-1)) Filter.atTop (nhds 1) :=
    hR.comp (Filter.tendsto_sub_atTop_nat 1)
  have hM := main_asymp
  have hS := scale_ratio_tendsto
  have hprod := (hM.mul hR').mul hS
  rw [show (1:ℝ) * 1 * 1 = 1 by norm_num] at hprod
  have hpos : ∀ᶠ n : ℕ in Filter.atTop, (0:ℝ) < (increasingAvoidance (n-1) 3 : ℝ) /
      scale (81*Real.sqrt 3/(16*Real.pi)) 9 4 (n-1) :=
    hR'.eventually (lt_mem_nhds (by norm_num))
  apply hprod.congr'
  filter_upwards [hpos, Filter.eventually_ge_atTop 2] with n hp hn
  have hn' : (n:ℝ) ≥ 2 := by exact_mod_cast hn
  have hc : (0:ℝ) < Real.sqrt 3 := by positivity
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hf : (increasingAvoidance (n-1) 3 : ℝ) ≠ 0 := by
    intro h; rw [h, zero_div] at hp; exact lt_irrefl _ hp
  have hcast : ((n-1 : ℕ) : ℝ) = (n:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  unfold scale
  rw [hcast]
  have hn1 : (0:ℝ) < (n:ℝ) - 1 := by linarith
  have e1 : ((n:ℝ) - 1) ^ (-(4:ℝ)) = 1 / ((n:ℝ) - 1) ^ 4 := by
    rw [Real.rpow_neg hn1.le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, one_div]
  have e2 : (n:ℝ) ^ (-(3:ℝ)) = 1 / (n:ℝ) ^ 3 := by
    rw [Real.rpow_neg (by linarith), show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      one_div]
  have e3 : (9:ℝ) ^ n = 9 * 9 ^ (n-1) := by
    rw [← pow_succ']; congr 1; omega
  rw [e1, e2, e3]
  field_simp
  ring
