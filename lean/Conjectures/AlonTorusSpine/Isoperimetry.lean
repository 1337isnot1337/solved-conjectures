import Conjectures.AlonTorusSpine.Defs
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Isoperimetry from Plünnecke's inequality (Step 1)

`plunnecke_petridis` is the form of the Plünnecke–Petridis inequality in which one subset `X`
works for all `h`. `isoperimetry` is Proposition 3: a finite set of lattice points that is disjoint
from its translates by `mℤ^d ∖ {0}` has at least `((2d+1)^(1/m) - 1)|D|` outer neighbours.
-/

namespace AlonTorusSpine

open Finset
open scoped Pointwise

/-- **Plünnecke; Petridis.** If `|A + B| ≤ K|A|`, then one nonempty `X ⊆ A` satisfies
`|X + hB| ≤ K^h |X|` for every `h`. -/
theorem plunnecke_petridis {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G}
    (hA : A.Nonempty) {K : ℝ} (hK : (#(A + B) : ℝ) ≤ K * #A) :
    ∃ X ⊆ A, X.Nonempty ∧ ∀ h : ℕ, (#(X + h • B) : ℝ) ≤ K ^ h * #X := by
  obtain ⟨X, hX, hmin⟩ := exists_min_image (A.powerset.filter (·.Nonempty))
    (fun X => (#(X + B) : ℝ) / #X) ⟨A, by simp [hA]⟩
  simp only [mem_filter, mem_powerset] at hX hmin
  obtain ⟨hXA, hXne⟩ := hX
  have hXpos : (0 : ℝ) < #X := by exact_mod_cast hXne.card_pos
  have hApos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hP : ∀ A' ⊆ X, #(X + B) * #A' ≤ #(A' + B) * #X := by
    intro A' hA'
    rcases A'.eq_empty_or_nonempty with rfl | hne
    · simp
    have h1 := hmin A' ⟨hA'.trans hXA, hne⟩
    rw [div_le_div_iff₀ hXpos (by exact_mod_cast hne.card_pos)] at h1
    exact_mod_cast h1
  have hXK : (#(X + B) : ℝ) ≤ K * #X := by
    have h1 := hmin A ⟨Subset.rfl, hA⟩
    rw [div_le_iff₀ hXpos] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hXpos.le)
    rwa [div_le_iff₀ hApos]
  have hK0 : 0 ≤ K := by
    have h1 : 0 ≤ K * #X := le_trans (by positivity) hXK
    exact nonneg_of_mul_nonneg_left h1 hXpos
  refine ⟨X, hXA, hXne, fun h => ?_⟩
  induction h with
  | zero => simp
  | succ h ih =>
    have h1 : (#(h • B + X + B) : ℝ) * #X ≤ #(X + B) * #(h • B + X) := by
      exact_mod_cast pluennecke_petridis_inequality_add (h • B) hP
    have h2 : X + (h + 1) • B = h • B + X + B := by rw [succ_nsmul]; abel
    have h3 : h • B + X = X + h • B := add_comm _ _
    rw [h2]
    rw [h3] at h1 ⊢
    refine le_of_mul_le_mul_right (h1.trans ?_) hXpos
    calc (#(X + B) : ℝ) * #(X + h • B) ≤ (K * #X) * (K ^ h * #X) := by gcongr
      _ = K ^ (h + 1) * #X * #X := by ring

/-- The set `U = {0, ±e₁, …, ±e_d}` of lattice vectors. -/
def unitSteps (d : ℕ) : Finset (Fin d → ℤ) :=
  insert 0 (univ.image (fun i => Pi.single i 1) ∪ univ.image (fun i => Pi.single i (-1)))

theorem mem_unitSteps {d : ℕ} {a : Fin d → ℤ} :
    a ∈ unitSteps d ↔ a = 0 ∨ (lattice d).Adj 0 a := by
  simp only [unitSteps, mem_insert, mem_union, mem_image, mem_univ, true_and, lattice_adj,
    Pi.zero_apply, zero_add, zero_sub]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨i, by simp, fun j hj => by simp [hj]⟩
    · exact ⟨i, by simp, fun j hj => by simp [hj]⟩
  · rintro ⟨i, h | h, h'⟩
    · refine Or.inl ⟨i, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp [h]
      · simp [hj, h' j hj]
    · refine Or.inr ⟨i, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp [h]
      · simp [hj, h' j hj]

/-- `(D + U) ∖ D` consists of the outer neighbours of `D`. -/
theorem mem_outer {d : ℕ} {D : Finset (Fin d → ℤ)} {x : Fin d → ℤ} :
    x ∈ (D + unitSteps d) \ D ↔ x ∉ D ∧ ∃ y ∈ D, (lattice d).Adj y x := by
  rw [mem_sdiff, and_comm, mem_add]
  refine and_congr_right fun hx => ⟨?_, ?_⟩
  · rintro ⟨y, hy, a, ha, rfl⟩
    rcases mem_unitSteps.1 ha with rfl | ha
    · exact absurd (by simpa using hy) hx
    · exact ⟨y, hy, by simpa using lattice_adj_add y ha⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, x - y, mem_unitSteps.2 (Or.inr (by
      simpa [sub_eq_neg_add] using lattice_adj_add (-y) h)), by simp⟩

/-- The `2d + 1` vectors `0, ±e₁, …, ±e_d`, listed without repetition. -/
def stepVec {d : ℕ} : Option (Fin d × Bool) → Fin d → ℤ
  | none => 0
  | some (i, true) => Pi.single i 1
  | some (i, false) => Pi.single i (-1)

theorem stepVec_injective (d : ℕ) : Function.Injective (stepVec (d := d)) := by
  have aux : ∀ (i j : Fin d) (a b : ℤ), a ≠ 0 →
      (Pi.single i a : Fin d → ℤ) = Pi.single j b → i = j ∧ a = b := by
    intro i j a b ha h
    have h1 := congrFun h i
    by_cases hij : i = j
    · subst hij; simpa using h1
    · simp [hij, ha] at h1
  rintro (_ | ⟨i, _ | _⟩) (_ | ⟨j, _ | _⟩) h <;> simp only [stepVec] at h
  · rfl
  · simpa using (congrFun h j)
  · simpa using (congrFun h j)
  · simpa using (congrFun h i)
  · rw [(aux _ _ _ _ (by norm_num) h).1]
  · exact absurd (aux _ _ _ _ (by norm_num) h).2 (by norm_num)
  · simpa using (congrFun h i)
  · exact absurd (aux _ _ _ _ (by norm_num) h).2 (by norm_num)
  · rw [(aux _ _ _ _ (by norm_num) h).1]

theorem stepVec_mem {d : ℕ} (o : Option (Fin d × Bool)) : stepVec o ∈ unitSteps d := by
  rcases o with _ | ⟨i, _ | _⟩ <;> simp [stepVec, unitSteps]

/-- The growth constant `λ = (2d+1)^(1/m) - 1` of Proposition 3. -/
noncomputable def growth (m d : ℕ) : ℝ := (2 * (d : ℝ) + 1) ^ (1 / (m : ℝ)) - 1

theorem log_div_le_growth (m d : ℕ) : Real.log (2 * d + 1) / m ≤ growth m d := by
  have h : (0 : ℝ) < 2 * d + 1 := by positivity
  have h1 := Real.add_one_le_exp (Real.log (2 * d + 1) * (1 / m))
  rw [growth, Real.rpow_def_of_pos h]
  rw [div_eq_mul_one_div]
  linarith

/-- **Proposition 3.** Let `D ⊂ ℤ^d` be finite and disjoint from `D + mv` for all `v ≠ 0`. Then
`|(D + U) ∖ D| ≥ λ|D|` with `λ = (2d+1)^(1/m) - 1`. -/
theorem isoperimetry {m d : ℕ} (hm : 1 ≤ m) (D : Finset (Fin d → ℤ))
    (hD : ∀ v : Fin d → ℤ, v ≠ 0 → Disjoint D (D.image (· + (m : ℤ) • v))) :
    growth m d * #D ≤ #((D + unitSteps d) \ D) := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simp
  have hDpos : (0 : ℝ) < #D := by exact_mod_cast hne.card_pos
  have hsub : D ⊆ D + unitSteps d :=
    subset_add_left D (mem_unitSteps.2 (Or.inl rfl))
  set K : ℝ := #(D + unitSteps d) / #D with hKdef
  have hK1 : 1 ≤ K := by
    rw [hKdef, one_le_div hDpos]; exact_mod_cast card_le_card hsub
  obtain ⟨X, hXD, hXne, hX⟩ := plunnecke_petridis (B := unitSteps d) (K := K) hne
    (by rw [hKdef, div_mul_cancel₀ _ hDpos.ne'])
  have hXpos : (0 : ℝ) < #X := by exact_mod_cast hXne.card_pos
  -- the translates of `X` by the `2d + 1` vectors `m • stepVec o` are disjoint
  have hcard : (2 * d + 1) * #X ≤ #(X + m • unitSteps d) := by
    have h1 : #((univ : Finset (Option (Fin d × Bool))) ×ˢ X) ≤ #(X + m • unitSteps d) := by
      refine card_le_card_of_injOn (fun p => p.2 + m • stepVec p.1) ?_ ?_
      · rintro ⟨o, x⟩ h
        exact add_mem_add (by simpa using h) (nsmul_mem_nsmul (stepVec_mem o))
      · rintro ⟨o, x⟩ h ⟨o', x'⟩ h' he
        simp only [coe_product, Set.mem_prod, mem_coe] at h h'
        simp only at he
        have hoo : o = o' := by
          by_contra hoo
          have hv : stepVec o - stepVec o' ≠ 0 :=
            fun h0 => hoo (stepVec_injective d (sub_eq_zero.1 h0))
          refine disjoint_left.1 (hD _ hv) (hXD h'.2) (mem_image.2 ⟨x, hXD h.2, ?_⟩)
          have h3 : ((m : ℤ) • (stepVec o - stepVec o') : Fin d → ℤ)
              = m • stepVec o - m • stepVec o' := by
            rw [smul_sub, natCast_zsmul, natCast_zsmul]
          rw [h3, ← add_sub_assoc, he, add_sub_cancel_right]
        subst hoo
        rw [add_right_cancel he]
    refine le_trans (le_of_eq ?_) h1
    simp only [card_product, card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    ring
  have hmain : (2 * (d : ℝ) + 1) ≤ K ^ m := by
    have h1 : ((2 * d + 1 : ℕ) : ℝ) * #X ≤ K ^ m * #X :=
      le_trans (by exact_mod_cast hcard) (hX m)
    exact_mod_cast le_of_mul_le_mul_right h1 hXpos
  have hroot : (2 * (d : ℝ) + 1) ^ (1 / (m : ℝ)) ≤ K := by
    have h1 := Real.rpow_le_rpow (by positivity) hmain (show 0 ≤ 1 / (m : ℝ) by positivity)
    rwa [one_div, Real.pow_rpow_inv_natCast (by linarith) (by omega), ← one_div] at h1
  have h2 : (#((D + unitSteps d) \ D) : ℝ) = (K - 1) * #D := by
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), sub_mul, hKdef,
      div_mul_cancel₀ _ hDpos.ne', one_mul]
  rw [h2, growth]
  gcongr

end AlonTorusSpine
