import Conjectures.CillerueloQuasiSidon.BoundaryArith
import Mathlib.Tactic

/-!
# Boundary data as functions of the level

`BoundaryData` collects the conclusion of `exists_boundary_data_two` for given parameters.
`exists_boundary_funs` chooses the shifts, the enumeration and the numbers `τ` as functions of the
level `h` so that they can be handed to a path theorem before the level of its first stage is known.
-/

open Finset
open scoped Classical

namespace CillerueloQuasiSidon

/-- The conclusion of `exists_boundary_data_two`, with an inverse `ordOf` of the enumeration. -/
structure BoundaryData (W n n' X0 Y X1 Aq : ℕ) (shift : ℕ → ℕ → ℕ) (mm : ℕ)
    (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ) : Prop where
  hsh : ∀ i < n, ∀ w, shift i w ≤ X0 ^ 2
  hlev : ∀ k < mm, (W + 1) / 2 ≤ levE k ∧ levE k < W ∧ IsLevel (levE k) (wordE k)
  hidx : ∀ k < mm, idxE k < X0
  hdist : ∀ k < mm, ∀ k' < mm, wordE k = wordE k' → idxE k = idxE k' → k = k'
  hcomp : ∀ l, (W + 1) / 2 ≤ l → l < W → ∀ w, IsLevel l w → ∀ x < X0,
    ∃ k < mm, wordE k = w ∧ idxE k = x
  hτr : ∀ i < n, ∀ j < n', ∀ k < mm, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2
  hτsep : ∀ i < n, ∀ j < n', ∀ k < mm, ∀ k' < mm, k ≠ k' →
    (∃ t ∈ ({0} : Finset ℤ), ∃ t' ∈ ({0} : Finset ℤ),
      obs (1 * stepFun n' X1 j) (stepFun n Y i) (fun w => ((Aq * w : ℕ) : ℤ))
        (shift i) (wordE k) (idxE k) t = obs (1 * stepFun n' X1 j)
        (stepFun n Y i) (fun w => ((Aq * w : ℕ) : ℤ)) (shift i)
        (wordE k') (idxE k') t') →
    1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|
  hord : ∀ i < mm, ordOf (wordE i) (idxE i) = i

/-- `exists_boundary_data_two` with the inverse of the enumeration. -/
theorem exists_boundary_data_ord (W n n' X0 Y X1 Aq : ℕ) (hn4 : n' ≤ 4 ^ W)
    (hc : n ≤ ((Ioc Y (4 * Y)).filter Nat.Prime).card)
    (hc' : n' ≤ ((Ioc X1 (4 * X1)).filter Nat.Prime).card)
    (hmul : X0 * 2 ^ W ≤ X1) (hgap : 4 * Y < X1) (hT : 4 * X1 + 1 ≤ X0 * X0) :
    ∃ (shift : ℕ → ℕ → ℕ) (mm : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
      (ordOf : ℕ → ℕ → ℕ), BoundaryData W n n' X0 Y X1 Aq shift mm wordE idxE levE τ ordOf := by
  obtain ⟨shift, mm, wordE, idxE, levE, τ, hsh, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
    exists_boundary_data_two W n n' X0 Y X1 Aq hn4 hc hc' hmul hgap hT
  refine ⟨shift, mm, wordE, idxE, levE, τ,
    fun w x => if h : ∃ k, k < mm ∧ wordE k = w ∧ idxE k = x then h.choose else 0,
    ⟨hsh, hlev, hidx, hdist, hcomp, hτr, hτsep, ?_⟩⟩
  intro i hi
  have hex : ∃ k', k' < mm ∧ wordE k' = wordE i ∧ idxE k' = idxE i := ⟨i, hi, rfl, rfl⟩
  simp only [hex, dite_true]
  obtain ⟨q1, q2, q3⟩ := hex.choose_spec
  exact hdist _ q1 _ hi q2 q3

/-- The boundary data as functions of the level, for parameters depending on the level. -/
theorem exists_boundary_funs (W n n' : ℕ) (X0f Yf X1f Aqf : ℕ → ℕ) (H : ℕ) (hn4 : n' ≤ 4 ^ W)
    (hc : ∀ h, H ≤ h → n ≤ ((Ioc (Yf h) (4 * Yf h)).filter Nat.Prime).card)
    (hc' : ∀ h, H ≤ h → n' ≤ ((Ioc (X1f h) (4 * X1f h)).filter Nat.Prime).card)
    (hmul : ∀ h, H ≤ h → X0f h * 2 ^ W ≤ X1f h) (hgap : ∀ h, H ≤ h → 4 * Yf h < X1f h)
    (hT : ∀ h, H ≤ h → 4 * X1f h + 1 ≤ X0f h * X0f h) :
    ∃ (shiftX : ℕ → ℕ → ℕ → ℕ) (mmX : ℕ → ℕ) (wordX idxX levX : ℕ → ℕ → ℕ)
      (τX : ℕ → ℕ → ℕ → ℕ → ℝ) (ordX : ℕ → ℕ → ℕ → ℕ), ∀ h, H ≤ h →
      BoundaryData W n n' (X0f h) (Yf h) (X1f h) (Aqf h) (shiftX h) (mmX h) (wordX h) (idxX h)
        (levX h) (τX h) (ordX h) := by
  have key : ∀ h, ∃ (shift : ℕ → ℕ → ℕ) (mm : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
      (ordOf : ℕ → ℕ → ℕ), H ≤ h → BoundaryData W n n' (X0f h) (Yf h) (X1f h) (Aqf h) shift mm
        wordE idxE levE τ ordOf := by
    intro h
    by_cases hh : H ≤ h
    · obtain ⟨shift, mm, wordE, idxE, levE, τ, ordOf, hb⟩ := exists_boundary_data_ord W n n'
        (X0f h) (Yf h) (X1f h) (Aqf h) hn4 (hc h hh) (hc' h hh) (hmul h hh) (hgap h hh) (hT h hh)
      exact ⟨shift, mm, wordE, idxE, levE, τ, ordOf, fun _ => hb⟩
    · exact ⟨fun _ _ => 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ _ => 0, fun _ _ => 0,
        fun h' => absurd h' hh⟩
  choose shiftX mmX wordX idxX levX τX ordX hX using key
  exact ⟨shiftX, mmX, wordX, idxX, levX, τX, ordX, hX⟩

end CillerueloQuasiSidon
