import Conjectures.CillerueloQuasiSidon.StageExists

/-!
# Arithmetic of an ordinary boundary between two stages of one generation

Two consecutive stages of a generation share `p`, `P` and the lower modulus, so the younger stage has
no inserted line (`F₂ = 1`, the line set is `{0}`), the number of indices is
`X0 = ⌊2^h / (32 p P)⌋` for the older stage and `X0' = ⌊2^{h+W} / (32 p P)⌋` for the younger one, and
the steps of both are the canonical prime steps `stepFun` (`StageExists`).

`exists_boundary_data` applies `exists_shifts_tau` to these steps: the old steps are invertible modulo
the new steps (they are smaller primes), the separation is empty (`{0} - {0} = {0}`), the new steps
exceed `X0`, and the probability condition follows from `X0 2^W ≤ X0'`. It returns shifts bounded
by `X0²`, exactly the bound that `exists_stage` accepts, the enumeration of the old inputs and the
numbers `τ` with the separation required by `cross_inj`.
-/

open Finset

namespace CillerueloQuasiSidon

lemma diffSet_singleton_zero : diffSet ({0} : Finset ℤ) = {0} := by
  simp [diffSet]

lemma X0_mul_le (D h W : ℕ) (hD : 0 < D) : 2 ^ h / D * 2 ^ W ≤ 2 ^ (h + W) / D := by
  rw [Nat.le_div_iff_mul_le hD, pow_add]
  calc 2 ^ h / D * 2 ^ W * D = (2 ^ h / D * D) * 2 ^ W := by ring
    _ ≤ 2 ^ h * 2 ^ W := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

/-- **Shifts, enumeration and `τ` at an ordinary boundary** with `n` older and `n'` younger labels. -/
theorem exists_boundary_data_two (W n n' X0 Y X1 Aq : ℕ) (hn4 : n' ≤ 4 ^ W)
    (hc : n ≤ ((Ioc Y (4 * Y)).filter Nat.Prime).card)
    (hc' : n' ≤ ((Ioc X1 (4 * X1)).filter
      Nat.Prime).card)
    (hmul : X0 * 2 ^ W ≤ X1) (hgap : 4 * Y < X1)
    (hT : 4 * X1 + 1 ≤ X0 * X0) :
    ∃ (shift : ℕ → ℕ → ℕ) (m : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ),
      (∀ i < n, ∀ w, shift i w ≤ X0 ^ 2) ∧
      (∀ k < m, (W + 1) / 2 ≤ levE k ∧ levE k < W ∧ IsLevel (levE k) (wordE k)) ∧
      (∀ k < m, idxE k < X0) ∧
      (∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k') ∧
      (∀ l, (W + 1) / 2 ≤ l → l < W → ∀ w, IsLevel l w → ∀ x < X0,
        ∃ k < m, wordE k = w ∧ idxE k = x) ∧
      (∀ i < n, ∀ j < n', ∀ k < m, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2) ∧
      (∀ i < n, ∀ j < n', ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ t ∈ ({0} : Finset ℤ), ∃ t' ∈ ({0} : Finset ℤ),
          obs (1 * stepFun n' X1 j) (stepFun n Y i)
            (fun w => ((Aq * w : ℕ) : ℤ))
            (shift i) (wordE k) (idxE k) t = obs (1 * stepFun n' X1 j)
            (stepFun n Y i) (fun w => ((Aq * w : ℕ) : ℤ)) (shift i)
            (wordE k') (idxE k') t') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|) := by
  obtain ⟨hs0, -⟩ := stepFun_spec hc
  obtain ⟨hs1, -⟩ := stepFun_spec hc'
  have hdz : ∀ d ∈ diffSet (diffSet ({0} : Finset ℤ)), d = 0 := by
    intro d hd
    rw [diffSet_singleton_zero, diffSet_singleton_zero] at hd
    simpa using hd
  obtain ⟨shift, m, wordE, idxE, levE, τ, hsh, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
    exists_shifts_tau W n n' X0 X0 (X0 * X0 + 1) 1 Aq (stepFun n Y) (stepFun n' X1)
      (fun _ => {0}) (Nat.succ_pos _) le_rfl hn4
      (fun i hi j hj => by
        rw [one_mul, ZMod.isUnit_iff_coprime]
        have hpr := (hs1 j hj).1
        refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpr).2 fun hdvd => ?_)
        have h1 := Nat.le_of_dvd (hs0 i hi).1.pos hdvd
        have h2 := (hs0 i hi).2.2
        have h3 := (hs1 j hj).2.1
        omega)
      (fun i hi j hj d hd hne k hk => by
        exact absurd (by rw [hdz d hd]; simp) hne)
      (fun j hj => ⟨by rw [one_mul]; exact (hs1 j hj).1.pos, by
        rw [one_mul]; have := (hs1 j hj).2.2; omega⟩)
      (fun j hj => by
        rw [one_mul]
        have := (hs1 j hj).2.1
        have : X0 ≤ X0 * 2 ^ W := Nat.le_mul_of_pos_right _ (by positivity)
        omega)
      (fun j hj r hr => by
        rw [Finset.mem_singleton] at hr
        subst hr
        exact ⟨le_rfl, by have := (hs1 j hj).1.pos; push_cast; omega⟩)
      (fun j hj => by
        rw [diffSet_singleton_zero, Finset.card_singleton, one_mul]
        have := (hs1 j hj).2.1
        have h2 : X0 * 2 ^ W ≤ X1 := hmul
        have h3 : 0 < 2 ^ W := by positivity
        nlinarith)
  exact ⟨shift, m, wordE, idxE, levE, τ, fun i hi w => by
    have := hsh i hi w
    rw [sq]; omega, hlev, hidx, hdist, hcomp, hτr, hτsep⟩

/-- The same with old steps `stepFun n Y` for a base `Y` which need not be the index bound `X0`:
the older stage of a change of plane has the steps of the preceding insertion. -/
theorem exists_boundary_data_steps (W n X0 Y X1 Aq : ℕ) (hn4 : n ≤ 4 ^ W)
    (hc : n ≤ ((Ioc Y (4 * Y)).filter Nat.Prime).card)
    (hc' : n ≤ ((Ioc X1 (4 * X1)).filter
      Nat.Prime).card)
    (hmul : X0 * 2 ^ W ≤ X1) (hgap : 4 * Y < X1)
    (hT : 4 * X1 + 1 ≤ X0 * X0) :
    ∃ (shift : ℕ → ℕ → ℕ) (m : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ),
      (∀ i < n, ∀ w, shift i w ≤ X0 ^ 2) ∧
      (∀ k < m, (W + 1) / 2 ≤ levE k ∧ levE k < W ∧ IsLevel (levE k) (wordE k)) ∧
      (∀ k < m, idxE k < X0) ∧
      (∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k') ∧
      (∀ l, (W + 1) / 2 ≤ l → l < W → ∀ w, IsLevel l w → ∀ x < X0,
        ∃ k < m, wordE k = w ∧ idxE k = x) ∧
      (∀ i < n, ∀ j < n, ∀ k < m, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2) ∧
      (∀ i < n, ∀ j < n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ t ∈ ({0} : Finset ℤ), ∃ t' ∈ ({0} : Finset ℤ),
          obs (1 * stepFun n X1 j) (stepFun n Y i)
            (fun w => ((Aq * w : ℕ) : ℤ))
            (shift i) (wordE k) (idxE k) t = obs (1 * stepFun n X1 j)
            (stepFun n Y i) (fun w => ((Aq * w : ℕ) : ℤ)) (shift i)
            (wordE k') (idxE k') t') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|) :=
  exists_boundary_data_two W n n X0 Y X1 Aq hn4 hc hc' hmul hgap hT

/-- **Shifts, enumeration and `τ` at an ordinary boundary**, for any two index bounds with
`X0 · 2^W ≤ X1`. -/
theorem exists_boundary_data_of (W n X0 X1 Aq : ℕ) (hn4 : n ≤ 4 ^ W)
    (hc : n ≤ ((Ioc X0 (4 * X0)).filter Nat.Prime).card)
    (hc' : n ≤ ((Ioc X1 (4 * X1)).filter
      Nat.Prime).card)
    (hmul : X0 * 2 ^ W ≤ X1) (hgap : 4 * X0 < X1)
    (hT : 4 * X1 + 1 ≤ X0 * X0) :
    ∃ (shift : ℕ → ℕ → ℕ) (m : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ),
      (∀ i < n, ∀ w, shift i w ≤ X0 ^ 2) ∧
      (∀ k < m, (W + 1) / 2 ≤ levE k ∧ levE k < W ∧ IsLevel (levE k) (wordE k)) ∧
      (∀ k < m, idxE k < X0) ∧
      (∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k') ∧
      (∀ l, (W + 1) / 2 ≤ l → l < W → ∀ w, IsLevel l w → ∀ x < X0,
        ∃ k < m, wordE k = w ∧ idxE k = x) ∧
      (∀ i < n, ∀ j < n, ∀ k < m, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2) ∧
      (∀ i < n, ∀ j < n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ t ∈ ({0} : Finset ℤ), ∃ t' ∈ ({0} : Finset ℤ),
          obs (1 * stepFun n X1 j) (stepFun n X0 i)
            (fun w => ((Aq * w : ℕ) : ℤ))
            (shift i) (wordE k) (idxE k) t = obs (1 * stepFun n X1 j)
            (stepFun n X0 i) (fun w => ((Aq * w : ℕ) : ℤ)) (shift i)
            (wordE k') (idxE k') t') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|) :=
  exists_boundary_data_steps W n X0 X0 X1 Aq hn4 hc hc' hmul hgap hT

/-- **Shifts, enumeration and `τ` at an ordinary boundary.** See the module docstring. -/
theorem exists_boundary_data (W n p P h Aq : ℕ) (hD : 0 < 32 * p * P) (hn4 : n ≤ 4 ^ W)
    (hc : n ≤ ((Ioc (2 ^ h / (32 * p * P)) (4 * (2 ^ h / (32 * p * P)))).filter Nat.Prime).card)
    (hc' : n ≤ ((Ioc (2 ^ (h + W) / (32 * p * P)) (4 * (2 ^ (h + W) / (32 * p * P)))).filter
      Nat.Prime).card)
    (hgap : 4 * (2 ^ h / (32 * p * P)) < 2 ^ (h + W) / (32 * p * P))
    (hT : 4 * (2 ^ (h + W) / (32 * p * P)) + 1 ≤ (2 ^ h / (32 * p * P)) * (2 ^ h / (32 * p * P))) :
    ∃ (shift : ℕ → ℕ → ℕ) (m : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ),
      (∀ i < n, ∀ w, shift i w ≤ (2 ^ h / (32 * p * P)) ^ 2) ∧
      (∀ k < m, (W + 1) / 2 ≤ levE k ∧ levE k < W ∧ IsLevel (levE k) (wordE k)) ∧
      (∀ k < m, idxE k < 2 ^ h / (32 * p * P)) ∧
      (∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k') ∧
      (∀ l, (W + 1) / 2 ≤ l → l < W → ∀ w, IsLevel l w → ∀ x < 2 ^ h / (32 * p * P),
        ∃ k < m, wordE k = w ∧ idxE k = x) ∧
      (∀ i < n, ∀ j < n, ∀ k < m, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2) ∧
      (∀ i < n, ∀ j < n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ t ∈ ({0} : Finset ℤ), ∃ t' ∈ ({0} : Finset ℤ),
          obs (1 * stepFun n (2 ^ (h + W) / (32 * p * P)) j) (stepFun n (2 ^ h / (32 * p * P)) i)
            (fun w => ((Aq * w : ℕ) : ℤ))
            (shift i) (wordE k) (idxE k) t = obs (1 * stepFun n (2 ^ (h + W) / (32 * p * P)) j)
            (stepFun n (2 ^ h / (32 * p * P)) i) (fun w => ((Aq * w : ℕ) : ℤ)) (shift i)
            (wordE k') (idxE k') t') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|) :=
  exists_boundary_data_of W n _ _ Aq hn4 hc hc' (X0_mul_le _ h W hD) hgap hT

/-- **The side conditions of `exists_boundary_data` hold for every large `h`.** -/
theorem boundary_hyps_large (W n p P : ℕ) (hW3 : 3 ≤ W) (hD : 0 < 32 * p * P) :
    ∃ h₁ : ℕ, ∀ h, h₁ ≤ h →
      n ≤ ((Ioc (2 ^ h / (32 * p * P)) (4 * (2 ^ h / (32 * p * P)))).filter Nat.Prime).card ∧
      n ≤ ((Ioc (2 ^ (h + W) / (32 * p * P)) (4 * (2 ^ (h + W) / (32 * p * P)))).filter
        Nat.Prime).card ∧
      4 * (2 ^ h / (32 * p * P)) < 2 ^ (h + W) / (32 * p * P) ∧
      4 * (2 ^ (h + W) / (32 * p * P)) + 1 ≤
        (2 ^ h / (32 * p * P)) * (2 ^ h / (32 * p * P)) := by
  obtain ⟨N₀, hN₀⟩ := many_primes n
  set D := 32 * p * P with hDdef
  set C := max (max N₀ 1) (8 * 2 ^ W) with hC
  refine ⟨D * C, fun h hh => ?_⟩
  have h2h : D * C ≤ 2 ^ h := le_trans hh (Nat.lt_two_pow_self).le
  set X0 := 2 ^ h / D with hX0
  set X1 := 2 ^ (h + W) / D with hX1
  have hCX : C ≤ X0 := (Nat.le_div_iff_mul_le hD).2 (by rw [mul_comm]; exact h2h)
  have hXN : N₀ ≤ X0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCX
  have hX1' : 1 ≤ X0 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCX
  have h8 : 8 * 2 ^ W ≤ X0 := le_trans (le_max_right _ _) hCX
  have hmul : X0 * 2 ^ W ≤ X1 := X0_mul_le D h W hD
  have hup : X1 < 2 ^ W * (X0 + 1) := by
    obtain ⟨-, h2⟩ := div_bounds (2 ^ h) D hD
    rw [← hX0] at h2
    rw [hX1, Nat.div_lt_iff_lt_mul hD, pow_add]
    calc 2 ^ h * 2 ^ W < (X0 + 1) * D * 2 ^ W := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      _ = 2 ^ W * (X0 + 1) * D := by ring
  have hX1X0 : X0 ≤ X1 := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hmul
  have h2W : 8 ≤ 2 ^ W := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW3
  refine ⟨hN₀ X0 hXN, hN₀ X1 (le_trans hXN hX1X0), ?_, ?_⟩
  · have : 8 * X0 ≤ X0 * 2 ^ W := by nlinarith
    omega
  · have h1 : 4 * (2 ^ W * (X0 + 1)) + 1 ≤ X0 * X0 := by nlinarith
    omega

end CillerueloQuasiSidon
