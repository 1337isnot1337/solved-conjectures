import Conjectures.CillerueloQuasiSidon.CrossInject
import Conjectures.CillerueloQuasiSidon.LowerLayout
import Conjectures.CillerueloQuasiSidon.PlaneOffsets

/-!
# Injectivity of the sum at a change of active plane (planes.md)

The analogue of `cross_inj` (`CrossInject`) when the active plane changes between the two stages.
The lower part carries two planes. The older mark is active in the old plane over `𝔽_P` (offset
`off`, travel `trav μ` along `dir μ`, grid input `zc ∈ ZMod M`) and contributes the point
`sB μ • dir' μ` of a full line in the new plane. The younger mark contributes the point
`sA ν • dir ν` of a full line in the old plane and is active in the new plane over `𝔽_{P'}`
(offset `off'`, travel `trav ν` along `dir' ν`, grid input `zc' ∈ ZMod M'`).

`cross_inj_switch`: on retained pairs the sum of the values is injective. The inputs and the
closeness of `τ` come from `plane_switch_decode`, the old input, the inserted digit and the new
word and index from `cross_decode`; once the offsets are known, the older travel and the younger
line parameter are the two coordinates of the sum in the old plane, and symmetrically in the new
plane. The line parameters are arbitrary residues: no bound on them is needed.

In `cross_inj_switch` the lower parts are abstract (`lowerO` for the older mark, `lowerN` for the
younger one, `hCL`, `hCR`). `cross_inj_switch_layout` instantiates them for the concrete packed
layout: label point, old plane in radix `4 P²` at position `1`, new plane in radix `4 P'²` at
position `3`, further digits elsewhere. `Stage.crs_inj_switch` (in `StageSwitch`) applies it to
`Stage` records.
-/

open Finset

namespace CillerueloQuasiSidon

/-- **Injectivity at a change of active plane, abstract lower positions.** See the module
docstring. -/
theorem cross_inj_switch {κ K : Type*} {P M P' M' W : ℕ} [Fact P.Prime] [NeZero M]
    [Fact P'.Prime] [NeZero M']
    (ρ δ : ℝ) (hρ0 : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10 ^ 9) (hρ : 4 * M * ρ ≤ δ / 2 ^ W)
    (ρ' : ℝ) (hρ' : 2 * M' * ρ' ≤ δ)
    (U₂ Aq Bq F₂ A X n : ℕ)
    (step stepN : ℕ → ℕ) (shift shiftN : ℕ → ℕ → ℕ) (S : ℕ → Finset ℤ)
    (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
    (hXA : X ≤ A) (hidxE : ∀ j < n, idxE j < X) (hlevE : ∀ j < n, levE j < W)
    (hdistinct : ∀ i < n, ∀ j < n, wordE i = wordE j → idxE i = idxE j → i = j)
    (lab ord word idx r trav lowerO lowerN : κ → ℕ) (zc : κ → ZMod M)
    (off dir : κ → ZMod P × ZMod P) (zc' : κ → ZMod M') (off' dir' : κ → ZMod P' × ZMod P')
    (sA : κ → ZMod P) (sB : κ → ZMod P') (key : κ → K)
    (Crs : κ → κ → Prop)
    (hord : ∀ μ ν, Crs μ ν → ord μ < n)
    (hτr : ∀ μ ν, Crs μ ν → 1 / 4 ≤ τ (lab μ) (lab ν) (ord μ) ∧ τ (lab μ) (lab ν) (ord μ) ≤ 1 / 2)
    (hQpos : ∀ μ ν, Crs μ ν → 0 < F₂ * stepN (lab ν))
    (hunit : ∀ μ ν, Crs μ ν → IsUnit ((step (lab μ) : ℕ) : ZMod (F₂ * stepN (lab ν))))
    (hsep : ∀ μ ν, Crs μ ν →
      Separated (F₂ * stepN (lab ν)) (step (lab μ)) A (diffSet (diffSet (S (lab ν)))))
    (hXQ : ∀ μ ν, Crs μ ν → X ≤ F₂ * stepN (lab ν))
    (hS : ∀ μ ν, Crs μ ν → ∀ t ∈ S (lab ν), 0 ≤ t ∧ t < F₂ * stepN (lab ν))
    (hτsep : ∀ μ ν, Crs μ ν → ∀ i < n, ∀ j < n, i ≠ j →
      (∃ t ∈ S (lab ν), ∃ t' ∈ S (lab ν),
        obs (F₂ * stepN (lab ν)) (step (lab μ)) (fun w => ((Aq * w : ℕ) : ℤ)) (shift (lab μ))
            (wordE i) (idxE i) t =
          obs (F₂ * stepN (lab ν)) (step (lab μ)) (fun w => ((Aq * w : ℕ) : ℤ)) (shift (lab μ))
            (wordE j) (idxE j) t') →
      1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE i) (levE j) <
        |τ (lab μ) (lab ν) i - τ (lab μ) (lab ν) j|)
    (hr : ∀ μ ν, Crs μ ν → ((r ν : ℕ) : ℤ) ∈ S (lab ν))
    (hbelow : ∀ μ ν, Crs μ ν →
      Aq * wordE (ord μ) + step (lab μ) * idxE (ord μ) + shift (lab μ) (wordE (ord μ)) + r ν +
        F₂ * (stepN (lab ν) * idx ν + shiftN (lab ν) (word ν)) < F₂ * Bq)
    (hdet : ∀ μ ν, Crs μ ν → det2 (dir μ) (dir ν) ≠ 0)
    (hdet' : ∀ μ ν, Crs μ ν → det2 (dir' μ) (dir' ν) ≠ 0)
    (htrav : ∀ μ ν, Crs μ ν → (trav μ : ℝ) * M * 2 ^ levE (ord μ) ≤ δ * P ∧
      (trav ν : ℝ) * M' ≤ δ * P')
    (hoffC : ∀ μ ν, Crs μ ν →
      Near (((crd (dir μ) (dir ν) (off μ)).1.val : ℝ) / P -
        (((zc μ).val : ℝ) + τ (lab μ) (lab ν) (ord μ)) / M) ρ ∧
      Near (((crd (dir' μ) (dir' ν) (off' ν)).2.val : ℝ) / P' - ((zc' ν).val : ℝ) / M') ρ')
    (hlow : ∀ μ, 2 * lowerO μ < U₂ ∧ 2 * lowerN μ < U₂)
    (hCL : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lowerO μ + lowerN ν = lowerO μ' + lowerN ν' →
      lab μ = lab μ' ∧ lab ν = lab ν' ∧ dir μ = dir μ' ∧ dir ν = dir ν' ∧
      dir' μ = dir' μ' ∧ dir' ν = dir' ν' ∧ key μ = key μ' ∧ key ν = key ν' ∧
      off μ + smul2 (trav μ : ZMod P) (dir μ) + smul2 (sA ν) (dir ν) =
        off μ' + smul2 (trav μ' : ZMod P) (dir μ') + smul2 (sA ν') (dir ν') ∧
      smul2 (sB μ) (dir' μ) + (off' ν + smul2 (trav ν : ZMod P') (dir' ν)) =
        smul2 (sB μ') (dir' μ') + (off' ν' + smul2 (trav ν' : ZMod P') (dir' ν')))
    (hoffO : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lab μ = lab μ' → ord μ = ord μ' →
      zc μ = zc μ' → key μ = key μ' → off μ = off μ')
    (hoffN : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lab ν = lab ν' → word ν = word ν' →
      idx ν = idx ν' → r ν = r ν' → zc' ν = zc' ν' → key ν = key ν' → off' ν = off' ν')
    (hCR : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lowerO μ + lowerN ν = lowerO μ' + lowerN ν' →
      lab μ = lab μ' → ord μ = ord μ' → zc μ = zc μ' → key μ = key μ' → trav μ = trav μ' →
      sB μ = sB μ' → lab ν = lab ν' → word ν = word ν' → idx ν = idx ν' → r ν = r ν' →
      zc' ν = zc' ν' → key ν = key ν' → trav ν = trav ν' → sA ν = sA ν' → μ = μ' ∧ ν = ν')
    {μ ν μ' ν' : κ} (hc : Crs μ ν) (hc' : Crs μ' ν')
    (hsum : oldVal U₂ Aq step shift (lab μ) (wordE (ord μ)) (idxE (ord μ)) (lowerO μ) +
        newVal U₂ F₂ Bq stepN shiftN (lab ν) (word ν) (idx ν) (r ν) (lowerN ν) =
      oldVal U₂ Aq step shift (lab μ') (wordE (ord μ')) (idxE (ord μ')) (lowerO μ') +
        newVal U₂ F₂ Bq stepN shiftN (lab ν') (word ν') (idx ν') (r ν') (lowerN ν')) :
    μ = μ' ∧ ν = ν' := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have : NeZero P := ⟨(Fact.out : P.Prime).ne_zero⟩
  have hP' : (0 : ℝ) < P' := by exact_mod_cast (Fact.out : P'.Prime).pos
  have hM' : 0 < M' := Nat.pos_of_ne_zero (NeZero.ne M')
  have : NeZero P' := ⟨(Fact.out : P'.Prime).ne_zero⟩
  -- separating the upper and lower parts
  unfold oldVal newVal at hsum
  have hsum' : U₂ * ((Aq * wordE (ord μ) + step (lab μ) * idxE (ord μ) +
        shift (lab μ) (wordE (ord μ))) +
      (F₂ * (Bq * word ν + stepN (lab ν) * idx ν + shiftN (lab ν) (word ν)) + r ν)) +
        (lowerO μ + lowerN ν) =
      U₂ * ((Aq * wordE (ord μ') + step (lab μ') * idxE (ord μ') +
        shift (lab μ') (wordE (ord μ'))) +
      (F₂ * (Bq * word ν' + stepN (lab ν') * idx ν' + shiftN (lab ν') (word ν')) + r ν')) +
        (lowerO μ' + lowerN ν') := by
    rw [mul_add, mul_add]; linarith
  have l1 := (hlow μ).1; have l2 := (hlow ν).2; have l3 := (hlow μ').1; have l4 := (hlow ν').2
  obtain ⟨hUp, hLow⟩ := split_sum (by omega) (by omega) hsum'
  -- labels, directions, keys and the two plane sums
  obtain ⟨hl1, hl2, hd1, hd2, hd1', hd2', hk1, hk2, hpA, hpB⟩ := hCL μ ν μ' ν' hc hc' hLow
  have hd := hdet μ ν hc
  have hd' := hdet' μ ν hc
  rw [← hd1, ← hd2] at hpA
  rw [← hd1', ← hd2'] at hpB
  -- the first coordinate in the old plane, the second in the new one
  have hs₁ : (crd (dir μ) (dir ν) (off μ)).1 + (trav μ : ZMod P) =
      (crd (dir μ) (dir ν) (off μ')).1 + (trav μ' : ZMod P) := by
    have := congrArg (fun q => (crd (dir μ) (dir ν) q).1) hpA
    simpa only [crd_add, crd_smul_left hd, crd_smul_right hd, Prod.fst_add, add_zero] using this
  have hs₂ : (crd (dir' μ) (dir' ν) (off' ν)).2 + (trav ν : ZMod P') =
      (crd (dir' μ) (dir' ν) (off' ν')).2 + (trav ν' : ZMod P') := by
    have := congrArg (fun q => (crd (dir' μ) (dir' ν) q).2) hpB
    simpa only [crd_add, crd_smul_left hd', crd_smul_right hd', Prod.snd_add, zero_add] using this
  obtain ⟨hA1, hB2⟩ := hoffC μ ν hc
  obtain ⟨hA1', hB2'⟩ := hoffC μ' ν' hc'
  rw [← hd1, ← hd2] at hA1'
  rw [← hd1', ← hd2'] at hB2'
  rw [← hl1, ← hl2] at hA1'
  have hτ1 := hτr μ ν hc
  have hτ2 := hτr μ' ν' hc'
  rw [← hl1, ← hl2] at hτ2
  obtain ⟨t1, t2⟩ := htrav μ ν hc
  obtain ⟨t3, t4⟩ := htrav μ' ν' hc'
  have h2ρ : 2 * M * ρ ≤ δ := by
    have : δ / 2 ^ W ≤ δ := div_le_self hδ0 (one_le_pow₀ (by norm_num))
    have : 0 ≤ M * ρ := mul_nonneg (by positivity) hρ0
    nlinarith
  obtain ⟨hz1, hz2, hτclose⟩ := plane_switch_decode (P := P) (M := M) (P' := P') (M' := M')
    ρ ρ' δ hδ0 (by linarith [show (1 : ℝ) / 10 ^ 9 ≤ 1 / 256 by norm_num]) h2ρ hρ'
    (zc μ) (zc μ') (zc' ν) (zc' ν') _ _ hτ1 hτ2 (levE (ord μ)) (levE (ord μ'))
    (trav μ) (trav μ') (trav ν) (trav ν') _ _ _ _ hA1 hA1' hB2 hB2' t1 t3 t2 t4 hs₁ hs₂
  -- the upper part
  have hS' := hS μ ν hc
  have hr1 := hr μ ν hc
  have hr2 := hr μ' ν' hc'
  rw [← hl2] at hr2
  have hb1 := hbelow μ ν hc
  have hb2 := hbelow μ' ν' hc'
  rw [← hl1, ← hl2] at hb2 hUp
  obtain ⟨hij, hrr, hw, hy⟩ := cross_decode W n (F₂ * stepN (lab ν)) (step (lab μ)) A X M F₂ Bq
    (stepN (lab ν)) (S (lab ν)) (fun w => ((Aq * w : ℕ) : ℤ)) (shift (lab μ)) (shiftN (lab ν))
    wordE idxE levE (τ (lab μ) (lab ν)) ρ δ rfl (hQpos μ ν hc) (hunit μ ν hc) (hsep μ ν hc) hXA
    (hXQ μ ν hc) hS' hidxE hlevE (hτsep μ ν hc) hδ0 hδ hρ hdistinct (hord μ ν hc) (hord μ' ν' hc')
    hr1 hr2 (w₁ := word ν) (w₂ := word ν') (y₁ := idx ν) (y₂ := idx ν')
    ⟨by positivity, by have h := hb1; zify at h; push_cast; linarith⟩
    ⟨by positivity, by have h := hb2; zify at h; push_cast; linarith⟩
    (by have h := hUp; zify at h; push_cast; linarith) hτclose
  have hrr' : r ν = r ν' := by exact_mod_cast hrr
  -- the travel parameters
  have ho1 : off μ = off μ' := hoffO μ ν μ' ν' hc hc' hl1 hij hz1 hk1
  have ho2 : off' ν = off' ν' := hoffN μ ν μ' ν' hc hc' hl2 hw hy hrr' hz2 hk2
  have δ256 : δ ≤ 1 / 256 := by linarith [show (1 : ℝ) / 10 ^ 9 ≤ 1 / 256 by norm_num]
  have tb1 := (travel_bound hP hM δ δ256 t1).1
  have tb2 := (travel_bound (a := 0) hP' hM' δ δ256 (by simpa using t2)).1
  have tb3 := (travel_bound hP hM δ δ256 t3).1
  have tb4 := (travel_bound (a := 0) hP' hM' δ δ256 (by simpa using t4)).1
  have hcast : ∀ {Q a b : ℕ} [NeZero Q], a < Q → b < Q → (a : ZMod Q) = (b : ZMod Q) → a = b := by
    intro Q a b _ ha hb h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  -- old plane: the older travel and the younger line parameter
  rw [← ho1, add_assoc, add_assoc] at hpA
  have hA := congrArg (crd (dir μ) (dir ν)) (add_left_cancel hpA)
  simp only [crd_add, crd_smul_left hd, crd_smul_right hd] at hA
  have hA1c := congrArg Prod.fst hA
  have hA2c := congrArg Prod.snd hA
  simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add] at hA1c hA2c
  -- new plane: the older line parameter and the younger travel
  rw [← ho2, add_left_comm, add_left_comm (smul2 (sB μ') (dir' μ))] at hpB
  have hB := congrArg (crd (dir' μ) (dir' ν)) (add_left_cancel hpB)
  simp only [crd_add, crd_smul_left hd', crd_smul_right hd'] at hB
  have hB1c := congrArg Prod.fst hB
  have hB2c := congrArg Prod.snd hB
  simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add] at hB1c hB2c
  exact hCR μ ν μ' ν' hc hc' hLow hl1 hij hz1 hk1 (hcast tb1 tb3 hA1c) hB1c hl2 hw hy hrr' hz2
    hk2 (hcast tb2 tb4 hB2c) hA2c

/-- **Injectivity at a change of active plane, concrete lower layout.** Position `0` is the label
point, position `1` the old plane (radix `4 P²`), position `3` the new plane (radix `4 P'²`); the
digits `oth` at the other positions from `2` on are decoded by `hdec`. -/
theorem cross_inj_switch_layout {κ : Type*} {P M P' M' W p : ℕ} [Fact P.Prime] [NeZero M]
    [Fact P'.Prime] [NeZero M'] [Fact p.Prime]
    (ρ δ : ℝ) (hρ0 : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10 ^ 9) (hρ : 4 * M * ρ ≤ δ / 2 ^ W)
    (ρ' : ℝ) (hρ' : 2 * M' * ρ' ≤ δ)
    (U₂ Aq Bq F₂ A X n T : ℕ)
    (step stepN : ℕ → ℕ) (shift shiftN : ℕ → ℕ → ℕ) (S : ℕ → Finset ℤ)
    (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
    (hXA : X ≤ A) (hidxE : ∀ j < n, idxE j < X) (hlevE : ∀ j < n, levE j < W)
    (hdistinct : ∀ i < n, ∀ j < n, wordE i = wordE j → idxE i = idxE j → i = j)
    (lab ord word idx r trav : κ → ℕ) (zc : κ → ZMod M) (off : κ → ZMod P × ZMod P)
    (zc' : κ → ZMod M') (off' : κ → ZMod P' × ZMod P') (sA : κ → ZMod P) (sB : κ → ZMod P')
    (oth : κ → ℕ → ℕ) (Crs : κ → κ → Prop)
    (hord : ∀ μ ν, Crs μ ν → ord μ < n)
    (hτr : ∀ μ ν, Crs μ ν → 1 / 4 ≤ τ (lab μ) (lab ν) (ord μ) ∧ τ (lab μ) (lab ν) (ord μ) ≤ 1 / 2)
    (hQpos : ∀ μ ν, Crs μ ν → 0 < F₂ * stepN (lab ν))
    (hunit : ∀ μ ν, Crs μ ν → IsUnit ((step (lab μ) : ℕ) : ZMod (F₂ * stepN (lab ν))))
    (hsep : ∀ μ ν, Crs μ ν →
      Separated (F₂ * stepN (lab ν)) (step (lab μ)) A (diffSet (diffSet (S (lab ν)))))
    (hXQ : ∀ μ ν, Crs μ ν → X ≤ F₂ * stepN (lab ν))
    (hS : ∀ μ ν, Crs μ ν → ∀ t ∈ S (lab ν), 0 ≤ t ∧ t < F₂ * stepN (lab ν))
    (hτsep : ∀ μ ν, Crs μ ν → ∀ i < n, ∀ j < n, i ≠ j →
      (∃ t ∈ S (lab ν), ∃ t' ∈ S (lab ν),
        obs (F₂ * stepN (lab ν)) (step (lab μ)) (fun w => ((Aq * w : ℕ) : ℤ)) (shift (lab μ))
            (wordE i) (idxE i) t =
          obs (F₂ * stepN (lab ν)) (step (lab μ)) (fun w => ((Aq * w : ℕ) : ℤ)) (shift (lab μ))
            (wordE j) (idxE j) t') →
      1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE i) (levE j) <
        |τ (lab μ) (lab ν) i - τ (lab μ) (lab ν) j|)
    (hr : ∀ μ ν, Crs μ ν → ((r ν : ℕ) : ℤ) ∈ S (lab ν))
    (hbelow : ∀ μ ν, Crs μ ν →
      Aq * wordE (ord μ) + step (lab μ) * idxE (ord μ) + shift (lab μ) (wordE (ord μ)) + r ν +
        F₂ * (stepN (lab ν) * idx ν + shiftN (lab ν) (word ν)) < F₂ * Bq)
    -- the layout of the lower part
    (d d' : ℕ → ℤ × ℤ) (rad : ℕ → ℕ) (hrad0 : rad 0 = 4 * p ^ 2) (hrad1 : rad 1 = 4 * P ^ 2)
    (hrad3 : rad 3 = 4 * P' ^ 2) (hT : 4 ≤ T)
    (hoth : ∀ μ k, 2 ≤ k → k < T → k ≠ 3 → 2 * oth μ k < rad k)
    (hdec : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lab μ = lab μ' → lab ν = lab ν' →
      (∀ k, 2 ≤ k → k < T → k ≠ 3 → oth μ k + oth ν k = oth μ' k + oth ν' k) →
      ∀ k, 2 ≤ k → k < T → k ≠ 3 → oth μ k = oth μ' k ∧ oth ν k = oth ν' k)
    (hU : U₂ = ∏ j ∈ range T, rad j) (h2 : (2 : ZMod p) ≠ 0) (oldL newL : Set ℕ)
    (hdisj : Disjoint oldL newL) (hlt : ∀ l ∈ oldL ∪ newL, l < p)
    (hcl : ∀ μ ν, Crs μ ν → lab μ ∈ oldL ∧ lab ν ∈ newL)
    (hdet : ∀ μ ν, Crs μ ν → det2 (dirZ P d (lab μ)) (dirZ P d (lab ν)) ≠ 0)
    (hdet' : ∀ μ ν, Crs μ ν → det2 (dirZ P' d' (lab μ)) (dirZ P' d' (lab ν)) ≠ 0)
    (htrav : ∀ μ ν, Crs μ ν → (trav μ : ℝ) * M * 2 ^ levE (ord μ) ≤ δ * P ∧
      (trav ν : ℝ) * M' ≤ δ * P')
    (hoffC : ∀ μ ν, Crs μ ν →
      Near (((crd (dirZ P d (lab μ)) (dirZ P d (lab ν)) (off μ)).1.val : ℝ) / P -
        (((zc μ).val : ℝ) + τ (lab μ) (lab ν) (ord μ)) / M) ρ ∧
      Near (((crd (dirZ P' d' (lab μ)) (dirZ P' d' (lab ν)) (off' ν)).2.val : ℝ) / P' -
        ((zc' ν).val : ℝ) / M') ρ')
    (hoffO : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lab μ = lab μ' → ord μ = ord μ' →
      zc μ = zc μ' → off μ = off μ')
    (hoffN : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lab ν = lab ν' → word ν = word ν' →
      idx ν = idx ν' → r ν = r ν' → zc' ν = zc' ν' → off' ν = off' ν')
    (hmkO : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lab μ = lab μ' → ord μ = ord μ' →
      zc μ = zc μ' → trav μ = trav μ' → sB μ = sB μ' →
      (∀ k, 2 ≤ k → k < T → k ≠ 3 → oth μ k = oth μ' k) → μ = μ')
    (hmkN : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lab ν = lab ν' → word ν = word ν' →
      idx ν = idx ν' → r ν = r ν' → zc' ν = zc' ν' → trav ν = trav ν' → sA ν = sA ν' →
      (∀ k, 2 ≤ k → k < T → k ≠ 3 → oth ν k = oth ν' k) → ν = ν')
    {μ ν μ' ν' : κ} (hc : Crs μ ν) (hc' : Crs μ' ν')
    (hsum : oldVal U₂ Aq step shift (lab μ) (wordE (ord μ)) (idxE (ord μ))
          (lowerOf rad T p P ((lab μ : ℕ) : ZMod p)
            (off μ + smul2 (trav μ : ZMod P) (dirZ P d (lab μ)))
            (fun k => if k = 3 then ptPack P' (smul2 (sB μ) (dirZ P' d' (lab μ))) else oth μ k)) +
        newVal U₂ F₂ Bq stepN shiftN (lab ν) (word ν) (idx ν) (r ν)
          (lowerOf rad T p P ((lab ν : ℕ) : ZMod p) (smul2 (sA ν) (dirZ P d (lab ν)))
            (fun k => if k = 3 then
              ptPack P' (off' ν + smul2 (trav ν : ZMod P') (dirZ P' d' (lab ν))) else oth ν k)) =
      oldVal U₂ Aq step shift (lab μ') (wordE (ord μ')) (idxE (ord μ'))
          (lowerOf rad T p P ((lab μ' : ℕ) : ZMod p)
            (off μ' + smul2 (trav μ' : ZMod P) (dirZ P d (lab μ')))
            (fun k => if k = 3 then ptPack P' (smul2 (sB μ') (dirZ P' d' (lab μ'))) else oth μ' k)) +
        newVal U₂ F₂ Bq stepN shiftN (lab ν') (word ν') (idx ν') (r ν')
          (lowerOf rad T p P ((lab ν' : ℕ) : ZMod p) (smul2 (sA ν') (dirZ P d (lab ν')))
            (fun k => if k = 3 then
              ptPack P' (off' ν' + smul2 (trav ν' : ZMod P') (dirZ P' d' (lab ν')))
              else oth ν' k))) :
    μ = μ' ∧ ν = ν' := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero P := ⟨(Fact.out : P.Prime).ne_zero⟩
  have : NeZero P' := ⟨(Fact.out : P'.Prime).ne_zero⟩
  set oO : κ → ℕ → ℕ := fun μ k =>
    if k = 3 then ptPack P' (smul2 (sB μ) (dirZ P' d' (lab μ))) else oth μ k with hoO
  set oN : κ → ℕ → ℕ := fun ν k =>
    if k = 3 then ptPack P' (off' ν + smul2 (trav ν : ZMod P') (dirZ P' d' (lab ν)))
    else oth ν k with hoN
  have hLayO : ∀ μ, LayoutOK rad T p P (oO μ) := by
    refine fun μ => ⟨hrad0, hrad1, fun k h1 h2 => ?_⟩
    simp only [hoO]
    split_ifs with h3
    · rw [h3, hrad3]; exact ptPack_double_lt _
    · exact hoth μ k h1 h2 h3
  have hLayN : ∀ ν, LayoutOK rad T p P (oN ν) := by
    refine fun ν => ⟨hrad0, hrad1, fun k h1 h2 => ?_⟩
    simp only [hoN]
    split_ifs with h3
    · rw [h3, hrad3]; exact ptPack_double_lt _
    · exact hoth ν k h1 h2 h3
  set lwO : κ → ℕ := fun μ => lowerOf rad T p P ((lab μ : ℕ) : ZMod p)
    (off μ + smul2 (trav μ : ZMod P) (dirZ P d (lab μ))) (oO μ) with hlwO
  set lwN : κ → ℕ := fun ν => lowerOf rad T p P ((lab ν : ℕ) : ZMod p)
    (smul2 (sA ν) (dirZ P d (lab ν))) (oN ν) with hlwN
  set key : κ → ℕ → ℕ := fun μ k => if 2 ≤ k ∧ k < T ∧ k ≠ 3 then oth μ k else 0 with hkey
  have hkeyeq : ∀ μ ν : κ, key μ = key ν → ∀ k, 2 ≤ k → k < T → k ≠ 3 → oth μ k = oth ν k := by
    intro μ ν h k h1 h2 h3
    have := congrFun h k
    simp only [hkey] at this
    rwa [ite_eq_left ⟨h1, h2, h3⟩, ite_eq_left ⟨h1, h2, h3⟩] at this
  have hinj : Set.InjOn (fun i : ℕ => (i : ZMod p)) (oldL ∪ newL) := by
    intro i hi j hj hij
    have := (ZMod.natCast_eq_natCast_iff' i j p).1 hij
    rwa [Nat.mod_eq_of_lt (hlt i hi), Nat.mod_eq_of_lt (hlt j hj)] at this
  refine cross_inj_switch (κ := κ) (K := ℕ → ℕ) (P := P) (M := M) (P' := P') (M' := M') (W := W)
    ρ δ hρ0 hδ0 hδ hρ ρ' hρ' U₂ Aq Bq F₂ A X n step stepN shift shiftN S wordE idxE levE τ hXA
    hidxE hlevE hdistinct lab ord word idx r trav lwO lwN zc off (fun μ => dirZ P d (lab μ)) zc'
    off' (fun μ => dirZ P' d' (lab μ)) sA sB key Crs hord hτr hQpos hunit hsep hXQ hS hτsep hr
    hbelow hdet hdet' htrav hoffC ?_ ?_
    (fun μ ν μ' ν' hc hc' h1 h2 h3 _ => hoffO μ ν μ' ν' hc hc' h1 h2 h3)
    (fun μ ν μ' ν' hc hc' h1 h2 h3 h4 h5 _ => hoffN μ ν μ' ν' hc hc' h1 h2 h3 h4 h5) ?_
    hc hc' hsum
  · intro μ
    rw [hU]
    exact ⟨two_mul_lowerOf_lt (hLayO μ) _ _, two_mul_lowerOf_lt (hLayN μ) _ _⟩
  · intro μ ν μ' ν' hc hc' hlow
    obtain ⟨a1, b1⟩ := hcl μ ν hc
    obtain ⟨a2, b2⟩ := hcl μ' ν' hc'
    obtain ⟨hlab, hpt, hsums⟩ := lower_decode (rad := rad) (T := T) (p := p) (P := P) (by omega) h2
      (fun i : ℕ => (i : ZMod p)) (oldL ∪ newL) hinj (Or.inl a1) (Or.inr b1) (Or.inl a2)
      (Or.inr b2) (hLayO μ) (hLayN ν) (hLayO μ') (hLayN ν') hlow
    obtain ⟨e1, e2⟩ := classes_of_unordered oldL newL hdisj a1 b1 a2 b2 hlab
    have hothsum : ∀ k, 2 ≤ k → k < T → k ≠ 3 → oth μ k + oth ν k = oth μ' k + oth ν' k := by
      intro k h1 h2' h3
      have := hsums k h1 h2'
      simpa only [hoO, hoN, h3, ite_false] using this
    have hd := hdec μ ν μ' ν' hc hc' e1 e2 hothsum
    have h3 := hsums 3 (by norm_num) (by omega)
    simp only [hoO, hoN, ite_true] at h3
    refine ⟨e1, e2, by rw [e1], by rw [e2], by rw [e1], by rw [e2], ?_, ?_, hpt,
      ptPack_add_decode h3⟩
    · funext k
      simp only [hkey]
      split_ifs with hk
      · exact (hd k hk.1 hk.2.1 hk.2.2).1
      · rfl
    · funext k
      simp only [hkey]
      split_ifs with hk
      · exact (hd k hk.1 hk.2.1 hk.2.2).2
      · rfl
  · intro μ ν μ' ν' hc hc' _ h1 h2 h3 k1 t1 s1 h4 h5 h6 h7 h8 k2 t2 s2
    exact ⟨hmkO μ ν μ' ν' hc hc' h1 h2 h3 t1 s1 (hkeyeq _ _ k1),
      hmkN μ ν μ' ν' hc hc' h4 h5 h6 h7 h8 t2 s2 (hkeyeq _ _ k2)⟩

end CillerueloQuasiSidon
