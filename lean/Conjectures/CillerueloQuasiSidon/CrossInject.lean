import Conjectures.CillerueloQuasiSidon.CrossDecode
import Conjectures.CillerueloQuasiSidon.PlaneBoundary
import Conjectures.CillerueloQuasiSidon.StageInject

/-!
# Injectivity of the sum at a change of stage (README, "Consecutive stages")

This file assembles the decoding of a pair of an older mark (stage `s`) and a younger mark
(stage `s + 1`), in integers, for a common active plane. It is the analogue of `instage_inj`.

* The older mark has a principal label `lab`, an input number `ord` in a fixed enumeration of the
  old inputs `(w, x)` (words `wordE`, indices `idxE`, levels `levE`), a plane input `zc`, a travel
  parameter `trav`, an offset `off`, a direction `dir` and a lower part `lower`. Its value is
  `U₂ (A_q w + a x + c_w) + lower` with `a = step lab`, `c = shift lab`.
* The younger mark has a principal label, a word `word`, an index `idx`, a digit `r` in the inserted
  position (`r = 0` when nothing is inserted), and the same plane data. Its value is
  `U₂ (F₂ (B_q w' + b y + c'_{w'}) + r) + lower` with `b = stepN lab`, `c' = shiftN lab`.

For a retained pair `Crs μ ν` (older `μ`, younger `ν`) the offsets lie near the targets
`((z + τ)/M, 0)` and `(0, z'/M)` of planes.md in the basis `(dir μ, dir ν)`, where
`τ = τ (lab μ) (lab ν) (ord μ)` is the number of joins.md for the two labels.

The lower positions are abstract. `hCL` says that equal lower sums give both labels, both
directions, the further decoded data `key` (secondary labels, options) and the sum of the two
plane points; `hCR` says that the lower sum and all other data give the marks.

`cross_inj`: on retained pairs the sum of the values is injective. The chain is the one of the
README: `split_sum`, then `hCL`, then `plane_boundary_decode` (the inputs `z, z'` and closeness of
the two values of `τ`), then `cross_decode` (the old input, the inserted digit, the new word and
index), then `travel_recover` once the offsets are known, then `hCR`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The value of an older mark: `U₂ (A_q w + a x + c_w) + lower`. -/
def oldVal (U₂ Aq : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (lab w x lower : ℕ) : ℕ :=
  U₂ * (Aq * w + step lab * x + shift lab w) + lower

/-- The value of a younger mark: `U₂ (F₂ (B_q w' + b y + c'_{w'}) + r) + lower`. -/
def newVal (U₂ F₂ Bq : ℕ) (stepN : ℕ → ℕ) (shiftN : ℕ → ℕ → ℕ) (lab w y r lower : ℕ) : ℕ :=
  U₂ * (F₂ * (Bq * w + stepN lab * y + shiftN lab w) + r) + lower

/-- **Injectivity at a change of stage.** See the module docstring. -/
theorem cross_inj {κ K : Type*} {P M W : ℕ} [Fact P.Prime] [NeZero M]
    (ρ δ : ℝ) (hρ0 : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10 ^ 9) (hρ : 4 * M * ρ ≤ δ / 2 ^ W)
    (U₂ Aq Bq F₂ A X n : ℕ)
    (step stepN : ℕ → ℕ) (shift shiftN : ℕ → ℕ → ℕ) (S : ℕ → Finset ℤ)
    (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
    (hXA : X ≤ A) (hidxE : ∀ j < n, idxE j < X) (hlevE : ∀ j < n, levE j < W)
    (hdistinct : ∀ i < n, ∀ j < n, wordE i = wordE j → idxE i = idxE j → i = j)
    (lab ord word idx r trav lower : κ → ℕ) (zc : κ → ZMod M)
    (off dir : κ → ZMod P × ZMod P) (key : κ → K)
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
    (htrav : ∀ μ ν, Crs μ ν → (trav μ : ℝ) * M * 2 ^ levE (ord μ) ≤ δ * P ∧
      (trav ν : ℝ) * M ≤ δ * P)
    (hoffC : ∀ μ ν, Crs μ ν →
      Near (((crd (dir μ) (dir ν) (off μ)).1.val : ℝ) / P -
        (((zc μ).val : ℝ) + τ (lab μ) (lab ν) (ord μ)) / M) ρ ∧
      Near (((crd (dir μ) (dir ν) (off μ)).2.val : ℝ) / P) ρ ∧
      Near (((crd (dir μ) (dir ν) (off ν)).1.val : ℝ) / P) ρ ∧
      Near (((crd (dir μ) (dir ν) (off ν)).2.val : ℝ) / P - ((zc ν).val : ℝ) / M) ρ)
    (hlow : ∀ μ, 2 * lower μ < U₂)
    (hCL : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lower μ + lower ν = lower μ' + lower ν' →
      lab μ = lab μ' ∧ lab ν = lab ν' ∧ dir μ = dir μ' ∧ dir ν = dir ν' ∧
      key μ = key μ' ∧ key ν = key ν' ∧
      off μ + smul2 (trav μ : ZMod P) (dir μ) + (off ν + smul2 (trav ν : ZMod P) (dir ν)) =
        off μ' + smul2 (trav μ' : ZMod P) (dir μ') + (off ν' + smul2 (trav ν' : ZMod P) (dir ν')))
    (hoffO : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lab μ = lab μ' → ord μ = ord μ' →
      zc μ = zc μ' → key μ = key μ' → off μ = off μ')
    (hoffN : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lab ν = lab ν' → word ν = word ν' →
      idx ν = idx ν' → r ν = r ν' → zc ν = zc ν' → key ν = key ν' → off ν = off ν')
    (hCR : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lower μ + lower ν = lower μ' + lower ν' →
      lab μ = lab μ' → ord μ = ord μ' → zc μ = zc μ' → key μ = key μ' → trav μ = trav μ' →
      lab ν = lab ν' → word ν = word ν' → idx ν = idx ν' → r ν = r ν' → zc ν = zc ν' →
      key ν = key ν' → trav ν = trav ν' → μ = μ' ∧ ν = ν')
    {μ ν μ' ν' : κ} (hc : Crs μ ν) (hc' : Crs μ' ν')
    (hsum : oldVal U₂ Aq step shift (lab μ) (wordE (ord μ)) (idxE (ord μ)) (lower μ) +
        newVal U₂ F₂ Bq stepN shiftN (lab ν) (word ν) (idx ν) (r ν) (lower ν) =
      oldVal U₂ Aq step shift (lab μ') (wordE (ord μ')) (idxE (ord μ')) (lower μ') +
        newVal U₂ F₂ Bq stepN shiftN (lab ν') (word ν') (idx ν') (r ν') (lower ν')) :
    μ = μ' ∧ ν = ν' := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have : NeZero P := ⟨(Fact.out : P.Prime).ne_zero⟩
  -- separating the upper and lower parts
  unfold oldVal newVal at hsum
  have hsum' : U₂ * ((Aq * wordE (ord μ) + step (lab μ) * idxE (ord μ) +
        shift (lab μ) (wordE (ord μ))) +
      (F₂ * (Bq * word ν + stepN (lab ν) * idx ν + shiftN (lab ν) (word ν)) + r ν)) +
        (lower μ + lower ν) =
      U₂ * ((Aq * wordE (ord μ') + step (lab μ') * idxE (ord μ') +
        shift (lab μ') (wordE (ord μ'))) +
      (F₂ * (Bq * word ν' + stepN (lab ν') * idx ν' + shiftN (lab ν') (word ν')) + r ν')) +
        (lower μ' + lower ν') := by
    rw [mul_add, mul_add]; linarith
  have l1 := hlow μ; have l2 := hlow ν; have l3 := hlow μ'; have l4 := hlow ν'
  obtain ⟨hUp, hLow⟩ := split_sum (by omega) (by omega) hsum'
  -- labels, directions, keys and the plane sum
  obtain ⟨hl1, hl2, hd1, hd2, hk1, hk2, hpt⟩ := hCL μ ν μ' ν' hc hc' hLow
  -- the coordinates of the plane sum
  have hd := hdet μ ν hc
  rw [← hd1, ← hd2] at hpt
  have hcrd := congrArg (crd (dir μ) (dir ν)) hpt
  simp only [crd_add, crd_smul_left hd, crd_smul_right hd] at hcrd
  have hs₁ : (crd (dir μ) (dir ν) (off μ)).1 + (crd (dir μ) (dir ν) (off ν)).1 +
        (trav μ : ZMod P) =
      (crd (dir μ) (dir ν) (off μ')).1 + (crd (dir μ) (dir ν) (off ν')).1 +
        (trav μ' : ZMod P) := by
    have := congrArg Prod.fst hcrd
    simp only [Prod.fst_add] at this
    linear_combination this
  have hs₂ : (crd (dir μ) (dir ν) (off μ)).2 + (crd (dir μ) (dir ν) (off ν)).2 +
        (trav ν : ZMod P) =
      (crd (dir μ) (dir ν) (off μ')).2 + (crd (dir μ) (dir ν) (off ν')).2 +
        (trav ν' : ZMod P) := by
    have := congrArg Prod.snd hcrd
    simp only [Prod.snd_add] at this
    linear_combination this
  obtain ⟨hA1, hB1, hA2, hB2⟩ := hoffC μ ν hc
  obtain ⟨hA1', hB1', hA2', hB2'⟩ := hoffC μ' ν' hc'
  rw [← hd1, ← hd2] at hA1' hB1' hA2' hB2'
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
  obtain ⟨hz1, hz2, hτclose⟩ := plane_boundary_decode (P := P) (M := M) ρ δ hδ0
    (by linarith [show (1 : ℝ) / 10 ^ 9 ≤ 1 / 256 by norm_num]) h2ρ
    (zc μ) (zc ν) (zc μ') (zc ν') _ _ hτ1 hτ2 (levE (ord μ)) (levE (ord μ'))
    (trav μ) (trav ν) (trav μ') (trav ν') _ _ _ _ _ _ _ _ hA1 hB1 hA2 hB2 hA1' hB1' hA2' hB2'
    t1 t3 t2 t4 hs₁ hs₂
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
  have ho2 : off ν = off ν' := hoffN μ ν μ' ν' hc hc' hl2 hw hy hrr' hz2 hk2
  rw [← ho1, ← ho2] at hpt
  have hpt' : smul2 (trav μ : ZMod P) (dir μ) + smul2 (trav ν : ZMod P) (dir ν) =
      smul2 (trav μ' : ZMod P) (dir μ) + smul2 (trav ν' : ZMod P) (dir ν) := by
    have : off μ + off ν + (smul2 (trav μ : ZMod P) (dir μ) + smul2 (trav ν : ZMod P) (dir ν)) =
        off μ + off ν + (smul2 (trav μ' : ZMod P) (dir μ) + smul2 (trav ν' : ZMod P) (dir ν)) := by
      rw [show off μ + off ν + (smul2 (trav μ : ZMod P) (dir μ) + smul2 (trav ν : ZMod P) (dir ν)) =
        off μ + smul2 (trav μ : ZMod P) (dir μ) + (off ν + smul2 (trav ν : ZMod P) (dir ν)) by abel,
        hpt]
      abel
    exact add_left_cancel this
  have δ256 : δ ≤ 1 / 256 := by linarith [show (1 : ℝ) / 10 ^ 9 ≤ 1 / 256 by norm_num]
  have tb1 := (travel_bound hP hM δ δ256 t1).1
  have tb2 := (travel_bound (a := 0) hP hM δ δ256 (by simpa using t2)).1
  have tb3 := (travel_bound hP hM δ δ256 t3).1
  have tb4 := (travel_bound (a := 0) hP hM δ δ256 (by simpa using t4)).1
  obtain ⟨hr1', hr2'⟩ := travel_recover (dir μ) (dir ν) hd tb1 tb2 tb3 tb4
    (by simpa [smul2] using hpt')
  exact hCR μ ν μ' ν' hc hc' hLow hl1 hij hz1 hk1 hr1' hl2 hw hy hrr' hz2 hk2 hr2'

end CillerueloQuasiSidon
