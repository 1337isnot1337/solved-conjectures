import Conjectures.CillerueloQuasiSidon.CrossInject
import Conjectures.CillerueloQuasiSidon.LowerLayout
import Conjectures.CillerueloQuasiSidon.PlaneOffsets

/-!
# Injectivity at a change of stage for the concrete lower layout (positions.md)

`cross_inj` (`CrossInject`) leaves the lower positions abstract through the hypotheses `hCL` and
`hCR`. This file instantiates them for the lower layout of `LowerLayout`: two positions, the
principal label point `(x, x^2)` of `𝔽_p^2` packed in radix `(2p)^2` and the active plane point of
`𝔽_P^2` packed in radix `(2P)^2`, so that the lower part of a mark is
`lowerOf rad T p P (f lab) (off + trav • dir) oth`, with the direction `dir = d_lab`
read from the label.

`cross_inj_layout`: for older marks with labels in a class `oldL` and younger marks with labels in a
disjoint class `newL` (both below `p`), the sum of the values is injective on the retained pairs.
The decoding rules `lower_decode` and `classes_of_unordered` replace `hCL`; marks are tuples
(`hmkO`, `hmkN`, guarded by `Crs`), which replaces `hCR`; the offsets are functions of the tuple
(`hoffO`, `hoffN`). The upper part is unchanged: it may have `F₂ > 1` and an inserted digit `r`
(the insertion boundary of positions.md). What it does not provide is the growth of the label
position: both stages share `p`, `P` and the radices of the lower part.
-/

open Finset

namespace CillerueloQuasiSidon

/-- **Injectivity at a change of stage, concrete lower layout.** See the module docstring. -/
theorem cross_inj_layout {κ : Type*} {P M W p : ℕ} [Fact P.Prime] [Fact p.Prime] [NeZero M]
    (ρ δ : ℝ) (hρ0 : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10 ^ 9) (hρ : 4 * M * ρ ≤ δ / 2 ^ W)
    (U₂ Aq Bq F₂ A X n T : ℕ) (oth : κ → ℕ → ℕ)
    (step stepN : ℕ → ℕ) (shift shiftN : ℕ → ℕ → ℕ) (S : ℕ → Finset ℤ)
    (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
    (hXA : X ≤ A) (hidxE : ∀ j < n, idxE j < X) (hlevE : ∀ j < n, levE j < W)
    (hdistinct : ∀ i < n, ∀ j < n, wordE i = wordE j → idxE i = idxE j → i = j)
    (lab ord word idx r trav : κ → ℕ) (zc : κ → ZMod M) (off : κ → ZMod P × ZMod P)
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
    -- the layout of the lower part
    (d : ℕ → ℤ × ℤ) (rad : ℕ → ℕ) (hrad0 : rad 0 = 4 * p ^ 2) (hrad1 : rad 1 = 4 * P ^ 2)
    (hT : 2 ≤ T) (hoth : ∀ μ k, 2 ≤ k → k < T → 2 * oth μ k < rad k)
    (hdec : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lab μ = lab μ' → lab ν = lab ν' →
      (∀ k, 2 ≤ k → k < T → oth μ k + oth ν k = oth μ' k + oth ν' k) →
      ∀ k, 2 ≤ k → k < T → oth μ k = oth μ' k ∧ oth ν k = oth ν' k)
    (hU : U₂ = ∏ j ∈ range T, rad j) (h2 : (2 : ZMod p) ≠ 0) (oldL newL : Set ℕ)
    (hdisj : Disjoint oldL newL) (hlt : ∀ l ∈ oldL ∪ newL, l < p)
    (hcl : ∀ μ ν, Crs μ ν → lab μ ∈ oldL ∧ lab ν ∈ newL)
    (hdet : ∀ μ ν, Crs μ ν → det2 (dirZ P d (lab μ)) (dirZ P d (lab ν)) ≠ 0)
    (htrav : ∀ μ ν, Crs μ ν → (trav μ : ℝ) * M * 2 ^ levE (ord μ) ≤ δ * P ∧
      (trav ν : ℝ) * M ≤ δ * P)
    (hoffC : ∀ μ ν, Crs μ ν →
      Near (((crd (dirZ P d (lab μ)) (dirZ P d (lab ν)) (off μ)).1.val : ℝ) / P -
        (((zc μ).val : ℝ) + τ (lab μ) (lab ν) (ord μ)) / M) ρ ∧
      Near (((crd (dirZ P d (lab μ)) (dirZ P d (lab ν)) (off μ)).2.val : ℝ) / P) ρ ∧
      Near (((crd (dirZ P d (lab μ)) (dirZ P d (lab ν)) (off ν)).1.val : ℝ) / P) ρ ∧
      Near (((crd (dirZ P d (lab μ)) (dirZ P d (lab ν)) (off ν)).2.val : ℝ) / P -
        ((zc ν).val : ℝ) / M) ρ)
    (hoffO : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lab μ = lab μ' → ord μ = ord μ' →
      zc μ = zc μ' → (∀ k, 2 ≤ k → k < T → oth μ k = oth μ' k) → off μ = off μ')
    (hoffN : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lab ν = lab ν' → word ν = word ν' →
      idx ν = idx ν' → r ν = r ν' → zc ν = zc ν' → (∀ k, 2 ≤ k → k < T → oth ν k = oth ν' k) →
      off ν = off ν')
    (hmkO : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lab μ = lab μ' → ord μ = ord μ' →
      zc μ = zc μ' → trav μ = trav μ' → (∀ k, 2 ≤ k → k < T → oth μ k = oth μ' k) → μ = μ')
    (hmkN : ∀ μ ν μ' ν', Crs μ ν → Crs μ' ν' → lab ν = lab ν' → word ν = word ν' →
      idx ν = idx ν' → r ν = r ν' → zc ν = zc ν' → trav ν = trav ν' →
      (∀ k, 2 ≤ k → k < T → oth ν k = oth ν' k) → ν = ν')
    {μ ν μ' ν' : κ} (hc : Crs μ ν) (hc' : Crs μ' ν')
    (hsum : oldVal U₂ Aq step shift (lab μ) (wordE (ord μ)) (idxE (ord μ))
          (lowerOf rad T p P ((lab μ : ℕ) : ZMod p) (off μ + smul2 (trav μ : ZMod P) (dirZ P d (lab μ)))
            (oth μ)) +
        newVal U₂ F₂ Bq stepN shiftN (lab ν) (word ν) (idx ν) (r ν)
          (lowerOf rad T p P ((lab ν : ℕ) : ZMod p) (off ν + smul2 (trav ν : ZMod P) (dirZ P d (lab ν)))
            (oth ν)) =
      oldVal U₂ Aq step shift (lab μ') (wordE (ord μ')) (idxE (ord μ'))
          (lowerOf rad T p P ((lab μ' : ℕ) : ZMod p) (off μ' + smul2 (trav μ' : ZMod P) (dirZ P d (lab μ')))
            (oth μ')) +
        newVal U₂ F₂ Bq stepN shiftN (lab ν') (word ν') (idx ν') (r ν')
          (lowerOf rad T p P ((lab ν' : ℕ) : ZMod p) (off ν' + smul2 (trav ν' : ZMod P) (dirZ P d (lab ν')))
            (oth ν'))) :
    μ = μ' ∧ ν = ν' := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero P := ⟨(Fact.out : P.Prime).ne_zero⟩
  have hLay : ∀ μ, LayoutOK rad T p P (oth μ) := fun μ => ⟨hrad0, hrad1, hoth μ⟩
  set lw : κ → ℕ := fun μ => lowerOf rad T p P ((lab μ : ℕ) : ZMod p)
    (off μ + smul2 (trav μ : ZMod P) (dirZ P d (lab μ))) (oth μ) with hlw
  set key : κ → ℕ → ℕ := fun μ k => if 2 ≤ k ∧ k < T then oth μ k else 0 with hkey
  have hkeyeq : ∀ μ ν : κ, key μ = key ν → ∀ k, 2 ≤ k → k < T → oth μ k = oth ν k := by
    intro μ ν h k h1 h2
    have := congrFun h k
    simpa only [hkey, h1, h2, and_self, ite_true] using this
  have hinj : Set.InjOn (fun i : ℕ => (i : ZMod p)) (oldL ∪ newL) := by
    intro i hi j hj hij
    have := (ZMod.natCast_eq_natCast_iff' i j p).1 hij
    rwa [Nat.mod_eq_of_lt (hlt i hi), Nat.mod_eq_of_lt (hlt j hj)] at this
  refine cross_inj (κ := κ) (K := ℕ → ℕ) (P := P) (M := M) (W := W) ρ δ hρ0 hδ0 hδ hρ
    U₂ Aq Bq F₂ A X n step stepN shift shiftN S wordE idxE levE τ hXA hidxE hlevE hdistinct
    lab ord word idx r trav lw zc off (fun μ => dirZ P d (lab μ)) key Crs
    hord hτr hQpos hunit hsep hXQ hS hτsep hr hbelow hdet htrav hoffC ?_ ?_
    (fun μ ν μ' ν' hc hc' h1 h2 h3 k1 => hoffO μ ν μ' ν' hc hc' h1 h2 h3 (hkeyeq _ _ k1))
    (fun μ ν μ' ν' hc hc' h1 h2 h3 h4 h5 k2 =>
      hoffN μ ν μ' ν' hc hc' h1 h2 h3 h4 h5 (hkeyeq _ _ k2)) ?_
    hc hc' hsum
  · intro μ
    rw [hU]
    exact two_mul_lowerOf_lt (hLay μ) _ _
  · intro μ ν μ' ν' hc hc' hlow
    obtain ⟨a1, b1⟩ := hcl μ ν hc
    obtain ⟨a2, b2⟩ := hcl μ' ν' hc'
    obtain ⟨hlab, hpt, hsums⟩ := lower_decode (rad := rad) (T := T) (p := p) (P := P) hT h2
      (fun i : ℕ => (i : ZMod p)) (oldL ∪ newL) hinj (Or.inl a1) (Or.inr b1) (Or.inl a2)
      (Or.inr b2) (hLay μ) (hLay ν) (hLay μ') (hLay ν') hlow
    obtain ⟨e1, e2⟩ := classes_of_unordered oldL newL hdisj a1 b1 a2 b2 hlab
    have hd := hdec μ ν μ' ν' hc hc' e1 e2 hsums
    refine ⟨e1, e2, by rw [e1], by rw [e2], ?_, ?_, ?_⟩
    · funext k
      simp only [hkey]
      split_ifs with hk
      · exact (hd k hk.1 hk.2).1
      · rfl
    · funext k
      simp only [hkey]
      split_ifs with hk
      · exact (hd k hk.1 hk.2).2
      · rfl
    · simpa using hpt
  · intro μ ν μ' ν' hc hc' _ h1 h2 h3 k1 h9 h4 h5 h6 h7 h8 k2 h10
    exact ⟨hmkO μ ν μ' ν' hc hc' h1 h2 h3 h9 (hkeyeq _ _ k1),
      hmkN μ ν μ' ν' hc hc' h4 h5 h6 h7 h8 h10 (hkeyeq _ _ k2)⟩

end CillerueloQuasiSidon
