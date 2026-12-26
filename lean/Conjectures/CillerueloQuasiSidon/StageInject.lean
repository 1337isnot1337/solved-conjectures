import Conjectures.CillerueloQuasiSidon.PlaneStage
import Conjectures.CillerueloQuasiSidon.StageUpper

/-!
# Injectivity of the sum inside one stage (README, "Same stage")

This file assembles the decoding of a pair of marks of one stage, in integers. A mark of the
stage has

* a principal label `lab`, a level `lev` in the stage, a word `word` of that level, a
  progression index `idx`, a code input `inp`, a travel parameter `trav`, tags `tX, tY` (the
  tags it uses in the roles `X` and `Y` of the coding lemma) and a plane offset `off`;
* the value `U₂ (A_q w + a_i x + c_{i,w}) + lower`, where `a_i = step i`, `c_{i,w} = shift i w`
  and `lower` is the packed integer of its lower positions, with `2 lower < U₂`.

Its point in the active plane is `off + trav · d_i`. The lower positions are abstract: they enter
through two hypotheses. `hHL` says that the sum of the lower parts of a retained pair gives the
two principal labels in order, the sum of the two plane points and the pair of tags up to the
exchange of the roles; `hHR` says that the lower sum determines the remaining data once
everything else is known. A retained pair `Ret μ ν` lists the mark of role `X` first.

`instage_inj`: on retained pairs the sum of the values is injective. The chain is the one of the
README: the lower sum and the upper sum separate since `2 lower < U₂`; the lower sum gives the
labels and the plane sum; the upper sum gives the word sum by division; `stage_pair_decode` gives
the levels, tags, words and code inputs; `index_decode` gives the progression indices; the
offsets are then known and `travel_recover` gives the travel parameters; `hHR` gives the rest.

`crd u v p` are the coordinates of `p` in the basis `(u, v)` of `𝔽_P^2`.
-/

open Finset

namespace CillerueloQuasiSidon

section Coordinates

variable {P : ℕ} [Fact P.Prime]

/-- The determinant of two vectors of `𝔽_P^2`. -/
def det2 (u v : ZMod P × ZMod P) : ZMod P := u.1 * v.2 - u.2 * v.1

/-- The coordinates of `p` in the basis `(u, v)`. -/
noncomputable def crd (u v p : ZMod P × ZMod P) : ZMod P × ZMod P :=
  ((p.1 * v.2 - p.2 * v.1) * (det2 u v)⁻¹, (u.1 * p.2 - u.2 * p.1) * (det2 u v)⁻¹)

/-- The multiple `r · u` of a vector. -/
def smul2 (r : ZMod P) (u : ZMod P × ZMod P) : ZMod P × ZMod P := (r * u.1, r * u.2)

lemma crd_add (u v p q : ZMod P × ZMod P) : crd u v (p + q) = crd u v p + crd u v q := by
  ext <;> simp [crd] <;> ring

lemma crd_smul_left {u v : ZMod P × ZMod P} (h : det2 u v ≠ 0) (r : ZMod P) :
    crd u v (smul2 r u) = (r, 0) := by
  unfold crd smul2
  ext
  · simp only
    rw [show r * u.1 * v.2 - r * u.2 * v.1 = r * det2 u v by unfold det2; ring, mul_assoc,
      mul_inv_cancel₀ h, mul_one]
  · simp only
    rw [show u.1 * (r * u.2) - u.2 * (r * u.1) = 0 by ring, zero_mul]

lemma crd_smul_right {u v : ZMod P × ZMod P} (h : det2 u v ≠ 0) (r : ZMod P) :
    crd u v (smul2 r v) = (0, r) := by
  unfold crd smul2
  ext
  · simp only
    rw [show r * v.1 * v.2 - r * v.2 * v.1 = 0 by ring, zero_mul]
  · simp only
    rw [show u.1 * (r * v.2) - u.2 * (r * v.1) = r * det2 u v by unfold det2; ring, mul_assoc,
      mul_inv_cancel₀ h, mul_one]

/-- A vector is the combination of the basis with its coordinates. -/
lemma crd_spec {u v : ZMod P × ZMod P} (h : det2 u v ≠ 0) (p : ZMod P × ZMod P) :
    p = ((crd u v p).1 * u.1 + (crd u v p).2 * v.1, (crd u v p).1 * u.2 + (crd u v p).2 * v.2) := by
  unfold crd
  ext
  · simp only
    field_simp
    unfold det2; ring
  · simp only
    field_simp
    unfold det2; ring

/-- The coordinates of a combination of the basis are its coefficients. -/
lemma crd_of_eq {u v : ZMod P × ZMod P} (h : det2 u v ≠ 0) (p : ZMod P × ZMod P) (α β : ZMod P)
    (hp : p = (α * u.1 + β * v.1, α * u.2 + β * v.2)) : crd u v p = (α, β) := by
  subst hp
  have e : ((α * u.1 + β * v.1, α * u.2 + β * v.2) : ZMod P × ZMod P) =
      smul2 α u + smul2 β v := by ext <;> simp [smul2]
  rw [e, crd_add, crd_smul_left h, crd_smul_right h]
  simp

end Coordinates

/-- The value of a mark: `U₂ (A_q w + a_i x + c_{i,w}) + lower`. -/
def markVal (U₂ Aq : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (lab : ℕ) (word idx lower : ℕ) : ℕ :=
  U₂ * (Aq * word + step lab * idx + shift lab word) + lower

/-- The two parts of a sum of values separate when the lower parts are small. -/
lemma split_sum {U₂ q q' e e' : ℕ} (he : e < U₂) (he' : e' < U₂)
    (h : U₂ * q + e = U₂ * q' + e') : q = q' ∧ e = e' := by
  have hU : 0 < U₂ := lt_of_le_of_lt (Nat.zero_le _) he
  have d1 : (U₂ * q + e) / U₂ = q := by
    rw [add_comm, Nat.add_mul_div_left _ _ hU, Nat.div_eq_of_lt he, zero_add]
  have d2 : (U₂ * q' + e') / U₂ = q' := by
    rw [add_comm, Nat.add_mul_div_left _ _ hU, Nat.div_eq_of_lt he', zero_add]
  have hq : q = q' := by rw [← d1, ← d2, h]
  subst hq
  exact ⟨rfl, by omega⟩

/-- **Injectivity inside one stage.** See the module docstring. -/
theorem instage_inj {κ : Type*} {P M W H Z : ℕ} [Fact P.Prime] [NeZero M]
    (X Y : Fin W → Fin H → Fin Z → ZMod M × ZMod M)
    (Bad : Fin W → Fin W → Fin H → Fin H → Finset (Fin Z × Fin Z))
    (horder : ∀ a b a' b' i j i' j' z z' w w', (z, z') ∉ Bad a b i j →
      (w, w') ∉ Bad a' b' i' j' → X a i z + Y b j z' = X a' i' w + Y b' j' w' →
      max a b = max a' b' → a ≠ b → a' ≠ b' → (a < b ↔ a' < b'))
    (hswap : ∀ a b a' b' i j z z' w w', i ≠ j → (z, z') ∉ Bad a b i j →
      X a i z + Y b j z' ≠ X a' j w + Y b' i w')
    (hrec : ∀ a b i j z z' w w', i ≠ j → (z, z') ∉ Bad a b i j →
      X a i z + Y b j z' = X a i w + Y b j w' → z = w ∧ z' = w')
    (ρ δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 256) (hρ : 2 * M * ρ * 2 ^ W ≤ δ)
    (U₂ Aq : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ)
    (lab : κ → ℕ) (lev : κ → Fin W) (word idx : κ → ℕ) (inp : κ → Fin Z) (trav : κ → ℕ)
    (tX tY : κ → Fin H) (off : κ → ZMod P × ZMod P) (d : ℕ → ZMod P × ZMod P) (lower : κ → ℕ)
    (Ret : κ → κ → Prop)
    (hRet : ∀ μ ν, Ret μ ν → lab μ < lab ν ∧ tX μ ≠ tY ν ∧
      (inp μ, inp ν) ∉ Bad (lev μ) (lev ν) (tX μ) (tY ν))
    (hdet : ∀ μ ν, Ret μ ν → det2 (d (lab μ)) (d (lab ν)) ≠ 0)
    (hlevel : ∀ μ, IsLevel (lev μ) (word μ))
    (hcop : ∀ μ ν, Ret μ ν → Nat.Coprime (step (lab μ)) (step (lab ν)))
    (hidx : ∀ μ ν, Ret μ ν → idx μ < step (lab ν) ∧ idx ν < step (lab μ))
    (hup : ∀ μ, 2 * (step (lab μ) * idx μ + shift (lab μ) (word μ)) < Aq)
    (hlow : ∀ μ, 2 * lower μ < U₂)
    (htrav : ∀ μ, (trav μ : ℝ) * M * 2 ^ (lev μ : ℕ) ≤ δ * P)
    (hoffX : ∀ μ ν, Ret μ ν →
      Near (((crd (d (lab μ)) (d (lab ν)) (off μ)).1.val : ℝ) / P -
        ((X (lev μ) (tX μ) (inp μ)).1.val : ℝ) / M) ρ ∧
      Near (((crd (d (lab μ)) (d (lab ν)) (off μ)).2.val : ℝ) / P -
        (((X (lev μ) (tX μ) (inp μ)).2.val : ℝ) + oddFrac (lev μ) (word μ) / 4) / M) ρ)
    (hoffY : ∀ μ ν, Ret μ ν →
      Near (((crd (d (lab μ)) (d (lab ν)) (off ν)).1.val : ℝ) / P -
        (((Y (lev ν) (tY ν) (inp ν)).1.val : ℝ) + evenFrac (lev ν) (word ν) / 4) / M) ρ ∧
      Near (((crd (d (lab μ)) (d (lab ν)) (off ν)).2.val : ℝ) / P -
        ((Y (lev ν) (tY ν) (inp ν)).2.val : ℝ) / M) ρ)
    (hHL : ∀ μ ν μ' ν', Ret μ ν → Ret μ' ν' → lower μ + lower ν = lower μ' + lower ν' →
      lab μ = lab μ' ∧ lab ν = lab ν' ∧
      off μ + smul2 (trav μ : ZMod P) (d (lab μ)) + (off ν + smul2 (trav ν : ZMod P) (d (lab ν))) =
        off μ' + smul2 (trav μ' : ZMod P) (d (lab μ')) +
          (off ν' + smul2 (trav ν' : ZMod P) (d (lab ν'))) ∧
      ((tX μ' = tX μ ∧ tY ν' = tY ν) ∨ (tX μ' = tY ν ∧ tY ν' = tX μ)))
    (htag : ∀ μ μ', tY μ = tY μ' → tX μ = tX μ')
    (hoff : ∀ μ μ', lab μ = lab μ' → word μ = word μ' → idx μ = idx μ' → inp μ = inp μ' →
      tX μ = tX μ' → off μ = off μ')
    (hHR : ∀ μ ν μ' ν', Ret μ ν → Ret μ' ν' → lower μ + lower ν = lower μ' + lower ν' →
      lab μ = lab μ' → lev μ = lev μ' → word μ = word μ' → idx μ = idx μ' → inp μ = inp μ' →
      trav μ = trav μ' → tX μ = tX μ' →
      lab ν = lab ν' → lev ν = lev ν' → word ν = word ν' → idx ν = idx ν' → inp ν = inp ν' →
      trav ν = trav ν' → tY ν = tY ν' → μ = μ' ∧ ν = ν')
    {μ ν μ' ν' : κ} (hr : Ret μ ν) (hr' : Ret μ' ν')
    (hsum : markVal U₂ Aq step shift (lab μ) (word μ) (idx μ) (lower μ) +
        markVal U₂ Aq step shift (lab ν) (word ν) (idx ν) (lower ν) =
      markVal U₂ Aq step shift (lab μ') (word μ') (idx μ') (lower μ') +
        markVal U₂ Aq step shift (lab ν') (word ν') (idx ν') (lower ν')) :
    μ = μ' ∧ ν = ν' := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  -- separating the upper and lower parts
  unfold markVal at hsum
  have hsum' : U₂ * ((Aq * word μ + step (lab μ) * idx μ + shift (lab μ) (word μ)) +
      (Aq * word ν + step (lab ν) * idx ν + shift (lab ν) (word ν))) + (lower μ + lower ν) =
      U₂ * ((Aq * word μ' + step (lab μ') * idx μ' + shift (lab μ') (word μ')) +
      (Aq * word ν' + step (lab ν') * idx ν' + shift (lab ν') (word ν'))) +
      (lower μ' + lower ν') := by
    rw [mul_add, mul_add]; linarith
  have l1 := hlow μ; have l2 := hlow ν; have l3 := hlow μ'; have l4 := hlow ν'
  obtain ⟨hUp, hLow⟩ := split_sum (by omega) (by omega) hsum'
  -- the labels, the plane sum and the tags
  obtain ⟨hl1, hl2, hpt, htt⟩ := hHL μ ν μ' ν' hr hr' hLow
  -- the word sum
  have u1 := hup μ; have u2 := hup ν; have u3 := hup μ'; have u4 := hup ν'
  have hw : word μ + word ν = word μ' + word ν' := by
    refine word_sum_decode Aq _ _ _ _
      ((step (lab μ) * idx μ + shift (lab μ) (word μ)) +
        (step (lab ν) * idx ν + shift (lab ν) (word ν)))
      ((step (lab μ') * idx μ' + shift (lab μ') (word μ')) +
        (step (lab ν') * idx ν' + shift (lab ν') (word ν'))) (by omega) (by omega) ?_
    linarith
  -- the coordinates of the plane sum
  have hd := hdet μ ν hr
  rw [← hl1, ← hl2] at hpt
  have hcrd := congrArg (crd (d (lab μ)) (d (lab ν))) hpt
  simp only [crd_add, crd_smul_left hd, crd_smul_right hd] at hcrd
  have hs₁ : (crd (d (lab μ)) (d (lab ν)) (off μ)).1 + (crd (d (lab μ)) (d (lab ν)) (off ν)).1 + (trav μ : ZMod P) =
      (crd (d (lab μ)) (d (lab ν)) (off μ')).1 + (crd (d (lab μ)) (d (lab ν)) (off ν')).1 + (trav μ' : ZMod P) := by
    have := congrArg Prod.fst hcrd
    simp only [Prod.fst_add] at this
    linear_combination this
  have hs₂ : (crd (d (lab μ)) (d (lab ν)) (off μ)).2 + (crd (d (lab μ)) (d (lab ν)) (off ν)).2 + (trav ν : ZMod P) =
      (crd (d (lab μ)) (d (lab ν)) (off μ')).2 + (crd (d (lab μ)) (d (lab ν)) (off ν')).2 + (trav ν' : ZMod P) := by
    have := congrArg Prod.snd hcrd
    simp only [Prod.snd_add] at this
    linear_combination this
  obtain ⟨hX1, hX2⟩ := hoffX μ ν hr
  obtain ⟨hY1, hY2⟩ := hoffY μ ν hr
  obtain ⟨hX1', hX2'⟩ := hoffX μ' ν' hr'
  obtain ⟨hY1', hY2'⟩ := hoffY μ' ν' hr'
  rw [← hl1, ← hl2] at hX1' hX2' hY1' hY2'
  obtain ⟨_, ht, hbad⟩ := hRet μ ν hr
  obtain ⟨_, _, hbad'⟩ := hRet μ' ν' hr'
  have : NeZero P := ⟨(Fact.out : P.Prime).ne_zero⟩
  obtain ⟨ha1, ha2, ht1, ht2, hw1, hw2, hz1, hz2⟩ :=
    stage_pair_decode (P := P) X Y Bad horder hswap hrec ρ δ hδ0 hδ hρ
      (lev μ) (lev ν) (lev μ') (lev ν') (tX μ) (tY ν) (tX μ') (tY ν')
      (inp μ) (inp ν) (inp μ') (inp ν') (word μ) (word ν) (word μ') (word ν')
      (trav μ) (trav ν) (trav μ') (trav ν')
      (crd (d (lab μ)) (d (lab ν)) (off μ)).1 (crd (d (lab μ)) (d (lab ν)) (off μ)).2 (crd (d (lab μ)) (d (lab ν)) (off ν)).1 (crd (d (lab μ)) (d (lab ν)) (off ν)).2
      (crd (d (lab μ)) (d (lab ν)) (off μ')).1 (crd (d (lab μ)) (d (lab ν)) (off μ')).2 (crd (d (lab μ)) (d (lab ν)) (off ν')).1 (crd (d (lab μ)) (d (lab ν)) (off ν')).2
      (hlevel μ) (hlevel ν) (hlevel μ') (hlevel ν') hX1 hX2 hY1 hY2 hX1' hX2' hY1' hY2'
      (htrav μ) (htrav ν) (htrav μ') (htrav ν') hbad hbad' hs₁ hs₂ hw ht htt
  -- the progression indices
  have hidx1 := hidx μ ν hr
  have hidx2 := hidx μ' ν' hr'
  rw [← hl1, ← hl2] at hidx2
  have hix : step (lab μ) * idx μ + step (lab ν) * idx ν =
      step (lab μ) * idx μ' + step (lab ν) * idx ν' := by
    rw [← hl1, ← hl2, ← hw1, ← hw2] at hUp
    omega
  obtain ⟨hx1, hx2⟩ := index_decode _ _ _ _ _ _ (hcop μ ν hr) hidx1.1 hidx2.1 hidx1.2 hidx2.2 hix
  -- the travel parameters
  have ho1 : off μ = off μ' := hoff μ μ' hl1 hw1 hx1 hz1 ht1
  have ho2 : off ν = off ν' := hoff ν ν' hl2 hw2 hx2 hz2 (htag ν ν' ht2)
  rw [← ho1, ← ho2] at hpt
  have hpt' : smul2 (trav μ : ZMod P) (d (lab μ)) + smul2 (trav ν : ZMod P) (d (lab ν)) =
      smul2 (trav μ' : ZMod P) (d (lab μ)) + smul2 (trav ν' : ZMod P) (d (lab ν)) := by
    have : off μ + off ν + (smul2 (trav μ : ZMod P) (d (lab μ)) + smul2 (trav ν : ZMod P) (d (lab ν))) =
        off μ + off ν + (smul2 (trav μ' : ZMod P) (d (lab μ)) + smul2 (trav ν' : ZMod P) (d (lab ν))) := by
      rw [show off μ + off ν + (smul2 (trav μ : ZMod P) (d (lab μ)) + smul2 (trav ν : ZMod P) (d (lab ν))) =
        off μ + smul2 (trav μ : ZMod P) (d (lab μ)) + (off ν + smul2 (trav ν : ZMod P) (d (lab ν))) by abel, hpt]
      abel
    exact add_left_cancel this
  have tb1 := (travel_bound hP hM δ hδ (htrav μ)).1
  have tb2 := (travel_bound hP hM δ hδ (htrav ν)).1
  have tb3 := (travel_bound hP hM δ hδ (htrav μ')).1
  have tb4 := (travel_bound hP hM δ hδ (htrav ν')).1
  obtain ⟨hr1, hr2⟩ := travel_recover (d (lab μ)) (d (lab ν)) hd tb1 tb2 tb3 tb4 (by simpa [smul2] using hpt')
  exact hHR μ ν μ' ν' hr hr' hLow hl1 ha1 hw1 hx1 hz1 hr1 ht1 hl2 ha2 hw2 hx2 hz2 hr2 ht2

end CillerueloQuasiSidon
