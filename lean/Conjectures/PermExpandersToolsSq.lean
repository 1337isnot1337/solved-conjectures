import Conjectures.PermExpandersAccounting
import Conjectures.PermExpandersSpectral
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic

/-!
# Derandomized Squaring and Gap Amplification (`tools.md` §1)

Formalizes `results/permutation-group-expanders/tools.md` §1:
- `SpectralExpander V deg τ`, repeated squaring `SpectralExpander.powTwoPow`,
- explicit 16-bijection lazy Gabber–Galil walk on `ZMod a × ZMod a` and `GabberGalilBound`,
- `derand_squaring_step`, `derand_squaring_iter`, `ampConst`, and `amplify_gap`.
-/

namespace PermExpanders

open scoped BigOperators

section SpectralExpander

/-- A `deg`-regular family of bijections on a finite vertex set `V` with nonconstant
`L²` spectral norm at most `τ`. -/
structure SpectralExpander (V : Type*) [Fintype V] (deg : ℕ) (τ : ℝ) where
  hdeg : 0 < deg
  hτ0 : 0 ≤ τ
  hτ1 : τ ≤ 1
  step : Fin deg → V ≃ V
  hbound : ∀ f : V → ℝ, (∑ v : V, f v = 0) →
    ∑ v : V, ((∑ k : Fin deg, f (step k v)) / (deg : ℝ)) ^ 2 ≤
      τ ^ 2 * ∑ v : V, (f v) ^ 2

/-- Transport a `SpectralExpander` across an equivalence `e : V ≃ W`. -/
def SpectralExpander.equiv {V W : Type*} [Fintype V] [Fintype W] {deg : ℕ} {τ : ℝ}
    (E : SpectralExpander V deg τ) (e : V ≃ W) : SpectralExpander W deg τ where
  hdeg := E.hdeg
  hτ0 := E.hτ0
  hτ1 := E.hτ1
  step := fun k => (e.symm.trans (E.step k)).trans e
  hbound := fun f hf => by
    let g : V → ℝ := fun v => f (e v)
    have hg : ∑ v : V, g v = 0 := by
      rw [Fintype.sum_equiv e _ _ (fun _ => rfl)]
      exact hf
    have hE := E.hbound g hg
    have hL : ∑ w : W, ((∑ k : Fin deg, f (e (E.step k (e.symm w)))) / (deg : ℝ)) ^ 2 =
        ∑ v : V, ((∑ k : Fin deg, g (E.step k v)) / (deg : ℝ)) ^ 2 :=
      Fintype.sum_equiv e.symm _ _ (fun w => by simp [g])
    have hR : ∑ w : W, (f w) ^ 2 = ∑ v : V, (g v) ^ 2 :=
      Fintype.sum_equiv e.symm _ _ (fun w => by simp [g])
    simpa [hL, hR] using hE

/-- Compose two spectral expanders on the same vertex set `V`. -/
def SpectralExpander.comp {V : Type*} [Fintype V] {d₁ d₂ : ℕ} {τ₁ τ₂ : ℝ}
    (E₁ : SpectralExpander V d₁ τ₁) (E₂ : SpectralExpander V d₂ τ₂) :
    SpectralExpander V (d₁ * d₂) (τ₁ * τ₂) where
  hdeg := Nat.mul_pos E₁.hdeg E₂.hdeg
  hτ0 := mul_nonneg E₁.hτ0 E₂.hτ0
  hτ1 := by nlinarith [E₁.hτ0, E₁.hτ1, E₂.hτ0, E₂.hτ1]
  step := fun k =>
    let p := finProdFinEquiv.symm k
    (E₁.step p.1).trans (E₂.step p.2)
  hbound := fun f hf => by
    let Tf : V → ℝ := fun v => (∑ k₂ : Fin d₂, f (E₂.step k₂ v)) / (d₂ : ℝ)
    have hTf_zm : ∑ v : V, Tf v = 0 := by
      unfold Tf
      rw [← Finset.sum_div, Finset.sum_comm]
      have h0 : ∀ k₂ : Fin d₂, ∑ v : V, f (E₂.step k₂ v) = 0 := fun k₂ => by
        rw [Fintype.sum_equiv (E₂.step k₂) _ _ (fun _ => rfl)]
        exact hf
      simp [h0]
    have h1 := E₁.hbound Tf hTf_zm
    have h2 := E₂.hbound f hf
    have hrew : ∀ v : V,
        (∑ k : Fin (d₁ * d₂), f (((E₁.step (finProdFinEquiv.symm k).1).trans
          (E₂.step (finProdFinEquiv.symm k).2)) v)) / ((d₁ * d₂ : ℕ) : ℝ) =
        (∑ k₁ : Fin d₁, Tf (E₁.step k₁ v)) / (d₁ : ℝ) := by
      intro v
      simp only [Equiv.trans_apply]
      rw [Fintype.sum_equiv finProdFinEquiv.symm
        (fun k => f (E₂.step (finProdFinEquiv.symm k).2 (E₁.step (finProdFinEquiv.symm k).1 v)))
        (fun p : Fin d₁ × Fin d₂ => f (E₂.step p.2 (E₁.step p.1 v))) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp only [Tf, ← Finset.sum_div, div_div]
      push_cast
      ring_nf
    simp_rw [hrew]
    calc
      ∑ v : V, ((∑ k₁ : Fin d₁, Tf (E₁.step k₁ v)) / (d₁ : ℝ)) ^ 2
          ≤ τ₁ ^ 2 * ∑ v : V, (Tf v) ^ 2 := h1
      _ ≤ τ₁ ^ 2 * (τ₂ ^ 2 * ∑ v : V, (f v) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = (τ₁ * τ₂) ^ 2 * ∑ v : V, (f v) ^ 2 := by ring

/-- Repeated squaring of a spectral expander (`r` squarings): degree `deg ^ (2 ^ r)`,
spectral bound `τ ^ (2 ^ r)`. Has recursion depth `r` (so `r = 7` gives the 128th power). -/
def SpectralExpander.powTwoPow {V : Type*} [Fintype V] {deg : ℕ} {τ : ℝ}
    (E : SpectralExpander V deg τ) : (r : ℕ) → SpectralExpander V (deg ^ (2 ^ r)) (τ ^ (2 ^ r))
  | 0 =>
    { hdeg := by simpa using E.hdeg
      hτ0 := by simpa using E.hτ0
      hτ1 := by simpa using E.hτ1
      step := fun i => E.step ⟨i.1, by simpa using i.isLt⟩
      hbound := fun f hf => by
        have h1 := E.hbound f hf
        have hdeg0 : deg ^ (2 ^ 0) = deg := by simp
        have hsum : ∀ v : V,
            (∑ i : Fin (deg ^ (2 ^ 0)), f (E.step ⟨i.1, by simpa using i.isLt⟩ v)) /
              ((deg ^ (2 ^ 0) : ℕ) : ℝ) =
            (∑ i : Fin deg, f (E.step i v)) / (deg : ℝ) := fun v => by
          congr 1
          · exact Fintype.sum_equiv (finCongr hdeg0) _ _ (fun _ => rfl)
          · exact_mod_cast hdeg0
        simp_rw [hsum]
        simpa using h1 }
  | r + 1 =>
    let prev := E.powTwoPow r
    let c := prev.comp prev
    have hdeg_eq : deg ^ (2 ^ (r + 1)) = deg ^ (2 ^ r) * deg ^ (2 ^ r) := by
      rw [pow_succ, mul_two, pow_add]
    have hτ_eq : τ ^ (2 ^ (r + 1)) = τ ^ (2 ^ r) * τ ^ (2 ^ r) := by
      rw [pow_succ, mul_two, pow_add]
    { hdeg := hdeg_eq ▸ c.hdeg
      hτ0 := hτ_eq ▸ c.hτ0
      hτ1 := hτ_eq ▸ c.hτ1
      step := fun i => c.step ⟨i.1, hdeg_eq ▸ i.isLt⟩
      hbound := fun f hf => by
        have hc := c.hbound f hf
        have hsum : ∀ v : V,
            (∑ i : Fin (deg ^ (2 ^ (r + 1))), f (c.step ⟨i.1, hdeg_eq ▸ i.isLt⟩ v)) /
              ((deg ^ (2 ^ (r + 1)) : ℕ) : ℝ) =
            (∑ i : Fin (deg ^ (2 ^ r) * deg ^ (2 ^ r)), f (c.step i v)) /
              ((deg ^ (2 ^ r) * deg ^ (2 ^ r) : ℕ) : ℝ) := fun v => by
          congr 1
          · exact Fintype.sum_equiv (finCongr hdeg_eq) _ _ (fun _ => rfl)
          · exact_mod_cast hdeg_eq
        simp_rw [hsum]
        rw [hτ_eq]
        exact hc }

/-- Monotonicity of spectral bound for `SpectralExpander`. -/
def SpectralExpander.mono {V : Type*} [Fintype V] {deg : ℕ} {τ τ' : ℝ}
    (E : SpectralExpander V deg τ) (hle : τ ≤ τ') (hτ'1 : τ' ≤ 1) :
    SpectralExpander V deg τ' where
  hdeg := E.hdeg
  hτ0 := E.hτ0.trans hle
  hτ1 := hτ'1
  step := E.step
  hbound := fun f hf =>
    (E.hbound f hf).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [E.hτ0]) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Explicit 16 bijections of the lazy Gabber–Galil walk on `(ZMod a) × (ZMod a)` (`tools.md` §1):
8 copies of the identity, 4 shear-and-shift maps `(x + 2y + c, y)` and `(x, y + 2x + c)`
(`c ∈ {0, 1}`), and their 4 inverses. -/
def gabberGalilSteps (a : ℕ) : Fin 16 → (ZMod a × ZMod a) ≃ (ZMod a × ZMod a) := fun k =>
  match k.1 with
  | 0 =>
    { toFun := fun p => (p.1 + 2 * p.2, p.2)
      invFun := fun p => (p.1 - 2 * p.2, p.2)
      left_inv := fun ⟨x, y⟩ => by ext <;> simp
      right_inv := fun ⟨x, y⟩ => by ext <;> simp }
  | 1 =>
    { toFun := fun p => (p.1 + 2 * p.2 + 1, p.2)
      invFun := fun p => (p.1 - 2 * p.2 - 1, p.2)
      left_inv := fun ⟨x, y⟩ => Prod.ext (by dsimp; ring) rfl
      right_inv := fun ⟨x, y⟩ => Prod.ext (by dsimp; ring) rfl }
  | 2 =>
    { toFun := fun p => (p.1, p.2 + 2 * p.1)
      invFun := fun p => (p.1, p.2 - 2 * p.1)
      left_inv := fun ⟨x, y⟩ => by ext <;> simp
      right_inv := fun ⟨x, y⟩ => by ext <;> simp }
  | 3 =>
    { toFun := fun p => (p.1, p.2 + 2 * p.1 + 1)
      invFun := fun p => (p.1, p.2 - 2 * p.1 - 1)
      left_inv := fun ⟨x, y⟩ => Prod.ext rfl (by dsimp; ring)
      right_inv := fun ⟨x, y⟩ => Prod.ext rfl (by dsimp; ring) }
  | 4 =>
    { toFun := fun p => (p.1 - 2 * p.2, p.2)
      invFun := fun p => (p.1 + 2 * p.2, p.2)
      left_inv := fun ⟨x, y⟩ => by ext <;> simp
      right_inv := fun ⟨x, y⟩ => by ext <;> simp }
  | 5 =>
    { toFun := fun p => (p.1 - 2 * p.2 - 1, p.2)
      invFun := fun p => (p.1 + 2 * p.2 + 1, p.2)
      left_inv := fun ⟨x, y⟩ => Prod.ext (by dsimp; ring) rfl
      right_inv := fun ⟨x, y⟩ => Prod.ext (by dsimp; ring) rfl }
  | 6 =>
    { toFun := fun p => (p.1, p.2 - 2 * p.1)
      invFun := fun p => (p.1, p.2 + 2 * p.1)
      left_inv := fun ⟨x, y⟩ => by ext <;> simp
      right_inv := fun ⟨x, y⟩ => by ext <;> simp }
  | 7 =>
    { toFun := fun p => (p.1, p.2 - 2 * p.1 - 1)
      invFun := fun p => (p.1, p.2 + 2 * p.1 + 1)
      left_inv := fun ⟨x, y⟩ => Prod.ext rfl (by dsimp; ring)
      right_inv := fun ⟨x, y⟩ => Prod.ext rfl (by dsimp; ring) }
  | _ => Equiv.refl _

/-- Published external input (`tools.md` §1, Hoory–Linial–Wigderson Construction 8.1 & Theorem 8.2):
the lazy 16-regular Gabber–Galil walk on `(ZMod a) × (ZMod a)` has nonconstant spectral norm
at most `31 / 32` for every `a ≥ 1`. -/
def GabberGalilBound : Prop :=
  ∀ (a : ℕ) [NeZero a] (f : ZMod a × ZMod a → ℝ),
    (∑ p : ZMod a × ZMod a, f p = 0) →
    ∑ p : ZMod a × ZMod a, ((∑ k : Fin 16, f (gabberGalilSteps a k p)) / (16 : ℝ)) ^ 2 ≤
      ((31 : ℝ) / 32) ^ 2 * ∑ p : ZMod a × ZMod a, (f p) ^ 2

/-- From `GabberGalilBound`, the 128th power gives a `SpectralExpander (Fin (a * a)) (16^128) (1/10)`
for every `a ≥ 1` (`tools.md` §1). -/
noncomputable def gabberGalilPow128 (hGG : GabberGalilBound) (a : ℕ) (ha : 1 ≤ a) :
    SpectralExpander (Fin (a * a)) (16 ^ 128) (1 / 10) := by
  have : NeZero a := ⟨by omega⟩
  let base : SpectralExpander (ZMod a × ZMod a) 16 (31 / 32) :=
    { hdeg := by norm_num
      hτ0 := by norm_num
      hτ1 := by norm_num
      step := gabberGalilSteps a
      hbound := fun f hf => by simpa using hGG a f hf }
  let powered := (base.powTwoPow 7).mono gabber_galil_pow_128_le (by norm_num)
  have hcard : Fintype.card (ZMod a × ZMod a) = a * a := by
    simp [Fintype.card_prod, ZMod.card]
  exact powered.equiv (Fintype.equivFinOfCardEq hcard)

end SpectralExpander

section DerandomizedSquaring

variable {G : Type*} [Group G] [Fintype G]

/-- **Derandomized squaring step (`tools.md` §1):**
Replacing `S : Fin m → G` (bias `≤ b ≤ 1`) by the `m * deg` ordered products
`S (E.step k i) * S i` along a `SpectralExpander (Fin m) deg τ` gives bias
at most `τ + (1 - τ) * b^2`. -/
theorem derand_squaring_step {m deg : ℕ} {τ b : ℝ}
    (S : Fin m → G) (E : SpectralExpander (Fin m) deg τ)
    (hS : HasBias S b) (hb1 : b ≤ 1) :
    HasBias (fun idx : Fin (m * deg) =>
      let p := finProdFinEquiv.symm idx
      S (E.step p.2 p.1) * S p.1) (τ + (1 - τ) * b ^ 2) := by
  rcases hS with ⟨hm, hb0, hbound⟩
  have hSinv := hasBias_inv ⟨hm, hb0, hbound⟩
  have hdeg_pos : (0 : ℝ) < (deg : ℝ) := Nat.cast_pos.mpr E.hdeg
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hτ0 := E.hτ0
  have hτ1 := E.hτ1
  let b' : ℝ := τ + (1 - τ) * b ^ 2
  have hb'0 : 0 ≤ b' := by
    have : 0 ≤ 1 - τ := by linarith
    positivity
  let S' : Fin (m * deg) → G := fun idx =>
    let p := finProdFinEquiv.symm idx
    S (E.step p.2 p.1) * S p.1
  refine ⟨Nat.mul_pos hm E.hdeg, hb'0, fun f hf => ?_⟩
  let h : G → ℝ := cayleyAvg S' f
  have hh_zm : IsZeroMean h := cayleyAvg_zeroMean S' hf
  by_cases hf0 : normSq f = 0
  · have hfz : ∀ x, f x = 0 := (normSq_eq_zero_iff f).mp hf0
    have hhz : ∀ x, h x = 0 := fun x => by simp [h, cayleyAvg, regAction, hfz]
    have hh0 : normSq h = 0 := (normSq_eq_zero_iff h).mpr hhz
    rw [show cayleyAvg S' f = h from rfl, hh0, hf0, mul_zero]
  · have hf_pos : 0 < normSq f := lt_of_le_of_ne (normSq_nonneg f) (Ne.symm hf0)
    by_cases hh0 : normSq h = 0
    · rw [show cayleyAvg S' f = h from rfl, hh0]; positivity
    · have hh_pos : 0 < normSq h := lt_of_le_of_ne (normSq_nonneg h) (Ne.symm hh0)
      -- Define `F i = L_{S i} f`, `H j = L_{(S j)⁻¹} h`, means `μF = T_S f`, `μH = T_{S⁻¹} h`.
      let F : Fin m → G → ℝ := fun i => regAction (S i) f
      let H : Fin m → G → ℝ := fun j => regAction (S j)⁻¹ h
      let μF : G → ℝ := cayleyAvg S f
      let μH : G → ℝ := cayleyAvg (fun j => (S j)⁻¹) h
      let F₀ : Fin m → G → ℝ := fun i x => F i x - μF x
      let H₀ : Fin m → G → ℝ := fun j x => H j x - μH x
      -- Express `normSq h = innerProd (cayleyAvg S' f) h` via `F` and `H`.
      have hip_eq : normSq h =
          (∑ x : G, ∑ i : Fin m, ∑ k : Fin deg, F i x * H (E.step k i) x) /
            ((m : ℝ) * (deg : ℝ)) := by
        change innerProd (cayleyAvg S' f) h = _
        unfold innerProd cayleyAvg
        have hrew : ∀ x : G,
            (∑ idx : Fin (m * deg), regAction (S' idx) f x) * h x =
              ∑ p : Fin m × Fin deg, regAction (S (E.step p.2 p.1) * S p.1) f x * h x := by
          intro x
          rw [Finset.sum_mul]
          exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
        calc
          ∑ x : G, ((∑ idx : Fin (m * deg), regAction (S' idx) f x) / ((m * deg : ℕ) : ℝ)) * h x
              = (∑ x : G, ∑ p : Fin m × Fin deg,
                  regAction (S (E.step p.2 p.1) * S p.1) f x * h x) / ((m : ℝ) * (deg : ℝ)) := by
                simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, hrew, Nat.cast_mul]
          _ = (∑ p : Fin m × Fin deg,
                innerProd (regAction (S (E.step p.2 p.1) * S p.1) f) h) / ((m : ℝ) * (deg : ℝ)) := by
                rw [Finset.sum_comm]; rfl
          _ = (∑ p : Fin m × Fin deg, innerProd (F p.1) (H (E.step p.2 p.1))) /
                ((m : ℝ) * (deg : ℝ)) := by
                congr 1
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [regAction_mul, ← regAction_innerProd (S (E.step p.2 p.1))⁻¹,
                  ← regAction_mul, inv_mul_cancel, regAction_one]
          _ = (∑ x : G, ∑ i : Fin m, ∑ k : Fin deg, F i x * H (E.step k i) x) /
                ((m : ℝ) * (deg : ℝ)) := by
                congr 1
                unfold innerProd
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Fintype.sum_prod_type]
      -- Split `F = μF + F₀` and `H = μH + H₀`.
      have hF0_zm : ∀ x : G, ∑ i : Fin m, F₀ i x = 0 := by
        intro x
        simp only [F₀, μF, F, cayleyAvg, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hm_pos]
        ring
      have hH0_zm : ∀ x : G, ∑ j : Fin m, H₀ j x = 0 := by
        intro x
        simp only [H₀, μH, H, cayleyAvg, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hm_pos]
        ring
      have hsplit_x : ∀ x : G,
          (∑ i : Fin m, ∑ k : Fin deg, F i x * H (E.step k i) x) / ((m : ℝ) * (deg : ℝ)) =
            μF x * μH x +
            (∑ i : Fin m, F₀ i x * ((∑ k : Fin deg, H₀ (E.step k i) x) / (deg : ℝ))) / (m : ℝ) := by
        intro x
        have hstep1 : ∑ i : Fin m, ∑ k : Fin deg, F i x * H (E.step k i) x =
            (m : ℝ) * (deg : ℝ) * (μF x * μH x) +
            ∑ i : Fin m, F₀ i x * ∑ k : Fin deg, H₀ (E.step k i) x := by
          have hexp : ∀ i : Fin m, ∀ k : Fin deg,
              F i x * H (E.step k i) x =
                μF x * μH x + F₀ i x * μH x + μF x * H₀ (E.step k i) x +
                F₀ i x * H₀ (E.step k i) x := fun i k => by
            simp only [F₀, H₀]; ring
          simp_rw [hexp, Finset.sum_add_distrib]
          have hc1 : ∑ _i : Fin m, ∑ _k : Fin deg, μF x * μH x =
              (m : ℝ) * (deg : ℝ) * (μF x * μH x) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          have hc2 : ∑ i : Fin m, ∑ _k : Fin deg, F₀ i x * μH x = 0 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum, ← Finset.sum_mul, hF0_zm x, zero_mul, mul_zero]
          have hc3 : ∑ i : Fin m, ∑ k : Fin deg, μF x * H₀ (E.step k i) x = 0 := by
            rw [Finset.sum_comm]
            have hinner : ∀ k : Fin deg, ∑ i : Fin m, μF x * H₀ (E.step k i) x = 0 := fun k => by
              rw [← Finset.mul_sum,
                Fintype.sum_equiv (E.step k) (fun i => H₀ (E.step k i) x) (fun j => H₀ j x)
                  (fun _ => rfl),
                hH0_zm x, mul_zero]
            simp [hinner]
          have hc4 : ∑ i : Fin m, ∑ k : Fin deg, F₀ i x * H₀ (E.step k i) x =
              ∑ i : Fin m, F₀ i x * ∑ k : Fin deg, H₀ (E.step k i) x := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
          rw [hc1, hc2, hc3, hc4]
          ring
        rw [hstep1, add_div, mul_div_cancel_left₀ _ (mul_ne_zero (ne_of_gt hm_pos) (ne_of_gt hdeg_pos))]
        congr 1
        rw [mul_comm (m : ℝ) (deg : ℝ), ← div_div, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_div_assoc]
      have hip_split : normSq h = innerProd μF μH +
          (∑ x : G, ∑ i : Fin m, F₀ i x * ((∑ k : Fin deg, H₀ (E.step k i) x) / (deg : ℝ))) /
            (m : ℝ) := by
        rw [hip_eq, Finset.sum_div]
        simp_rw [hsplit_x]
        rw [Finset.sum_add_distrib, ← Finset.sum_div]
        rfl
      -- Bound the orthogonal-part bilinear form via Cauchy–Schwarz + `E.hbound`.
      let A_sq : ℝ := (∑ x : G, ∑ i : Fin m, (F₀ i x) ^ 2) / (m : ℝ)
      let B_sq : ℝ := (∑ x : G, ∑ j : Fin m, (H₀ j x) ^ 2) / (m : ℝ)
      let C_sq : ℝ :=
        (∑ x : G, ∑ i : Fin m, ((∑ k : Fin deg, H₀ (E.step k i) x) / (deg : ℝ)) ^ 2) / (m : ℝ)
      have hA_eq : A_sq = normSq f - normSq μF := by
        unfold A_sq
        have hpyth : ∀ x : G, ∑ i : Fin m, (F₀ i x) ^ 2 =
            (∑ i : Fin m, (F i x) ^ 2) - (m : ℝ) * (μF x) ^ 2 := by
          intro x
          have h1 : ∑ i : Fin m, (F₀ i x) ^ 2 =
              (∑ i : Fin m, (F i x) ^ 2) - 2 * μF x * (∑ i : Fin m, F i x) +
              (m : ℝ) * (μF x) ^ 2 := by
            calc
              ∑ i : Fin m, (F₀ i x) ^ 2
                  = ∑ i : Fin m, ((F i x) ^ 2 - 2 * μF x * F i x + (μF x) ^ 2) := by
                    refine Finset.sum_congr rfl fun i _ => ?_; simp only [F₀]; ring
              _ = (∑ i : Fin m, (F i x) ^ 2) - 2 * μF x * (∑ i : Fin m, F i x) +
                  (m : ℝ) * (μF x) ^ 2 := by
                    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
                      Finset.sum_const, nsmul_eq_mul]
          have hsumF : ∑ i : Fin m, F i x = (m : ℝ) * μF x := by
            simp only [μF, F, cayleyAvg]
            field_simp [ne_of_gt hm_pos]
          rw [h1, hsumF]; ring
        simp_rw [hpyth, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hFnorm : ∑ i : Fin m, ∑ x : G, (F i x) ^ 2 = (m : ℝ) * normSq f := by
          have : ∀ i : Fin m, ∑ x : G, (F i x) ^ 2 = normSq f := fun i => by
            rw [← normSq_eq_sum_sq]; exact regAction_normSq (S i) f
          simp [this, Finset.sum_const, nsmul_eq_mul]
        rw [hFnorm, ← normSq_eq_sum_sq, ← mul_sub, mul_div_cancel_left₀ _ (ne_of_gt hm_pos)]
      have hB_eq : B_sq = normSq h - normSq μH := by
        unfold B_sq
        have hpyth : ∀ x : G, ∑ j : Fin m, (H₀ j x) ^ 2 =
            (∑ j : Fin m, (H j x) ^ 2) - (m : ℝ) * (μH x) ^ 2 := by
          intro x
          have h1 : ∑ j : Fin m, (H₀ j x) ^ 2 =
              (∑ j : Fin m, (H j x) ^ 2) - 2 * μH x * (∑ j : Fin m, H j x) +
              (m : ℝ) * (μH x) ^ 2 := by
            calc
              ∑ j : Fin m, (H₀ j x) ^ 2
                  = ∑ j : Fin m, ((H j x) ^ 2 - 2 * μH x * H j x + (μH x) ^ 2) := by
                    refine Finset.sum_congr rfl fun j _ => ?_; simp only [H₀]; ring
              _ = (∑ j : Fin m, (H j x) ^ 2) - 2 * μH x * (∑ j : Fin m, H j x) +
                  (m : ℝ) * (μH x) ^ 2 := by
                    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
                      Finset.sum_const, nsmul_eq_mul]
          have hsumH : ∑ j : Fin m, H j x = (m : ℝ) * μH x := by
            simp only [μH, H, cayleyAvg]
            field_simp [ne_of_gt hm_pos]
          rw [h1, hsumH]; ring
        simp_rw [hpyth, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hHnorm : ∑ j : Fin m, ∑ x : G, (H j x) ^ 2 = (m : ℝ) * normSq h := by
          have : ∀ j : Fin m, ∑ x : G, (H j x) ^ 2 = normSq h := fun j => by
            rw [← normSq_eq_sum_sq]; exact regAction_normSq (S j)⁻¹ h
          simp [this, Finset.sum_const, nsmul_eq_mul]
        rw [hHnorm, ← normSq_eq_sum_sq, ← mul_sub, mul_div_cancel_left₀ _ (ne_of_gt hm_pos)]
      have hC_le : C_sq ≤ τ ^ 2 * B_sq := by
        unfold C_sq B_sq
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hm_pos.le
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => E.hbound (fun j => H₀ j x) (hH0_zm x)
      -- Cauchy–Schwarz on `(x, i)` for the second term.
      let S2 : ℝ :=
        (∑ x : G, ∑ i : Fin m, F₀ i x * ((∑ k : Fin deg, H₀ (E.step k i) x) / (deg : ℝ))) /
          (m : ℝ)
      have hS2_sq : S2 ^ 2 ≤ A_sq * C_sq := by
        let u : G × Fin m → ℝ := fun p => F₀ p.2 p.1
        let v : G × Fin m → ℝ := fun p => (∑ k : Fin deg, H₀ (E.step k p.2) p.1) / (deg : ℝ)
        have hcs : (∑ p : G × Fin m, u p * v p) ^ 2 ≤
            (∑ p : G × Fin m, (u p) ^ 2) * (∑ p : G × Fin m, (v p) ^ 2) := by
          have hnn : 0 ≤ ∑ p : G × Fin m,
              ((∑ q, u q * v q) * u p - (∑ q, (u q) ^ 2) * v p) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          by_cases hu0 : ∑ q : G × Fin m, (u q) ^ 2 = 0
          · have huz : ∀ q, u q = 0 := by
              intro q
              have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hu0 q
                (Finset.mem_univ q)
              exact sq_eq_zero_iff.mp this
            simp [huz]
          · have hu_pos : 0 < ∑ q : G × Fin m, (u q) ^ 2 :=
              lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hu0)
            have hexp : ∑ p : G × Fin m,
                ((∑ q, u q * v q) * u p - (∑ q, (u q) ^ 2) * v p) ^ 2 =
                (∑ q, (u q) ^ 2) * ((∑ q, (u q) ^ 2) * (∑ q, (v q) ^ 2) -
                  (∑ q, u q * v q) ^ 2) := by
              have h1 : ∑ p : G × Fin m,
                  ((∑ q, u q * v q) * u p - (∑ q, (u q) ^ 2) * v p) ^ 2 =
                  (∑ q, u q * v q) ^ 2 * (∑ p, (u p) ^ 2) -
                  2 * (∑ q, u q * v q) * (∑ q, (u q) ^ 2) * (∑ p, u p * v p) +
                  (∑ q, (u q) ^ 2) ^ 2 * (∑ p, (v p) ^ 2) := by
                calc
                  ∑ p : G × Fin m, ((∑ q, u q * v q) * u p - (∑ q, (u q) ^ 2) * v p) ^ 2
                      = ∑ p : G × Fin m, ((∑ q, u q * v q) ^ 2 * (u p) ^ 2 -
                          2 * (∑ q, u q * v q) * (∑ q, (u q) ^ 2) * (u p * v p) +
                          (∑ q, (u q) ^ 2) ^ 2 * (v p) ^ 2) := by
                        refine Finset.sum_congr rfl fun _ _ => ?_; ring
                  _ = _ := by
                        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
              rw [h1]; ring
            rw [hexp] at hnn
            nlinarith
        have hS2_eq : S2 = (∑ p : G × Fin m, u p * v p) / (m : ℝ) := by
          unfold S2 u v; rw [Fintype.sum_prod_type]
        have hA_u : A_sq = (∑ p : G × Fin m, (u p) ^ 2) / (m : ℝ) := by
          unfold A_sq u; rw [Fintype.sum_prod_type]
        have hC_v : C_sq = (∑ p : G × Fin m, (v p) ^ 2) / (m : ℝ) := by
          unfold C_sq v; rw [Fintype.sum_prod_type]
        rw [hS2_eq, hA_u, hC_v, div_pow, div_mul_div_comm, ← sq]
        exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
      have hA_nn : 0 ≤ A_sq := div_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
      have hB_nn : 0 ≤ B_sq := div_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
      have hS2_le : S2 ≤ τ * Real.sqrt A_sq * Real.sqrt B_sq := by
        have hsq : S2 ^ 2 ≤ (τ * Real.sqrt A_sq * Real.sqrt B_sq) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
          calc
            S2 ^ 2 ≤ A_sq * C_sq := hS2_sq
            _ ≤ A_sq * (τ ^ 2 * B_sq) := mul_le_mul_of_nonneg_left hC_le hA_nn
            _ = τ ^ 2 * A_sq * B_sq := by ring
        have hnn : 0 ≤ τ * Real.sqrt A_sq * Real.sqrt B_sq := by positivity
        nlinarith
      -- Normalize `x = √(normSq μF / normSq f)` and `y = √(normSq μH / normSq h)`.
      let x : ℝ := Real.sqrt (normSq μF / normSq f)
      let y : ℝ := Real.sqrt (normSq μH / normSq h)
      have hx0 : 0 ≤ x := Real.sqrt_nonneg _
      have hy0 : 0 ≤ y := Real.sqrt_nonneg _
      have hx_sq : x ^ 2 = normSq μF / normSq f :=
        Real.sq_sqrt (div_nonneg (normSq_nonneg _) hf_pos.le)
      have hy_sq : y ^ 2 = normSq μH / normSq h :=
        Real.sq_sqrt (div_nonneg (normSq_nonneg _) hh_pos.le)
      have hxb : x ≤ b := by
        have h1 : x ^ 2 ≤ b ^ 2 := by
          rw [hx_sq, div_le_iff₀ hf_pos]; exact hbound f hf
        nlinarith
      have hyb : y ≤ b := by
        have h1 : y ^ 2 ≤ b ^ 2 := by
          rw [hy_sq, div_le_iff₀ hh_pos]; exact hSinv.2.2 h hh_zm
        nlinarith
      have hsf_pos : 0 < Real.sqrt (normSq f) := Real.sqrt_pos.mpr hf_pos
      have hsh_pos : 0 < Real.sqrt (normSq h) := Real.sqrt_pos.mpr hh_pos
      have hip_μ : innerProd μF μH ≤ x * y * (Real.sqrt (normSq f) * Real.sqrt (normSq h)) := by
        have h1 : normSq μF = (x * Real.sqrt (normSq f)) ^ 2 := by
          rw [mul_pow, hx_sq, Real.sq_sqrt hf_pos.le, div_mul_cancel₀ _ (ne_of_gt hf_pos)]
        have h2 : normSq μH = (y * Real.sqrt (normSq h)) ^ 2 := by
          rw [mul_pow, hy_sq, Real.sq_sqrt hh_pos.le, div_mul_cancel₀ _ (ne_of_gt hh_pos)]
        have hcs := innerProd_sq_le μF μH
        rw [h1, h2] at hcs
        have hnn : 0 ≤ x * y * (Real.sqrt (normSq f) * Real.sqrt (normSq h)) := by positivity
        nlinarith
      have h1x_nn : 0 ≤ 1 - x ^ 2 := by
        rw [hx_sq, le_sub_iff_add_le, zero_add, div_le_iff₀ hf_pos, one_mul]
        linarith [hA_eq ▸ hA_nn]
      have h1y_nn : 0 ≤ 1 - y ^ 2 := by
        rw [hy_sq, le_sub_iff_add_le, zero_add, div_le_iff₀ hh_pos, one_mul]
        linarith [hB_eq ▸ hB_nn]
      have hA_id : Real.sqrt A_sq = Real.sqrt (1 - x ^ 2) * Real.sqrt (normSq f) := by
        rw [← Real.sqrt_mul h1x_nn]
        congr 1
        rw [hA_eq, hx_sq, sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hf_pos)]
      have hB_id : Real.sqrt B_sq = Real.sqrt (1 - y ^ 2) * Real.sqrt (normSq h) := by
        rw [← Real.sqrt_mul h1y_nn]
        congr 1
        rw [hB_eq, hy_sq, sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hh_pos)]
      have hscalar := derand_sq_scalar hτ0 hτ1 hx0 hxb hy0 hyb hb1
      have hfinal : normSq h ≤ b' * (Real.sqrt (normSq f) * Real.sqrt (normSq h)) := by
        have hS2' : S2 ≤ (τ * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) *
            (Real.sqrt (normSq f) * Real.sqrt (normSq h)) := by
          rw [hA_id, hB_id] at hS2_le
          linarith
        have hsum : innerProd μF μH + S2 ≤
            (x * y + τ * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) *
              (Real.sqrt (normSq f) * Real.sqrt (normSq h)) := by linarith
        have hmul_nn : 0 ≤ Real.sqrt (normSq f) * Real.sqrt (normSq h) := by positivity
        calc
          normSq h = innerProd μF μH + S2 := hip_split
          _ ≤ (x * y + τ * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) *
                (Real.sqrt (normSq f) * Real.sqrt (normSq h)) := hsum
          _ ≤ b' * (Real.sqrt (normSq f) * Real.sqrt (normSq h)) :=
                mul_le_mul_of_nonneg_right hscalar hmul_nn
      have hsh_le : Real.sqrt (normSq h) ≤ b' * Real.sqrt (normSq f) := by
        have hsq : Real.sqrt (normSq h) * Real.sqrt (normSq h) ≤
            (b' * Real.sqrt (normSq f)) * Real.sqrt (normSq h) := by
          calc
            Real.sqrt (normSq h) * Real.sqrt (normSq h) = normSq h :=
              Real.mul_self_sqrt hh_pos.le
            _ ≤ b' * (Real.sqrt (normSq f) * Real.sqrt (normSq h)) := hfinal
            _ = (b' * Real.sqrt (normSq f)) * Real.sqrt (normSq h) := by ring
        exact le_of_mul_le_mul_right hsq hsh_pos
      have hsq_final : (Real.sqrt (normSq h)) ^ 2 ≤ (b' * Real.sqrt (normSq f)) ^ 2 :=
        pow_le_pow_left₀ hsh_pos.le hsh_le 2
      rw [Real.sq_sqrt hh_pos.le, mul_pow, Real.sq_sqrt hf_pos.le] at hsq_final
      change normSq h ≤ b' ^ 2 * normSq f
      exact hsq_final

/-- Iterated derandomized squaring for `r` rounds starting from a square length `a^2`. -/
theorem derand_squaring_iter (hGG : GabberGalilBound) {a : ℕ} (ha : 1 ≤ a)
    {S : Fin (a * a) → G} {b : ℝ} (hS : HasBias S b) (hb1 : b ≤ 1) :
    ∀ r : ℕ, ∃ (a' : ℕ) (S' : Fin (a' * a') → G) (b' : ℝ),
      1 ≤ a' ∧
      a' * a' = (a * a) * (16 ^ 128) ^ r ∧
      HasBias S' b' ∧
      b' ≤ 1 ∧
      (b' ≤ 1 / 2 ∨ ((27 : ℝ) / 20) ^ r * (1 - b) ≤ 1 - b') := by
  intro r
  induction r with
  | zero =>
    refine ⟨a, S, b, ha, by simp, hS, hb1, Or.inr (by simp)⟩
  | succ r ih =>
    obtain ⟨a₁, S₁, b₁, ha₁, hlen₁, hS₁, hb₁1, hgap₁⟩ := ih
    let E := gabberGalilPow128 hGG a₁ ha₁
    have hstep := derand_squaring_step S₁ E hS₁ hb₁1
    let a₂ := a₁ * 16 ^ 64
    have ha₂_eq : a₂ * a₂ = a₁ * a₁ * 16 ^ 128 := by
      have h1 : a₂ * a₂ = (a₁ * a₁) * (16 ^ 64 * 16 ^ 64) := by
        dsimp only [a₂]; generalize (16 ^ 64 : ℕ) = c64; ring
      rw [h1, ← pow_add]
    let S₂ : Fin (a₂ * a₂) → G := fun idx =>
      let p := finProdFinEquiv.symm (finCongr ha₂_eq idx)
      S₁ (E.step p.2 p.1) * S₁ p.1
    have ha₂1 : 1 ≤ a₂ := Nat.mul_pos ha₁ (Nat.one_le_pow 64 16 (by norm_num))
    have hS₂ : HasBias S₂ (1 / 10 + (1 - 1 / 10) * b₁ ^ 2) := by
      rcases hstep with ⟨_, hb20, hb2⟩
      refine ⟨Nat.mul_pos ha₂1 ha₂1, hb20, fun f hf => ?_⟩
      have heq : cayleyAvg S₂ f = cayleyAvg (fun idx : Fin (a₁ * a₁ * 16 ^ 128) =>
          let p := finProdFinEquiv.symm idx; S₁ (E.step p.2 p.1) * S₁ p.1) f := by
        ext x
        unfold cayleyAvg S₂
        congr 1
        · exact Fintype.sum_equiv (finCongr ha₂_eq) _ _ (fun _ => rfl)
        · exact_mod_cast ha₂_eq
      rw [heq]
      exact hb2 f hf
    have hb₂_le1 : (1 : ℝ) / 10 + (1 - 1 / 10) * b₁ ^ 2 ≤ 1 := by
      have hb₁0 : 0 ≤ b₁ := hS₁.2.1
      nlinarith
    refine ⟨a₂, S₂, 1 / 10 + (1 - 1 / 10) * b₁ ^ 2, ha₂1,
      by rw [ha₂_eq, hlen₁, mul_assoc, ← pow_succ], hS₂, hb₂_le1, ?_⟩
    rcases hgap₁ with hhalf | hgrow
    · left
      have hb₁0 : 0 ≤ b₁ := hS₁.2.1
      nlinarith
    · by_cases hb₁_half : b₁ ≤ 1 / 2
      · left
        have hb₁0 : 0 ≤ b₁ := hS₁.2.1
        nlinarith
      · right
        push Not at hb₁_half
        have hg := derand_gap_growth hb₁_half hb₁1
        have hpos : (0 : ℝ) ≤ (27 : ℝ) / 20 := by norm_num
        calc
          ((27 : ℝ) / 20) ^ (r + 1) * (1 - b)
              = (27 / 20) * (((27 : ℝ) / 20) ^ r * (1 - b)) := by rw [pow_succ']; ring
          _ ≤ (27 / 20) * (1 - b₁) := mul_le_mul_of_nonneg_left hgrow hpos
          _ ≤ 1 - (1 / 10 + (1 - 1 / 10) * b₁ ^ 2) := hg

/-- **Gap Amplification Theorem (`tools.md` §1):**
Given `S : Fin m → G` with bias `≤ 1 - 1 / M` (`M : ℕ`, `1 ≤ M`), derandomized squaring
produces a good list of length `≤ ampConst * m * M ^ ampExp` for explicit constants
`ampExp = 1536` and `ampConst`. -/
def ampExp : ℕ := 1536

lemma pow_ampExp_eq (x : ℕ) : x ^ ampExp = (x ^ 128) ^ 12 := by
  rw [← pow_mul]; rfl

def ampConst : ℕ := 4 * (16 ^ 128) ^ 3 * (4 ^ 128) ^ 12

lemma one_le_ampConst : 1 ≤ ampConst := by
  unfold ampConst
  have h1 : 1 ≤ (16 ^ 128) ^ 3 := Nat.one_le_pow 3 _ (Nat.one_le_pow 128 16 (by norm_num))
  have h2 : 1 ≤ (4 ^ 128) ^ 12 := Nat.one_le_pow 12 _ (Nat.one_le_pow 128 4 (by norm_num))
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) h1) h2

theorem amplify_gap (hGG : GabberGalilBound) {m M : ℕ} (hM : 1 ≤ M)
    {S : Fin m → G} (hS : HasBias S (1 - 1 / (M : ℝ))) :
    ∃ (m' : ℕ) (S' : Fin m' → G), m' ≤ ampConst * m * M ^ ampExp ∧ IsGoodList S' := by
  have hm : 0 < m := hS.1
  let a := Nat.sqrt (m - 1) + 1
  have ha1 : 1 ≤ a := by omega
  have hle : m ≤ a * a := by
    have hlt : m - 1 < a * a := Nat.lt_succ_sqrt (m - 1)
    omega
  have hhi : a * a ≤ 4 * m := by
    by_cases hm1 : m = 1
    · subst hm1; simp [a]
    · have hs : 1 ≤ Nat.sqrt (m - 1) := by
        rw [Nat.le_sqrt]; omega
      have hsq : Nat.sqrt (m - 1) * Nat.sqrt (m - 1) ≤ m :=
        (Nat.sqrt_le (m - 1)).trans (Nat.sub_le m 1)
      have ha_le : a ≤ 2 * Nat.sqrt (m - 1) := by dsimp only [a]; omega
      calc
        a * a ≤ (2 * Nat.sqrt (m - 1)) * (2 * Nat.sqrt (m - 1)) := Nat.mul_le_mul ha_le ha_le
        _ = 4 * (Nat.sqrt (m - 1) * Nat.sqrt (m - 1)) := by ring
        _ ≤ 4 * m := Nat.mul_le_mul_left 4 hsq
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ0 : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
  have hδ1 : (1 : ℝ) / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM_pos]; exact_mod_cast hM
  have hpad : HasBias (repeatEven hm S (a * a)) (1 - 1 / (M : ℝ) / 4) :=
    hasBias_repeatEven_next_square hm hle hhi hδ0 hδ1 hS
  let k := Nat.log 2 (4 * M) + 1
  let r := 3 * k
  obtain ⟨a', S', b', _, hlen, hS', _, hgap⟩ :=
    derand_squaring_iter hGG ha1 hpad (by linarith) r
  have hb'_half : b' ≤ 1 / 2 := by
    rcases hgap with h | hgrow
    · exact h
    · exfalso
      have h27 : (2 : ℝ) < ((27 : ℝ) / 20) ^ 3 := by norm_num
      have hpow : (2 : ℝ) ^ k ≤ ((27 : ℝ) / 20) ^ r := by
        rw [show r = 3 * k from rfl, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) h27.le k
      have h2k : (4 * M : ℕ) < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) (4 * M)
      have h2kR : (4 * (M : ℝ)) < (2 : ℝ) ^ k := by exact_mod_cast h2k
      have hgap_eq : 1 - (1 - 1 / (M : ℝ) / 4) = 1 / (4 * (M : ℝ)) := by ring
      rw [hgap_eq] at hgrow
      have hgt1 : 1 < ((27 : ℝ) / 20) ^ r * (1 / (4 * (M : ℝ))) := by
        have h1 : (4 * (M : ℝ)) < ((27 : ℝ) / 20) ^ r := lt_of_lt_of_le h2kR hpow
        have hpos4 : (0 : ℝ) < 4 * (M : ℝ) := by positivity
        rw [mul_one_div, one_lt_div hpos4]
        exact h1
      have hb'0 : 0 ≤ b' := hS'.2.1
      linarith
  have hlen_bound : a' * a' ≤ ampConst * m * M ^ ampExp := by
    have hpow_log : 2 ^ Nat.log 2 (4 * M) ≤ 4 * M :=
      Nat.pow_log_le_self 2 (by omega)
    have h16_eq : (16 ^ 128) ^ r = (16 ^ 128) ^ 3 * (2 ^ Nat.log 2 (4 * M)) ^ ampExp := by
      have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
      dsimp only [r, k]
      rw [mul_add, mul_one, pow_add, mul_comm ((16 ^ 128) ^ (3 * Nat.log 2 (4 * M)))]
      congr 1
      rw [h16, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      dsimp only [ampExp]
      ring
    calc
      a' * a' = a * a * (16 ^ 128) ^ r := hlen
      _ ≤ (4 * m) * ((16 ^ 128) ^ 3 * (4 * M) ^ ampExp) := by
          rw [h16_eq]
          exact Nat.mul_le_mul hhi (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow_log ampExp))
      _ = ampConst * m * M ^ ampExp := by
          unfold ampConst
          rw [mul_pow, pow_ampExp_eq 4]
          generalize ((16 ^ 128) ^ 3 : ℕ) = c16
          generalize ((4 ^ 128) ^ 12 : ℕ) = c4
          generalize (M ^ ampExp : ℕ) = cM
          ring
  exact ⟨a' * a', S', hlen_bound, hasBias_mono hS' hb'_half⟩

end DerandomizedSquaring


end PermExpanders
