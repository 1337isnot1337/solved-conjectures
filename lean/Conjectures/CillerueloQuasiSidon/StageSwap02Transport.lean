import Conjectures.CillerueloQuasiSidon.StageSwap02
import Conjectures.CillerueloQuasiSidon.StageCrs
import Mathlib.Tactic

/-!
# Transport of an injective boundary along `Stage.swap02`

`Stage.inj_swap02`: if the sum of the values is injective on a relation `R` between the marks of
two stages `s`, `t` whose first three radices agree, then it is injective on the pulled back
relation between the marks of `s.swap02`, `t.swap02`. The first three digits of a sum are below
`r₀ r₁ r₂` and the upper part is unchanged by the exchange (the argument of `crs_inj_swapG`).
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

lemma U_split3 (w : Stage) :
    w.U₂ = (∏ j ∈ range 3, w.rad j) * ∏ j ∈ range (w.T - 3), w.rad (3 + j) := by
  have := Finset.prod_range_add w.rad 3 (w.T - 3)
  rw [show 3 + (w.T - 3) = w.T by have := w.three_le_T; omega] at this
  rw [w.hU]
  exact this

lemma lower_split3 (w : Stage) (m : w.Mk) :
    w.lower m = pack w.rad (w.digit m) 3 + (∏ j ∈ range 3, w.rad j) *
      pack (fun j => w.rad (3 + j)) (fun j => w.digit m (3 + j)) (w.T - 3) := by
  have := pack_split w.rad (w.digit m) 3 (w.T - 3)
  rw [show 3 + (w.T - 3) = w.T by have := w.three_le_T; omega] at this
  exact this

lemma val_split3 (w : Stage) (m : w.Mk) :
    w.val m = (∏ j ∈ range 3, w.rad j) *
      ((∏ j ∈ range (w.T - 3), w.rad (3 + j)) *
          (w.Aq * m.2.1 + w.step m.1.1 * m.2.2.1 + w.shift m.1.1 m.2.1) +
        pack (fun j => w.rad (3 + j)) (fun j => w.digit m (3 + j)) (w.T - 3)) +
      pack w.rad (w.digit m) 3 := by
  have e1 := w.U_split3
  have e2 := w.lower_split3 m
  have e3 : w.val m = w.U₂ * (w.Aq * m.2.1 + w.step m.1.1 * m.2.2.1 + w.shift m.1.1 m.2.1) +
      w.lower m := rfl
  rw [e3, e2, e1]
  ring

lemma two_mul_pack3_lt (w : Stage) {m : w.Mk} (hm : w.Valid m) :
    2 * pack w.rad (w.digit m) 3 < ∏ j ∈ range 3, w.rad j := by
  have hT := w.three_le_T
  rw [two_mul, pack_add]
  apply pack_lt
  intro k hk
  have := w.digit_double_lt hm k (by omega)
  omega

/-- **Injectivity is unchanged by exchanging the positions `0` and `2`**, for two stages whose
first three radices agree (the further positions may differ, as at an insertion). -/
theorem inj_swap02 (s t : Stage) (hrad : ∀ k < 3, t.rad k = s.rad k)
    (R : s.Mk → t.Mk → Prop) (hv : ∀ μ ν, R μ ν → s.Valid μ ∧ t.Valid ν)
    (h : ∀ μ μ' ν ν', R μ ν → R μ' ν' →
      s.val μ + t.val ν = s.val μ' + t.val ν' → μ = μ' ∧ ν = ν')
    (μ μ' : s.swap02.Mk) (ν ν' : t.swap02.Mk)
    (hc : R (s.unswap02 μ) (t.unswap02 ν)) (hc' : R (s.unswap02 μ') (t.unswap02 ν'))
    (hsum : s.swap02.val μ + t.swap02.val ν = s.swap02.val μ' + t.swap02.val ν') :
    μ = μ' ∧ ν = ν' := by
  revert μ μ' ν ν' hc hc' hsum
  set u := s.swap02 with hu
  set v := t.swap02 with hv'
  have hTs := s.three_le_T
  have hTt := t.three_le_T
  have huT : 3 ≤ u.T := hTs
  have hvT : 3 ≤ v.T := hTt
  have hru : ∀ k, u.rad k = s.rad (sw k) := fun k => rfl
  have hrv : ∀ k, v.rad k = t.rad (sw k) := fun k => rfl
  have hσ3 : ∀ k < 3, sw k < 3 := fun k hk => sw_lt le_rfl hk
  have hrvu : ∀ k < 3, v.rad k = u.rad k := by
    intro k hk
    rw [hrv, hru]
    exact hrad _ (hσ3 k hk)
  have hRu : ∏ j ∈ range 3, u.rad j = ∏ j ∈ range 3, s.rad j := by
    simp_rw [hru]
    exact prod_sw_nat 3 le_rfl s.rad
  have hRv : ∏ j ∈ range 3, v.rad j = ∏ j ∈ range 3, s.rad j := by
    rw [Finset.prod_congr rfl (fun j hj => hrvu j (mem_range.1 hj))]
    exact hRu
  have hRt : ∏ j ∈ range 3, t.rad j = ∏ j ∈ range 3, s.rad j :=
    Finset.prod_congr rfl fun j hj => hrad j (mem_range.1 hj)
  have hCu : ∏ j ∈ range (u.T - 3), u.rad (3 + j) = ∏ j ∈ range (s.T - 3), s.rad (3 + j) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [hru, sw_ge (by omega)]
  have hCv : ∏ j ∈ range (v.T - 3), v.rad (3 + j) = ∏ j ∈ range (t.T - 3), t.rad (3 + j) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [hrv, sw_ge (by omega)]
  have hHu : ∀ m : u.Mk, pack (fun j => u.rad (3 + j)) (fun j => u.digit m (3 + j)) (u.T - 3) =
      pack (fun j => s.rad (3 + j)) (fun j => s.digit (s.unswap02 m) (3 + j))
        (s.T - 3) := by
    intro m
    apply pack_congr
    · intro j _
      rw [hru, sw_ge (by omega)]
    · intro j hj
      have hj' : 3 + j < s.T := by
        have : j < s.T - 3 := hj
        omega
      rw [s.digit_swap02 m hj', sw_ge (by omega)]
  have hHv : ∀ m : v.Mk, pack (fun j => v.rad (3 + j)) (fun j => v.digit m (3 + j)) (v.T - 3) =
      pack (fun j => t.rad (3 + j)) (fun j => t.digit (t.unswap02 m) (3 + j))
        (t.T - 3) := by
    intro m
    apply pack_congr
    · intro j _
      rw [hrv, sw_ge (by omega)]
    · intro j hj
      have hj' : 3 + j < t.T := by
        have : j < t.T - 3 := hj
        omega
      rw [t.digit_swap02 m hj', sw_ge (by omega)]
  intro μ μ' ν ν' hc hc' hsum
  have hv1 : u.Valid μ := (s.valid_unswap02_iff μ).2 (hv _ _ hc).1
  have hv2 : v.Valid ν := (t.valid_unswap02_iff ν).2 (hv _ _ hc).2
  have hv1' : u.Valid μ' := (s.valid_unswap02_iff μ').2 (hv _ _ hc').1
  have hv2' : v.Valid ν' := (t.valid_unswap02_iff ν').2 (hv _ _ hc').2
  have hlt : ∀ (μ : u.Mk) (ν : v.Mk), u.Valid μ → v.Valid ν →
      pack u.rad (u.digit μ) 3 + pack v.rad (v.digit ν) 3 < ∏ j ∈ range 3, s.rad j := by
    intro μ ν hμ hν
    have q1 := u.two_mul_pack3_lt hμ
    have q2 := v.two_mul_pack3_lt hν
    rw [hRu] at q1
    rw [hRv] at q2
    omega
  rw [u.val_split3 μ, u.val_split3 μ', v.val_split3 ν, v.val_split3 ν', hRu, hRv,
    hCu, hCv, hHu, hHu, hHv, hHv] at hsum
  have hsplit := split_sum (U₂ := ∏ j ∈ range 3, s.rad j)
    (q := (∏ j ∈ range (s.T - 3), s.rad (3 + j)) *
          (u.Aq * μ.2.1 + u.step μ.1.1 * μ.2.2.1 + u.shift μ.1.1 μ.2.1) +
        pack (fun j => s.rad (3 + j)) (fun j => s.digit (s.unswap02 μ) (3 + j))
          (s.T - 3) +
        ((∏ j ∈ range (t.T - 3), t.rad (3 + j)) *
          (v.Aq * ν.2.1 + v.step ν.1.1 * ν.2.2.1 + v.shift ν.1.1 ν.2.1) +
        pack (fun j => t.rad (3 + j)) (fun j => t.digit (t.unswap02 ν) (3 + j))
          (t.T - 3)))
    (q' := (∏ j ∈ range (s.T - 3), s.rad (3 + j)) *
          (u.Aq * μ'.2.1 + u.step μ'.1.1 * μ'.2.2.1 + u.shift μ'.1.1 μ'.2.1) +
        pack (fun j => s.rad (3 + j)) (fun j => s.digit (s.unswap02 μ') (3 + j))
          (s.T - 3) +
        ((∏ j ∈ range (t.T - 3), t.rad (3 + j)) *
          (v.Aq * ν'.2.1 + v.step ν'.1.1 * ν'.2.2.1 + v.shift ν'.1.1 ν'.2.1) +
        pack (fun j => t.rad (3 + j)) (fun j => t.digit (t.unswap02 ν') (3 + j))
          (t.T - 3)))
    (hlt μ ν hv1 hv2) (hlt μ' ν' hv1' hv2') (by linear_combination hsum)
  obtain ⟨hup, hlow⟩ := hsplit
  have hdig : ∀ k < 3, u.digit μ k + v.digit ν k = u.digit μ' k + v.digit ν' k := by
    have sm : ∀ (μ : u.Mk) (ν : v.Mk), u.Valid μ → v.Valid ν →
        ∀ k < 3, u.digit μ k + v.digit ν k < u.rad k := by
      intro μ ν hμ hν k hk
      have h1 := u.digit_double_lt hμ k (by omega)
      have h2 := v.digit_double_lt hν k (by omega)
      rw [hrvu k hk] at h2
      omega
    refine pack_add_digits u.rad _ _ _ _ 3 (sm μ ν hv1 hv2) (sm μ' ν' hv1' hv2') ?_
    have e : ∀ (μ : u.Mk) (ν : v.Mk),
        pack u.rad (u.digit μ) 3 + pack u.rad (v.digit ν) 3 =
          pack u.rad (u.digit μ) 3 + pack v.rad (v.digit ν) 3 := by
      intro μ ν
      rw [pack_congr (M := u.rad) (M' := v.rad) (u := v.digit ν) (u' := v.digit ν)
        (fun k hk => (hrvu k hk).symm) (fun k _ => rfl)]
    rw [e, e, hlow]
  have hdig' : ∀ k < 3,
      s.digit (s.unswap02 μ) k + t.digit (t.unswap02 ν) k =
        s.digit (s.unswap02 μ') k + t.digit (t.unswap02 ν') k := by
    intro k hk
    have := hdig _ (hσ3 k hk)
    have hk4 := hσ3 k hk
    rwa [s.digit_swap02 μ (by omega), s.digit_swap02 μ' (by omega),
      t.digit_swap02 ν (by omega), t.digit_swap02 ν' (by omega), sw_sw] at this
  have hlow' : ∀ (a : s.Mk) (b : t.Mk),
      pack s.rad (s.digit a) 3 + pack t.rad (t.digit b) 3 =
        pack s.rad (fun k => s.digit a k + t.digit b k) 3 := by
    intro a b
    rw [pack_congr (M := t.rad) (M' := s.rad) (u := t.digit b) (u' := t.digit b)
      (fun k hk => hrad k hk) (fun k _ => rfl), pack_add]
  have el : pack s.rad (s.digit (s.unswap02 μ)) 3 +
        pack t.rad (t.digit (t.unswap02 ν)) 3 =
      pack s.rad (s.digit (s.unswap02 μ')) 3 +
        pack t.rad (t.digit (t.unswap02 ν')) 3 := by
    rw [hlow', hlow']
    have : ∀ j ≤ 3, pack s.rad (fun k => s.digit (s.unswap02 μ) k +
          t.digit (t.unswap02 ν) k) j =
        pack s.rad (fun k => s.digit (s.unswap02 μ') k +
          t.digit (t.unswap02 ν') k) j := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        simp only [pack]
        rw [ih (by omega), hdig' j (by omega)]
    exact this 3 le_rfl
  have hsum' : s.val (s.unswap02 μ) + t.val (t.unswap02 ν) =
      s.val (s.unswap02 μ') + t.val (t.unswap02 ν') := by
    rw [s.val_split3, s.val_split3, t.val_split3, t.val_split3, hRt]
    have hup' : (∏ j ∈ range (s.T - 3), s.rad (3 + j)) *
          (s.Aq * μ.2.1 + s.step μ.1.1 * μ.2.2.1 + s.shift μ.1.1 μ.2.1) +
        pack (fun j => s.rad (3 + j)) (fun j => s.digit (s.unswap02 μ) (3 + j))
          (s.T - 3) +
        ((∏ j ∈ range (t.T - 3), t.rad (3 + j)) *
          (t.Aq * ν.2.1 + t.step ν.1.1 * ν.2.2.1 + t.shift ν.1.1 ν.2.1) +
        pack (fun j => t.rad (3 + j)) (fun j => t.digit (t.unswap02 ν) (3 + j))
          (t.T - 3)) =
        (∏ j ∈ range (s.T - 3), s.rad (3 + j)) *
          (s.Aq * μ'.2.1 + s.step μ'.1.1 * μ'.2.2.1 + s.shift μ'.1.1 μ'.2.1) +
        pack (fun j => s.rad (3 + j)) (fun j => s.digit (s.unswap02 μ') (3 + j))
          (s.T - 3) +
        ((∏ j ∈ range (t.T - 3), t.rad (3 + j)) *
          (t.Aq * ν'.2.1 + t.step ν'.1.1 * ν'.2.2.1 + t.shift ν'.1.1 ν'.2.1) +
        pack (fun j => t.rad (3 + j)) (fun j => t.digit (t.unswap02 ν') (3 + j))
          (t.T - 3)) := hup
    simp only [unswap02] at hup' el ⊢
    linear_combination (∏ j ∈ range 3, s.rad j) * hup' + el
  obtain ⟨r1, r2⟩ := h _ _ _ _ hc hc' hsum'
  exact ⟨s.unswap02_injective r1, t.unswap02_injective r2⟩

end Stage

end CillerueloQuasiSidon
