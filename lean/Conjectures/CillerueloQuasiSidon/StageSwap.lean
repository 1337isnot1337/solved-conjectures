import Conjectures.CillerueloQuasiSidon.StagePlaneLine
import Conjectures.CillerueloQuasiSidon.StageCrs
import Mathlib.Tactic

/-!
# Injectivity is unchanged by exchanging the positions `1` and `3`

`Stage.swapPlane` puts the active plane at position `3`, while the theorems on a boundary between
two stages with the same active plane expect it at position `1`. A sum of two marks does not see the
order of the lower positions: `Stage.crs_inj_swapPlane` says that if the sum is injective on the
retained pairs of `s`, `t` (four positions, the same lower modulus and radices), then it is
injective on the retained pairs of `s.swapPlane`, `t.swapPlane`. So a boundary after a change of
plane is proved on the stages before the exchange.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

section

variable (s : Stage) (hT : s.T = 4) (hL : s.jL = 0) (hA : s.jA = 1) (hS : s.jS = 2)

/-- The permutation of the choices that goes with `swapPlane`. -/
def swapFin : Equiv.Perm (Fin s.T) := Equiv.swap ⟨1, by omega⟩ ⟨3, by omega⟩

lemma swapFin_val (k : Fin s.T) : (s.swapFin hT k).val = Equiv.swap 1 3 k.val :=
  (Fin.val_injective.swap_apply _ _ _).symm

lemma swapFin_swapFin (k : Fin s.T) : s.swapFin hT (s.swapFin hT k) = k :=
  Equiv.swap_apply_self _ _ _

/-- The mark of `s` corresponding to a mark of `s.swapPlane`. -/
def unswap (m : (s.swapPlane hT hL hA hS).Mk) : s.Mk :=
  (m.1, m.2.1, m.2.2.1, m.2.2.2.1, fun k => m.2.2.2.2 (s.swapFin hT k))

lemma unswap_injective : Function.Injective (s.unswap hT hL hA hS) := by
  intro a b h
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  have e3 := congrArg Prod.fst e2
  have e4 := congrArg Prod.snd e2
  have e5 := congrArg Prod.fst e4
  have e6 := congrArg Prod.snd e4
  have e7 := congrArg Prod.fst e6
  have e8 := congrArg Prod.snd e6
  have hch : ∀ k : Fin s.T, a.2.2.2.2 k = b.2.2.2.2 k := by
    intro k
    have : a.2.2.2.2 (s.swapFin hT (s.swapFin hT k)) =
        b.2.2.2.2 (s.swapFin hT (s.swapFin hT k)) := congrFun e8 (s.swapFin hT k)
    rw [s.swapFin_swapFin hT k] at this
    exact this
  exact Prod.ext e1 (Prod.ext e3 (Prod.ext e5 (Prod.ext e7 (funext hch))))

lemma mem_marks_unswap {a : ℕ} (m : (s.swapPlane hT hL hA hS).Mk) :
    m ∈ (s.swapPlane hT hL hA hS).marks a ↔ s.unswap hT hL hA hS m ∈ s.marks a := by
  have hb : ∀ k : Fin s.T, (s.swapPlane hT hL hA hS).b k.val = s.b (s.swapFin hT k).val := by
    intro k
    rw [swapFin_val]
    rfl
  have key : (∀ k : Fin s.T, m.2.2.2.2 k < (s.swapPlane hT hL hA hS).b k.val) ↔
      ∀ k : Fin s.T, m.2.2.2.2 (s.swapFin hT k) < s.b k.val := by
    constructor
    · intro h k
      have := h (s.swapFin hT k)
      rwa [hb, swapFin_swapFin] at this
    · intro h k
      have := h (s.swapFin hT k)
      rw [swapFin_swapFin] at this
      rwa [hb]
  rw [mem_marks, mem_marks]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr Iff.rfl key))))

lemma valid_unswap {m : (s.swapPlane hT hL hA hS).Mk}
    (hm : (s.swapPlane hT hL hA hS).Valid m) : s.Valid (s.unswap hT hL hA hS m) := by
  obtain ⟨a, ha, h⟩ := hm
  exact ⟨a, ha, (s.mem_marks_unswap hT hL hA hS m).1 h⟩

/-- The digits of the exchanged stage are those of `s` with the positions `1` and `3` exchanged. -/
lemma digit_swapPlane (m : (s.swapPlane hT hL hA hS).Mk) {k : ℕ} (hk : k < 4) :
    (s.swapPlane hT hL hA hS).digit m k =
      s.digit (s.unswap hT hL hA hS m) (Equiv.swap 1 3 k) := by
  have hσ0 : Equiv.swap (1 : ℕ) 3 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hσ1 : Equiv.swap (1 : ℕ) 3 1 = 3 := Equiv.swap_apply_left _ _
  have hσ2 : Equiv.swap (1 : ℕ) 3 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hσ3 : Equiv.swap (1 : ℕ) 3 3 = 1 := Equiv.swap_apply_right _ _
  have huL : (s.swapPlane hT hL hA hS).jL = 0 := hL
  have huA : (s.swapPlane hT hL hA hS).jA = 3 := rfl
  have huS : (s.swapPlane hT hL hA hS).jS = 2 := hS
  have huT : (s.swapPlane hT hL hA hS).T = 4 := hT
  have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl
  · have e1 := (s.swapPlane hT hL hA hS).digit_jL m
    have e2 := s.digit_jL (s.unswap hT hL hA hS m)
    rw [huL] at e1
    rw [hL] at e2
    rw [hσ0, e1, e2]
    rfl
  · have h1 : (1 : ℕ) < (s.swapPlane hT hL hA hS).T := by omega
    have h3 : (3 : ℕ) < s.T := by omega
    rw [hσ1, (s.swapPlane hT hL hA hS).digit_other m h1 (by omega) (by omega) (by omega),
      s.digit_other _ h3 (by omega) (by omega) (by omega)]
    have e : s.swapFin hT ⟨3, h3⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_right _ _
    show s.dg (Equiv.swap 1 3 1) m.1.1 (m.2.2.2.2 ⟨1, h1⟩) =
      s.dg 3 m.1.1 (m.2.2.2.2 (s.swapFin hT ⟨3, h3⟩))
    rw [hσ1, e]
    rfl
  · have e1 := (s.swapPlane hT hL hA hS).digit_jS m
    have e2 := s.digit_jS (s.unswap hT hL hA hS m)
    rw [huS] at e1
    rw [hS] at e2
    rw [hσ2, e1, e2]
    rfl
  · have e1 := (s.swapPlane hT hL hA hS).digit_jA m
    have e2 := s.digit_jA (s.unswap hT hL hA hS m)
    rw [huA] at e1
    rw [hA] at e2
    rw [hσ3, e1, e2]
    rfl

end

/-- **Injectivity on the retained pairs is unchanged by `swapPlane`.** -/
theorem crs_inj_swapPlane (s t : Stage) (hT : s.T = 4) (hL : s.jL = 0) (hA : s.jA = 1)
    (hS : s.jS = 2) (hT' : t.T = 4) (hL' : t.jL = 0) (hA' : t.jA = 1) (hS' : t.jS = 2)
    (hU : t.U₂ = s.U₂) (hrad : t.rad = s.rad)
    (h : ∀ (μ μ' : s.Mk) (ν ν' : t.Mk), Crs s t μ ν → Crs s t μ' ν' →
      s.val μ + t.val ν = s.val μ' + t.val ν' → μ = μ' ∧ ν = ν')
    (μ μ' : (s.swapPlane hT hL hA hS).Mk) (ν ν' : (t.swapPlane hT' hL' hA' hS').Mk)
    (hc : Crs (s.swapPlane hT hL hA hS) (t.swapPlane hT' hL' hA' hS') μ ν)
    (hc' : Crs (s.swapPlane hT hL hA hS) (t.swapPlane hT' hL' hA' hS') μ' ν')
    (hsum : (s.swapPlane hT hL hA hS).val μ + (t.swapPlane hT' hL' hA' hS').val ν =
      (s.swapPlane hT hL hA hS).val μ' + (t.swapPlane hT' hL' hA' hS').val ν') :
    μ = μ' ∧ ν = ν' := by
  revert μ μ' ν ν' hc hc' hsum
  set u := s.swapPlane hT hL hA hS with hu
  set v := t.swapPlane hT' hL' hA' hS' with hv
  have huT : u.T = 4 := hT
  have hvT : v.T = 4 := hT'
  have hrv : v.rad = u.rad := by
    funext k
    show t.rad (Equiv.swap 1 3 k) = s.rad (Equiv.swap 1 3 k)
    rw [hrad]
  have hvU : v.U₂ = u.U₂ := hU
  have back : ∀ (μ : u.Mk) (ν : v.Mk), Crs u v μ ν →
      Crs s t (s.unswap hT hL hA hS μ) (t.unswap hT' hL' hA' hS' ν) := by
    rintro μ ν ⟨⟨a, h1, h2, h3⟩, h4⟩
    exact ⟨⟨a, h1, h2, (s.mem_marks_unswap hT hL hA hS μ).1 h3⟩,
      t.valid_unswap hT' hL' hA' hS' h4⟩
  -- the upper and lower parts of the two sums agree
  have split : ∀ (μ μ' : u.Mk) (ν ν' : v.Mk), u.Valid μ → u.Valid μ' → v.Valid ν → v.Valid ν' →
      u.val μ + v.val ν = u.val μ' + v.val ν' →
      (u.Aq * μ.2.1 + u.step μ.1.1 * μ.2.2.1 + u.shift μ.1.1 μ.2.1) +
          (v.Aq * ν.2.1 + v.step ν.1.1 * ν.2.2.1 + v.shift ν.1.1 ν.2.1) =
        (u.Aq * μ'.2.1 + u.step μ'.1.1 * μ'.2.2.1 + u.shift μ'.1.1 μ'.2.1) +
          (v.Aq * ν'.2.1 + v.step ν'.1.1 * ν'.2.2.1 + v.shift ν'.1.1 ν'.2.1) ∧
      u.lower μ + v.lower ν = u.lower μ' + v.lower ν' := by
    intro μ μ' ν ν' hμ hμ' hν hν' e
    have q1 := u.two_mul_lower_lt hμ
    have q2 := u.two_mul_lower_lt hμ'
    have q3 := v.two_mul_lower_lt hν
    have q4 := v.two_mul_lower_lt hν'
    rw [hvU] at q3 q4
    refine split_sum (U₂ := u.U₂) (by omega) (by omega) ?_
    unfold val markVal at e
    rw [hvU] at e
    linear_combination e
  intro μ μ' ν ν' hc hc' hsum
  have hv1 := (crs_valid hc).1
  have hv2 := (crs_valid hc).2
  have hv1' := (crs_valid hc').1
  have hv2' := (crs_valid hc').2
  obtain ⟨hup, hlow⟩ := split μ μ' ν ν' hv1 hv1' hv2 hv2' hsum
  have hdig : ∀ k < 4, u.digit μ k + v.digit ν k = u.digit μ' k + v.digit ν' k := by
    have sm : ∀ (μ : u.Mk) (ν : v.Mk), u.Valid μ → v.Valid ν →
        ∀ k < 4, u.digit μ k + v.digit ν k < u.rad k := by
      intro μ ν hμ hν k hk
      have h1 := u.digit_double_lt hμ k (by omega)
      have h2 := v.digit_double_lt hν k (by omega)
      rw [hrv] at h2
      omega
    refine pack_add_digits u.rad _ _ _ _ 4 (sm μ ν hv1 hv2) (sm μ' ν' hv1' hv2') ?_
    have e : ∀ (μ : u.Mk) (ν : v.Mk),
        pack u.rad (u.digit μ) 4 + pack u.rad (v.digit ν) 4 = u.lower μ + v.lower ν := by
      intro μ ν
      unfold lower
      rw [huT, hvT, hrv]
    rw [e, e, hlow]
  have hσ : ∀ k < 4, Equiv.swap (1 : ℕ) 3 k < 4 := by
    intro k hk
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  have hdig' : ∀ k < 4,
      s.digit (s.unswap hT hL hA hS μ) k + t.digit (t.unswap hT' hL' hA' hS' ν) k =
        s.digit (s.unswap hT hL hA hS μ') k + t.digit (t.unswap hT' hL' hA' hS' ν') k := by
    intro k hk
    have := hdig _ (hσ k hk)
    rwa [s.digit_swapPlane hT hL hA hS μ (hσ k hk), s.digit_swapPlane hT hL hA hS μ' (hσ k hk),
      t.digit_swapPlane hT' hL' hA' hS' ν (hσ k hk), t.digit_swapPlane hT' hL' hA' hS' ν' (hσ k hk),
      Equiv.swap_apply_self] at this
  have hlow' : ∀ (a : s.Mk) (b : t.Mk),
      s.lower a + t.lower b = pack s.rad (fun k => s.digit a k + t.digit b k) 4 := by
    intro a b
    unfold lower
    rw [hT, hT', hrad, pack_add]
  have hsum' : s.val (s.unswap hT hL hA hS μ) + t.val (t.unswap hT' hL' hA' hS' ν) =
      s.val (s.unswap hT hL hA hS μ') + t.val (t.unswap hT' hL' hA' hS' ν') := by
    have el : s.lower (s.unswap hT hL hA hS μ) + t.lower (t.unswap hT' hL' hA' hS' ν) =
        s.lower (s.unswap hT hL hA hS μ') + t.lower (t.unswap hT' hL' hA' hS' ν') := by
      rw [hlow', hlow']
      have : ∀ j ≤ 4, pack s.rad (fun k => s.digit (s.unswap hT hL hA hS μ) k +
            t.digit (t.unswap hT' hL' hA' hS' ν) k) j =
          pack s.rad (fun k => s.digit (s.unswap hT hL hA hS μ') k +
            t.digit (t.unswap hT' hL' hA' hS' ν') k) j := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          simp only [pack]
          rw [ih (by omega), hdig' j (by omega)]
      exact this 4 le_rfl
    have eu : u.U₂ = s.U₂ := rfl
    have hup' : (s.Aq * μ.2.1 + s.step μ.1.1 * μ.2.2.1 + s.shift μ.1.1 μ.2.1) +
          (t.Aq * ν.2.1 + t.step ν.1.1 * ν.2.2.1 + t.shift ν.1.1 ν.2.1) =
        (s.Aq * μ'.2.1 + s.step μ'.1.1 * μ'.2.2.1 + s.shift μ'.1.1 μ'.2.1) +
          (t.Aq * ν'.2.1 + t.step ν'.1.1 * ν'.2.2.1 + t.shift ν'.1.1 ν'.2.1) := hup
    unfold val markVal
    rw [hU]
    simp only [unswap]
    simp only [unswap] at el
    linear_combination s.U₂ * hup' + el
  obtain ⟨r1, r2⟩ := h _ _ _ _ (back μ ν hc) (back μ' ν' hc') hsum'
  exact ⟨s.unswap_injective hT hL hA hS r1, t.unswap_injective hT' hL' hA' hS' r2⟩

end Stage

end CillerueloQuasiSidon
