import Conjectures.CillerueloQuasiSidon.StageSwapOpt
import Conjectures.CillerueloQuasiSidon.StagePlaneLine
import Mathlib.Tactic

/-!
# Exchanging the positions `1` and `3` of a stage with five positions

`Stage.swapPlane5` is `Stage.swapPlane` for a stage with five lower positions (label, plane,
options, line, trivial secondary position): the active plane moves to position `3` and the line
to position `1`. `Stage.crs_inj_swapPlane5` is `crs_inj_swapPlane` for such stages (through
`Stage.crs_inj_transport`).
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

/-- **Exchanging the positions `1` and `3`** of a stage with five positions. -/
def swapPlane5 (s : Stage) (hT : s.T = 5) (hL : s.jL = 0) (hA : s.jA = 1) (hS : s.jS = 4) :
    Stage :=
  let σ : ℕ → ℕ := Equiv.swap 1 3
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hσ1 : σ 1 = 3 := Equiv.swap_apply_left _ _
  have hσ2 : σ 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hσ3 : σ 3 = 1 := Equiv.swap_apply_right _ _
  have hσ4 : σ 4 = 4 := Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hprod : ∀ f : ℕ → ℝ, ∏ k ∈ range s.T, f (σ k) = ∏ k ∈ range s.T, f k := by
    intro f
    rw [hT]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, hσ0, hσ1, hσ2, hσ3, hσ4]
    ring
  have hother : ∀ k < s.T, k ≠ s.jL → k ≠ 3 → k ≠ s.jS → k = 1 ∨ k = 2 := by omega
  { s with
    jA := 3
    rad := fun k => s.rad (σ k)
    b := fun k => s.b (σ k)
    dg := fun k => s.dg (σ k)
    hjA := by omega
    hLA := by omega
    hAS := by omega
    hU := by
      rw [s.hU, hT]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, hσ0, hσ1, hσ2, hσ3, hσ4]
      ring
    hlab := fun i hi => by
      show 2 * s.labDig i < s.rad (σ s.jL)
      rw [show σ s.jL = s.jL by rw [hL, hσ0]]
      exact s.hlab i hi
    hsec := fun i hi => by
      show 2 * s.secDig i < s.rad (σ s.jS)
      rw [show σ s.jS = s.jS by rw [hS, hσ4]]
      exact s.hsec i hi
    hradA := by
      show s.rad (σ 3) = 4 * s.P ^ 2
      have := s.hradA
      rw [hA] at this
      rwa [hσ3]
    hb := fun k => s.hb _
    hb_spec := by
      refine ⟨?_, ?_, ?_⟩
      · show s.b (σ s.jL) = 1
        rw [show σ s.jL = s.jL by rw [hL, hσ0]]
        exact s.hb_spec.1
      · show s.b (σ 3) = 1
        have := s.hb_spec.2.1
        rw [hA] at this
        rwa [hσ3]
      · show s.b (σ s.jS) = 1
        rw [show σ s.jS = s.jS by rw [hS, hσ4]]
        exact s.hb_spec.2.2
    hdg := fun k hk h1 h2 h3 i hi c hc => by
      rcases hother k hk h1 h2 h3 with rfl | rfl
      · simp only [hσ1] at hc ⊢
        exact s.hdg 3 (by omega) (by omega) (by omega) (by omega) i hi c hc
      · simp only [hσ2] at hc ⊢
        exact s.hdg 2 (by omega) (by omega) (by omega) (by omega) i hi c hc
    hdg_inj := fun k hk h1 h2 h3 i hi c hc c' hc' h => by
      rcases hother k hk h1 h2 h3 with rfl | rfl
      · simp only [hσ1] at hc hc' h
        exact s.hdg_inj 3 (by omega) (by omega) (by omega) (by omega) i hi c hc c' hc' h
      · simp only [hσ2] at hc hc' h
        exact s.hdg_inj 2 (by omega) (by omega) (by omega) (by omega) i hi c hc c' hc' h
    hincompat := fun i hi => by
      refine le_trans (le_of_eq ?_) (s.hincompat i hi)
      refine congrArg (fun q : ℕ → Prop => (Nat.card {j : ℕ // j < s.n ∧ q j} : ℝ)) ?_
      funext j
      refine congrArg Not (propext ⟨fun h k hk h1 h2 h3 => ?_, fun h k hk h1 h2 h3 => ?_⟩)
      · have hk' : k = 2 ∨ k = 3 := by omega
        rcases hk' with rfl | rfl
        · have := h 2 (by omega) (by omega) (by omega) (by omega)
          simp only [hσ2] at this
          exact this
        · have := h 1 (by omega) (by omega) (by omega) (by omega)
          simp only [hσ1] at this
          exact this
      · rcases hother k hk h1 h2 h3 with rfl | rfl
        · simp only [hσ1]
          exact h 3 (by omega) (by omega) (by omega) (by omega)
        · simp only [hσ2]
          exact h 2 (by omega) (by omega) (by omega) (by omega)
    hvol_ge := by
      rw [hprod fun k => (s.b k : ℝ)]
      exact s.hvol_ge
    hvol_le := by
      rw [hprod fun k => (s.b k : ℝ)]
      exact s.hvol_le }


section

variable (s : Stage) (hT : s.T = 5) (hL : s.jL = 0) (hA : s.jA = 1) (hS : s.jS = 4)

/-- The permutation of the choices that goes with `swapPlane5`. -/
def swapFin5 : Equiv.Perm (Fin s.T) := Equiv.swap ⟨1, by omega⟩ ⟨3, by omega⟩

lemma swapFin5_val (k : Fin s.T) : (s.swapFin5 hT k).val = Equiv.swap 1 3 k.val :=
  (Fin.val_injective.swap_apply _ _ _).symm

lemma swapFin5_swapFin5 (k : Fin s.T) : s.swapFin5 hT (s.swapFin5 hT k) = k :=
  Equiv.swap_apply_self _ _ _

/-- The mark of `s` corresponding to a mark of `s.swapPlane5`. -/
def unswap5 (m : (s.swapPlane5 hT hL hA hS).Mk) : s.Mk :=
  (m.1, m.2.1, m.2.2.1, m.2.2.2.1, fun k => m.2.2.2.2 (s.swapFin5 hT k))

lemma unswap5_injective : Function.Injective (s.unswap5 hT hL hA hS) := by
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
    have : a.2.2.2.2 (s.swapFin5 hT (s.swapFin5 hT k)) =
        b.2.2.2.2 (s.swapFin5 hT (s.swapFin5 hT k)) := congrFun e8 (s.swapFin5 hT k)
    rw [s.swapFin5_swapFin5 hT k] at this
    exact this
  exact Prod.ext e1 (Prod.ext e3 (Prod.ext e5 (Prod.ext e7 (funext hch))))

lemma mem_marks_unswap5 {a : ℕ} (m : (s.swapPlane5 hT hL hA hS).Mk) :
    m ∈ (s.swapPlane5 hT hL hA hS).marks a ↔ s.unswap5 hT hL hA hS m ∈ s.marks a := by
  have hb : ∀ k : Fin s.T, (s.swapPlane5 hT hL hA hS).b k.val = s.b (s.swapFin5 hT k).val := by
    intro k
    rw [swapFin5_val]
    rfl
  have key : (∀ k : Fin s.T, m.2.2.2.2 k < (s.swapPlane5 hT hL hA hS).b k.val) ↔
      ∀ k : Fin s.T, m.2.2.2.2 (s.swapFin5 hT k) < s.b k.val := by
    constructor
    · intro h k
      have := h (s.swapFin5 hT k)
      rwa [hb, swapFin5_swapFin5] at this
    · intro h k
      have := h (s.swapFin5 hT k)
      rw [swapFin5_swapFin5] at this
      rwa [hb]
  rw [mem_marks, mem_marks]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr Iff.rfl key))))

/-- The digits of the exchanged stage are those of `s` with the positions `1` and `3` exchanged. -/
lemma digit_swapPlane5 (m : (s.swapPlane5 hT hL hA hS).Mk) {k : ℕ} (hk : k < 5) :
    (s.swapPlane5 hT hL hA hS).digit m k =
      s.digit (s.unswap5 hT hL hA hS m) (Equiv.swap 1 3 k) := by
  have hσ0 : Equiv.swap (1 : ℕ) 3 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hσ1 : Equiv.swap (1 : ℕ) 3 1 = 3 := Equiv.swap_apply_left _ _
  have hσ2 : Equiv.swap (1 : ℕ) 3 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hσ3 : Equiv.swap (1 : ℕ) 3 3 = 1 := Equiv.swap_apply_right _ _
  have hσ4 : Equiv.swap (1 : ℕ) 3 4 = 4 :=
    Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have huL : (s.swapPlane5 hT hL hA hS).jL = 0 := hL
  have huA : (s.swapPlane5 hT hL hA hS).jA = 3 := rfl
  have huS : (s.swapPlane5 hT hL hA hS).jS = 4 := hS
  have huT : (s.swapPlane5 hT hL hA hS).T = 5 := hT
  have h5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases h5 with rfl | rfl | rfl | rfl | rfl
  · have e1 := (s.swapPlane5 hT hL hA hS).digit_jL m
    have e2 := s.digit_jL (s.unswap5 hT hL hA hS m)
    rw [huL] at e1
    rw [hL] at e2
    rw [hσ0, e1, e2]
    rfl
  · have h1 : (1 : ℕ) < (s.swapPlane5 hT hL hA hS).T := by omega
    have h3 : (3 : ℕ) < s.T := by omega
    rw [hσ1, (s.swapPlane5 hT hL hA hS).digit_other m h1 (by omega) (by omega) (by omega),
      s.digit_other _ h3 (by omega) (by omega) (by omega)]
    have e : s.swapFin5 hT ⟨3, h3⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_right _ _
    show s.dg (Equiv.swap 1 3 1) m.1.1 (m.2.2.2.2 ⟨1, h1⟩) =
      s.dg 3 m.1.1 (m.2.2.2.2 (s.swapFin5 hT ⟨3, h3⟩))
    rw [hσ1, e]
    rfl
  · have h2 : (2 : ℕ) < (s.swapPlane5 hT hL hA hS).T := by omega
    have h2' : (2 : ℕ) < s.T := by omega
    rw [hσ2, (s.swapPlane5 hT hL hA hS).digit_other m h2 (by omega) (by omega) (by omega),
      s.digit_other _ h2' (by omega) (by omega) (by omega)]
    have e : s.swapFin5 hT ⟨2, h2'⟩ = ⟨2, h2'⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    show s.dg (Equiv.swap 1 3 2) m.1.1 (m.2.2.2.2 ⟨2, h2⟩) =
      s.dg 2 m.1.1 (m.2.2.2.2 (s.swapFin5 hT ⟨2, h2'⟩))
    rw [hσ2, e]
    rfl
  · have e1 := (s.swapPlane5 hT hL hA hS).digit_jA m
    have e2 := s.digit_jA (s.unswap5 hT hL hA hS m)
    rw [huA] at e1
    rw [hA] at e2
    rw [hσ3, e1, e2]
    rfl
  · have e1 := (s.swapPlane5 hT hL hA hS).digit_jS m
    have e2 := s.digit_jS (s.unswap5 hT hL hA hS m)
    rw [huS] at e1
    rw [hS] at e2
    rw [hσ4, e1, e2]
    rfl

end

/-- **Injectivity on the retained pairs is unchanged by `swapPlane5`.** -/
theorem crs_inj_swapPlane5 (s t : Stage) (hT : s.T = 5) (hL : s.jL = 0) (hA : s.jA = 1)
    (hS : s.jS = 4) (hT' : t.T = 5) (hL' : t.jL = 0) (hA' : t.jA = 1) (hS' : t.jS = 4)
    (hU : t.U₂ = s.U₂) (hrad : t.rad = s.rad)
    (h : ∀ (μ μ' : s.Mk) (ν ν' : t.Mk), Crs s t μ ν → Crs s t μ' ν' →
      s.val μ + t.val ν = s.val μ' + t.val ν' → μ = μ' ∧ ν = ν')
    (μ μ' : (s.swapPlane5 hT hL hA hS).Mk) (ν ν' : (t.swapPlane5 hT' hL' hA' hS').Mk)
    (hc : Crs (s.swapPlane5 hT hL hA hS) (t.swapPlane5 hT' hL' hA' hS') μ ν)
    (hc' : Crs (s.swapPlane5 hT hL hA hS) (t.swapPlane5 hT' hL' hA' hS') μ' ν')
    (hsum : (s.swapPlane5 hT hL hA hS).val μ + (t.swapPlane5 hT' hL' hA' hS').val ν =
      (s.swapPlane5 hT hL hA hS).val μ' + (t.swapPlane5 hT' hL' hA' hS').val ν') :
    μ = μ' ∧ ν = ν' := by
  have hσ : ∀ k < 5, Equiv.swap (1 : ℕ) 3 k < 5 := by
    intro k hk
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  refine crs_inj_transport s t (s.swapPlane5 hT hL hA hS) (t.swapPlane5 hT' hL' hA' hS')
    (Equiv.swap 1 3) hσ (fun k _ => Equiv.swap_apply_self _ _ _) hT hT' hT hT'
    (s.unswap5 hT hL hA hS) (t.unswap5 hT' hL' hA' hS') (s.unswap5_injective hT hL hA hS)
    (t.unswap5_injective hT' hL' hA' hS') rfl
    (fun a μ h => (s.mem_marks_unswap5 hT hL hA hS μ).1 h)
    (fun ν hν => by
      obtain ⟨a, ha, h⟩ := hν
      exact ⟨a, ha, (t.mem_marks_unswap5 hT' hL' hA' hS' ν).1 h⟩)
    (fun μ => ⟨rfl, rfl, rfl, rfl⟩) (fun ν => ⟨rfl, rfl, rfl, rfl⟩)
    (fun μ k hk => s.digit_swapPlane5 hT hL hA hS μ hk)
    (fun ν k hk => t.digit_swapPlane5 hT' hL' hA' hS' ν hk)
    rfl rfl rfl rfl rfl rfl rfl rfl hU hrad (fun k _ => rfl) (fun k _ => rfl) h μ μ' ν ν' hc hc'
    hsum

end Stage

end CillerueloQuasiSidon
