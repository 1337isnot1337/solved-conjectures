import Conjectures.CillerueloQuasiSidon.StageLineInsData
import Conjectures.CillerueloQuasiSidon.StageSchedule
import Mathlib.Tactic

/-!
# The boundary into the older stage of the insertion of a line

`LineTarget.crs_inj`: the stage `s` before the older stage `r` of `exists_line_insertion` (a
`LineClass` stage of the class `j`, with `OlderData` for the steps of `r`) and `r` (a `LineTarget`
of the classes `j + 1` and `j`, whose steps are not divisible by the steps of `s`): the sum of the
values is injective on the retained pairs of `Stage.Crs s r`. This is the analogue of
`ClassStage.crs_inj_target` with a line position of the plane `𝔽_Q²`.
-/

open Finset

namespace CillerueloQuasiSidon

open scoped Classical in
theorem LineTarget.crs_inj {p P M Z Q : ℕ} {d dQ : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact P.Prime]
    [Fact Q.Prime] {W : ℕ} {ε : ℝ} {n K j : ℕ} (hp3 : 3 ≤ p) (h3n : 3 * n ≤ p)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hdetQ : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    {s r : Stage} (hs : LineClass p P M Z Q d dQ W ε n K j s)
    (ho : OlderData d W n j r.step s)
    (hr : LineTarget p P M Z Q d dQ n (cls n (j + 1)) (cls n j) s.step r)
    (hrW : r.W = W) (hrn : r.n = n) (hh : r.h = s.h + W) (hgap : 4 * s.X0 < r.X0)
    {μ μ' : s.Mk} {ν ν' : r.Mk} (hc : Stage.Crs s r μ ν) (hc' : Stage.Crs s r μ' ν')
    (hsum : s.val μ + r.val ν = s.val μ' + r.val ν') : μ = μ' ∧ ν = ν' := by
  obtain ⟨m, wordE, idxE, levE, τ, hlev, hidx, hdist, hcomp, hτr, hτsep, off1⟩ := ho
  have eP : s.P = P := hs.lay.hP
  have eM : s.M = M := hs.lay.hM
  have eW : s.W = W := hs.basic.1
  have en : s.n = n := hs.basic.2.1
  have : Fact s.P.Prime := ⟨s.hP⟩
  have tr : ∀ (a b : ℕ), a = P → b = M → ∀ (c : ℕ) (w : Stage),
      ExtraLayout p P M d c Q (Stage.planeDigit Q dQ) w →
      ExtraLayout p a b d c Q (Stage.planeDigit Q dQ) w := by
    intro a b ea eb c w hw
    subst ea eb
    exact hw
  have hdet' : ∀ (q : ℕ) [Fact q.Prime], q = P → ∀ i < p, ∀ j < p, i ≠ j →
      det2 (dirZ q d i) (dirZ q d j) ≠ 0 := by
    intro q _ e
    subst e
    exact hdet
  have hclp : ∀ j, cls n j + n ≤ p := by
    intro j
    have : (j % 3) * n ≤ 2 * n := Nat.mul_le_mul_right _ (by omega)
    unfold cls
    omega
  have hcld : Disjoint (Set.Ico (cls n j) (cls n j + n))
      (Set.Ico (cls n (j + 1)) (cls n (j + 1) + n)) :=
    disjoint_Ico_class (by omega)
  have hsL : ExtraLayout p s.P s.M d (cls n j) Q (Stage.planeDigit Q dQ) s :=
    tr _ _ eP eM _ s hs.lay
  have hrL : ExtraLayout p s.P s.M d (cls n (j + 1)) Q (Stage.planeDigit Q dQ) r :=
    tr _ _ eP eM _ r hr.lay
  have hUeq : s.U₂ = r.U₂ := by rw [hsL.hU, hrL.hU]
  have hstep := hs.hstepP
  have hrX : r.X0 = 2 ^ (s.h + W) / (32 * p * (4 * Q * P)) := by rw [hr.hX, hh]
  have hD : 0 < 32 * p * (4 * Q * P) := by
    have := (Fact.out : P.Prime).pos
    have := (Fact.out : p.Prime).pos
    have := (Fact.out : Q.Prime).pos
    positivity
  have hrpos : ∀ l < n, 0 < r.step l := fun l hl => by
    have := (hr.hstep l hl).1
    omega
  have hdz : ∀ u ∈ diffSet (diffSet ({0} : Finset ℤ)), u = 0 := by
    intro u hu
    rw [diffSet_singleton_zero, diffSet_singleton_zero] at hu
    simpa using hu
  have hhs : s.W ≤ r.W := by rw [hrW, eW]
  refine Stage.crs_inj_of s r p (cls n j) (cls n (j + 1)) hp3 d 1 (fun _ => 0) (fun _ => {0})
    (lineRad p s.P Q) 4 (Stage.lineOth s) (Stage.lineOth r) hsL.older (hrL.younger hUeq.symm)
    (fun μ μ' ν ν' hμ hμ' hν hν' e1 e2 hsum' => Stage.LineLayout_hdec hsL hrL (by rw [hrn, en])
      (by rw [en]; exact hclp j) (by rw [en]; exact hclp _)
      (fun i hi j hj hij x hx y' hy x' hx' z hz e =>
        Stage.planeDigit_add_decode hdetQ hi hj hij hx hy hx' hz e)
      (by rw [en]; exact hcld) μ μ' ν ν' hμ hμ' hν hν' e1 e2 hsum')
    hhs (by rw [hrn, en]) (by rw [en]; exact hclp j) (by rw [en]; exact hclp _)
    (by rw [en]; exact hcld) (hdet' _ eP)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ m wordE idxE levE τ (by rw [eW]; exact hlev) hidx
    hdist (by rw [eW]; exact hcomp) (by rw [en]; exact hτr) ?_ ?_ ?_ hc hc' hsum
  · rw [en]
    exact fun l hl => by simpa using hrpos l hl
  · rw [en]
    intro i hi l hl
    rw [ZMod.isUnit_iff_coprime, one_mul]
    exact (Nat.Prime.coprime_iff_not_dvd (hstep i hi).1).2 (hr.havoid i hi l hl)
  · rw [en]
    intro i _ l _ x hx hne
    exact absurd (by rw [hdz x hx]; simp) hne
  · rw [en]
    intro l hl
    rw [one_mul]
    exact le_trans (by omega) (hr.hstep l hl).1
  · rw [en]
    intro l hl u hu
    rw [Finset.mem_singleton] at hu
    subst hu
    exact ⟨le_rfl, by have := hrpos l hl; push_cast; omega⟩
  · exact fun _ _ => by simp
  · intro μ ν av bv hav hμ hbv hν
    have q := s.mem_marks.1 hμ
    have q' := r.mem_marks.1 hν
    have hi : μ.1.1 < n := en ▸ q.1
    have hl : ν.1.1 < n := hrn ▸ q'.1
    refine below_arith s.U₂ s.Aq r.Aq (64 * p * P * Q) s.h W s.X0 r.X0 av μ.2.1 (s.step μ.1.1)
      μ.2.2.1 (s.shift μ.1.1 μ.2.1) (r.step ν.1.1) ν.2.2.1 (r.shift ν.1.1 ν.2.1)
      (le_of_eq (by rw [hsL.hU, eP]; ring)) s.hAq_le ?_ ?_
      (by omega) (eW ▸ hav) q.2.2.1.2 (hstep _ hi).2.2 q.2.2.2.1 ?_ (hr.hstep _ hl).2
      q'.2.2.2.1 ?_
    · have := r.hAq_ge
      rwa [hh, ← hUeq] at this
    · rw [hrX]
      refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.div_mul_le_self _ (32 * p * (4 * Q * P)))
      have e : 32 * p * (4 * Q * P) = 64 * p * P * Q * 2 := by ring
      omega
    · rw [← sq]
      exact hs.hshift _ hi _
    · rw [← sq]
      exact hr.hshift _ hl _
  · rw [en]
    intro i hi l hl k hk k' hk' hne hobs
    exact hτsep i hi l hl k hk k' hk' hne hobs
  · rw [en]
    intro i hi l hl k hk z
    exact off1 i hi l hl k hk z
  · rw [en]
    intro l hl σ hσ i hi w x z
    obtain rfl : σ = 0 := by
      have := hr.lay.hS
      omega
    exact hr.younger l (hrn ▸ hl) (cls n j + i) (by omega) (by omega) w x z

/-- **The same boundary after the exchange of the positions `1` and `3`**: the stage `s` before the
older stage `r` and `r` itself, both with the active plane at position `3` (`LineStart` is the
exchange of a `LineClass` stage). -/
theorem LineTarget.crs_inj_swap {p P M Z Q : ℕ} {d dQ : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact P.Prime]
    [Fact Q.Prime] {W : ℕ} {ε : ℝ} {n K j : ℕ} (hp3 : 3 ≤ p) (h3n : 3 * n ≤ p)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hdetQ : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    {s r : Stage} (hs : LineClass p P M Z Q d dQ W ε n K j s)
    (ho : OlderData d W n j r.step s)
    (hr : LineTarget p P M Z Q d dQ n (cls n (j + 1)) (cls n j) s.step r)
    (hrW : r.W = W) (hrn : r.n = n) (hh : r.h = s.h + W) (hgap : 4 * s.X0 < r.X0) :
    ∀ (μ μ' : (s.swapPlane hs.lay.hT hs.lay.hjL hs.lay.hjA hs.lay.hjS).Mk)
      (ν ν' : (r.swapPlane hr.lay.hT hr.lay.hjL hr.lay.hjA hr.lay.hjS).Mk),
      Stage.Crs (s.swapPlane hs.lay.hT hs.lay.hjL hs.lay.hjA hs.lay.hjS)
        (r.swapPlane hr.lay.hT hr.lay.hjL hr.lay.hjA hr.lay.hjS) μ ν →
      Stage.Crs (s.swapPlane hs.lay.hT hs.lay.hjL hs.lay.hjA hs.lay.hjS)
        (r.swapPlane hr.lay.hT hr.lay.hjL hr.lay.hjA hr.lay.hjS) μ' ν' →
      (s.swapPlane hs.lay.hT hs.lay.hjL hs.lay.hjA hs.lay.hjS).val μ +
        (r.swapPlane hr.lay.hT hr.lay.hjL hr.lay.hjA hr.lay.hjS).val ν =
      (s.swapPlane hs.lay.hT hs.lay.hjL hs.lay.hjA hs.lay.hjS).val μ' +
        (r.swapPlane hr.lay.hT hr.lay.hjL hr.lay.hjA hr.lay.hjS).val ν' → μ = μ' ∧ ν = ν' :=
  Stage.crs_inj_swapPlane s r hs.lay.hT hs.lay.hjL hs.lay.hjA hs.lay.hjS hr.lay.hT hr.lay.hjL
    hr.lay.hjA hr.lay.hjS (by rw [hr.lay.hU, hs.lay.hU]) (by rw [hr.lay.hrad, hs.lay.hrad])
    fun μ μ' ν ν' hc hc' hsum =>
      LineTarget.crs_inj hp3 h3n hdet hdetQ hs ho hr hrW hrn hh hgap hc hc' hsum

end CillerueloQuasiSidon
