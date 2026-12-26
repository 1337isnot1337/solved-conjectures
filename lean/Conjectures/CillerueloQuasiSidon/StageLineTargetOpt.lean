import Conjectures.CillerueloQuasiSidon.StageLineInsOpt
import Conjectures.CillerueloQuasiSidon.StageChangeOptAux
import Conjectures.CillerueloQuasiSidon.StageLineReadyOpt
import Conjectures.CillerueloQuasiSidon.StageLineTargetBoundary
import Conjectures.CillerueloQuasiSidon.StageSwapFive
import Mathlib.Tactic

/-!
# The boundary into the older stage of the insertion of a line, with options

`LineTargetOpt.crs_inj`: the stage `s` before the older stage `r` of `exists_line_insertion_opt`
(a `LineClassOpt` stage of the class `j`, with `OlderData` for the steps of `r`) and `r` (a
`LineTargetOpt` of the classes `j + 1` and `j`, whose steps are not divisible by the steps of `s`):
the sum of the values is injective on the retained pairs. `LineTargetOpt.crs_inj_swap` is the same
after the exchange of the positions `1` and `3` of both stages.
-/

open Finset

namespace CillerueloQuasiSidon

lemma LineTargetOpt.layout {p κ P M Z Q : ℕ} [Fact Q.Prime] {d dQ : ℕ → ℤ × ℤ} {n q Rd R k : ℕ}
    [Fact q.Prime] {lam : ZMod q} {A : ℕ → ℕ} {c c₂ : ℕ} {cc : ℕ → ℕ} {r : Stage}
    [Fact p.Prime] [Fact P.Prime]
    (hr : LineTargetOpt p κ P M Z Q d dQ n q Rd R k lam A c c₂ cc r) :
    OptLineLayout p P M d c Q (Stage.planeDigit Q dQ) q Rd lam k R A r := by
  obtain ⟨sb, u, shift, lay, opt, step, shift', h1, h2, h3, hreq⟩ := hr.base
  rw [hreq]
  exact (Stage.OptLineLayout.of_optData lay opt).restep step shift' h1 h2 h3

set_option maxHeartbeats 8000000 in
open scoped Classical in
theorem LineTargetOpt.crs_inj {p κ R M Z L : ℕ} {d dL : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact R.Prime]
    [Fact L.Prime] {W : ℕ} {ε : ℝ} {n K j q Rd Rc k : ℕ} [Fact q.Prime] {lam : ZMod q}
    (hlam : lam ≠ 0) (hk : 0 < k) (Aa Ab : ℕ → ℕ)
    (hAc : ∀ r < k, 0 < Aa r ∧ Aa r < q) (hAc' : ∀ r < k, 0 < Ab r ∧ Ab r < q) (hRq : Rc ≤ q)
    (hAco : ∀ r < k, ∀ r' < k, Nat.Coprime (Aa r) (Ab r'))
    (hAaR : ∀ r < k, Rc ≤ Aa r) (hAbR : ∀ r < k, Rc ≤ Ab r)
    (hAq : ∀ r < k, ∀ r' < k, (Aa r + Ab r') * Rc < q)
    (hDD : 64 * (16 * p ^ 2 * R ^ 2 * (4 * L ^ 2) * Rd) ≤
      (128 * κ * n * R * L * Rc) * (128 * κ * n * R * L * Rc))
    (hp3 : 3 ≤ p) (h3n : 3 * n ≤ p)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ R d i) (dirZ R d j) ≠ 0)
    (hdetL : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ L dL i) (dirZ L dL j) ≠ 0)
    {vs s r : Stage} (hs : LineClassOpt p κ R M Z L d dL W ε n K j q Rd Rc k lam Aa vs s)
    (ho : OlderData d W n j r.step s)
    (hr : LineTargetOpt p κ R M Z L d dL n q Rd Rc k lam Ab (cls n (j + 1)) (cls n j) s.step r)
    (hrW : r.W = W) (hrn : r.n = n) (hh : r.h = s.h + W) (hgap : 4 * s.X0 < r.X0)
    {μ μ' : s.Mk} {ν ν' : r.Mk} (hc : Stage.Crs s r μ ν) (hc' : Stage.Crs s r μ' ν')
    (hsum : s.val μ + r.val ν = s.val μ' + r.val ν') : μ = μ' ∧ ν = ν' := by
  obtain ⟨m, wordE, idxE, levE, τ, hlev, hidx, hdist, hcomp, hτr, hτsep, off1⟩ := ho
  obtain ⟨shs, hos⟩ := hs.opt
  have hsL := Stage.OptLineLayout.of_optData hs.lay hos
  have hrL := hr.layout
  have eP : s.P = R := hsL.hP
  have eM : s.M = M := hsL.hM
  have eW : s.W = W := hs.hW
  have en : s.n = n := hs.hn
  have : Fact s.P.Prime := ⟨s.hP⟩
  have tr : ∀ (a b : ℕ), a = R → b = M → ∀ (c : ℕ) (w : Stage) (A : ℕ → ℕ),
      OptLineLayout p R M d c L (Stage.planeDigit L dL) q Rd lam k Rc A w →
      OptLineLayout p a b d c L (Stage.planeDigit L dL) q Rd lam k Rc A w := by
    intro a b ea eb c w A hw
    subst ea eb
    exact hw
  have hdet' : ∀ (q : ℕ) [Fact q.Prime], q = R → ∀ i < p, ∀ j < p, i ≠ j →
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
  have hsL' := tr _ _ eP eM _ s Aa hsL
  have hrL' := tr _ _ eP eM _ r Ab hrL
  have hUeq : s.U₂ = r.U₂ := by rw [hsL.hU, hrL.hU]
  have hstep := hs.hstepP
  set D := 128 * κ * n * R * L * Rc with hDdef
  have hrX : r.X0 = 2 ^ (s.h + W) / D := by rw [hr.hX, hh]
  have hD : 0 < D := by
    have := (Fact.out : R.Prime).pos
    have := (Fact.out : L.Prime).pos
    have := (Fact.out : p.Prime).pos
    have := (Fact.out : q.Prime).pos
    have := hsL.hRd
    have : 0 < Rd := by omega
    have hU0 : 0 < 16 * p ^ 2 * R ^ 2 * (4 * L ^ 2) * Rd := by positivity
    by_contra h0
    have e : D = 0 := by omega
    rw [e] at hDD
    omega
  have hrpos : ∀ l < n, 0 < r.step l := fun l hl => by
    have := (hr.hstep l hl).1
    omega
  have hdz : ∀ u ∈ diffSet (diffSet ({0} : Finset ℤ)), u = 0 := by
    intro u hu
    rw [diffSet_singleton_zero, diffSet_singleton_zero] at hu
    simpa using hu
  have hhs : s.W ≤ r.W := by rw [hrW, eW]
  refine Stage.crs_inj_of s r p (cls n j) (cls n (j + 1)) hp3 d 1 (fun _ => 0) (fun _ => {0})
    (lineOptRad p s.P Rd L) 5 (Stage.lineOth s) (Stage.lineOth r)
    (hsL'.older hlam hk hAc hRq) (hrL'.younger hlam hk hAc' hRq hUeq.symm)
    (fun μ μ' ν ν' hμ hμ' hν hν' e1 e2 hsum' =>
      OptLineLayout.hdec hsL' hrL' hlam hk hAco hAaR hAbR hAq (by rw [hrn, en])
        (by rw [en]; exact hclp j) (by rw [en]; exact hclp _)
        (fun i hi j hj hij x hx y' hy x' hx' z hz e =>
          Stage.planeDigit_add_decode hdetL hi hj hij hx hy hx' hz e)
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
    have q' := s.mem_marks.1 hμ
    have q'' := r.mem_marks.1 hν
    have hi : μ.1.1 < n := en ▸ q'.1
    have hl : ν.1.1 < n := hrn ▸ q''.1
    refine below_arith s.U₂ s.Aq r.Aq D s.h W s.X0 r.X0 av μ.2.1 (s.step μ.1.1)
      μ.2.2.1 (s.shift μ.1.1 μ.2.1) (r.step ν.1.1) ν.2.2.1 (r.shift ν.1.1 ν.2.1)
      ?_ s.hAq_le ?_ ?_
      (by omega) (eW ▸ hav) q'.2.2.1.2 (hstep _ hi).2.2 q'.2.2.2.1 ?_ (hr.hstep _ hl).2
      q''.2.2.2.1 ?_
    · rw [hsL.hU]; exact hDD
    · have := r.hAq_ge
      rwa [hh, ← hUeq] at this
    · rw [hrX]
      exact Nat.div_mul_le_self _ _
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
      have := hrL.hS
      omega
    exact hr.younger l (hrn ▸ hl) (cls n j + i) (by omega) (by omega) w x z


set_option maxHeartbeats 8000000 in
open scoped Classical in
theorem LineTargetOpt.crs_inj_swap {p κ R M Z L : ℕ} {d dL : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact R.Prime]
    [Fact L.Prime] {W : ℕ} {ε : ℝ} {n K j q Rd Rc k : ℕ} [Fact q.Prime] {lam : ZMod q}
    (hlam : lam ≠ 0) (hk : 0 < k) (Aa Ab : ℕ → ℕ)
    (hAc : ∀ r < k, 0 < Aa r ∧ Aa r < q) (hAc' : ∀ r < k, 0 < Ab r ∧ Ab r < q) (hRq : Rc ≤ q)
    (hAco : ∀ r < k, ∀ r' < k, Nat.Coprime (Aa r) (Ab r'))
    (hAaR : ∀ r < k, Rc ≤ Aa r) (hAbR : ∀ r < k, Rc ≤ Ab r)
    (hAq : ∀ r < k, ∀ r' < k, (Aa r + Ab r') * Rc < q)
    (hDD : 64 * (16 * p ^ 2 * R ^ 2 * (4 * L ^ 2) * Rd) ≤
      (128 * κ * n * R * L * Rc) * (128 * κ * n * R * L * Rc))
    (hp3 : 3 ≤ p) (h3n : 3 * n ≤ p)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ R d i) (dirZ R d j) ≠ 0)
    (hdetL : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ L dL i) (dirZ L dL j) ≠ 0)
    {vs s r : Stage} (hs : LineClassOpt p κ R M Z L d dL W ε n K j q Rd Rc k lam Aa vs s)
    (ho : OlderData d W n j r.step s)
    (hr : LineTargetOpt p κ R M Z L d dL n q Rd Rc k lam Ab (cls n (j + 1)) (cls n j) s.step r)
    (hrW : r.W = W) (hrn : r.n = n) (hh : r.h = s.h + W) (hgap : 4 * s.X0 < r.X0)
    (hsT : s.T = 5) (hsL : s.jL = 0) (hsA : s.jA = 1) (hsS : s.jS = 4)
    (hrT : r.T = 5) (hrL : r.jL = 0) (hrA : r.jA = 1) (hrS : r.jS = 4) :
    ∀ (μ μ' : (s.swapPlane5 hsT hsL hsA hsS).Mk) (ν ν' : (r.swapPlane5 hrT hrL hrA hrS).Mk),
      Stage.Crs (s.swapPlane5 hsT hsL hsA hsS) (r.swapPlane5 hrT hrL hrA hrS) μ ν →
      Stage.Crs (s.swapPlane5 hsT hsL hsA hsS) (r.swapPlane5 hrT hrL hrA hrS) μ' ν' →
      (s.swapPlane5 hsT hsL hsA hsS).val μ + (r.swapPlane5 hrT hrL hrA hrS).val ν =
        (s.swapPlane5 hsT hsL hsA hsS).val μ' + (r.swapPlane5 hrT hrL hrA hrS).val ν' →
      μ = μ' ∧ ν = ν' := by
  obtain ⟨shs, hos⟩ := hs.opt
  have hsL' := Stage.OptLineLayout.of_optData hs.lay hos
  have hrL' := hr.layout
  exact Stage.crs_inj_swapPlane5 s r hsT hsL hsA hsS hrT hrL hrA hrS
    (by rw [hrL'.hU, hsL'.hU]) (by rw [hrL'.hrad, hsL'.hrad])
    fun μ μ' ν ν' hc hc' hsum =>
      LineTargetOpt.crs_inj hlam hk Aa Ab hAc hAc' hRq hAco hAaR hAbR hAq hDD hp3 h3n hdet hdetL hs
        ho hr hrW hrn hh hgap hc hc' hsum


end CillerueloQuasiSidon
