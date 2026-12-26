import Conjectures.CillerueloQuasiSidon.ConsolidationLeaveDecode
import Conjectures.CillerueloQuasiSidon.StageKeyBoundaryC
import Conjectures.CillerueloQuasiSidon.StageSameOpt
import Mathlib.Tactic

/-!
# Injectivity at the consolidation of the last stage of a generation

`Stage.consolidation_inj`: the older stage `s` has the six lower positions of the last stage of a
generation, the three lowest of radices `r₀, r₁, r₂` (in either of the two orders of the layout
and its mirror), the active plane at `3`, the principal label point of `𝔽_L²` at `4` and a trivial
position `5`. The younger stage `u` has the four lower positions of the consolidated stage:
the option at `0` of radix `r₀ r₁ r₂`, the plane at `1`, the label point of `𝔽_L²` at `2` and a
trivial position `3`. The injectivity of the sum on the retained pairs follows from
`Stage.crs_inj_key_c`, with `Stage.consolidation_dec_leave` as the decoding of the lower positions
and the choices at the positions `0, 1, 2` of `s` and `0` of `u` as the keys.

This boundary has no radix agreement of its first three positions (`Stage.Step0`), since the
three lowest positions of `s` are merged into the lowest position of `u`.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

set_option maxHeartbeats 8000000 in
/-- **Injectivity on the retained pairs of the consolidation boundary.** See the module
docstring. -/
theorem consolidation_inj (s u : Stage) (L n m cs cn Nd k q' R' r₀ r₁ r₂ : ℕ) [Fact L.Prime]
    [Fact q'.Prime] (d : ℕ → ℤ × ℤ) (hL3 : 3 ≤ L) (hk : 0 < k) (hcs : cs + n ≤ cn)
    (hcn : cn + m ≤ L) (hNd : cn + m ≤ Nd)
    (lam' : ZMod q') (o' : ℕ → ℕ) (Bs : ℕ → Finset ℤ)
    (hdec : ∀ i < k, ∀ j < k, ∀ x < R', ∀ x' < R', ∀ b ∈ Bs i, ∀ b' ∈ Bs i,
      (optDigit q' lam' (o' j) x : ℤ) + b = optDigit q' lam' (o' j) x' + b' → x = x' ∧ b = b')
    (sn : s.n = n) (un : u.n = m) (sS : s.S = 1) (uS : u.S = 1) (hPeq : u.P = s.P)
    (hMeq : u.M = s.M) (hUeq : u.U₂ = s.U₂) (sT : s.T = 6) (uT : u.T = 4)
    (sjL : s.jL = 4) (sjA : s.jA = 3) (sjS : s.jS = 5) (ujL : u.jL = 2) (ujA : u.jA = 1)
    (ujS : u.jS = 3)
    (slab : ∀ i, s.labDig i = ptPack L (labelPt (((cs + i : ℕ)) : ZMod L)))
    (ulab : ∀ i, u.labDig i = ptPack L (labelPt (((cn + i : ℕ)) : ZMod L)))
    (srad0 : s.rad 0 = r₀) (srad1 : s.rad 1 = r₁) (srad2 : s.rad 2 = r₂)
    (srad3 : s.rad 3 = 4 * s.P ^ 2) (srad4 : s.rad 4 = 4 * L ^ 2) (srad5 : s.rad 5 = 1)
    (urad0 : u.rad 0 = r₀ * r₁ * r₂) (urad1 : u.rad 1 = 4 * s.P ^ 2) (urad2 : u.rad 2 = 4 * L ^ 2)
    (urad3 : u.rad 3 = 1)
    (sb : ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → s.b k = 1) (ub : ∀ k, k ≠ 0 → u.b k = 1)
    (ub0 : u.b 0 = R')
    (hmem : ∀ i < n, ∀ c₀ < s.b 0, ∀ c₁ < s.b 1, ∀ c₂ < s.b 2,
      ((s.dg 0 i c₀ + r₀ * s.dg 1 i c₁ + r₀ * r₁ * s.dg 2 i c₂ : ℕ) : ℤ) ∈ Bs (i % k))
    (udg : ∀ i c, u.dg 0 i c = optDigit q' lam' (o' (i % k)) c)
    (sρ : s.ρ = stageDelta / (2 * s.M * 2 ^ s.W)) (hρu : u.ρ = s.ρ)
    (sdir : ∀ i, s.dir i = dirZ s.P d (cs + i)) (udir : ∀ j, u.dir j = dirZ u.P d (cn + j))
    (hdet : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ s.P d i) (dirZ s.P d j) ≠ 0)
    (D X1 : ℕ) (hDD : 64 * s.U₂ ≤ D * D) (hBq : 4 ^ (s.h + s.W) ≤ s.U₂ * u.Aq)
    (hX1 : X1 * D ≤ 2 ^ (s.h + s.W)) (hgap : 4 * s.X0 < X1) (huX : u.X0 ≤ X1)
    (hstepa : ∀ i < n, (s.step i).Prime ∧ s.step i ≤ 4 * s.X0)
    (hstepb : ∀ j < m, (u.step j).Prime ∧ X1 < u.step j ∧ u.step j ≤ 4 * X1)
    (hsh : ∀ i < n, ∀ w, s.shift i w ≤ s.X0 ^ 2)
    (hsh' : ∀ j < m, ∀ w, u.shift j w ≤ X1 ^ 2)
    (mm : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ)
    (hordk : ∀ i < mm, ordOf (wordE i) (idxE i) = i)
    (hlev : ∀ k < mm, (s.W + 1) / 2 ≤ levE k ∧ levE k < s.W ∧ IsLevel (levE k) (wordE k))
    (hidx : ∀ k < mm, idxE k < s.X0)
    (hdist : ∀ k < mm, ∀ k' < mm, wordE k = wordE k' → idxE k = idxE k' → k = k')
    (hcomp : ∀ l, (s.W + 1) / 2 ≤ l → l < s.W → ∀ w, IsLevel l w → ∀ x < s.X0,
      ∃ k < mm, wordE k = w ∧ idxE k = x)
    (hτr : ∀ i < n, ∀ j < m, ∀ k < mm, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2)
    (hτsep : ∀ i < n, ∀ j < m, ∀ k < mm, ∀ k' < mm, k ≠ k' →
        (∃ t ∈ ({0} : Finset ℤ), ∃ t' ∈ ({0} : Finset ℤ),
          obs (1 * u.step j) (s.step i) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift i) (wordE k)
            (idxE k) t =
          obs (1 * u.step j) (s.step i) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift i) (wordE k')
            (idxE k') t') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|)
    (hoffs : ∀ i < n, ∀ j < m, ∀ k < mm, ∀ (z : Fin s.Z),
      Near (((crd (s.dir i) (dirZ s.P d (cn + j)) (s.off i 0 (wordE k) (idxE k) z)).1.val : ℝ) /
        s.P - (((z.val : ℕ) : ℝ) + τ i j k) / s.M) s.ρ ∧
      Near (((crd (s.dir i) (dirZ s.P d (cn + j)) (s.off i 0 (wordE k) (idxE k) z)).2.val : ℝ) /
        s.P) s.ρ)
    (hoffu : ∀ j < m, ∀ i < n, ∀ w x (z : Fin u.Z),
      Near (((crd (dirZ u.P d (cs + i)) (u.dir j) (u.off j 0 w x z)).1.val : ℝ) / u.P) u.ρ ∧
      Near (((crd (dirZ u.P d (cs + i)) (u.dir j) (u.off j 0 w x z)).2.val : ℝ) / u.P -
        ((z.val : ℕ) : ℝ) / u.M) u.ρ)
    {μ μ' : s.Mk} {ν ν' : u.Mk} (hc : Crs s u μ ν) (hc' : Crs s u μ' ν')
    (hsum : s.val μ + u.val ν = s.val μ' + u.val ν') : μ = μ' ∧ ν = ν' := by
  classical
  have hT0s : 0 < s.T := by omega
  have hT1s : 1 < s.T := by omega
  have hT2s : 2 < s.T := by omega
  have hT0u : 0 < u.T := by omega
  have hch : ∀ (μ : s.Mk), s.Valid μ → μ.1.1 < n ∧ μ.2.2.2.2 ⟨0, hT0s⟩ < s.b 0 ∧
      μ.2.2.2.2 ⟨1, hT1s⟩ < s.b 1 ∧ μ.2.2.2.2 ⟨2, hT2s⟩ < s.b 2 := by
    rintro μ ⟨α, -, h⟩
    have := s.mem_marks.1 h
    exact ⟨sn ▸ this.1, this.2.2.2.2.2 ⟨0, hT0s⟩, this.2.2.2.2.2 ⟨1, hT1s⟩,
      this.2.2.2.2.2 ⟨2, hT2s⟩⟩
  have hd : ∀ (μ : s.Mk), s.Valid μ → s.digit μ 0 = s.dg 0 μ.1.1 (μ.2.2.2.2 ⟨0, hT0s⟩) ∧
      s.digit μ 1 = s.dg 1 μ.1.1 (μ.2.2.2.2 ⟨1, hT1s⟩) ∧
      s.digit μ 2 = s.dg 2 μ.1.1 (μ.2.2.2.2 ⟨2, hT2s⟩) := by
    intro μ _
    exact ⟨s.digit_other μ hT0s (by omega) (by omega) (by omega),
      s.digit_other μ hT1s (by omega) (by omega) (by omega),
      s.digit_other μ hT2s (by omega) (by omega) (by omega)⟩
  have hV : ∀ μ : s.Mk, s.Valid μ →
      ((s.digit μ 0 + r₀ * s.digit μ 1 + r₀ * r₁ * s.digit μ 2 : ℕ) : ℤ) ∈ Bs (μ.1.1 % k) := by
    intro μ hμ
    obtain ⟨h1, h2, h3, h4⟩ := hch μ hμ
    obtain ⟨e0, e1, e2⟩ := hd μ hμ
    rw [e0, e1, e2]
    exact hmem _ h1 _ h2 _ h3 _ h4
  have ub0' : ∀ ν : u.Mk, u.Valid ν → ν.2.2.2.2 ⟨0, hT0u⟩ < R' := by
    rintro ν ⟨α, -, h⟩
    have := (u.mem_marks.1 h).2.2.2.2.2 ⟨0, hT0u⟩
    rwa [ub0] at this
  have hinjd : ∀ (μ μ' : s.Mk), s.Valid μ → s.Valid μ' → μ.1.1 = μ'.1.1 →
      s.digit μ 0 = s.digit μ' 0 → s.digit μ 1 = s.digit μ' 1 → s.digit μ 2 = s.digit μ' 2 →
      μ.2.2.2.2 ⟨0, hT0s⟩ = μ'.2.2.2.2 ⟨0, hT0s⟩ ∧ μ.2.2.2.2 ⟨1, hT1s⟩ = μ'.2.2.2.2 ⟨1, hT1s⟩ ∧
        μ.2.2.2.2 ⟨2, hT2s⟩ = μ'.2.2.2.2 ⟨2, hT2s⟩ := by
    intro μ μ' hμ hμ' hl d0 d1 d2
    obtain ⟨a1, a2, a3, a4⟩ := hch μ hμ
    obtain ⟨b1, b2, b3, b4⟩ := hch μ' hμ'
    obtain ⟨e0, e1, e2⟩ := hd μ hμ
    obtain ⟨f0, f1, f2⟩ := hd μ' hμ'
    rw [e0, f0, ← hl] at d0
    rw [e1, f1, ← hl] at d1
    rw [e2, f2, ← hl] at d2
    exact ⟨s.hdg_inj 0 (by omega) (by omega) (by omega) (by omega) _ (by omega) _ a2 _ b2 d0,
      s.hdg_inj 1 (by omega) (by omega) (by omega) (by omega) _ (by omega) _ a3 _ b3 d1,
      s.hdg_inj 2 (by omega) (by omega) (by omega) (by omega) _ (by omega) _ a4 _ b4 d2⟩
  refine crs_inj_key_c (K := ℕ × ℕ × ℕ) s u n m cs cn Nd d hcs hNd sn un sS uS hPeq hMeq hUeq sρ
    hρu sdir udir hdet D X1 hDD hBq hX1 hgap huX hstepa hstepb hsh hsh' mm wordE idxE levE τ ordOf
    hordk hlev hidx hdist hcomp hτr hτsep hoffs hoffu
    (fun μ => (μ.2.2.2.2 ⟨0, hT0s⟩, μ.2.2.2.2 ⟨1, hT1s⟩, μ.2.2.2.2 ⟨2, hT2s⟩))
    (fun ν => (ν.2.2.2.2 ⟨0, hT0u⟩, 0, 0)) ?_ ?_ ?_ hc hc' hsum
  · intro μ μ' ν ν' hc hc' hl
    obtain ⟨v1, v2⟩ := Stage.crs_valid hc
    obtain ⟨v1', v2'⟩ := Stage.crs_valid hc'
    obtain ⟨l1, l2, hdg, hn0, hpt⟩ := Stage.consolidation_dec_leave s u L n m cs cn k q' R' r₀ r₁ r₂
      hL3 hk hcs hcn lam' o' Bs hdec sn un hPeq sT uT sjL sjA sjS ujL ujA ujS slab ulab srad0
      srad1 srad2 srad3 srad4 srad5 urad0 urad1 urad2 urad3 hV
      (fun ν hν => ub0' ν hν) udg μ μ' ν ν' hc hc' hl
    obtain ⟨c0, c1, c2⟩ := hinjd μ μ' v1 v1' l1 hdg.1 hdg.2.1 hdg.2.2
    exact ⟨l1, l2, by rw [c0, c1, c2], by rw [hn0], hpt⟩
  · intro x x' μ μ' hμ hμ' h1 hz hw hx hr hk
    have hk' := Prod.mk.inj hk
    have hk'' := Prod.mk.inj hk'.2
    refine mk_ext_triple 0 1 2 (fun k h0 h1 h2 => sb k h0 h1 h2) hμ hμ' h1 ?_ hz hw hx hr
      (fun h => hk'.1) (fun h => hk''.1) (fun h => hk''.2)
    have e1 := (s.mem_marks.1 hμ).2.1
    have e2 := (s.mem_marks.1 hμ').2.1
    omega
  · intro x x' ν ν' hν hν' h1 hz hw hx hr hk
    have hk' := Prod.mk.inj hk
    refine mk_ext_triple 0 0 0 (fun k h0 _ _ => ub k h0) hν hν' h1 ?_ hz hw hx hr
      (fun h => hk'.1) (fun h => hk'.1) (fun h => hk'.1)
    have e1 := (u.mem_marks.1 hν).2.1
    have e2 := (u.mem_marks.1 hν').2.1
    omega

end Stage

end CillerueloQuasiSidon
