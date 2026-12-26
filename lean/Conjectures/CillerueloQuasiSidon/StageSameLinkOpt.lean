import Conjectures.CillerueloQuasiSidon.StageSameOpt
import Conjectures.CillerueloQuasiSidon.OptionPairs
import Conjectures.CillerueloQuasiSidon.StageLeaveStage
import Conjectures.CillerueloQuasiSidon.StageSchedule
import Conjectures.CillerueloQuasiSidon.BoundaryArith
import Mathlib.Tactic

/-!
# A boundary between two stages of the layout after the stage with two labels

`same_link`: two stages `a`, `b` of `LeaveLayout` at levels `h` and `h + W`, with disjoint label
ranges `ca`, `cb` and slope ranges `m0a`, `m0b`, steps the primes in `(Y, 4Y]` and
`(X1, 4 X1]`, boundary data as in `exists_boundary_data_two`, the offsets of `a` towards the
labels of `b` and those of `b` from the labels of `a`, form a boundary of every quality
(`Stage.Step`), by `Stage.crs_inj_same`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The radices of `swapRad` with an options position of radix `Rd` at position `2`. -/
def optSwapRad (p P Q L Rd : ℕ) (k : ℕ) : ℕ := if k = 2 then Rd else swapRad p P Q L k

/-- The layout of the stage after the stage with two labels, with an options position `2` of
radix `2 q`, `R'` choices and the option of label `j` of the step `A (j % k)`; the secondary label
position is the trivial position `5`. -/
structure LeaveLayoutOpt (p P M : ℕ) (d : ℕ → ℤ × ℤ) (m0 cu Q L : ℕ) (dQ : ℕ → ℤ × ℤ)
    [Fact Q.Prime] (q Rd : ℕ) (lam : ZMod q) (k R' : ℕ) (A : ℕ → ℕ) (u : Stage) : Prop where
  hP : u.P = P
  hM : u.M = M
  hT : u.T = 6
  hS : u.S = 1
  hU : u.U₂ = 16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd
  hrad : u.rad = optSwapRad p P Q L Rd
  hdir : ∀ j, u.dir j = dirZ u.P d (cu + j)
  hlab : ∀ j, u.labDig j = ptPack L (labelPt (((cu + j : ℕ)) : ZMod L))
  hjL : u.jL = 4
  hjA : u.jA = 3
  hjS : u.jS = 5
  hb0 : u.b 0 = p
  hb3 : u.b 1 = Q
  hbD : u.b 2 = R'
  hb : ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → u.b k = 1
  hdg0 : ∀ j x, u.dg 0 j x = Stage.lineDigit p (m0 + j) x
  hdg3 : ∀ j y, u.dg 1 j y = Stage.planeDigit Q dQ (cu + j) y
  hdgD : ∀ j x, u.dg 2 j x = optDigit q lam (A (j % k)) x
  hρ : u.ρ = stageDelta / (2 * M * 2 ^ u.W)
  hRd : 2 * q ≤ Rd

set_option maxHeartbeats 8000000 in
theorem same_link_opt (e : ℕ) (a b : Stage) (p P M Q L n₃ ca cb m0a m0b Nd W h Y X1 D m q Rd k R' : ℕ)
    [Fact p.Prime] [Fact q.Prime] [Fact Q.Prime] [Fact L.Prime] [Fact P.Prime] (d dQ : ℕ → ℤ × ℤ) (lam : ZMod q) (hlam : lam ≠ 0) (Aa Ab : ℕ → ℕ) (hk : 0 < k)
    (hAco : ∀ r < k, ∀ r' < k, Nat.Coprime (Aa r) (Ab r'))
    (hAaR : ∀ r < k, R' ≤ Aa r) (hAbR : ∀ r < k, R' ≤ Ab r)
    (hAq : ∀ r < k, ∀ r' < k, (Aa r + Ab r') * R' < q)
    (hL3 : 3 ≤ L) (hn₃ : 2 ≤ n₃) (hm0 : m0a + n₃ ≤ m0b) (hmp : m0b + n₃ ≤ p)
    (hcab : ca + n₃ ≤ cb) (hcbL : cb + n₃ ≤ L) (hNd : cb + n₃ ≤ Nd)
    (hdetN : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hdetQ : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (hDD0 : 64 * (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) ≤ D * D)
    (ha : LeaveLayoutOpt p P M d m0a ca Q L dQ q Rd lam k R' Aa a)
    (hb : LeaveLayoutOpt p P M d m0b cb Q L dQ q Rd lam k R' Ab b)
    (a_h : a.h = h) (b_h : b.h = h + W) (a_W : a.W = W) (b_W : b.W = W)
    (a_n : a.n = n₃) (b_n : b.n = n₃)
    (a_X : a.X0 = Y) (b_X : b.X0 = X1)
    (hX1 : X1 = 2 ^ (h + W) / D)
    (a_step : a.step = stepFun n₃ Y) (b_step : b.step = stepFun n₃ X1)
    (a_shift : ∀ i w, a.shift i w ≤ Y ^ 2) (b_shift : ∀ i w, b.shift i w ≤ X1 ^ 2)
    (b_Aq : b.Aq = 4 ^ (h + W) / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1)
    (hcY : n₃ ≤ ((Ioc Y (4 * Y)).filter Nat.Prime).card)
    (hcX : n₃ ≤ ((Ioc X1 (4 * X1)).filter Nat.Prime).card)
    (hgap : 4 * Y < X1)
    (wordE idxE levE : ℕ → ℕ) (τ0 : ℕ → ℕ → ℕ → ℝ)
    (hlev : ∀ k < m, (W + 1) / 2 ≤ levE k ∧ levE k < W ∧ IsLevel (levE k) (wordE k))
    (hidx : ∀ k < m, idxE k < Y)
    (hdist : ∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k')
    (hcomp : ∀ l, (W + 1) / 2 ≤ l → l < W → ∀ w, IsLevel l w → ∀ x < Y,
      ∃ k < m, wordE k = w ∧ idxE k = x)
    (hτr : ∀ i < n₃, ∀ j < n₃, ∀ k < m, 1 / 4 ≤ τ0 i j k ∧ τ0 i j k ≤ 1 / 2)
    (hτsep : ∀ i < n₃, ∀ j < n₃, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ t ∈ ({0} : Finset ℤ), ∃ t' ∈ ({0} : Finset ℤ),
          obs (1 * stepFun n₃ X1 j) (stepFun n₃ Y i)
            (fun w => ((a.Aq * w : ℕ) : ℤ)) (a.shift i) (wordE k) (idxE k) t =
          obs (1 * stepFun n₃ X1 j) (stepFun n₃ Y i)
            (fun w => ((a.Aq * w : ℕ) : ℤ)) (a.shift i) (wordE k') (idxE k') t') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ0 i j k - τ0 i j k'|)
    (τA : ℕ → ℕ → ℕ → ℝ) (ordA : ℕ → ℕ → ℕ)
    (hord : ∀ k < m, ordA (wordE k) (idxE k) = k)
    (hτA : ∀ i < n₃, ∀ j < n₃, ∀ k, τA (ca + i) (cb + j) k = τ0 i j k)
    (oa : OffTo d ca cb n₃ n₃ 1 τA ordA a) (ob : OffFrom d ca n₃ n₃ 1 b) :
    Stage.Step e a b := by
  classical
  have hPa : a.P = P := ha.hP
  have hPb : b.P = P := hb.hP
  have : Fact a.P.Prime := ⟨a.hP⟩
  have hdets : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ a.P d i) (dirZ a.P d j) ≠ 0 := by
    have key : ∀ (q : ℕ) [Fact q.Prime], q = P →
        ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ q d i) (dirZ q d j) ≠ 0 := by
      intro q _ eq
      subst eq
      exact hdetN
    exact key a.P hPa
  obtain ⟨hstp, -⟩ := stepFun_spec hcY
  obtain ⟨hstv, -⟩ := stepFun_spec hcX
  have hdec3 : ∀ i < n₃, ∀ j' < b.n, ∀ x x', x < a.b 1 → x' < a.b 1 → ∀ y y', y < b.b 1 →
      y' < b.b 1 → a.dg 1 i x + b.dg 1 j' y = a.dg 1 i x' + b.dg 1 j' y' → x = x' ∧ y = y' := by
    intro i hi j' hj' x x' hx hx' y y' hy hy' hh
    rw [ha.hb3] at hx hx'
    rw [hb.hb3] at hy hy'
    simp only [ha.hdg3, hb.hdg3] at hh
    rw [b_n] at hj'
    exact Stage.planeDigit_add_decode hdetQ (i := ca + i) (j := cb + j')
      (by omega) (by omega) (by omega) hx hy hx' hy' hh
  have hdecD : ∀ i < n₃, ∀ j' < b.n, ∀ x x', x < a.b 2 → x' < a.b 2 → ∀ y y', y < b.b 2 →
      y' < b.b 2 → a.dg 2 i x + b.dg 2 j' y = a.dg 2 i x' + b.dg 2 j' y' → x = x' ∧ y = y' := by
    intro i hi j' hj' x x' hx hx' y y' hy hy' hh
    rw [ha.hbD] at hx hx'
    rw [hb.hbD] at hy hy'
    simp only [ha.hdgD, hb.hdgD] at hh
    exact option_pair_decode_coprime q hlam (hAco _ (Nat.mod_lt _ hk) _ (Nat.mod_lt _ hk))
      (hAaR _ (Nat.mod_lt _ hk)) (hAbR _ (Nat.mod_lt _ hk))
      (hAq _ (Nat.mod_lt _ hk) _ (Nat.mod_lt _ hk)) hx hx' hy hy' hh
  have hρa : a.ρ = stageDelta / (2 * a.M * 2 ^ a.W) := by rw [ha.hρ, ha.hM]
  have hρb : b.ρ = stageDelta / (2 * a.M * 2 ^ b.W) := by rw [hb.hρ, ha.hM]
  have hUab : b.U₂ = a.U₂ := by rw [hb.hU, ha.hU]
  have hDD : 64 * a.U₂ ≤ D * D := by
    rw [ha.hU]; exact hDD0
  have hBq : 4 ^ (a.h + a.W) ≤ a.U₂ * b.Aq := by
    rw [a_h, a_W, ha.hU, b_Aq]
    have hU0 : 0 < 16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd := by
      have := (Fact.out : p.Prime).pos
      have := (Fact.out : P.Prime).pos
      have := (Fact.out : Q.Prime).pos
      have := (Fact.out : q.Prime).pos
      have := ha.hRd
      have : 0 < Rd := by omega
      have : 0 < L := by omega
      positivity
    have := (div_bounds (4 ^ (h + W)) _ hU0).2
    linarith
  have hX1D : X1 * D ≤ 2 ^ (a.h + a.W) := by
    rw [a_h, a_W, hX1]; exact Nat.div_mul_le_self _ _
  have hlev' : ∀ k < m, (a.W + 1) / 2 ≤ levE k ∧ levE k < a.W ∧ IsLevel (levE k) (wordE k) := by
    rw [a_W]; exact hlev
  have hidx' : ∀ k < m, idxE k < a.X0 := by rw [a_X]; exact hidx
  have hcomp' : ∀ l, (a.W + 1) / 2 ≤ l → l < a.W → ∀ w, IsLevel l w → ∀ x < a.X0,
      ∃ k < m, wordE k = w ∧ idxE k = x := by
    rw [a_W, a_X]; exact hcomp
  have hτr' : ∀ i < n₃, ∀ j' < b.n, ∀ k < m, 1 / 4 ≤ τ0 i j' k ∧ τ0 i j' k ≤ 1 / 2 :=
    fun i hi j' hj' k hk => hτr i hi j' (by rwa [b_n] at hj') k hk
  have hτsep' : ∀ i < n₃, ∀ j' < b.n, ∀ k < m, ∀ k' < m, k ≠ k' →
      (∃ u₁ ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
        obs (1 * b.step j') (a.step i) (fun w => ((a.Aq * w : ℕ) : ℤ)) (a.shift i) (wordE k)
          (idxE k) u₁ =
        obs (1 * b.step j') (a.step i) (fun w => ((a.Aq * w : ℕ) : ℤ)) (a.shift i) (wordE k')
          (idxE k') u') →
      1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ0 i j' k - τ0 i j' k'| := by
    intro i hi j' hj' k hk k' hk' hne hobs
    rw [b_n] at hj'
    rw [b_step, a_step] at hobs
    exact hτsep i hi j' hj' k hk k' hk' hne hobs
  have hoffs' : ∀ i < n₃, ∀ σ < a.S, ∀ j' < b.n, ∀ k < m, ∀ (z : Fin a.Z),
      Near (((crd (a.dir i) (dirZ a.P d (cb + j')) (a.off i σ (wordE k) (idxE k) z)).1.val : ℝ) /
        a.P - (((z.val : ℕ) : ℝ) + τ0 i j' k) / a.M) a.ρ ∧
      Near (((crd (a.dir i) (dirZ a.P d (cb + j')) (a.off i σ (wordE k) (idxE k) z)).2.val : ℝ) /
        a.P) a.ρ := by
    intro i hi σ hσ j' hj' k hk z
    rw [b_n] at hj'
    have := oa i hi σ (by rw [ha.hS] at hσ; omega) (cb + j') (by omega) (by omega) (wordE k)
      (idxE k) z
    rw [hord k hk, hτA i hi j' hj'] at this
    exact this
  have hofft' : ∀ j' < b.n, ∀ i < n₃, ∀ w x (z : Fin b.Z),
      Near (((crd (dirZ b.P d (ca + i)) (b.dir j') (b.off j' 0 w x z)).1.val : ℝ) / b.P) b.ρ ∧
      Near (((crd (dirZ b.P d (ca + i)) (b.dir j') (b.off j' 0 w x z)).2.val : ℝ) / b.P -
        ((z.val : ℕ) : ℝ) / b.M) b.ρ := by
    intro j' hj' i hi w x z
    exact ob j' (by rwa [b_n] at hj') 0 one_pos (ca + i) (by omega) (by omega) w x z
  have hinj : ∀ (μ μ' : a.Mk) (ν ν' : b.Mk), Stage.Crs a b μ ν → Stage.Crs a b μ' ν' →
      a.val μ + b.val ν = a.val μ' + b.val ν' → μ = μ' ∧ ν = ν' := by
    intro μ μ' ν ν' hc hc' hsum
    exact Stage.crs_inj_same_opt a b p L n₃ ca cb m0a m0b Nd (fun j => j) (optSwapRad p P Q L Rd) 3 1
      (Or.inr rfl) (Or.inl rfl) (by omega)
      d hL3 (by omega) (fun j hj => ⟨by omega, by omega⟩)
      (by omega) (by omega) a_n ha.hS hb.hS
      (hPb.trans hPa.symm) (hb.hM.trans ha.hM.symm) hUab ha.hT hb.hT ha.hrad hb.hrad
      ha.hjL ha.hjA ha.hjS hb.hjL hb.hjA hb.hjS ha.hlab hb.hlab ha.hb0
      (fun k h0 h1 h2 => ha.hb k h0 h1 h2) hb.hb0 (fun k h0 h1 h2 => hb.hb k h0 h1 h2) ha.hdg0 hb.hdg0
      hdec3 hdecD ha.hdir hb.hdir hρa hρb (by rw [a_W, b_W]) (by rw [b_n]; exact hNd) hdets
      Y (by rw [a_X]) D X1 hDD hBq hX1D hgap
      (fun i hi => by
        rw [a_step]
        exact ⟨by have := (hstp i hi).2.1; omega, (hstp i hi).2.2⟩)
      (fun j' hj' => by
        rw [b_step]
        rw [b_n] at hj'
        exact hstv j' hj')
      (fun i hi w => a_shift i w)
      (fun j' hj' w => b_shift j' w) (by rw [b_X])
      m wordE idxE levE τ0 hlev' hidx' hdist hcomp' hτr' hτsep' hoffs' hofft' hc hc' hsum
  exact Stage.step_of_crs e (by rw [b_h, a_h, a_W]) (fun k _ => by rw [ha.hrad, hb.hrad]) hinj

end CillerueloQuasiSidon
