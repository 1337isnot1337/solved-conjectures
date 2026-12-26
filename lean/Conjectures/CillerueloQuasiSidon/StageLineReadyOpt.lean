import Conjectures.CillerueloQuasiSidon.StageLineReady
import Conjectures.CillerueloQuasiSidon.StageSecOptBase
import Conjectures.CillerueloQuasiSidon.StageSwitchFive
import Conjectures.CillerueloQuasiSidon.StageOptConst
import Mathlib.Tactic

/-!
# Waiting stages with a line of a second plane and an options position `2`

`exists_optify_line`: the `Stage.optify` of a stage with a line position (`ExtraLayout`) exists at
every large level; `LineClassOpt`, `LineReadyOpt` are `LineClass`, `LineReady` for the optified
stages, and `LineReadyOpt.crs_inj` is the boundary of two of them.
-/

open Finset

namespace CillerueloQuasiSidon

lemma ExtraLayout.prod_b {p P M c L : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ} {v : Stage}
    (hv : ExtraLayout p P M d c L dig v) : ∏ k ∈ range v.T, v.b k = L := by
  rw [hv.hT]
  simp [hv.hb]

/-- **The options position on a stage with a line.** -/
theorem exists_optify_line {p P M c L : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ} {v : Stage}
    (hv : ExtraLayout p P M d c L dig v) (_hn : 2 ≤ v.n) (hP : 0 < P) (hLpos : 0 < L) (q Rd : ℕ)
    [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (Rc k : ℕ) (hk : 0 < k) (hRpos : 0 < Rc)
    (hR : Rc ≤ q) (hRd : 2 * q ≤ Rd) (A : ℕ → ℕ) (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, Rc ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * Rc < q)
    (hp : 0 < p) (a : ℕ) (hap : 46 * p ≤ a * v.n) (N₀ : ℕ)
    (hN₀ : ∀ N, N₀ ≤ N → v.n ≤ ((Ioc N (4 * N)).filter Nat.Prime).card)
    (hX0 : v.X0 = 2 ^ v.h / (128 * p * P * L))
    (hbig : 128 * a * v.n * 1 * P * (L * Rc) * (N₀ + 1) ≤ 2 ^ v.h)
    (hRd16 : Rd ≤ 512 * Rc ^ 2)
    (shift : ℕ → ℕ → ℕ)
    (hshift : ∀ i w, shift i w ≤ (2 ^ v.h / (128 * a * v.n * P * L * Rc)) ^ 2) :
    ∃ u, Stage.OptData v q Rd lam Rc k A (128 * a) shift u := by
  have hapos : 0 < a := opt_a_pos hp hap
  have hprod := hv.prod_b
  have hS := hv.hS
  have hPv := hv.hP
  have hDle : 128 * p * P * L ≤ 128 * a * v.n * v.S * v.P * ((∏ k ∈ range v.T, v.b k) * Rc) := by
    rw [hprod, hS, hPv]
    have : 1 ≤ Rc := hRpos
    calc 128 * p * P * L ≤ 128 * (a * v.n) * P * L := by
          have : p ≤ a * v.n := by omega
          gcongr
      _ ≤ 128 * (a * v.n) * P * L * Rc := Nat.le_mul_of_pos_right _ hRpos
      _ = _ := by ring
  obtain ⟨cX, cX0, cpr⟩ := auto_conds v (128 * a) Rc N₀ (128 * p * P * L) (by positivity) hDle
    hX0 (by rw [hprod, hS, hPv]; simpa using hbig) hN₀
  have hrad1 : v.rad v.jS = 1 := by rw [hv.hjS, hv.hrad]; simp [lineRad, simpleRad]
  have hautoX : Stage.autoX v (128 * a) Rc = 2 ^ v.h / (128 * a * v.n * P * L * Rc) := by
    unfold Stage.autoX
    rw [hprod, hS, hPv]
    congr 1
    ring
  have hU' : 10 * (v.U₂ * Rd) ≤
      (128 * a * v.n * v.S * v.P * ((∏ k ∈ range v.T, v.b k) * Rc)) ^ 2 := by
    rw [hv.hU, hprod, hS, hPv]
    have e1 : 10 * (16 * p ^ 2 * P ^ 2 * (4 * L ^ 2) * Rd) =
        640 * (P ^ 2 * L ^ 2) * (p ^ 2 * Rd) := by ring
    have e2 : (128 * a * v.n * 1 * P * (L * Rc)) ^ 2 =
        16384 * (P ^ 2 * L ^ 2) * (a * v.n * Rc) ^ 2 := by ring
    have := opt_pq_le p a v.n Rd Rc hap hRd16
    rw [e1, e2]
    nlinarith [Nat.zero_le (P ^ 2 * L ^ 2)]
  exact Stage.optData_of_optify v hrad1 hv.hjS q Rd lam hlam Rc k hk hRpos hR hRd A hco hAR hAq
    (128 * a) (by omega) cX hU' cX0 (by simpa using cpr) shift (by rw [hautoX]; exact hshift)

/-- A stage of the generation in the plane `𝔽_R^2` which carries an inactive line of the plane
`𝔽_L^2` and an options position `2`: the `Stage.optify` `u` of a stage `v` with a line position,
with labels in the class `cls n j`. -/
structure LineClassOpt (p a R M Z L : ℕ) [Fact L.Prime] (d dL : ℕ → ℤ × ℤ) (W : ℕ) (ε : ℝ)
    (n K j q Rd Rc k : ℕ) [Fact q.Prime] (lam : ZMod q) (A : ℕ → ℕ) (v u : Stage) : Prop where
  lay : ExtraLayout p R M d (cls n j) L (Stage.planeDigit L dL) v
  opt : ∃ shift, Stage.OptData v q Rd lam Rc k A (128 * a) shift u
  hW : u.W = W
  hn : u.n = n
  hCv : u.Cv = 2 * ((128 * a : ℕ) : ℝ)
  hfrac : u.frac = 1 / n + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n
  hZ : u.Z = Z
  hX : u.X0 = 2 ^ u.h / (128 * a * n * R * L * Rc)
  hstep : u.step = stepFun n u.X0
  hstepP : ∀ i < n, (u.step i).Prime ∧ u.X0 < u.step i ∧ u.step i ≤ 4 * u.X0
  hshift : ∀ i < n, ∀ w, u.shift i w ≤ u.X0 ^ 2
  hAq : u.Aq = 4 ^ u.h / (16 * p ^ 2 * R ^ 2 * (4 * L ^ 2) * Rd) + 1
  younger : ∀ i < n, ∀ l, cls n (j + 2) ≤ l → l < cls n (j + 2) + n → ∀ w x (z : Fin u.Z),
    Near (((crd (dirZ u.P d l) (u.dir i) (u.off i 0 w x z)).1.val : ℝ) / u.P) u.ρ ∧
    Near (((crd (dirZ u.P d l) (u.dir i) (u.off i 0 w x z)).2.val : ℝ) / u.P -
      ((z.val : ℕ) : ℝ) / u.M) u.ρ

/-- A `LineClassOpt` stage which can be continued by unchanged stages. -/
structure LineReadyOpt (p a R M Z L : ℕ) [Fact L.Prime] (d dL : ℕ → ℤ × ℤ) (W : ℕ) (ε : ℝ)
    (n K j q Rd Rc k : ℕ) [Fact q.Prime] (lam : ZMod q) (A : ℕ → ℕ) (v u : Stage) : Prop
    extends LineClassOpt p a R M Z L d dL W ε n K j q Rd Rc k lam A v u where
  older : OlderData d W n j (stepFun n (2 ^ (u.h + W) / (128 * a * n * R * L * Rc))) u
  gap : 4 * u.X0 < 2 ^ (u.h + W) / (128 * a * n * R * L * Rc)

/-- **The boundary of two line stages with options positions**: the sum is injective on the
retained pairs. The two stages use the disjoint, pairwise coprime option steps `Aa`, `Ab`. -/
theorem LineReadyOpt.crs_inj {p a R M Z L : ℕ} {d dL : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact R.Prime]
    [Fact L.Prime] {W : ℕ} {ε : ℝ} {n K j q Rd Rc k : ℕ} [Fact q.Prime] {lam : ZMod q}
    (hlam : lam ≠ 0) (hk : 0 < k) (Aa Ab : ℕ → ℕ)
    (hAc : ∀ r < k, 0 < Aa r ∧ Aa r < q) (hAc' : ∀ r < k, 0 < Ab r ∧ Ab r < q) (hRq : Rc ≤ q)
    (hAco : ∀ r < k, ∀ r' < k, Nat.Coprime (Aa r) (Ab r'))
    (hAaR : ∀ r < k, Rc ≤ Aa r) (hAbR : ∀ r < k, Rc ≤ Ab r)
    (hAq : ∀ r < k, ∀ r' < k, (Aa r + Ab r') * Rc < q)
    (hap : 46 * p ≤ a * n) (hRd16 : Rd ≤ 512 * Rc ^ 2) (hn2 : 2 ≤ n)
    (hp3 : 3 ≤ p) (h3n : 3 * n ≤ p)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ R d i) (dirZ R d j) ≠ 0)
    (hdetL : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ L dL i) (dirZ L dL j) ≠ 0)
    {vs vt s t : Stage} (hs : LineReadyOpt p a R M Z L d dL W ε n K j q Rd Rc k lam Aa vs s)
    (ht : LineClassOpt p a R M Z L d dL W ε n K (j + 1) q Rd Rc k lam Ab vt t) (hh : t.h = s.h + W)
    {μ μ' : s.Mk} {ν ν' : t.Mk} (hc : Stage.Crs s t μ ν) (hc' : Stage.Crs s t μ' ν')
    (hsum : s.val μ + t.val ν = s.val μ' + t.val ν') : μ = μ' ∧ ν = ν' := by
  classical
  obtain ⟨m, wordE, idxE, levE, τ, hlev, hidx, hdist, hcomp, hτr, hτsep, off1⟩ := hs.older
  have hgap := hs.gap
  obtain ⟨shs, hos⟩ := hs.opt
  obtain ⟨sht, hot⟩ := ht.opt
  have hsL := Stage.OptLineLayout.of_optData hs.lay hos
  have hRd := hos.hRd
  have htL := Stage.OptLineLayout.of_optData ht.lay hot
  have eP : s.P = R := hsL.hP
  have eM : s.M = M := hsL.hM
  have eW : s.W = W := hs.hW
  have en : s.n = n := hs.hn
  have tn : t.n = n := ht.hn
  have : Fact s.P.Prime := ⟨s.hP⟩
  have tr : ∀ (a b : ℕ), a = R → b = M → ∀ (c : ℕ) (w : Stage),
      OptLineLayout p R M d c L (Stage.planeDigit L dL) q Rd lam k Rc Aa w →
      OptLineLayout p a b d c L (Stage.planeDigit L dL) q Rd lam k Rc Aa w := by
    intro a b ea eb c w hw
    subst ea eb
    exact hw
  have tr' : ∀ (a b : ℕ), a = R → b = M → ∀ (c : ℕ) (w : Stage),
      OptLineLayout p R M d c L (Stage.planeDigit L dL) q Rd lam k Rc Ab w →
      OptLineLayout p a b d c L (Stage.planeDigit L dL) q Rd lam k Rc Ab w := by
    intro a b ea eb c w hw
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
  have hcl3 : cls n (j + 1 + 2) = cls n j := by
    unfold cls
    rw [show j + 1 + 2 = j + 3 by ring, Nat.add_mod_right]
  have hcld : Disjoint (Set.Ico (cls n j) (cls n j + n))
      (Set.Ico (cls n (j + 1)) (cls n (j + 1) + n)) :=
    disjoint_Ico_class (by omega)
  set D := 128 * a * n * R * L * Rc with hDdef
  have hDpos : 0 < D := by
    have := (Fact.out : R.Prime).pos
    have := (Fact.out : L.Prime).pos
    have : 0 < a := opt_a_pos (Fact.out : p.Prime).pos hap
    have : 0 < n := by omega
    have : 0 < Rc := by
      rcases Nat.eq_zero_or_pos Rc with e | e
      · exfalso
        have hq := (Fact.out : q.Prime).pos
        rw [e] at hRd16
        simp at hRd16
        omega
      · exact e
    positivity
  have tX : t.X0 = 2 ^ (s.h + W) / D := by rw [ht.hX, hh]
  have hUs : s.U₂ = 16 * p ^ 2 * R ^ 2 * (4 * L ^ 2) * Rd := by
    exact hsL.hU
  refine crs_inj_extra_opt s t p (cls n j) (cls n (j + 1)) L q Rd k Rc hp3 d
    (Stage.planeDigit L dL) lam hlam hk Aa Ab hAc hAc' hRq hAco hAaR hAbR hAq
    (tr _ _ eP eM _ s hsL) (tr' _ _ eP eM _ t htL)
    (fun i hi j hj hij x hx y' hy x' hx' z hz e =>
      Stage.planeDigit_add_decode hdetL hi hj hij hx hy hx' hz e)
    (by rw [ht.hW, eW]) (by rw [tn, en]) (by rw [hh, eW]) (by rw [en]; exact hclp j)
    (by rw [en]; exact hclp _) (by rw [en]; exact hcld) (hdet' _ eP)
    D t.X0 ?_ ?_ (by rw [tX]; exact hgap) ?_ ?_ ?_ ?_ le_rfl
    m wordE idxE levE τ (by rw [eW]; exact hlev) hidx hdist (by rw [eW]; exact hcomp)
    (by rw [en]; exact hτr) ?_ ?_ ?_ hc hc' hsum
  · rw [hUs]
    have e1 : 64 * (16 * p ^ 2 * R ^ 2 * (4 * L ^ 2) * Rd) =
        4096 * (R ^ 2 * L ^ 2) * (p ^ 2 * Rd) := by ring
    have e2 : D * D = 16384 * (R ^ 2 * L ^ 2) * (a * n * Rc) ^ 2 := by
      rw [hDdef]; ring
    have := opt_pq_le p a n Rd Rc hap hRd16
    rw [e1, e2]
    nlinarith [Nat.zero_le (R ^ 2 * L ^ 2)]
  · rw [tX, eW]
    exact Nat.div_mul_le_self _ _
  · rw [en]
    exact fun i hi => ⟨(hs.hstepP i hi).1.pos, (hs.hstepP i hi).2.2⟩
  · rw [en]
    exact ht.hstepP
  · rw [en]
    exact hs.hshift
  · rw [en]
    exact fun i hi => ht.hshift i hi
  · rw [en, ht.hstep, tX]
    exact hτsep
  · rw [en]
    exact off1
  · rw [tn, en]
    intro l hl i hi w x z
    exact ht.younger l hl (cls n j + i) (by rw [hcl3]; omega) (by rw [hcl3]; omega) w x z

end CillerueloQuasiSidon
