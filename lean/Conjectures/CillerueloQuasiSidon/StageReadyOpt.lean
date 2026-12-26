import Conjectures.CillerueloQuasiSidon.StageCoreOpt
import Conjectures.CillerueloQuasiSidon.StageGeneration
import Conjectures.CillerueloQuasiSidon.StageSecOptBase
import Conjectures.CillerueloQuasiSidon.StageOptConst
import Mathlib.Tactic

/-!
# Ready stages with an options position `2`

`CoreClassOpt`, `ReadyStageOpt` are `ClassStage`, `ReadyStage` for the `Stage.optify` of a stage of
the layout of `exists_stage` (`LayoutCore`), with the options of radix `2 q`, `R` choices and the
option steps `A`. `exists_optify_core` is the `Stage.optify` of such a stage at a large level;
`exists_olderStageOpt` gives the stages with any shifts and older data.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

lemma OptData.hstep {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) :
    u.step = stepFun b.n (autoX b cA R) :=
  hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma OptData.hshiftEq {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) : u.shift = shift :=
  hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end Stage

lemma opt_hqR (p a n Rd R P : ℕ) (hap : 46 * p ≤ a * n) (hRd16 : Rd ≤ 512 * R ^ 2) :
    10 * (16 * p ^ 2 * P ^ 2 * Rd) ≤ (32 * a * n * P * R) ^ 2 := by
  have hpq := opt_pq_le p a n Rd R hap hRd16
  have e1 : 10 * (16 * p ^ 2 * P ^ 2 * Rd) = P ^ 2 * (160 * (p ^ 2 * Rd)) := by ring
  have e2 : (32 * a * n * P * R) ^ 2 = P ^ 2 * (1024 * (a * n * R) ^ 2) := by ring
  rw [e1, e2]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The `Stage.optify` of a stage of the layout of `exists_stage` exists at a large level, with its
steps. -/
theorem exists_optify_core {p P M c : ℕ} {d : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact P.Prime] {b : Stage}
    (hb : LayoutCore p P M d c b) (hp3 : 3 ≤ p) (q Rd : ℕ) [Fact q.Prime]
    (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k) (hRpos : 0 < R) (hR : R ≤ q) (hRd : 2 * q ≤ Rd)
    (A : ℕ → ℕ) (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (a : ℕ) (hap : 46 * p ≤ a * b.n) (hRd16 : Rd ≤ 512 * R ^ 2)
    (hX0 : b.X0 = 2 ^ b.h / (32 * p * P)) (N₀ : ℕ)
    (hN₀ : ∀ N, N₀ ≤ N → b.n ≤ ((Ioc N (4 * N)).filter Nat.Prime).card)
    (hbig : 32 * a * b.n * 1 * P * (1 * R) * (N₀ + 1) ≤ 2 ^ b.h)
    (shift : ℕ → ℕ → ℕ) (hshift : ∀ i w, shift i w ≤ (2 ^ b.h / (32 * a * b.n * P * R)) ^ 2) :
    ∃ u, Stage.OptData b q Rd lam R k A (32 * a) shift u ∧
      u.X0 = 2 ^ b.h / (32 * a * b.n * P * R) ∧
      (∀ i < b.n, (u.step i).Prime ∧ u.X0 < u.step i ∧ u.step i ≤ 4 * u.X0) := by
  have hPpos : 0 < P := (Fact.out : P.Prime).pos
  have hpos : 0 < p := by omega
  have hapos : 0 < a := opt_a_pos hpos hap
  have hprod : ∏ k ∈ range b.T, b.b k = 1 := Finset.prod_eq_one fun k _ => hb.hb k
  have hSs := hb.hS
  have hPs := hb.hP
  have hD : 32 * a * b.n * 1 * P * (1 * R) =
      32 * a * b.n * b.S * b.P * ((∏ k ∈ range b.T, b.b k) * R) := by
    rw [hprod, hSs, hPs]
  have hDle : 32 * p * P ≤ 32 * a * b.n * b.S * b.P * ((∏ k ∈ range b.T, b.b k) * R) := by
    rw [hprod, hSs, hPs]
    calc 32 * p * P ≤ 32 * (a * b.n) * P := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 32 * (a * b.n) * P * R := Nat.le_mul_of_pos_right _ hRpos
      _ = _ := by ring
  obtain ⟨cX, cX0, cpr⟩ := auto_conds b (32 * a) R N₀ (32 * p * P) (by positivity)
    (by simpa only [mul_assoc] using hDle) hX0
    (by rw [← hD]; exact hbig) hN₀
  have hrad1 : b.rad b.jS = 1 := by rw [hb.hjS, hb.hrad]; simp [simpleRad]
  have hautoX : Stage.autoX b (32 * a) R = 2 ^ b.h / (32 * a * b.n * P * R) := by
    unfold Stage.autoX
    rw [hprod, hSs, hPs]
    congr 1
    ring
  have hU' : 10 * (b.U₂ * Rd) ≤
      (32 * a * b.n * b.S * b.P * ((∏ k ∈ range b.T, b.b k) * R)) ^ 2 := by
    rw [hb.hU, hprod, hSs, hPs]
    calc _ = 10 * (16 * p ^ 2 * P ^ 2 * Rd) := by ring
      _ ≤ _ := opt_hqR p a b.n Rd R P hap hRd16
      _ = _ := by ring
  obtain ⟨u, hu⟩ := Stage.optData_of_optify b hrad1 hb.hjS q Rd lam hlam R k hk hRpos hR hRd A hco hAR hAq
    (32 * a) (by omega) cX hU' cX0 (by simpa using cpr) shift
    (by rw [hautoX]; exact hshift)
  refine ⟨u, hu, by rw [hu.hX0, hautoX], ?_⟩
  have hsp := (stepFun_spec cpr).1
  rw [hu.hX0, hu.hstep]
  exact hsp

/-- A stage of the generation in the plane `𝔽_P^2` with an options position `2`: the
`Stage.optify` `u` of a stage `b` of the layout of `exists_stage`, with labels in the class
`cls n j` and the option steps `A`. -/
structure CoreClassOpt (p a P M Z : ℕ) [Fact P.Prime] (d : ℕ → ℤ × ℤ) (W : ℕ) (ε : ℝ)
    (n j q Rd R k : ℕ) [Fact q.Prime] (lam : ZMod q) (A : ℕ → ℕ) (b u : Stage) : Prop where
  lay : LayoutCore p P M d (cls n j) b
  opt : ∃ shift, Stage.OptData b q Rd lam R k A (32 * a) shift u
  hW : u.W = W
  hn : u.n = n
  hCv : u.Cv = 2 * ((32 * a : ℕ) : ℝ)
  hfrac : u.frac = 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n
  hZ : u.Z = Z
  hX : u.X0 = 2 ^ u.h / (32 * a * n * P * R)
  hstep : u.step = stepFun n u.X0
  hstepP : ∀ i < n, (u.step i).Prime ∧ u.X0 < u.step i ∧ u.step i ≤ 4 * u.X0
  hshift : ∀ i < n, ∀ w, u.shift i w ≤ u.X0 ^ 2
  hAq : u.Aq = 4 ^ u.h / (16 * p ^ 2 * P ^ 2 * Rd) + 1
  younger : ∀ i < n, ∀ l, cls n (j + 2) ≤ l → l < cls n (j + 2) + n → ∀ w x (z : Fin u.Z),
    Near (((crd (dirZ u.P d l) (u.dir i) (u.off i 0 w x z)).1.val : ℝ) / u.P) u.ρ ∧
    Near (((crd (dirZ u.P d l) (u.dir i) (u.off i 0 w x z)).2.val : ℝ) / u.P -
      ((z.val : ℕ) : ℝ) / u.M) u.ρ

lemma CoreClassOpt.rad_opt {p a P M Z : ℕ} [Fact P.Prime] {d : ℕ → ℤ × ℤ} {W : ℕ} {ε : ℝ}
    {n j q Rd R k : ℕ} [Fact q.Prime] {lam : ZMod q} {A : ℕ → ℕ} {b u : Stage}
    (h : CoreClassOpt p a P M Z d W ε n j q Rd R k lam A b u) : u.rad = optRad p P Rd := by
  obtain ⟨shift, ho⟩ := h.opt
  exact ho.rad_opt h.lay

/-- A `CoreClassOpt` stage which can be continued by a waiting stage: its older data are for the
steps `stepFun n (2^(h+W) / (32 a n P R))` of the next level. -/
structure ReadyStageOpt (p a P M Z : ℕ) [Fact P.Prime] (d : ℕ → ℤ × ℤ) (W : ℕ) (ε : ℝ)
    (n j q Rd R k : ℕ) [Fact q.Prime] (lam : ZMod q) (A : ℕ → ℕ) (b u : Stage) : Prop
    extends CoreClassOpt p a P M Z d W ε n j q Rd R k lam A b u where
  older : OlderData d W n j (stepFun n (2 ^ (u.h + W) / (32 * a * n * P * R))) u
  gap : 4 * u.X0 < 2 ^ (u.h + W) / (32 * a * n * P * R)


end CillerueloQuasiSidon
