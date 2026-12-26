import Conjectures.CillerueloQuasiSidon.StageLineBaseOpt
import Conjectures.CillerueloQuasiSidon.StageLineReady
import Conjectures.CillerueloQuasiSidon.StageLineReadyOpt
import Conjectures.CillerueloQuasiSidon.StageOptConst
import Mathlib.Tactic

/-!
# Line stages with options and any older data

`exists_lineOlderStageOpt` is `exists_lineOlderStage` for the `Stage.optify` stages: for every
large level, every class and all data of an ordinary boundary for younger steps `nstep`, a
`LineClassOpt` stage carrying them.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The base of the options stage: its step base and volume. -/
lemma LineOptBase.X0_eq {p κ P M Z W n q Rd R k Q : ℕ} [Fact Q.Prime] [Fact q.Prime] {lam : ZMod q}
    {A : ℕ → ℕ} {d dQ : ℕ → ℤ × ℤ} {ε : ℝ} {c c₁ c₂ h : ℕ} {shift : ℕ → ℕ → ℕ}
    {τ : ℕ → ℕ → ℕ → ℝ} {ordOf : ℕ → ℕ → ℕ} {sb u : Stage}
    (lb : LineOptBase p κ P M Z W n q Rd R k Q lam A d dQ ε c c₁ c₂ h shift τ ordOf sb u) :
    u.X0 = 2 ^ h / (128 * κ * n * P * Q * R) := by
  have hx := lb.opt.hX0
  rw [hx]
  unfold Stage.autoX
  rw [lb.lay.prod_b, lb.lay.hS, lb.lay.hP, lb.hh, lb.hn]
  congr 1
  ring

theorem exists_lineOlderStageOpt {p κ R M Z L : ℕ} {d dL : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact R.Prime]
    [Fact L.Prime] {W : ℕ} {ε : ℝ} {n K : ℕ} (hC : ClassData p R M Z d W ε n K)
    (hW3 : 3 ≤ W) (hp3 : 3 ≤ p) (h3n : 3 * n ≤ p) (hn : 2 ≤ n) (hK : p ≤ K * n)
    (hdetL : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ L dL i) (dirZ L dL j) ≠ 0)
    (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (Rc k : ℕ) (hk : 0 < k)
    (hRpos : 0 < Rc) (hRq : Rc ≤ q) (hRd : 2 * q ≤ Rd) (A : ℕ → ℕ)
    (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, Rc ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * Rc < q)
    (hκp : 46 * p ≤ κ * n) (hRd16 : Rd ≤ 512 * Rc ^ 2) :
    ∃ g : ℕ, ∀ h, g ≤ h → ∀ (s : ℕ) (nstep : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (m : ℕ)
      (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ),
      (∀ i w, shift i w ≤ (2 ^ h / (128 * κ * n * R * L * Rc)) ^ 2) →
      (∀ k < m, (W + 1) / 2 ≤ levE k ∧ levE k < W ∧ IsLevel (levE k) (wordE k)) →
      (∀ k < m, idxE k < 2 ^ h / (128 * κ * n * R * L * Rc)) →
      (∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k') →
      (∀ l, (W + 1) / 2 ≤ l → l < W → ∀ w, IsLevel l w →
        ∀ x < 2 ^ h / (128 * κ * n * R * L * Rc), ∃ k < m, wordE k = w ∧ idxE k = x) →
      (∀ i < n, ∀ l < n, ∀ k < m, 1 / 4 ≤ τ i l k ∧ τ i l k ≤ 1 / 2) →
      (∀ i < n, ∀ l < n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ u ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
          obs (1 * nstep l) (stepFun n (2 ^ h / (128 * κ * n * R * L * Rc)) i)
            (fun w => (((4 ^ h / (16 * p ^ 2 * R ^ 2 * (4 * L ^ 2) * Rd) + 1) * w : ℕ) : ℤ))
            (shift i) (wordE k) (idxE k) u =
          obs (1 * nstep l) (stepFun n (2 ^ h / (128 * κ * n * R * L * Rc)) i)
            (fun w => (((4 ^ h / (16 * p ^ 2 * R ^ 2 * (4 * L ^ 2) * Rd) + 1) * w : ℕ) : ℤ))
            (shift i) (wordE k') (idxE k') u') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i l k - τ i l k'|) →
      ∃ vs v : Stage, v.h = h ∧ LineClassOpt p κ R M Z L d dL W ε n K s q Rd Rc k lam A vs v ∧
        OlderData d W n s nstep v ∧ v.X0 = 2 ^ h / (128 * κ * n * R * L * Rc) := by
  classical
  have hclp : ∀ j, cls n j + n ≤ p := by
    intro j
    have : (j % 3) * n ≤ 2 * n := Nat.mul_le_mul_right _ (by omega)
    unfold cls
    omega
  have hRp : 0 < R := (Fact.out : R.Prime).pos
  have hLp : 0 < L := (Fact.out : L.Prime).pos
  have hpp : 0 < p := by omega
  have hnp : 0 < n := by omega
  have key : ∀ a : ℕ, a < 3 → ∃ g : ℕ, ∀ h, g ≤ h → ∀ (shift : ℕ → ℕ → ℕ)
      (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ h / (128 * κ * n * R * L * Rc)) ^ 2) →
      ∃ sb u, LineOptBase p κ R M Z W n q Rd Rc k L lam A d dL ε (a * n) (((a + 1) % 3) * n)
        (((a + 2) % 3) * n) h shift τ ordOf sb u := by
    intro a ha
    obtain ⟨g, hg⟩ := ClassData.lineBaseOpt hC hW3 hp3 hn hK hdetL q Rd lam hlam Rc k hk hRpos hRq hRd A
      hco hAR hAq hκp hRd16 (a * n) (((a + 1) % 3) * n) (((a + 2) % 3) * n)
      (by have := hclp a; unfold cls at this; rw [Nat.mod_eq_of_lt ha] at this; exact this)
      (by have := hclp (a + 1); unfold cls at this; exact this)
      (by have := hclp (a + 2); unfold cls at this; exact this)
      (disjoint_Ico_class (by omega)) (disjoint_Ico_class (by omega))
      (disjoint_Ico_class (by omega))
    refine ⟨g, fun h hh shift τ ordOf hsh => ?_⟩
    obtain ⟨sb, u, hb⟩ := hg h hh shift τ ordOf (by
      intro i w
      have := hsh i w
      have e : 128 * κ * n * R * L * Rc = 128 * κ * n * R * L * Rc := rfl
      exact this)
    exact ⟨sb, u, hb⟩
  choose! gA hgA using key
  obtain ⟨N₀, hN₀⟩ := many_primes n
  set D := 128 * κ * n * R * L * Rc with hDdef
  have hκpos : 0 < κ := opt_a_pos hpp hκp
  have hD : 0 < D := by positivity
  refine ⟨gA 0 + gA 1 + gA 2 + D * (N₀ + 1), fun h hh s nstep shift m wordE idxE levE τ hsh hlev
    hidx hdist hcomp hτr hτsep => ?_⟩
  have hmod : s % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hgs : gA (s % 3) ≤ gA 0 + gA 1 + gA 2 := by
    have : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> omega
  set ordOf : ℕ → ℕ → ℕ := fun w x =>
    if h : ∃ k, k < m ∧ wordE k = w ∧ idxE k = x then h.choose else 0 with hordOf
  have hord : ∀ k < m, ordOf (wordE k) (idxE k) = k := by
    intro k hk
    have hex : ∃ k', k' < m ∧ wordE k' = wordE k ∧ idxE k' = idxE k := ⟨k, hk, rfl, rfl⟩
    have e : ordOf (wordE k) (idxE k) = hex.choose := by simp only [hordOf, hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    rw [e]
    exact hdist _ q1 _ hk q2 q3
  set τ' : ℕ → ℕ → ℕ → ℝ := fun g j k => τ (g - cls n s) (j - cls n (s + 1)) k with hτ'
  obtain ⟨sb, u, lb⟩ := hgA (s % 3) hmod h (by omega) shift τ' ordOf hsh
  have e1 : (s % 3 + 1) % 3 = (s + 1) % 3 := by omega
  have e2 : (s % 3 + 2) % 3 = (s + 2) % 3 := by omega
  rw [e1, e2] at lb
  have lb' : LineOptBase p κ R M Z W n q Rd Rc k L lam A d dL ε (cls n s) (cls n (s + 1))
      (cls n (s + 2)) h shift τ' ordOf sb u := lb
  have uX := lb'.X0_eq
  have hXN : N₀ ≤ 2 ^ h / D := (Nat.le_div_iff_mul_le hD).2
    (by
      rw [mul_comm]
      have : D * N₀ ≤ D * (N₀ + 1) := Nat.mul_le_mul_left _ (by omega)
      exact le_trans (by omega) (Nat.lt_two_pow_self).le)
  obtain ⟨hstepP, -⟩ := stepFun_spec (hN₀ _ hXN)
  have hopt := lb'.opt
  obtain ⟨hT', hjL', hjA', hjS', hh', hW', hn', hS', hP', hM', hZ', hε', hρ', hU', hX0', hstep',
    hsh', hCv', hfr', hAq', -⟩ := hopt
  have uh : u.h = h := by rw [hh', lb'.hh]
  have uW : u.W = W := by rw [hW', lb'.hW]
  have un : u.n = n := by rw [hn', lb'.hn]
  have ustep : u.step = stepFun n (2 ^ h / D) := by
    rw [hstep', lb'.hn, ← hX0']; rw [uX]
  have uAq : u.Aq = 4 ^ h / (16 * p ^ 2 * R ^ 2 * (4 * L ^ 2) * Rd) + 1 := by
    rw [hAq', lb'.lay.hU, lb'.hh]
  have cl : LineClassOpt p κ R M Z L d dL W ε n K s q Rd Rc k lam A sb u :=
    { lay := lb'.lay
      opt := ⟨shift, lb'.opt⟩
      hW := uW
      hn := un
      hCv := by rw [hCv']
      hfrac := by rw [hfr', lb'.hfrac, lb'.hn]
      hZ := by rw [hZ', lb'.hZ]
      hX := by rw [uX, uh]
      hstep := by rw [ustep, uX]
      hstepP := by rw [ustep, uX]; exact hstepP
      hshift := fun i hi w => by rw [hsh', uX]; exact hsh i w
      hAq := by rw [uAq, uh]
      younger := fun i hi l h1 h2 w x z => lb'.off2 i hi 0 one_pos l h1 h2 w x z }
  refine ⟨sb, u, uh, cl, ⟨m, wordE, idxE, levE, τ, hlev, by rw [uX]; exact hidx, hdist,
    by rw [uX]; exact hcomp, hτr, ?_, ?_⟩, uX⟩
  · intro i hi l hl k hk k' hk' hne hobs
    rw [ustep, hsh', uAq] at hobs
    exact hτsep i hi l hl k hk k' hk' hne hobs
  · intro i hi l hl k hk z
    have := lb'.off1 i hi 0 one_pos (cls n (s + 1) + l) (Nat.le_add_right _ _) (by omega)
      (wordE k) (idxE k) z
    simp only [hτ', hord k hk, Nat.add_sub_cancel_left] at this
    exact this


end CillerueloQuasiSidon
