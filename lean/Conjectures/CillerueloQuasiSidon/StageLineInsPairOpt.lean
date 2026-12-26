import Conjectures.CillerueloQuasiSidon.StageLineBaseOpt
import Conjectures.CillerueloQuasiSidon.StageTwoLineOptStage
import Mathlib.Tactic

/-!
# The younger and the older stage of the insertion of a line, with options

`exists_line_insertion_pair_opt` combines `ClassData.twoLineStageOpt` and
`exists_line_insertion_opt_of_classData`: for every large level, shifts, `τ`, `ordOf` and every
system `cc` of large primes there are the younger stage `s` (a `TwoLineOptLayout` stage, level
`h + W`, offsets of `τ` towards the class `c₁`) and the older stage `r` (a `LineTargetOpt` stage,
level `h`, accuracy towards the class `c₂`) with the sum injective on the retained pairs.
-/

open Finset

namespace CillerueloQuasiSidon

theorem exists_line_insertion_pair_opt (p κ P Q L M Z W n K q Rd k R c c' c₁ c₂ : ℕ) [Fact p.Prime]
    [Fact P.Prime] [Fact Q.Prime] [Fact L.Prime] [Fact q.Prime] (hp3 : 3 ≤ p) (ε : ℝ)
    (d dQ : ℕ → ℤ × ℤ) (hC : ClassData p P M Z d W ε n K) (hW3 : 3 ≤ W) (hK : p ≤ K * n)
    (lam : ZMod q) (hlam : lam ≠ 0) (Aa Ab : ℕ → ℕ) (hk : 0 < k) (hRpos : 0 < R) (hRq : R ≤ q) (hRd : 2 * q ≤ Rd)
    (hcoA : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (Aa r) (Aa r'))
    (hcoB : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (Ab r) (Ab r'))
    (hAco : ∀ r < k, ∀ r' < k, Nat.Coprime (Aa r) (Ab r'))
    (hAaR : ∀ r < k, R ≤ Aa r) (hAbR : ∀ r < k, R ≤ Ab r)
    (hAqA : ∀ r < k, ∀ r' < k, (Aa r + Aa r') * R < q)
    (hAqB : ∀ r < k, ∀ r' < k, (Ab r + Ab r') * R < q)
    (hAq : ∀ r < k, ∀ r' < k, (Aa r + Ab r') * R < q)
    (hκp : 46 * p ≤ κ * n) (hRd16 : Rd ≤ 512 * R ^ 2)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hdetQ : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (hn : 2 ≤ n) (hcpc : c + n ≤ p) (hcpc' : c' + n ≤ p) (hcp₁ : c₁ + n ≤ p)
    (hcp₂ : c₂ + n ≤ p) (hcL : c' + n ≤ L)
    (hdisj : Disjoint (Set.Ico c (c + n)) (Set.Ico c' (c' + n)))
    (hd1 : Disjoint (Set.Ico c' (c' + n)) (Set.Ico c₁ (c₁ + n)))
    (hd2 : Disjoint (Set.Ico c (c + n)) (Set.Ico c₂ (c₂ + n)))
    (hd3 : Disjoint (Set.Ico c' (c' + n)) (Set.Ico c₂ (c₂ + n)))
    (hd4 : Disjoint (Set.Ico c₁ (c₁ + n)) (Set.Ico c (c + n)))
    (hWn : 448 * n * n ≤ 2 ^ W)
    (hDD : 64 * (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * Rd) ≤
      (128 * κ * n * P * Q * R) * (128 * κ * n * P * Q * R)) :
    ∃ H : ℕ, ∀ h, H ≤ h → ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ (h + W) / ((128 * κ * n * P * Q * R) * (4 * L))) ^ 2) →
      ∀ cc : ℕ → ℕ, (∀ l < n, (cc l).Prime ∧ (2 * L) ^ 2 * n.factorial < cc l ∧
        32 * n * n ≤ cc l) →
      ∃ s r : Stage, s.h = h + W ∧ s.W = W ∧ s.n = n ∧ s.shift = shift ∧
        s.Cv = 2 * ((512 * κ : ℕ) : ℝ) ∧
        s.frac = 1 / n + 1 / n + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ∧
        s.Aq = 4 ^ (h + W) / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1 ∧
        s.X0 = 2 ^ (h + W) / ((128 * κ * n * P * Q * R) * (4 * L)) ∧
        s.step = stepFun n (2 ^ h / (128 * κ * n * P * Q * R) * 2 ^ W / (2 * L)) ∧
        TwoLineOptLayout p P M d c' Q L (Stage.planeDigit Q dQ) q Rd lam k R Ab s ∧
        OffTo d c' c₁ n n 1 τ ordOf s ∧
        r.h = h ∧ r.W = W ∧ r.n = n ∧ r.P = P ∧ r.jA = 1 ∧ r.Cv = 2 * ((128 * κ : ℕ) : ℝ) ∧
        r.frac = 1 / n + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ∧
        LineTargetOpt p κ P M Z Q d dQ n q Rd R k lam Aa c c₂ cc r ∧
        (∀ (μ μ' : r.Mk) (ν ν' : s.Mk), Stage.Crs r s μ ν → Stage.Crs r s μ' ν' →
          r.val μ + s.val ν = r.val μ' + s.val ν' → μ = μ' ∧ ν = ν') := by
  obtain ⟨g, hg⟩ := hC.twoLineStageOpt (Q := Q) (L := L) (dQ := dQ) hW3 hp3 hn hK hdetQ q Rd lam hlam
    R k hk hRpos hRq hRd Ab hcoB hAbR hAqB hκp hRd16 hDD c' c₁ c hcpc' hcp₁ hcpc hcL hd1 hdisj.symm hd4
  obtain ⟨H, hH⟩ := exists_line_insertion_opt_of_classData p κ P Q L M Z W n K q Rd k R c c' c₂ hp3 ε d dQ
    hC hW3 hK lam hlam Aa Ab hk hRpos hRq hRd hcoA hAco hAaR hAbR hAqA hAq hκp hRd16 hdet hdetQ hn hcpc
    hcpc' hcp₂ hdisj hd2 hd3 hWn hDD
  refine ⟨max g H, fun h hh shift τ ordOf hsh cc hcc => ?_⟩
  obtain ⟨s, s_h, s_W, s_n, -, -, lay, s_X, s_step, s_shift, s_Cv, s_frac, s_Aq, off1, off2⟩ :=
    hg h (le_trans (le_max_left _ _) hh) shift τ ordOf hsh
  obtain ⟨r, hr⟩ := hH h (le_trans (le_max_right _ _) hh) s s_h s_W s_n lay s_X s_step
    (fun i hi w => by rw [s_shift, s_X]; exact hsh i w)
    (fun j hj i hi w x z => off2 j hj 0 one_pos (c + i) (by omega) (by omega) w x z) cc hcc
  exact ⟨s, r, s_h, s_W, s_n, s_shift, s_Cv, s_frac, s_Aq, s_X, s_step, lay, off1, hr⟩


end CillerueloQuasiSidon
