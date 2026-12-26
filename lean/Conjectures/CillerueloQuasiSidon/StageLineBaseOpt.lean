import Conjectures.CillerueloQuasiSidon.StageLineInsOpt
import Conjectures.CillerueloQuasiSidon.StageLineInsData
import Conjectures.CillerueloQuasiSidon.StageLineReadyOpt
import Conjectures.CillerueloQuasiSidon.StageSecOptBase
import Conjectures.CillerueloQuasiSidon.StageOptConst
import Mathlib.Tactic

/-!
# `LineOptBase` stages exist

`ClassData.lineBaseOpt`: from the class data of a plane `P`, for every large level and every choice
of shifts, `τ`, `ordOf` there is a stage with a line of the plane `𝔽_Q²` (`ClassData.lineBase`)
and its `Stage.optify` with the options position `2`: the hypothesis `hbase` of
`exists_line_insertion_opt`. Together they give `exists_line_insertion_opt_of_classData`.
-/

open Finset

namespace CillerueloQuasiSidon

theorem ClassData.lineBaseOpt {p κ P M Z Q : ℕ} {d dQ : ℕ → ℤ × ℤ} [Fact P.Prime] [Fact Q.Prime]
    {W : ℕ} {ε : ℝ} {n K : ℕ} (hC : ClassData p P M Z d W ε n K) (hW3 : 3 ≤ W) (hp3 : 3 ≤ p)
    (hn : 2 ≤ n) (hK : p ≤ K * n)
    (hdetQ : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k)
    (hRpos : 0 < R) (hR : R ≤ q) (hRd : 2 * q ≤ Rd) (A : ℕ → ℕ)
    (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (hκp : 46 * p ≤ κ * n) (hRd16 : Rd ≤ 512 * R ^ 2)
    (c c₁ c₂ : ℕ) (h0 : c + n ≤ p) (h1 : c₁ + n ≤ p) (h2 : c₂ + n ≤ p)
    (d1 : Disjoint (Set.Ico c (c + n)) (Set.Ico c₁ (c₁ + n)))
    (d2 : Disjoint (Set.Ico c (c + n)) (Set.Ico c₂ (c₂ + n)))
    (d3 : Disjoint (Set.Ico c₁ (c₁ + n)) (Set.Ico c₂ (c₂ + n))) :
    ∃ g : ℕ, ∀ h, g ≤ h → ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ h / (128 * κ * n * P * Q * R)) ^ 2) →
      ∃ sb u, LineOptBase p κ P M Z W n q Rd R k Q lam A d dQ ε c c₁ c₂ h shift τ ordOf sb u := by
  classical
  obtain ⟨g1, hg1⟩ := hC.lineBase hW3 hp3 hK hdetQ c c₁ c₂ h0 h1 h2 d1 d2 d3
  obtain ⟨N₀, hN₀⟩ := many_primes n
  refine ⟨max g1 (128 * κ * n * P * Q * R * (N₀ + 1)), fun h hh shift τ ordOf hshift => ?_⟩
  have hh1 : g1 ≤ h := le_trans (le_max_left _ _) hh
  have hh2 : 128 * κ * n * P * Q * R * (N₀ + 1) ≤ h := le_trans (le_max_right _ _) hh
  obtain ⟨st, e_h, e_W, e_n, e_Z, e_ε, e_X, lay, off1, off2, -, -, e_frac⟩ :=
    hg1 h hh1 τ ordOf
  have hPpos : 0 < P := (Fact.out : P.Prime).pos
  have hQpos : 0 < Q := (Fact.out : Q.Prime).pos
  have hppos : 0 < p := by omega
  have hX : st.X0 = 2 ^ st.h / (128 * p * P * Q) := by
    rw [e_X, e_h]
    congr 1
    ring
  have hbig : 128 * κ * st.n * 1 * P * (Q * R) * (N₀ + 1) ≤ 2 ^ st.h := by
    rw [e_n, e_h]
    calc 128 * κ * n * 1 * P * (Q * R) * (N₀ + 1) = 128 * κ * n * P * Q * R * (N₀ + 1) := by ring
      _ ≤ h := hh2
      _ ≤ 2 ^ h := Nat.lt_two_pow_self.le
  have hsh : ∀ i w, shift i w ≤ (2 ^ st.h / (128 * κ * st.n * P * Q * R)) ^ 2 := by
    rw [e_h, e_n]; exact hshift
  obtain ⟨u, hu⟩ := exists_optify_line lay (by rw [e_n]; exact hn) hPpos hQpos q Rd lam hlam R k hk
    hRpos hR hRd A hco hAR hAq hppos κ (by rw [e_n]; exact hκp) N₀ (fun N hN => by rw [e_n]; exact hN₀ N hN) hX hbig hRd16 shift
    hsh
  refine ⟨st, u, ⟨lay, hu, e_h, e_W, e_n, e_Z, e_ε, e_frac, ?_, ?_⟩⟩
  · refine hu.offTo ?_
    intro i hi σ hσ j hj1 hj2 w x z
    obtain rfl := Nat.lt_one_iff.1 hσ
    exact off1 i hi j hj1 hj2 w x z
  · refine hu.offFrom ?_
    intro i hi σ hσ j hj1 hj2 w x z
    obtain rfl := Nat.lt_one_iff.1 hσ
    exact off2 i hi j hj1 hj2 w x z


/-- **The insertion of a line over a stage with options, from class data.** No older stage is
assumed: `exists_line_insertion_opt` with its hypothesis `hbase` from `ClassData.lineBaseOpt`. -/
theorem exists_line_insertion_opt_of_classData (p κ P Q L M Z W n K q Rd k R c c' c₂ : ℕ)
    [Fact p.Prime] [Fact P.Prime] [Fact Q.Prime] [Fact L.Prime] [Fact q.Prime] (hp3 : 3 ≤ p)
    (ε : ℝ) (d dQ : ℕ → ℤ × ℤ) (hC : ClassData p P M Z d W ε n K) (hW3 : 3 ≤ W)
    (hK : p ≤ K * n) (lam : ZMod q) (hlam : lam ≠ 0) (Aa Ab : ℕ → ℕ) (hk : 0 < k)
    (hRpos : 0 < R) (hRq : R ≤ q) (hRd : 2 * q ≤ Rd)
    (hcoA : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (Aa r) (Aa r'))
    (hAco : ∀ r < k, ∀ r' < k, Nat.Coprime (Aa r) (Ab r'))
    (hAaR : ∀ r < k, R ≤ Aa r) (hAbR : ∀ r < k, R ≤ Ab r)
    (hAqA : ∀ r < k, ∀ r' < k, (Aa r + Aa r') * R < q)
    (hAq : ∀ r < k, ∀ r' < k, (Aa r + Ab r') * R < q)
    (hκp : 46 * p ≤ κ * n) (hRd16 : Rd ≤ 512 * R ^ 2)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hdetQ : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (hn : 2 ≤ n) (hcpc : c + n ≤ p) (hcpc' : c' + n ≤ p) (hcp₂ : c₂ + n ≤ p)
    (hdisj : Disjoint (Set.Ico c (c + n)) (Set.Ico c' (c' + n)))
    (hd2 : Disjoint (Set.Ico c (c + n)) (Set.Ico c₂ (c₂ + n)))
    (hd3 : Disjoint (Set.Ico c' (c' + n)) (Set.Ico c₂ (c₂ + n)))
    (hWn : 448 * n * n ≤ 2 ^ W)
    (hDD : 64 * (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * Rd) ≤
      (128 * κ * n * P * Q * R) * (128 * κ * n * P * Q * R)) :
    ∃ H : ℕ, ∀ h, H ≤ h → ∀ s : Stage, s.h = h + W → s.W = W → s.n = n →
      TwoLineOptLayout p P M d c' Q L (Stage.planeDigit Q dQ) q Rd lam k R Ab s →
      s.X0 = 2 ^ (h + W) / ((128 * κ * n * P * Q * R) * (4 * L)) →
      s.step = stepFun n (2 ^ h / (128 * κ * n * P * Q * R) * 2 ^ W / (2 * L)) →
      (∀ i < n, ∀ w, s.shift i w ≤ s.X0 ^ 2) →
      (∀ j < n, ∀ i < n, ∀ w x (z : Fin s.Z),
        Near (((crd (dirZ s.P d (c + i)) (s.dir j) (s.off j 0 w x z)).1.val : ℝ) / s.P) s.ρ ∧
        Near (((crd (dirZ s.P d (c + i)) (s.dir j) (s.off j 0 w x z)).2.val : ℝ) / s.P -
          ((z.val : ℕ) : ℝ) / s.M) s.ρ) →
      ∀ cc : ℕ → ℕ, (∀ l < n, (cc l).Prime ∧ (2 * L) ^ 2 * n.factorial < cc l ∧
        32 * n * n ≤ cc l) →
      ∃ r : Stage, r.h = h ∧ r.W = W ∧ r.n = n ∧ r.P = P ∧ r.jA = 1 ∧
        r.Cv = 2 * ((128 * κ : ℕ) : ℝ) ∧
        r.frac = 1 / n + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ∧
        LineTargetOpt p κ P M Z Q d dQ n q Rd R k lam Aa c c₂ cc r ∧
        (∀ (μ μ' : r.Mk) (ν ν' : s.Mk), Stage.Crs r s μ ν → Stage.Crs r s μ' ν' →
          r.val μ + s.val ν = r.val μ' + s.val ν' → μ = μ' ∧ ν = ν') := by
  obtain ⟨g, hg⟩ := hC.lineBaseOpt hW3 hp3 hn hK hdetQ q Rd lam hlam R k hk hRpos hRq hRd Aa hcoA
    hAaR hAqA hκp hRd16 c c' c₂ hcpc hcpc' hcp₂ hdisj hd2 hd3
  obtain ⟨H, hH⟩ := exists_line_insertion_opt p κ P Q L M Z W n q Rd k R hp3 ε d dQ lam hlam Aa Ab hk
    hRpos hRq hRd hAco hAaR hAbR hAq hdet hdetQ hn (opt_a_pos (by omega) hκp) c c' c₂ hcpc hcpc' hdisj hWn hDD
  exact ⟨max g H, fun h hh s s_h s_W s_n hlay s_X s_step s_shift s_off cc hcc =>
    hH h (le_trans (le_max_right _ _) hh) s s_h s_W s_n hlay s_X s_step s_shift s_off
      (fun shift τ ordOf hsh => hg h (le_trans (le_max_left _ _) hh) shift τ ordOf hsh) cc hcc⟩


end CillerueloQuasiSidon
