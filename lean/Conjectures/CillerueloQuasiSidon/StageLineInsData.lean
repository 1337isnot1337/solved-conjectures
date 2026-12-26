import Conjectures.CillerueloQuasiSidon.StageLineInsertion
import Conjectures.CillerueloQuasiSidon.StageLineReady
import Mathlib.Tactic

/-!
# `LineBase` stages exist

`ClassData.lineBase`: from the class data of a plane `P`, for every large level and every choice of
`τ`, `ordOf` there is a four-position stage with a line of the plane `𝔽_Q²` appended
(`Stage.addPlaneLine`), with the offsets of `τ` towards the class `c₁` and the accuracy towards the
class `c₂`: the hypothesis `hbase` of `exists_line_insertion`. Together they give
`exists_line_insertion_of_classData`.
-/

open Finset

namespace CillerueloQuasiSidon

theorem ClassData.lineBase {p P M Z Q : ℕ} {d dQ : ℕ → ℤ × ℤ} [Fact P.Prime] [Fact Q.Prime]
    {W : ℕ} {ε : ℝ} {n K : ℕ} (hC : ClassData p P M Z d W ε n K) (hW3 : 3 ≤ W) (hp3 : 3 ≤ p)
    (hK : p ≤ K * n) (hdetQ : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (c c₁ c₂ : ℕ) (h0 : c + n ≤ p) (h1 : c₁ + n ≤ p) (h2 : c₂ + n ≤ p)
    (d1 : Disjoint (Set.Ico c (c + n)) (Set.Ico c₁ (c₁ + n)))
    (d2 : Disjoint (Set.Ico c (c + n)) (Set.Ico c₂ (c₂ + n)))
    (d3 : Disjoint (Set.Ico c₁ (c₁ + n)) (Set.Ico c₂ (c₂ + n))) :
    ∃ g : ℕ, ∀ h, g ≤ h → ∀ (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      ∃ st : Stage, LineBase p P M Z Q d dQ W ε n K c c₁ c₂ h τ ordOf st := by
  classical
  have hPpos : 0 < P := (Fact.out : P.Prime).pos
  have hQpos : 0 < Q := (Fact.out : Q.Prime).pos
  have hppos : 0 < p := by omega
  have hD : 0 < 32 * p * (4 * Q * P) := by positivity
  obtain ⟨g₁, hg⟩ := hC c c₁ c₂ h0 h1 h2 d1 d2 d3
  obtain ⟨g₂, hb⟩ := boundary_hyps_large W n p (4 * Q * P) hW3 hD
  refine ⟨g₁ + g₂, fun h hh τ ordOf => ?_⟩
  set D := 32 * p * (4 * Q * P) with hDdef
  obtain ⟨b1, -, -, -⟩ := hb h (by omega)
  obtain ⟨hstep, -⟩ := stepFun_spec b1
  obtain ⟨st, e_h, e_W, e_n, e_S, e_T, e_P, e_M, e_Z, e_ε, -, -, -, e_U, e_X, e_rad, e_dir,
    e_lab, -, -, -, off1, off2, e_jL, e_jA, e_jS, e_sec, e_b, e_ρ, -⟩ :=
    hg h (by omega) (fun _ _ => 0) τ ordOf (fun _ _ => Nat.zero_le _)
  have core : LayoutCore p P M d c st :=
    { hP := e_P, hM := e_M, hS := e_S, hT := e_T, hU := e_U, hrad := e_rad,
      hdir := e_dir, hlab := e_lab, hjL := e_jL, hjA := e_jA, hjS := e_jS,
      hsec := fun i => congrFun e_sec i, hb := e_b, hρ := by rw [e_ρ, e_W] }
  have hDs : D = 128 * p * P * Q := by rw [hDdef]; ring
  have hXe : 2 ^ st.h / D = 2 ^ h / D := by rw [e_h]
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with e | e
    · rw [e, zero_mul] at hK; omega
    · exact e
  have hsh : ∀ i < n, ∀ w, (fun _ _ => 0 : ℕ → ℕ → ℕ) i w ≤ (2 ^ st.h / D) ^ 2 :=
    fun _ _ _ => Nat.zero_le _
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, Ls⟩ :=
    exists_lineStage st p P M Q K c D n (2 ^ h / D) d dQ core e_n h0 hPpos hK hp3 hdetQ
      hDs (by rw [e_h]; exact e_X) hXe.le (by rw [hXe]; omega) b1 (fun _ _ => 0)
      (by rw [hXe] ; exact fun _ _ _ => Nat.zero_le _)
  set v := st.addPlaneLine a1 a2 a3 a4 p c Q dQ a5 hdetQ (2 ^ st.h / D)
    (stepFun n (2 ^ h / D)) (fun _ _ => 0) (512 * (K : ℝ)) a6 a7 a8 a9 a10 a11 a12 a13 a14 with hv
  have vh : v.h = h := e_h
  have vn : v.n = n := e_n
  have vX : v.X0 = 2 ^ h / D := by rw [Ls.hX, vh]
  have vfrac : v.frac = 1 / n + 1 / n + 2 * ε := by
    rw [Ls.hfrac, vn]
    change _ + 2 * st.ε = _
    rw [e_ε]
  refine ⟨v, vh, e_W, vn, e_Z, e_ε, vX, Ls.lay, off1, off2, ?_, Ls.hCv, vfrac⟩
  rw [Ls.hAq, vh]

/-- **The insertion of a line over a four-position stage, from class data.** For every large level
`h`, every younger `TwoLineLayout` stage `s` with the steps and progression bound of the insertion
and every system `cc` of primes, there is the older stage `r` with the injectivity of the sum on the
retained pairs, as in `exists_line_insertion`, with no base stage assumed. -/
theorem exists_line_insertion_of_classData (p P Q L M Z W n K c c' c₂ : ℕ) [Fact p.Prime]
    [Fact P.Prime] [Fact Q.Prime] [Fact L.Prime] (hp3 : 3 ≤ p) (ε : ℝ) (d dQ : ℕ → ℤ × ℤ)
    (hC : ClassData p P M Z d W ε n K) (hW3 : 3 ≤ W) (hK : p ≤ K * n)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hdetQ : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (hn : 2 ≤ n) (hcpc : c + n ≤ p) (hcpc' : c' + n ≤ p) (hcp₂ : c₂ + n ≤ p)
    (hdisj : Disjoint (Set.Ico c (c + n)) (Set.Ico c' (c' + n)))
    (hd2 : Disjoint (Set.Ico c (c + n)) (Set.Ico c₂ (c₂ + n)))
    (hd3 : Disjoint (Set.Ico c' (c' + n)) (Set.Ico c₂ (c₂ + n)))
    (hWn : 448 * n * n ≤ 2 ^ W) :
    ∃ H : ℕ, ∀ h, H ≤ h → ∀ s : Stage, s.h = h + W → s.W = W → s.n = n →
      TwoLineLayout p P M d c' Q L (Stage.planeDigit Q dQ) s →
      s.X0 = 2 ^ (h + W) / (32 * p * (4 * Q * P) * (4 * L)) →
      s.step = stepFun n (2 ^ h / (32 * p * (4 * Q * P)) * 2 ^ W / (2 * L)) →
      (∀ i < n, ∀ w, s.shift i w ≤ s.X0 ^ 2) →
      (∀ j < n, ∀ i < n, ∀ w x (z : Fin s.Z),
        Near (((crd (dirZ s.P d (c + i)) (s.dir j) (s.off j 0 w x z)).1.val : ℝ) / s.P) s.ρ ∧
        Near (((crd (dirZ s.P d (c + i)) (s.dir j) (s.off j 0 w x z)).2.val : ℝ) / s.P -
          ((z.val : ℕ) : ℝ) / s.M) s.ρ) →
      ∀ cc : ℕ → ℕ, (∀ l < n, (cc l).Prime ∧ (2 * L) ^ 2 * n.factorial < cc l ∧
        32 * n * n ≤ cc l) →
      ∃ r : Stage, r.h = h ∧ r.W = W ∧ r.n = n ∧ r.P = P ∧ r.jA = 1 ∧ r.Cv = 512 * (K : ℝ) ∧
        r.frac = 1 / n + 1 / n + 2 * ε ∧ LineTarget p P M Z Q d dQ n c c₂ cc r ∧
        (∀ (μ μ' : r.Mk) (ν ν' : s.Mk), Stage.Crs r s μ ν → Stage.Crs r s μ' ν' →
          r.val μ + s.val ν = r.val μ' + s.val ν' → μ = μ' ∧ ν = ν') := by
  obtain ⟨g, hg⟩ := hC.lineBase hW3 hp3 hK hdetQ c c' c₂ hcpc hcpc' hcp₂ hdisj hd2 hd3
  obtain ⟨H, hH⟩ := exists_line_insertion p P Q L M Z W n K c c' c₂ hp3 ε d dQ hdet hdetQ hn hcpc
    hcpc' hdisj hWn
  exact ⟨max g H, fun h hh s s_h s_W s_n hlay s_X s_step s_shift s_off cc hcc =>
    hH h (le_trans (le_max_right _ _) hh) s s_h s_W s_n hlay s_X s_step s_shift s_off
      (hg h (le_trans (le_max_left _ _) hh)) cc hcc⟩

end CillerueloQuasiSidon
