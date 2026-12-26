import Conjectures.CillerueloQuasiSidon.StageExists
import Conjectures.CillerueloQuasiSidon.StageInj
import Mathlib.Tactic

/-!
# The stages of `exists_stage` with prescribed offset data

`BaseStage` collects the facts about a stage of `exists_stage` that the change of a generation
uses (layout, offsets towards the two neighbouring classes, word scale, volume constant and
discarded proportion). `ClassData` collects planes and codes with all the stages they give
(`exists_classData`), and `ClassData.baseStage` provides `BaseStage`s from them.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The planes and codes `P, M, Z, d` of `exists_stage` for a width `W`, a label prime `p` and `n`
labels, with the stages they give for every choice of disjoint label classes, shifts and `τ`. -/
def ClassData (p P M Z : ℕ) (d : ℕ → ℤ × ℤ) [Fact P.Prime] (W : ℕ) (ε : ℝ) (n K : ℕ) : Prop :=
  ∀ c c₁ c₂ : ℕ, c + n ≤ p → c₁ + n ≤ p → c₂ + n ≤ p →
    Disjoint (Set.Ico c (c + n)) (Set.Ico c₁ (c₁ + n)) →
    Disjoint (Set.Ico c (c + n)) (Set.Ico c₂ (c₂ + n)) →
    Disjoint (Set.Ico c₁ (c₁ + n)) (Set.Ico c₂ (c₂ + n)) →
    ∃ g : ℕ, ∀ h, g ≤ h → ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
      (ordOf : ℕ → ℕ → ℕ), (∀ i w, shift i w ≤ (2 ^ h / (32 * p * P)) ^ 2) →
      ∃ s : Stage, s.h = h ∧ s.W = W ∧ s.n = n ∧ s.S = 1 ∧ s.T = 3 ∧ s.P = P ∧ s.M = M ∧
        s.Z = Z ∧ s.ε = ε ∧ s.η = 0 ∧ s.Cv = 64 * (K : ℝ) ∧ s.shift = shift ∧
        s.U₂ = 16 * p ^ 2 * P ^ 2 ∧ s.X0 = 2 ^ h / (32 * p * P) ∧
        s.rad = simpleRad p P ∧ (∀ i, s.dir i = dirZ s.P d (c + i)) ∧
        (∀ i, s.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p))) ∧
        s.step = stepFun n s.X0 ∧
        (∀ i < n, (s.step i).Prime ∧ s.X0 < s.step i ∧ s.step i ≤ 4 * s.X0) ∧
        s.frac = 1 / n + 2 * ε ∧
        (∀ i < n, ∀ j, c₁ ≤ j → j < c₁ + n → ∀ w x (z : Fin s.Z),
          Near (((crd (s.dir i) (dirZ s.P d j) (s.off i 0 w x z)).1.val : ℝ) / s.P -
            (((z.val : ℕ) : ℝ) + τ (c + i) j (ordOf w x)) / s.M) s.ρ ∧
          Near (((crd (s.dir i) (dirZ s.P d j) (s.off i 0 w x z)).2.val : ℝ) / s.P) s.ρ) ∧
        (∀ i < n, ∀ j, c₂ ≤ j → j < c₂ + n → ∀ w x (z : Fin s.Z),
          Near (((crd (dirZ s.P d j) (s.dir i) (s.off i 0 w x z)).1.val : ℝ) / s.P) s.ρ ∧
          Near (((crd (dirZ s.P d j) (s.dir i) (s.off i 0 w x z)).2.val : ℝ) / s.P -
            ((z.val : ℕ) : ℝ) / s.M) s.ρ) ∧
        s.jL = 0 ∧ s.jA = 1 ∧ s.jS = 2 ∧ s.secDig = (fun _ => 0) ∧ (∀ k, s.b k = 1) ∧
        s.ρ = stageDelta / (2 * M * 2 ^ W) ∧ s.Aq = 4 ^ h / (16 * p ^ 2 * P ^ 2) + 1

/-- Class data exist, with a plane prime above any bound. -/
lemma exists_classData (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (W : ℕ) (hW : 1 ≤ W)
    (ε : ℝ) (hε : 0 < ε) (n K : ℕ) (hn : 2 ≤ n) (hK : p ≤ K * n) (B : ℕ) :
    ∃ (P M Z : ℕ) (d : ℕ → ℤ × ℤ) (hPp : P.Prime), B < P ∧ 0 < Z ∧ Z ≤ M ∧
      (haveI := Fact.mk hPp; (∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0) ∧
        ClassData p P M Z d W ε n K) := by
  obtain ⟨P, M, Z, d, hPp, hPB, hZ, hZM, hdet, H⟩ := exists_stage W hW ε hε p hp hp3 B
  have : Fact P.Prime := ⟨hPp⟩
  exact ⟨P, M, Z, d, hPp, hPB, hZ, hZM, hdet, fun c c₁ c₂ h0 h1 h2 d1 d2 d3 =>
    H n c K hn h0 hK c₁ n c₂ n h1 h2 d1 d2 d3⟩

/-- A stage of `exists_stage` with prescribed offset data: only the facts used at a change of
plane. -/
def BaseStage (p P M Z : ℕ) (d : ℕ → ℤ × ℤ) (W : ℕ) (ε : ℝ) (n K c c₁ c₂ h : ℕ)
    (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ) (st : Stage) : Prop :=
  st.h = h ∧ st.W = W ∧ st.n = n ∧ st.Z = Z ∧ st.ε = ε ∧ st.X0 = 2 ^ h / (32 * p * P) ∧
    LayoutCore p P M d c st ∧
    (∀ i < n, ∀ j, c₁ ≤ j → j < c₁ + n → ∀ w x (z : Fin st.Z),
      Near (((crd (st.dir i) (dirZ st.P d j) (st.off i 0 w x z)).1.val : ℝ) / st.P -
        (((z.val : ℕ) : ℝ) + τ (c + i) j (ordOf w x)) / st.M) st.ρ ∧
      Near (((crd (st.dir i) (dirZ st.P d j) (st.off i 0 w x z)).2.val : ℝ) / st.P) st.ρ) ∧
    (∀ i < n, ∀ j, c₂ ≤ j → j < c₂ + n → ∀ w x (z : Fin st.Z),
      Near (((crd (dirZ st.P d j) (st.dir i) (st.off i 0 w x z)).1.val : ℝ) / st.P) st.ρ ∧
      Near (((crd (dirZ st.P d j) (st.dir i) (st.off i 0 w x z)).2.val : ℝ) / st.P -
        ((z.val : ℕ) : ℝ) / st.M) st.ρ) ∧
    st.Aq = 4 ^ h / (16 * p ^ 2 * P ^ 2) + 1 ∧ st.Cv = 64 * (K : ℝ) ∧ st.frac = 1 / n + 2 * ε

/-- The stages of class data, packaged as `BaseStage`. -/
lemma ClassData.baseStage {p P M Z : ℕ} {d : ℕ → ℤ × ℤ} [Fact P.Prime] {W : ℕ} {ε : ℝ} {n K : ℕ}
    (hC : ClassData p P M Z d W ε n K) (c c₁ c₂ : ℕ) (h0 : c + n ≤ p) (h1 : c₁ + n ≤ p)
    (h2 : c₂ + n ≤ p) (d1 : Disjoint (Set.Ico c (c + n)) (Set.Ico c₁ (c₁ + n)))
    (d2 : Disjoint (Set.Ico c (c + n)) (Set.Ico c₂ (c₂ + n)))
    (d3 : Disjoint (Set.Ico c₁ (c₁ + n)) (Set.Ico c₂ (c₂ + n))) :
    ∃ g : ℕ, ∀ h, g ≤ h → ∀ (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      ∃ st : Stage, BaseStage p P M Z d W ε n K c c₁ c₂ h τ ordOf st := by
  obtain ⟨g, hg⟩ := hC c c₁ c₂ h0 h1 h2 d1 d2 d3
  refine ⟨g, fun h hh τ ordOf => ?_⟩
  obtain ⟨st, e_h, e_W, e_n, e_S, e_T, e_P, e_M, e_Z, e_ε, -, e_Cv, -, e_U, e_X, e_rad, e_dir,
    e_lab, -, -, e_frac, off1, off2, e_jL, e_jA, e_jS, e_sec, e_b, e_ρ, e_Aq⟩ :=
    hg h hh (fun _ _ => 0) τ ordOf (fun _ _ => Nat.zero_le _)
  exact ⟨st, e_h, e_W, e_n, e_Z, e_ε, e_X,
    { hP := e_P, hM := e_M, hS := e_S, hT := e_T, hU := e_U, hrad := e_rad, hdir := e_dir,
      hlab := e_lab, hjL := e_jL, hjA := e_jA, hjS := e_jS,
      hsec := fun i => congrFun e_sec i, hb := e_b, hρ := by rw [e_ρ, e_W] },
    off1, off2, e_Aq, e_Cv, e_frac⟩

end CillerueloQuasiSidon
