import Conjectures.CillerueloQuasiSidon.StageBase
import Conjectures.CillerueloQuasiSidon.CrossArith
import Mathlib.Tactic

/-!
# A chain of stages with fixed generation parameters

`ReadyStage` is the property by which a given stage can be continued: `exists_readyStage` gives such
stages at every large level, and `ReadyStage.crs_inj` is the boundary of two consecutive ones.

`exists_generation`: for fixed width `W`, accuracy `ε`, prime `p` and number of labels `n` with
`3 n ≤ p`, there is an infinite chain of stages `St s` with first levels `h₀ + s W`, labels in the
classes `[(s % 3) n, (s % 3) n + n)`, and injectivity of the sum on the retained pairs
`Stage.Crs (St s) (St (s + 1))` of every two consecutive stages.

This is **not** a `StageSeq`: here `W`, `n` and `ε` are constant, while `StageSeq.wide` needs widths
tending to infinity and `StageSeq.small` needs `frac = 1 / n + 2 ε` tending to zero. Those need the
passage from one generation to the next.
-/

open Finset

namespace CillerueloQuasiSidon

lemma disjoint_Ico_class {a b n : ℕ} (h : a ≠ b) :
    Disjoint (Set.Ico (a * n) (a * n + n)) (Set.Ico (b * n) (b * n + n)) := by
  rw [Set.disjoint_left]
  rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases Nat.lt_or_gt_of_ne h with hab | hab
  · have : (a + 1) * n ≤ b * n := Nat.mul_le_mul_right _ hab
    rw [add_mul, one_mul] at this
    omega
  · have : (b + 1) * n ≤ a * n := Nat.mul_le_mul_right _ hab
    rw [add_mul, one_mul] at this
    omega

/-- The first label class of stage number `j`. -/
def cls (n j : ℕ) : ℕ := (j % 3) * n

/-- A stage of the generation with parameters `p, P, M, Z, d, W, ε, n, K` whose labels are in the
class `cls n j`, with its offsets for the stage before it. -/
structure ClassStage (p P M Z : ℕ) (d : ℕ → ℤ × ℤ) (W : ℕ) (ε : ℝ) (n K j : ℕ)
    (st : Stage) : Prop where
  basic : st.W = W ∧ st.n = n ∧ st.Cv = 64 * (K : ℝ) ∧ st.frac = 1 / n + 2 * ε
  layout : LayoutStage p P M d (cls n j) st
  hZ : st.Z = Z
  younger : (∀ i < n, ∀ l, cls n (j + 2) ≤ l → l < cls n (j + 2) + n → ∀ w x (z : Fin st.Z),
        Near (((crd (dirZ st.P d l) (st.dir i) (st.off i 0 w x z)).1.val : ℝ) / st.P) st.ρ ∧
        Near (((crd (dirZ st.P d l) (st.dir i) (st.off i 0 w x z)).2.val : ℝ) / st.P -
          ((z.val : ℕ) : ℝ) / st.M) st.ρ)

/-- The offsets and shifts of a stage of class `cls n j` for a younger stage of the next class with
steps `nstep`, with the enumeration and `τ` behind them. -/
def OlderData (d : ℕ → ℤ × ℤ) (W n j : ℕ) (nstep : ℕ → ℕ) (st : Stage) : Prop :=
  ∃ (m : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ),
      (∀ k < m, (W + 1) / 2 ≤ levE k ∧ levE k < W ∧ IsLevel (levE k) (wordE k)) ∧
      (∀ k < m, idxE k < st.X0) ∧
      (∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k') ∧
      (∀ l, (W + 1) / 2 ≤ l → l < W → ∀ w, IsLevel l w → ∀ x < st.X0,
        ∃ k < m, wordE k = w ∧ idxE k = x) ∧
      (∀ i < n, ∀ l < n, ∀ k < m, 1 / 4 ≤ τ i l k ∧ τ i l k ≤ 1 / 2) ∧
      (∀ i < n, ∀ l < n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ u ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
          obs (1 * nstep l) (st.step i)
            (fun w => ((st.Aq * w : ℕ) : ℤ)) (st.shift i) (wordE k) (idxE k) u =
          obs (1 * nstep l) (st.step i)
            (fun w => ((st.Aq * w : ℕ) : ℤ)) (st.shift i) (wordE k') (idxE k') u') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i l k - τ i l k'|) ∧
      (∀ i < n, ∀ l < n, ∀ k < m, ∀ (z : Fin st.Z),
        Near (((crd (st.dir i) (dirZ st.P d (cls n (j + 1) + l))
          (st.off i 0 (wordE k) (idxE k) z)).1.val : ℝ) / st.P -
          (((z.val : ℕ) : ℝ) + τ i l k) / st.M) st.ρ ∧
        Near (((crd (st.dir i) (dirZ st.P d (cls n (j + 1) + l))
          (st.off i 0 (wordE k) (idxE k) z)).2.val : ℝ) / st.P) st.ρ)

/-- A stage which can be continued by a waiting stage: its older data are for the steps
`stepFun` of the next level. `ReadyStage.crs_inj` uses these and `ClassStage` of the next
stage. -/
structure ReadyStage (p P M Z : ℕ) (d : ℕ → ℤ × ℤ) (W : ℕ) (ε : ℝ) (n K j : ℕ)
    (st : Stage) : Prop extends ClassStage p P M Z d W ε n K j st where
  older : OlderData d W n j (stepFun n (2 ^ (st.h + W) / (32 * p * P))) st
  gap : 4 * st.X0 < 2 ^ (st.h + W) / (32 * p * P)

/-- The stages of class data for the class of any stage number. -/
theorem ClassData.classStage {p P M Z : ℕ} {d : ℕ → ℤ × ℤ} [Fact P.Prime] {W : ℕ}
    {ε : ℝ} {n K : ℕ} (hC : ClassData p P M Z d W ε n K) (h3n : 3 * n ≤ p) :
    ∃ g : ℕ, ∀ h, g ≤ h → ∀ (s : ℕ) (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
      (ordOf : ℕ → ℕ → ℕ), (∀ i w, shift i w ≤ (2 ^ h / (32 * p * P)) ^ 2) →
      ∃ st : Stage, st.h = h ∧ st.W = W ∧ st.n = n ∧ st.S = 1 ∧ st.T = 3 ∧ st.P = P ∧
        st.M = M ∧ st.Z = Z ∧ st.ε = ε ∧ st.η = 0 ∧ st.Cv = 64 * (K : ℝ) ∧ st.shift = shift ∧
        st.U₂ = 16 * p ^ 2 * P ^ 2 ∧ st.X0 = 2 ^ h / (32 * p * P) ∧
        st.rad = simpleRad p P ∧ (∀ i, st.dir i = dirZ st.P d (cls n s + i)) ∧
        (∀ i, st.labDig i = ptPack p (labelPt (((cls n s + i : ℕ)) : ZMod p))) ∧
        st.step = stepFun n st.X0 ∧
        (∀ i < n, (st.step i).Prime ∧ st.X0 < st.step i ∧ st.step i ≤ 4 * st.X0) ∧
        st.frac = 1 / n + 2 * ε ∧
        (∀ i < n, ∀ j, cls n (s + 1) ≤ j → j < cls n (s + 1) + n → ∀ w x (z : Fin st.Z),
          Near (((crd (st.dir i) (dirZ st.P d j) (st.off i 0 w x z)).1.val : ℝ) / st.P -
            (((z.val : ℕ) : ℝ) + τ (cls n s + i) j (ordOf w x)) / st.M) st.ρ ∧
          Near (((crd (st.dir i) (dirZ st.P d j) (st.off i 0 w x z)).2.val : ℝ) / st.P) st.ρ) ∧
        (∀ i < n, ∀ j, cls n (s + 2) ≤ j → j < cls n (s + 2) + n → ∀ w x (z : Fin st.Z),
          Near (((crd (dirZ st.P d j) (st.dir i) (st.off i 0 w x z)).1.val : ℝ) / st.P) st.ρ ∧
          Near (((crd (dirZ st.P d j) (st.dir i) (st.off i 0 w x z)).2.val : ℝ) / st.P -
            ((z.val : ℕ) : ℝ) / st.M) st.ρ) ∧
        st.jL = 0 ∧ st.jA = 1 ∧ st.jS = 2 ∧ st.secDig = (fun _ => 0) ∧ (∀ k, st.b k = 1) ∧
        st.ρ = stageDelta / (2 * M * 2 ^ W) ∧ st.Aq = 4 ^ h / (16 * p ^ 2 * P ^ 2) + 1  := by
  set cl : ℕ → ℕ := cls n with hcl
  have hclp : ∀ s, cl s + n ≤ p := by
    intro s
    have : (s % 3) * n ≤ 2 * n := Nat.mul_le_mul_right _ (by omega)
    simp only [hcl, cls]; omega
  have hcld : ∀ s t, s % 3 ≠ t % 3 →
      Disjoint (Set.Ico (cl s) (cl s + n)) (Set.Ico (cl t) (cl t + n)) :=
    fun s t h => disjoint_Ico_class h
  obtain ⟨g0, hg0⟩ := hC (cl 0) (cl 1) (cl 2) (hclp 0) (hclp _) (hclp _)
    (hcld 0 1 (by omega)) (hcld 0 2 (by omega)) (hcld 1 2 (by omega))
  obtain ⟨g1, hg1⟩ := hC (cl 1) (cl 2) (cl 3) (hclp 1) (hclp _) (hclp _)
    (hcld 1 2 (by omega)) (hcld 1 3 (by omega)) (hcld 2 3 (by omega))
  obtain ⟨g2, hg2⟩ := hC (cl 2) (cl 3) (cl 4) (hclp 2) (hclp _) (hclp _)
    (hcld 2 3 (by omega)) (hcld 2 4 (by omega)) (hcld 3 4 (by omega))
  refine ⟨max (max g0 g1) g2, fun h hh₀ s shift τ ordOf hsh => ?_⟩
  have hH : max (max g0 g1) g2 ≤ h := hh₀
  simp only [max_le_iff] at hH
  obtain ⟨⟨H0, H1⟩, H2⟩ := hH
  -- the stage, from the class `s % 3`
  have hcl3 : ∀ a, cl (s % 3 + a) = cl (s + a) := by
    intro a
    simp only [hcl, cls]
    rw [Nat.mod_add_mod]
  have hcl0 : cl (s % 3) = cl s := by simpa using hcl3 0
  rw [← hcl0, ← hcl3 1, ← hcl3 2]
  have hr : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · rw [hr]; exact hg0 h H0 shift τ ordOf hsh
  · rw [hr]; exact hg1 h H1 shift τ ordOf hsh
  · rw [hr]; exact hg2 h H2 shift τ ordOf hsh

/-- Stages of class data with any shifts and older data: for every large level, every class and
all data of an ordinary boundary for younger steps `nstep`, a `ClassStage` carrying them. -/
theorem exists_olderStage {p P M Z : ℕ} {d : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact P.Prime] {W : ℕ}
    {ε : ℝ} {n K : ℕ} (hC : ClassData p P M Z d W ε n K) (h3n : 3 * n ≤ p) :
    ∃ g : ℕ, ∀ h, g ≤ h → ∀ (s : ℕ) (nstep : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (m : ℕ)
      (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ),
      (∀ i < n, ∀ w, shift i w ≤ (2 ^ h / (32 * p * P)) ^ 2) →
      (∀ k < m, (W + 1) / 2 ≤ levE k ∧ levE k < W ∧ IsLevel (levE k) (wordE k)) →
      (∀ k < m, idxE k < 2 ^ h / (32 * p * P)) →
      (∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k') →
      (∀ l, (W + 1) / 2 ≤ l → l < W → ∀ w, IsLevel l w → ∀ x < 2 ^ h / (32 * p * P),
        ∃ k < m, wordE k = w ∧ idxE k = x) →
      (∀ i < n, ∀ l < n, ∀ k < m, 1 / 4 ≤ τ i l k ∧ τ i l k ≤ 1 / 2) →
      (∀ i < n, ∀ l < n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ u ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
          obs (1 * nstep l) (stepFun n (2 ^ h / (32 * p * P)) i)
            (fun w => (((4 ^ h / (16 * p ^ 2 * P ^ 2) + 1) * w : ℕ) : ℤ)) (shift i) (wordE k)
            (idxE k) u =
          obs (1 * nstep l) (stepFun n (2 ^ h / (32 * p * P)) i)
            (fun w => (((4 ^ h / (16 * p ^ 2 * P ^ 2) + 1) * w : ℕ) : ℤ)) (shift i) (wordE k')
            (idxE k') u') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i l k - τ i l k'|) →
      ∃ st : Stage, st.h = h ∧ ClassStage p P M Z d W ε n K s st ∧ OlderData d W n s nstep st ∧
        st.X0 = 2 ^ h / (32 * p * P) ∧ st.step = stepFun n (2 ^ h / (32 * p * P)) ∧
        (∀ i < n, st.shift i = shift i) ∧
        st.Aq = 4 ^ h / (16 * p ^ 2 * P ^ 2) + 1 := by
  classical
  have hD : 0 < 32 * p * P := by
    have := (Fact.out : P.Prime).pos
    have := (Fact.out : p.Prime).pos
    positivity
  set cl : ℕ → ℕ := cls n with hcl
  obtain ⟨g, hg⟩ := hC.classStage h3n
  refine ⟨g, fun h hh₀ s nstep shift m wordE idxE levE τ hsh hlev hidx hdist
    hcomp hτr hτsep => ?_⟩
  set shift' : ℕ → ℕ → ℕ := fun i w => if i < n then shift i w else 0 with hshift'
  have hsh' : ∀ i w, shift' i w ≤ (2 ^ h / (32 * p * P)) ^ 2 := by
    intro i w
    simp only [hshift']
    split_ifs with hi
    · exact hsh i hi w
    · exact Nat.zero_le _
  set ordOf : ℕ → ℕ → ℕ := fun w x =>
    if h : ∃ k, k < m ∧ wordE k = w ∧ idxE k = x then h.choose else 0 with hordOf
  have hord : ∀ k < m, ordOf (wordE k) (idxE k) = k := by
    intro k hk
    have hex : ∃ k', k' < m ∧ wordE k' = wordE k ∧ idxE k' = idxE k := ⟨k, hk, rfl, rfl⟩
    have e : ordOf (wordE k) (idxE k) = hex.choose := by simp only [hordOf, hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    rw [e]
    exact hdist _ q1 _ hk q2 q3
  set τ' : ℕ → ℕ → ℕ → ℝ := fun g j k => τ (g - cl s) (j - cl (s + 1)) k with hτ'
  obtain ⟨st, hst⟩ := hg h hh₀ s shift' τ' ordOf hsh'
  obtain ⟨e_h, e_W, e_n, e_S, e_T, e_P, e_M, e_Z, -, -, e_Cv, e_shift, e_U, e_X, e_rad, e_dir,
    e_lab, e_step, e_stepP, e_frac, off1, off2, e_jL, e_jA, e_jS, e_sec, e_b, e_ρ,
    e_Aq⟩ := hst
  have hsheq : ∀ i < n, st.shift i = shift i := by
    intro i hi
    funext w
    rw [e_shift]
    simp only [hshift', hi, ite_true]
  have hstepeq : st.step = stepFun n (2 ^ h / (32 * p * P)) := by rw [e_step, e_X]
  have off1' : ∀ i < n, ∀ l < n, ∀ k < m, ∀ (z : Fin st.Z),
      Near (((crd (st.dir i) (dirZ st.P d (cls n (s + 1) + l))
        (st.off i 0 (wordE k) (idxE k) z)).1.val : ℝ) / st.P -
        (((z.val : ℕ) : ℝ) + τ i l k) / st.M) st.ρ ∧
      Near (((crd (st.dir i) (dirZ st.P d (cls n (s + 1) + l))
        (st.off i 0 (wordE k) (idxE k) z)).2.val : ℝ) / st.P) st.ρ := by
    intro i hi l hl k hk z
    have := off1 i hi (cls n (s + 1) + l) (Nat.le_add_right _ _) (by omega) (wordE k) (idxE k) z
    simpa only [hτ', hcl, hord k hk, Nat.add_sub_cancel_left] using this
  have hlay : LayoutStage p P M d (cls n s) st :=
    { hP := e_P, hM := e_M, hS := e_S, hT := e_T, hU := e_U, hX := by rw [e_X, e_h],
      hrad := e_rad, hdir := e_dir, hlab := e_lab, hstep := by rw [e_step, e_n],
      hstepP := by rw [e_n]; exact e_stepP, hjL := e_jL, hjA := e_jA, hjS := e_jS,
      hsec := fun i => by rw [e_sec], hb := e_b, hρ := by rw [e_ρ, e_W],
      hshift := by
        intro i hi w
        rw [e_shift, e_X]
        exact hsh' i w }
  refine ⟨st, e_h, ⟨⟨e_W, e_n, e_Cv, e_frac⟩, hlay, e_Z, off2⟩,
    ⟨m, wordE, idxE, levE, τ, hlev, by rw [e_X]; exact hidx, hdist, by rw [e_X]; exact hcomp, hτr,
      ?_, off1'⟩, e_X, hstepeq, hsheq, e_Aq⟩
  intro i hi l hl k hk k' hk' hne hobs
  rw [hsheq i hi, hstepeq, e_Aq] at hobs
  exact hτsep i hi l hl k hk k' hk' hne hobs

/-- Ready stages of every class exist at every large level. -/
theorem exists_readyStage_of {p P M Z : ℕ} {d : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact P.Prime] {W : ℕ}
    {ε : ℝ} {n K : ℕ} (hC : ClassData p P M Z d W ε n K) (hW3 : 3 ≤ W) (h3n : 3 * n ≤ p)
    (hn4 : n ≤ 4 ^ W) :
    ∃ H : ℕ, ∀ h, H ≤ h → ∀ s, ∃ st : Stage, st.h = h ∧ ReadyStage p P M Z d W ε n K s st := by
  have hD : 0 < 32 * p * P := by
    have := (Fact.out : P.Prime).pos
    have := (Fact.out : p.Prime).pos
    positivity
  obtain ⟨g, hg⟩ := exists_olderStage hC h3n
  obtain ⟨h₁, hb⟩ := boundary_hyps_large W n p P hW3 hD
  refine ⟨max g h₁, fun h hh s => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := hb h (le_trans (le_max_right _ _) hh)
  obtain ⟨shift, m, wordE, idxE, levE, τ, hsh, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
    exists_boundary_data W n p P h (4 ^ h / (16 * p ^ 2 * P ^ 2) + 1) hD hn4 b1 b2 b3 b4
  obtain ⟨st, e_h, hc, ho, e_X, -⟩ := hg h (le_trans (le_max_left _ _) hh) s
    (stepFun n (2 ^ (h + W) / (32 * p * P))) shift m wordE idxE levE τ hsh hlev hidx hdist hcomp
    hτr hτsep
  exact ⟨st, e_h, { hc with older := e_h ▸ ho, gap := by rw [e_X, e_h]; exact b3 }⟩

/-- `exists_readyStage_of` with the planes and codes chosen. -/
theorem exists_readyStage (W : ℕ) (hW3 : 3 ≤ W) (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : p.Prime)
    (hp3 : 3 ≤ p) (n K : ℕ) (hn : 2 ≤ n) (h3n : 3 * n ≤ p) (hK : p ≤ K * n) (hn4 : n ≤ 4 ^ W) :
    ∃ (P M Z : ℕ) (d : ℕ → ℤ × ℤ) (hPp : P.Prime), 0 < Z ∧ Z ≤ M ∧
      (haveI := Fact.mk hPp; ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0) ∧
      ∃ H : ℕ, ∀ h, H ≤ h → ∀ s, ∃ st : Stage, st.h = h ∧ ReadyStage p P M Z d W ε n K s st := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, M, Z, d, hPp, -, hZ, hZM, hC⟩ :=
    exists_classData p hp hp3 W (by omega) ε hε n K hn hK 0
  have : Fact P.Prime := ⟨hPp⟩
  exact ⟨P, M, Z, d, hPp, hZ, hZM, hC.1, exists_readyStage_of hC.2 hW3 h3n hn4⟩

/-- **The boundary of two ready stages**: the sum is injective on the retained pairs. -/
theorem ReadyStage.crs_inj {p P M Z : ℕ} {d : ℕ → ℤ × ℤ} {W : ℕ} {ε : ℝ} {n K j : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (h3n : 3 * n ≤ p) (hPp : P.Prime)
    (hdet : haveI := Fact.mk hPp; ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    {s t : Stage} (hs : ReadyStage p P M Z d W ε n K j s)
    (ht : ClassStage p P M Z d W ε n K (j + 1) t) (hh : t.h = s.h + W)
    {μ μ' : s.Mk} {ν ν' : t.Mk} (hc : Stage.Crs s t μ ν) (hc' : Stage.Crs s t μ' ν')
    (hsum : s.val μ + t.val ν = s.val μ' + t.val ν') : μ = μ' ∧ ν = ν' := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, wordE, idxE, levE, τ, hlev, hidx, hdist, hcomp, hτr, hτsep, off1⟩ := hs.older
  have hgap := hs.gap
  have eP : s.P = P := hs.layout.hP
  have eM : s.M = M := hs.layout.hM
  have eW : s.W = W := hs.basic.1
  have en : s.n = n := hs.basic.2.1
  have eh1 : t.h = s.h + s.W := by rw [hh, eW]
  have eX1 : t.X0 = 2 ^ (s.h + W) / (32 * p * P) := by rw [ht.layout.hX, hh]
  have estep : t.step = stepFun n (2 ^ (s.h + W) / (32 * p * P)) := by
    rw [ht.layout.hstep, ht.basic.2.1, eX1]
  have hdet' : ∀ (q : ℕ) [Fact q.Prime], q = P → ∀ i < p, ∀ j < p, i ≠ j →
      det2 (dirZ q d i) (dirZ q d j) ≠ 0 := by
    intro q _ e
    subst e
    exact hdet
  have hs' : LayoutStage p s.P s.M d (cls n j) s := by
    rw [eP, eM]
    exact hs.layout
  have ht' : LayoutStage p s.P s.M d (cls n (j + 1)) t := by
    rw [eP, eM]
    exact ht.layout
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
  refine Stage.crs_inj s t p (cls n j) (cls n (j + 1)) hp3 d hs' ht'
    (by rw [ht.basic.1, eW]) (by rw [ht.basic.2.1, en]) eh1
    (by rw [en]; exact hclp j) (by rw [en]; exact hclp _)
    (by rw [en]; exact hcld) (hdet' _ eP)
    (by rw [eX1]; exact hgap) m wordE idxE levE τ
    (by rw [eW]; exact hlev) hidx hdist (by rw [eW]; exact hcomp)
    (by rw [en]; exact hτr) (by rw [en, estep]; exact hτsep)
    (by rw [en]; exact off1) ?_ hc hc' hsum
  intro l hl i hi w x z
  rw [ht.basic.2.1] at hl
  rw [en] at hi
  exact ht.younger l hl (cls n j + i) (by rw [hcl3]; omega) (by rw [hcl3]; omega) w x z

/-- **A chain of stages of one generation.** See the module docstring. -/
theorem exists_generation (W : ℕ) (hW3 : 3 ≤ W) (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : p.Prime)
    (hp3 : 3 ≤ p) (n K : ℕ) (hn : 2 ≤ n) (h3n : 3 * n ≤ p) (hK : p ≤ K * n) (hn4 : n ≤ 4 ^ W) :
    ∃ H : ℕ, ∀ h₀, H ≤ h₀ → ∃ St : ℕ → Stage,
      (∀ s, (St s).h = h₀ + s * W ∧ (St s).W = W ∧ (St s).n = n ∧ (St s).Cv = 64 * (K : ℝ) ∧
        (St s).frac = 1 / n + 2 * ε) ∧
      (∀ s (μ μ' : (St s).Mk) (ν ν' : (St (s + 1)).Mk), Stage.Crs (St s) (St (s + 1)) μ ν →
        Stage.Crs (St s) (St (s + 1)) μ' ν' →
        (St s).val μ + (St (s + 1)).val ν = (St s).val μ' + (St (s + 1)).val ν' →
        μ = μ' ∧ ν = ν') := by
  classical
  obtain ⟨P, M, Z, d, hPp, -, -, hdet, H, hH⟩ :=
    exists_readyStage W hW3 ε hε p hp hp3 n K hn h3n hK hn4
  refine ⟨H, fun h₀ hh₀ => ?_⟩
  choose St hh hr using fun s => hH (h₀ + s * W) (hh₀.trans (Nat.le_add_right _ _)) s
  refine ⟨St, fun s => ⟨hh s, (hr s).basic⟩, fun s μ μ' ν ν' hc hc' hsum => ?_⟩
  exact (hr s).crs_inj hp hp3 h3n hPp hdet (hr (s + 1)).toClassStage (by rw [hh, hh]; ring) hc hc' hsum

end CillerueloQuasiSidon
