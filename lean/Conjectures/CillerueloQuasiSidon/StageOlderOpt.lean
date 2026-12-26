import Conjectures.CillerueloQuasiSidon.StageReadyOpt
import Mathlib.Tactic

/-!
# The stages of a generation with options position `2` and given older data

`exists_olderStageOpt` is `exists_olderStage` for the `Stage.optify` of the stages of the layout of
`exists_stage`: for every large level, every class and all data of an ordinary boundary there is a
`CoreClassOpt` stage carrying them (`OlderData`).
-/

open Finset

namespace CillerueloQuasiSidon

set_option maxHeartbeats 4000000 in
/-- **Stages with an options position, any shifts and older data.** -/
theorem exists_olderStageOpt {p P M Z : ℕ} {d : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact P.Prime] {W : ℕ}
    {ε : ℝ} {n K : ℕ} (hC : ClassData p P M Z d W ε n K) (h3n : 3 * n ≤ p) (hp3 : 3 ≤ p)
    (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k)
    (hRpos : 0 < R) (hRq : R ≤ q) (hRd : 2 * q ≤ Rd) (A : ℕ → ℕ)
    (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (a : ℕ) (hap : 46 * p ≤ a * n) (hRd16 : Rd ≤ 512 * R ^ 2) :
    ∃ g : ℕ, ∀ h, g ≤ h → ∀ (s : ℕ) (nstep : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (m : ℕ)
      (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ),
      (∀ i < n, ∀ w, shift i w ≤ (2 ^ h / (32 * a * n * P * R)) ^ 2) →
      (∀ k < m, (W + 1) / 2 ≤ levE k ∧ levE k < W ∧ IsLevel (levE k) (wordE k)) →
      (∀ k < m, idxE k < 2 ^ h / (32 * a * n * P * R)) →
      (∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k') →
      (∀ l, (W + 1) / 2 ≤ l → l < W → ∀ w, IsLevel l w → ∀ x < 2 ^ h / (32 * a * n * P * R),
        ∃ k < m, wordE k = w ∧ idxE k = x) →
      (∀ i < n, ∀ l < n, ∀ k < m, 1 / 4 ≤ τ i l k ∧ τ i l k ≤ 1 / 2) →
      (∀ i < n, ∀ l < n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ u ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
          obs (1 * nstep l) (stepFun n (2 ^ h / (32 * a * n * P * R)) i)
            (fun w => (((4 ^ h / (16 * p ^ 2 * P ^ 2 * Rd) + 1) * w : ℕ) : ℤ)) (shift i)
            (wordE k) (idxE k) u =
          obs (1 * nstep l) (stepFun n (2 ^ h / (32 * a * n * P * R)) i)
            (fun w => (((4 ^ h / (16 * p ^ 2 * P ^ 2 * Rd) + 1) * w : ℕ) : ℤ)) (shift i)
            (wordE k') (idxE k') u') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i l k - τ i l k'|) →
      ∃ b u : Stage, u.h = h ∧ CoreClassOpt p a P M Z d W ε n s q Rd R k lam A b u ∧
        OlderData d W n s nstep u ∧ (∀ i < n, u.shift i = shift i) := by
  classical
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hP0 : 0 < P := (Fact.out : P.Prime).pos
  have hapos : 0 < a := opt_a_pos hp0 hap
  set cl : ℕ → ℕ := cls n with hcl
  have hclp : ∀ s, cl s + n ≤ p := by
    intro s
    have : (s % 3) * n ≤ 2 * n := Nat.mul_le_mul_right _ (by omega)
    simp only [hcl, cls]; omega
  have hcld : ∀ s t, s % 3 ≠ t % 3 →
      Disjoint (Set.Ico (cl s) (cl s + n)) (Set.Ico (cl t) (cl t + n)) :=
    fun s t h => disjoint_Ico_class h
  obtain ⟨g0, hg0⟩ := hC.baseStage (cl 0) (cl 1) (cl 2) (hclp 0) (hclp _) (hclp _)
    (hcld 0 1 (by omega)) (hcld 0 2 (by omega)) (hcld 1 2 (by omega))
  obtain ⟨g1, hg1⟩ := hC.baseStage (cl 1) (cl 2) (cl 3) (hclp 1) (hclp _) (hclp _)
    (hcld 1 2 (by omega)) (hcld 1 3 (by omega)) (hcld 2 3 (by omega))
  obtain ⟨g2, hg2⟩ := hC.baseStage (cl 2) (cl 3) (cl 4) (hclp 2) (hclp _) (hclp _)
    (hcld 2 3 (by omega)) (hcld 2 4 (by omega)) (hcld 3 4 (by omega))
  obtain ⟨N₀, hN₀⟩ := many_primes n
  refine ⟨max (max (max g0 g1) g2) (32 * a * n * 1 * P * (1 * R) * (N₀ + 1)),
    fun h hh s nstep shift m wordE idxE levE τ hsh hlev hidx hdist hcomp hτr hτsep => ?_⟩
  have hH : max (max g0 g1) g2 ≤ h ∧ 32 * a * n * 1 * P * (1 * R) * (N₀ + 1) ≤ h := by
    simp only [max_le_iff] at hh
    obtain ⟨⟨⟨H0, H1⟩, H2⟩, H3⟩ := hh
    exact ⟨max_le (max_le H0 H1) H2, H3⟩
  obtain ⟨hH1, hH3⟩ := hH
  simp only [max_le_iff] at hH1
  obtain ⟨⟨H0, H1⟩, H2⟩ := hH1
  set shift' : ℕ → ℕ → ℕ := fun i w => if i < n then shift i w else 0 with hshift'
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
  have hcl3 : ∀ a, cl (s % 3 + a) = cl (s + a) := by
    intro a
    simp only [hcl, cls]
    rw [Nat.mod_add_mod]
  have hcl0 : cl (s % 3) = cl s := by simpa using hcl3 0
  have hbaseAll : ∀ (τ'' : ℕ → ℕ → ℕ → ℝ) (ordOf' : ℕ → ℕ → ℕ),
      ∃ st, BaseStage p P M Z d W ε n K (cl s) (cl (s + 1)) (cl (s + 2)) h τ'' ordOf' st := by
    intro τ'' ordOf'
    rw [← hcl0, ← hcl3 1, ← hcl3 2]
    have hr : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
    rcases hr with hr | hr | hr
    · rw [hr]; exact hg0 h H0 τ'' ordOf'
    · rw [hr]; exact hg1 h H1 τ'' ordOf'
    · rw [hr]; exact hg2 h H2 τ'' ordOf'
  obtain ⟨b, e_h, e_W, e_n, e_Z, e_ε, e_X, core, o1, o2, e_Aq, e_Cv, e_frac⟩ :=
    hbaseAll τ' ordOf
  have hsh' : ∀ i w, shift' i w ≤ (2 ^ b.h / (32 * a * b.n * P * R)) ^ 2 := by
    intro i w
    rw [e_h, e_n]
    simp only [hshift']
    split_ifs with hi
    · exact hsh i hi w
    · exact Nat.zero_le _
  obtain ⟨u, hu, huX, hustep⟩ := exists_optify_core core hp3 q Rd lam hlam R k hk hRpos hRq hRd A hco hAR
    hAq a (by rw [e_n]; exact hap) hRd16 (by rw [e_X, e_h]) N₀ (fun N hN => by rw [e_n]; exact hN₀ N hN)
    (by rw [e_n, e_h]; exact le_trans hH3 (Nat.lt_two_pow_self).le) shift' hsh'
  have uh : u.h = h := hu.hh.trans e_h
  have un : u.n = n := hu.hn.trans e_n
  have uX : u.X0 = 2 ^ h / (32 * a * n * P * R) := by rw [huX, e_h, e_n]
  have ustep : u.step = stepFun n (2 ^ h / (32 * a * n * P * R)) := by
    rw [hu.hstep, ← hu.hX0, uX, e_n]
  have hAqu : u.Aq = 4 ^ h / (16 * p ^ 2 * P ^ 2 * Rd) + 1 := by
    rw [hu.hAq, core.hU, e_h]
  have hsheq : ∀ i < n, u.shift i = shift i := by
    intro i hi
    rw [hu.hshiftEq]
    simp only [hshift', hi, ite_true]
  have hoT : OffTo d (cl s) (cl (s + 1)) n n 1 τ' ordOf u :=
    hu.offTo (fun i hi σ hσ => (Nat.lt_one_iff.1 hσ) ▸ o1 i hi)
  have hoF : OffFrom d (cl (s + 2)) n n 1 u :=
    hu.offFrom (fun i hi σ hσ => (Nat.lt_one_iff.1 hσ) ▸ o2 i hi)
  have hclass : CoreClassOpt p a P M Z d W ε n s q Rd R k lam A b u :=
    { lay := core
      opt := ⟨shift', hu⟩
      hW := hu.hW.trans e_W
      hn := un
      hCv := hu.hCv
      hfrac := by rw [hu.hfrac, e_frac, e_n]
      hZ := hu.hZ.trans e_Z
      hX := by rw [uX, uh]
      hstep := by rw [ustep, uX]
      hstepP := fun i hi => hustep i (by rw [e_n]; exact hi)
      hshift := by
        intro i hi w
        rw [hsheq i hi, uX]
        exact hsh i hi w
      hAq := by rw [uh]; exact hAqu
      younger := fun i hi l hl1 hl2 w x z => hoF i hi 0 (by omega) l hl1 hl2 w x z }
  refine ⟨b, u, uh, hclass, ⟨m, wordE, idxE, levE, τ, hlev, ?_, hdist, ?_, hτr, ?_, ?_⟩, hsheq⟩
  · intro k hk
    rw [uX]
    exact hidx k hk
  · intro l hl1 hl2 w hw x hx
    rw [uX] at hx
    exact hcomp l hl1 hl2 w hw x hx
  · intro i hi l hl k hk k' hk' hne hobs
    rw [hsheq i hi, ustep, hAqu] at hobs
    exact hτsep i hi l hl k hk k' hk' hne hobs
  · intro i hi l hl k hk z
    have := hoT i hi 0 (by omega) (cl (s + 1) + l) (by omega) (by omega) (wordE k) (idxE k) z
    simp only [hτ', Nat.add_sub_cancel_left, hord k hk] at this
    exact this

set_option maxHeartbeats 1000000 in
/-- **Ready stages with an options position exist at every large level**, of every class. -/
theorem exists_readyStageOpt {p P M Z : ℕ} {d : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact P.Prime] {W : ℕ}
    {ε : ℝ} {n K : ℕ} (hC : ClassData p P M Z d W ε n K) (hW3 : 3 ≤ W) (hn : 2 ≤ n)
    (h3n : 3 * n ≤ p) (hp3 : 3 ≤ p) (hn4 : n ≤ 4 ^ W)
    (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k)
    (hRpos : 0 < R) (hRq : R ≤ q) (hRd : 2 * q ≤ Rd) (A : ℕ → ℕ)
    (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (a : ℕ) (hap : 46 * p ≤ a * n) (hRd16 : Rd ≤ 512 * R ^ 2) :
    ∃ H : ℕ, ∀ h, H ≤ h → ∀ s, ∃ b u : Stage, u.h = h ∧
      ReadyStageOpt p a P M Z d W ε n s q Rd R k lam A b u := by
  classical
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hP0 : 0 < P := (Fact.out : P.Prime).pos
  have hapos : 0 < a := opt_a_pos hp0 hap
  have hDpos : 0 < 32 * a * (n * P * R) := by positivity
  have hE : 32 * a * (n * P * R) = 32 * a * n * P * R := by ring
  obtain ⟨g, hg⟩ := exists_olderStageOpt hC h3n hp3 q Rd lam hlam R k hk hRpos hRq hRd A hco hAR hAq a
    hap hRd16
  obtain ⟨h₁, hb⟩ := boundary_hyps_large W n a (n * P * R) hW3 hDpos
  refine ⟨max g h₁, fun h hh s => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := hb h (le_trans (le_max_right _ _) hh)
  obtain ⟨shift, m, wordE, idxE, levE, τ, hsh, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
    exists_boundary_data W n a (n * P * R) h (4 ^ h / (16 * p ^ 2 * P ^ 2 * Rd) + 1) hDpos
      hn4 b1 b2 b3 b4
  rw [hE] at hsh hidx hcomp hτsep b3
  obtain ⟨b, u, uh, hc, ho, -⟩ := hg h (le_trans (le_max_left _ _) hh) s
    (stepFun n (2 ^ (h + W) / (32 * a * n * P * R))) shift m wordE idxE levE τ hsh hlev hidx hdist
    hcomp hτr hτsep
  have hold : OlderData d W n s (stepFun n (2 ^ (u.h + W) / (32 * a * n * P * R))) u := by
    rw [uh]; exact ho
  have hgap : 4 * u.X0 < 2 ^ (u.h + W) / (32 * a * n * P * R) := by
    rw [hc.hX, uh]; exact b3
  exact ⟨b, u, uh, { toCoreClassOpt := hc, older := hold, gap := hgap }⟩


end CillerueloQuasiSidon
