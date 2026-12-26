import Conjectures.CillerueloQuasiSidon.StageOlderOpt
import Mathlib.Tactic

/-!
# The boundary of two ready stages with an options position `2`

`ReadyStageOpt.crs_inj`: the sum is injective on the retained pairs of a `ReadyStageOpt` stage and
the following `CoreClassOpt` stage (`crs_inj_core_opt`); the two stages use the disjoint, pairwise
coprime option steps `Aa`, `Ab`.
-/

open Finset

namespace CillerueloQuasiSidon

lemma opt_hDD (p a n Rd R P : ℕ) (hap : 46 * p ≤ a * n) (hRd16 : Rd ≤ 512 * R ^ 2) :
    64 * (16 * p ^ 2 * P ^ 2 * Rd) ≤ (32 * a * n * P * R) * (32 * a * n * P * R) := by
  have hpq := opt_pq_le p a n Rd R hap hRd16
  have e1 : 64 * (16 * p ^ 2 * P ^ 2 * Rd) = P ^ 2 * (1024 * (p ^ 2 * Rd)) := by ring
  have e2 : (32 * a * n * P * R) * (32 * a * n * P * R) =
      P ^ 2 * (1024 * (a * n * R) ^ 2) := by ring
  rw [e1, e2]
  exact Nat.mul_le_mul_left _ (by omega)

lemma cls_succ_add_two (n j : ℕ) : cls n (j + 1 + 2) = cls n j := by
  unfold cls
  rw [show j + 1 + 2 = j + 3 by ring, Nat.add_mod_right]

lemma cls_add_le (n j p : ℕ) (h3n : 3 * n ≤ p) : cls n j + n ≤ p := by
  have : (j % 3) * n ≤ 2 * n := Nat.mul_le_mul_right _ (by omega)
  unfold cls
  omega

/-- **The boundary of two stages with an options position `2`**: the sum is injective on the
retained pairs. -/
theorem ReadyStageOpt.crs_inj {p a P M Z : ℕ} {d : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact P.Prime]
    {W : ℕ} {ε : ℝ} {n j q Rd R k : ℕ} [Fact q.Prime] {lam : ZMod q}
    (hlam : lam ≠ 0) (hk : 0 < k) (Aa Ab : ℕ → ℕ)
    (hAc : ∀ r < k, 0 < Aa r ∧ Aa r < q) (hAc' : ∀ r < k, 0 < Ab r ∧ Ab r < q) (hRq : R ≤ q)
    (hAco : ∀ r < k, ∀ r' < k, Nat.Coprime (Aa r) (Ab r'))
    (hAaR : ∀ r < k, R ≤ Aa r) (hAbR : ∀ r < k, R ≤ Ab r)
    (hAq : ∀ r < k, ∀ r' < k, (Aa r + Ab r') * R < q)
    (hap : 46 * p ≤ a * n) (hRd16 : Rd ≤ 512 * R ^ 2) (hn2 : 2 ≤ n)
    (hp3 : 3 ≤ p) (h3n : 3 * n ≤ p)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    {bs bt s t : Stage} (hs : ReadyStageOpt p a P M Z d W ε n j q Rd R k lam Aa bs s)
    (ht : CoreClassOpt p a P M Z d W ε n (j + 1) q Rd R k lam Ab bt t) (hh : t.h = s.h + W)
    {μ μ' : s.Mk} {ν ν' : t.Mk} (hc : Stage.Crs s t μ ν) (hc' : Stage.Crs s t μ' ν')
    (hsum : s.val μ + t.val ν = s.val μ' + t.val ν') : μ = μ' ∧ ν = ν' := by
  classical
  obtain ⟨m, wordE, idxE, levE, τ, hlev, hidx, hdist, hcomp, hτr, hτsep, off1⟩ := hs.older
  have hgap := hs.gap
  obtain ⟨shs, hos⟩ := hs.opt
  obtain ⟨sht, hot⟩ := ht.opt
  have hRd := hos.hRd
  have eW : s.W = W := hs.hW
  have en : s.n = n := hs.hn
  have tn : t.n = n := ht.hn
  have hsP : s.P = P := hos.hP.trans hs.lay.hP
  have hsM : s.M = M := hos.hM.trans hs.lay.hM
  have hdet' : ∀ (r : ℕ) [Fact r.Prime], r = P → ∀ i < p, ∀ j < p, i ≠ j →
      det2 (dirZ r d i) (dirZ r d j) ≠ 0 := by
    intro r _ e
    subst e
    exact hdet
  have hcl3 := cls_succ_add_two n j
  have hcld : Disjoint (Set.Ico (cls n j) (cls n j + n))
      (Set.Ico (cls n (j + 1)) (cls n (j + 1) + n)) :=
    disjoint_Ico_class (by omega)
  have hDpos : 0 < 32 * a * n * P * R := by
    have := (Fact.out : P.Prime).pos
    have : 0 < a := opt_a_pos (Fact.out : p.Prime).pos hap
    have : 0 < R := by
      rcases Nat.eq_zero_or_pos R with e | e
      · exfalso
        have hq := (Fact.out : q.Prime).pos
        rw [e] at hRd16
        simp at hRd16
        omega
      · exact e
    positivity
  have tX : t.X0 = 2 ^ (s.h + W) / (32 * a * n * P * R) := by rw [ht.hX, hh]
  have hUs : s.U₂ = 16 * p ^ 2 * P ^ 2 * Rd := by rw [hos.hU₂, hs.lay.hU]
  refine crs_inj_core_opt s t bs bt p P M (cls n j) (cls n (j + 1)) q Rd k R (32 * a) hp3 d lam
    hlam hk Aa Ab hAc hAc' hRq hAco hAaR hAbR hAq hs.lay ht.lay hos hot
    (by rw [ht.hW, eW]) (by rw [tn, en]) (by rw [hh, eW]) (by rw [en]; exact cls_add_le n j p h3n)
    (by rw [en]; exact cls_add_le n _ p h3n) (by rw [en]; exact hcld) hdet
    (32 * a * n * P * R) t.X0 ?_ ?_ (by rw [tX]; exact hgap) ?_ ?_ ?_ ?_ le_rfl
    m wordE idxE levE τ (by rw [eW]; exact hlev) hidx hdist (by rw [eW]; exact hcomp)
    (by rw [en]; exact hτr) ?_ ?_ ?_ hc hc' hsum
  · rw [hUs]
    exact opt_hDD p a n Rd R P hap hRd16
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
