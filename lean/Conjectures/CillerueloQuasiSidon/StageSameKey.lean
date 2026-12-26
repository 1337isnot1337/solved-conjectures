import Conjectures.CillerueloQuasiSidon.StageSameOpt
import Conjectures.CillerueloQuasiSidon.StageKeyBoundaryC
import Mathlib.Tactic

/-!
# `crs_inj_same_opt` from `crs_inj_key_c`

The boundary of two stages of the layout with the options position `2`, with the injectivity
bookkeeping done by `Stage.crs_inj_key_c`; only the decoding of the lower positions is proved here.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

/-- **Injectivity on the retained pairs of an ordinary boundary between two stages of the layout
after the stage with two labels, with an options position `2`.** See the module docstring. -/
theorem crs_inj_same_key (a b : Stage) (p L n ca cb m0 m0' Nd : ℕ) (Rad : ℕ → ℕ) (kA kQ : ℕ)
    (hkA : kA = 1 ∨ kA = 3) (hkQ : kQ = 1 ∨ kQ = 3) (hkAQ : kA ≠ kQ)
    [Fact p.Prime] [Fact L.Prime]
    (d : ℕ → ℤ × ℤ) (hL3 : 3 ≤ L)
    (hmp : m0 + n ≤ p) (hmp' : m0' + b.n ≤ p) (hm0 : m0 + n ≤ m0')
    (hcl : ca + n ≤ cb) (hcbL : cb + b.n ≤ L)
    (hna : a.n = n) (hSa : a.S = 1) (hSb : b.S = 1)
    (hP : b.P = a.P) (hM : b.M = a.M) (hU : b.U₂ = a.U₂)
    (hTa : a.T = 6) (hTb : b.T = 6)
    (hrada : a.rad = Rad) (hradb : b.rad = Rad)
    (hjLa : a.jL = 4) (hjAa : a.jA = kA) (hjSa : a.jS = 5)
    (hjLb : b.jL = 4) (hjAb : b.jA = kA) (hjSb : b.jS = 5)
    (hlaba : ∀ i, a.labDig i = ptPack L (labelPt (((ca + i : ℕ)) : ZMod L)))
    (hlabb : ∀ j, b.labDig j = ptPack L (labelPt (((cb + j : ℕ)) : ZMod L)))
    (hba0 : a.b 0 = p) (hba : ∀ k, k ≠ 0 → k ≠ kQ → k ≠ 2 → a.b k = 1)
    (hbb0 : b.b 0 = p) (hbb : ∀ k, k ≠ 0 → k ≠ kQ → k ≠ 2 → b.b k = 1)
    (hdga : ∀ i x, a.dg 0 i x = Stage.lineDigit p (m0 + i) x)
    (hdgb : ∀ j x, b.dg 0 j x = Stage.lineDigit p (m0' + j) x)
    (hdec3 : ∀ i < n, ∀ j < b.n, ∀ x x', x < a.b kQ → x' < a.b kQ → ∀ y y', y < b.b kQ →
      y' < b.b kQ → a.dg kQ i x + b.dg kQ j y = a.dg kQ i x' + b.dg kQ j y' → x = x' ∧ y = y')
    (hdecD : ∀ i < n, ∀ j < b.n, ∀ x x', x < a.b 2 → x' < a.b 2 → ∀ y y', y < b.b 2 →
      y' < b.b 2 → a.dg 2 i x + b.dg 2 j y = a.dg 2 i x' + b.dg 2 j y' → x = x' ∧ y = y')
    (hdira : ∀ i, a.dir i = dirZ a.P d (ca + i)) (hdirb : ∀ j, b.dir j = dirZ b.P d (cb + j))
    (hρa : a.ρ = stageDelta / (2 * a.M * 2 ^ a.W))
    (hρb : b.ρ = a.ρ)
    (hNd : cb + b.n ≤ Nd)
    (hdet : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ a.P d i) (dirZ a.P d j) ≠ 0)
    (D X1 : ℕ) (hDD : 64 * a.U₂ ≤ D * D) (hBq : 4 ^ (a.h + a.W) ≤ a.U₂ * b.Aq)
    (hX1 : X1 * D ≤ 2 ^ (a.h + a.W)) (hgap : 4 * a.X0 < X1)
    (hst : ∀ i < n, (a.step i).Prime ∧ a.step i ≤ 4 * a.X0)
    (hst' : ∀ j < b.n, (b.step j).Prime ∧ X1 < b.step j ∧ b.step j ≤ 4 * X1)
    (hsh : ∀ i < n, ∀ w, a.shift i w ≤ a.X0 ^ 2)
    (hsh' : ∀ j < b.n, ∀ w, b.shift j w ≤ X1 ^ 2) (hXt : b.X0 ≤ X1)
    (m : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
    (hlev : ∀ k < m, (a.W + 1) / 2 ≤ levE k ∧ levE k < a.W ∧ IsLevel (levE k) (wordE k))
    (hidx : ∀ k < m, idxE k < a.X0)
    (hdist : ∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k')
    (hcomp : ∀ l, (a.W + 1) / 2 ≤ l → l < a.W → ∀ w, IsLevel l w → ∀ x < a.X0,
      ∃ k < m, wordE k = w ∧ idxE k = x)
    (hτr : ∀ i < n, ∀ j < b.n, ∀ k < m, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2)
    (hτsep : ∀ i < n, ∀ j < b.n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ u ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
          obs (1 * b.step j) (a.step i) (fun w => ((a.Aq * w : ℕ) : ℤ)) (a.shift i) (wordE k)
            (idxE k) u =
          obs (1 * b.step j) (a.step i) (fun w => ((a.Aq * w : ℕ) : ℤ)) (a.shift i) (wordE k')
            (idxE k') u') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|)
    (hoffs : ∀ i < n, ∀ σ < a.S, ∀ j < b.n, ∀ k < m, ∀ (z : Fin a.Z),
      Near (((crd (a.dir i) (dirZ a.P d (cb + j)) (a.off i σ (wordE k) (idxE k) z)).1.val : ℝ) /
        a.P - (((z.val : ℕ) : ℝ) + τ i j k) / a.M) a.ρ ∧
      Near (((crd (a.dir i) (dirZ a.P d (cb + j)) (a.off i σ (wordE k) (idxE k) z)).2.val : ℝ) /
        a.P) a.ρ)
    (hofft : ∀ j < b.n, ∀ i < n, ∀ w x (z : Fin b.Z),
      Near (((crd (dirZ b.P d (ca + i)) (b.dir j) (b.off j 0 w x z)).1.val : ℝ) / b.P) b.ρ ∧
      Near (((crd (dirZ b.P d (ca + i)) (b.dir j) (b.off j 0 w x z)).2.val : ℝ) / b.P -
        ((z.val : ℕ) : ℝ) / b.M) b.ρ)
    {μ μ' : a.Mk} {ν ν' : b.Mk} (hc : Crs a b μ ν) (hc' : Crs a b μ' ν')
    (hsum : a.val μ + b.val ν = a.val μ' + b.val ν') : μ = μ' ∧ ν = ν' := by
  classical
  have : Fact a.P.Prime := ⟨a.hP⟩
  have : Fact b.P.Prime := ⟨b.hP⟩
  have : NeZero a.M := ⟨a.hM.ne'⟩
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero L := ⟨(Fact.out : L.Prime).ne_zero⟩
  have hn2 : 2 ≤ n := by have := a.hn; omega
  have hnpos : 0 < n := by omega
  -- the enumeration of the old inputs
  set ordOf : ℕ → ℕ → ℕ := fun w x =>
    if h : ∃ k, k < m ∧ wordE k = w ∧ idxE k = x then h.choose else 0 with hordOf
  have hord_spec : ∀ α (μ : a.Mk), (a.W + 1) / 2 ≤ α → α < a.W → μ ∈ a.marks α →
      ordOf μ.2.1 μ.2.2.1 < m ∧ wordE (ordOf μ.2.1 μ.2.2.1) = μ.2.1 ∧
        idxE (ordOf μ.2.1 μ.2.2.1) = μ.2.2.1 ∧ levE (ordOf μ.2.1 μ.2.2.1) = α := by
    intro α μ ha1 ha2 hμ
    rw [a.mem_marks] at hμ
    obtain ⟨k, hk, e1, e2⟩ := hcomp α ha1 ha2 _ hμ.2.2.1 _ hμ.2.2.2.1
    have hex : ∃ k, k < m ∧ wordE k = μ.2.1 ∧ idxE k = μ.2.2.1 := ⟨k, hk, e1, e2⟩
    have e : ordOf μ.2.1 μ.2.2.1 = hex.choose := by simp only [hordOf, hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    rw [e]
    refine ⟨q1, q2, q3, ?_⟩
    have := (hlev _ q1).2.2
    rw [q2] at this
    exact isLevel_unique this hμ.2.2.1
  have hmodn : ∀ i σ : ℕ, i < n → (i + n * σ) % n = i := by
    intro i σ hi
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have hdivn : ∀ i σ : ℕ, i < n → (i + n * σ) / n = σ := by
    intro i σ hi
    rw [Nat.add_mul_div_left _ _ hnpos, Nat.div_eq_of_lt hi, zero_add]
  have hlabinj : ∀ i σ i' σ' : ℕ, i < n → i' < n → i + n * σ = i' + n * σ' → i = i' ∧ σ = σ' := by
    intro i σ i' σ' hi hi' h
    exact ⟨by rw [← hmodn i σ hi, h, hmodn i' σ' hi'], by rw [← hdivn i σ hi, h, hdivn i' σ' hi']⟩
  -- facts on a retained pair
  have facts : ∀ (μ : a.Mk) (ν : b.Mk), Crs a b μ ν →
      ∃ α β, (a.W + 1) / 2 ≤ α ∧ α < a.W ∧ μ ∈ a.marks α ∧ β < b.W ∧ ν ∈ b.marks β ∧
        μ.1.1 < n ∧ μ.1.2.1 < a.S ∧ ν.1.1 < b.n ∧ ν.1.2.1 = 0 := by
    rintro μ ν ⟨⟨α, h1, h2, h3⟩, β, hβ, h4⟩
    have q1 := a.mem_marks.1 h3
    have q2 := b.mem_marks.1 h4
    refine ⟨α, β, h1, h2, h3, hβ, h4, by rw [← hna]; exact q1.1, q1.2.1, q2.1, ?_⟩
    have := q2.2.1
    rw [hSb] at this
    omega
  -- the digits of the lower positions
  have hra : ∀ k, a.rad k = Rad k := fun k => by rw [hrada]
  have hrb : ∀ k, b.rad k = Rad k := fun k => by rw [hradb]
  have hT0a : 0 < a.T := by omega
  have hT0b : 0 < b.T := by omega
  have hT3a : kQ < a.T := by omega
  have hT3b : kQ < b.T := by omega
  have hdA0 : ∀ μ : a.Mk, a.digit μ 0 =
      Stage.lineDigit p (m0 + μ.1.1) (μ.2.2.2.2 ⟨0, hT0a⟩) := by
    intro μ
    rw [a.digit_other μ hT0a (by omega) (by omega) (by omega), hdga]
  have hdA1 : ∀ μ : a.Mk, a.digit μ kA = ptPack a.P (a.pt μ) := by
    intro μ
    have := a.digit_jA μ
    rwa [hjAa] at this
  have hdA4 : ∀ μ : a.Mk, a.digit μ 4 = ptPack L (labelPt (((ca + μ.1.1 : ℕ)) : ZMod L)) := by
    intro μ
    have := a.digit_jL μ
    rw [hjLa] at this
    rw [this, hlaba]
  have hT2a : 2 < a.T := by omega
  have hT2b : 2 < b.T := by omega
  have hdA2 : ∀ μ : a.Mk, a.digit μ 2 = a.dg 2 μ.1.1 (μ.2.2.2.2 ⟨2, hT2a⟩) := fun μ =>
    a.digit_other μ hT2a (by omega) (by omega) (by omega)
  have hdB4 : ∀ ν : b.Mk, b.digit ν 4 = ptPack L (labelPt (((cb + ν.1.1 : ℕ)) : ZMod L)) := by
    intro ν
    have := b.digit_jL ν
    rw [hjLb] at this
    rw [this, hlabb]
  have hdB1 : ∀ ν : b.Mk, b.digit ν kA = ptPack b.P (b.pt ν) := by
    intro ν
    have := b.digit_jA ν
    rwa [hjAb] at this
  have hdB2 : ∀ ν : b.Mk, b.digit ν 2 = b.dg 2 ν.1.1 (ν.2.2.2.2 ⟨2, hT2b⟩) := fun ν =>
    b.digit_other ν hT2b (by omega) (by omega) (by omega)
  have hdA3 : ∀ μ : a.Mk, a.digit μ kQ = a.dg kQ μ.1.1 (μ.2.2.2.2 ⟨kQ, hT3a⟩) := fun μ =>
    a.digit_other μ hT3a (by omega) (by omega) (by omega)
  have hdB3 : ∀ ν : b.Mk, b.digit ν kQ = b.dg kQ ν.1.1 (ν.2.2.2.2 ⟨kQ, hT3b⟩) := fun ν =>
    b.digit_other ν hT3b (by omega) (by omega) (by omega)
  have hdB0 : ∀ ν : b.Mk, b.digit ν 0 =
      Stage.lineDigit p (m0' + ν.1.1) (ν.2.2.2.2 ⟨0, hT0b⟩) := by
    intro ν
    rw [b.digit_other ν hT0b (by omega) (by omega) (by omega), hdgb]
  -- decoding of the lower positions
  have h2L : (2 : ZMod L) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod L) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hlowa : ∀ μ : a.Mk, a.lower μ = pack (Rad) (a.digit μ) 6 := by
    intro μ; unfold Stage.lower; rw [hTa, hrada]
  have hlowb : ∀ ν : b.Mk, b.lower ν = pack (Rad) (b.digit ν) 6 := by
    intro ν; unfold Stage.lower; rw [hTb, hradb]
  have hinjL : Set.InjOn (fun g : ℕ => (g : ZMod L))
      (Set.Ico ca (ca + n) ∪ Set.Ico cb (cb + b.n)) := by
    have hlt : ∀ x ∈ Set.Ico ca (ca + n) ∪ Set.Ico cb (cb + b.n), x < L := by
      intro x hx
      rcases hx with hx | hx <;> simp only [Set.mem_Ico] at hx <;> omega
    intro x hx y hy hxy
    have := (ZMod.natCast_eq_natCast_iff' x y L).1 hxy
    rwa [Nat.mod_eq_of_lt (hlt x hx), Nat.mod_eq_of_lt (hlt y hy)] at this
  have hdisjL : Disjoint (Set.Ico ca (ca + n)) (Set.Ico cb (cb + b.n)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_Ico] at h1 h2
    omega
  have dec : ∀ (μ μ' : a.Mk) (ν ν' : b.Mk), Crs a b μ ν → Crs a b μ' ν' →
      a.lower μ + b.lower ν = a.lower μ' + b.lower ν' →
      μ.1.1 = μ'.1.1 ∧ μ.1.2.1 = μ'.1.2.1 ∧ ν.1.1 = ν'.1.1 ∧
      μ.2.2.2.2 ⟨0, hT0a⟩ = μ'.2.2.2.2 ⟨0, hT0a⟩ ∧
      ν.2.2.2.2 ⟨0, hT0b⟩ = ν'.2.2.2.2 ⟨0, hT0b⟩ ∧
      a.pt μ + castPt hP (b.pt ν) = a.pt μ' + castPt hP (b.pt ν') ∧
      μ.2.2.2.2 ⟨kQ, hT3a⟩ = μ'.2.2.2.2 ⟨kQ, hT3a⟩ ∧
      ν.2.2.2.2 ⟨kQ, hT3b⟩ = ν'.2.2.2.2 ⟨kQ, hT3b⟩ ∧
      μ.2.2.2.2 ⟨2, hT2a⟩ = μ'.2.2.2.2 ⟨2, hT2a⟩ ∧
      ν.2.2.2.2 ⟨2, hT2b⟩ = ν'.2.2.2.2 ⟨2, hT2b⟩ := by
    intro μ μ' ν ν' hc hc' hlow
    obtain ⟨α, β, -, ha, hμ, hb, hν, hi, hσ, hj, hσν⟩ := facts μ ν hc
    obtain ⟨α', β', -, ha', hμ', hb', hν', hi', hσ', hj', hσν'⟩ := facts μ' ν' hc'
    have hva : a.Valid μ := ⟨α, ha, hμ⟩
    have hva' : a.Valid μ' := ⟨α', ha', hμ'⟩
    have hvb : b.Valid ν := ⟨β, hb, hν⟩
    have hvb' : b.Valid ν' := ⟨β', hb', hν'⟩
    have sm : ∀ (μ : a.Mk) (ν : b.Mk), a.Valid μ → b.Valid ν →
        ∀ k < 6, a.digit μ k + b.digit ν k < Rad k := by
      intro μ ν hμ hν k hk
      have h1 := a.digit_double_lt hμ k (by omega)
      have h2 := b.digit_double_lt hν k (by omega)
      rw [hra] at h1
      rw [hrb] at h2
      omega
    have hd := pack_add_digits (Rad) (a.digit μ) (b.digit ν) (a.digit μ')
      (b.digit ν') 6 (sm μ ν hva hvb) (sm μ' ν' hva' hvb')
      (by rw [← hlowa, ← hlowb, ← hlowa, ← hlowb]; exact hlow)
    -- position 4: the principal labels of `a` and `b`
    have e3 := hd 4 (by norm_num)
    rw [hdA4, hdB4, hdA4, hdB4] at e3
    have mem1 : ∀ i < n, ca + i ∈ Set.Ico ca (ca + n) ∪ Set.Ico cb (cb + b.n) :=
      fun i hi => Or.inl (by simp only [Set.mem_Ico]; omega)
    have mem2 : ∀ j < b.n, cb + j ∈ Set.Ico ca (ca + n) ∪ Set.Ico cb (cb + b.n) :=
      fun j hj => Or.inr (by simp only [Set.mem_Ico]; omega)
    have l3 := labelPt_decode h2L (fun g : ℕ => (g : ZMod L)) _ hinjL (mem1 _ hi) (mem2 _ hj)
      (mem1 _ hi') (mem2 _ hj') (ptPack_add_decode e3)
    obtain ⟨c1, c2⟩ := classes_of_unordered _ _ hdisjL (by simp only [Set.mem_Ico]; omega)
      (by simp only [Set.mem_Ico]; omega) (by simp only [Set.mem_Ico]; omega)
      (by simp only [Set.mem_Ico]; omega) l3
    have hii : μ.1.1 = μ'.1.1 := by omega
    have hjj : ν.1.1 = ν'.1.1 := by omega
    have hss : μ.1.2.1 = μ'.1.2.1 := by omega
    -- position 0: the two points on the lines of different slopes
    have e0 := hd 0 (by norm_num)
    rw [hdA0, hdB0, hdA0, hdB0, ← hii, ← hjj] at e0
    unfold Stage.lineDigit at e0
    have d0 := ptPack_add_decode e0
    have k1 := congrArg Prod.fst d0
    have k2 := congrArg Prod.snd d0
    simp only [Prod.fst_add, Prod.snd_add] at k1 k2
    have hcb : ν.2.2.2.2 ⟨0, hT0b⟩ < p := by
      have := (b.mem_marks.1 hν).2.2.2.2.2 ⟨0, hT0b⟩
      rwa [hbb0] at this
    have hcb' : ν'.2.2.2.2 ⟨0, hT0b⟩ < p := by
      have := (b.mem_marks.1 hν').2.2.2.2.2 ⟨0, hT0b⟩
      rwa [hbb0] at this
    have hca : μ.2.2.2.2 ⟨0, hT0a⟩ < p := by
      have := (a.mem_marks.1 hμ).2.2.2.2.2 ⟨0, hT0a⟩
      rwa [hba0] at this
    have hca' : μ'.2.2.2.2 ⟨0, hT0a⟩ < p := by
      have := (a.mem_marks.1 hμ').2.2.2.2.2 ⟨0, hT0a⟩
      rwa [hba0] at this
    have hne : (((m0 + μ.1.1 : ℕ)) : ZMod p) - (((m0' + ν.1.1 : ℕ)) : ZMod p) ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      have h' := (ZMod.natCast_eq_natCast_iff' _ _ p).1 h
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
      omega
    have hx0 : (((μ.2.2.2.2 ⟨0, hT0a⟩ : ℕ)) : ZMod p) = ((μ'.2.2.2.2 ⟨0, hT0a⟩ : ℕ) : ZMod p) := by
      have hprod : ((((m0 + μ.1.1 : ℕ)) : ZMod p) - (((m0' + ν.1.1 : ℕ)) : ZMod p)) *
          (((μ.2.2.2.2 ⟨0, hT0a⟩ : ℕ) : ZMod p) - ((μ'.2.2.2.2 ⟨0, hT0a⟩ : ℕ) : ZMod p)) = 0 := by
        linear_combination k2 - (((m0' + ν.1.1 : ℕ)) : ZMod p) * k1
      rcases mul_eq_zero.1 hprod with h | h
      · exact absurd h hne
      · exact sub_eq_zero.1 h
    have hy0 : (((ν.2.2.2.2 ⟨0, hT0b⟩ : ℕ)) : ZMod p) = ((ν'.2.2.2.2 ⟨0, hT0b⟩ : ℕ) : ZMod p) := by
      linear_combination k1 - hx0
    have hxx : μ.2.2.2.2 ⟨0, hT0a⟩ = μ'.2.2.2.2 ⟨0, hT0a⟩ := by
      have := (ZMod.natCast_eq_natCast_iff' _ _ p).1 hx0
      rwa [Nat.mod_eq_of_lt hca, Nat.mod_eq_of_lt hca'] at this
    have hcc : ν.2.2.2.2 ⟨0, hT0b⟩ = ν'.2.2.2.2 ⟨0, hT0b⟩ := by
      have := (ZMod.natCast_eq_natCast_iff' _ _ p).1 hy0
      rwa [Nat.mod_eq_of_lt hcb, Nat.mod_eq_of_lt hcb'] at this
    -- position 1: the sum of the plane points
    have e1 := hd kA (by omega)
    rw [hdA1, hdB1, hdA1, hdB1, ptPack_castPt hP (b.pt ν), ptPack_castPt hP (b.pt ν')] at e1
    -- position 3: the choices in the lines of the retired plane
    have e3' := hd kQ (by omega)
    rw [hdA3, hdB3, hdA3, hdB3, ← hii, ← hjj] at e3'
    have hxa : μ.2.2.2.2 ⟨kQ, hT3a⟩ < a.b kQ := (a.mem_marks.1 hμ).2.2.2.2.2 ⟨kQ, hT3a⟩
    have hxa' : μ'.2.2.2.2 ⟨kQ, hT3a⟩ < a.b kQ := (a.mem_marks.1 hμ').2.2.2.2.2 ⟨kQ, hT3a⟩
    have hxb : ν.2.2.2.2 ⟨kQ, hT3b⟩ < b.b kQ := (b.mem_marks.1 hν).2.2.2.2.2 ⟨kQ, hT3b⟩
    have hxb' : ν'.2.2.2.2 ⟨kQ, hT3b⟩ < b.b kQ := (b.mem_marks.1 hν').2.2.2.2.2 ⟨kQ, hT3b⟩
    have hdq := hdec3 μ.1.1 hi ν.1.1 hj _ _ hxa hxa' _ _ hxb hxb' e3'
    -- position 2: the options
    have e2' := hd 2 (by omega)
    rw [hdA2, hdB2, hdA2, hdB2, ← hii, ← hjj] at e2'
    have hxD : μ.2.2.2.2 ⟨2, hT2a⟩ < a.b 2 := (a.mem_marks.1 hμ).2.2.2.2.2 ⟨2, hT2a⟩
    have hxD' : μ'.2.2.2.2 ⟨2, hT2a⟩ < a.b 2 := (a.mem_marks.1 hμ').2.2.2.2.2 ⟨2, hT2a⟩
    have hyD : ν.2.2.2.2 ⟨2, hT2b⟩ < b.b 2 := (b.mem_marks.1 hν).2.2.2.2.2 ⟨2, hT2b⟩
    have hyD' : ν'.2.2.2.2 ⟨2, hT2b⟩ < b.b 2 := (b.mem_marks.1 hν').2.2.2.2.2 ⟨2, hT2b⟩
    have hdD := hdecD μ.1.1 hi ν.1.1 hj _ _ hxD hxD' _ _ hyD hyD' e2'
    exact ⟨hii, hss, hjj, hxx, hcc, ptPack_add_decode e1, hdq.1, hdq.2, hdD.1, hdD.2⟩
  have hordk : ∀ i < m, ordOf (wordE i) (idxE i) = i := by
    intro i hi
    have hex : ∃ k, k < m ∧ wordE k = wordE i ∧ idxE k = idxE i := ⟨i, hi, rfl, rfl⟩
    have e : ordOf (wordE i) (idxE i) = hex.choose := by simp only [hordOf, hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    rw [e]
    exact hdist _ q1 _ hi q2 q3
  have hSa1 : ∀ μ : a.Mk, μ.1.2.1 < a.S → μ.1.2.1 = 0 := fun μ h => by omega
  refine Stage.crs_inj_key_c a b n b.n ca cb Nd d hcl hNd hna rfl hSa hSb hP hM hU hρa hρb
    hdira hdirb hdet D X1 hDD hBq hX1 hgap hXt hst hst' hsh hsh' m wordE idxE levE τ ordOf hordk
    hlev hidx hdist hcomp hτr hτsep (fun i hi j hj k hk z => hoffs i hi 0 (by omega) j hj k hk z)
    hofft
    (fun μ => (μ.2.2.2.2 ⟨0, hT0a⟩, μ.2.2.2.2 ⟨kQ, hT3a⟩, μ.2.2.2.2 ⟨2, hT2a⟩))
    (fun ν => (ν.2.2.2.2 ⟨0, hT0b⟩, ν.2.2.2.2 ⟨kQ, hT3b⟩, ν.2.2.2.2 ⟨2, hT2b⟩))
    ?_ ?_ ?_ hc hc' hsum
  · intro μ μ' ν ν' hc hc' hl
    obtain ⟨c1, -, c3, c4, c5, c6, c7, c8, c9, c10⟩ := dec μ μ' ν ν' hc hc' hl
    exact ⟨c1, c3, by rw [c4, c7, c9], by rw [c5, c8, c10], c6⟩
  · intro x x' μ μ' hμ hμ' h1 hz hw hx hr hk
    have hk' := Prod.mk.inj hk
    have hk'' := Prod.mk.inj hk'.2
    refine mk_ext_triple 0 kQ 2 (fun k h0 h1 h2 => hba k h0 h1 h2) hμ hμ' h1 ?_ hz hw hx hr
      (fun h => hk'.1) (fun h => hk''.1) (fun h => hk''.2)
    have e1 := (a.mem_marks.1 hμ).2.1
    have e2 := (a.mem_marks.1 hμ').2.1
    omega
  · intro x x' ν ν' hν hν' h1 hz hw hx hr hk
    have hk' := Prod.mk.inj hk
    have hk'' := Prod.mk.inj hk'.2
    refine mk_ext_triple 0 kQ 2 (fun k h0 h1 h2 => hbb k h0 h1 h2) hν hν' h1 ?_ hz hw hx hr
      (fun h => hk'.1) (fun h => hk''.1) (fun h => hk''.2)
    have e1 := (b.mem_marks.1 hν).2.1
    have e2 := (b.mem_marks.1 hν').2.1
    omega

end Stage

end CillerueloQuasiSidon
