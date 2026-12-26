import Conjectures.CillerueloQuasiSidon.StageTwoLeave
import Conjectures.CillerueloQuasiSidon.StageTwoLines
import Mathlib.Tactic

/-!
# Injectivity at the boundary leaving the stage with two labels, five positions

The five-position analogue of `Stage.crs_inj_leave`, in the exchanged coordinates of
`Stage.swapG`. The older stage `a` has the principal label point of `𝔽_p^2` (label `c + i`) in
position `0`, the active plane at `1`, a position `2` of radix `1`, a line of the retired plane
with `a.b 3` choices at position `3` (its digit depends on the principal label `i`), and the
secondary label point of `𝔽_L^2` (label `es + σ`) in position `4`. The younger stage `b` has the
principal label of `𝔽_L^2` (label `cu + j`) in position `4`, a point `(x, (m0 + j) x)` of the line
of slope `m0 + j` in position `0`, and a line of the retired plane with `b.b 3` choices at position
`3` that decodes, with that of `a`, by the hypothesis `hdec3`. Position `4` gives the classes, then
position `0` the principal label of `a` and the choice of `b` (`line_label_decode`), position `3`
the choices, position `1` the plane sum. The retained keys are the choices at positions `0`, `3`.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

/-- A mark is determined by its label, secondary label, code input, word, index, travel and its
choices in two positions, when the other positions have one choice. -/
lemma mk_ext_pair {s : Stage} (k₁ k₂ : ℕ) (hb : ∀ k, k ≠ k₁ → k ≠ k₂ → s.b k = 1) {a a' : ℕ}
    {μ μ' : s.Mk} (hμ : μ ∈ s.marks a) (hμ' : μ' ∈ s.marks a') (h1 : μ.1.1 = μ'.1.1)
    (hσ : μ.1.2.1 = μ'.1.2.1)
    (hz : μ.1.2.2.val = μ'.1.2.2.val) (hw : μ.2.1 = μ'.2.1) (hx : μ.2.2.1 = μ'.2.2.1)
    (hr : μ.2.2.2.1 = μ'.2.2.2.1)
    (hc1 : ∀ h : k₁ < s.T, μ.2.2.2.2 ⟨k₁, h⟩ = μ'.2.2.2.2 ⟨k₁, h⟩)
    (hc2 : ∀ h : k₂ < s.T, μ.2.2.2.2 ⟨k₂, h⟩ = μ'.2.2.2.2 ⟨k₂, h⟩) : μ = μ' := by
  rw [s.mem_marks] at hμ hμ'
  have hch : μ.2.2.2.2 = μ'.2.2.2.2 := by
    funext k
    by_cases hk : k.val = k₁
    · have e : k = ⟨k₁, hk ▸ k.isLt⟩ := Fin.ext hk
      rw [e]
      exact hc1 _
    by_cases hk2 : k.val = k₂
    · have e : k = ⟨k₂, hk2 ▸ k.isLt⟩ := Fin.ext hk2
      rw [e]
      exact hc2 _
    · have q1 := hμ.2.2.2.2.2 k
      have q2 := hμ'.2.2.2.2.2 k
      rw [hb _ hk hk2] at q1 q2
      omega
  exact Prod.ext (Prod.ext h1 (Prod.ext hσ (Fin.ext hz))) (Prod.ext hw (Prod.ext hx
    (Prod.ext hr hch)))

/-- **Injectivity on the retained pairs of the boundary leaving the stage with two labels, five
positions.** See the module docstring. `hsl` makes the slopes `m0 + j` avoid the sums of two
different principal labels `c + i` of `a`, which are below `p` by `hcp`. -/
theorem crs_inj_leave_five (a b : Stage) (p L n c m0 es cu Nd : ℕ) (Rad : ℕ → ℕ) (kA kQ : ℕ)
    (hkA : kA = 1 ∨ kA = 3) (hkQ : kQ = 1 ∨ kQ = 3) (hkAQ : kA ≠ kQ) (hrad2 : Rad 2 = 1) [Fact p.Prime]
    [Fact L.Prime]
    (d : ℕ → ℤ × ℤ) (hL3 : 3 ≤ L)
    (hcp : 2 * (c + n) ≤ p) (hmp : m0 + b.n ≤ p)
    (hsl : ∀ j < b.n, ∀ i < n, ∀ i' < n, i ≠ i' → (c + i) + (c + i') ≠ m0 + j)
    (hcl : es + a.S ≤ cu) (hcuL : cu + b.n ≤ L)
    (hna : a.n = n) (hSb : b.S = 1)
    (hP : b.P = a.P) (hM : b.M = a.M) (hU : b.U₂ = a.U₂)
    (hTa : a.T = 5) (hTb : b.T = 5)
    (hrada : a.rad = Rad) (hradb : b.rad = Rad)
    (hjLa : a.jL = 0) (hjAa : a.jA = kA) (hjSa : a.jS = 4)
    (hjLb : b.jL = 4) (hjAb : b.jA = kA) (hjSb : b.jS = 2)
    (hlaba : ∀ i, a.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p)))
    (hseca : ∀ σ, a.secDig σ = ptPack L (labelPt (((es + σ : ℕ)) : ZMod L)))
    (hlabb : ∀ j, b.labDig j = ptPack L (labelPt (((cu + j : ℕ)) : ZMod L)))
    (hba : ∀ k, k ≠ kQ → a.b k = 1) (hbb0 : b.b 0 = p) (hbb : ∀ k, k ≠ 0 → k ≠ kQ → b.b k = 1)
    (hdgb : ∀ j x, b.dg 0 j x = Stage.lineDigit p (m0 + j) x)
    (hdec3 : ∀ i < n, ∀ j < b.n, ∀ x x', x < a.b kQ → x' < a.b kQ → ∀ y y', y < b.b kQ →
      y' < b.b kQ → a.dg kQ i x + b.dg kQ j y = a.dg kQ i x' + b.dg kQ j y' → x = x' ∧ y = y')
    (hdira : ∀ i, a.dir i = dirZ a.P d (c + i)) (hdirb : ∀ j, b.dir j = dirZ b.P d (cu + j))
    (hρa : a.ρ = stageDelta / (2 * a.M * 2 ^ a.W))
    (hρb : b.ρ = stageDelta / (2 * a.M * 2 ^ b.W)) (hW : a.W ≤ b.W)
    (hNd : cu + b.n ≤ Nd) (hncu : c + n ≤ cu)
    (hdet : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ a.P d i) (dirZ a.P d j) ≠ 0)
    (Xs : ℕ) (hXs : a.X0 ≤ Xs) (D X1 : ℕ) (hDD : 64 * a.U₂ ≤ D * D) (hBq : 4 ^ (a.h + a.W) ≤ a.U₂ * b.Aq)
    (hX1 : X1 * D ≤ 2 ^ (a.h + a.W)) (hgap : 4 * Xs < X1)
    (hst : ∀ i < n, 0 < a.step i ∧ a.step i ≤ 4 * Xs)
    (hst' : ∀ j < b.n, (b.step j).Prime ∧ X1 < b.step j ∧ b.step j ≤ 4 * X1)
    (hsh : ∀ i < n, ∀ w, a.shift i w ≤ Xs ^ 2)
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
      Near (((crd (a.dir i) (dirZ a.P d (cu + j)) (a.off i σ (wordE k) (idxE k) z)).1.val : ℝ) /
        a.P - (((z.val : ℕ) : ℝ) + τ i j k) / a.M) a.ρ ∧
      Near (((crd (a.dir i) (dirZ a.P d (cu + j)) (a.off i σ (wordE k) (idxE k) z)).2.val : ℝ) /
        a.P) a.ρ)
    (hofft : ∀ j < b.n, ∀ i < n, ∀ w x (z : Fin b.Z),
      Near (((crd (dirZ b.P d (c + i)) (b.dir j) (b.off j 0 w x z)).1.val : ℝ) / b.P) b.ρ ∧
      Near (((crd (dirZ b.P d (c + i)) (b.dir j) (b.off j 0 w x z)).2.val : ℝ) / b.P -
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
  have hdA0 : ∀ μ : a.Mk, a.digit μ 0 = ptPack p (labelPt (((c + μ.1.1 : ℕ)) : ZMod p)) := by
    intro μ
    have := a.digit_jL μ
    rw [hjLa] at this
    rw [this, hlaba]
  have hdA1 : ∀ μ : a.Mk, a.digit μ kA = ptPack a.P (a.pt μ) := by
    intro μ
    have := a.digit_jA μ
    rwa [hjAa] at this
  have hdA4 : ∀ μ : a.Mk, a.digit μ 4 = ptPack L (labelPt (((es + μ.1.2.1 : ℕ)) : ZMod L)) := by
    intro μ
    have := a.digit_jS μ
    rw [hjSa] at this
    rw [this, hseca]
  have hdA2 : ∀ μ : a.Mk, a.Valid μ → a.digit μ 2 = 0 := by
    intro μ hμ
    have := a.digit_double_lt hμ 2 (by omega)
    rw [hra, hrad2] at this
    omega
  have hdB4 : ∀ ν : b.Mk, b.digit ν 4 = ptPack L (labelPt (((cu + ν.1.1 : ℕ)) : ZMod L)) := by
    intro ν
    have := b.digit_jL ν
    rw [hjLb] at this
    rw [this, hlabb]
  have hdB1 : ∀ ν : b.Mk, b.digit ν kA = ptPack b.P (b.pt ν) := by
    intro ν
    have := b.digit_jA ν
    rwa [hjAb] at this
  have hdB2 : ∀ ν : b.Mk, b.Valid ν → b.digit ν 2 = 0 := by
    intro ν hν
    have := b.digit_double_lt hν 2 (by omega)
    rw [hrb, hrad2] at this
    omega
  have hT0b : 0 < b.T := by omega
  have hT3a : kQ < a.T := by omega
  have hT3b : kQ < b.T := by omega
  have hdA3 : ∀ μ : a.Mk, a.digit μ kQ = a.dg kQ μ.1.1 (μ.2.2.2.2 ⟨kQ, hT3a⟩) := fun μ =>
    a.digit_other μ hT3a (by omega) (by omega) (by omega)
  have hdB3 : ∀ ν : b.Mk, b.digit ν kQ = b.dg kQ ν.1.1 (ν.2.2.2.2 ⟨kQ, hT3b⟩) := fun ν =>
    b.digit_other ν hT3b (by omega) (by omega) (by omega)
  have hdB0 : ∀ ν : b.Mk, b.digit ν 0 =
      Stage.lineDigit p (m0 + ν.1.1) (ν.2.2.2.2 ⟨0, hT0b⟩) := by
    intro ν
    rw [b.digit_other ν hT0b (by omega) (by omega) (by omega), hdgb]
  -- decoding of the lower positions
  have h2L : (2 : ZMod L) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod L) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hlowa : ∀ μ : a.Mk, a.lower μ = pack (Rad) (a.digit μ) 5 := by
    intro μ; unfold Stage.lower; rw [hTa, hrada]
  have hlowb : ∀ ν : b.Mk, b.lower ν = pack (Rad) (b.digit ν) 5 := by
    intro ν; unfold Stage.lower; rw [hTb, hradb]
  have hinjL : Set.InjOn (fun g : ℕ => (g : ZMod L))
      (Set.Ico es (es + a.S) ∪ Set.Ico cu (cu + b.n)) := by
    have hlt : ∀ x ∈ Set.Ico es (es + a.S) ∪ Set.Ico cu (cu + b.n), x < L := by
      intro x hx
      rcases hx with hx | hx <;> simp only [Set.mem_Ico] at hx <;> omega
    intro x hx y hy hxy
    have := (ZMod.natCast_eq_natCast_iff' x y L).1 hxy
    rwa [Nat.mod_eq_of_lt (hlt x hx), Nat.mod_eq_of_lt (hlt y hy)] at this
  have hdisjL : Disjoint (Set.Ico es (es + a.S)) (Set.Ico cu (cu + b.n)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_Ico] at h1 h2
    omega
  have dec : ∀ (μ μ' : a.Mk) (ν ν' : b.Mk), Crs a b μ ν → Crs a b μ' ν' →
      a.lower μ + b.lower ν = a.lower μ' + b.lower ν' →
      μ.1.1 = μ'.1.1 ∧ μ.1.2.1 = μ'.1.2.1 ∧ ν.1.1 = ν'.1.1 ∧
      ν.2.2.2.2 ⟨0, hT0b⟩ = ν'.2.2.2.2 ⟨0, hT0b⟩ ∧
      a.pt μ + castPt hP (b.pt ν) = a.pt μ' + castPt hP (b.pt ν') ∧
      μ.2.2.2.2 ⟨kQ, hT3a⟩ = μ'.2.2.2.2 ⟨kQ, hT3a⟩ ∧
      ν.2.2.2.2 ⟨kQ, hT3b⟩ = ν'.2.2.2.2 ⟨kQ, hT3b⟩ := by
    intro μ μ' ν ν' hc hc' hlow
    obtain ⟨α, β, -, ha, hμ, hb, hν, hi, hσ, hj, hσν⟩ := facts μ ν hc
    obtain ⟨α', β', -, ha', hμ', hb', hν', hi', hσ', hj', hσν'⟩ := facts μ' ν' hc'
    have hva : a.Valid μ := ⟨α, ha, hμ⟩
    have hva' : a.Valid μ' := ⟨α', ha', hμ'⟩
    have hvb : b.Valid ν := ⟨β, hb, hν⟩
    have hvb' : b.Valid ν' := ⟨β', hb', hν'⟩
    have sm : ∀ (μ : a.Mk) (ν : b.Mk), a.Valid μ → b.Valid ν →
        ∀ k < 5, a.digit μ k + b.digit ν k < Rad k := by
      intro μ ν hμ hν k hk
      have h1 := a.digit_double_lt hμ k (by omega)
      have h2 := b.digit_double_lt hν k (by omega)
      rw [hra] at h1
      rw [hrb] at h2
      omega
    have hd := pack_add_digits (Rad) (a.digit μ) (b.digit ν) (a.digit μ')
      (b.digit ν') 5 (sm μ ν hva hvb) (sm μ' ν' hva' hvb')
      (by rw [← hlowa, ← hlowb, ← hlowa, ← hlowb]; exact hlow)
    -- position 4: the secondary label of `a` and the principal label of `b`
    have e3 := hd 4 (by norm_num)
    rw [hdA4, hdB4, hdA4, hdB4] at e3
    have mem1 : ∀ σ < a.S, es + σ ∈ Set.Ico es (es + a.S) ∪ Set.Ico cu (cu + b.n) :=
      fun σ hσ => Or.inl (by simp only [Set.mem_Ico]; omega)
    have mem2 : ∀ j < b.n, cu + j ∈ Set.Ico es (es + a.S) ∪ Set.Ico cu (cu + b.n) :=
      fun j hj => Or.inr (by simp only [Set.mem_Ico]; omega)
    have l3 := labelPt_decode h2L (fun g : ℕ => (g : ZMod L)) _ hinjL (mem1 _ hσ) (mem2 _ hj)
      (mem1 _ hσ') (mem2 _ hj') (ptPack_add_decode e3)
    obtain ⟨c1, c2⟩ := classes_of_unordered _ _ hdisjL (by simp only [Set.mem_Ico]; omega)
      (by simp only [Set.mem_Ico]; omega) (by simp only [Set.mem_Ico]; omega)
      (by simp only [Set.mem_Ico]; omega) l3
    have hjj : ν.1.1 = ν'.1.1 := by omega
    have hss : μ.1.2.1 = μ'.1.2.1 := by omega
    -- position 0: the principal label of `a` and the line of `b`
    have e0 := hd 0 (by norm_num)
    rw [hdA0, hdB0, hdA0, hdB0, ← hjj] at e0
    unfold Stage.lineDigit at e0
    have d0 := ptPack_add_decode e0
    have k1 := congrArg Prod.fst d0
    have k2 := congrArg Prod.snd d0
    simp only [labelPt, Prod.fst_add, Prod.snd_add] at k1 k2
    have hcb : ν.2.2.2.2 ⟨0, hT0b⟩ < p := by
      have := (b.mem_marks.1 hν).2.2.2.2.2 ⟨0, hT0b⟩
      rwa [hbb0] at this
    have hcb' : ν'.2.2.2.2 ⟨0, hT0b⟩ < p := by
      have := (b.mem_marks.1 hν').2.2.2.2.2 ⟨0, hT0b⟩
      rwa [hbb0] at this
    have hm : (((c + μ.1.1 : ℕ)) : ZMod p) ≠ (((c + μ'.1.1 : ℕ)) : ZMod p) →
        (((c + μ.1.1 : ℕ)) : ZMod p) + (((c + μ'.1.1 : ℕ)) : ZMod p) ≠
          (((m0 + ν.1.1 : ℕ)) : ZMod p) := by
      intro hne heq
      have hii : μ.1.1 ≠ μ'.1.1 := fun h => hne (by rw [h])
      rw [← Nat.cast_add] at heq
      have := (ZMod.natCast_eq_natCast_iff' _ _ p).1 heq
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact hsl _ hj _ hi _ hi' hii this
    obtain ⟨x1, x2⟩ := line_label_decode (m := (((m0 + ν.1.1 : ℕ)) : ZMod p))
      (u := ((ν.2.2.2.2 ⟨0, hT0b⟩ : ℕ) : ZMod p)) (u' := ((ν'.2.2.2.2 ⟨0, hT0b⟩ : ℕ) : ZMod p))
      (x := (((c + μ.1.1 : ℕ)) : ZMod p)) (x' := (((c + μ'.1.1 : ℕ)) : ZMod p))
      (by linear_combination k1) (by linear_combination k2) hm
    have hii : μ.1.1 = μ'.1.1 := by
      have := (ZMod.natCast_eq_natCast_iff' _ _ p).1 x1
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    have hcc : ν.2.2.2.2 ⟨0, hT0b⟩ = ν'.2.2.2.2 ⟨0, hT0b⟩ := by
      have := (ZMod.natCast_eq_natCast_iff' _ _ p).1 x2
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
    have hdq := hdec3 μ.1.1 (by rw [← hna]; exact (a.mem_marks.1 hμ).1) ν.1.1 hj _ _ hxa hxa' _ _
      hxb hxb' e3'
    exact ⟨hii, hss, hjj, hcc, ptPack_add_decode e1, hdq.1, hdq.2⟩
  -- the data of `cross_inj` on the sum type
  have hzs : ∀ z : Fin a.Z, z.val < a.M := fun z => lt_of_lt_of_le z.isLt a.hZM
  have hzt : ∀ z : Fin b.Z, z.val < a.M := fun z => by
    have := lt_of_lt_of_le z.isLt b.hZM
    rwa [hM] at this
  have hzval : ∀ z : ℕ, z < a.Z → ((z : ℕ) : ZMod a.M).val = z := fun z hz =>
    ZMod.val_natCast_of_lt (lt_of_lt_of_le hz a.hZM)
  have hzinj : ∀ z z' : ℕ, z < a.M → z' < a.M → (z : ZMod a.M) = z' → z = z' := by
    intro z z' h1 h2 h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
  have hδ0 : (0 : ℝ) ≤ stageDelta := Stage.delta_bounds.1
  have hρ0 : 0 ≤ a.ρ := by
    rw [hρa]; exact div_nonneg hδ0 (by positivity)
  have hρW : 4 * (a.M : ℝ) * a.ρ ≤ 2 * stageDelta / 2 ^ a.W := by
    have hM : (0 : ℝ) < a.M := by exact_mod_cast a.hM
    rw [hρa]
    apply le_of_eq
    field_simp
    ring
  set lab : a.Mk ⊕ b.Mk → ℕ := Sum.elim (fun μ => μ.1.1 + n * μ.1.2.1) (fun ν => ν.1.1) with hlab
  set ord : a.Mk ⊕ b.Mk → ℕ := Sum.elim (fun μ => ordOf μ.2.1 μ.2.2.1) (fun _ => 0) with hord
  set word : a.Mk ⊕ b.Mk → ℕ := Sum.elim (fun _ => 0) (fun ν => ν.2.1) with hword
  set idx : a.Mk ⊕ b.Mk → ℕ := Sum.elim (fun _ => 0) (fun ν => ν.2.2.1) with hidxd
  set rr : a.Mk ⊕ b.Mk → ℕ := fun _ => 0 with hrr
  set trav : a.Mk ⊕ b.Mk → ℕ := Sum.elim (fun μ => μ.2.2.2.1) (fun ν => ν.2.2.2.1) with htrav
  set low : a.Mk ⊕ b.Mk → ℕ := Sum.elim (fun μ => if a.Valid μ then a.lower μ else 0)
    (fun ν => if b.Valid ν then b.lower ν else 0) with hlow
  set zc : a.Mk ⊕ b.Mk → ZMod a.M := Sum.elim (fun μ => ((μ.1.2.2.val : ℕ) : ZMod a.M))
    (fun ν => ((ν.1.2.2.val : ℕ) : ZMod a.M)) with hzc
  set off : a.Mk ⊕ b.Mk → ZMod a.P × ZMod a.P := Sum.elim
    (fun μ => a.off μ.1.1 μ.1.2.1 μ.2.1 μ.2.2.1 μ.1.2.2)
    (fun ν => castPt hP (b.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2)) with hoff
  set dir : a.Mk ⊕ b.Mk → ZMod a.P × ZMod a.P := Sum.elim
    (fun μ => dirZ a.P d (c + μ.1.1)) (fun ν => dirZ a.P d (cu + ν.1.1)) with hdir
  set key : a.Mk ⊕ b.Mk → ℕ × ℕ := Sum.elim (fun μ => (0, μ.2.2.2.2 ⟨kQ, hT3a⟩))
    (fun ν => (ν.2.2.2.2 ⟨0, hT0b⟩, ν.2.2.2.2 ⟨kQ, hT3b⟩)) with hkey
  set R : a.Mk ⊕ b.Mk → a.Mk ⊕ b.Mk → Prop := fun x y =>
    ∃ μ ν, x = Sum.inl μ ∧ y = Sum.inr ν ∧ Crs a b μ ν with hR
  have key2 := cross_inj (κ := a.Mk ⊕ b.Mk) (K := ℕ × ℕ) (P := a.P) (M := a.M) (W := a.W)
    a.ρ (2 * stageDelta) hρ0 (by linarith) (by unfold stageDelta; norm_num) hρW
    a.U₂ a.Aq b.Aq 1 a.X0 a.X0 m (fun g => a.step (g % n)) (fun g => b.step g)
    (fun g w => a.shift (g % n) w) (fun g w => b.shift g w) (fun _ => {0})
    wordE idxE levE (fun g g' k => τ (g % n) g' k) le_rfl hidx (fun k hk => (hlev k hk).2.1) hdist
    lab ord word idx rr trav low zc off dir key R
    ?hord ?hτr ?hQ ?hunit ?hsep ?hXQ ?hS ?hτsep ?hr ?hbelow ?hdet ?htrav ?hoffC ?hlow ?hCL
    ?hoffO ?hoffN ?hCR
    (μ := Sum.inl μ) (ν := Sum.inr ν) (μ' := Sum.inl μ') (ν' := Sum.inr ν')
    ⟨μ, ν, rfl, rfl, hc⟩ ⟨μ', ν', rfl, rfl, hc'⟩ ?hsum
  · exact ⟨Sum.inl_injective key2.1, Sum.inr_injective key2.2⟩
  case hord =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, h1, h2, h3, -⟩ := facts μ ν h
    exact (hord_spec α μ h1 h2 h3).1
  case hτr =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, h1, h2, h3, -, -, hi, -, hj, -⟩ := facts μ ν h
    show 1 / 4 ≤ τ ((μ.1.1 + n * μ.1.2.1) % n) ν.1.1 (ordOf μ.2.1 μ.2.2.1) ∧
      τ ((μ.1.1 + n * μ.1.2.1) % n) ν.1.1 (ordOf μ.2.1 μ.2.2.1) ≤ 1 / 2
    rw [hmodn _ _ hi]
    exact hτr _ hi _ hj _ (hord_spec α μ h1 h2 h3).1
  case hQ =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, -, -, -, -, -, hi, -, hj, -⟩ := facts μ ν h
    show 0 < 1 * b.step ν.1.1
    rw [one_mul]
    exact (hst' _ hj).1.pos
  case hunit =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, -, -, -, -, -, hi, -, hj, -⟩ := facts μ ν h
    show IsUnit ((a.step ((μ.1.1 + n * μ.1.2.1) % n) : ℕ) : ZMod (1 * b.step ν.1.1))
    rw [hmodn _ _ hi, one_mul, ZMod.isUnit_iff_coprime]
    have q1 := hst _ hi
    have q2 := hst' _ hj
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd q2.1).2 fun hdvd => ?_)
    have := Nat.le_of_dvd q1.1 hdvd
    omega
  case hsep =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩ e he hne
    rw [diffSet_singleton_zero, diffSet_singleton_zero, Finset.mem_singleton] at he
    subst he
    exact absurd Int.cast_zero hne
  case hXQ =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, -, -, -, -, -, hi, -, hj, -⟩ := facts μ ν h
    show a.X0 ≤ 1 * b.step ν.1.1
    have := hst' _ hj
    omega
  case hS =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩ u hu
    obtain ⟨α, β, -, -, -, -, -, hi, -, hj, -⟩ := facts μ ν h
    rw [Finset.mem_singleton] at hu
    subst hu
    have := (hst' _ hj).1.pos
    show 0 ≤ (0 : ℤ) ∧ (0 : ℤ) < ((1 * b.step ν.1.1 : ℕ) : ℤ)
    exact ⟨le_rfl, by rw [one_mul]; exact_mod_cast this⟩
  case hτsep =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩ k hk k' hk' hne hobs
    obtain ⟨α, β, -, -, -, -, -, hi, -, hj, -⟩ := facts μ ν h
    have e : (μ.1.1 + n * μ.1.2.1) % n = μ.1.1 := hmodn _ _ hi
    change ∃ u ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ), obs (1 * b.step ν.1.1)
      (a.step ((μ.1.1 + n * μ.1.2.1) % n)) (fun w => ((a.Aq * w : ℕ) : ℤ))
      (fun w => a.shift ((μ.1.1 + n * μ.1.2.1) % n) w) (wordE k) (idxE k) u =
      obs (1 * b.step ν.1.1)
      (a.step ((μ.1.1 + n * μ.1.2.1) % n)) (fun w => ((a.Aq * w : ℕ) : ℤ))
      (fun w => a.shift ((μ.1.1 + n * μ.1.2.1) % n) w) (wordE k') (idxE k') u' at hobs
    rw [e] at hobs
    show 1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') <
      |τ ((μ.1.1 + n * μ.1.2.1) % n) ν.1.1 k - τ ((μ.1.1 + n * μ.1.2.1) % n) ν.1.1 k'|
    rw [e]
    exact hτsep _ hi _ hj k hk k' hk' hne hobs
  case hr =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    show ((0 : ℕ) : ℤ) ∈ ({0} : Finset ℤ)
    simp
  case hbelow =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, h1, h2, h3, hb, h4, hi, -, hj, -⟩ := facts μ ν h
    obtain ⟨-, k2, k3, -⟩ := hord_spec α μ h1 h2 h3
    have q := a.mem_marks.1 h3
    have q' := b.mem_marks.1 h4
    have hy : ν.2.2.1 < b.X0 := q'.2.2.2.1
    have hy' : ν.2.2.1 < X1 := lt_of_lt_of_le hy hXt
    have hXX1 : Xs ≤ X1 := by omega
    show a.Aq * wordE (ordOf μ.2.1 μ.2.2.1) +
      a.step ((μ.1.1 + n * μ.1.2.1) % n) * idxE (ordOf μ.2.1 μ.2.2.1) +
      a.shift ((μ.1.1 + n * μ.1.2.1) % n) (wordE (ordOf μ.2.1 μ.2.2.1)) + 0 +
      1 * (b.step ν.1.1 * ν.2.2.1 + b.shift ν.1.1 ν.2.1) < 1 * b.Aq
    rw [k2, k3, hmodn _ _ hi]
    exact below_arith_gen a.U₂ a.Aq b.Aq D a.h a.W Xs Xs X1 α _ _ _ _ _ _ _ hDD
      a.hAq_le hBq hX1 le_rfl hXX1 h2 q.2.2.1.2 (hst _ hi).2
      (lt_of_lt_of_le q.2.2.2.1 hXs)
      (by rw [← sq]; exact hsh _ hi _) (hst' _ hj).2.2 hy'
      (by rw [← sq]; exact hsh' _ hj _)
  case hdet =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, -, -, -, -, -, hi, -, hj, -⟩ := facts μ ν h
    exact hdet _ (by omega) _ (by omega) (by omega)
  case htrav =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, h1, h2, h3, hb, h4, -⟩ := facts μ ν h
    obtain ⟨-, -, -, k4⟩ := hord_spec α μ h1 h2 h3
    show (μ.2.2.2.1 : ℝ) * a.M * 2 ^ levE (ordOf μ.2.1 μ.2.2.1) ≤ 2 * stageDelta * a.P ∧
      (ν.2.2.2.1 : ℝ) * a.M ≤ 2 * stageDelta * a.P
    have hP0 : (0 : ℝ) ≤ a.P := Nat.cast_nonneg _
    constructor
    · rw [k4]
      have := a.trav_bound h2 (a.mem_marks.1 h3).2.2.2.2.1
      nlinarith
    · have := b.trav_bound hb (b.mem_marks.1 h4).2.2.2.2.1
      rw [hM, hP] at this
      have h1 : (ν.2.2.2.1 : ℝ) * a.M ≤ (ν.2.2.2.1 : ℝ) * a.M * 2 ^ β :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      nlinarith
  case hoffC =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨α, β, h1, h2, h3, hb, h4, hi, hσ, hj, hσ'⟩ := facts μ ν h
    obtain ⟨k1, k2, k3, -⟩ := hord_spec α μ h1 h2 h3
    have e : (μ.1.1 + n * μ.1.2.1) % n = μ.1.1 := hmodn _ _ hi
    have A := hoffs _ hi _ hσ _ hj _ k1 μ.1.2.2
    rw [k2, k3, hdira] at A
    have B := hofft ν.1.1 hj μ.1.1 hi ν.2.1 ν.2.2.1 ν.1.2.2
    have hρt : b.ρ ≤ a.ρ := by
      rw [hρb, hρa]
      have : (0 : ℝ) < a.M := by exact_mod_cast a.hM
      exact div_le_div_of_nonneg_left Stage.delta_bounds.1 (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hW) (by positivity))
    rw [hdirb, hM] at B
    have cast : ∀ {q : ℕ} [Fact q.Prime] (e : q = a.P) (x : ZMod q × ZMod q) (l l' : ℕ),
        ((crd (dirZ a.P d l) (dirZ a.P d l') (castPt e x)).1.val : ℝ) =
          ((crd (dirZ q d l) (dirZ q d l') x).1.val : ℝ) ∧
        ((crd (dirZ a.P d l) (dirZ a.P d l') (castPt e x)).2.val : ℝ) =
          ((crd (dirZ q d l) (dirZ q d l') x).2.val : ℝ) := by
      intro q _ e x l l'
      subst e
      exact ⟨rfl, rfl⟩
    have C := cast hP (b.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2) (c + μ.1.1) (cu + ν.1.1)
    show Near (((crd (dirZ a.P d (c + μ.1.1)) (dirZ a.P d (cu + ν.1.1))
          (a.off μ.1.1 μ.1.2.1 μ.2.1 μ.2.2.1 μ.1.2.2)).1.val : ℝ) / a.P -
        ((((μ.1.2.2.val : ℕ) : ZMod a.M).val : ℝ) +
          τ ((μ.1.1 + n * μ.1.2.1) % n) ν.1.1 (ordOf μ.2.1 μ.2.2.1)) / a.M) a.ρ ∧
      Near (((crd (dirZ a.P d (c + μ.1.1)) (dirZ a.P d (cu + ν.1.1))
          (a.off μ.1.1 μ.1.2.1 μ.2.1 μ.2.2.1 μ.1.2.2)).2.val : ℝ) / a.P) a.ρ ∧
      Near (((crd (dirZ a.P d (c + μ.1.1)) (dirZ a.P d (cu + ν.1.1))
          (castPt hP (b.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2))).1.val : ℝ) / a.P) a.ρ ∧
      Near (((crd (dirZ a.P d (c + μ.1.1)) (dirZ a.P d (cu + ν.1.1))
          (castPt hP (b.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2))).2.val : ℝ) / a.P -
        ((((ν.1.2.2.val : ℕ) : ZMod a.M).val : ℝ)) / a.M) a.ρ
    rw [hσ'] at C
    rw [e, hσ', hzval _ μ.1.2.2.isLt, ZMod.val_natCast_of_lt (hzt ν.1.2.2), C.1, C.2]
    rw [show (a.P : ℝ) = (b.P : ℝ) by rw [hP]] at A ⊢
    exact ⟨A.1, A.2, B.1.mono hρt, B.2.mono hρt⟩
  case hlow =>
    rintro (μ | ν)
    · show 2 * (if a.Valid μ then a.lower μ else 0) < a.U₂
      split_ifs with hv
      · exact a.two_mul_lower_lt hv
      · have := a.hAq_ge
        have h0 : 0 < a.U₂ := by
          rcases Nat.eq_zero_or_pos a.U₂ with h | h
          · rw [h, zero_mul] at this
            exact absurd this (not_le.2 (by positivity))
          · exact h
        omega
    · show 2 * (if b.Valid ν then b.lower ν else 0) < a.U₂
      split_ifs with hv
      · have := b.two_mul_lower_lt hv
        rwa [hU] at this
      · have := a.hAq_ge
        have h0 : 0 < a.U₂ := by
          rcases Nat.eq_zero_or_pos a.U₂ with h | h
          · rw [h, zero_mul] at this
            exact absurd this (not_le.2 (by positivity))
          · exact h
        omega
  case hCL =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ hl
    have v1 := crs_valid h
    have v2 := crs_valid h'
    change (if a.Valid μ then a.lower μ else 0) + (if b.Valid ν then b.lower ν else 0) =
      (if a.Valid μ' then a.lower μ' else 0) + (if b.Valid ν' then b.lower ν' else 0) at hl
    rw [ite_eq_left v1.1, ite_eq_left v1.2, ite_eq_left v2.1, ite_eq_left v2.2] at hl
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := dec μ μ' ν ν' h h' hl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show μ.1.1 + n * μ.1.2.1 = μ'.1.1 + n * μ'.1.2.1
      rw [e1, e2]
    · exact e3
    · show dirZ a.P d (c + μ.1.1) = dirZ a.P d (c + μ'.1.1)
      rw [e1]
    · show dirZ a.P d (cu + ν.1.1) = dirZ a.P d (cu + ν'.1.1)
      rw [e3]
    · exact Prod.ext rfl e6
    · exact Prod.ext e4 e7
    · show a.off μ.1.1 μ.1.2.1 μ.2.1 μ.2.2.1 μ.1.2.2 +
          smul2 (μ.2.2.2.1 : ZMod a.P) (dirZ a.P d (c + μ.1.1)) +
        (castPt hP (b.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2) +
          smul2 (ν.2.2.2.1 : ZMod a.P) (dirZ a.P d (cu + ν.1.1))) =
        a.off μ'.1.1 μ'.1.2.1 μ'.2.1 μ'.2.2.1 μ'.1.2.2 +
          smul2 (μ'.2.2.2.1 : ZMod a.P) (dirZ a.P d (c + μ'.1.1)) +
        (castPt hP (b.off ν'.1.1 ν'.1.2.1 ν'.2.1 ν'.2.2.1 ν'.1.2.2) +
          smul2 (ν'.2.2.2.1 : ZMod a.P) (dirZ a.P d (cu + ν'.1.1)))
      unfold Stage.pt at e5
      rw [hdira, hdira, hdirb, hdirb, castPt_add_smul_dirZ hP, castPt_add_smul_dirZ hP] at e5
      exact e5
  case hoffO =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ e1 e2 e3 -
    obtain ⟨α, β, h1, h2, h3, -, -, hi, -⟩ := facts μ ν h
    obtain ⟨α', β', h1', h2', h3', -, -, hi', -⟩ := facts μ' ν' h'
    obtain ⟨-, k2, k3, -⟩ := hord_spec α μ h1 h2 h3
    obtain ⟨-, k2', k3', -⟩ := hord_spec α' μ' h1' h2' h3'
    have e1' : μ.1.1 + n * μ.1.2.1 = μ'.1.1 + n * μ'.1.2.1 := e1
    have e2' : ordOf μ.2.1 μ.2.2.1 = ordOf μ'.2.1 μ'.2.2.1 := e2
    have e3' : ((μ.1.2.2.val : ℕ) : ZMod a.M) = ((μ'.1.2.2.val : ℕ) : ZMod a.M) := e3
    obtain ⟨hi1, hs1⟩ := hlabinj _ _ _ _ hi hi' e1'
    have hw : μ.2.1 = μ'.2.1 := by rw [← k2, ← k2', e2']
    have hx : μ.2.2.1 = μ'.2.2.1 := by rw [← k3, ← k3', e2']
    have hz : μ.1.2.2 = μ'.1.2.2 := Fin.ext (hzinj _ _ (hzs _) (hzs _) e3')
    show a.off μ.1.1 μ.1.2.1 μ.2.1 μ.2.2.1 μ.1.2.2 = a.off μ'.1.1 μ'.1.2.1 μ'.2.1 μ'.2.2.1 μ'.1.2.2
    rw [hi1, hs1, hw, hx, hz]
  case hoffN =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ e1 e2 e3 - e5 -
    obtain ⟨α, β, -, -, -, -, -, -, -, -, hσ⟩ := facts μ ν h
    obtain ⟨α', β', -, -, -, -, -, -, -, -, hσ'⟩ := facts μ' ν' h'
    have e1' : ν.1.1 = ν'.1.1 := e1
    have e2' : ν.2.1 = ν'.2.1 := e2
    have e3' : ν.2.2.1 = ν'.2.2.1 := e3
    have e5' : ((ν.1.2.2.val : ℕ) : ZMod a.M) = ((ν'.1.2.2.val : ℕ) : ZMod a.M) := e5
    have hz : ν.1.2.2 = ν'.1.2.2 := Fin.ext (hzinj _ _ (hzt _) (hzt _) e5')
    show castPt hP (b.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2) =
      castPt hP (b.off ν'.1.1 ν'.1.2.1 ν'.2.1 ν'.2.2.1 ν'.1.2.2)
    rw [e1', hσ, hσ', e2', e3', hz]
  case hCR =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ - e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
    obtain ⟨α, β, h1, h2, h3, hb, h4, hi, -, -, hσ⟩ := facts μ ν h
    obtain ⟨α', β', h1', h2', h3', hb', h4', hi', -, -, hσ'⟩ := facts μ' ν' h'
    obtain ⟨-, k2, k3, -⟩ := hord_spec α μ h1 h2 h3
    obtain ⟨-, k2', k3', -⟩ := hord_spec α' μ' h1' h2' h3'
    have e1' : μ.1.1 + n * μ.1.2.1 = μ'.1.1 + n * μ'.1.2.1 := e1
    have e2' : ordOf μ.2.1 μ.2.2.1 = ordOf μ'.2.1 μ'.2.2.1 := e2
    have e3' : ((μ.1.2.2.val : ℕ) : ZMod a.M) = ((μ'.1.2.2.val : ℕ) : ZMod a.M) := e3
    obtain ⟨hi1, hs1⟩ := hlabinj _ _ _ _ hi hi' e1'
    have hw : μ.2.1 = μ'.2.1 := by rw [← k2, ← k2', e2']
    have hx : μ.2.2.1 = μ'.2.2.1 := by rw [← k3, ← k3', e2']
    have hz : μ.1.2.2.val = μ'.1.2.2.val := hzinj _ _ (hzs _) (hzs _) e3'
    have hz2 : ν.1.2.2.val = ν'.1.2.2.val :=
      hzinj _ _ (hzt _) (hzt _) (show ((ν.1.2.2.val : ℕ) : ZMod a.M) = _ from e10)
    refine ⟨congrArg Sum.inl ?_, congrArg Sum.inr ?_⟩
    · exact Stage.mk_ext_gen kQ (fun k hk => hba k hk) h3 h3' hi1 hs1 hz hw hx e5
        (fun _ => congrArg Prod.snd e4)
    · exact Stage.mk_ext_pair 0 kQ (fun k h0 h3 => hbb k h0 h3) h4 h4' e6 (by rw [hσ, hσ']) hz2 e7
        e8 e12 (fun _ => congrArg Prod.fst e11) (fun _ => congrArg Prod.snd e11)
  case hsum =>
    obtain ⟨α, β, h1, h2, h3, hbb', h4, hi, -⟩ := facts μ ν hc
    obtain ⟨α', β', h1', h2', h3', hbb'', h4', hi', -⟩ := facts μ' ν' hc'
    have old : ∀ (μ : a.Mk) α, (a.W + 1) / 2 ≤ α → α < a.W → μ ∈ a.marks α →
        oldVal a.U₂ a.Aq (fun g => a.step (g % n)) (fun g w => a.shift (g % n) w)
          (μ.1.1 + n * μ.1.2.1) (wordE (ordOf μ.2.1 μ.2.2.1)) (idxE (ordOf μ.2.1 μ.2.2.1))
          (if a.Valid μ then a.lower μ else 0) = a.val μ := by
      intro μ α h1 h2 h3
      obtain ⟨-, k2, k3, -⟩ := hord_spec α μ h1 h2 h3
      have hi : μ.1.1 < n := by rw [← hna]; exact (a.mem_marks.1 h3).1
      rw [ite_eq_left ⟨α, h2, h3⟩, k2, k3]
      simp only [oldVal, Stage.val, markVal, hmodn μ.1.1 μ.1.2.1 hi]
    have new : ∀ ν : b.Mk, b.Valid ν →
        newVal a.U₂ 1 b.Aq (fun g => b.step g) (fun g w => b.shift g w) ν.1.1 ν.2.1 ν.2.2.1 0
          (if b.Valid ν then b.lower ν else 0) = b.val ν := by
      intro ν hν
      rw [ite_eq_left hν]
      unfold newVal
      rw [← hU]
      simp [Stage.val, markVal]
    show oldVal a.U₂ a.Aq (fun g => a.step (g % n)) (fun g w => a.shift (g % n) w)
        (μ.1.1 + n * μ.1.2.1) (wordE (ordOf μ.2.1 μ.2.2.1)) (idxE (ordOf μ.2.1 μ.2.2.1))
        (if a.Valid μ then a.lower μ else 0) +
      newVal a.U₂ 1 b.Aq (fun g => b.step g) (fun g w => b.shift g w) ν.1.1 ν.2.1 ν.2.2.1 0
        (if b.Valid ν then b.lower ν else 0) =
      oldVal a.U₂ a.Aq (fun g => a.step (g % n)) (fun g w => a.shift (g % n) w)
        (μ'.1.1 + n * μ'.1.2.1) (wordE (ordOf μ'.2.1 μ'.2.2.1)) (idxE (ordOf μ'.2.1 μ'.2.2.1))
        (if a.Valid μ' then a.lower μ' else 0) +
      newVal a.U₂ 1 b.Aq (fun g => b.step g) (fun g w => b.shift g w) ν'.1.1 ν'.2.1 ν'.2.2.1 0
        (if b.Valid ν' then b.lower ν' else 0)
    rw [old μ α h1 h2 h3, old μ' α' h1' h2' h3', new ν ⟨β, hbb', h4⟩, new ν' ⟨β', hbb'', h4'⟩]
    exact hsum

end Stage

end CillerueloQuasiSidon
