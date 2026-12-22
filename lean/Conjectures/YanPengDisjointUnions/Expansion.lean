import Conjectures.YanPengDisjointUnions.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Expansion of the probability that weighted draws are distinct

For weights `w` on a finite set `X` with total `s`, the normalized sum over injective
`k`-tuples is a polynomial in `δ = 1/s` and the numbers `v j = ∑ (w^(j+1) - w) / s`.
We isolate its first-order part and bound the remainder, both absolutely and in a
Lipschitz sense, with constants depending on `k` and the upper bound for the weights only.
-/

open Finset

namespace YanPengDisjointUnions

/-! ## Two classes of functions of `(δ, v)` -/

structure Near (κ R δ δ' : ℝ) (v v' : ℕ → ℝ) (V ε η : ℝ) : Prop where
  V0 : 0 ≤ V
  VR : V ≤ R
  d : |δ| ≤ 1
  d' : |δ'| ≤ 1
  hv : ∀ j, |v j| ≤ κ ^ j * V
  hv' : ∀ j, |v' j| ≤ κ ^ j * V
  hvv : ∀ j, |v j - v' j| ≤ κ ^ j * ε
  hdd : |δ - δ'| ≤ η

theorem Near.symm {κ R δ δ' : ℝ} {v v' : ℕ → ℝ} {V ε η : ℝ} (h : Near κ R δ δ' v v' V ε η) :
    Near κ R δ' δ v' v V ε η :=
  ⟨h.V0, h.VR, h.d', h.d, h.hv', h.hv, fun j => by rw [abs_sub_comm]; exact h.hvv j,
    by rw [abs_sub_comm]; exact h.hdd⟩

theorem Near.e0 {κ R δ δ' : ℝ} {v v' : ℕ → ℝ} {V ε η : ℝ} (h : Near κ R δ δ' v v' V ε η) :
    0 ≤ ε := by
  have := (abs_nonneg _).trans (h.hvv 0); simpa using this

theorem Near.h0 {κ R δ δ' : ℝ} {v v' : ℕ → ℝ} {V ε η : ℝ} (h : Near κ R δ δ' v v' V ε η) :
    0 ≤ η := (abs_nonneg _).trans h.hdd

/-- Bounded and Lipschitz. -/
def Lip1 (κ R : ℝ) (H : ℝ → (ℕ → ℝ) → ℝ) : Prop :=
  ∃ c, 0 ≤ c ∧ ∀ δ δ' v v' V ε η, Near κ R δ δ' v v' V ε η →
    |H δ v| ≤ c ∧ |H δ v - H δ' v'| ≤ c * (ε + η)

/-- Bounded by the size of `v`, with the matching Lipschitz bound. -/
def Lip0 (κ R : ℝ) (H : ℝ → (ℕ → ℝ) → ℝ) : Prop :=
  ∃ c, 0 ≤ c ∧ ∀ δ δ' v v' V ε η, Near κ R δ δ' v v' V ε η →
    |H δ v| ≤ c * V ∧ |H δ v - H δ' v'| ≤ c * (ε + η * V)

theorem Lip0.toLip1 {κ R : ℝ} (hR : 0 ≤ R) {H} (h : Lip0 κ R H) : Lip1 κ R H := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c * (1 + R), by positivity, fun δ δ' v v' V ε η hn => ?_⟩
  obtain ⟨h1, h2⟩ := h _ _ _ _ _ _ _ hn
  have e0 := hn.e0; have h0 := hn.h0; have V0 := hn.V0; have VR := hn.VR
  constructor
  · refine h1.trans ?_
    rw [mul_add, mul_one]; nlinarith
  · refine h2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    nlinarith [mul_le_mul_of_nonneg_left VR h0, mul_nonneg hR e0]

theorem Lip1.const (κ R : ℝ) (a : ℝ) : Lip1 κ R (fun _ _ => a) :=
  ⟨|a|, abs_nonneg a, fun δ δ' v v' V ε η hn => ⟨le_rfl, by
    simp only [sub_self, abs_zero]
    exact mul_nonneg (abs_nonneg a) (add_nonneg hn.e0 hn.h0)⟩⟩

theorem Lip1.id (κ R : ℝ) : Lip1 κ R (fun δ _ => δ) :=
  ⟨1, zero_le_one, fun δ δ' v v' V ε η hn => ⟨hn.d, by linarith [hn.hdd, hn.e0]⟩⟩

theorem Lip0.coord (κ R : ℝ) (hκ : 0 ≤ κ) (j : ℕ) : Lip0 κ R (fun _ v => v j) :=
  ⟨κ ^ j, by positivity, fun δ δ' v v' V ε η hn => ⟨hn.hv j, (hn.hvv j).trans (by
    have := mul_nonneg hn.h0 hn.V0
    have : 0 ≤ κ ^ j := by positivity
    gcongr; linarith)⟩⟩

theorem Lip1.add {κ R : ℝ} {G H} (hG : Lip1 κ R G) (hH : Lip1 κ R H) :
    Lip1 κ R (fun δ v => G δ v + H δ v) := by
  obtain ⟨c, hc, h⟩ := hG
  obtain ⟨c', hc', h'⟩ := hH
  refine ⟨c + c', by positivity, fun δ δ' v v' V ε η hn => ?_⟩
  obtain ⟨h1, h2⟩ := h _ _ _ _ _ _ _ hn
  obtain ⟨h1', h2'⟩ := h' _ _ _ _ _ _ _ hn
  constructor
  · exact (abs_add_le _ _).trans (add_le_add h1 h1')
  · have : G δ v + H δ v - (G δ' v' + H δ' v') = (G δ v - G δ' v') + (H δ v - H δ' v') := by ring
    rw [this, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h2 h2')

theorem Lip0.add {κ R : ℝ} {G H} (hG : Lip0 κ R G) (hH : Lip0 κ R H) :
    Lip0 κ R (fun δ v => G δ v + H δ v) := by
  obtain ⟨c, hc, h⟩ := hG
  obtain ⟨c', hc', h'⟩ := hH
  refine ⟨c + c', by positivity, fun δ δ' v v' V ε η hn => ?_⟩
  obtain ⟨h1, h2⟩ := h _ _ _ _ _ _ _ hn
  obtain ⟨h1', h2'⟩ := h' _ _ _ _ _ _ _ hn
  constructor
  · rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add h1 h1')
  · have : G δ v + H δ v - (G δ' v' + H δ' v') = (G δ v - G δ' v') + (H δ v - H δ' v') := by ring
    rw [this, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h2 h2')

theorem mul_diff_bound {g g' h h' a b x y : ℝ} (hg : |g| ≤ a) (hh : |h'| ≤ b)
    (h1 : |h - h'| ≤ x) (h2 : |g - g'| ≤ y) : |g * h - g' * h'| ≤ a * x + y * b := by
  have : g * h - g' * h' = g * (h - h') + (g - g') * h' := by ring
  rw [this]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul hg h1 (abs_nonneg _) ((abs_nonneg _).trans hg)
  · rw [abs_mul]; exact mul_le_mul h2 hh (abs_nonneg _) ((abs_nonneg _).trans h2)

theorem Lip1.mul {κ R : ℝ} {G H} (hG : Lip1 κ R G) (hH : Lip1 κ R H) :
    Lip1 κ R (fun δ v => G δ v * H δ v) := by
  obtain ⟨c, hc, h⟩ := hG
  obtain ⟨c', hc', h'⟩ := hH
  refine ⟨2 * (c * c'), by positivity, fun δ δ' v v' V ε η hn => ?_⟩
  obtain ⟨h1, h2⟩ := h _ _ _ _ _ _ _ hn
  obtain ⟨h1', h2'⟩ := h' _ _ _ _ _ _ _ hn
  have h3' := (h' _ _ _ _ _ _ _ hn.symm).1
  constructor
  · rw [abs_mul]
    have := mul_le_mul h1 h1' (abs_nonneg _) hc
    nlinarith [mul_nonneg hc hc']
  · refine (mul_diff_bound h1 h3' h2' h2).trans (le_of_eq (by ring))

theorem Lip0.mul {κ R : ℝ} (hR : 0 ≤ R) {G H} (hG : Lip1 κ R G) (hH : Lip0 κ R H) :
    Lip0 κ R (fun δ v => G δ v * H δ v) := by
  obtain ⟨c, hc, h⟩ := hG
  obtain ⟨c', hc', h'⟩ := hH
  refine ⟨(2 + R) * (c * c'), by positivity, fun δ δ' v v' V ε η hn => ?_⟩
  obtain ⟨h1, h2⟩ := h _ _ _ _ _ _ _ hn
  obtain ⟨h1', h2'⟩ := h' _ _ _ _ _ _ _ hn
  have h3' := (h' _ _ _ _ _ _ _ hn.symm).1
  have e0 := hn.e0; have h0 := hn.h0; have V0 := hn.V0; have VR := hn.VR
  have hcc := mul_nonneg hc hc'
  constructor
  · rw [abs_mul]
    have := mul_le_mul h1 h1' (abs_nonneg _) hc
    have h5 : 0 ≤ (1 + R) * (c * c' * V) := by positivity
    nlinarith
  · refine (mul_diff_bound h1 h3' h2' h2).trans ?_
    have h5 : 0 ≤ (c * c') * (ε * (R - V) + ε + (1 + R) * (η * V) - η * V) := by
      apply mul_nonneg hcc
      have : 0 ≤ ε * (R - V) := mul_nonneg e0 (by linarith)
      have : 0 ≤ η * V := mul_nonneg h0 V0
      nlinarith [mul_nonneg hR this]
    nlinarith

theorem Lip0.smul {κ R : ℝ} (hR : 0 ≤ R) (a : ℝ) {H} (hH : Lip0 κ R H) :
    Lip0 κ R (fun δ v => a * H δ v) := Lip0.mul hR (Lip1.const κ R a) hH

/-! ## The uniform polynomial -/

/-- `∏_{j<k} (1 - jδ)`. -/
noncomputable def Dp : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, δ => Dp k δ * (1 - k * δ)

theorem Dp_zero (δ : ℝ) : Dp 0 δ = 1 := rfl
theorem Dp_succ (k : ℕ) (δ : ℝ) : Dp (k + 1) δ = Dp k δ * (1 - k * δ) := rfl
theorem Dp_one (δ : ℝ) : Dp 1 δ = 1 := by simp [Dp]

theorem Dp_lip (κ R : ℝ) (k : ℕ) : Lip1 κ R (fun δ _ => Dp k δ) := by
  induction k with
  | zero => exact Lip1.const κ R 1
  | succ k ih =>
    have := ih.mul ((Lip1.const κ R 1).add ((Lip1.const κ R (-k)).mul (Lip1.id κ R)))
    refine cast (congrArg _ ?_) this
    funext δ v; rw [Dp_succ]; ring

theorem Dp_sub_one (κ R : ℝ) (k : ℕ) :
    ∃ E : ℝ → (ℕ → ℝ) → ℝ, Lip1 κ R E ∧ ∀ δ v, Dp k δ - 1 = δ * E δ v := by
  induction k with
  | zero => exact ⟨fun _ _ => 0, Lip1.const κ R 0, fun δ v => by simp [Dp]⟩
  | succ k ih =>
    obtain ⟨E, hE, h⟩ := ih
    refine ⟨fun δ v => E δ v + (-k : ℝ) * Dp k δ,
      hE.add ((Lip1.const κ R (-k)).mul (Dp_lip κ R k)), fun δ v => ?_⟩
    rw [Dp_succ]; linear_combination h δ v

/-! ## The recursion -/

/-- Normalized power-weighted injective sums. -/
noncomputable def aa (δ : ℝ) (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => 1 + v j
  | k + 1, j => (1 + v j) * aa δ v k 0 - (k + 1) * δ * aa δ v k (j + 1)

theorem aa_expand {κ R : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) (k : ℕ) : ∀ j : ℕ,
    ∃ H : ℝ → (ℕ → ℝ) → ℝ, Lip0 κ R H ∧ ∀ δ v, v 0 = 0 →
      aa δ v k j = Dp (k + 1) δ + v j + δ * H δ v := by
  induction k with
  | zero =>
    intro j
    refine ⟨fun _ _ => 0 * 0, ?_, fun δ v _ => by simp [aa, Dp_one]⟩
    exact ⟨0, le_rfl, fun δ δ' v v' V ε η hn => by simp⟩
  | succ k ih =>
    intro j
    obtain ⟨H0, hH0, h0⟩ := ih 0
    obtain ⟨H1, hH1, h1⟩ := ih (j + 1)
    obtain ⟨E, hE, hEe⟩ := Dp_sub_one κ R (k + 1)
    have hvj := Lip0.coord κ R hκ j
    have hvj1 := Lip0.coord κ R hκ (j + 1)
    refine ⟨fun δ v => (E δ v * v j + (1 + v j) * H0 δ v) +
      (-(k + 1) : ℝ) * (v (j + 1) + δ * H1 δ v), ?_, ?_⟩
    · exact ((Lip0.mul hR hE hvj).add
        (Lip0.mul hR ((Lip1.const κ R 1).add (hvj.toLip1 hR)) hH0)).add
        (Lip0.smul hR _ (hvj1.add (Lip0.mul hR (Lip1.id κ R) hH1)))
    · intro δ v hv
      rw [aa, h0 δ v hv, h1 δ v hv, hv, Dp_succ (k + 1)]
      push_cast
      linear_combination v j * hEe δ v

theorem aa_second {κ R : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) (k : ℕ) :
    ∃ H : ℝ → (ℕ → ℝ) → ℝ, Lip0 κ R H ∧ ∀ δ v, v 0 = 0 →
      aa δ v k 0 = Dp (k + 1) δ - ((k + 1) * k / 2 : ℝ) * δ * v 1 + δ ^ 2 * H δ v := by
  induction k with
  | zero =>
    exact ⟨fun _ _ => 0, ⟨0, le_rfl, fun δ δ' v v' V ε η hn => by simp⟩,
      fun δ v hv => by simp [aa, Dp_one, hv]⟩
  | succ k ih =>
    obtain ⟨H0, hH0, h0⟩ := ih
    obtain ⟨H1, hH1, h1⟩ := aa_expand hκ hR k 1
    refine ⟨fun δ v => H0 δ v + (-(k + 1) : ℝ) * H1 δ v, hH0.add (Lip0.smul hR _ hH1), ?_⟩
    intro δ v hv
    rw [aa, h0 δ v hv, h1 δ v hv, hv, Dp_succ (k + 1)]
    push_cast; ring

/-- Normalized injective sums avoiding a point of weight `w`. -/
noncomputable def gg (δ : ℝ) (v : ℕ → ℝ) (w : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => aa δ v k 0 - (k + 1) * δ * w * gg δ v w k

theorem gg_expand {κ R W : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hW : 0 ≤ W) (k : ℕ) :
    ∃ c, 0 ≤ c ∧ ∀ δ v w V, 0 ≤ δ → δ ≤ 1 → v 0 = 0 → |w| ≤ W → 0 ≤ V → V ≤ R →
      (∀ j, |v j| ≤ κ ^ j * V) →
      |gg δ v w k - Dp (k + 1) δ - k * δ * (1 - w) + (k * (k - 1) / 2 : ℝ) * δ * v 1| ≤
        c * δ ^ 2 * (|1 - w| + V) := by
  induction k with
  | zero =>
    exact ⟨0, le_rfl, fun δ v w V _ _ _ _ _ _ _ => by simp [gg, Dp_one]⟩
  | succ k ih =>
    obtain ⟨c, hc, ih⟩ := ih
    obtain ⟨H, ⟨cH, hcH, hH⟩, hHe⟩ := aa_second hκ hR k
    obtain ⟨E, ⟨cE, hcE, hE⟩, hEe⟩ := Dp_sub_one κ R (k + 1)
    refine ⟨cH + (k + 1) * (W * (c + k + k ^ 2 * κ) + cE), by positivity, ?_⟩
    intro δ v w V hδ hδ1 hv hw hV hVR hvb
    have hn : Near κ R δ δ v v V 0 0 := ⟨hV, hVR, by rw [abs_of_nonneg hδ]; exact hδ1,
      by rw [abs_of_nonneg hδ]; exact hδ1, hvb, hvb, by simp, by simp⟩
    have i1 := ih δ v w V hδ hδ1 hv hw hV hVR hvb
    have i2 := (hH _ _ _ _ _ _ _ hn).1
    have i3 := (hE _ _ _ _ _ _ _ hn).1
    have i4 := hEe δ v
    have hv1 := hvb 1
    rw [pow_one] at hv1
    set X := gg δ v w k - Dp (k + 1) δ - k * δ * (1 - w) + (k * (k - 1) / 2 : ℝ) * δ * v 1
    have hY : gg δ v w k - Dp (k + 1) δ = X + k * δ * (1 - w) - (k * (k - 1) / 2 : ℝ) * δ * v 1 := by
      simp only [X]; ring
    have ha := abs_nonneg (1 - w)
    have hS : 0 ≤ |1 - w| + V := by positivity
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hYb : |gg δ v w k - Dp (k + 1) δ| ≤ (c + k + k ^ 2 * κ) * δ * (|1 - w| + V) := by
      rw [hY]
      have e1 : |X| ≤ c * δ * (|1 - w| + V) := by
        refine i1.trans ?_
        have : δ ^ 2 ≤ δ := by nlinarith
        gcongr
      have e2 : |k * δ * (1 - w)| ≤ k * δ * (|1 - w| + V) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ k * δ)]
        gcongr; linarith
      have e3 : |(k * (k - 1) / 2 : ℝ) * δ * v 1| ≤ k ^ 2 * κ * δ * (|1 - w| + V) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hδ]
        have e4 : |(k * (k - 1) / 2 : ℝ)| ≤ k ^ 2 := by
          rcases Nat.eq_zero_or_pos k with h | h
          · subst h; simp
          · have : (1 : ℝ) ≤ k := by exact_mod_cast h
            rw [abs_of_nonneg (by nlinarith)]; nlinarith
        calc |(k * (k - 1) / 2 : ℝ)| * δ * |v 1| ≤ k ^ 2 * δ * (κ * V) := by gcongr
          _ ≤ k ^ 2 * δ * (κ * (|1 - w| + V)) := by gcongr; linarith
          _ = _ := by ring
      calc |X + k * δ * (1 - w) - (k * (k - 1) / 2 : ℝ) * δ * v 1|
          ≤ |X| + |k * δ * (1 - w)| + |(k * (k - 1) / 2 : ℝ) * δ * v 1| :=
            (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
        _ ≤ _ := by linarith
    have key : gg δ v w (k + 1) - Dp (k + 1 + 1) δ - ((k + 1 : ℕ) : ℝ) * δ * (1 - w) +
        (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 : ℝ) * δ * v 1 =
        δ ^ 2 * H δ v + -((k + 1) * δ * (w * (gg δ v w k - Dp (k + 1) δ))) +
          (k + 1) * δ * ((1 - w) * (δ * E δ v)) := by
      rw [gg, hHe δ v hv, Dp_succ (k + 1), ← i4]; push_cast; ring
    rw [key]
    have f1 : |δ ^ 2 * H δ v| ≤ cH * δ ^ 2 * (|1 - w| + V) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ ^ 2)]
      calc δ ^ 2 * |H δ v| ≤ δ ^ 2 * (cH * V) := by gcongr
        _ ≤ δ ^ 2 * (cH * (|1 - w| + V)) := by gcongr; linarith
        _ = _ := by ring
    have f2 : |-((k + 1) * δ * (w * (gg δ v w k - Dp (k + 1) δ)))| ≤
        (k + 1) * (W * (c + k + k ^ 2 * κ)) * δ ^ 2 * (|1 - w| + V) := by
      rw [abs_neg, abs_mul, abs_mul w, abs_of_nonneg (by positivity : 0 ≤ (k + 1) * δ)]
      calc (k + 1) * δ * (|w| * |gg δ v w k - Dp (k + 1) δ|)
          ≤ (k + 1) * δ * (W * ((c + k + k ^ 2 * κ) * δ * (|1 - w| + V))) := by gcongr
        _ = _ := by ring
    have f3 : |(k + 1) * δ * ((1 - w) * (δ * E δ v))| ≤
        (k + 1) * cE * δ ^ 2 * (|1 - w| + V) := by
      rw [abs_mul, abs_mul (1 - w), abs_mul δ, abs_of_nonneg hδ,
        abs_of_nonneg (by positivity : 0 ≤ (k + 1) * δ)]
      calc (k + 1) * δ * (|1 - w| * (δ * |E δ v|)) ≤ (k + 1) * δ * ((|1 - w| + V) * (δ * cE)) := by
            gcongr; linarith
        _ = _ := by ring
    calc _ ≤ |δ ^ 2 * H δ v| + |-((k + 1) * δ * (w * (gg δ v w k - Dp (k + 1) δ)))| +
          |(k + 1) * δ * ((1 - w) * (δ * E δ v))| :=
          (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ _ := by linarith

/-- The first-order variation of `Dp`. -/
theorem Dp_diff (k : ℕ) : ∃ c, 0 ≤ c ∧ ∀ δ δ', 0 ≤ δ → δ ≤ 1 → 0 ≤ δ' → δ' ≤ 1 →
    |Dp k δ - Dp k δ' + (k * (k - 1) / 2 : ℝ) * (δ - δ')| ≤ c * |δ - δ'| * (δ + δ') := by
  induction k with
  | zero => exact ⟨0, le_rfl, fun δ δ' _ _ _ _ => by simp [Dp]⟩
  | succ k ih =>
    obtain ⟨c, hc, ih⟩ := ih
    obtain ⟨E, ⟨cE, hcE, hE⟩, hEe⟩ := Dp_sub_one 0 0 k
    refine ⟨c + k * (k * (k - 1) / 2 + c * 2) + k * cE, ?_, ?_⟩
    · have : (0 : ℝ) ≤ k * (k - 1) / 2 := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp
        · have : (1 : ℝ) ≤ k := by exact_mod_cast h
          nlinarith
      positivity
    intro δ δ' h0 h1 h0' h1'
    have i1 := ih δ δ' h0 h1 h0' h1'
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hC : (0 : ℝ) ≤ k * (k - 1) / 2 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h
        nlinarith
    have hn : Near 0 0 δ' δ' (fun _ => 0) (fun _ => 0) 0 0 0 := ⟨le_rfl, le_rfl,
      by rw [abs_of_nonneg h0']; exact h1', by rw [abs_of_nonneg h0']; exact h1',
      by simp, by simp, by simp, by simp⟩
    have i2 := (hE _ _ _ _ _ _ _ hn).1
    have i3 := hEe δ' (fun _ => 0)
    set X := Dp k δ - Dp k δ' + (k * (k - 1) / 2 : ℝ) * (δ - δ')
    have hY : Dp k δ - Dp k δ' = X - (k * (k - 1) / 2 : ℝ) * (δ - δ') := by simp only [X]; ring
    have ha := abs_nonneg (δ - δ')
    have hYb : |Dp k δ - Dp k δ'| ≤ (k * (k - 1) / 2 + c * 2) * |δ - δ'| := by
      rw [hY]
      have e2 : |(k * (k - 1) / 2 : ℝ) * (δ - δ')| = (k * (k - 1) / 2 : ℝ) * |δ - δ'| := by
        rw [abs_mul, abs_of_nonneg hC]
      have e1 : |X| ≤ c * |δ - δ'| * 2 := i1.trans (by gcongr; linarith)
      calc _ ≤ |X| + |(k * (k - 1) / 2 : ℝ) * (δ - δ')| := abs_sub _ _
        _ ≤ _ := by rw [e2]; linarith
    have key : Dp (k + 1) δ - Dp (k + 1) δ' +
        (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 : ℝ) * (δ - δ') =
        X + -(k * δ * (Dp k δ - Dp k δ')) + -(k * (δ - δ') * (δ' * E δ' (fun _ => 0))) := by
      rw [Dp_succ, Dp_succ, ← i3]; simp only [X]; push_cast; ring
    rw [key]
    have f2 : |-(k * δ * (Dp k δ - Dp k δ'))| ≤
        k * (k * (k - 1) / 2 + c * 2) * |δ - δ'| * (δ + δ') := by
      rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ k * δ)]
      calc k * δ * |Dp k δ - Dp k δ'| ≤ k * (δ + δ') * ((k * (k - 1) / 2 + c * 2) * |δ - δ'|) := by
            gcongr; linarith
        _ = _ := by ring
    have f3 : |-(k * (δ - δ') * (δ' * E δ' (fun _ => 0)))| ≤ k * cE * |δ - δ'| * (δ + δ') := by
      rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hk0, abs_of_nonneg h0']
      calc k * |δ - δ'| * (δ' * |E δ' (fun _ => 0)|) ≤ k * |δ - δ'| * ((δ + δ') * cE) := by
            gcongr; linarith
        _ = _ := by ring
    calc _ ≤ |X| + |-(k * δ * (Dp k δ - Dp k δ'))| + |-(k * (δ - δ') * (δ' * E δ' (fun _ => 0)))| :=
          (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ _ := by linarith

end YanPengDisjointUnions
