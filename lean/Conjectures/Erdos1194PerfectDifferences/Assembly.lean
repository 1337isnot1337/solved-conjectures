import Conjectures.Erdos1194PerfectDifferences.Reduction
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Erdős #1194: replacement stages and the final assembly

From a `Primary` family (proof.md §3) we build the replacement stages of proof.md §4 by the
greedy count, combine all stages into a `Stages` family and apply the selection of §5.
-/

open Finset

namespace Erdos1194PerfectDifferences

/-- The lower bound `2^400000` for `p`, as an opaque constant for `omega`. -/
def bigBound : ℕ := 2 ^ 400000

theorem exists_level {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) {n : ℕ} (hn : 0 < n) :
    ∃ k, p ^ (k - 1) < 2 * n ∧ 2 * n < p ^ k := by
  have hex : ∃ k, 2 * n < p ^ k := ⟨2 * n, Nat.lt_pow_self (by omega)⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  have h0 : Nat.find hex ≠ 0 := by
    intro h; have := Nat.find_spec hex; rw [h, pow_zero] at this; omega
  have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  have hle : p ^ (Nat.find hex - 1) ≤ 2 * n := not_lt.mp hmin
  have hne : p ^ (Nat.find hex - 1) ≠ 2 * n := by
    intro h
    have : Odd (p ^ (Nat.find hex - 1)) := hodd.pow
    rw [h] at this
    exact Nat.not_even_iff_odd.mpr this (even_two_mul n)
  omega

namespace Primary

variable {p M k0 : ℕ} (P : Primary p M k0)

/-- Labels of level `l` without a primary row. -/
def omitted (l : ℕ) : Finset ℕ := (levelSet p l).filter (fun n => ∀ r ∈ P.rows l, r.1 ≠ n)

/-- The positive labels of levels below `k₀`. -/
def small (_P : Primary p M k0) : Finset ℕ :=
  (range (p ^ k0)).filter (fun n => 0 < n ∧ 2 * n < p ^ (k0 - 1))

/-- Labels of the replacement stage of level `l` (proof.md §4): the omitted labels, and at
level `3k₀` also the labels of levels below `k₀`. -/
def repLabels (l : ℕ) : Finset ℕ :=
  if l < k0 then ∅ else P.omitted l ∪ (if l = 3 * k0 then P.small else ∅)

/-- Primary cross differences below `p^{H(l)+3}`. -/
def primShort (l : ℕ) : Finset ℤ :=
  ((range (Hc l + 3)).biUnion fun k => crossSet (P.rows k)).filter
    (fun v => v < (p : ℤ) ^ (Hc l + 3))

/-- A valid replacement stage at level `l`, given the earlier replacement cross differences. -/
def RepGood (l : ℕ) (hist : Finset ℤ) (R : Finset (ℕ × ℤ)) : Prop :=
  StageOK p M (2 * l + 1) R ∧ (∀ v ∈ crossSet R, v ∉ P.primShort l ∪ hist) ∧
    R.image Prod.fst = P.repLabels l

/-- A choice of replacement stage (when one exists). -/
noncomputable def repStep (l : ℕ) (hist : Finset ℤ) : Finset (ℕ × ℤ) := by
  classical exact if h : ∃ R, P.RepGood l hist R then Classical.choose h else ∅

/-- The cross differences of the replacement stages below level `l`. -/
noncomputable def hist : ℕ → Finset ℤ
  | 0 => ∅
  | l + 1 => hist l ∪ crossSet (P.repStep l (hist l))

/-- The replacement rows of level `l` (stage `2l + 1`). -/
noncomputable def repRows (l : ℕ) : Finset (ℕ × ℤ) := P.repStep l (P.hist l)

theorem hist_succ (l : ℕ) : P.hist (l + 1) = P.hist l ∪ crossSet (P.repRows l) := rfl

theorem crossSet_sub_hist {j l : ℕ} (h : j < l) : crossSet (P.repRows j) ⊆ P.hist l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [hist_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact (ih h).trans subset_union_left
    · exact subset_union_right

theorem repLabels_of_lt {l : ℕ} (hl : l < k0) : P.repLabels l = ∅ := by
  simp [repLabels, hl]

theorem mem_repLabels {l n : ℕ} (h : n ∈ P.repLabels l) :
    0 < n ∧ (n : ℤ) < (p : ℤ) ^ l := by
  unfold repLabels at h
  split_ifs at h with h1 h2
  · simp at h
  · rcases mem_union.mp h with h | h
    · obtain ⟨-, h3, h4⟩ := mem_filter.mp (mem_filter.mp h).1
      exact ⟨by omega, by exact_mod_cast (show n < p ^ l by omega)⟩
    · obtain ⟨h3, h4, -⟩ := mem_filter.mp h
      have h5 := mem_range.mp h3
      refine ⟨h4, ?_⟩
      have : p ^ k0 ≤ p ^ l := by
        rw [h2]
        rcases Nat.eq_zero_or_pos k0 with hk | hk
        · subst hk; simp
        · have hp : 0 < p := by
            by_contra h0
            have h0' : p = 0 := by omega
            subst h0'
            rw [zero_pow (by omega)] at h5; omega
          exact Nat.pow_le_pow_right hp (by omega)
      exact_mod_cast (show n < p ^ l by omega)
  · rcases mem_union.mp h with h | h
    · obtain ⟨-, h3, h4⟩ := mem_filter.mp (mem_filter.mp h).1
      exact ⟨by omega, by exact_mod_cast (show n < p ^ l by omega)⟩
    · simp at h

theorem card_repLabels_le (hp : 1 ≤ p) {l : ℕ} (hl : k0 ≤ l) :
    (P.repLabels l).card ≤ 2 * p ^ (l - l / 4000) := by
  unfold repLabels
  rw [ite_eq_right (by omega)]
  refine (card_union_le _ _).trans ?_
  have h1 := P.omit_le l hl
  have h2 : (if l = 3 * k0 then P.small else ∅).card ≤ p ^ (l - l / 4000) := by
    split_ifs with h
    · refine (card_filter_le _ _).trans ?_
      rw [card_range]
      exact Nat.pow_le_pow_right hp (by omega)
    · simp
  unfold omitted
  omega

theorem card_repLabels_le' (hp : 1 ≤ p) (l : ℕ) : (P.repLabels l).card ≤ 2 * p ^ l := by
  rcases Nat.lt_or_ge l k0 with h | h
  · simp [P.repLabels_of_lt h]
  · exact (P.card_repLabels_le hp h).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega)))

theorem card_eq_of_image {s : ℕ} {R : Finset (ℕ × ℤ)} (hR : StageOK p M s R) :
    R.card = (R.image Prod.fst).card :=
  (card_image_of_injOn (fun r hr r' hr' h => hR.lab_inj r hr r' hr' h)).symm

section Hyps

variable (hp : bigBound ≤ p) (hM : 20000 ≤ M) (hcode : 8 * sidonCode (2 * M) (2 * M) < p)
  (hk0 : 300000 + 10 * M ≤ k0)
include hp hM hcode hk0

/-- proof.md §4: given the earlier replacement differences (at most `16 l p^{2l}` of them),
the replacement stage of level `l` exists. -/
theorem exists_good (l : ℕ) (hist : Finset ℤ) (hh : hist.card ≤ 16 * l * p ^ (2 * l)) :
    ∃ R, P.RepGood l hist R := by
  have hp16 : 16 ≤ p := le_trans two_pow_big_ge_16 hp
  have hM0 : 0 < M := by omega
  rcases Nat.lt_or_ge l k0 with hl | hl
  · refine ⟨∅, StageOK.empty _ _ _, by simp [crossSet], ?_⟩
    rw [P.repLabels_of_lt hl]; simp
  have hl2 : (2 * l + 1) / 2 = l := by omega
  set F := P.primShort l ∪ hist
  have hF : F.card ≤ p ^ (2 * l + l / 20000 + 1) + 16 * l * p ^ (2 * l) :=
    (card_union_le _ _).trans (Nat.add_le_add (P.short l hl _) hh)
  have hfree2 : freeCount M l ≤ 2 * l := by
    unfold freeCount
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]; have := Hc_le l; omega
  have hcount := count_ineq hp hM (by omega : 300000 ≤ l) (by omega : 10 * M ≤ l)
    (le_refl (2 * p ^ (l - l / 4000))) hF freeCount_ge hfree2
  rw [← card_supply hp16 hcode hM0] at hcount
  obtain ⟨R, hR, hRF, hRT, -⟩ := exists_stage_rows (s := 2 * l + 1) F
    (2 * p ^ (l - l / 4000)) (supply p M l)
    (fun y hy n hn => by
      rw [hl2] at hn
      exact ⟨supply_isEnd hp16 hcode hM0 hy hn,
        supply_pos hp16 hM0 (by omega) hy⟩)
    (by rw [hl2]; exact hcount) (P.repLabels l) (P.card_repLabels_le (by omega) hl)
    (fun n hn => by rw [hl2]; exact P.mem_repLabels hn)
  exact ⟨R, hR, hRF, hRT⟩

theorem rep_good : ∀ l, P.RepGood l (P.hist l) (P.repRows l) ∧
    (P.hist l).card ≤ 16 * l * p ^ (2 * l) := by
  have hp1 : 1 ≤ p := le_trans (le_trans (by norm_num) two_pow_big_ge_16) hp
  have good : ∀ l, (P.hist l).card ≤ 16 * l * p ^ (2 * l) →
      P.RepGood l (P.hist l) (P.repRows l) := by
    intro l hh
    have hex := P.exists_good hp hM hcode hk0 l (P.hist l) hh
    unfold repRows repStep
    classical
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  intro l
  induction l with
  | zero => exact ⟨good 0 (by simp [hist]), by simp [hist]⟩
  | succ l ih =>
    have hg := good l ih.2
    have hh : (P.hist (l + 1)).card ≤ 16 * (l + 1) * p ^ (2 * (l + 1)) := by
      rw [hist_succ]
      refine (card_union_le _ _).trans ?_
      have h1 := card_crossSet_le (P.repRows l)
      have h2 : (P.repRows l).card ≤ 2 * p ^ l := by
        rw [card_eq_of_image hg.1, hg.2.2]; exact P.card_repLabels_le' hp1 l
      have h3 : 4 * (P.repRows l).card ^ 2 ≤ 16 * p ^ (2 * l) := by
        have := Nat.pow_le_pow_left h2 2
        rw [mul_pow, ← pow_mul, mul_comm l 2] at this
        omega
      have h4 : p ^ (2 * l) ≤ p ^ (2 * (l + 1)) := Nat.pow_le_pow_right hp1 (by omega)
      have h5 := ih.2
      have h6 : 16 * l * p ^ (2 * l) ≤ 16 * l * p ^ (2 * (l + 1)) :=
        Nat.mul_le_mul_left _ h4
      nlinarith
    exact ⟨good (l + 1) hh, hh⟩

/-- All stages: primary rows at even stages, replacement rows at odd stages. -/
noncomputable def allRows (s : ℕ) : Finset (ℕ × ℤ) :=
  if s % 2 = 0 then P.rows (s / 2) else P.repRows (s / 2)

omit hp hM hcode hk0 in
theorem allRows_even {s : ℕ} (h : s % 2 = 0) : P.allRows s = P.rows (s / 2) := by
  simp [allRows, h]

omit hp hM hcode hk0 in
theorem allRows_odd {s : ℕ} (h : s % 2 = 1) : P.allRows s = P.repRows (s / 2) := by
  simp [allRows, h]

theorem allRows_ok (s : ℕ) : StageOK p M s (P.allRows s) := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · rw [P.allRows_even h]
    have := P.ok (s / 2); rwa [show 2 * (s / 2) = s by omega] at this
  · rw [P.allRows_odd h]
    have := (P.rep_good hp hM hcode hk0 (s / 2)).1.1
    rwa [show 2 * (s / 2) + 1 = s by omega] at this

theorem repRows_low {l : ℕ} {r : ℕ × ℤ} (hr : r ∈ P.repRows l) : k0 ≤ l := by
  by_contra hl
  have := (P.rep_good hp hM hcode hk0 l).1.2.2
  rw [P.repLabels_of_lt (by omega), image_eq_empty] at this
  rw [this] at hr; simp at hr

theorem allRows_low (s : ℕ) (r : ℕ × ℤ) (hr : r ∈ P.allRows s) : k0 ≤ s / 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · rw [P.allRows_even h] at hr
    by_contra hl
    rw [P.below _ (by omega)] at hr; simp at hr
  · rw [P.allRows_odd h] at hr
    exact P.repRows_low hp hM hcode hk0 hr

/-- A replacement cross difference is never a primary cross difference. -/
theorem rep_vs_prim {l k : ℕ} {v : ℤ} (h1 : v ∈ crossSet (P.repRows l))
    (h2 : v ∈ crossSet (P.rows k)) : False := by
  have hp8 : 8 < p := lt_of_lt_of_le (by norm_num) (le_trans two_pow_big_ge_16 hp)
  obtain ⟨hpos, r, hr, r', hr', hne, x, hx, x', hx', rfl⟩ := mem_crossSet.mp h1
  obtain ⟨-, q, hq, q', hq', hne', y, hy, y', hy', hyy⟩ := mem_crossSet.mp h2
  have hg := P.rep_good hp hM hcode hk0 l
  have hl := P.repRows_low hp hM hcode hk0 hr
  have hl2 : (2 * l + 1) / 2 = l := by omega
  have hxlt := (hg.1.1.isEnd r hr x hx).lt_pow hp8 (by omega)
  rw [hl2] at hxlt
  have hx'p := hg.1.1.pos r' hr' x' hx'
  have hbig := (P.ok k).cross_big q hq q' hq' hne' y hy y' hy'
  rw [show 2 * k / 2 = k by omega, hyy, abs_of_pos hpos] at hbig
  have hexp : k + 10 * M < Hc l := by
    have : (p : ℤ) ^ (k + 10 * M) < (p : ℤ) ^ Hc l := by linarith
    exact (pow_lt_pow_iff_right₀ (by exact_mod_cast (show 1 < p by omega))).mp this
  have hmem : x - x' ∈ P.primShort l := by
    unfold primShort
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨k, mem_range.mpr (by omega), h2⟩, ?_⟩
    have : (p : ℤ) ^ Hc l ≤ (p : ℤ) ^ (Hc l + 3) :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) (by omega)
    linarith
  exact hg.1.2.1 _ h1 (mem_union_left _ hmem)

/-- Replacement cross differences of different levels are different. -/
theorem rep_vs_rep {l l' : ℕ} (hll : l < l') {v : ℤ} (h1 : v ∈ crossSet (P.repRows l))
    (h2 : v ∈ crossSet (P.repRows l')) : False :=
  (P.rep_good hp hM hcode hk0 l').1.2.1 v h2
    (mem_union_right _ (P.crossSet_sub_hist hll h1))

/-- proof.md §§3–4: primary and replacement stages together. -/
noncomputable def toStages : Stages p M where
  rows := P.allRows
  K0 := k0
  hK0 := by omega
  low := P.allRows_low hp hM hcode hk0
  isEnd s r hr := (P.allRows_ok hp hM hcode hk0 s).isEnd r hr
  pos s r hr := (P.allRows_ok hp hM hcode hk0 s).pos r hr
  lab_lt s r hr := (P.allRows_ok hp hM hcode hk0 s).lab_lt r hr
  lab_inj s := (P.allRows_ok hp hM hcode hk0 s).lab_inj
  cross_big s := (P.allRows_ok hp hM hcode hk0 s).cross_big
  cross_inj := by
    intro s s' r₁ h₁ r₂ h₂ h12 r₃ h₃ r₄ h₄ h34 x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hpos h
    by_cases hss : s = s'
    · subst hss
      exact ⟨rfl, (P.allRows_ok hp hM hcode hk0 s).cross_inj r₁ h₁ r₂ h₂ h12 r₃ h₃ r₄ h₄ h34
        x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hpos h⟩
    exfalso
    have hv1 : x₁ - x₂ ∈ crossSet (P.allRows s) :=
      mem_crossSet.mpr ⟨hpos, r₁, h₁, r₂, h₂, h12, x₁, hx₁, x₂, hx₂, rfl⟩
    have hv2 : x₁ - x₂ ∈ crossSet (P.allRows s') :=
      mem_crossSet.mpr ⟨hpos, r₃, h₃, r₄, h₄, h34, x₃, hx₃, x₄, hx₄, h.symm⟩
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;>
      rcases Nat.mod_two_eq_zero_or_one s' with hs' | hs'
    · rw [P.allRows_even hs] at h₁ h₂
      rw [P.allRows_even hs'] at h₃ h₄
      have := P.cross_inj _ _ r₁ h₁ r₂ h₂ h12 r₃ h₃ r₄ h₄ h34 x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hpos h
      omega
    · rw [P.allRows_even hs] at hv1
      rw [P.allRows_odd hs'] at hv2
      exact P.rep_vs_prim hp hM hcode hk0 hv2 hv1
    · rw [P.allRows_odd hs] at hv1
      rw [P.allRows_even hs'] at hv2
      exact P.rep_vs_prim hp hM hcode hk0 hv1 hv2
    · rw [P.allRows_odd hs] at hv1
      rw [P.allRows_odd hs'] at hv2
      rcases lt_trichotomy (s / 2) (s' / 2) with hl | hl | hl
      · exact P.rep_vs_rep hp hM hcode hk0 hl hv1 hv2
      · omega
      · exact P.rep_vs_rep hp hM hcode hk0 hl hv2 hv1

/-- proof.md §5: every positive label is a row label; its stage is its own level (at least
`k₀`) or the stage of level `3k₀` for the labels of levels below `k₀`. -/
theorem cover (hodd : Odd p) {n : ℕ} (hn : 0 < n) :
    ∃ s, ∃ r ∈ P.allRows s, r.1 = n ∧
      ((k0 ≤ s / 2 ∧ p ^ (s / 2 - 1) < 2 * n) ∨ s / 2 = 3 * k0) := by
  have hp3 : 3 ≤ p := le_trans (le_trans (by norm_num) two_pow_big_ge_16) hp
  obtain ⟨k, hk1, hk2⟩ := exists_level hp3 hodd hn
  rcases Nat.lt_or_ge k k0 with hk | hk
  · have hsm : n ∈ P.repLabels (3 * k0) := by
      unfold repLabels
      rw [ite_eq_right (by omega), ite_eq_left rfl]
      refine mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr ?_, hn, ?_⟩)
      · have : p ^ k ≤ p ^ k0 := Nat.pow_le_pow_right (by omega) hk.le
        omega
      · have : p ^ k ≤ p ^ (k0 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    have := (P.rep_good hp hM hcode hk0 (3 * k0)).1.2.2
    rw [← this] at hsm
    obtain ⟨r, hr, hrn⟩ := mem_image.mp hsm
    refine ⟨2 * (3 * k0) + 1, r, ?_, hrn, Or.inr (by omega)⟩
    rw [P.allRows_odd (by omega), show (2 * (3 * k0) + 1) / 2 = 3 * k0 by omega]
    exact hr
  · by_cases hprim : ∃ r ∈ P.rows k, r.1 = n
    · obtain ⟨r, hr, hrn⟩ := hprim
      refine ⟨2 * k, r, ?_, hrn, Or.inl ⟨by omega, by rwa [show 2 * k / 2 = k by omega]⟩⟩
      rw [P.allRows_even (by omega), show 2 * k / 2 = k by omega]
      exact hr
    · have hom : n ∈ P.repLabels k := by
        unfold repLabels
        rw [ite_eq_right (by omega)]
        refine mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
          hk1, hk2⟩, fun r hr h => hprim ⟨r, hr, h⟩⟩)
      have := (P.rep_good hp hM hcode hk0 k).1.2.2
      rw [← this] at hom
      obtain ⟨r, hr, hrn⟩ := mem_image.mp hom
      refine ⟨2 * k + 1, r, ?_, hrn, Or.inl ⟨by omega, by
        rwa [show (2 * k + 1) / 2 = k by omega]⟩⟩
      rw [P.allRows_odd (by omega), show (2 * k + 1) / 2 = k by omega]
      exact hr

end Hyps

end Primary

/-! ## The endpoint bound in real exponents -/

/-- `p^{H(k)} ≤ 8 p^3 n^{2.9999}` for a label `n` of level `k`. -/
theorem pow_Hc_le {p k n : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) (hn : p ^ (k - 1) < 2 * n) :
    ((p : ℝ) ^ Hc k) ≤ 8 * (p : ℝ) ^ 3 * (n : ℝ) ^ (2.9999 : ℝ) := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have hHc : (Hc k : ℝ) ≤ 2.9999 * k := by
    have h1 : Hc k * 10000 ≤ 29999 * k := by unfold Hc; omega
    have h2 : (Hc k : ℝ) * 10000 ≤ 29999 * k := by exact_mod_cast h1
    linarith
  have e1 : (p : ℝ) ^ Hc k = (p : ℝ) ^ ((Hc k : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
  have h1 : (p : ℝ) ^ ((Hc k : ℕ) : ℝ) ≤ (p : ℝ) ^ ((2.9999 : ℝ) * k) :=
    Real.rpow_le_rpow_of_exponent_le hpR hHc
  have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk]; simp
  have e2 : (p : ℝ) ^ ((2.9999 : ℝ) * k) =
      ((p : ℝ) ^ ((k - 1 : ℕ) : ℝ)) ^ (2.9999 : ℝ) * (p : ℝ) ^ (2.9999 : ℝ) := by
    rw [← Real.rpow_mul hp0, ← Real.rpow_add (by linarith), hk']; ring_nf
  have h3 : (p : ℝ) ^ (2.9999 : ℝ) ≤ (p : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hpR (by norm_num)
  have h4 : ((p : ℝ) ^ ((k - 1 : ℕ) : ℝ)) ^ (2.9999 : ℝ) ≤ 8 * (n : ℝ) ^ (2.9999 : ℝ) := by
    rw [Real.rpow_natCast]
    have hn' : (p : ℝ) ^ (k - 1) ≤ 2 * (n : ℝ) := by exact_mod_cast hn.le
    calc ((p : ℝ) ^ (k - 1)) ^ (2.9999 : ℝ) ≤ (2 * (n : ℝ)) ^ (2.9999 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hn' (by norm_num)
      _ = (2 : ℝ) ^ (2.9999 : ℝ) * (n : ℝ) ^ (2.9999 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 8 * (n : ℝ) ^ (2.9999 : ℝ) := by
          gcongr
          calc (2 : ℝ) ^ (2.9999 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 8 := by rw [Real.rpow_natCast]; norm_num
  have h5 : (0 : ℝ) ≤ ((p : ℝ) ^ ((k - 1 : ℕ) : ℝ)) ^ (2.9999 : ℝ) := by positivity
  rw [e1]
  calc (p : ℝ) ^ ((Hc k : ℕ) : ℝ) ≤ _ := h1
    _ = _ := e2
    _ ≤ 8 * (n : ℝ) ^ (2.9999 : ℝ) * (p : ℝ) ^ 3 :=
        mul_le_mul h4 h3 (by positivity) (by positivity)
    _ = 8 * (p : ℝ) ^ 3 * (n : ℝ) ^ (2.9999 : ℝ) := by ring

/-! ## The main reduction -/

/-- **Main reduction** (proof.md §§2, 4, 5).  For an odd `p ≥ 2^400000` and a block length
`M ≥ 20000` whose stage codes fit below `p/8`, the primary construction lemma gives a set `A`
of positive integers in which every `n ≥ 1` has exactly one representation `n = a - b` with
`a, b ∈ A`, and the larger endpoint satisfies `a ≤ C n^{2.9999}`. -/
theorem exists_perfect_of_primary {p M k0 : ℕ} (hp : 2 ^ 400000 ≤ p) (hodd : Odd p)
    (hM : 20000 ≤ M) (hcode : 8 * sidonCode (2 * M) (2 * M) < p) (P : Primary p M k0) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      (∀ n : ℕ, 0 < n → ∃! ab : ℕ × ℕ, ab.1 ∈ A ∧ ab.2 ∈ A ∧ (ab.1 : ℤ) - ab.2 = n) ∧
      ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ a ∈ A, ∀ b ∈ A, (a : ℤ) - b = n →
        (a : ℝ) ≤ C * (n : ℝ) ^ (2.9999 : ℝ) := by
  have hpB : bigBound ≤ p := hp
  have hp16 : 16 ≤ p := le_trans two_pow_big_ge_16 hp
  clear hp
  have hp8 : 8 < p := by omega
  have hM0 : 0 < M := by omega
  set k1 := k0 + 300000 + 10 * M
  set P' := P.raise k1 (by omega)
  have hk1 : 300000 + 10 * M ≤ k1 := by omega
  set X := P'.toStages hpB hM hcode hk1
  obtain ⟨hpos, hsid, hrep, hbound⟩ := X.perfect hp8 hM0
  refine ⟨{a : ℕ | (a : ℤ) ∈ X.selSet}, ?_, ?_, ?_⟩
  · intro a ha
    have := hpos _ ha
    exact_mod_cast this
  · intro n hn
    obtain ⟨s, r, hr, hrn, -⟩ := P'.cover hpB hM hcode hk1 hodd hn
    obtain ⟨a, ha, b, hb, hab⟩ := hrep s r hr
    rw [hrn] at hab
    have ha0 := hpos a ha
    have hb0 := hpos b hb
    refine ⟨(a.toNat, b.toNat), ⟨?_, ?_, ?_⟩, ?_⟩
    · show ((a.toNat : ℕ) : ℤ) ∈ X.selSet; rw [Int.toNat_of_nonneg ha0.le]; exact ha
    · show ((b.toNat : ℕ) : ℤ) ∈ X.selSet; rw [Int.toNat_of_nonneg hb0.le]; exact hb
    · simp only; rw [Int.toNat_of_nonneg ha0.le, Int.toNat_of_nonneg hb0.le]; exact hab
    · rintro ⟨c, d⟩ ⟨hc, hd, hcd⟩
      simp only at hc hd hcd
      have := hsid a ha b hb c hc d hd (by rw [hab, hcd])
      rcases this with ⟨h1, h2⟩ | ⟨h1, -⟩
      · ext
        · simp only; rw [h1]; simp
        · simp only; rw [h2]; simp
      · exfalso; rw [h1, sub_self] at hab
        have : (0 : ℤ) < n := by exact_mod_cast hn
        linarith
  · refine ⟨8 * (p : ℝ) ^ 3 * (p : ℝ) ^ Hc (3 * k1), ?_⟩
    intro n hn a ha b hb hab
    obtain ⟨s, r, hr, hrn, hcase⟩ := P'.cover hpB hM hcode hk1 hodd hn
    have hlt := hbound s r hr (by rw [hrn]; exact hn) a ha b hb (by rw [hrn]; exact hab)
    have hltR : (a : ℝ) < (p : ℝ) ^ Hc (s / 2) := by exact_mod_cast hlt
    have hp1R : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (2.9999 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have hP3 : (1 : ℝ) ≤ (p : ℝ) ^ Hc (3 * k1) := one_le_pow₀ hp1R
    have h8 : (1 : ℝ) ≤ 8 * (p : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (p : ℝ) ^ 3 := one_le_pow₀ hp1R
      linarith
    rcases hcase with ⟨hk, hlev⟩ | hk
    · have := pow_Hc_le (show 1 ≤ p by omega) (show 1 ≤ s / 2 by omega) hlev
      have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ (2.9999 : ℝ) := by positivity
      calc (a : ℝ) ≤ (p : ℝ) ^ Hc (s / 2) := hltR.le
        _ ≤ 8 * (p : ℝ) ^ 3 * (n : ℝ) ^ (2.9999 : ℝ) := this
        _ ≤ 8 * (p : ℝ) ^ 3 * (p : ℝ) ^ Hc (3 * k1) * (n : ℝ) ^ (2.9999 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hn0
          exact le_mul_of_one_le_right (by positivity) hP3
    · rw [hk] at hltR
      calc (a : ℝ) ≤ (p : ℝ) ^ Hc (3 * k1) := hltR.le
        _ = 1 * (p : ℝ) ^ Hc (3 * k1) * 1 := by ring
        _ ≤ 8 * (p : ℝ) ^ 3 * (p : ℝ) ^ Hc (3 * k1) * (n : ℝ) ^ (2.9999 : ℝ) := by
          gcongr

end Erdos1194PerfectDifferences
