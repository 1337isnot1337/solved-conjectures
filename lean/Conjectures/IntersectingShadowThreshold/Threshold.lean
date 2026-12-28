import Conjectures.IntersectingShadowThreshold.Sections
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Intersecting shadow thresholds: the finite formula (3)

This file defines the threshold `K` and proves `C ≤ K < 2C` together with the payment
estimate (13).
-/

namespace IntersectingShadowThreshold

open Finset
open scoped FinsetFamily

/-- `M(n)`: the largest size of a `t`-intersecting family `𝒜` of `k`-subsets of
`range n = {0, …, n - 1}` with `|∂^j 𝒜| < γ |𝒜|`, where `γ` is the ratio of width `w`.
It is zero if there is no such family. -/
noncomputable def maxBad (t j w k n : ℕ) : ℕ :=
  open Classical in
  ((powersetCard k (range n)).powerset.filter fun 𝒜 =>
    TInt t 𝒜 ∧ 0 < excess (widthRatio t j w) j 𝒜).sup card

/-- The pairs of families on `m = t + 2w + 2` points allowed in (3); here `d = t + w + 1`. -/
structure Pair (t j w ℓ : ℕ) (𝒜 ℬ : Finset (Finset ℕ)) : Prop where
  subA : 𝒜 ⊆ powersetCard (t + w + 1) (range (t + 2 * w + 2))
  subB : ℬ ⊆ powersetCard ℓ (range (t + 2 * w + 2))
  le : t ≤ ℓ
  lt : ℓ < t + w + 1
  neA : 𝒜.Nonempty
  neB : ℬ.Nonempty
  posA : 0 < excess (widthRatio t j w) j 𝒜
  negB : excess (widthRatio t j w) j ℬ < 0
  int : TInt t (𝒜 ∪ ℬ)

/-- The number (3). -/
noncomputable def pairValue (t j w : ℕ) (𝒜 ℬ : Finset (Finset ℕ)) : ℝ :=
  #𝒜 + excess (widthRatio t j w) j 𝒜 / ((#(∂^[j] ℬ) : ℝ) / #ℬ - widthRatio t j w)

/-- `C = C(m, d)` and the numbers (3). -/
def candidates (t j w : ℕ) : Set ℝ :=
  insert ((t + 2 * w + 2).choose (t + w + 1) : ℝ)
    {x | ∃ 𝒜 ℬ ℓ, Pair t j w ℓ 𝒜 ℬ ∧ x = pairValue t j w 𝒜 ℬ}

/-- The threshold `K` of Theorem 1, the maximum of the finite set `candidates`
(see `threshold_isGreatest`). -/
noncomputable def threshold (t j w : ℕ) : ℝ := sSup (candidates t j w)

lemma candidates_finite (t j w : ℕ) : (candidates t j w).Finite := by
  refine Set.Finite.insert _ ?_
  set G := (range (t + 2 * w + 2)).powerset.powerset
  refine ((G ×ˢ G).finite_toSet.image fun p => pairValue t j w p.1 p.2).subset ?_
  rintro x ⟨𝒜, ℬ, ℓ, h, rfl⟩
  refine ⟨(𝒜, ℬ), ?_, rfl⟩
  rw [mem_coe, mem_product, mem_powerset, mem_powerset]
  exact ⟨fun X hX => mem_powerset.2 (mem_powersetCard.1 (h.subA hX)).1,
    fun X hX => mem_powerset.2 (mem_powersetCard.1 (h.subB hX)).1⟩

theorem threshold_isGreatest (t j w : ℕ) : IsGreatest (candidates t j w) (threshold t j w) := by
  have hne : (candidates t j w).Nonempty := ⟨_, Set.mem_insert _ _⟩
  exact ⟨hne.csSup_mem (candidates_finite t j w),
    fun x hx => le_csSup (candidates_finite t j w).bddAbove hx⟩

lemma choose_le_threshold (t j w : ℕ) :
    ((t + 2 * w + 2).choose (t + w + 1) : ℝ) ≤ threshold t j w :=
  (threshold_isGreatest t j w).2 (Set.mem_insert _ _)

lemma pairValue_le_threshold {t j w ℓ : ℕ} {𝒜 ℬ : Finset (Finset ℕ)} (h : Pair t j w ℓ 𝒜 ℬ) :
    pairValue t j w 𝒜 ℬ ≤ threshold t j w :=
  (threshold_isGreatest t j w).2 (Set.mem_insert_of_mem _ ⟨𝒜, ℬ, ℓ, h, rfl⟩)

/-! ### Payment -/

/-- The bound for the score of a family of `d`-sets on `[r]`, uniform in `θ ≤ w / (γ j)`. -/
noncomputable def pay (t j w r : ℕ) : ℝ :=
  r.choose (t + w + 1) * (1 + thetaMax t j w * max 0 (R j t w - rho j (t + w + 1) r))

lemma pay_nonneg {t j : ℕ} (w r : ℕ) (hjt : j ≤ t) : 0 ≤ pay t j w r := by
  have := thetaMax_nonneg w hjt
  unfold pay; positivity

lemma score_le {t j w r : ℕ} (hjt : j ≤ t) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ thetaMax t j w)
    {𝒜 : Finset (Finset ℕ)} (h : 𝒜 ⊆ powersetCard (t + w + 1) (range r)) :
    #𝒜 + θ * excess (R j t w) j 𝒜 ≤ pay t j w r := by
  have hc : (#𝒜 : ℝ) ≤ r.choose (t + w + 1) := by
    have := card_le_card h
    rw [card_powersetCard, card_range] at this; exact_mod_cast this
  have hl := local_count (j := j) (a := t + w + 1) (r := r) (𝒜 := 𝒜)
    (fun X hX => (mem_powersetCard.1 (h hX)).2) (fun X hX => (mem_powersetCard.1 (h hX)).1)
  set ρ := rho j (t + w + 1) r with hρ
  have hl' : ρ * #𝒜 ≤ #(∂^[j] 𝒜) := hl
  have hA : (0 : ℝ) ≤ #𝒜 := by positivity
  have h2 : excess (R j t w) j 𝒜 ≤ max 0 (R j t w - ρ) * #𝒜 := by
    have := mul_le_mul_of_nonneg_right (le_max_right 0 (R j t w - ρ)) hA
    unfold excess; linarith
  have hm : 0 ≤ max 0 (R j t w - ρ) := le_max_left _ _
  have h3 : θ * excess (R j t w) j 𝒜 ≤ thetaMax t j w * (max 0 (R j t w - ρ) * #𝒜) :=
    (mul_le_mul_of_nonneg_left h2 h0).trans
      (mul_le_mul_of_nonneg_right h1 (mul_nonneg hm hA))
  have h4 : 0 ≤ 1 + thetaMax t j w * max 0 (R j t w - ρ) := by
    have := thetaMax_nonneg w hjt; positivity
  calc _ ≤ #𝒜 * (1 + thetaMax t j w * max 0 (R j t w - ρ)) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hc h4

lemma le_rho_low {t j : ℕ} (w : ℕ) (hj : j ≤ t) :
    R j t w ≤ rho j (t + w + 1) (t + 2 * w + 1) := by
  have h := rho_low w hj
  have hR := R_pos (v := w) hj
  have h1 : (0 : ℝ) < t + w + 1 - j := by
    have : (j : ℝ) ≤ t := by exact_mod_cast hj
    have : (0 : ℝ) ≤ w := by positivity
    linarith
  refine le_of_mul_le_mul_right ?_ h1
  rw [h]
  refine mul_le_mul_of_nonneg_left ?_ hR.le
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

lemma le_rho_mid {t j : ℕ} (w : ℕ) (hj : j ≤ t) :
    R j t w * (w + 1) ≤ rho j (t + w + 1) (t + 2 * w + 2) * (w + 1 + j) := by
  have h1 := rho_succ t j w w
  rw [show t + w + 1 + (w + 1) = t + 2 * w + 2 by ring,
    show t + w + 1 + w = t + 2 * w + 1 by ring] at h1
  rw [h1]
  exact mul_le_mul_of_nonneg_right (le_rho_low w hj) (by positivity)

lemma le_rho_high {t j : ℕ} (w : ℕ) (hj : j ≤ t) :
    R j t w * ((w + 1) * (w + 2)) ≤
      rho j (t + w + 1) (t + 2 * w + 3) * ((w + 1 + j) * (w + 2 + j)) := by
  have h1 := rho_succ t j w (w + 1)
  rw [show t + w + 1 + (w + 1 + 1) = t + 2 * w + 3 by ring,
    show t + w + 1 + (w + 1) = t + 2 * w + 2 by ring] at h1
  push_cast at h1
  have h2 := le_rho_mid w hj
  have hw : (0 : ℝ) ≤ w + 2 := by positivity
  have hw' : (0 : ℝ) ≤ w + 1 + j := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h2 hw]

lemma pay_low {t j w r : ℕ} (hj : j ≤ t) (hr : r ≤ t + 2 * w + 1) :
    pay t j w r = r.choose (t + w + 1) := by
  have h1 := (le_rho_low w hj).trans (rho_anti (j := j) (d := t + w + 1) hr)
  unfold pay
  rw [max_eq_left (by linarith)]; ring

lemma pay_mid {t j : ℕ} (w : ℕ) (hj : 1 ≤ j) (hjt : j ≤ t) :
    pay t j w (t + 2 * w + 2) < 2 * (t + 2 * w + 2).choose (t + w + 1) := by
  have hC : (0 : ℝ) < (t + 2 * w + 2).choose (t + w + 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hR := R_pos (v := w) hjt
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hw : (0 : ℝ) ≤ w := by positivity
  have h1 := le_rho_mid w hjt
  have key : thetaMax t j w * max 0 (R j t w - rho j (t + w + 1) (t + 2 * w + 2)) < 1 := by
    unfold thetaMax
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    rcases max_cases 0 (R j t w - rho j (t + w + 1) (t + 2 * w + 2)) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, mul_zero]; positivity
    · rw [h]
      have h2 : (R j t w - rho j (t + w + 1) (t + 2 * w + 2)) * (w + 1 + j) ≤ R j t w * j := by
        linarith
      refine lt_of_mul_lt_mul_right (a := (w : ℝ) + 1 + j) ?_ (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 hw
      have h4 : (w : ℝ) * (R j t w * j) < R j t w * j * (w + 1 + j) := by
        have : 0 < R j t w * j := by positivity
        nlinarith
      linarith
  unfold pay
  rw [mul_comm]
  exact mul_lt_mul_of_pos_right (by linarith) hC

lemma pay_high {t j : ℕ} (w : ℕ) (hj : 1 ≤ j) (hjt : j ≤ t) :
    pay t j w (t + 2 * w + 3) ≤
      9 / 16 * (t + 2 * w + 3) * (t + 2 * w + 2).choose (t + w + 1) := by
  have hC : (0 : ℝ) < (t + 2 * w + 2).choose (t + w + 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hR := R_pos (v := w) hjt
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hw : (0 : ℝ) ≤ w := by positivity
  have h1 := le_rho_high w hjt
  have hstep := choose_step (t + 2 * w + 2) (t + w + 1) (by omega)
  push_cast at hstep
  have key : thetaMax t j w * max 0 (R j t w - rho j (t + w + 1) (t + 2 * w + 3)) * (w + 2) ≤
      2 * w := by
    unfold thetaMax
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rcases max_cases 0 (R j t w - rho j (t + w + 1) (t + 2 * w + 3)) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, mul_zero, zero_mul]; positivity
    · rw [h]
      set q : ℝ := (w + 1 + j) * (w + 2 + j) with hq
      have hq0 : 0 < q := by positivity
      have h2 : (R j t w - rho j (t + w + 1) (t + 2 * w + 3)) * q ≤
          R j t w * (j * (2 * w + 3 + j)) := by
        have : R j t w * q = R j t w * ((w + 1) * (w + 2)) + R j t w * (j * (2 * w + 3 + j)) := by
          rw [hq]; ring
        linarith
      refine le_of_mul_le_mul_right (a := q) ?_ hq0
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ w * (w + 2))
      have h4 : (2 * w + 3 + j) * (w + 2) ≤ 2 * q := by rw [hq]; nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ w * (R j t w * j))
      linarith
  set y := thetaMax t j w * max 0 (R j t w - rho j (t + w + 1) (t + 2 * w + 3)) with hy
  have e : pay t j w (t + 2 * w + 3) = (t + 2 * w + 3).choose (t + w + 1) * (1 + y) := rfl
  rw [e]
  have h2 : ((t + 2 * w + 3).choose (t + w + 1) : ℝ) * (w + 2) =
      (t + 2 * w + 2).choose (t + w + 1) * (t + 2 * w + 3) := by linarith
  have hw2 : (0 : ℝ) < (w + 2) * (w + 2) := by positivity
  refine le_of_mul_le_mul_right ?_ hw2
  have h3 : ((t + 2 * w + 3).choose (t + w + 1) : ℝ) * (1 + y) * ((w + 2) * (w + 2)) =
      ((t + 2 * w + 2).choose (t + w + 1) * (t + 2 * w + 3)) * ((w + 2) + y * (w + 2)) := by
    rw [← h2]; ring
  rw [h3]
  have hT : (0 : ℝ) ≤ (t + 2 * w + 2).choose (t + w + 1) * (t + 2 * w + 3) := by positivity
  have h4 : (w + 2 : ℝ) + y * (w + 2) ≤ 9 / 16 * ((w + 2) * (w + 2)) := by
    nlinarith [sq_nonneg (3 * (w : ℝ) - 2)]
  have := mul_le_mul_of_nonneg_left h4 hT
  linarith

lemma sum_range_choose' (n d : ℕ) : ∑ r ∈ range n, r.choose d = n.choose (d + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

/-- The payment estimate (13). -/
theorem pay_sum {t j : ℕ} (w : ℕ) (hj : 1 ≤ j) (hjt : j < t) :
    ∑ r ∈ range (t + 2 * w + 4), pay t j w r <
      (t + 2 * w + 4) * (t + 2 * w + 2).choose (t + w + 1) := by
  rw [sum_range_succ, sum_range_succ]
  have h1 := pay_mid w hj hjt.le
  have h2 := pay_high w hj hjt.le
  have h3 : ∑ r ∈ range (t + 2 * w + 2), pay t j w r = (t + 2 * w + 2).choose (t + w + 2) := by
    rw [← sum_range_choose' (t + 2 * w + 2) (t + w + 1)]
    push_cast
    exact sum_congr rfl fun r hr => pay_low hjt.le (by have := mem_range.1 hr; omega)
  have h4 : (t + 2 * w + 2).choose (t + w + 2) ≤ (t + 2 * w + 2).choose (t + w + 1) := by
    have h := Nat.choose_succ_right_eq (t + 2 * w + 2) (t + w + 1)
    rw [show t + 2 * w + 2 - (t + w + 1) = w + 1 by omega] at h
    refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < t + w + 1 + 1)
    calc _ = _ := h
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have h4' : ((t + 2 * w + 2).choose (t + w + 2) : ℝ) ≤ (t + 2 * w + 2).choose (t + w + 1) := by
    exact_mod_cast h4
  have hC : (0 : ℝ) < (t + 2 * w + 2).choose (t + w + 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have ht : (2 : ℝ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
  have hw : (0 : ℝ) ≤ w := by positivity
  rw [h3]
  nlinarith [mul_nonneg hC.le (by linarith : (0 : ℝ) ≤ 7 * t + 14 * w - 14)]

/-! ### The bound (10) -/

lemma sized_of_subset {a n : ℕ} {𝒜 : Finset (Finset ℕ)} (h : 𝒜 ⊆ powersetCard a (range n)) :
    (𝒜 : Set (Finset ℕ)).Sized a := fun _ hX => (mem_powersetCard.1 (h hX)).2

lemma ground_of_subset {a n : ℕ} {𝒜 : Finset (Finset ℕ)} (h : 𝒜 ⊆ powersetCard a (range n)) :
    ∀ X ∈ 𝒜, X ⊆ range n := fun _ hX => (mem_powersetCard.1 (h hX)).1

lemma Reduces.subset {a n : ℕ} {𝒜 𝒜' : Finset (Finset ℕ)} (hr : Reduces 𝒜 𝒜')
    (h : 𝒜 ⊆ powersetCard a (range n)) : 𝒜' ⊆ powersetCard a (range n) := fun X hX =>
  mem_powersetCard.2 ⟨hr.ground n (ground_of_subset h) X hX, hr.sized a (sized_of_subset h) hX⟩

lemma Reduces.excess_le {g : ℝ} {j : ℕ} {𝒜 𝒜' : Finset (Finset ℕ)} (hr : Reduces 𝒜 𝒜') :
    excess g j 𝒜 ≤ excess g j 𝒜' := by
  have : (#(∂^[j] 𝒜') : ℝ) ≤ #(∂^[j] 𝒜) := by exact_mod_cast hr.shadow j
  unfold excess
  rw [hr.card]; linarith

/-- In a pair, `w ≥ 1` and the smaller family has shadow ratio at least `γ (w + j) / w`. -/
theorem Pair.gap {t j w ℓ : ℕ} (ht : 1 ≤ t) (hjt : j ≤ t) {𝒜 ℬ : Finset (Finset ℕ)}
    (h : Pair t j w ℓ 𝒜 ℬ) :
    1 ≤ w ∧ R j t w * (w + j) * #ℬ ≤ w * #(∂^[j] ℬ) := by
  obtain ⟨h1, h2, h3⟩ := tInt_union.1 h.int
  obtain ⟨𝒜', ℬ', s1, s2, r1, r2, t1, t2, t3⟩ := exists_shifted_pair 𝒜 ℬ
  have hpos : 0 < excess (R j t w) j 𝒜' := by
    have := h.posA
    rw [widthRatio_eq w hjt] at this
    exact this.trans_le r1.excess_le
  obtain ⟨X, hX, hmiss⟩ := exists_miss hjt hpos
  have hA := r1.subset h.subA
  have hB := r2.subset h.subB
  have hall : ∀ Y ∈ ℬ', 1 ≤ w ∧ Hit (t + 1) (w - 1) Y := by
    intro Y hY
    obtain ⟨r, hr⟩ := exists_prefix ht s1 (t3 t h3) hX hY
    refine hit_of_miss hmiss ?_ hr
    have h4 := pre_le_card Y r
    have h5 : #Y = ℓ := sized_of_subset hB hY
    have := h.lt
    omega
  have hne : ℬ'.Nonempty := by
    rw [← card_pos, r2.card]; exact h.neB.card_pos
  obtain ⟨Y, hY⟩ := hne
  have hw := (hall Y hY).1
  have hg := gap_ratio (j := j) hw hjt fun Y hY => (hall Y hY).2
  rw [r2.card] at hg
  refine ⟨hw, hg.trans ?_⟩
  have : (#(∂^[j] ℬ') : ℝ) ≤ #(∂^[j] ℬ) := by exact_mod_cast r2.shadow j
  gcongr

/-- A shadow ratio of at least `γ (w + j) / w` bounds the inverse of its excess over `γ`
by `w / (γ j)`. -/
lemma inv_le_of_gap {t j w : ℕ} (hw : 1 ≤ w) (hj : 1 ≤ j) (hjt : j ≤ t)
    {ℬ : Finset (Finset ℕ)} (hne : ℬ.Nonempty)
    (hg : R j t w * (w + j) * #ℬ ≤ w * #(∂^[j] ℬ)) :
    0 < (#(∂^[j] ℬ) : ℝ) / #ℬ - R j t w ∧
      1 / ((#(∂^[j] ℬ) : ℝ) / #ℬ - R j t w) ≤ thetaMax t j w := by
  have hB : (0 : ℝ) < #ℬ := by exact_mod_cast hne.card_pos
  have hR := R_pos (v := w) hjt
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 : R j t w * j / w ≤ (#(∂^[j] ℬ) : ℝ) / #ℬ - R j t w := by
    rw [le_sub_iff_add_le, div_add' _ _ _ hw'.ne', div_le_div_iff₀ hw' hB]
    linarith
  have h2 : 0 < R j t w * j / w := by positivity
  refine ⟨h2.trans_le h1, ?_⟩
  unfold thetaMax
  rw [← one_div_div (R j t w * j) (w : ℝ)]
  exact one_div_le_one_div_of_le h2 h1

lemma pairValue_lt {t j w ℓ : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t)
    {𝒜 ℬ : Finset (Finset ℕ)} (h : Pair t j w ℓ 𝒜 ℬ) :
    pairValue t j w 𝒜 ℬ < 2 * (t + 2 * w + 2).choose (t + w + 1) := by
  obtain ⟨hw, hg⟩ := h.gap ht hjt
  obtain ⟨h1, h2⟩ := inv_le_of_gap hw hj hjt h.neB hg
  have h3 := score_le hjt (by positivity) h2 h.subA
  refine lt_of_le_of_lt ?_ (pay_mid w hj hjt)
  rw [pairValue, widthRatio_eq w hjt]
  rw [one_div_mul_eq_div] at h3
  exact h3

/-- `K < 2C`. -/
theorem threshold_lt {t j w : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) :
    threshold t j w < 2 * (t + 2 * w + 2).choose (t + w + 1) := by
  rcases (threshold_isGreatest t j w).1 with h | ⟨𝒜, ℬ, ℓ, h, he⟩
  · rw [h]
    have : (0 : ℝ) < (t + 2 * w + 2).choose (t + w + 1) := by
      exact_mod_cast Nat.choose_pos (by omega)
    linarith
  · rw [he]; exact pairValue_lt (hj.trans hjt) hj hjt h

/-- For width zero `K = C = t + 2`. -/
theorem threshold_zero {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) : threshold t j 0 = t + 2 := by
  have hc : ((t + 2 * 0 + 2).choose (t + 0 + 1) : ℝ) = t + 2 := by
    have : (t + 2).choose (t + 1) = t + 2 := by
      rw [← Nat.choose_symm (by omega)]; simp
    exact_mod_cast this
  rcases (threshold_isGreatest t j 0).1 with h | ⟨𝒜, ℬ, ℓ, h, he⟩
  · rw [h, hc]
  · have := (h.gap (hj.trans hjt) hjt).1
    omega

end IntersectingShadowThreshold
