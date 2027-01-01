import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Recursion into the open cells of a partition

Section 7.2 in abstract form. An incidence set is a finite set of pairs of a point and a patch. If
each admissible set satisfies the weak bound of property 1, and can be split into boundary
incidences and cells as in (8), then it has `O(N^(4/3+δ))` members.
-/

namespace ErdosPurdySphericalTriangles

open Finset

/-- Hölder's inequality in the form used at each level of the recursion. -/
theorem holder_cells {ι : Type*} (J : Finset ι) (m l : ι → ℝ) (hm : ∀ i ∈ J, 0 ≤ m i)
    (hl : ∀ i ∈ J, 0 ≤ l i) :
    ∑ i ∈ J, (m i * l i) ^ ((2 : ℝ) / 3) ≤
      (∑ i ∈ J, m i ^ 2) ^ ((1 : ℝ) / 3) * (∑ i ∈ J, l i) ^ ((2 : ℝ) / 3) := by
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg J (f := fun i => m i ^ ((2 : ℝ) / 3))
    (g := fun i => l i ^ ((2 : ℝ) / 3)) hpq
    (fun i hi => Real.rpow_nonneg (hm i hi) _) (fun i hi => Real.rpow_nonneg (hl i hi) _)
  have e1 : ∀ i ∈ J, (m i ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) = m i ^ 2 := by
    intro i hi
    rw [← Real.rpow_mul (hm i hi), ← Real.rpow_natCast]; norm_num
  have e2 : ∀ i ∈ J, (l i ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = l i := by
    intro i hi
    rw [← Real.rpow_mul (hl i hi)]; norm_num
  rw [sum_congr rfl e1, sum_congr rfl e2] at h
  rw [sum_congr rfl fun i hi => Real.mul_rpow (hm i hi) (hl i hi)]
  convert h using 2
  norm_num

/-- Cauchy's inequality in the form used at each level of the recursion. -/
theorem cauchy_cells {ι : Type*} (J : Finset ι) (m l : ι → ℝ) (hl : ∀ i ∈ J, 0 ≤ l i) :
    ∑ i ∈ J, m i * √(l i) ≤ √(∑ i ∈ J, m i ^ 2) * √(∑ i ∈ J, l i) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt J m fun i => √(l i)
  rwa [sum_congr rfl fun i hi => Real.sq_sqrt (hl i hi)] at h

/-- The number of points of an incidence set. -/
def ptCard {α β : Type*} [DecidableEq α] (I : Finset (α × β)) : ℕ := (I.image Prod.fst).card

/-- The number of patches of an incidence set. -/
def paCard {α β : Type*} [DecidableEq β] (I : Finset (α × β)) : ℕ := (I.image Prod.snd).card

/-- One partition step for the incidence set `I`. The cell `0` is the partition boundary. Each
open cell has at most `c |A| / D⁴` points, each patch meets at most `c D²` open cells, and the
boundary incidences satisfy (8) with the constant `K`. -/
def PartitionStep {α β : Type*} [DecidableEq α] [DecidableEq β] (c K D : ℝ)
    (I : Finset (α × β)) : Prop :=
  ∃ cell : α → ℕ,
    (∀ j ≠ 0, (((I.image Prod.fst).filter fun a => cell a = j).card : ℝ) * D ^ 4 ≤
      c * ptCard I) ∧
    (∀ b, (((I.filter fun p => p.2 = b ∧ cell p.1 ≠ 0).image fun p => cell p.1).card : ℝ) ≤
      c * D ^ 2) ∧
    ((I.filter fun p => cell p.1 = 0).card : ℝ) ≤
      K * (((ptCard I : ℝ) * paCard I) ^ ((2 : ℝ) / 3) + ptCard I + paCard I)

section

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The sums over the open cells after one step. -/
theorem step_sums {c K D : ℝ} (hc : 0 ≤ c) (hD : 0 < D) {I : Finset (α × β)}
    (h : PartitionStep c K D I) : ∃ (J : Finset ℕ) (I' : ℕ → Finset (α × β)),
      (∀ j, I' j ⊆ I) ∧
      (I.card : ℝ) ≤ K * (((ptCard I : ℝ) * paCard I) ^ ((2 : ℝ) / 3) + ptCard I + paCard I)
        + ∑ j ∈ J, ((I' j).card : ℝ) ∧
      ∑ j ∈ J, (ptCard (I' j) : ℝ) ≤ ptCard I ∧
      ∑ j ∈ J, (ptCard (I' j) : ℝ) ^ 2 ≤ c / D ^ 4 * (ptCard I : ℝ) ^ 2 ∧
      ∑ j ∈ J, (paCard (I' j) : ℝ) ≤ c * D ^ 2 * paCard I := by
  obtain ⟨cell, h1, h2, h3⟩ := h
  let J := (I.image fun p => cell p.1).erase 0
  let I' : ℕ → Finset (α × β) := fun j => I.filter fun p => cell p.1 = j
  have hJ : ∀ j ∈ J, j ≠ 0 := fun j hj => (mem_erase.mp hj).1
  have him : ∀ j, (I' j).image Prod.fst ⊆ (I.image Prod.fst).filter fun a => cell a = j := by
    intro j a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨hp, hc⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_image_of_mem _ hp, hc⟩
  have hsum : ∑ j ∈ J, (ptCard (I' j) : ℝ) ≤ ptCard I := by
    have : ∑ j ∈ J, ptCard (I' j) ≤ ptCard I := by
      unfold ptCard
      rw [← card_biUnion]
      · refine card_le_card ?_
        intro a ha
        obtain ⟨j, -, ha⟩ := mem_biUnion.mp ha
        exact (mem_filter.mp (him j ha)).1
      · intro i _ j _ hij
        refine disjoint_left.mpr fun a ha ha' => hij ?_
        exact ((mem_filter.mp (him i ha)).2).symm.trans (mem_filter.mp (him j ha')).2
    exact_mod_cast this
  refine ⟨J, I', fun j => filter_subset _ _, ?_, hsum, ?_, ?_⟩
  · have hcov : I ⊆ (I.filter fun p => cell p.1 = 0) ∪ J.biUnion I' := by
      intro p hp
      by_cases h0 : cell p.1 = 0
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, h0⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨cell p.1,
          mem_erase.mpr ⟨h0, mem_image_of_mem (fun p => cell p.1) hp⟩, mem_filter.mpr ⟨hp, rfl⟩⟩)
    have := (card_le_card hcov).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    have h4 : (I.card : ℝ) ≤ (I.filter fun p => cell p.1 = 0).card + ∑ j ∈ J, ((I' j).card : ℝ) := by
      exact_mod_cast this
    linarith
  · have hmax : ∀ j ∈ J, (ptCard (I' j) : ℝ) ≤ c / D ^ 4 * ptCard I := by
      intro j hj
      have h4 : (ptCard (I' j) : ℝ) ≤ ((I.image Prod.fst).filter fun a => cell a = j).card := by
        exact_mod_cast card_le_card (him j)
      have h5 := h1 j (hJ j hj)
      have h6 : 0 < D ^ 4 := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ h6]
      exact le_trans (by gcongr) h5
    calc ∑ j ∈ J, (ptCard (I' j) : ℝ) ^ 2
        ≤ ∑ j ∈ J, c / D ^ 4 * ptCard I * ptCard (I' j) := by
          refine sum_le_sum fun j hj => ?_
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (hmax j hj) (Nat.cast_nonneg _)
      _ = c / D ^ 4 * ptCard I * ∑ j ∈ J, (ptCard (I' j) : ℝ) := by rw [mul_sum]
      _ ≤ c / D ^ 4 * ptCard I * ptCard I := by gcongr
      _ = _ := by ring
  · have hsw : ∑ j ∈ J, paCard (I' j) ≤ ∑ b ∈ I.image Prod.snd,
        ((I.filter fun p => p.2 = b ∧ cell p.1 ≠ 0).image fun p => cell p.1).card := by
      unfold paCard
      rw [← card_sigma, ← card_sigma]
      refine card_le_card_of_injOn (fun x => ⟨x.2, x.1⟩) ?_ ?_
      · rintro ⟨j, b⟩ h
        obtain ⟨hj, hb⟩ := mem_sigma.mp h
        obtain ⟨p, hp, hpb⟩ := mem_image.mp hb
        obtain ⟨hp, hpc⟩ := mem_filter.mp hp
        dsimp only at hpb hpc hj
        refine mem_sigma.mpr ⟨mem_image.mpr ⟨p, hp, hpb⟩, mem_image.mpr ⟨p, mem_filter.mpr
          ⟨hp, hpb, ?_⟩, hpc⟩⟩
        rw [hpc]; exact hJ j hj
      · rintro ⟨j, b⟩ - ⟨j', b'⟩ - h
        simp only [Sigma.mk.injEq, heq_eq_eq] at h ⊢
        exact ⟨h.2, h.1⟩
    calc ∑ j ∈ J, (paCard (I' j) : ℝ) ≤ ∑ b ∈ I.image Prod.snd,
          (((I.filter fun p => p.2 = b ∧ cell p.1 ≠ 0).image fun p => cell p.1).card : ℝ) := by
          exact_mod_cast hsw
      _ ≤ ∑ _b ∈ I.image Prod.snd, c * D ^ 2 := sum_le_sum fun b _ => h2 b
      _ = c * D ^ 2 * paCard I := by rw [sum_const, nsmul_eq_mul, paCard]; ring

/-- After `h` steps the incidence count is bounded by four terms. Their coefficients satisfy the
recurrences produced by Hölder's and Cauchy's inequalities. -/
theorem recursion_levels {c c1 K D : ℝ} (hc : 1 ≤ c) (hc1 : 0 ≤ c1) (hK : 0 ≤ K) (hD : 1 ≤ D)
    (Good : Finset (α × β) → Prop) (hsub : ∀ I I', I' ⊆ I → Good I → Good I')
    (weak : ∀ I, Good I → (I.card : ℝ) ≤ c1 * (ptCard I * √(paCard I) + paCard I))
    (step : ∀ I, Good I → PartitionStep c K D I) (h : ℕ) : ∀ I, Good I →
      (I.card : ℝ) ≤ K * h * c ^ h * ((ptCard I : ℝ) * paCard I) ^ ((2 : ℝ) / 3)
        + K * h * ptCard I + (K * h + c1) * (c * D ^ 2) ^ h * paCard I
        + c1 * (c / D) ^ h * (ptCard I * √(paCard I)) := by
  have hc0 : 0 < c := by linarith
  have hD0 : 0 < D := by linarith
  induction h with
  | zero => intro I hI; have := weak I hI; simp; linarith
  | succ h ih =>
    intro I hI
    obtain ⟨J, I', hI', h1, h2, h3, h4⟩ := step_sums hc0.le hD0 (step I hI)
    have hJ := sum_le_sum fun j (_ : j ∈ J) => ih (I' j) (hsub I (I' j) (hI' j) hI)
    simp only [sum_add_distrib, ← mul_sum] at hJ
    set m : ℝ := (ptCard I : ℝ)
    set l : ℝ := (paCard I : ℝ)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hl0 : 0 ≤ l := Nat.cast_nonneg _
    have e1 : ∑ j ∈ J, ((ptCard (I' j) : ℝ) * paCard (I' j)) ^ ((2 : ℝ) / 3) ≤
        c * (m * l) ^ ((2 : ℝ) / 3) := by
      refine (holder_cells J _ _ (fun _ _ => Nat.cast_nonneg _)
        (fun _ _ => Nat.cast_nonneg _)).trans ?_
      calc _ ≤ (c / D ^ 4 * m ^ 2) ^ ((1 : ℝ) / 3) * (c * D ^ 2 * l) ^ ((2 : ℝ) / 3) := by
            gcongr
        _ = c * (m * l) ^ ((2 : ℝ) / 3) := by
            have sq : ∀ v : ℝ, 0 ≤ v → v ^ ((2 : ℝ) / 3) = (v ^ 2) ^ ((1 : ℝ) / 3) := by
              intro v hv
              rw [← Real.rpow_natCast, ← Real.rpow_mul hv]; norm_num
            have x1 := sq (c * D ^ 2 * l) (by positivity)
            have x2 := sq (m * l) (by positivity)
            have x3 : c = (c ^ 3) ^ ((1 : ℝ) / 3) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
            rw [x1, x2, ← Real.mul_rpow (by positivity) (by positivity)]
            nth_rewrite 3 [x3]
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            congr 1
            field_simp
    have e2 : ∑ j ∈ J, (ptCard (I' j) : ℝ) * √(paCard (I' j)) ≤ c / D * (m * √l) := by
      refine (cauchy_cells J _ _ (fun _ _ => Nat.cast_nonneg _)).trans ?_
      calc _ ≤ √(c / D ^ 4 * m ^ 2) * √(c * D ^ 2 * l) := by gcongr
        _ = √((c / D) ^ 2 * (m ^ 2 * l)) := by
            rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
        _ = c / D * (m * √l) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
              Real.sqrt_mul (by positivity), Real.sqrt_sq hm0]
    have f1 : K * h * c ^ h * ∑ j ∈ J, ((ptCard (I' j) : ℝ) * paCard (I' j)) ^ ((2 : ℝ) / 3) ≤
        K * h * c ^ h * (c * (m * l) ^ ((2 : ℝ) / 3)) := by gcongr
    have f2 : K * h * ∑ j ∈ J, (ptCard (I' j) : ℝ) ≤ K * h * m := by gcongr
    have f3 : (K * h + c1) * (c * D ^ 2) ^ h * ∑ j ∈ J, (paCard (I' j) : ℝ) ≤
        (K * h + c1) * (c * D ^ 2) ^ h * (c * D ^ 2 * l) := by gcongr
    have f4 : c1 * (c / D) ^ h * ∑ j ∈ J, (ptCard (I' j) : ℝ) * √(paCard (I' j)) ≤
        c1 * (c / D) ^ h * (c / D * (m * √l)) := by gcongr
    have g1 : K * (m * l) ^ ((2 : ℝ) / 3) ≤ K * c ^ (h + 1) * (m * l) ^ ((2 : ℝ) / 3) := by
      have : 1 ≤ c ^ (h + 1) := one_le_pow₀ hc
      have h0 : 0 ≤ K * (m * l) ^ ((2 : ℝ) / 3) := by positivity
      nlinarith
    have g2 : K * l ≤ K * (c * D ^ 2) ^ (h + 1) * l := by
      have : 1 ≤ (c * D ^ 2) ^ (h + 1) :=
        one_le_pow₀ (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hD))
      have h0 : 0 ≤ K * l := by positivity
      nlinarith
    push_cast
    have r1 : K * (h + 1) * c ^ (h + 1) * (m * l) ^ ((2 : ℝ) / 3) =
        K * h * c ^ h * (c * (m * l) ^ ((2 : ℝ) / 3))
          + K * c ^ (h + 1) * (m * l) ^ ((2 : ℝ) / 3) := by ring
    have r2 : (K * (h + 1) + c1) * (c * D ^ 2) ^ (h + 1) * l =
        (K * h + c1) * (c * D ^ 2) ^ h * (c * D ^ 2 * l) + K * (c * D ^ 2) ^ (h + 1) * l := by ring
    have r3 : c1 * (c / D) ^ (h + 1) * (m * √l) = c1 * (c / D) ^ h * (c / D * (m * √l)) := by ring
    rw [r1, r2, r3]
    linarith

end

/-- The bound of Section 7.2. The cell constant `c` must not depend on the degree `D`, while the
boundary constant may. -/
theorem recursion_bound {c c1 δ : ℝ} (hc : 1 ≤ c) (hc1 : 0 ≤ c1) (hδ : 0 < δ) (K : ℕ → ℝ)
    (hK : ∀ D, 0 ≤ K D) : ∃ C : ℝ, 0 < C ∧ ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      (Good : Finset (α × β) → Prop), (∀ I I', I' ⊆ I → Good I → Good I') →
      (∀ I, Good I → (I.card : ℝ) ≤ c1 * (ptCard I * √(paCard I) + paCard I)) →
      (∀ D : ℕ, 1 ≤ D → ∀ I, Good I → PartitionStep c (K D) D I) →
      ∀ I, Good I → ∀ N : ℝ, 1 ≤ N → (ptCard I : ℝ) ≤ N → (paCard I : ℝ) ≤ N →
        (I.card : ℝ) ≤ C * N ^ ((4 : ℝ) / 3 + δ) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨D, hD2, hDc⟩ : ∃ D : ℕ, 2 ≤ D ∧ 2 * c ≤ (D : ℝ) ^ (6 * δ) := by
    have h := (tendsto_rpow_atTop (show 0 < 6 * δ by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    obtain ⟨D, h1, h2⟩ := ((h.eventually_ge_atTop (2 * c)).and
      (Filter.eventually_ge_atTop 2)).exists
    exact ⟨D, h2, h1⟩
  have hD1 : (1 : ℝ) < D := by exact_mod_cast hD2
  have hD0 : (0 : ℝ) < D := by linarith
  refine ⟨3 * K D + c1 + c1 * D + 1, by have := hK D; positivity, ?_⟩
  intro α β _ _ Good hsub weak step I hI N hN hm hl
  have hN0 : 0 < N := by linarith
  -- the number of steps
  obtain ⟨h, h1, h2⟩ : ∃ h : ℕ, ((D : ℝ) ^ 6) ^ h ≤ N ∧ N < ((D : ℝ) ^ 6) ^ (h + 1) :=
    exists_nat_pow_near hN (one_lt_pow₀ hD1 (by norm_num))
  have hlev := recursion_levels hc hc1 (hK D) hD1.le Good hsub weak (step D (by omega)) h I hI
  set m : ℝ := (ptCard I : ℝ)
  set l : ℝ := (paCard I : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hl0 : 0 ≤ l := Nat.cast_nonneg _
  have hKD := hK D
  set d : ℝ := (D : ℝ) ^ h with hd
  have hdpos : 0 < d := by positivity
  set ν : ℝ := N ^ ((1 : ℝ) / 6) with hν
  have hν0 : 0 < ν := by positivity
  have hν1 : 1 ≤ ν := Real.one_le_rpow hN (by norm_num)
  have hν6 : ν ^ 6 = N := by
    rw [hν, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hdν : d ≤ ν := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) hν0.le ?_
    rw [hν6, hd, ← pow_mul, mul_comm h 6, pow_mul]; exact h1
  have hνd : ν ≤ D * d := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
    rw [hν6, hd, ← pow_succ', ← pow_mul, mul_comm (h + 1) 6, pow_mul]; exact h2.le
  have h43 : N ^ ((4 : ℝ) / 3) = ν ^ 8 := by
    rw [hν, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have t1 : (m * l) ^ ((2 : ℝ) / 3) ≤ ν ^ 8 := by
    calc (m * l) ^ ((2 : ℝ) / 3) ≤ (N * N) ^ ((2 : ℝ) / 3) := by gcongr
      _ = ν ^ 8 := by
        rw [← h43, ← pow_two, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hlog : ((h : ℝ) + 1) * c ^ h ≤ N ^ δ := by
    have a1 : (h : ℝ) + 1 ≤ 2 ^ h := by exact_mod_cast Nat.lt_two_pow_self (n := h)
    calc ((h : ℝ) + 1) * c ^ h ≤ 2 ^ h * c ^ h := by gcongr
      _ = (2 * c) ^ h := (mul_pow _ _ _).symm
      _ ≤ ((D : ℝ) ^ (6 * δ)) ^ h := by gcongr
      _ = (((D : ℝ) ^ 6) ^ h) ^ δ := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul hD0.le, ← Real.rpow_mul hD0.le, ← Real.rpow_mul hD0.le]
          congr 1; push_cast; ring
      _ ≤ N ^ δ := by gcongr
  set L : ℝ := N ^ δ
  have hL0 : 0 ≤ L := by positivity
  have hch : 1 ≤ c ^ h := one_le_pow₀ hc
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hL1 : (h : ℝ) * c ^ h ≤ L := by nlinarith
  have hL2 : c ^ h ≤ L := by nlinarith
  have hL3 : (h : ℝ) ≤ L := by nlinarith
  have u1 : K D * h * c ^ h * (m * l) ^ ((2 : ℝ) / 3) ≤ K D * L * ν ^ 8 := by
    calc _ = K D * (h * c ^ h) * (m * l) ^ ((2 : ℝ) / 3) := by ring
      _ ≤ _ := by gcongr
  have u2 : K D * h * m ≤ K D * L * ν ^ 8 := by
    have : m ≤ ν ^ 8 := by
      calc m ≤ ν ^ 6 := by rw [hν6]; exact hm
        _ ≤ ν ^ 8 := pow_le_pow_right₀ hν1 (by norm_num)
    gcongr
  have u3 : (K D * h + c1) * (c * (D : ℝ) ^ 2) ^ h * l ≤ (K D + c1) * L * ν ^ 8 := by
    have e : (c * (D : ℝ) ^ 2) ^ h = c ^ h * d ^ 2 := by
      rw [mul_pow, hd, ← pow_mul, ← pow_mul, mul_comm 2 h]
    rw [e]
    calc (K D * h + c1) * (c ^ h * d ^ 2) * l
        = (K D * (h * c ^ h) + c1 * c ^ h) * d ^ 2 * l := by ring
      _ ≤ (K D * L + c1 * L) * ν ^ 2 * ν ^ 6 := by
          rw [hν6]; gcongr
      _ = _ := by ring
  have u4 : c1 * (c / D) ^ h * (m * √l) ≤ c1 * D * L * ν ^ 8 := by
    have e : (c / (D : ℝ)) ^ h = c ^ h / d := by rw [div_pow]
    have hs : √l ≤ ν ^ 3 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [← pow_mul, hν6]; exact hl
    have hinv : 1 / d ≤ D / ν := by
      rw [div_le_div_iff₀ hdpos hν0]; linarith
    rw [e]
    calc c1 * (c ^ h / d) * (m * √l) = c1 * c ^ h * (1 / d) * (m * √l) := by ring
      _ ≤ c1 * L * (D / ν) * (ν ^ 6 * ν ^ 3) := by
          have : m ≤ ν ^ 6 := by rw [hν6]; exact hm
          gcongr
      _ = c1 * D * L * ν ^ 8 := by field_simp
  have hfin : N ^ ((4 : ℝ) / 3 + δ) = ν ^ 8 * L := by rw [Real.rpow_add hN0, h43]
  rw [hfin]
  have hpos : 0 ≤ ν ^ 8 * L := by positivity
  nlinarith

end ErdosPurdySphericalTriangles
