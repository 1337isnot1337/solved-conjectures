import Conjectures.EssentialCrMatrixPreimages.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field

/-!
# The layers of an image partition regular matrix

The rows of an image partition regular matrix can be ranked so that, for each rank, some
nonnegative rational input gives one on the rows of this rank and zero on the rows of larger rank.
The ranks compare the orders of magnitude of the outputs of monochromatic images for a sequence of
colourings by the logarithm. The inputs are found with Farkas' lemma over the rational numbers.
-/

open Finset Filter Matrix Topology

namespace EssentialCrMatrixPreimages

/-- Farkas' lemma for finitely many vectors over a linearly ordered field. -/
theorem farkas {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
    [Module K V] (n : ℕ) : ∀ (g : Fin n → V) (b : V),
    (∃ c : Fin n → K, (∀ i, 0 ≤ c i) ∧ b = ∑ i, c i • g i) ∨
      ∃ f : V →ₗ[K] K, (∀ i, 0 ≤ f (g i)) ∧ f b < 0 := by
  induction n with
  | zero =>
    intro g b
    by_cases hb : b = 0
    · exact Or.inl ⟨fun _ => 0, fun i => le_rfl, by simp [hb]⟩
    · obtain ⟨f, hf, -⟩ := Submodule.exists_le_ker_of_notMem (K := K) (p := ⊥) (v := b)
        (by simpa using hb)
      rcases lt_or_gt_of_ne hf with h | h
      · exact Or.inr ⟨f, fun i => i.elim0, h⟩
      · exact Or.inr ⟨-f, fun i => i.elim0, by simpa using h⟩
  | succ n ih =>
    intro g b
    rcases ih (fun i => g i.succ) b with ⟨c, hc, h⟩ | ⟨f, hf, hb⟩
    · refine Or.inl ⟨Fin.cons 0 c, fun i => ?_, by simp [Fin.sum_univ_succ, h]⟩
      cases i using Fin.cases with
      | zero => simp
      | succ i => simpa using hc i
    by_cases h0 : 0 ≤ f (g 0)
    · refine Or.inr ⟨f, fun i => ?_, hb⟩
      cases i using Fin.cases with
      | zero => exact h0
      | succ i => exact hf i
    push Not at h0
    let π : V →ₗ[K] V := LinearMap.id - ((f (g 0))⁻¹ • f).smulRight (g 0)
    have hπ : ∀ v, π v = v - ((f (g 0))⁻¹ * f v) • g 0 := fun v => by simp [π]
    rcases ih (fun i => π (g i.succ)) (π b) with ⟨c, hc, h⟩ | ⟨h, hh, hhb⟩
    · refine Or.inl ⟨Fin.cons ((f (g 0))⁻¹ * f b - ∑ i, c i * ((f (g 0))⁻¹ * f (g i.succ))) c,
        fun i => ?_, ?_⟩
      · cases i using Fin.cases with
        | zero =>
          have h1 : 0 ≤ (f (g 0))⁻¹ * f b :=
            mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 h0.le) hb.le
          have h2 : ∑ i, c i * ((f (g 0))⁻¹ * f (g i.succ)) ≤ 0 := sum_nonpos fun i _ =>
            mul_nonpos_of_nonneg_of_nonpos (hc i)
              (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 h0.le) (hf i))
          simp only [Fin.cons_zero]
          linarith
        | succ i => simpa using hc i
      · simp only [hπ, smul_sub, sum_sub_distrib, smul_smul] at h
        rw [Fin.sum_univ_succ, Fin.cons_zero, sub_smul, sum_smul]
        simp only [Fin.cons_succ]
        rw [sub_eq_iff_eq_add] at h
        conv_lhs => rw [h]
        abel
    · refine Or.inr ⟨h.comp π, fun i => ?_, hhb⟩
      cases i using Fin.cases with
      | zero => simp [hπ, inv_mul_cancel₀ h0.ne]
      | succ i => exact hh i

/-- A colouring by the logarithm separates bounded ratios from ratios close to one. -/
theorem exists_log_colouring (n : ℕ) (hn : 0 < n) : ∃ (r : ℕ) (χ : ℕ+ → Fin r), ∀ y z, χ y = χ z →
    |Real.log (y : ℕ) - Real.log (z : ℕ)| < 1 / n ∨
      Real.log (y : ℕ) - Real.log (z : ℕ) < -((n : ℝ) - 1) ∨
      Real.log (z : ℕ) - Real.log (y : ℕ) < -((n : ℝ) - 1) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let k : ℕ+ → ℤ := fun y => ⌊Real.log (y : ℕ) / n⌋
  let c : ℕ+ → ℤ := fun y => ⌊n * (Real.log (y : ℕ) - n * k y)⌋
  have hk : ∀ y : ℕ+, 0 ≤ Real.log (y : ℕ) - n * k y ∧ Real.log (y : ℕ) - n * k y < n := fun y => by
    have h1 := Int.floor_le (Real.log (y : ℕ) / n)
    have h2 := Int.lt_floor_add_one (Real.log (y : ℕ) / n)
    rw [le_div_iff₀ hn'] at h1
    rw [div_lt_iff₀ hn'] at h2
    constructor <;> simp only [k] <;> linarith
  have hc0 : ∀ y, 0 ≤ c y := fun y => Int.floor_nonneg.2 (mul_nonneg hn'.le (hk y).1)
  have hc1 : ∀ y, c y < (n * n : ℕ) := fun y => by
    refine Int.floor_lt.2 ?_
    push_cast
    exact mul_lt_mul_of_pos_left (hk y).2 hn'
  refine ⟨n * n, fun y => ⟨(c y).toNat, by have := hc0 y; have := hc1 y; omega⟩, fun y z h => ?_⟩
  have h : c y = c z := by
    have h1 := congrArg Fin.val h
    simp only at h1
    have := hc0 y
    have := hc0 z
    omega
  have key : ∀ y : ℕ+, ((c y : ℤ) : ℝ) / n ≤ Real.log (y : ℕ) - n * k y ∧
      Real.log (y : ℕ) - n * k y < (c y : ℝ) / n + 1 / n := fun y => by
    have h1 := Int.floor_le (n * (Real.log (y : ℕ) - n * k y))
    have h2 := Int.lt_floor_add_one (n * (Real.log (y : ℕ) - n * k y))
    rw [← add_div, div_le_iff₀ hn', lt_div_iff₀ hn']
    constructor <;> simp only [c] <;> linarith
  obtain ⟨h1, h2⟩ := key y
  obtain ⟨h3, h4⟩ := key z
  rw [h] at h1 h2
  have h5 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn']; exact hn1
  rcases lt_trichotomy (k y) (k z) with h6 | h6 | h6
  · refine Or.inr (Or.inl ?_)
    have h7 : (k y : ℝ) + 1 ≤ k z := by exact_mod_cast h6
    have := mul_le_mul_of_nonneg_left h7 hn'.le
    linarith
  · refine Or.inl ?_
    rw [h6] at h1 h2
    rw [abs_lt]
    constructor <;> linarith
  · refine Or.inr (Or.inr ?_)
    have h7 : (k z : ℝ) + 1 ≤ k y := by exact_mod_cast h6
    have := mul_le_mul_of_nonneg_left h7 hn'.le
    linarith

variable {ι κ : Type*} [Fintype κ]

/-- Monochromatic images whose entries have limits of ratios zero, one or infinity. -/
theorem ImagePartitionRegular.exists_ratios {A : Matrix ι κ ℚ} (hA : ImagePartitionRegular A) :
    ∃ (x : ℕ → κ → ℕ+) (y : ℕ → ι → ℕ+),
      (∀ n i, (A *ᵥ fun j => ((x n j : ℕ) : ℚ)) i = ((y n i : ℕ) : ℚ)) ∧
      ∀ i i', Tendsto (fun n => ((y n i : ℕ) : ℝ) / (y n i' : ℕ)) (hyperfilter ℕ) (𝓝 1) ∨
        Tendsto (fun n => ((y n i : ℕ) : ℝ) / (y n i' : ℕ)) (hyperfilter ℕ) (𝓝 0) ∨
        Tendsto (fun n => ((y n i' : ℕ) : ℝ) / (y n i : ℕ)) (hyperfilter ℕ) (𝓝 0) := by
  have h : ∀ n : ℕ, ∃ (x : κ → ℕ+) (y : ι → ℕ+),
      (∀ i, (A *ᵥ fun j => ((x j : ℕ) : ℚ)) i = ((y i : ℕ) : ℚ)) ∧ ∀ i i',
        |Real.log (y i : ℕ) - Real.log (y i' : ℕ)| < 1 / ((n + 1 : ℕ) : ℝ) ∨
        Real.log (y i : ℕ) - Real.log (y i' : ℕ) < -(((n + 1 : ℕ) : ℝ) - 1) ∨
        Real.log (y i' : ℕ) - Real.log (y i : ℕ) < -(((n + 1 : ℕ) : ℝ) - 1) := by
    intro n
    obtain ⟨r, χ, hχ⟩ := exists_log_colouring (n + 1) n.succ_pos
    obtain ⟨a, x, hx⟩ := hA r χ
    choose y hy hxy using hx
    exact ⟨x, y, hxy, fun i i' => hχ _ _ ((hy i).trans (hy i').symm)⟩
  choose x y hxy hy using h
  refine ⟨x, y, hxy, fun i i' => ?_⟩
  have hexp : ∀ i i' n, ((y n i : ℕ) : ℝ) / (y n i' : ℕ) =
      Real.exp (Real.log (y n i : ℕ) - Real.log (y n i' : ℕ)) := fun i i' n => by
    rw [Real.exp_sub, Real.exp_log (Nat.cast_pos.2 (y n i).pos),
      Real.exp_log (Nat.cast_pos.2 (y n i').pos)]
  have hbot : ∀ i i', (∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      Real.log (y n i : ℕ) - Real.log (y n i' : ℕ) < -(((n + 1 : ℕ) : ℝ) - 1)) →
      Tendsto (fun n => ((y n i : ℕ) : ℝ) / (y n i' : ℕ)) (hyperfilter ℕ) (𝓝 0) := by
    intro i i' h
    simp only [hexp]
    refine Real.tendsto_exp_atBot.comp ?_
    have h1 : Tendsto (fun n : ℕ => -(n : ℝ)) (hyperfilter ℕ) atBot :=
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).mono_left Nat.hyperfilter_le_atTop
    refine tendsto_atBot_mono' _ ?_ h1
    filter_upwards [h] with n hn
    push_cast at hn
    linarith
  rcases Ultrafilter.eventually_or.1 (Eventually.of_forall fun n => hy n i i') with h | h
  · left
    simp only [hexp]
    have h0 : Tendsto (fun n => Real.log (y n i : ℕ) - Real.log (y n i' : ℕ)) (hyperfilter ℕ)
        (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) ?_
        (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)
      filter_upwards [h] with n hn
      push_cast at hn
      exact hn.le
    have h1 := (Real.continuous_exp.tendsto 0).comp h0
    rwa [Real.exp_zero] at h1
  · rcases Ultrafilter.eventually_or.1 h with h | h
    exacts [Or.inr (Or.inl (hbot _ _ h)), Or.inr (Or.inr (hbot _ _ h))]

/-- The rows of an image partition regular matrix have ranks such that, for each rank, some
nonnegative rational input gives one on the rows of this rank and zero on the rows of larger
rank. -/
theorem ImagePartitionRegular.exists_layers [Fintype ι] {A : Matrix ι κ ℚ}
    (hA : ImagePartitionRegular A) : ∃ (ρ : ι → ℕ) (g : ℕ → κ → ℚ), (∀ l j, 0 ≤ g l j) ∧
      ∀ l i, (ρ i = l → (A *ᵥ g l) i = 1) ∧ (l < ρ i → (A *ᵥ g l) i = 0) := by
  classical
  obtain ⟨x, y, hxy, hy⟩ := hA.exists_ratios
  let 𝒰 : Filter ℕ := hyperfilter ℕ
  let q : ι → ι → ℕ → ℝ := fun i i' n => ((y n i : ℕ) : ℝ) / (y n i' : ℕ)
  have hpos : ∀ n i, (0 : ℝ) < (y n i : ℕ) := fun n i => Nat.cast_pos.2 (y n i).pos
  have hmul : ∀ i j k n, q i j n * q j k n = q i k n := fun i j k n => by
    have := (hpos n j).ne'
    have := (hpos n k).ne'
    simp only [q]
    field_simp
  let small : ι → ι → Prop := fun i i' => Tendsto (q i i') 𝒰 (𝓝 0)
  let ρ : ι → ℕ := fun i => #{k | small i k}
  have h00 : ∀ i, ¬ small i i := fun i h => by
    have h1 : Tendsto (q i i) 𝒰 (𝓝 1) := by
      refine tendsto_const_nhds.congr fun n => ?_
      simp [q, (hpos n i).ne']
    exact zero_ne_one (tendsto_nhds_unique h h1)
  have hs : ∀ i i', small i i' → ρ i' < ρ i := by
    intro i i' h
    refine card_lt_card ⟨fun k hk => ?_, fun h1 => ?_⟩
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h2 : small i' k := (mem_filter.1 hk).2
      have := Tendsto.mul h h2
      rw [mul_zero] at this
      exact this.congr (hmul i i' k)
    · exact h00 i' (mem_filter.1 (h1 (mem_filter.2 ⟨mem_univ i', h⟩))).2
  have h1 : ∀ i i', Tendsto (q i i') 𝒰 (𝓝 1) → ρ i' ≤ ρ i := by
    intro i i' h
    refine card_le_card fun k hk => mem_filter.2 ⟨mem_univ _, ?_⟩
    have h2 : small i' k := (mem_filter.1 hk).2
    have := Tendsto.mul h h2
    rw [mul_zero] at this
    exact this.congr (hmul i i' k)
  have h1' : ∀ i i', Tendsto (q i i') 𝒰 (𝓝 1) → Tendsto (q i' i) 𝒰 (𝓝 1) := by
    intro i i' h
    have := h.inv₀ one_ne_zero
    rw [inv_one] at this
    refine this.congr fun n => ?_
    simp [q]
  have hone : ∀ i i', ρ i = ρ i' → Tendsto (q i i') 𝒰 (𝓝 1) := by
    intro i i' h
    rcases hy i i' with h2 | h2 | h2
    · exact h2
    · exact absurd (hs i i' h2) (by omega)
    · exact absurd (hs i' i h2) (by omega)
  have hzero : ∀ i i', ρ i' < ρ i → Tendsto (q i i') 𝒰 (𝓝 0) := by
    intro i i' h
    rcases hy i i' with h2 | h2 | h2
    · exact absurd (h1 i' i (h1' i i' h2)) (by omega)
    · exact h2
    · exact absurd (hs i' i h2) (by omega)
  have key : ∀ l, ∃ g : κ → ℚ, (∀ j, 0 ≤ g j) ∧
      ∀ i, (ρ i = l → (A *ᵥ g) i = 1) ∧ (l < ρ i → (A *ᵥ g) i = 0) := by
    intro l
    by_cases hl : ∃ i₀, ρ i₀ = l
    swap
    · exact ⟨0, fun _ => le_rfl, fun i => ⟨fun h => absurd ⟨i, h⟩ hl, fun _ => by simp⟩⟩
    obtain ⟨i₀, hi₀⟩ := hl
    let e := Fintype.equivFin κ
    let a : κ → ι → ℚ := fun j i => if l ≤ ρ i then A i j else 0
    let b : ι → ℚ := fun i => if ρ i = l then 1 else 0
    rcases farkas (K := ℚ) _ (fun j => a (e.symm j)) b with ⟨c, hc, h⟩ | ⟨f, hf, hb⟩
    · have h' : ∀ i, l ≤ ρ i → (A *ᵥ fun j => c (e j)) i = b i := by
        intro i hi
        rw [h, ← e.sum_comp]
        simp only [Equiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a,
          ite_eq_left hi]
        simp only [mulVec, dotProduct, mul_comm]
      refine ⟨fun j => c (e j), fun j => hc _, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
      · rw [h' i hi.ge]
        simp [b, hi]
      · rw [h' i hi.le]
        simp [b, hi.ne']
    · exfalso
      let d : ι → ℚ := fun i => f (Pi.single i 1)
      have hd : ∀ v, f v = ∑ i, v i * d i := fun v => by
        conv_lhs => rw [← univ_sum_single v]
        rw [map_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [show Pi.single i (v i) = v i • (Pi.single i (1 : ℚ) : ι → ℚ) by
          rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul]
      have h2 : ∀ n, (0 : ℚ) ≤ ∑ i, (if l ≤ ρ i then ((y n i : ℕ) : ℚ) else 0) * d i := by
        intro n
        have h3 : (fun i => if l ≤ ρ i then ((y n i : ℕ) : ℚ) else 0) =
            ∑ j, ((x n j : ℕ) : ℚ) • a j := by
          funext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a]
          split_ifs
          · rw [← hxy]
            simp only [mulVec, dotProduct, mul_comm]
          · simp
        rw [← hd, h3, map_sum]
        refine sum_nonneg fun j _ => ?_
        rw [map_smul, smul_eq_mul]
        have := hf (e j)
        simp only [Equiv.symm_apply_apply] at this
        positivity
      have h3 : ∀ n, (0 : ℝ) ≤ ∑ i, (if l ≤ ρ i then q i i₀ n else 0) * (d i : ℝ) := by
        intro n
        have h4 : (0 : ℝ) ≤ ∑ i, (if l ≤ ρ i then ((y n i : ℕ) : ℝ) else 0) * (d i : ℝ) := by
          have : ((0 : ℚ) : ℝ) ≤ _ := Rat.cast_le.2 (h2 n)
          push_cast at this
          simpa only [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_natCast, Rat.cast_zero] using this
        have h5 := mul_nonneg h4 (inv_nonneg.2 (hpos n i₀).le)
        rw [sum_mul] at h5
        refine h5.trans_eq (sum_congr rfl fun i _ => ?_)
        simp only [q]
        split_ifs
        · rw [div_eq_mul_inv]; ring
        · simp only [zero_mul]
      have h4 : Tendsto (fun n => ∑ i, (if l ≤ ρ i then q i i₀ n else 0) * (d i : ℝ)) 𝒰
          (𝓝 (∑ i, ((b i : ℚ) : ℝ) * (d i : ℝ))) := by
        refine tendsto_finsetSum _ fun i _ => Tendsto.mul_const _ ?_
        rcases lt_trichotomy (ρ i) l with h | h | h
        · simp [b, h.ne, h.not_ge]
        · simpa [b, h] using hone i i₀ (h.trans hi₀.symm)
        · simpa [b, h.ne', h.le] using hzero i i₀ (hi₀ ▸ h)
      have h5 := ge_of_tendsto' h4 h3
      have h6 : ((f b : ℚ) : ℝ) < 0 := by exact_mod_cast hb
      rw [hd] at h6
      push_cast at h6
      linarith
  choose g hg hg' using key
  exact ⟨ρ, g, hg, hg'⟩

end EssentialCrMatrixPreimages
