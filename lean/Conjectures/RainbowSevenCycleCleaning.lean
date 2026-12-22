import Conjectures.RainbowSevenCycleCombinatorics
import Conjectures.RainbowSevenCycleSpectralLimit
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Martingale.Convergence

/-!
# Spectral cleaning without Szemerédi's regularity lemma (`CLEANING.md` §§1–2)

Completes Question 5 (`CLEANING.md`):
1. Nested dyadic coordinate filtrations on `SpecSpace` and `SpecSpace × SpecSpace`,
   explicit conditional expectations of `1_E` (`E = {W > 0}`), and a.e. convergence via
   Mathlib's martingale convergence theorem (`Integrable.tendsto_ae_condExp`).
2. Positivity along a typical walk tuple (`0 < iterW μ W (r - 1) (ω 0) (ω (Fin.last r))`),
   contradicting scarcity and proving `scarce_walks_lemma`.
3. Maximal edge-disjoint deletion of scarce walks of lengths `3, 4, 5`, simple path replacement
   avoiding `≤ 3` forbidden vertices, and the walk-to-simple-7-cycle conversion proving
   `walk_to_cycle_cleaning : WalkToCycleCleaningProp`.
-/

namespace RainbowSevenCycle

open Finset Filter MeasureTheory Topology
open scoped Classical ENNReal NNReal BigOperators

/-! ## 1. Nested dyadic coordinate partitions and martingale convergence -/

section DyadicMartingale

/-- Dyadic bin index in `Fin (2 ^ (k + 1))` for `t ∈ [-1, 1]`. -/
noncomputable def dyadBin (k : ℕ) (t : ℝ) : Fin (2 ^ (k + 1)) :=
  ⟨min (2 ^ (k + 1) - 1) (Int.toNat ⌊(t + 1) * (2 ^ k : ℝ)⌋), by
    have hpos : 0 < 2 ^ (k + 1) := by positivity
    omega⟩

lemma dyadBin_nested (k : ℕ) {t : ℝ} (hlo : -1 ≤ t) (hhi : t ≤ 1) :
    (dyadBin k t).val = (dyadBin (k + 1) t).val / 2 := by
  dsimp only [dyadBin]
  set u : ℝ := (t + 1) * (2 ^ k : ℝ)
  have hu0 : 0 ≤ u := mul_nonneg (by linarith) (by positivity)
  have h2u : (t + 1) * (2 ^ (k + 1) : ℝ) = 2 * u := by
    dsimp only [u]; rw [pow_succ]; ring
  rw [h2u]
  by_cases ht1 : t = 1
  · subst ht1
    have hu_eq : u = ((2 ^ (k + 1) : ℕ) : ℝ) := by
      dsimp only [u]; push_cast; rw [pow_succ]; ring
    have h2u_eq : 2 * u = ((2 ^ (k + 2) : ℕ) : ℝ) := by
      rw [hu_eq]; push_cast; rw [pow_succ]; ring
    rw [h2u_eq, hu_eq, Int.floor_natCast, Int.floor_natCast, Int.toNat_natCast, Int.toNat_natCast]
    have h1 : min (2 ^ (k + 1) - 1 : ℕ) (2 ^ (k + 1)) = 2 ^ (k + 1) - 1 :=
      Nat.min_eq_left (Nat.sub_le _ _)
    have h2 : min (2 ^ (k + 2) - 1 : ℕ) (2 ^ (k + 2)) = 2 ^ (k + 2) - 1 :=
      Nat.min_eq_left (Nat.sub_le _ _)
    rw [h1, h2]
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  · have htlt : t < 1 := lt_of_le_of_ne hhi ht1
    have hult : u < ((2 ^ (k + 1) : ℕ) : ℝ) := by
      dsimp only [u]
      have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
      have : (t + 1) * (2 ^ k : ℝ) < 2 * (2 ^ k : ℝ) := mul_lt_mul_of_pos_right (by linarith) h2k
      simpa [pow_succ, mul_comm] using this
    have h2ult : 2 * u < ((2 ^ (k + 2) : ℕ) : ℝ) := by
      have : ((2 ^ (k + 2) : ℕ) : ℝ) = 2 * ((2 ^ (k + 1) : ℕ) : ℝ) := by
        push_cast; rw [pow_succ]; ring
      linarith
    set m : ℕ := Int.toNat ⌊u⌋
    set m' : ℕ := Int.toNat ⌊2 * u⌋
    have hm_le : (m : ℝ) ≤ u := by
      have h0 : (0 : ℤ) ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu0
      have hcast : (m : ℤ) = ⌊u⌋ := Int.toNat_of_nonneg h0
      exact_mod_cast (hcast.symm ▸ Int.floor_le u)
    have hlt_m : u < (m : ℝ) + 1 := by
      have h0 : (0 : ℤ) ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu0
      have hcast : (m : ℤ) = ⌊u⌋ := Int.toNat_of_nonneg h0
      have := Int.lt_floor_add_one u
      rw [← hcast] at this
      exact_mod_cast this
    have hm'_le : (m' : ℝ) ≤ 2 * u := by
      have h0 : (0 : ℤ) ≤ ⌊2 * u⌋ := Int.floor_nonneg.mpr (by linarith)
      have hcast : (m' : ℤ) = ⌊2 * u⌋ := Int.toNat_of_nonneg h0
      exact_mod_cast (hcast.symm ▸ Int.floor_le (2 * u))
    have hlt_m' : 2 * u < (m' : ℝ) + 1 := by
      have h0 : (0 : ℤ) ≤ ⌊2 * u⌋ := Int.floor_nonneg.mpr (by linarith)
      have hcast : (m' : ℤ) = ⌊2 * u⌋ := Int.toNat_of_nonneg h0
      have := Int.lt_floor_add_one (2 * u)
      rw [← hcast] at this
      exact_mod_cast this
    have hm_lt : m < 2 ^ (k + 1) := by exact_mod_cast (hm_le.trans_lt hult)
    have hm'_lt : m' < 2 ^ (k + 2) := by exact_mod_cast (hm'_le.trans_lt h2ult)
    have h1 : min (2 ^ (k + 1) - 1) m = m := by omega
    have h2 : min (2 ^ (k + 2) - 1) m' = m' := by omega
    rw [h1, h2]
    have hlo' : 2 * m ≤ m' := by
      have : (2 * m : ℝ) < (m' : ℝ) + 1 := by linarith
      have : 2 * m < m' + 1 := by exact_mod_cast this
      omega
    have hhi' : m' < 2 * m + 2 := by
      have : (m' : ℝ) < (2 * m + 2 : ℝ) := by linarith
      exact_mod_cast this
    omega

lemma dyadBin_approx (k : ℕ) {t : ℝ} (hlo : -1 ≤ t) (hhi : t ≤ 1) :
    |(-1 + ((dyadBin k t).val : ℝ) / (2 ^ k : ℝ)) - t| ≤ 1 / (2 ^ k : ℝ) := by
  dsimp only [dyadBin]
  have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  set u : ℝ := (t + 1) * (2 ^ k : ℝ)
  have hu0 : 0 ≤ u := mul_nonneg (by linarith) h2k.le
  by_cases ht1 : t = 1
  · subst ht1
    have hu_eq : u = ((2 ^ (k + 1) : ℕ) : ℝ) := by
      dsimp only [u]; push_cast; rw [pow_succ]; ring
    rw [hu_eq, Int.floor_natCast, Int.toNat_natCast]
    have hmin : min (2 ^ (k + 1) - 1 : ℕ) (2 ^ (k + 1)) = 2 ^ (k + 1) - 1 :=
      Nat.min_eq_left (Nat.sub_le _ _)
    rw [hmin]
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hdiff : -1 + ((2 : ℝ) ^ (k + 1) - 1) / (2 : ℝ) ^ k - 1 = -(1 / (2 : ℝ) ^ k) := by
      rw [pow_succ]; field_simp; ring
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
  · have htlt : t < 1 := lt_of_le_of_ne hhi ht1
    have hult : u < ((2 ^ (k + 1) : ℕ) : ℝ) := by
      dsimp only [u]
      have : (t + 1) * (2 ^ k : ℝ) < 2 * (2 ^ k : ℝ) := mul_lt_mul_of_pos_right (by linarith) h2k
      simpa [pow_succ, mul_comm] using this
    set m : ℕ := Int.toNat ⌊u⌋
    have hm_le : (m : ℝ) ≤ u := by
      have h0 : (0 : ℤ) ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu0
      have hcast : (m : ℤ) = ⌊u⌋ := Int.toNat_of_nonneg h0
      exact_mod_cast (hcast.symm ▸ Int.floor_le u)
    have hlt_m : u < (m : ℝ) + 1 := by
      have h0 : (0 : ℤ) ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu0
      have hcast : (m : ℤ) = ⌊u⌋ := Int.toNat_of_nonneg h0
      have := Int.lt_floor_add_one u
      rw [← hcast] at this
      exact_mod_cast this
    have hm_lt : m < 2 ^ (k + 1) := by exact_mod_cast (hm_le.trans_lt hult)
    have hmin : min (2 ^ (k + 1) - 1) m = m := by omega
    rw [hmin]
    rw [abs_le]
    have h1 : (m : ℝ) / (2 ^ k : ℝ) ≤ t + 1 := by
      rw [div_le_iff₀ h2k]; exact hm_le
    have h2 : t + 1 < ((m : ℝ) + 1) / (2 ^ k : ℝ) := by
      rw [lt_div_iff₀ h2k]; exact hlt_m
    have h3 : ((m : ℝ) + 1) / (2 ^ k : ℝ) = (m : ℝ) / (2 ^ k : ℝ) + 1 / (2 ^ k : ℝ) :=
      add_div _ _ _
    constructor <;> linarith

lemma measurable_dyadBin (k : ℕ) : Measurable (dyadBin k) := by
  have h1 : Measurable (fun t : ℝ => (t + 1) * (2 ^ k : ℝ)) :=
    ((measurable_id.add measurable_const).mul measurable_const)
  have h2 : Measurable (fun t : ℝ => Int.floor ((t + 1) * (2 ^ k : ℝ))) :=
    Int.measurable_floor.comp h1
  have h3 : Measurable (fun z : ℤ => (⟨min (2 ^ (k + 1) - 1) z.toNat, by
      have hpos : 0 < 2 ^ (k + 1) := by positivity
      omega⟩ : Fin (2 ^ (k + 1)))) :=
    measurable_of_countable _
  exact h3.comp h2

/-- Finite dyadic cell code at level `k` (discretizing the first `k` coordinates). -/
abbrev DyadCode (k : ℕ) : Type := Fin k → Fin (2 ^ (k + 1))

noncomputable def cellCode (k : ℕ) (x : SpecSpace) : DyadCode k :=
  fun j => dyadBin k (x.1 j.val)

def dyadProj (k : ℕ) (c : DyadCode (k + 1)) : DyadCode k :=
  fun j => ⟨(c j.castSucc).val / 2, by
    have hlt := (c j.castSucc).isLt
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
    omega⟩

lemma dyadProj_cellCode (k : ℕ) (x : SpecSpace) :
    dyadProj k (cellCode (k + 1) x) = cellCode k x := by
  ext j
  dsimp only [dyadProj, cellCode]
  have habs := abs_le.mp (specSpace_abs_le_one x j.val)
  exact (dyadBin_nested k habs.1 habs.2).symm

lemma measurable_cellCode (k : ℕ) : Measurable (cellCode k) := by
  refine Measurable.of_eval fun j => ?_
  exact (measurable_dyadBin k).comp ((measurable_pi_apply j.val).comp measurable_subtype_coe)

/-- The finite dyadic cell of code `c` at level `k`. -/
def cellSet (k : ℕ) (c : DyadCode k) : Set SpecSpace :=
  {x | cellCode k x = c}

/-- The level-`k` dyadic cell containing `x`. -/
noncomputable def cell (k : ℕ) (x : SpecSpace) : Set SpecSpace :=
  cellSet k (cellCode k x)

lemma measurableSet_cellSet (k : ℕ) (c : DyadCode k) : MeasurableSet (cellSet k c) :=
  (measurable_cellCode k) (MeasurableSet.singleton c)

/-- Nested dyadic σ-algebra on `SpecSpace` generated by `cellCode k`. -/
@[instance_reducible]
noncomputable def dyadSigma (k : ℕ) : MeasurableSpace SpecSpace :=
  MeasurableSpace.comap (cellCode k) ⊤

lemma dyadSigma_mono : Monotone dyadSigma := by
  refine monotone_nat_of_le_succ fun k => ?_
  dsimp only [dyadSigma]
  have hcomp : cellCode k = dyadProj k ∘ cellCode (k + 1) :=
    funext fun x => (dyadProj_cellCode k x).symm
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono le_top

lemma dyadSigma_le (k : ℕ) : dyadSigma k ≤ (inferInstance : MeasurableSpace SpecSpace) := by
  dsimp only [dyadSigma]
  intro s hs
  rcases hs with ⟨t, -, rfl⟩
  exact (measurable_cellCode k) (MeasurableSet.of_discrete (s := t))

lemma iSup_dyadSigma_eq :
    (⨆ k : ℕ, dyadSigma k) = (inferInstance : MeasurableSpace SpecSpace) := by
  refine le_antisymm (iSup_le dyadSigma_le) ?_
  let mSup : MeasurableSpace SpecSpace := ⨆ k : ℕ, dyadSigma k
  have hcoord : ∀ j : ℕ, Measurable[mSup] (fun x : SpecSpace => x.1 j) := by
    intro j
    let f : ℕ → SpecSpace → ℝ := fun k x =>
      -1 + ((dyadBin (max k (j + 1)) (x.1 j)).val : ℝ) / (2 ^ (max k (j + 1)) : ℝ)
    have hf_meas : ∀ k, Measurable[mSup] (f k) := by
      intro k
      set m := max k (j + 1)
      have hjlt : j < m := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right k (j + 1))
      let g : DyadCode m → ℝ := fun c => -1 + ((c ⟨j, hjlt⟩).val : ℝ) / (2 ^ m : ℝ)
      have hfg : f k = g ∘ cellCode m := by
        ext x; simp [f, g, cellCode, m]
      have hm_meas : Measurable[dyadSigma m] (f k) := by
        rw [hfg]
        intro s _
        exact ⟨g ⁻¹' s, trivial, rfl⟩
      exact hm_meas.mono (le_iSup dyadSigma m) le_rfl
    have hf_lim : ∀ x : SpecSpace, Tendsto (fun k => f k x) atTop (𝓝 (x.1 j)) := by
      intro x
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
          Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0))
      rw [Real.norm_eq_abs]
      have habs := abs_le.mp (specSpace_abs_le_one x j)
      have h1 := dyadBin_approx (max k (j + 1)) habs.1 habs.2
      have h2 : (1 : ℝ) / (2 ^ (max k (j + 1)) : ℝ) ≤ ((1 : ℝ) / 2) ^ k := by
        rw [one_div_pow]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_max_left k (j + 1)))
      exact h1.trans h2
    exact @measurable_of_tendsto_metrizable SpecSpace ℝ mSup _ _ _ _ _ _ hf_meas
      (tendsto_pi_nhds.mpr hf_lim)
  have hval : Measurable[mSup] (Subtype.val : SpecSpace → (ℕ → ℝ)) :=
    Measurable.of_eval hcoord
  exact MeasurableSpace.comap_le_iff_le_map.mpr hval

/-- Product dyadic filtration `ℱ_prod k = (dyadSigma k).prod (dyadSigma k)` on `S × S`. -/
noncomputable def prodFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (SpecSpace × SpecSpace)) where
  seq k := (dyadSigma k).prod (dyadSigma k)
  mono' _ _ hij :=
    sup_le_sup (MeasurableSpace.comap_mono (dyadSigma_mono hij))
      (MeasurableSpace.comap_mono (dyadSigma_mono hij))
  le' k :=
    sup_le_sup (MeasurableSpace.comap_mono (dyadSigma_le k))
      (MeasurableSpace.comap_mono (dyadSigma_le k))

/-- Right-sided dyadic filtration `ℱ_right k = mS.prod (dyadSigma k)` on `S × S`. -/
noncomputable def rightFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (SpecSpace × SpecSpace)) where
  seq k := (inferInstance : MeasurableSpace SpecSpace).prod (dyadSigma k)
  mono' _ _ hij := sup_le_sup le_rfl (MeasurableSpace.comap_mono (dyadSigma_mono hij))
  le' k := sup_le_sup le_rfl (MeasurableSpace.comap_mono (dyadSigma_le k))

lemma iSup_prodFiltration_eq :
    (⨆ k : ℕ, prodFiltration k) = (inferInstance : MeasurableSpace (SpecSpace × SpecSpace)) := by
  refine le_antisymm (iSup_le fun k => prodFiltration.le k) ?_
  have hfst : MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace SpecSpace) ≤
      ⨆ k : ℕ, prodFiltration k := by
    rw [← iSup_dyadSigma_eq, MeasurableSpace.comap_iSup]
    refine iSup_le fun k => le_trans ?_ (le_iSup (fun n => prodFiltration n) k)
    exact le_sup_left
  have hsnd : MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace SpecSpace) ≤
      ⨆ k : ℕ, prodFiltration k := by
    rw [← iSup_dyadSigma_eq, MeasurableSpace.comap_iSup]
    refine iSup_le fun k => le_trans ?_ (le_iSup (fun n => prodFiltration n) k)
    exact le_sup_right
  exact sup_le hfst hsnd

lemma iSup_rightFiltration_eq :
    (⨆ k : ℕ, rightFiltration k) = (inferInstance : MeasurableSpace (SpecSpace × SpecSpace)) := by
  refine le_antisymm (iSup_le fun k => rightFiltration.le k) ?_
  exact le_trans (le_of_eq iSup_prodFiltration_eq.symm)
    (iSup_mono fun k => sup_le_sup (MeasurableSpace.comap_mono (dyadSigma_le k)) le_rfl)

/-- Explicit `prodFiltration k` average of `1_E` over the product cell `cell k x × cell k y`. -/
noncomputable def avgProd (μ : Measure SpecSpace) (E : Set (SpecSpace × SpecSpace)) (k : ℕ)
    (p : SpecSpace × SpecSpace) : ℝ :=
  if μ (cell k p.1) = 0 ∨ μ (cell k p.2) = 0 then 0
  else ((μ.prod μ) (E ∩ (cell k p.1 ×ˢ cell k p.2))).toReal /
    ((μ (cell k p.1)).toReal * (μ (cell k p.2)).toReal)

/-- Explicit `rightFiltration k` average of `1_E` fixing `x` and averaging over `y ∈ cell k y₀`. -/
noncomputable def avgRight (μ : Measure SpecSpace) (E : Set (SpecSpace × SpecSpace)) (k : ℕ)
    (p : SpecSpace × SpecSpace) : ℝ :=
  if μ (cell k p.2) = 0 then 0
  else (∫ t in cell k p.2, E.indicator (fun _ => (1 : ℝ)) (p.1, t) ∂μ) / (μ (cell k p.2)).toReal

/-- Characterization of sets measurable in `prodFiltration k`: unions of product dyadic cells. -/
lemma measurableSet_prodFiltration_iff (k : ℕ) (A : Set (SpecSpace × SpecSpace)) :
    MeasurableSet[prodFiltration k] A ↔
      ∃ S : Set (DyadCode k × DyadCode k),
        A = (fun p : SpecSpace × SpecSpace => (cellCode k p.1, cellCode k p.2)) ⁻¹' S := by
  have heq : prodFiltration k =
      MeasurableSpace.comap (fun p : SpecSpace × SpecSpace => (cellCode k p.1, cellCode k p.2)) ⊤ := by
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · rw [dyadSigma, MeasurableSpace.comap_comp]
        have hcomp : cellCode k ∘ Prod.fst =
            Prod.fst ∘ (fun p : SpecSpace × SpecSpace => (cellCode k p.1, cellCode k p.2)) := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono le_top
      · rw [dyadSigma, MeasurableSpace.comap_comp]
        have hcomp : cellCode k ∘ Prod.snd =
            Prod.snd ∘ (fun p : SpecSpace × SpecSpace => (cellCode k p.1, cellCode k p.2)) := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono le_top
    · intro s hs
      rcases hs with ⟨S, -, rfl⟩
      have hunion : (fun p : SpecSpace × SpecSpace => (cellCode k p.1, cellCode k p.2)) ⁻¹' S =
          ⋃ c ∈ S, cellSet k c.1 ×ˢ cellSet k c.2 := by
        ext p; simp [cellSet]
      rw [hunion]
      refine MeasurableSet.biUnion (Set.to_countable S) fun c _ => ?_
      exact MeasurableSet.prod (⟨{c.1}, trivial, rfl⟩ : MeasurableSet[dyadSigma k] (cellSet k c.1))
        (⟨{c.2}, trivial, rfl⟩ : MeasurableSet[dyadSigma k] (cellSet k c.2))
  rw [heq]
  constructor
  · rintro ⟨S, -, hS⟩; exact ⟨S, hS.symm⟩
  · rintro ⟨S, rfl⟩; exact ⟨S, trivial, rfl⟩

/-- Characterization of sets measurable in `rightFiltration k`: disjoint unions
`⋃ c, A_c ×ˢ cellSet k c` with each `A_c` Borel measurable. -/
lemma measurableSet_rightFiltration_decomp (k : ℕ) {A : Set (SpecSpace × SpecSpace)}
    (hA : MeasurableSet[rightFiltration k] A) :
    ∃ f : DyadCode k → Set SpecSpace,
      (∀ c, MeasurableSet (f c)) ∧ A = ⋃ c : DyadCode k, f c ×ˢ cellSet k c := by
  let mC : MeasurableSpace (SpecSpace × SpecSpace) :=
    { MeasurableSet' := fun B =>
        ∃ f : DyadCode k → Set SpecSpace,
          (∀ c, MeasurableSet (f c)) ∧ B = ⋃ c : DyadCode k, f c ×ˢ cellSet k c
      measurableSet_empty := ⟨fun _ => ∅, fun _ => MeasurableSet.empty, by simp⟩
      measurableSet_compl := by
        rintro B ⟨f, hf, rfl⟩
        refine ⟨fun c => (f c)ᶜ, fun c => (hf c).compl, ?_⟩
        ext ⟨x, y⟩
        simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_prod, cellSet, Set.mem_ofPred_eq]
        constructor
        · intro h
          refine ⟨cellCode k y, fun hx => h ⟨cellCode k y, hx, rfl⟩, rfl⟩
        · rintro ⟨c, hc, rfl⟩ ⟨c', hc', hcc'⟩
          rw [hcc'] at hc
          exact hc hc'
      measurableSet_iUnion := by
        intro B hB
        choose f hfm hfeq using hB
        refine ⟨fun c => ⋃ n, f n c, fun c => MeasurableSet.iUnion (fun n => hfm n c), ?_⟩
        ext ⟨x, y⟩
        simp only [Set.mem_iUnion, Set.mem_prod]
        constructor
        · rintro ⟨n, hn⟩
          rw [hfeq n] at hn
          rcases Set.mem_iUnion.mp hn with ⟨c, hfc, hyc⟩
          exact ⟨c, ⟨n, hfc⟩, hyc⟩
        · rintro ⟨c, ⟨n, hfc⟩, hyc⟩
          refine ⟨n, ?_⟩
          rw [hfeq n]
          exact Set.mem_iUnion.mpr ⟨c, hfc, hyc⟩ }
  have hle : rightFiltration k ≤ mC := by
    refine sup_le ?_ ?_
    · intro B hB
      rcases hB with ⟨U, hU, rfl⟩
      refine ⟨fun _ => U, fun _ => hU, ?_⟩
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, cellSet, Set.mem_ofPred_eq]
      exact ⟨fun hx => ⟨cellCode k y, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
    · intro B hB
      rcases hB with ⟨V, hV, rfl⟩
      rcases hV with ⟨S, -, rfl⟩
      refine ⟨fun c => if c ∈ S then Set.univ else ∅, fun c => by dsimp only; split_ifs <;> simp, ?_⟩
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, cellSet, Set.mem_ofPred_eq]
      constructor
      · intro hy
        exact ⟨cellCode k y, by simp [hy], rfl⟩
      · rintro ⟨c, hxc, rfl⟩
        by_contra hnot
        simp [hnot] at hxc
  exact hle A hA

/-- Martingale convergence for `avgProd` (`CLEANING.md` §1): for `(μ × μ)`-a.e. `(x, y) ∈ E`,
`avgProd μ E k (x, y) → 1`. -/
lemma tendsto_avgProd_ae (μ : Measure SpecSpace) [IsProbabilityMeasure μ]
    {E : Set (SpecSpace × SpecSpace)} (hE : MeasurableSet E) :
    ∀ᵐ p ∂(μ.prod μ), p ∈ E → Tendsto (fun k => avgProd μ E k p) atTop (𝓝 1) := by
  let g : SpecSpace × SpecSpace → ℝ := E.indicator (fun _ => 1)
  have hg_sm : StronglyMeasurable[⨆ k, prodFiltration k] g := by
    rw [iSup_prodFiltration_eq]
    exact stronglyMeasurable_const.indicator hE
  have hg_int : Integrable g (μ.prod μ) := (integrable_const (1 : ℝ)).indicator hE
  have hmart := hg_int.tendsto_ae_condExp hg_sm
  have hcond : ∀ k, avgProd μ E k =ᵐ[μ.prod μ] (μ.prod μ)[g | prodFiltration k] := by
    intro k
    have hsm : StronglyMeasurable[prodFiltration k] (avgProd μ E k) := by
      let hcode : DyadCode k × DyadCode k → ℝ := fun c =>
        if μ (cellSet k c.1) = 0 ∨ μ (cellSet k c.2) = 0 then 0
        else ((μ.prod μ) (E ∩ (cellSet k c.1 ×ˢ cellSet k c.2))).toReal /
          ((μ (cellSet k c.1)).toReal * (μ (cellSet k c.2)).toReal)
      have heq : avgProd μ E k = hcode ∘ (fun p : SpecSpace × SpecSpace => (cellCode k p.1, cellCode k p.2)) :=
        rfl
      rw [heq]
      refine Measurable.stronglyMeasurable ?_
      intro s _
      rw [measurableSet_prodFiltration_iff]
      exact ⟨hcode ⁻¹' s, rfl⟩
    have hbound : ∃ C : ℝ, ∀ p, ‖avgProd μ E k p‖ ≤ C := by
      refine ⟨1, fun p => ?_⟩
      dsimp only [avgProd]
      split_ifs with h0
      · simp
      · push Not at h0
        have hpos1 : 0 < (μ (cell k p.1)).toReal := ENNReal.toReal_pos h0.1 (measure_ne_top _ _)
        have hpos2 : 0 < (μ (cell k p.2)).toReal := ENNReal.toReal_pos h0.2 (measure_ne_top _ _)
        have hnn : 0 ≤ ((μ.prod μ) (E ∩ (cell k p.1 ×ˢ cell k p.2))).toReal /
            ((μ (cell k p.1)).toReal * (μ (cell k p.2)).toReal) := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, div_le_one (mul_pos hpos1 hpos2)]
        have hle : (μ.prod μ) (E ∩ (cell k p.1 ×ˢ cell k p.2)) ≤
            (μ.prod μ) (cell k p.1 ×ˢ cell k p.2) := measure_mono Set.inter_subset_right
        rw [Measure.prod_prod] at hle
        have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) hle
        rwa [ENNReal.toReal_mul] at htoReal
    obtain ⟨C, hC⟩ := hbound
    have hint_all : Integrable (avgProd μ E k) (μ.prod μ) :=
      (MemLp.of_bound (hsm.mono (prodFiltration.le k)).aestronglyMeasurable C
        (Eventually.of_forall hC)).integrable le_rfl
    have : SigmaFinite ((μ.prod μ).trim (prodFiltration.le k)) :=
      (isFiniteMeasure_trim (prodFiltration.le k)).toSigmaFinite
    refine ae_eq_condExp_of_forall_setIntegral_eq (prodFiltration.le k) hg_int
      (fun _ _ _ => hint_all.integrableOn) (fun A hA _ => ?_) hsm.aestronglyMeasurable
    obtain ⟨S, rfl⟩ := (measurableSet_prodFiltration_iff k A).mp hA
    let Sfin : Finset (DyadCode k × DyadCode k) := S.toFinset
    have hA_eq : (fun p : SpecSpace × SpecSpace => (cellCode k p.1, cellCode k p.2)) ⁻¹' S =
        ⋃ c ∈ Sfin, cellSet k c.1 ×ˢ cellSet k c.2 := by
      ext p; simp [Sfin, cellSet]
    rw [hA_eq]
    have hdisj : Set.PairwiseDisjoint (Sfin : Set (DyadCode k × DyadCode k))
        (fun c => cellSet k c.1 ×ˢ cellSet k c.2) := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro p ⟨h11, h12⟩ ⟨h21, h22⟩
      exact hne (Prod.ext (h11.symm.trans h21) (h12.symm.trans h22))
    rw [integral_biUnion_finset Sfin (fun c _ => (measurableSet_cellSet k c.1).prod
        (measurableSet_cellSet k c.2)) hdisj (fun _ _ => hint_all.integrableOn)]
    rw [integral_biUnion_finset Sfin (fun c _ => (measurableSet_cellSet k c.1).prod
        (measurableSet_cellSet k c.2)) hdisj (fun _ _ => hg_int.integrableOn)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hrect_meas : MeasurableSet (cellSet k c.1 ×ˢ cellSet k c.2) :=
      (measurableSet_cellSet k c.1).prod (measurableSet_cellSet k c.2)
    have hconst : ∀ p ∈ cellSet k c.1 ×ˢ cellSet k c.2, avgProd μ E k p =
        if μ (cellSet k c.1) = 0 ∨ μ (cellSet k c.2) = 0 then 0
        else ((μ.prod μ) (E ∩ (cellSet k c.1 ×ˢ cellSet k c.2))).toReal /
          ((μ (cellSet k c.1)).toReal * (μ (cellSet k c.2)).toReal) := by
      rintro p ⟨hp1, hp2⟩
      have h1 : cell k p.1 = cellSet k c.1 := congrArg (cellSet k) hp1
      have h2 : cell k p.2 = cellSet k c.2 := congrArg (cellSet k) hp2
      simp only [avgProd, h1, h2]
    rw [setIntegral_congr_fun hrect_meas hconst, setIntegral_const, smul_eq_mul]
    rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
    simp only [measureReal_def, Set.inter_comm (cellSet k c.1 ×ˢ cellSet k c.2) E, Measure.prod_prod]
    by_cases h0 : μ (cellSet k c.1) = 0 ∨ μ (cellSet k c.2) = 0
    · simp only [h0, ↓reduceIte, mul_zero]
      have hzero : (μ.prod μ) (E ∩ (cellSet k c.1 ×ˢ cellSet k c.2)) = 0 := by
        refine le_antisymm ?_ bot_le
        calc
          (μ.prod μ) (E ∩ (cellSet k c.1 ×ˢ cellSet k c.2))
              ≤ (μ.prod μ) (cellSet k c.1 ×ˢ cellSet k c.2) := measure_mono Set.inter_subset_right
          _ = μ (cellSet k c.1) * μ (cellSet k c.2) := Measure.prod_prod _ _
          _ = 0 := by rcases h0 with h | h <;> simp [h]
      simp [hzero]
    · simp only [h0, ↓reduceIte]
      push Not at h0
      have hpos1 : (μ (cellSet k c.1)).toReal ≠ 0 :=
        (ENNReal.toReal_pos h0.1 (measure_ne_top _ _)).ne'
      have hpos2 : (μ (cellSet k c.2)).toReal ≠ 0 :=
        (ENNReal.toReal_pos h0.2 (measure_ne_top _ _)).ne'
      rw [ENNReal.toReal_mul, mul_div_cancel₀ _ (mul_ne_zero hpos1 hpos2)]
  have hall : ∀ᵐ p ∂(μ.prod μ), ∀ k, avgProd μ E k p = (μ.prod μ)[g | prodFiltration k] p :=
    ae_all_iff.mpr hcond
  filter_upwards [hmart, hall] with p hp hEq hpE
  have hgp : g p = 1 := Set.indicator_of_mem hpE _
  rw [hgp] at hp
  exact hp.congr fun k => (hEq k).symm

/-- Martingale convergence for `avgRight` (`CLEANING.md` §1): for `(μ × μ)`-a.e. `(x, y) ∈ E`,
`avgRight μ E k (x, y) → 1`. -/
lemma tendsto_avgRight_ae (μ : Measure SpecSpace) [IsProbabilityMeasure μ]
    {E : Set (SpecSpace × SpecSpace)} (hE : MeasurableSet E) :
    ∀ᵐ p ∂(μ.prod μ), p ∈ E → Tendsto (fun k => avgRight μ E k p) atTop (𝓝 1) := by
  let g : SpecSpace × SpecSpace → ℝ := E.indicator (fun _ => 1)
  have hg_sm : StronglyMeasurable[⨆ k, rightFiltration k] g := by
    rw [iSup_rightFiltration_eq]
    exact stronglyMeasurable_const.indicator hE
  have hg_int : Integrable g (μ.prod μ) := (integrable_const (1 : ℝ)).indicator hE
  have hmart := hg_int.tendsto_ae_condExp hg_sm
  have hcond : ∀ k, avgRight μ E k =ᵐ[μ.prod μ] (μ.prod μ)[g | rightFiltration k] := by
    intro k
    let slice : DyadCode k → SpecSpace → ℝ := fun c x =>
      if μ (cellSet k c) = 0 then 0
      else (∫ t in cellSet k c, g (x, t) ∂μ) / (μ (cellSet k c)).toReal
    have hslice_meas : ∀ c, Measurable (slice c) := by
      intro c
      by_cases h0 : μ (cellSet k c) = 0
      · have : slice c = fun _ => 0 := funext fun _ => by simp [slice, h0]
        rw [this]; exact measurable_const
      · have hsm_ind : StronglyMeasurable (fun p : SpecSpace × SpecSpace => g p) :=
          stronglyMeasurable_const.indicator hE
        have hint_m : Measurable (fun x => ∫ t in cellSet k c, g (x, t) ∂μ) :=
          (hsm_ind.integral_prod_right' (ν := μ.restrict (cellSet k c))).measurable
        have : slice c = fun x => (∫ t in cellSet k c, g (x, t) ∂μ) / (μ (cellSet k c)).toReal :=
          funext fun _ => by simp [slice, h0]
        rw [this]
        exact hint_m.div_const _
    have havg_eq : ∀ p : SpecSpace × SpecSpace,
        avgRight μ E k p = ∑ c : DyadCode k, slice c p.1 * (cellSet k c).indicator (fun _ => (1 : ℝ)) p.2 := by
      intro p
      rw [Finset.sum_eq_single (cellCode k p.2)]
      · rw [Set.indicator_of_mem (show p.2 ∈ cellSet k (cellCode k p.2) from rfl), mul_one]
        rfl
      · intro c _ hc
        have hnot : p.2 ∉ cellSet k c := fun h => hc h.symm
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsm : StronglyMeasurable[rightFiltration k] (avgRight μ E k) := by
      have heq : avgRight μ E k =
          fun p => ∑ c : DyadCode k, slice c p.1 * (cellSet k c).indicator (fun _ => (1 : ℝ)) p.2 :=
        funext havg_eq
      rw [heq]
      refine Measurable.stronglyMeasurable ?_
      refine Finset.measurable_fun_sum Finset.univ fun c _ => ?_
      have hfst_m : Measurable[rightFiltration k] (Prod.fst : SpecSpace × SpecSpace → SpecSpace) :=
        fun s hs =>
          (le_sup_left : MeasurableSpace.comap Prod.fst _ ≤ rightFiltration k) _ ⟨s, hs, rfl⟩
      have h1 : Measurable[rightFiltration k] (fun p : SpecSpace × SpecSpace => slice c p.1) :=
        (hslice_meas c).comp hfst_m
      have h2 : Measurable[rightFiltration k]
          (fun p : SpecSpace × SpecSpace => (cellSet k c).indicator (fun _ => (1 : ℝ)) p.2) := by
        have hcs : MeasurableSet[rightFiltration k] (Set.univ ×ˢ cellSet k c) :=
          MeasurableSet.prod MeasurableSet.univ ⟨{c}, trivial, rfl⟩
        have hrew : (fun p : SpecSpace × SpecSpace => (cellSet k c).indicator (fun _ => (1 : ℝ)) p.2) =
            (Set.univ ×ˢ cellSet k c).indicator (fun _ => (1 : ℝ)) := by
          ext ⟨x, y⟩; by_cases hy : y ∈ cellSet k c <;> simp [hy]
        rw [hrew]
        exact measurable_const.indicator hcs
      exact h1.mul h2
    have hbound : ∀ p, ‖avgRight μ E k p‖ ≤ 1 := by
      intro p
      dsimp only [avgRight]
      split_ifs with h0
      · simp
      · have hpos : 0 < (μ (cell k p.2)).toReal := ENNReal.toReal_pos h0 (measure_ne_top _ _)
        have hnn : 0 ≤ ∫ t in cell k p.2, g (p.1, t) ∂μ :=
          integral_nonneg fun t => Set.indicator_nonneg (fun _ _ => zero_le_one) _
        have hle : ∫ t in cell k p.2, g (p.1, t) ∂μ ≤ (μ (cell k p.2)).toReal := by
          calc
            ∫ t in cell k p.2, g (p.1, t) ∂μ
                ≤ ∫ _t in cell k p.2, (1 : ℝ) ∂μ := by
                  refine integral_mono ?_ (integrable_const 1) fun t => ?_
                  · exact ((integrable_const (1 : ℝ)).indicator
                      (hE.preimage (measurable_const.prodMk measurable_id))).integrableOn
                  · by_cases hmem : (p.1, t) ∈ E <;> simp [g, hmem]
            _ = (μ (cell k p.2)).toReal := by simp [measureReal_def]
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn hpos.le), div_le_one hpos]
        exact hle
    have hint_all : Integrable (avgRight μ E k) (μ.prod μ) :=
      (MemLp.of_bound (hsm.mono (rightFiltration.le k)).aestronglyMeasurable 1
        (Eventually.of_forall hbound)).integrable le_rfl
    have : SigmaFinite ((μ.prod μ).trim (rightFiltration.le k)) :=
      (isFiniteMeasure_trim (rightFiltration.le k)).toSigmaFinite
    refine ae_eq_condExp_of_forall_setIntegral_eq (rightFiltration.le k) hg_int
      (fun _ _ _ => hint_all.integrableOn) (fun A hA _ => ?_) hsm.aestronglyMeasurable
    obtain ⟨f, hf_meas, rfl⟩ := measurableSet_rightFiltration_decomp k hA
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (DyadCode k))
        (fun c => f c ×ˢ cellSet k c) := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro p ⟨_, h1⟩ ⟨_, h2⟩
      exact hne (h1.symm.trans h2)
    have hunion : (⋃ c : DyadCode k, f c ×ˢ cellSet k c) =
        ⋃ c ∈ (Finset.univ : Finset (DyadCode k)), f c ×ˢ cellSet k c := by simp
    rw [hunion]
    rw [integral_biUnion_finset Finset.univ (fun c _ => (hf_meas c).prod (measurableSet_cellSet k c))
        hdisj (fun _ _ => hint_all.integrableOn)]
    rw [integral_biUnion_finset Finset.univ (fun c _ => (hf_meas c).prod (measurableSet_cellSet k c))
        hdisj (fun _ _ => hg_int.integrableOn)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Measure.prod_restrict]
    rw [integral_prod _ (by rw [Measure.prod_restrict]; exact hint_all.integrableOn)]
    rw [integral_prod _ (by rw [Measure.prod_restrict]; exact hg_int.integrableOn)]
    refine setIntegral_congr_fun (hf_meas c) fun x _ => ?_
    have hconst : ∀ t ∈ cellSet k c, avgRight μ E k (x, t) = slice c x := fun t ht => by
      have h1 : cell k t = cellSet k c := congrArg (cellSet k) ht
      simp only [avgRight, slice, g, h1]
    rw [setIntegral_congr_fun (measurableSet_cellSet k c) hconst, setIntegral_const, smul_eq_mul]
    simp only [measureReal_def, slice]
    by_cases h0 : μ (cellSet k c) = 0
    · simp only [h0, ↓reduceIte, mul_zero]
      rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
    · simp only [h0, ↓reduceIte]
      have hpos : (μ (cellSet k c)).toReal ≠ 0 := (ENNReal.toReal_pos h0 (measure_ne_top _ _)).ne'
      rw [mul_div_cancel₀ _ hpos]
  have hall : ∀ᵐ p ∂(μ.prod μ), ∀ k, avgRight μ E k p = (μ.prod μ)[g | rightFiltration k] p :=
    ae_all_iff.mpr hcond
  filter_upwards [hmart, hall] with p hp hEq hpE
  have hgp : g p = 1 := Set.indicator_of_mem hpE _
  rw [hgp] at hp
  exact hp.congr fun k => (hEq k).symm

/-- Every `μ`-a.e. point lies in cells of strictly positive `μ`-measure at all levels `k`. -/
lemma ae_cell_pos (μ : Measure SpecSpace) [IsProbabilityMeasure μ] :
    ∀ᵐ x ∂μ, ∀ k : ℕ, 0 < μ (cell k x) := by
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  have hsub : {x : SpecSpace | ¬ 0 < μ (cell k x)} ⊆
      ⋃ c ∈ (Finset.univ.filter (fun c : DyadCode k => μ (cellSet k c) = 0)), cellSet k c := by
    intro x hx
    simp only [Set.mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hx
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩) rfl
  refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
  refine (measure_biUnion_finset_le _ _).trans ?_
  have h0 : ∑ c ∈ Finset.univ.filter (fun c : DyadCode k => μ (cellSet k c) = 0), μ (cellSet k c) = 0 :=
    Finset.sum_eq_zero fun c hc => (Finset.mem_filter.mp hc).2
  rw [h0]

/-- Path-weight integrand `W(x, t₀) (∏_{i < m} W(t_i, t_{i+1})) W(t_m, y)` on `Fin (m+1) → S`. -/
def pathWeight (W : SpecSpace × SpecSpace → ℝ) (x y : SpecSpace) {m : ℕ}
    (t : Fin (m + 1) → SpecSpace) : ℝ :=
  W (x, t 0) * (∏ i : Fin m, W (t i.castSucc, t i.succ)) * W (t (Fin.last m), y)

lemma measurable_pathWeight {W : SpecSpace × SpecSpace → ℝ} (hWm : Measurable W)
    (x y : SpecSpace) (m : ℕ) : Measurable (pathWeight W x y (m := m)) := by
  unfold pathWeight
  refine ((hWm.comp (measurable_const.prodMk (measurable_pi_apply 0))).mul ?_).mul
    (hWm.comp ((measurable_pi_apply (Fin.last m)).prodMk measurable_const))
  exact Finset.measurable_prod Finset.univ fun i _ =>
    hWm.comp ((measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ))

/-- Iterated integral identity: `iterW μ W (m + 1) x y = ∫ t, pathWeight W x y t d(Measure.pi μ)`. -/
lemma iterW_eq_pi_integral (μ : Measure SpecSpace) [IsProbabilityMeasure μ]
    {W : SpecSpace × SpecSpace → ℝ} (hWm : Measurable W) (hW0 : ∀ p, 0 ≤ W p) (hW1 : ∀ p, W p ≤ 1)
    (m : ℕ) (x y : SpecSpace) :
    iterW μ W (m + 1) x y =
      ∫ t, pathWeight W x y t ∂(Measure.pi fun _ : Fin (m + 1) => μ) := by
  induction m generalizing y with
  | zero =>
      let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => SpecSpace)
      have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 1 => μ) μ :=
        measurePreserving_piUnique (fun _ : Fin 1 => μ)
      have hrew : ∀ t : Fin 1 → SpecSpace,
          pathWeight W x y t = (fun s : SpecSpace => W (x, s) * W (s, y)) (e t) := fun t => by
        simp [pathWeight, e, MeasurableEquiv.piUnique, Fin.last]
      have h1 : ∫ t, pathWeight W x y t ∂(Measure.pi fun _ : Fin 1 => μ) =
          ∫ t, (fun s : SpecSpace => W (x, s) * W (s, y)) (e t) ∂(Measure.pi fun _ : Fin 1 => μ) :=
        integral_congr_ae (Eventually.of_forall hrew)
      rw [h1, hmp.integral_comp' (fun s : SpecSpace => W (x, s) * W (s, y))]
      rfl
  | succ m ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => SpecSpace) (Fin.last (m + 1))
      have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 2) => μ)
          (μ.prod (Measure.pi fun _ : Fin (m + 1) => μ)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => μ) (Fin.last (m + 1))
      have he1 : ∀ t : Fin (m + 2) → SpecSpace, (e t).1 = t (Fin.last (m + 1)) := fun _ => rfl
      have he2 : ∀ (t : Fin (m + 2) → SpecSpace) (j : Fin (m + 1)), (e t).2 j = t j.castSucc :=
        fun t j => congrArg t (congrFun Fin.succAbove_last j)
      have hrew : ∀ t : Fin (m + 2) → SpecSpace,
          pathWeight W x y t =
            (fun q : SpecSpace × (Fin (m + 1) → SpecSpace) =>
              pathWeight W x q.1 q.2 * W (q.1, y)) (e t) := by
        intro t
        simp only [pathWeight, he1, he2, Fin.prod_univ_castSucc]
        have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
        have hlast_succ : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
        have hprod_eq : ∏ i : Fin m, W (t i.castSucc.castSucc, t i.castSucc.succ) =
            ∏ i : Fin m, W (t i.castSucc.castSucc, t i.succ.castSucc) :=
          Finset.prod_congr rfl fun i _ => by
            rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl]
        rw [h0, hprod_eq, hlast_succ]
        ring
      have h1 : ∫ t, pathWeight W x y t ∂(Measure.pi fun _ : Fin (m + 2) => μ) =
          ∫ t, (fun q : SpecSpace × (Fin (m + 1) → SpecSpace) =>
            pathWeight W x q.1 q.2 * W (q.1, y)) (e t) ∂(Measure.pi fun _ : Fin (m + 2) => μ) :=
        integral_congr_ae (Eventually.of_forall hrew)
      rw [h1, hmp.integral_comp' (fun q : SpecSpace × (Fin (m + 1) → SpecSpace) =>
        pathWeight W x q.1 q.2 * W (q.1, y))]
      have hint_q : Integrable (fun q : SpecSpace × (Fin (m + 1) → SpecSpace) =>
          pathWeight W x q.1 q.2 * W (q.1, y)) (μ.prod (Measure.pi fun _ : Fin (m + 1) => μ)) := by
        have hmeas_q : Measurable (fun q : SpecSpace × (Fin (m + 1) → SpecSpace) =>
            pathWeight W x q.1 q.2 * W (q.1, y)) := by
          unfold pathWeight
          refine (((hWm.comp (measurable_const.prodMk ((measurable_pi_apply 0).comp measurable_snd))).mul
            (Finset.measurable_prod Finset.univ fun i _ =>
              hWm.comp (((measurable_pi_apply i.castSucc).comp measurable_snd).prodMk
                ((measurable_pi_apply i.succ).comp measurable_snd)))).mul
            (hWm.comp (((measurable_pi_apply (Fin.last m)).comp measurable_snd).prodMk measurable_fst))).mul
            (hWm.comp (measurable_fst.prodMk measurable_const))
        refine (MemLp.of_bound hmeas_q.aestronglyMeasurable 1 (Eventually.of_forall fun q => ?_)).integrable le_rfl
        have hnn : 0 ≤ pathWeight W x q.1 q.2 * W (q.1, y) :=
          mul_nonneg (mul_nonneg (mul_nonneg (hW0 _) (Finset.prod_nonneg fun _ _ => hW0 _)) (hW0 _)) (hW0 _)
        have hle : pathWeight W x q.1 q.2 * W (q.1, y) ≤ 1 := by
          have hprod_le : (∏ i : Fin m, W (q.2 i.castSucc, q.2 i.succ)) ≤ 1 :=
            Finset.prod_le_one₀ (fun _ _ => hW0 _) (fun _ _ => hW1 _)
          have hprod_nn : 0 ≤ ∏ i : Fin m, W (q.2 i.castSucc, q.2 i.succ) :=
            Finset.prod_nonneg fun _ _ => hW0 _
          have h1 : W (x, q.2 0) * (∏ i : Fin m, W (q.2 i.castSucc, q.2 i.succ)) ≤ 1 := by
            nlinarith [hW0 (x, q.2 0), hW1 (x, q.2 0)]
          have h2 : pathWeight W x q.1 q.2 ≤ 1 := by
            unfold pathWeight
            nlinarith [hW0 (q.2 (Fin.last m), q.1), hW1 (q.2 (Fin.last m), q.1),
              mul_nonneg (hW0 (x, q.2 0)) hprod_nn]
          have hpw_nn' : 0 ≤ pathWeight W x q.1 q.2 :=
            mul_nonneg (mul_nonneg (hW0 _) hprod_nn) (hW0 _)
          nlinarith [hW0 (q.1, y), hW1 (q.1, y)]
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle
      rw [integral_prod _ hint_q]
      simp_rw [integral_mul_const, ← ih]
      rfl

/-- Two-coordinate marginal of `Measure.pi` for distinct indices `i ≠ j`. -/
lemma measurePreserving_eval_pair {m : ℕ} (ρ : Fin (m + 1) → Measure SpecSpace)
    [∀ k, IsProbabilityMeasure (ρ k)] {i j : Fin (m + 1)} (hij : i ≠ j) :
    MeasurePreserving (fun t : Fin (m + 1) → SpecSpace => (t i, t j))
      (Measure.pi ρ) ((ρ i).prod (ρ j)) := by
  obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq hij.symm
  have h1 := measurePreserving_piFinSuccAbove ρ i
  have h2 : MeasurePreserving (Prod.map id (fun f : Fin m → SpecSpace => f k₀))
      ((ρ i).prod (Measure.pi fun k => ρ (i.succAbove k))) ((ρ i).prod (ρ (i.succAbove k₀))) :=
    (MeasurePreserving.id (ρ i)).prod (measurePreserving_eval (fun k => ρ (i.succAbove k)) k₀)
  have hcomp := h2.comp h1
  rw [hk₀] at hcomp
  convert hcomp using 1
  funext t
  apply Prod.ext
  · rfl
  · change t j = t (i.succAbove k₀)
    rw [hk₀]

/-- **Core contradiction of `CLEANING.md` §1**: `SpectralLimitData r ε` is impossible for `r ≥ 3`
and `ε > 0` (by martingale convergence on nested dyadic partitions + union bound on conditional
product measures). -/
theorem spectralLimitData_false {r : ℕ} (hr : 3 ≤ r) {ε : ℝ}
    (D : SpectralLimitData r ε) : False := by
  let μ : Measure SpecSpace := (D.μ : Measure SpecSpace)
  let ν : Measure (Fin (r + 1) → SpecSpace) := (D.ν : Measure (Fin (r + 1) → SpecSpace))
  let E : Set (SpecSpace × SpecSpace) := {p | 0 < D.W p}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const D.W_meas
  -- Helper: any `(μ × μ)`-null set has measure `0` under every consecutive marginal `ν_{i,i+1}`.
  have hconsec_ae : ∀ (i : Fin r) {P : SpecSpace × SpecSpace → Prop},
      (∀ᵐ p ∂(μ.prod μ), P p) → ∀ᵐ ω ∂ν, P (ω i.castSucc, ω i.succ) := by
    intro i P hP
    rw [ae_iff] at hP ⊢
    let B := toMeasurable (μ.prod μ) {p | ¬ P p}
    have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
    have hBsub : {p | ¬ P p} ⊆ B := subset_toMeasurable _ _
    have hB0 : (μ.prod μ) B = 0 := by rwa [measure_toMeasurable]
    have hwd_le : (μ.prod μ).withDensity (fun p => ENNReal.ofReal (D.W p)) ≤ μ.prod μ := by
      rw [Measure.le_iff]; intro s hs; rw [withDensity_apply _ hs]
      exact (lintegral_mono fun p => ENNReal.ofReal_le_one.mpr (D.W_le_one p)).trans (by simp)
    refine le_antisymm ?_ bot_le
    calc
      ν {ω | ¬ P (ω i.castSucc, ω i.succ)}
          ≤ ν ((fun ω => (ω i.castSucc, ω i.succ)) ⁻¹' B) :=
            measure_mono fun ω hω => hBsub hω
      _ = (ν.map (fun ω => (ω i.castSucc, ω i.succ))) B := by
            rw [Measure.map_apply ((measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ)) hBm]
      _ ≤ (ENNReal.ofReal ε⁻¹ • (μ.prod μ).withDensity (fun p => ENNReal.ofReal (D.W p))) B :=
            D.consec_le i B
      _ ≤ (ENNReal.ofReal ε⁻¹ • (μ.prod μ)) B := by
            simp only [Measure.smul_apply, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (hwd_le B) bot_le
      _ = 0 := by simp [hB0]
  -- Every consecutive pair `(ω i, ω (i+1))` lies in `E` for `ν`-a.e. `ω`.
  have hconsec_in_E : ∀ i : Fin r, ∀ᵐ ω ∂ν, (ω i.castSucc, ω i.succ) ∈ E := by
    intro i
    rw [ae_iff]
    refine le_antisymm ?_ bot_le
    have hpre : {ω : Fin (r + 1) → SpecSpace | (ω i.castSucc, ω i.succ) ∉ E} =
        (fun ω => (ω i.castSucc, ω i.succ)) ⁻¹' Eᶜ := rfl
    rw [hpre]
    calc
      ν ((fun ω => (ω i.castSucc, ω i.succ)) ⁻¹' Eᶜ)
          = (ν.map (fun ω => (ω i.castSucc, ω i.succ))) Eᶜ := by
            rw [Measure.map_apply ((measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ)) hE_meas.compl]
      _ ≤ (ENNReal.ofReal ε⁻¹ • (μ.prod μ).withDensity (fun p => ENNReal.ofReal (D.W p))) Eᶜ :=
            D.consec_le i Eᶜ
      _ = 0 := by
            simp only [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hE_meas.compl]
            have h0 : ∫⁻ p in Eᶜ, ENNReal.ofReal (D.W p) ∂(μ.prod μ) = 0 := by
              change ∫⁻ p in Eᶜ, (ENNReal.ofReal ∘ D.W) p ∂(μ.prod μ) = 0
              rw [lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp D.W_meas)]
              refine (ae_restrict_iff' hE_meas.compl).mpr (Eventually.of_forall fun p hp => ?_)
              have hle : D.W p ≤ 0 := not_lt.mp hp
              simp [ENNReal.ofReal_eq_zero.mpr hle]
            simp [h0]
  -- Every coordinate `ω j` lies in positive-measure cells at all levels `k`, for `ν`-a.e. `ω`.
  have hcoord_pos : ∀ j : Fin (r + 1), ∀ᵐ ω ∂ν, ∀ k : ℕ, 0 < μ (cell k (ω j)) := by
    intro j
    by_cases hj : j.val < r
    · let i : Fin r := ⟨j.val, hj⟩
      have hi : i.castSucc = j := Fin.ext rfl
      have h1 : ∀ᵐ p ∂(μ.prod μ), ∀ k : ℕ, 0 < μ (cell k p.1) :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_cell_pos μ)
      simpa [hi] using hconsec_ae i h1
    · have hjlast : j = Fin.last r := Fin.ext (by simp only [Fin.val_last]; omega)
      let i : Fin r := ⟨r - 1, by omega⟩
      have hi : i.succ = j := Fin.ext (by simp [i, hjlast]; omega)
      have h1 : ∀ᵐ p ∂(μ.prod μ), ∀ k : ℕ, 0 < μ (cell k p.2) :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_cell_pos μ)
      simpa [hi] using hconsec_ae i h1
  -- Left-sided martingale convergence follows from `tendsto_avgRight_ae` and symmetry of `W` (`E`).
  have hleft_ae : ∀ᵐ p ∂(μ.prod μ), p ∈ E →
      Tendsto (fun k => avgRight μ E k (p.2, p.1)) atTop (𝓝 1) := by
    have hsw := Measure.measurePreserving_swap (μ := μ) (ν := μ) |>.quasiMeasurePreserving.ae
      (tendsto_avgRight_ae μ hE_meas)
    filter_upwards [hsw] with p hp hpE
    have hswapE : (p.2, p.1) ∈ E := by
      change 0 < D.W (p.2, p.1)
      rw [D.W_symm]; exact hpE
    exact hp hswapE
  -- Assemble all `ν`-a.e. properties for a single typical tuple `ω`.
  have hgood_ae : ∀ᵐ ω ∂ν,
      iterW μ D.W (r - 1) (ω 0) (ω (Fin.last r)) = 0 ∧
      (∀ j : Fin (r + 1), ∀ k : ℕ, 0 < μ (cell k (ω j))) ∧
      (∀ i : Fin r, (ω i.castSucc, ω i.succ) ∈ E) ∧
      Tendsto (fun k => avgRight μ E k (ω 0, ω 1)) atTop (𝓝 1) ∧
      Tendsto (fun k => avgRight μ E k (ω (Fin.last r), ω ⟨r - 1, by omega⟩)) atTop (𝓝 1) ∧
      (∀ i : Fin r, Tendsto (fun k => avgProd μ E k (ω i.castSucc, ω i.succ)) atTop (𝓝 1)) := by
    have hE_all : ∀ᵐ ω ∂ν, ∀ i : Fin r, (ω i.castSucc, ω i.succ) ∈ E := ae_all_iff.mpr hconsec_in_E
    have hpos_all : ∀ᵐ ω ∂ν, ∀ j : Fin (r + 1), ∀ k : ℕ, 0 < μ (cell k (ω j)) :=
      ae_all_iff.mpr hcoord_pos
    have hprod_all : ∀ᵐ ω ∂ν, ∀ i : Fin r,
        (ω i.castSucc, ω i.succ) ∈ E →
        Tendsto (fun k => avgProd μ E k (ω i.castSucc, ω i.succ)) atTop (𝓝 1) :=
      ae_all_iff.mpr fun i => hconsec_ae i (tendsto_avgProd_ae μ hE_meas)
    let i0 : Fin r := ⟨0, by omega⟩
    let ilast : Fin r := ⟨r - 1, by omega⟩
    have hright0 := hconsec_ae i0 (tendsto_avgRight_ae μ hE_meas)
    have hleft_last := hconsec_ae ilast hleft_ae
    filter_upwards [D.iterW_ae_zero, hpos_all, hE_all, hprod_all, hright0, hleft_last] with
      ω hzero hpos hEin hprod hr0 hll
    have hi0_1 : i0.castSucc = 0 := Fin.ext rfl
    have hi0_2 : i0.succ = 1 := Fin.ext (by simp [i0, Nat.mod_eq_of_lt (show 1 < r + 1 by omega)])
    have hil_1 : ilast.castSucc = ⟨r - 1, by omega⟩ := Fin.ext rfl
    have hil_2 : ilast.succ = Fin.last r := Fin.ext (by simp [ilast]; omega)
    refine ⟨hzero, hpos, hEin, ?_, ?_, fun i => hprod i (hEin i)⟩
    · rw [← hi0_1, ← hi0_2]; exact hr0 (hEin i0)
    · rw [← hil_2, ← hil_1]; exact hll (hEin ilast)
  -- Since `ν` is a probability measure, there exists a tuple `ω` satisfying all good properties.
  obtain ⟨ω, hzero, hpos, _, hr0, hll, hprod⟩ := hgood_ae.exists
  -- Choose a single level `k` where all `r` conditional densities exceed `1 - 1 / (2 * r)`.
  have hthr_lt : 1 - 1 / (2 * (r : ℝ)) < 1 := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    linarith [show (0 : ℝ) < 1 / (2 * (r : ℝ)) by positivity]
  have hev_all : ∀ᶠ k in atTop,
      1 - 1 / (2 * (r : ℝ)) < avgRight μ E k (ω 0, ω 1) ∧
      1 - 1 / (2 * (r : ℝ)) < avgRight μ E k (ω (Fin.last r), ω ⟨r - 1, by omega⟩) ∧
      ∀ i : Fin r, 1 - 1 / (2 * (r : ℝ)) < avgProd μ E k (ω i.castSucc, ω i.succ) := by
    have h1 := hr0.eventually (Ioi_mem_nhds hthr_lt)
    have h2 := hll.eventually (Ioi_mem_nhds hthr_lt)
    have h3 : ∀ᶠ k in atTop, ∀ i : Fin r,
        1 - 1 / (2 * (r : ℝ)) < avgProd μ E k (ω i.castSucc, ω i.succ) :=
      eventually_all.mpr fun i => (hprod i).eventually (Ioi_mem_nhds hthr_lt)
    exact h1.and (h2.and h3)
  obtain ⟨k, hkr0, hkll, hkprod⟩ := hev_all.exists
  -- Define conditional probability measures `ρ m` on the `r - 1` internal cells `C m = cell k (ω (m+1))`.
  let m := r - 2
  have hm_eq : m + 1 = r - 1 := by omega
  let idx : Fin (m + 1) → Fin (r + 1) := fun j => ⟨j.val + 1, by omega⟩
  let C : Fin (m + 1) → Set SpecSpace := fun j => cell k (ω (idx j))
  have hC_pos : ∀ j, 0 < μ (C j) := fun j => hpos (idx j) k
  have hC_ne0 : ∀ j, μ (C j) ≠ 0 := fun j => (hC_pos j).ne'
  have hC_lt_top : ∀ j, μ (C j) < ∞ := fun j => measure_lt_top μ (C j)
  let ρ : Fin (m + 1) → Measure SpecSpace := fun j => (μ (C j))⁻¹ • μ.restrict (C j)
  have hρ_prob : ∀ j, IsProbabilityMeasure (ρ j) := fun j => by
    constructor
    simp only [ρ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
    exact ENNReal.inv_mul_cancel (hC_ne0 j) (hC_lt_top j).ne
  let P : Measure (Fin (m + 1) → SpecSpace) := Measure.pi ρ
  -- Define the `r` bad events `B_0, ..., B_{r-1}` (first step, internal steps, last step).
  let B0 : Set (Fin (m + 1) → SpecSpace) := {t | (ω 0, t 0) ∉ E}
  let Blast : Set (Fin (m + 1) → SpecSpace) := {t | (t (Fin.last m), ω (Fin.last r)) ∉ E}
  let Bmid : Fin m → Set (Fin (m + 1) → SpecSpace) := fun i => {t | (t i.castSucc, t i.succ) ∉ E}
  have hB0_le : P B0 < ENNReal.ofReal (1 / (2 * (r : ℝ))) := by
    let S0 : Set SpecSpace := {s | (ω 0, s) ∉ E}
    have hS0m : MeasurableSet S0 := (hE_meas.preimage (measurable_const.prodMk measurable_id)).compl
    have hP0 : P B0 = ρ 0 S0 := by
      have hmp := measurePreserving_eval ρ 0
      simpa [P, B0, S0] using (hmp.measure_preimage hS0m.nullMeasurableSet)
    rw [hP0]
    have hidx0 : idx 0 = 1 := Fin.ext (by simp [idx, Nat.mod_eq_of_lt (show 1 < r + 1 by omega)])
    have hC0 : C 0 = cell k (ω 1) := by simp [C, hidx0]
    have hcompl : ρ 0 S0 = 1 - ρ 0 S0ᶜ := by
      have h1 := measure_add_measure_compl (μ := ρ 0) hS0m
      rw [measure_univ] at h1
      exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) h1
    have hS0c : (ρ 0 S0ᶜ).toReal = avgRight μ E k (ω 0, ω 1) := by
      have hC0_ne : μ (cell k (ω 1)) ≠ 0 := by rw [← hC0]; exact hC_ne0 0
      simp only [ρ, hC0, avgRight, hC0_ne, ↓reduceIte,
        Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS0m.compl]
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
      congr 1
      have hset : S0ᶜ ∩ cell k (ω 1) = {t | (ω 0, t) ∈ E} ∩ cell k (ω 1) := by
        ext t; simp [S0]
      rw [hset]
      have hint : ∫ t in cell k (ω 1), E.indicator (fun _ => (1 : ℝ)) (ω 0, t) ∂μ =
          (μ ({t | (ω 0, t) ∈ E} ∩ cell k (ω 1))).toReal := by
        have hrew : ∀ t, E.indicator (fun _ => (1 : ℝ)) (ω 0, t) =
            ({t | (ω 0, t) ∈ E}).indicator (fun _ => (1 : ℝ)) t := fun t => by
          by_cases ht : (ω 0, t) ∈ E <;> simp [ht]
        have hm0 : MeasurableSet {t : SpecSpace | (ω 0, t) ∈ E} :=
          hE_meas.preimage (measurable_const.prodMk measurable_id)
        simp_rw [hrew]
        rw [setIntegral_indicator hm0, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
          Set.inter_comm]
      exact hint.symm
    rw [hcompl]
    have htoReal_lt : (1 - ρ 0 S0ᶜ).toReal < 1 / (2 * (r : ℝ)) := by
      rw [ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one, hS0c]
      linarith
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr htoReal_lt
  have hBlast_le : P Blast < ENNReal.ofReal (1 / (2 * (r : ℝ))) := by
    let Sl : Set SpecSpace := {s | (s, ω (Fin.last r)) ∉ E}
    have hSlm : MeasurableSet Sl := (hE_meas.preimage (measurable_id.prodMk measurable_const)).compl
    have hPl : P Blast = ρ (Fin.last m) Sl := by
      have hmp := measurePreserving_eval ρ (Fin.last m)
      simpa [P, Blast, Sl] using (hmp.measure_preimage hSlm.nullMeasurableSet)
    rw [hPl]
    have hidxl : idx (Fin.last m) = ⟨r - 1, by omega⟩ := Fin.ext (by simp [idx, m]; omega)
    have hCl : C (Fin.last m) = cell k (ω ⟨r - 1, by omega⟩) := by simp [C, hidxl]
    have hcompl : ρ (Fin.last m) Sl = 1 - ρ (Fin.last m) Slᶜ := by
      have h1 := measure_add_measure_compl (μ := ρ (Fin.last m)) hSlm
      rw [measure_univ] at h1
      exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) h1
    have hSlc : (ρ (Fin.last m) Slᶜ).toReal =
        avgRight μ E k (ω (Fin.last r), ω ⟨r - 1, by omega⟩) := by
      have hCl_ne : μ (cell k (ω ⟨r - 1, by omega⟩)) ≠ 0 := by rw [← hCl]; exact hC_ne0 (Fin.last m)
      simp only [ρ, hCl, avgRight, hCl_ne, ↓reduceIte,
        Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSlm.compl]
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
      congr 1
      have hset : Slᶜ ∩ cell k (ω ⟨r - 1, by omega⟩) =
          {t | (ω (Fin.last r), t) ∈ E} ∩ cell k (ω ⟨r - 1, by omega⟩) := by
        ext t; simp only [Sl, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, E]
        rw [D.W_symm]
      rw [hset]
      have hint : ∫ t in cell k (ω ⟨r - 1, by omega⟩),
            E.indicator (fun _ => (1 : ℝ)) (ω (Fin.last r), t) ∂μ =
          (μ ({t | (ω (Fin.last r), t) ∈ E} ∩ cell k (ω ⟨r - 1, by omega⟩))).toReal := by
        have hrew : ∀ t, E.indicator (fun _ => (1 : ℝ)) (ω (Fin.last r), t) =
            ({t | (ω (Fin.last r), t) ∈ E}).indicator (fun _ => (1 : ℝ)) t := fun t => by
          by_cases ht : (ω (Fin.last r), t) ∈ E <;> simp [ht]
        have hml : MeasurableSet {t : SpecSpace | (ω (Fin.last r), t) ∈ E} :=
          hE_meas.preimage (measurable_const.prodMk measurable_id)
        simp_rw [hrew]
        rw [setIntegral_indicator hml, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
          Set.inter_comm]
      exact hint.symm
    rw [hcompl]
    have htoReal_lt : (1 - ρ (Fin.last m) Slᶜ).toReal < 1 / (2 * (r : ℝ)) := by
      rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, hSlc]
      linarith
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr htoReal_lt
  have hBmid_le : ∀ i : Fin m, P (Bmid i) < ENNReal.ofReal (1 / (2 * (r : ℝ))) := by
    intro i
    have hne : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
    have hmp := measurePreserving_eval_pair ρ hne
    have hPm : P (Bmid i) = ((ρ i.castSucc).prod (ρ i.succ)) Eᶜ := by
      change (Measure.pi ρ) ((fun t : Fin (m + 1) → SpecSpace => (t i.castSucc, t i.succ)) ⁻¹' Eᶜ) = _
      exact hmp.measure_preimage hE_meas.compl.nullMeasurableSet
    rw [hPm]
    have hcompl : ((ρ i.castSucc).prod (ρ i.succ)) Eᶜ = 1 - ((ρ i.castSucc).prod (ρ i.succ)) E := by
      have h1 := measure_add_measure_compl (μ := (ρ i.castSucc).prod (ρ i.succ)) hE_meas
      rw [measure_univ, add_comm] at h1
      exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) h1
    let i_r : Fin r := ⟨i.val + 1, by omega⟩
    have hi1 : idx i.castSucc = i_r.castSucc := Fin.ext (by simp [idx, i_r])
    have hi2 : idx i.succ = i_r.succ := Fin.ext (by simp [idx, i_r])
    have hC1 : C i.castSucc = cell k (ω i_r.castSucc) := by simp [C, hi1]
    have hC2 : C i.succ = cell k (ω i_r.succ) := by simp [C, hi2]
    have hEc : (((ρ i.castSucc).prod (ρ i.succ)) E).toReal =
        avgProd μ E k (ω i_r.castSucc, ω i_r.succ) := by
      have hprod_eq : (ρ i.castSucc).prod (ρ i.succ) =
          ((μ (C i.castSucc))⁻¹ * (μ (C i.succ))⁻¹) •
            (μ.prod μ).restrict (C i.castSucc ×ˢ C i.succ) := by
        dsimp only [ρ]
        rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_restrict]
      rw [hprod_eq, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hE_meas]
      have hne1 : μ (cell k (ω i_r.castSucc)) ≠ 0 := by rw [← hC1]; exact hC_ne0 _
      have hne2 : μ (cell k (ω i_r.succ)) ≠ 0 := by rw [← hC2]; exact hC_ne0 _
      simp only [avgProd, hne1, hne2, or_self, ↓reduceIte, hC1, hC2]
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv]
      field_simp
    rw [hcompl]
    have htoReal_lt : (1 - ((ρ i.castSucc).prod (ρ i.succ)) E).toReal < 1 / (2 * (r : ℝ)) := by
      rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, hEc]
      linarith [hkprod i_r]
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr htoReal_lt
  -- Union bound: the bad set has `P`-measure `< 1/2`, so the good set has `P`-measure `> 0`.
  let Bad : Set (Fin (m + 1) → SpecSpace) := B0 ∪ Blast ∪ ⋃ i : Fin m, Bmid i
  have hBad_lt : P Bad < 1 := by
    calc
      P Bad ≤ P (B0 ∪ Blast) + P (⋃ i : Fin m, Bmid i) := measure_union_le _ _
      _ ≤ (P B0 + P Blast) + ∑ i : Fin m, P (Bmid i) :=
          add_le_add (measure_union_le _ _) (measure_iUnion_fintype_le P Bmid)
      _ ≤ ENNReal.ofReal (1 / (2 * (r : ℝ))) + ENNReal.ofReal (1 / (2 * (r : ℝ))) +
          ∑ _i : Fin m, ENNReal.ofReal (1 / (2 * (r : ℝ))) :=
          add_le_add (add_le_add hB0_le.le hBlast_le.le)
            (Finset.sum_le_sum fun i _ => (hBmid_le i).le)
      _ = ((r : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (2 * (r : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hr_cast : ((r : ℕ) : ℝ≥0∞) = 1 + 1 + (m : ℝ≥0∞) := by
            norm_cast; omega
          rw [hr_cast]; ring
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg r)]
          congr 1
          have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [one_div, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul, one_div]
      _ < 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
  have hGood_pos : 0 < P Badᶜ := by
    have hBm0 : MeasurableSet B0 :=
      (hE_meas.preimage (measurable_const.prodMk (measurable_pi_apply 0))).compl
    have hBml : MeasurableSet Blast :=
      (hE_meas.preimage ((measurable_pi_apply (Fin.last m)).prodMk measurable_const)).compl
    have hBmm : MeasurableSet (⋃ i : Fin m, Bmid i) :=
      MeasurableSet.iUnion fun i =>
        (hE_meas.preimage ((measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ))).compl
    have hBad_m : MeasurableSet Bad := (hBm0.union hBml).union hBmm
    have hsum := measure_add_measure_compl (μ := P) hBad_m
    rw [measure_univ] at hsum
    by_contra hnot
    push Not at hnot
    have h0 : P Badᶜ = 0 := le_antisymm hnot bot_le
    rw [h0, add_zero] at hsum
    exact hBad_lt.ne hsum
  -- On `Badᶜ`, `pathWeight D.W (ω 0) (ω (Fin.last r)) t > 0`, so its `P`-lintegral is `> 0`.
  have hlint_P_pos :
      0 < ∫⁻ t, ENNReal.ofReal (pathWeight D.W (ω 0) (ω (Fin.last r)) t) ∂P := by
    have hpos_on : ∀ t ∈ Badᶜ, 0 < ENNReal.ofReal (pathWeight D.W (ω 0) (ω (Fin.last r)) t) := by
      intro t ht
      rw [ENNReal.ofReal_pos]
      simp only [Bad, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at ht
      have h0 : 0 < D.W (ω 0, t 0) := by
        have := ht.1.1; simp only [B0, Set.mem_ofPred_eq, not_not] at this; exact this
      have hl : 0 < D.W (t (Fin.last m), ω (Fin.last r)) := by
        have := ht.1.2; simp only [Blast, Set.mem_ofPred_eq, not_not] at this; exact this
      have hmid : ∀ i : Fin m, 0 < D.W (t i.castSucc, t i.succ) := fun i => by
        have := ht.2 i; simp only [Bmid, Set.mem_ofPred_eq, not_not] at this; exact this
      unfold pathWeight
      exact mul_pos (mul_pos h0 (Finset.prod_pos fun i _ => hmid i)) hl
    have hBad_m : MeasurableSet Bad :=
      ((hE_meas.preimage (measurable_const.prodMk (measurable_pi_apply 0))).compl.union
        (hE_meas.preimage ((measurable_pi_apply (Fin.last m)).prodMk measurable_const)).compl).union
      (MeasurableSet.iUnion fun i =>
        (hE_meas.preimage ((measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ))).compl)
    have hne : ∫⁻ t in Badᶜ, ENNReal.ofReal (pathWeight D.W (ω 0) (ω (Fin.last r)) t) ∂P ≠ 0 := by
      intro h0
      change ∫⁻ t in Badᶜ, (ENNReal.ofReal ∘ pathWeight D.W (ω 0) (ω (Fin.last r))) t ∂P = 0 at h0
      rw [lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp (measurable_pathWeight D.W_meas _ _ m))] at h0
      have hae := (ae_restrict_iff' hBad_m.compl).mp h0
      have hnull : P {t | ¬ (t ∈ Badᶜ → ENNReal.ofReal (pathWeight D.W (ω 0) (ω (Fin.last r)) t) = 0)} = 0 :=
        ae_iff.mp hae
      have hle : P Badᶜ ≤ P {t | ¬ (t ∈ Badᶜ → ENNReal.ofReal (pathWeight D.W (ω 0) (ω (Fin.last r)) t) = 0)} :=
        measure_mono fun t ht h => (hpos_on t ht).ne' (h ht)
      exact hGood_pos.ne' (le_antisymm (hle.trans hnull.le) bot_le)
    exact (pos_iff_ne_zero.mpr hne).trans_le (setLIntegral_le_lintegral _ _)
  -- Compare `P` with `Measure.pi (fun _ => μ)`: `(∏ j, μ (C j)) • P = (Measure.pi μ).restrict (univ.pi C) ≤ Measure.pi μ`.
  have hP_le : (∏ j : Fin (m + 1), μ (C j)) • P ≤ Measure.pi (fun _ : Fin (m + 1) => μ) := by
    have hEq : (∏ j : Fin (m + 1), μ (C j)) • P =
        (Measure.pi (fun _ : Fin (m + 1) => μ)).restrict (Set.univ.pi C) := by
      have hres : (Measure.pi (fun _ : Fin (m + 1) => μ)).restrict (Set.univ.pi C) =
          Measure.pi (fun j : Fin (m + 1) => μ.restrict (C j)) := by
        symm
        refine Measure.pi_eq fun s hs => ?_
        rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib,
          Measure.pi_pi]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Measure.restrict_apply (hs j)]
      rw [hres]
      symm
      refine Measure.pi_eq fun s hs => ?_
      simp only [P, Measure.smul_apply, smul_eq_mul, Measure.pi_pi, ρ,
        Measure.restrict_apply (hs _)]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← mul_assoc, ENNReal.mul_inv_cancel (hC_ne0 j) (hC_lt_top j).ne, one_mul]
    rw [hEq]
    exact Measure.restrict_le_self
  have hprod_pos : (0 : ℝ≥0∞) < ∏ j : Fin (m + 1), μ (C j) :=
    pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => hC_ne0 j)
  have hlint_mu_pos :
      0 < ∫⁻ t, ENNReal.ofReal (pathWeight D.W (ω 0) (ω (Fin.last r)) t) ∂
        (Measure.pi fun _ : Fin (m + 1) => μ) := by
    calc
      0 < (∏ j : Fin (m + 1), μ (C j)) *
            ∫⁻ t, ENNReal.ofReal (pathWeight D.W (ω 0) (ω (Fin.last r)) t) ∂P :=
        ENNReal.mul_pos hprod_pos.ne' hlint_P_pos.ne'
      _ = ∫⁻ t, ENNReal.ofReal (pathWeight D.W (ω 0) (ω (Fin.last r)) t) ∂
            ((∏ j : Fin (m + 1), μ (C j)) • P) := by
        rw [lintegral_smul_measure]; rfl
      _ ≤ ∫⁻ t, ENNReal.ofReal (pathWeight D.W (ω 0) (ω (Fin.last r)) t) ∂
            (Measure.pi fun _ : Fin (m + 1) => μ) :=
        lintegral_mono' hP_le le_rfl
  -- Yet by `iterW_eq_pi_integral` and `hzero`, that integral equals `0`!
  have hpw_nn : ∀ t : Fin (m + 1) → SpecSpace, 0 ≤ pathWeight D.W (ω 0) (ω (Fin.last r)) t := fun t =>
    mul_nonneg (mul_nonneg (D.W_nonneg _) (Finset.prod_nonneg fun _ _ => D.W_nonneg _)) (D.W_nonneg _)
  have hpw_le1 : ∀ t : Fin (m + 1) → SpecSpace, pathWeight D.W (ω 0) (ω (Fin.last r)) t ≤ 1 := fun t => by
    have hprod_nn : 0 ≤ ∏ i : Fin m, D.W (t i.castSucc, t i.succ) :=
      Finset.prod_nonneg fun _ _ => D.W_nonneg _
    have hprod_le : (∏ i : Fin m, D.W (t i.castSucc, t i.succ)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => D.W_nonneg _) (fun _ _ => D.W_le_one _)
    have h1 : D.W (ω 0, t 0) * (∏ i : Fin m, D.W (t i.castSucc, t i.succ)) ≤ 1 := by
      nlinarith [D.W_nonneg (ω 0, t 0), D.W_le_one (ω 0, t 0)]
    unfold pathWeight
    nlinarith [D.W_nonneg (t (Fin.last m), ω (Fin.last r)),
      D.W_le_one (t (Fin.last m), ω (Fin.last r)), mul_nonneg (D.W_nonneg (ω 0, t 0)) hprod_nn]
  have hpw_int : Integrable (pathWeight D.W (ω 0) (ω (Fin.last r)))
      (Measure.pi fun _ : Fin (m + 1) => μ) :=
    (MemLp.of_bound (measurable_pathWeight D.W_meas _ _ m).aestronglyMeasurable 1
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hpw_nn t)]; exact hpw_le1 t)).integrable le_rfl
  have hlint_zero :
      ∫⁻ t, ENNReal.ofReal (pathWeight D.W (ω 0) (ω (Fin.last r)) t) ∂
        (Measure.pi fun _ : Fin (m + 1) => μ) = 0 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hpw_int (Eventually.of_forall hpw_nn),
      ← iterW_eq_pi_integral μ D.W_meas D.W_nonneg D.W_le_one m (ω 0) (ω (Fin.last r)),
      hm_eq, hzero, ENNReal.ofReal_zero]
  exact hlint_mu_pos.ne' hlint_zero

end DyadicMartingale

/-! ## 2. Scarce walks lemma (`CLEANING.md` §1) -/

/-- **Scarce Walks Lemma** (`CLEANING.md` §1, proved via spectral coordinates, weak compactness,
and martingale convergence WITHOUT Szemerédi's regularity lemma):
for every fixed `r ≥ 3` and `ε > 0`, there exist `η > 0` and `n₀` such that any collection of
pairwise edge-disjoint `η`-scarce `r`-walks in an `n`-vertex graph (`n ≥ n₀`) has size `≤ ε n²`. -/
theorem scarce_walks_lemma (r : ℕ) (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (n₀ : ℕ), 0 < η ∧ ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin n))
      (W : Finset (Fin (r + 1) → Fin n)),
      (∀ w ∈ W, IsWalkOfLen G r w ∧
        (walkCount G r (w 0) (w (Fin.last r)) : ℝ) ≤ η * (n : ℝ) ^ (r - 1)) →
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → Disjoint (walkEdgeFinset w₁) (walkEdgeFinset w₂)) →
      (W.card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  by_contra hno
  push Not at hno
  have hcex : ∀ k : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (W : Finset (Fin (r + 1) → Fin n)),
      k + 1 ≤ n ∧
      (∀ w ∈ W, IsWalkOfLen G r w ∧
        (walkCount G r (w 0) (w (Fin.last r)) : ℝ) ≤ ((1 : ℝ) / ((k : ℝ) + 1)) * (n : ℝ) ^ (r - 1)) ∧
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → Disjoint (walkEdgeFinset w₁) (walkEdgeFinset w₂)) ∧
      ε * (n : ℝ) ^ 2 < (W.card : ℝ) := by
    intro k
    obtain ⟨n, hn, G, W, hW1, hW2, hcard⟩ :=
      hno (1 / ((k : ℝ) + 1)) (k + 1) (by positivity)
    exact ⟨n, G, W, hn, hW1, hW2, hcard⟩
  choose n G Wfin hn_ge hwalks hdisj hcard using hcex
  have hn_pos : ∀ k, 0 < n k := fun k => lt_of_lt_of_le (Nat.succ_pos k) (hn_ge k)
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono hn_ge (tendsto_add_atTop_nat 1)
  have hη_top : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨D⟩ := exists_spectral_limit_data hr hε n hn_pos hn_top
    (fun k => 1 / ((k : ℝ) + 1)) hη_top G Wfin hwalks hdisj hcard
  exact spectralLimitData_false hr D

/-! ## 3. Walk-to-simple-7-cycle cleaning (`CLEANING.md` §2) -/

section WalkToCycle

/-- Counting walks of length `r` from `u` to `v` that either visit `Forb` internally or repeat a
vertex: for `u ≠ v`, `r ≥ 2`, there are at most `((r - 1) * Forb.card + (r + 1) * (r + 1)) * n^(r - 2)`
such bad walks. -/
lemma card_bad_walks_le {n r : ℕ} (hr : 2 ≤ r) (u v : Fin n) (huv : u ≠ v)
    (Forb : Finset (Fin n)) :
    (Finset.univ.filter (fun w : Fin (r + 1) → Fin n =>
      w 0 = u ∧ w (Fin.last r) = v ∧
      ¬ (Function.Injective w ∧ ∀ i : Fin (r + 1), i ≠ 0 → i ≠ Fin.last r → w i ∉ Forb))).card ≤
      ((r - 1) * Forb.card + (r + 1) * (r + 1)) * n ^ (r - 2) := by
  let AllUV : Finset (Fin (r + 1) → Fin n) :=
    Finset.univ.filter (fun w => w 0 = u ∧ w (Fin.last r) = v)
  -- Helper: walks in `AllUV` with one fixed internal coordinate `i` having a prescribed value `x`
  -- (or equal to another coordinate `j ≠ i`) have cardinality `≤ n^(r - 2)`.
  have hfix_val : ∀ (i : Fin (r + 1)), i ≠ 0 → i ≠ Fin.last r → ∀ x : Fin n,
      (AllUV.filter (fun w => w i = x)).card ≤ n ^ (r - 2) := by
    intro i hi0 hil x
    let free : Finset (Fin (r + 1)) := Finset.univ \ {0, Fin.last r, i}
    have hfree_card : free.card = r - 2 := by
      have hsub : ({0, Fin.last r, i} : Finset (Fin (r + 1))) ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
      have h0l : (0 : Fin (r + 1)) ≠ Fin.last r := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have h3 : ({0, Fin.last r, i} : Finset (Fin (r + 1))).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hil.symm]
        · simp [h0l, hi0.symm]
      omega
    let restrictFn : (Fin (r + 1) → Fin n) → (free → Fin n) := fun w k => w k.1
    have hinj : Set.InjOn restrictFn ((AllUV.filter (fun w => w i = x)) : Set _) := by
      intro w₁ h1 w₂ h2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, AllUV, Finset.mem_univ, true_and] at h1 h2
      funext k
      by_cases hk0 : k = 0
      · subst hk0; exact h1.1.1.trans h2.1.1.symm
      · by_cases hkl : k = Fin.last r
        · subst hkl; exact h1.1.2.trans h2.1.2.symm
        · by_cases hki : k = i
          · subst hki; exact h1.2.trans h2.2.symm
          · have hkfree : k ∈ free := by
              simp [free, hk0, hkl, hki]
            exact congrFun heq ⟨k, hkfree⟩
    calc
      (AllUV.filter (fun w => w i = x)).card
          = ((AllUV.filter (fun w => w i = x)).image restrictFn).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (free → Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n ^ free.card := by simp [Fintype.card_fin]
      _ = n ^ (r - 2) := by rw [hfree_card]
  have hfix_eq : ∀ (i j : Fin (r + 1)), i ≠ j →
      (AllUV.filter (fun w => w i = w j)).card ≤ n ^ (r - 2) := by
    intro i j hij
    -- If `{i, j} = {0, Fin.last r}`, no walk in `AllUV` satisfies `w i = w j` since `u ≠ v`.
    by_cases h_ends : (i = 0 ∧ j = Fin.last r) ∨ (i = Fin.last r ∧ j = 0)
    · have hemp : AllUV.filter (fun w => w i = w j) = ∅ := by
        ext w
        simp only [Finset.mem_filter, AllUV, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨h0, hl⟩, heq⟩
        rcases h_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv (h0.symm.trans (heq.trans hl))
        · exact huv (h0.symm.trans (heq.symm.trans hl))
      simp [hemp]
    · -- At least one of `i, j` is internal (not `0` and not `Fin.last r`); wlog call it `a`, the other `b`.
      have hex_int : ∃ a b : Fin (r + 1), a ≠ 0 ∧ a ≠ Fin.last r ∧ a ≠ b ∧
          (AllUV.filter (fun w => w i = w j)) ⊆ (AllUV.filter (fun w => w a = w b)) := by
        by_cases hi : i ≠ 0 ∧ i ≠ Fin.last r
        · exact ⟨i, j, hi.1, hi.2, hij, subset_rfl⟩
        · have hj : j ≠ 0 ∧ j ≠ Fin.last r := by
            push Not at hi h_ends
            constructor
            · intro hj0; subst hj0
              by_cases hi0 : i = 0
              · exact hij hi0
              · exact h_ends.2 (hi hi0) rfl
            · intro hjl; subst hjl
              by_cases hi0 : i = 0
              · exact h_ends.1 hi0 rfl
              · exact hij (hi hi0)
          refine ⟨j, i, hj.1, hj.2, hij.symm, fun w hw => ?_⟩
          simp only [Finset.mem_filter] at hw ⊢
          exact ⟨hw.1, hw.2.symm⟩
      obtain ⟨a, b, ha0, hal, hab, hsub_ab⟩ := hex_int
      refine (Finset.card_le_card hsub_ab).trans ?_
      let free : Finset (Fin (r + 1)) := Finset.univ \ {0, Fin.last r, a}
      have hfree_card : free.card = r - 2 := by
        have hsub : ({0, Fin.last r, a} : Finset (Fin (r + 1))) ⊆ Finset.univ := Finset.subset_univ _
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
        have h0l : (0 : Fin (r + 1)) ≠ Fin.last r := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have h3 : ({0, Fin.last r, a} : Finset (Fin (r + 1))).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hal.symm]
          · simp [h0l, ha0.symm]
        omega
      let restrictFn : (Fin (r + 1) → Fin n) → (free → Fin n) := fun w k => w k.1
      have hinj : Set.InjOn restrictFn ((AllUV.filter (fun w => w a = w b)) : Set _) := by
        intro w₁ h1 w₂ h2 heq
        simp only [Finset.mem_coe, Finset.mem_filter, AllUV, Finset.mem_univ, true_and] at h1 h2
        have hb_eq : w₁ b = w₂ b := by
          by_cases hb0 : b = 0
          · subst hb0; exact h1.1.1.trans h2.1.1.symm
          · by_cases hbl : b = Fin.last r
            · subst hbl; exact h1.1.2.trans h2.1.2.symm
            · have hbfree : b ∈ free := by simp [free, hb0, hbl, hab.symm]
              exact congrFun heq ⟨b, hbfree⟩
        funext k
        by_cases hk0 : k = 0
        · subst hk0; exact h1.1.1.trans h2.1.1.symm
        · by_cases hkl : k = Fin.last r
          · subst hkl; exact h1.1.2.trans h2.1.2.symm
          · by_cases hka : k = a
            · subst hka; exact h1.2.trans (hb_eq.trans h2.2.symm)
            · have hkfree : k ∈ free := by simp [free, hk0, hkl, hka]
              exact congrFun heq ⟨k, hkfree⟩
      calc
        (AllUV.filter (fun w => w a = w b)).card
            = ((AllUV.filter (fun w => w a = w b)).image restrictFn).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (free → Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n ^ free.card := by simp [Fintype.card_fin]
        _ = n ^ (r - 2) := by rw [hfree_card]
  -- Cover all bad walks by the union over internal `(i, x ∈ Forb)` and pairs `(i ≠ j)`.
  let IntIdx : Finset (Fin (r + 1)) := Finset.univ \ {0, Fin.last r}
  have hInt_card : IntIdx.card = r - 1 := by
    have hsub : ({0, Fin.last r} : Finset (Fin (r + 1))) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
    have h0l : (0 : Fin (r + 1)) ≠ Fin.last r := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [Finset.card_pair h0l]
    omega
  let BadForb := (IntIdx ×ˢ Forb).biUnion fun p => AllUV.filter (fun w => w p.1 = p.2)
  let BadRep := (Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => p.1 ≠ p.2)).biUnion
    fun p => AllUV.filter (fun w => w p.1 = w p.2)
  have hcov : Finset.univ.filter (fun w : Fin (r + 1) → Fin n =>
      w 0 = u ∧ w (Fin.last r) = v ∧
      ¬ (Function.Injective w ∧ ∀ i : Fin (r + 1), i ≠ 0 → i ≠ Fin.last r → w i ∉ Forb)) ⊆
      BadForb ∪ BadRep := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hwAll : w ∈ AllUV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1, hw.2.1⟩
    rw [Finset.mem_union]
    by_cases hinj : Function.Injective w
    · left
      have hnot : ¬ ∀ i : Fin (r + 1), i ≠ 0 → i ≠ Fin.last r → w i ∉ Forb :=
        fun h => hw.2.2 ⟨hinj, h⟩
      push Not at hnot
      obtain ⟨i, hi0, hil, hmem⟩ := hnot
      refine Finset.mem_biUnion.mpr ⟨(i, w i), ?_, Finset.mem_filter.mpr ⟨hwAll, rfl⟩⟩
      exact Finset.mem_product.mpr ⟨by simp [IntIdx, hi0, hil], hmem⟩
    · right
      unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨i, j, heq, hne⟩ := hinj
      refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
        Finset.mem_filter.mpr ⟨hwAll, heq⟩⟩
  have hcard1 : BadForb.card ≤ (r - 1) * Forb.card * n ^ (r - 2) := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ p ∈ IntIdx ×ˢ Forb, (AllUV.filter (fun w => w p.1 = p.2)).card
          ≤ ∑ _p ∈ IntIdx ×ˢ Forb, n ^ (r - 2) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp1 := (Finset.mem_product.mp hp).1
            simp only [IntIdx, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
              Finset.mem_singleton, true_and, not_or] at hp1
            exact hfix_val p.1 hp1.1 hp1.2 p.2
      _ = (IntIdx ×ˢ Forb).card * n ^ (r - 2) := by simp
      _ = (r - 1) * Forb.card * n ^ (r - 2) := by rw [Finset.card_product, hInt_card]
  have hcard2 : BadRep.card ≤ (r + 1) * (r + 1) * n ^ (r - 2) := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => p.1 ≠ p.2),
            (AllUV.filter (fun w => w p.1 = w p.2)).card
          ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => p.1 ≠ p.2),
              n ^ (r - 2) := by
            refine Finset.sum_le_sum fun p hp => hfix_eq p.1 p.2 (Finset.mem_filter.mp hp).2
      _ ≤ (Finset.univ : Finset (Fin (r + 1) × Fin (r + 1))).card * n ^ (r - 2) := by
            simp only [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
      _ = (r + 1) * (r + 1) * n ^ (r - 2) := by
            simp [Fintype.card_prod, Fintype.card_fin]
  calc
    (Finset.univ.filter (fun w : Fin (r + 1) → Fin n =>
        w 0 = u ∧ w (Fin.last r) = v ∧
        ¬ (Function.Injective w ∧ ∀ i : Fin (r + 1), i ≠ 0 → i ≠ Fin.last r → w i ∉ Forb))).card
        ≤ (BadForb ∪ BadRep).card := Finset.card_le_card hcov
    _ ≤ BadForb.card + BadRep.card := Finset.card_union_le _ _
    _ ≤ (r - 1) * Forb.card * n ^ (r - 2) + (r + 1) * (r + 1) * n ^ (r - 2) :=
        Nat.add_le_add hcard1 hcard2
    _ = ((r - 1) * Forb.card + (r + 1) * (r + 1)) * n ^ (r - 2) := by ring

/-- Replacing a high-multiplicity walk of length `r ∈ {3, 4, 5}` between distinct endpoints `u ≠ v`
by a simple `r`-path in `G` avoiding `Forb` (`Forb.card ≤ 3`, `u, v ∉ Forb`). -/
lemma exists_simple_path_of_walkCount_gt {n r : ℕ} (hr2 : 2 ≤ r) (hr5 : r ≤ 5)
    (G : SimpleGraph (Fin n)) {u v : Fin n} (huv : u ≠ v)
    (Forb : Finset (Fin n)) (hFcard : Forb.card ≤ 3) (huF : u ∉ Forb) (hvF : v ∉ Forb)
    (hcount : 48 * n ^ (r - 2) < walkCount G r u v) :
    ∃ p : Fin (r + 1) → Fin n, IsSimplePath G r u v p ∧ ∀ i : Fin (r + 1), p i ∉ Forb := by
  let Good := Finset.univ.filter (fun w : Fin (r + 1) → Fin n =>
    IsWalkOfLen G r w ∧ w 0 = u ∧ w (Fin.last r) = v)
  let Bad := Finset.univ.filter (fun w : Fin (r + 1) → Fin n =>
    w 0 = u ∧ w (Fin.last r) = v ∧
    ¬ (Function.Injective w ∧ ∀ i : Fin (r + 1), i ≠ 0 → i ≠ Fin.last r → w i ∉ Forb))
  have hbad_le : Bad.card ≤ 48 * n ^ (r - 2) := by
    refine (card_bad_walks_le hr2 u v huv Forb).trans ?_
    refine Nat.mul_le_mul_right _ ?_
    have h1 : (r - 1) * Forb.card ≤ 4 * 3 := Nat.mul_le_mul (by omega) hFcard
    have h2 : (r + 1) * (r + 1) ≤ 6 * 6 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hne : (Good \ Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Good ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    have hGood_card : Good.card = walkCount G r u v := by
      unfold walkCount; congr 1; ext w; simp [Good]
    rw [hGood_card] at hle
    omega
  obtain ⟨p, hp⟩ := hne
  rw [Finset.mem_sdiff] at hp
  simp only [Good, Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hgood : Function.Injective p ∧ ∀ i : Fin (r + 1), i ≠ 0 → i ≠ Fin.last r → p i ∉ Forb := by
    by_contra hnot
    exact hp.2 ⟨hp.1.2.1, hp.1.2.2, hnot⟩
  refine ⟨p, ⟨hgood.1, hp.1.2.1, hp.1.2.2, hp.1.1⟩, fun i => ?_⟩
  by_cases hi0 : i = 0
  · subst hi0; rwa [hp.1.2.1]
  · by_cases hil : i = Fin.last r
    · subst hil; rwa [hp.1.2.2]
    · exact hgood.2 i hi0 hil

private lemma mem_walkEdgeFinset_iff {V : Type*} {r : ℕ} {w : Fin (r + 1) → V} {e : Sym2 V} :
    e ∈ walkEdgeFinset w ↔ ∃ i : Fin r, s(w i.castSucc, w i.succ) = e := by
  unfold walkEdgeFinset
  rw [Finset.mem_image]
  simp

private lemma card_walkEdgeFinset_le {V : Type*} {r : ℕ} (w : Fin (r + 1) → V) :
    (walkEdgeFinset w).card ≤ r := by
  unfold walkEdgeFinset
  exact Finset.card_image_le.trans (by simp)

/-- Maximal pairwise edge-disjoint collection of scarce `r`-walks (`r ≥ 1`). -/
lemma exists_maximal_edge_disjoint_scarce {n r : ℕ} (hr : 1 ≤ r) (G : SimpleGraph (Fin n)) (η : ℝ) :
    ∃ W : Finset (Fin (r + 1) → Fin n),
      (∀ w ∈ W, IsWalkOfLen G r w ∧
        (walkCount G r (w 0) (w (Fin.last r)) : ℝ) ≤ η * (n : ℝ) ^ (r - 1)) ∧
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → Disjoint (walkEdgeFinset w₁) (walkEdgeFinset w₂)) ∧
      ∀ w : Fin (r + 1) → Fin n, IsWalkOfLen G r w →
        (walkCount G r (w 0) (w (Fin.last r)) : ℝ) ≤ η * (n : ℝ) ^ (r - 1) →
        ∃ w' ∈ W, ¬ Disjoint (walkEdgeFinset w) (walkEdgeFinset w') := by
  let Valid : Finset (Finset (Fin (r + 1) → Fin n)) :=
    Finset.univ.filter fun W =>
      (∀ w ∈ W, IsWalkOfLen G r w ∧
        (walkCount G r (w 0) (w (Fin.last r)) : ℝ) ≤ η * (n : ℝ) ^ (r - 1)) ∧
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → Disjoint (walkEdgeFinset w₁) (walkEdgeFinset w₂))
  have hne : Valid.Nonempty := ⟨∅, by simp [Valid]⟩
  obtain ⟨W, hWmem, hWmax⟩ := Finset.exists_max_image Valid Finset.card hne
  have hWspec := (Finset.mem_filter.mp hWmem).2
  refine ⟨W, hWspec.1, hWspec.2, fun w hw hsc => ?_⟩
  by_contra hdisj_all
  push Not at hdisj_all
  by_cases hwW : w ∈ W
  · have hself := hdisj_all w hwW
    let i0 : Fin r := ⟨0, hr⟩
    have hm : s(w i0.castSucc, w i0.succ) ∈ walkEdgeFinset w :=
      mem_walkEdgeFinset_iff.mpr ⟨i0, rfl⟩
    exact Finset.disjoint_left.mp hself hm hm
  · have hins : insert w W ∈ Valid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro w' hw'
        rcases Finset.mem_insert.mp hw' with rfl | hw'W
        · exact ⟨hw, hsc⟩
        · exact hWspec.1 w' hw'W
      · intro w₁ h1 w₂ h2 hne12
        rcases Finset.mem_insert.mp h1 with rfl | h1W <;>
        rcases Finset.mem_insert.mp h2 with rfl | h2W
        · exact absurd rfl hne12
        · exact hdisj_all w₂ h2W
        · exact (hdisj_all w₁ h1W).symm
        · exact hWspec.2 w₁ h1W w₂ h2W hne12
    have hle := hWmax (insert w W) hins
    rw [Finset.card_insert_of_notMem hwW] at hle
    omega

/-- Helper: cyclic rotation of a closed 7-walk in `H` to place `e₁` at step `0` and `e₂` at step
`d ∈ {1, 2, 3}` (possibly swapping `e₁` and `e₂`). -/
lemma onClosedSevenWalk_normalize {V : Type*} {H : SimpleGraph V} {e₁ e₂ : Sym2 V}
    (hne : e₁ ≠ e₂) (hwalk : OnClosedSevenWalk H e₁ e₂) :
    ∃ (w : Fin 7 → V) (d : Fin 7),
      (∀ i : Fin 7, H.Adj (w i) (w ⟨(i.val + 1) % 7, Nat.mod_lt _ (by omega)⟩)) ∧
      (d.val = 1 ∨ d.val = 2 ∨ d.val = 3) ∧
      ((s(w 0, w 1) = e₁ ∧ s(w d, w ⟨(d.val + 1) % 7, Nat.mod_lt _ (by omega)⟩) = e₂) ∨
       (s(w 0, w 1) = e₂ ∧ s(w d, w ⟨(d.val + 1) % 7, Nat.mod_lt _ (by omega)⟩) = e₁)) := by
  rcases hwalk with ⟨w, hadj, ⟨i, hi⟩, ⟨j, hj⟩⟩
  have hij : i ≠ j := by rintro rfl; exact hne (hi.symm.trans hj)
  let rot : Fin 7 → (Fin 7 → V) := fun s k => w ⟨(s.val + k.val) % 7, Nat.mod_lt _ (by omega)⟩
  have hrot_adj : ∀ s k : Fin 7,
      H.Adj (rot s k) (rot s ⟨(k.val + 1) % 7, Nat.mod_lt _ (by omega)⟩) := by
    intro s k
    have hmod : (s.val + (k.val + 1) % 7) % 7 = ((s.val + k.val) % 7 + 1) % 7 := by omega
    have h1 : rot s ⟨(k.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ =
        w ⟨((s.val + k.val) % 7 + 1) % 7, Nat.mod_lt _ (by omega)⟩ := by
      simp only [rot, hmod]
    rw [h1]
    exact hadj ⟨(s.val + k.val) % 7, Nat.mod_lt _ (by omega)⟩
  let d1 : ℕ := (j.val + 7 - i.val) % 7
  have hd1_pos : 0 < d1 := by
    have : i.val ≠ j.val := fun h => hij (Fin.ext h)
    omega
  have hd1_lt : d1 < 7 := Nat.mod_lt _ (by omega)
  by_cases hle3 : d1 ≤ 3
  · have hd1_range : d1 = 1 ∨ d1 = 2 ∨ d1 = 3 :=
      (show ∀ m : ℕ, 0 < m → m ≤ 3 → m = 1 ∨ m = 2 ∨ m = 3 by omega) d1 hd1_pos hle3
    refine ⟨rot i, ⟨d1, hd1_lt⟩, hrot_adj i, hd1_range, Or.inl ⟨?_, ?_⟩⟩
    · have h0 : rot i 0 = w i :=
        congrArg w (Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt]))
      have h1 : rot i 1 = w ⟨(i.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ :=
        congrArg w (Fin.ext (by simp))
      rw [h0, h1]; exact hi
    · have hid : (i.val + d1) % 7 = j.val := by omega
      have h0 : rot i ⟨d1, hd1_lt⟩ = w j := congrArg w (Fin.ext hid)
      have h1 : rot i ⟨(d1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ =
          w ⟨(j.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ :=
        congrArg w (Fin.ext (by dsimp; omega))
      rw [h0, h1]; exact hj
  · let d2 : ℕ := (i.val + 7 - j.val) % 7
    have hd2_range : d2 = 1 ∨ d2 = 2 ∨ d2 = 3 := by omega
    have hd2_lt : d2 < 7 := Nat.mod_lt _ (by omega)
    refine ⟨rot j, ⟨d2, hd2_lt⟩, hrot_adj j, hd2_range, Or.inr ⟨?_, ?_⟩⟩
    · have h0 : rot j 0 = w j :=
        congrArg w (Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt]))
      have h1 : rot j 1 = w ⟨(j.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ :=
        congrArg w (Fin.ext (by simp))
      rw [h0, h1]; exact hj
    · have hjd : (j.val + d2) % 7 = i.val := by omega
      have h0 : rot j ⟨d2, hd2_lt⟩ = w i := congrArg w (Fin.ext hjd)
      have h1 : rot j ⟨(d2 + 1) % 7, Nat.mod_lt _ (by omega)⟩ =
          w ⟨(i.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ :=
        congrArg w (Fin.ext (by dsimp; omega))
      rw [h0, h1]; exact hi

/-- Walk-to-simple-7-cycle conversion (`CLEANING.md` §2): if `H ≤ G` and every walk of length
`r ∈ {3, 4, 5}` in `H` with distinct endpoints can be replaced by a simple `r`-path in `G` avoiding
any forbidden set of size `≤ 3`, then any two distinct edges on a closed 7-walk in `H` are
7-compatible in `G`. -/
lemma compatible_of_onClosedSevenWalk_and_replace {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hHG : H ≤ G)
    (hrep : ∀ r : ℕ, 3 ≤ r → r ≤ 5 → ∀ (w : Fin (r + 1) → Fin n),
      IsWalkOfLen H r w → w 0 ≠ w (Fin.last r) →
      ∀ (Forb : Finset (Fin n)), Forb.card ≤ 3 → w 0 ∉ Forb → w (Fin.last r) ∉ Forb →
      ∃ p : Fin (r + 1) → Fin n, IsSimplePath G r (w 0) (w (Fin.last r)) p ∧ ∀ i, p i ∉ Forb)
    {e₁ e₂ : Sym2 (Fin n)} (hne : e₁ ≠ e₂) (hwalk : OnClosedSevenWalk H e₁ e₂) :
    Compatible G 7 e₁ e₂ := by
  -- Helper 1: adjacent edges `s(u, v), s(v, w)` with a 5-walk in `H` from `w` to `u`.
  have h_adj5 : ∀ {u v w x₁ x₂ x₃ x₄ : Fin n},
      H.Adj u v → H.Adj v w → u ≠ w →
      H.Adj w x₁ → H.Adj x₁ x₂ → H.Adj x₂ x₃ → H.Adj x₃ x₄ → H.Adj x₄ u →
      Compatible G 7 s(u, v) s(v, w) := by
    intro u v w x₁ x₂ x₃ x₄ huv hvw huw h1 h2 h3 h4 h5
    let q : Fin 6 → Fin n := ![w, x₁, x₂, x₃, x₄, u]
    have hq : IsWalkOfLen H 5 q := by
      intro i; fin_cases i
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
    obtain ⟨p, hp, hpv⟩ := hrep 5 (by omega) (by omega) q hq huw.symm {v} (by simp)
      (by simp [q, hvw.ne.symm]) (by simp [q, huv.ne])
    exact compatible_of_adjacent_edges_path (by omega) (hHG huv) (hHG hvw) huw hp
      (fun j => by simpa using hpv j)
  -- Helper 2: disjoint edges `s(a, b), s(c, d)` with `H.Adj b c` and a 4-walk from `d` to `a`.
  have h_disj14 : ∀ {a b c d x₁ x₂ x₃ : Fin n},
      H.Adj a b → H.Adj b c → H.Adj c d →
      a ≠ c → a ≠ d → b ≠ d →
      H.Adj d x₁ → H.Adj x₁ x₂ → H.Adj x₂ x₃ → H.Adj x₃ a →
      Compatible G 7 s(a, b) s(c, d) := by
    intro a b c d x₁ x₂ x₃ hab hbc hcd hac had hbd h1 h2 h3 h4
    let q : Fin 5 → Fin n := ![d, x₁, x₂, x₃, a]
    have hq : IsWalkOfLen H 4 q := by
      intro i; fin_cases i
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    have hFcard : ({b, c} : Finset (Fin n)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by simp)
    obtain ⟨p₂, hp₂, hp₂F⟩ := hrep 4 (by omega) (by omega) q hq had.symm {b, c} hFcard
      (by simp [q, hbd.symm, hcd.ne.symm]) (by simp [q, hab.ne, hac])
    let p₁ : Fin 2 → Fin n := ![b, c]
    have hp₁ : IsSimplePath G 1 b c p₁ := by
      refine ⟨?_, rfl, rfl, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp [p₁] at hij ⊢
        · exact absurd hij hbc.ne
        · exact absurd hij.symm hbc.ne
      · intro i; fin_cases i; exact hHG hbc
    refine compatible_of_disjoint_edges_paths (L₁ := 1) (L₂ := 4) (ℓ := 7)
      (by omega) (by omega) (by omega) (hHG hab) (hHG hcd) hac hp₁ ?_ hp₂ ?_ ?_
    · intro i; fin_cases i
      · exact hab.ne.symm
      · exact hac.symm
    · intro j; have h := hp₂F j; simp at h; exact h.2
    · intro i j; have h := hp₂F j; simp at h
      fin_cases i
      · exact Ne.symm h.1
      · exact Ne.symm h.2
  -- Helper 3: disjoint edges `s(a, b), s(c, d)` with 2-path `b - x - c` and 3-walk from `d` to `a`.
  have h_disj23 : ∀ {a b x c d y₁ y₂ : Fin n},
      H.Adj a b → H.Adj b x → H.Adj x c → H.Adj c d →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d → x ≠ a → x ≠ d →
      H.Adj d y₁ → H.Adj y₁ y₂ → H.Adj y₂ a →
      Compatible G 7 s(a, b) s(c, d) := by
    intro a b x c d y₁ y₂ hab hbx hxc hcd hac had hbc hbd hxa hxd h1 h2 h3
    let q : Fin 4 → Fin n := ![d, y₁, y₂, a]
    have hq : IsWalkOfLen H 3 q := by
      intro i; fin_cases i
      · exact h1
      · exact h2
      · exact h3
    have hFcard : ({b, x, c} : Finset (Fin n)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) 1)
    obtain ⟨p₂, hp₂, hp₂F⟩ := hrep 3 (by omega) (by omega) q hq had.symm {b, x, c} hFcard
      (by simp [q, hbd.symm, hxd.symm, hcd.ne.symm]) (by simp [q, hab.ne, hxa.symm, hac])
    let p₁ : Fin 3 → Fin n := ![b, x, c]
    have hp₁ : IsSimplePath G 2 b c p₁ := by
      refine ⟨?_, rfl, rfl, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp [p₁] at hij ⊢
        · exact absurd hij hbx.ne
        · exact absurd hij hbc
        · exact absurd hij.symm hbx.ne
        · exact absurd hij hxc.ne
        · exact absurd hij.symm hbc
        · exact absurd hij.symm hxc.ne
      · intro i; fin_cases i
        · exact hHG hbx
        · exact hHG hxc
    refine compatible_of_disjoint_edges_paths (L₁ := 2) (L₂ := 3) (ℓ := 7)
      (by omega) (by omega) (by omega) (hHG hab) (hHG hcd) hac hp₁ ?_ hp₂ ?_ ?_
    · intro i; fin_cases i
      · exact hab.ne.symm
      · exact hxa
      · exact hac.symm
    · intro j; have h := hp₂F j; simp at h; exact h.2.2
    · intro i j; have h := hp₂F j; simp at h
      fin_cases i
      · exact Ne.symm h.1
      · exact Ne.symm h.2.1
      · exact Ne.symm h.2.2
  -- Normalize the closed 7-walk so `e₁` is at `0` and `e₂` is at `d ∈ {1, 2, 3}` (up to symmetry).
  obtain ⟨w, d, hadj, hd_cases, hmarks⟩ := onClosedSevenWalk_normalize hne hwalk
  -- Reduce to `s(w 0, w 1) = e₁` and `s(w d, w (d+1)) = e₂` using `Compatible.symm`.
  suffices hmain : ∀ (u₁ u₂ : Sym2 (Fin n)), u₁ ≠ u₂ →
      s(w 0, w 1) = u₁ → s(w d, w ⟨(d.val + 1) % 7, Nat.mod_lt _ (by omega)⟩) = u₂ →
      Compatible G 7 u₁ u₂ by
    rcases hmarks with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hmain e₁ e₂ hne h1 h2
    · exact (hmain e₂ e₁ hne.symm h1 h2).symm
  intro u₁ u₂ hu_ne hu₁ hu₂
  rw [← hu₁, ← hu₂] at hu_ne ⊢
  have ha01 : H.Adj (w 0) (w 1) := hadj 0
  have ha12 : H.Adj (w 1) (w 2) := hadj 1
  have ha23 : H.Adj (w 2) (w 3) := hadj 2
  have ha34 : H.Adj (w 3) (w 4) := hadj 3
  have ha45 : H.Adj (w 4) (w 5) := hadj 4
  have ha56 : H.Adj (w 5) (w 6) := hadj 5
  have ha60 : H.Adj (w 6) (w 0) := hadj 6
  rcases hd_cases with hd1 | hd2 | hd3
  · -- `d = 1`: adjacent edges `s(w 0, w 1)` and `s(w 1, w 2)`.
    have hd_eq : d = 1 := Fin.ext hd1
    subst hd_eq
    have h02 : w 0 ≠ w 2 := by
      intro h; apply hu_ne; rw [h]; exact Sym2.eq_swap
    exact h_adj5 ha01 ha12 h02 ha23 ha34 ha45 ha56 ha60
  · -- `d = 2`: `s(w 0, w 1)` and `s(w 2, w 3)`.
    have hd_eq : d = 2 := Fin.ext hd2
    subst hd_eq
    change Compatible G 7 s(w 0, w 1) s(w 2, w 3)
    change s(w 0, w 1) ≠ s(w 2, w 3) at hu_ne
    by_cases h02 : w 0 = w 2
    · -- `w 0 = w 2`: adjacent `s(w 1, w 0)` and `s(w 0, w 3)`.
      have h13 : w 1 ≠ w 3 := fun h => hu_ne (by rw [h02, h])
      rw [Sym2.eq_swap (a := w 0) (b := w 1), ← h02]
      exact h_adj5 ha01.symm (h02 ▸ ha23) h13 ha34 ha45 ha56 ha60 ha01
    · by_cases h13 : w 1 = w 3
      · -- `w 1 = w 3`: adjacent `s(w 0, w 1)` and `s(w 1, w 2)`.
        rw [Sym2.eq_swap (a := w 2) (b := w 3), ← h13]
        exact h_adj5 ha01 (h13 ▸ ha23.symm) h02 ha23 ha34 ha45 ha56 ha60
      · by_cases h03 : w 0 = w 3
        · -- `w 0 = w 3`: adjacent `s(w 1, w 0)` and `s(w 0, w 2)`.
          rw [Sym2.eq_swap (a := w 0) (b := w 1), Sym2.eq_swap (a := w 2) (b := w 3), ← h03]
          exact h_adj5 ha01.symm (h03 ▸ ha23.symm) ha12.ne ha12.symm ha01.symm ha01 ha01.symm ha01
        · exact h_disj14 ha01 ha12 ha23 h02 h03 h13 ha34 ha45 ha56 ha60
  · -- `d = 3`: `s(w 0, w 1)` and `s(w 3, w 4)`.
    have hd_eq : d = 3 := Fin.ext hd3
    subst hd_eq
    change Compatible G 7 s(w 0, w 1) s(w 3, w 4)
    change s(w 0, w 1) ≠ s(w 3, w 4) at hu_ne
    by_cases h13 : w 1 = w 3
    · -- `w 1 = w 3`: adjacent `s(w 0, w 1)` and `s(w 1, w 4)`.
      have h04 : w 0 ≠ w 4 := fun h => hu_ne (by rw [h, h13]; exact Sym2.eq_swap)
      rw [← h13]
      exact h_adj5 ha01 (h13 ▸ ha34) h04 ha45 ha56 ha60 ha01 ha01.symm
    · by_cases h04 : w 0 = w 4
      · -- `w 0 = w 4`: adjacent `s(w 1, w 0)` and `s(w 0, w 3)`.
        rw [Sym2.eq_swap (a := w 0) (b := w 1), Sym2.eq_swap (a := w 3) (b := w 4), ← h04]
        exact h_adj5 ha01.symm (h04 ▸ ha34.symm) h13 ha34 ha45 ha56 ha60 ha01
      · by_cases h03 : w 0 = w 3
        · -- `w 0 = w 3`: adjacent `s(w 1, w 0)` and `s(w 0, w 4)`.
          have h14 : w 1 ≠ w 4 := fun h => hu_ne (by rw [h03, h])
          rw [Sym2.eq_swap (a := w 0) (b := w 1), ← h03]
          exact h_adj5 ha01.symm (h03 ▸ ha34) h14 ha34.symm ha23.symm ha12.symm ha01.symm ha01
        · by_cases h14 : w 1 = w 4
          · -- `w 1 = w 4`: adjacent `s(w 0, w 1)` and `s(w 1, w 3)`.
            rw [Sym2.eq_swap (a := w 3) (b := w 4), ← h14]
            exact h_adj5 ha01 (h14 ▸ ha34.symm) h03 ha23.symm ha12.symm ha01.symm ha01 ha01.symm
          · -- Disjoint marks `s(w 0, w 1)` and `s(w 3, w 4)`, middle vertex `x = w 2`.
            by_cases h20 : w 2 = w 0
            · -- `x = w 0`: retain `w 1 - w 0 - w 3 - w 4` and replace 4-walk `w 4 - w 5 - w 6 - w 0 - w 1`.
              rw [Sym2.eq_swap (a := w 0) (b := w 1)]
              exact h_disj14 ha01.symm (h20 ▸ ha23) ha34 h13 h14 h04 ha45 ha56 ha60 ha01
            · by_cases h24 : w 2 = w 4
              · -- `x = w 4`: retain `w 0 - w 1 - w 4 - w 3` and replace 4-walk `w 3 - w 4 - w 5 - w 6 - w 0`.
                rw [Sym2.eq_swap (a := w 3) (b := w 4)]
                exact h_disj14 ha01 (h24 ▸ ha12) ha34.symm h04 h03 h13 ha34 ha45 ha56 ha60
              · -- `x = w 2` is fresh: retain `w 0 - w 1 - w 2 - w 3 - w 4` and replace 3-walk `w 4 - w 5 - w 6 - w 0`.
                exact h_disj23 ha01 ha12 ha23 ha34 h03 h04 h13 h14 h20 h24 ha45 ha56 ha60

end WalkToCycle

/-- **Walk-to-Simple-7-Cycle Cleaning Theorem** (`CLEANING.md` §§1–2, Question 5):
proved via spectral coordinates, weak compactness, and martingale convergence WITHOUT Szemerédi's
regularity lemma. -/
theorem walk_to_cycle_cleaning : WalkToCycleCleaningProp := by
  intro ε hε
  obtain ⟨η₃, n₃, hη₃, hsc₃⟩ := scarce_walks_lemma 3 (by omega) (by positivity : (0 : ℝ) < ε / 9)
  obtain ⟨η₄, n₄, hη₄, hsc₄⟩ := scarce_walks_lemma 4 (by omega) (by positivity : (0 : ℝ) < ε / 12)
  obtain ⟨η₅, n₅, hη₅, hsc₅⟩ := scarce_walks_lemma 5 (by omega) (by positivity : (0 : ℝ) < ε / 15)
  let η : ℝ := min η₃ (min η₄ η₅)
  have hη : 0 < η := lt_min hη₃ (lt_min hη₄ hη₅)
  have hη_le3 : η ≤ η₃ := min_le_left _ _
  have hη_le4 : η ≤ η₄ := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le5 : η ≤ η₅ := (min_le_right _ _).trans (min_le_right _ _)
  let n₀ : ℕ := max (max n₃ (max n₄ n₅)) (Nat.ceil (48 / η) + 1)
  refine ⟨n₀, fun n hn G => ?_⟩
  have hn3 : n₃ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn4 : n₄ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hn)
  have hn5 : n₅ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hn)
  have hn_big : (48 : ℝ) < η * (n : ℝ) := by
    have h1 : (Nat.ceil (48 / η) + 1 : ℕ) ≤ n := (le_max_right _ _).trans hn
    have h2 : 48 / η < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (48 / η) < n))
    rw [mul_comm]
    exact (div_lt_iff₀ hη).mp h2
  obtain ⟨W₃, hW₃_sc, hW₃_disj, hW₃_max⟩ := exists_maximal_edge_disjoint_scarce (r := 3) (by omega) G η
  obtain ⟨W₄, hW₄_sc, hW₄_disj, hW₄_max⟩ := exists_maximal_edge_disjoint_scarce (r := 4) (by omega) G η
  obtain ⟨W₅, hW₅_sc, hW₅_disj, hW₅_max⟩ := exists_maximal_edge_disjoint_scarce (r := 5) (by omega) G η
  have hcard3 : (W₃.card : ℝ) ≤ (ε / 9) * (n : ℝ) ^ 2 :=
    hsc₃ n hn3 G W₃ (fun w hw => ⟨(hW₃_sc w hw).1, (hW₃_sc w hw).2.trans
      (mul_le_mul_of_nonneg_right hη_le3 (by positivity))⟩) hW₃_disj
  have hcard4 : (W₄.card : ℝ) ≤ (ε / 12) * (n : ℝ) ^ 2 :=
    hsc₄ n hn4 G W₄ (fun w hw => ⟨(hW₄_sc w hw).1, (hW₄_sc w hw).2.trans
      (mul_le_mul_of_nonneg_right hη_le4 (by positivity))⟩) hW₄_disj
  have hcard5 : (W₅.card : ℝ) ≤ (ε / 15) * (n : ℝ) ^ 2 :=
    hsc₅ n hn5 G W₅ (fun w hw => ⟨(hW₅_sc w hw).1, (hW₅_sc w hw).2.trans
      (mul_le_mul_of_nonneg_right hη_le5 (by positivity))⟩) hW₅_disj
  let D₃ : Finset (Sym2 (Fin n)) := W₃.biUnion walkEdgeFinset
  let D₄ : Finset (Sym2 (Fin n)) := W₄.biUnion walkEdgeFinset
  let D₅ : Finset (Sym2 (Fin n)) := W₅.biUnion walkEdgeFinset
  let D : Finset (Sym2 (Fin n)) := D₃ ∪ D₄ ∪ D₅
  have hD_card : (D.card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    have hd3 : D₃.card ≤ 3 * W₃.card :=
      Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun w _ => card_walkEdgeFinset_le w).trans (by simp [mul_comm]))
    have hd4 : D₄.card ≤ 4 * W₄.card :=
      Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun w _ => card_walkEdgeFinset_le w).trans (by simp [mul_comm]))
    have hd5 : D₅.card ≤ 5 * W₅.card :=
      Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun w _ => card_walkEdgeFinset_le w).trans (by simp [mul_comm]))
    have hd_all : D.card ≤ D₃.card + D₄.card + D₅.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hd_real : (D.card : ℝ) ≤ 3 * (W₃.card : ℝ) + 4 * (W₄.card : ℝ) + 5 * (W₅.card : ℝ) := by
      exact_mod_cast (hd_all.trans (Nat.add_le_add (Nat.add_le_add hd3 hd4) hd5))
    linarith
  let H : SimpleGraph (Fin n) :=
    { Adj := fun u v => G.Adj u v ∧ s(u, v) ∉ D
      symm := ⟨fun _ _ ⟨hadj, hnot⟩ => ⟨hadj.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨hadj, _⟩ => hadj.ne rfl⟩ }
  have hHG : H ≤ G := fun _ _ h => h.1
  have hdiff_card : ∀ (inst : Fintype H.edgeSet),
      ((G.edgeFinset \ @SimpleGraph.edgeFinset _ H inst).card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    intro inst
    refine (Nat.cast_le.mpr (Finset.card_le_card fun e he => ?_)).trans hD_card
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, H, not_and, not_not] at he
        exact he.2 he.1
  have hrep : ∀ r : ℕ, 3 ≤ r → r ≤ 5 → ∀ (w : Fin (r + 1) → Fin n),
      IsWalkOfLen H r w → w 0 ≠ w (Fin.last r) →
      ∀ (Forb : Finset (Fin n)), Forb.card ≤ 3 → w 0 ∉ Forb → w (Fin.last r) ∉ Forb →
      ∃ p : Fin (r + 1) → Fin n, IsSimplePath G r (w 0) (w (Fin.last r)) p ∧ ∀ i, p i ∉ Forb := by
    intro r hr3 hr5 w hwH hne Forb hFcard huF hvF
    have hwG : IsWalkOfLen G r w := fun i => hHG (hwH i)
    have hdisjD : Disjoint (walkEdgeFinset w) D := by
      rw [Finset.disjoint_left]
      intro e he
      rcases mem_walkEdgeFinset_iff.mp he with ⟨i, rfl⟩
      exact (hwH i).2
    have hnot_scarce : η * (n : ℝ) ^ (r - 1) < (walkCount G r (w 0) (w (Fin.last r)) : ℝ) := by
      by_contra hle
      push Not at hle
      have hr_cases : r = 3 ∨ r = 4 ∨ r = 5 := by omega
      rcases hr_cases with rfl | rfl | rfl
      · obtain ⟨w', hw', hnd⟩ := hW₃_max w hwG hle
        exact hnd (hdisjD.mono_right ((Finset.subset_biUnion_of_mem walkEdgeFinset hw').trans
          (Finset.subset_union_left.trans Finset.subset_union_left)))
      · obtain ⟨w', hw', hnd⟩ := hW₄_max w hwG hle
        exact hnd (hdisjD.mono_right ((Finset.subset_biUnion_of_mem walkEdgeFinset hw').trans
          (Finset.subset_union_right.trans Finset.subset_union_left)))
      · obtain ⟨w', hw', hnd⟩ := hW₅_max w hwG hle
        exact hnd (hdisjD.mono_right ((Finset.subset_biUnion_of_mem walkEdgeFinset hw').trans
          Finset.subset_union_right))
    have hcount_gt : 48 * n ^ (r - 2) < walkCount G r (w 0) (w (Fin.last r)) := by
      have hpow : (n : ℝ) ^ (r - 1) = (n : ℝ) * (n : ℝ) ^ (r - 2) := by
        have hsub : r - 1 = (r - 2) + 1 := by omega
        rw [hsub, pow_succ']
      have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
      have hreal : ((48 * n ^ (r - 2) : ℕ) : ℝ) < (walkCount G r (w 0) (w (Fin.last r)) : ℝ) := by
        push_cast
        have hmul : (48 : ℝ) * (n : ℝ) ^ (r - 2) < η * (n : ℝ) * (n : ℝ) ^ (r - 2) :=
          mul_lt_mul_of_pos_right hn_big (by positivity)
        rw [mul_assoc, ← hpow] at hmul
        exact hmul.trans hnot_scarce
      exact_mod_cast hreal
    exact exists_simple_path_of_walkCount_gt (by omega) hr5 G hne Forb hFcard huF hvF hcount_gt
  refine ⟨H, hHG, hdiff_card _, fun e₁ _ e₂ _ hne hwalk =>
    compatible_of_onClosedSevenWalk_and_replace hHG hrep hne hwalk⟩

end RainbowSevenCycle

