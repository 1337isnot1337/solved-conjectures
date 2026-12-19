module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraPlanes.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraChartBuild
public import Conjectures.Erdos66AlgebraSeparation
public import Conjectures.Erdos66SlopePrime

/-!
Section 4.1. Construct all finite planes in one progression. The bound on
the number of actual labels is a power inequality with a fixed constant.
-/

@[expose] public section

namespace Erdos66.Plane

open Filter Finset Real

structure Feasible (m k : ℕ) (ε : ℝ) : Prop where
  length : 2 ≤ m
  layers : 0 < k
  flat : 14 + 8 * √((m : ℝ) * log m) ≤ ε * m
  mass : 4 * (k : ℝ) ≤ ε * m

variable {m k p q a t : ℕ} {ε : ℝ}

theorem slope_regular [Fact p.Prime] (ht : 0 < t) (hp : 2 * (t + m) < p) :
    (∀ i : Fin m, ((t + i.val : ℕ) : ZMod p) ≠ 0) ∧
    (∀ i j : Fin m, ((t + i.val : ℕ) : ZMod p) + ((t + j.val : ℕ) : ZMod p) ≠ 0) ∧
    Function.Injective (fun i : Fin m ↦ ((t + i.val : ℕ) : ZMod p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  · intro i j
    rw [← Nat.cast_add]
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  · intro i j he
    have h := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega : t + i.val < p),
      ZMod.val_natCast_of_lt (by omega : t + j.val < p)] at h
    exact Fin.ext (by omega)

theorem one_chart (hf : Feasible m k ε) (ht : 0 < t) (hq : 0 < q) (ha : a.Coprime q)
    {σ : Fin m → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hb : ∀ h, |((∑ i ∈ indexPairs m h, σ i.1 * σ i.2 : ℤ) : ℝ)| ≤
      1 + 4 * √((m : ℝ) * log m))
    (hχ : ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ a [MOD q] →
      ∀ i : Fin m, quadraticChar (ZMod p) ((t + i.val : ℕ) : ZMod p) = σ i) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p ≡ a [MOD q] →
      ∃ A : Chart m (ZMod p), A.Good ε ∧ A.labels.card ^ (k ^ 2) ≤ L * p := by
  let u (i : Fin m) := t + i.val
  have hu : ∀ i, 0 < u i := fun i ↦ Nat.add_pos_left ht _
  obtain ⟨L, hL, hc⟩ := Slopes.coloring hu (t := t) (fun _ ↦ rfl) hσ hq ha hf.layers hχ
  have hm : 0 < m := lt_of_lt_of_le (by decide) hf.length
  refine ⟨(m * m) ^ (k ^ 2) * L, Nat.mul_pos (pow_pos (Nat.mul_pos hm hm) _) hL, ?_⟩
  filter_upwards [hc, eventually_gt_atTop 4, eventually_gt_atTop (2 * (t + m)),
    eventually_gt_atTop (Fintype.card (Patch.Tests (Fin m × Fin m) (Fin m)))] with
    p hcolor hp hsize hpatch
  intro _ hmod
  let U := fun i ↦ (u i : ZMod p)
  obtain ⟨hn, hH, hinj⟩ := slope_regular ht hsize
  obtain ⟨n, C, hn', hC⟩ := hcolor hmod
  obtain ⟨z, hz⟩ := Patch.exists_vertical_patch hp hpatch (fun i ↦ (U i)⁻¹)
  have hs (i : Fin m) : U i = (t : ZMod p) + i.val := Nat.cast_add _ _
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hb' (h : ℕ) :
      |((∑ i ∈ indexPairs m h, quadraticChar (ZMod p) (U i.1) *
        quadraticChar (ZMod p) (U i.2) : ℤ) : ℝ)| ≤ 1 + 4 * √((m : ℝ) * log m) := by
    simp only [U, u, hχ p hmod]
    exact hb h
  refine ⟨chart U z C, good_chart hm hF hs hn hH hinj hz hb' hC hf.flat hf.mass, ?_⟩
  refine (Nat.pow_le_pow_left (chart_labels hm U z C) _).trans ?_
  rw [mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ hn'

theorem charts {I : Type*} [Fintype I] (m k : I → ℕ)
    (hf : ∀ i, Feasible (m i) (k i) ε) :
    ∃ q a : ℕ, ∃ L : I → ℕ, 0 < q ∧ a.Coprime q ∧ (∀ i, 0 < L i) ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p ≡ a [MOD q] →
        ∃ A : ∀ i, Chart (m i) (ZMod p),
          (∀ i, (A i).Good ε) ∧ ∀ i, (A i).labels.card ^ (k i ^ 2) ≤ L i * p := by
  obtain ⟨q, a, t, σ, hq, ha, ht, hσ, hb, hχ⟩ :=
    balanced_progression m (fun i ↦ (hf i).length)
  choose L hL h using fun i ↦ one_chart (hf i) (ht i) hq ha (hσ i) (hb i)
    (fun p _ hp ↦ (hχ p hp).2 i)
  refine ⟨q, a, L, hq, ha, hL, ?_⟩
  filter_upwards [eventually_all.mpr h] with p hp
  intro _ hmod
  choose A hA hsize using fun i ↦ hp i hmod
  exact ⟨A, hA, hsize⟩

end Erdos66.Plane
