import Conjectures.Asides.Xkcd2529Detour
import Conjectures.Asides.Xkcd2529Coords
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-! # The connective constant of the completed walks -/

namespace MarbleWalk

open Filter Topology

private def nePaths (n : ℕ) : Finset Path :=
  (space n).filter fun w => (tip w).1 + (tip w).2 = n

private def east (w : Path) := ((tip w).1 + 1, (tip w).2) :: w
private def north (w : Path) := ((tip w).1, (tip w).2 + 1) :: w

private theorem ne_extend {n : ℕ} {w : Path} (h : w ∈ nePaths n) :
    east w ∈ nePaths (n+1) ∧ north w ∈ nePaths (n+1) := by
  obtain ⟨hw,e⟩ := Finset.mem_filter.mp h
  have hn (p : Point) (hp : p.1 + p.2 = (n : ℤ)+1) (adj : Adj (tip w) p) :
      p :: w ∈ nePaths (n+1) := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,by simpa [tip] using hp⟩
    rw [mem_space, ← mem_walks, walks, mem_step]
    refine ⟨mem_walks.mpr (mem_space.mp hw),adj,?_⟩
    intro hin
    have := (mem_space.mp hw).diamond p hin
    omega
  exact ⟨hn _ (by simp; omega) (by simp [Adj]),hn _ (by simp; omega) (by simp [Adj])⟩

/-- North/east step choices give a simple family of 2^n walks. -/
theorem count_lower (n : ℕ) : 2^n ≤ (space n).card := by
  have h : 2^n ≤ (nePaths n).card := by
    induction n with
    | zero =>
      apply Finset.card_pos.mpr
      exact ⟨[origin],Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (by simp [walks]),rfl⟩⟩
    | succ n ih =>
      have he : Function.Injective east := fun _ _ h => (List.cons.inj h).2
      have hn : Function.Injective north := fun _ _ h => (List.cons.inj h).2
      have hd : Disjoint ((nePaths n).image east) ((nePaths n).image north) := by
        rw [Finset.disjoint_left]
        intro a hae han
        obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hae
        obtain ⟨c,_,e⟩ := Finset.mem_image.mp han
        obtain ⟨h,rfl⟩ := List.cons.inj e
        simp at h
      have hs : (nePaths n).image east ∪ (nePaths n).image north ⊆ nePaths (n+1) := by
        intro a ha
        rcases Finset.mem_union.mp ha with h|h
        · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
          exact (ne_extend hw).1
        · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
          exact (ne_extend hw).2
      apply le_trans _ (Finset.card_le_card hs)
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ he,
        Finset.card_image_of_injective _ hn,pow_succ]
      omega
  exact h.trans (Finset.card_filter_le _ _)

noncomputable def logCount (n : ℕ) := Real.log (space n).card

theorem count_pos (n : ℕ) : 0 < ((space n).card : ℝ) := by exact_mod_cast space_pos n

theorem logCount_sub : Subadditive logCount := by
  intro n m
  unfold logCount
  rw [← Real.log_mul (count_pos n).ne' (count_pos m).ne']
  exact Real.log_le_log (count_pos _) (by exact_mod_cast submultiplicative n m)

theorem logCount_lower (n : ℕ) : n * Real.log 2 ≤ logCount n := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast count_lower n)

private theorem bounded_below : BddBelow (Set.range fun n => logCount n / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n,rfl⟩
  have h : 0 ≤ logCount n :=
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).trans
      (logCount_lower n)
  exact div_nonneg h (Nat.cast_nonneg _)

noncomputable def μ := Real.exp logCount_sub.lim

theorem log_growth : Tendsto (fun n : ℕ => logCount n / n) atTop (𝓝 (Real.log μ)) := by
  rw [μ, Real.log_exp]
  exact logCount_sub.tendsto_lim bounded_below

theorem log_growth_lower {n : ℕ} (hn : n ≠ 0) : Real.log μ ≤ logCount n / n := by
  rw [μ, Real.log_exp]
  exact logCount_sub.lim_le_div bounded_below hn

theorem log_mu_pos : 0 < Real.log μ := by
  apply lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  apply ge_of_tendsto log_growth
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n), mul_comm]
  exact logCount_lower n

theorem root_growth :
    Tendsto (fun n : ℕ => ((space n).card : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 μ) := by
  have h := log_growth.rexp
  rw [Real.exp_log (by unfold μ; positivity)] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    dsimp only [logCount]
    rw [Real.rpow_def_of_pos (count_pos n), div_eq_mul_inv]

end MarbleWalk
