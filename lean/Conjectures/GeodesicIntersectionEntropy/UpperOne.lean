import Conjectures.GeodesicIntersectionEntropy.OrbitCount
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The unrestricted count of multicurves

For every `v > 1` the sum of `e ^ (-vℓ)` over closed geodesics converges. Expanding a product
over the geodesics gives `N_X(L, K) = O(e ^ (vL))`, uniformly in the crossing bound `K`.
-/

open Set
open scoped MatrixGroups

namespace GeodesicIntersectionEntropy

variable {Γ : Subgroup SL(2, ℝ)} {L : ℝ}

theorem mem_shortClasses {c : ConjClasses Γ} {B : ℝ} (hc : ∀ g : Γ, ConjClasses.mk g = c → IsGeod Γ g)
    (h : classLength Γ c ≤ B) : c ∈ shortClasses Γ B := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
  exact ⟨g, (hc g rfl).hyp, rfl, by rwa [← classLength_mk]⟩

/-- Partial sums of `e ^ (-vℓ)` over closed geodesics are bounded. -/
theorem exp_sum_bounded (hΓ : IsSurfaceGroup Γ) (hC : MeetsCompactPart Γ) {v : ℝ} (hv : 1 < v) :
    ∃ D : ℝ, ∀ (B : ℝ) (S : Finset (ConjClasses Γ)), (S : Set (ConjClasses Γ)) ⊆ shortClasses Γ B →
      ∑ c ∈ S, Real.exp (-v * classLength Γ c) ≤ D := by
  obtain ⟨C, hC0, hcount⟩ := short_classes_bound hΓ hC
  set r := Real.exp (1 - v)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨C * Real.exp v * (1 - r)⁻¹, fun B S hS => ?_⟩
  classical
  have hmaps : ∀ c ∈ S, ⌈classLength Γ c⌉₊ ∈ S.image fun c => ⌈classLength Γ c⌉₊ :=
    fun c hc => Finset.mem_image_of_mem _ hc
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ n : ℕ, ∑ c ∈ S with ⌈classLength Γ c⌉₊ = n, Real.exp (-v * classLength Γ c) ≤
      C * Real.exp v * r ^ n := by
    intro n
    have h1 : ∀ c ∈ S.filter (fun c => ⌈classLength Γ c⌉₊ = n),
        Real.exp (-v * classLength Γ c) ≤ Real.exp (-v * (n - 1)) := by
      intro c hc
      have hn := (Finset.mem_filter.1 hc).2
      have := Nat.ceil_lt_add_one (classLength_nonneg c)
      rw [hn] at this
      apply Real.exp_le_exp.2
      nlinarith
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    have h2 : ((S.filter (fun c => ⌈classLength Γ c⌉₊ = n)).card : ℝ) ≤ C * Real.exp n := by
      refine le_trans ?_ (hcount n).2
      rw [← ncard_coe_finset]
      refine Nat.cast_le.2 (ncard_le_ncard ?_ (hcount n).1)
      intro c hc
      have hc' := Finset.mem_filter.1 (Finset.mem_coe.1 hc)
      obtain ⟨g, hg, rfl, -⟩ := hS (Finset.mem_coe.2 hc'.1)
      refine ⟨g, hg, rfl, ?_⟩
      rw [← classLength_mk, ← hc'.2]
      exact Nat.le_ceil _
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2; ring
  refine (Finset.sum_le_sum fun n _ => hterm n).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← tsum_geometric_of_lt_one hr0.le hr1]
  exact (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _ fun _ _ => by positivity

theorem multicurves_subset (hL : (shortClasses Γ L).Finite) (K : ℝ) :
    multicurves Γ L K ⊆ hL.toFinset.powerset := by
  rintro M ⟨hM, hlen, -⟩
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff]
  intro c hc
  have h1 : classLength Γ c ≤ L :=
    (Finset.single_le_sum (fun c _ => classLength_nonneg c) hc).trans hlen
  have := mem_shortClasses (fun g e => hM.geod g (e ▸ hc)) h1
  simpa using this

theorem multicurves_finite (hΓ : IsSurfaceGroup Γ) (hC : MeetsCompactPart Γ) (L K : ℝ) :
    (multicurves Γ L K).Finite := by
  obtain ⟨_, _, h⟩ := short_classes_bound hΓ hC
  exact (Finset.finite_toSet _).subset (multicurves_subset (h L).1 K)

/-- `N_X(L, K) = O(e ^ (vL))` for every `v > 1`, uniformly in `K`. -/
theorem countN_le (hΓ : IsSurfaceGroup Γ) (hC : MeetsCompactPart Γ) {v : ℝ} (hv : 1 < v) :
    ∃ D > 0, ∀ L K : ℝ, (countN Γ L K : ℝ) ≤ D * Real.exp (v * L) := by
  obtain ⟨D, hD⟩ := exp_sum_bounded hΓ hC hv
  obtain ⟨_, _, hfin⟩ := short_classes_bound hΓ hC
  refine ⟨Real.exp D, Real.exp_pos _, fun L K => ?_⟩
  set S := (hfin L).1.toFinset
  have hf := multicurves_finite hΓ hC L K
  have hsub : hf.toFinset ⊆ S.powerset := by
    intro M hM
    have := multicurves_subset (hfin L).1 K ((Set.Finite.mem_toFinset hf).1 hM)
    simpa [S] using this
  have h1 : (countN Γ L K : ℝ) = ∑ _M ∈ hf.toFinset, (1 : ℝ) := by
    rw [countN, ncard_eq_toFinset_card _ hf]; simp
  have h2 : ∀ M ∈ hf.toFinset, (1 : ℝ) ≤
      Real.exp (v * L) * ∏ c ∈ M, Real.exp (-v * classLength Γ c) := by
    intro M hM
    have hlen := ((Set.Finite.mem_toFinset hf).1 hM).2.1
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
    apply Real.one_le_exp
    nlinarith
  have h3 : ∑ M ∈ S.powerset, ∏ c ∈ M, Real.exp (-v * classLength Γ c) ≤ Real.exp D := by
    rw [← Finset.prod_one_add]
    calc _ ≤ ∏ c ∈ S, Real.exp (Real.exp (-v * classLength Γ c)) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            fun c _ => by rw [add_comm]; exact Real.add_one_le_exp _
      _ = Real.exp (∑ c ∈ S, Real.exp (-v * classLength Γ c)) := (Real.exp_sum _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (hD L S (by simp [S]))
  rw [h1]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans h3

end GeodesicIntersectionEntropy
